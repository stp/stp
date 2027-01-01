/********************************************************************
 * AUTHORS: Vijay Ganesh
 *
 * BEGIN DATE: November, 2005
 *
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
********************************************************************/

#include "stp/AbsRefineCounterExample/AbsRefine_CounterExample.h"
#include "Lra/LraCoordinator.h"
#include "stp/AST/ArrayOps.h"
#include "stp/Extensionality/ExtensionalityContext.h"
#include "stp/FloatBlaster/FloatBlast.h"
#include "stp/FloatBlaster/FloatBlaster.h"
#include "stp/FloatBlaster/FpAbstraction.h"
#include "stp/FloatBlaster/FpEncodingContext.h"
#include "stp/Printer/printers.h"
#include "stp/Simplifier/DistinctOrdering.h"
#include "stp/ToSat/ToSATAIG.h"
#include "stp/UninterpretedFunctions/UFContext.h"
#include "stp/UninterpretedFunctions/UFModel.h"
#include "stp/UninterpretedFunctions/UFRefinement.h"
#include "stp/UninterpretedFunctions/UFSearchPropagator.h"
#include <vector>

const bool debug_counterexample = false;

namespace stp
{
using std::cout;

namespace lra {
ASTNode evaluateAgainstCounterexample(
    AbsRefine_CounterExample& counterexample, const ASTNode& formula)
{
  return counterexample.QueryFormulaAgainstModel(formula);
}
} // namespace lra

// Whether `n` is an access over an array whose declared index sort is
// floating-point -- the question FpTotalise::visit asks before canonicalising
// an index, asked here in the same terms.
//
// Deliberately says nothing about *this* node's own index. A constant index is
// already canonical, so an access carrying one may well need no rewrite; but
// "needs no rewrite" is a property of the whole access, not of its index, and
// only the encoding pass can decide it. A READ over a WRITE has the write's
// index to canonicalise however constant the read's index is, and short-
// circuiting on the read's kind sent exactly that shape down the raw-carrier
// path below, where a float symbol resolves to whichever NaN payload the SAT
// solver picked while the solve compared pack(unpack(x)).
//
// The caller already handles the no-rewrite case: encodeForModel returns the
// node unchanged, and the `encoded != term` test falls through. So the gate is
// the sort question and nothing else.
static bool isFpIndexedArrayAccess(const ASTNode& n)
{
  if ((n.GetKind() != READ && n.GetKind() != WRITE) || n.Degree() < 2)
    return false;

  const SourceSort array_sort = n[0].GetSourceSort();
  return array_sort.kind() == SourceSort::Kind::Array &&
         array_sort.index().kind() == SourceSort::Kind::FloatingPoint;
}

static ASTNode plainModelCarrier(STPMgr* bm, const ASTNode& value)
{
  // The plain twin of a source-sorted carrier constant: same bits, the
  // flavour every identity comparison in model evaluation expects.  SAT
  // model constants are plain bit-vectors, so retaining FloatingPoint or
  // RoundingMode decoration here would make equal carrier values distinct
  // interned AST nodes.
  const SourceSort::Kind sort = value.GetSourceSort().kind();
  if (value.GetKind() == BVCONST &&
      (value.GetExpWidth() != 0 || sort == SourceSort::Kind::RoundingMode))
    return bm->CreateBVConst(CONSTANTBV::BitVector_Clone(value.GetBVConst()),
                             value.GetValueWidth());
  return value;
}

class ScopedFpEncodedEvaluation final
{
public:
  ScopedFpEncodedEvaluation() = default;

  explicit ScopedFpEncodedEvaluation(unsigned int& depth_) { activate(depth_); }

  ScopedFpEncodedEvaluation(const ScopedFpEncodedEvaluation&) = delete;
  ScopedFpEncodedEvaluation&
  operator=(const ScopedFpEncodedEvaluation&) = delete;

  ScopedFpEncodedEvaluation(ScopedFpEncodedEvaluation&& other) noexcept
      : depth(other.depth)
  {
    other.depth = NULL;
  }

  ScopedFpEncodedEvaluation&
  operator=(ScopedFpEncodedEvaluation&& other) noexcept
  {
    if (this != &other)
    {
      deactivate();
      depth = other.depth;
      other.depth = NULL;
    }
    return *this;
  }

  ~ScopedFpEncodedEvaluation() { deactivate(); }

  void activate(unsigned int& depth_)
  {
    assert(depth == NULL);
    depth = &depth_;
    ++*depth;
  }

private:
  void deactivate()
  {
    if (depth == NULL)
      return;
    assert(*depth > 0);
    --*depth;
    depth = NULL;
  }

  unsigned int* depth = NULL;
};

// What lies under a Real term is never lowered, so evaluating it starts
// from the source language again.
class ScopedFpSourceEvaluation final
{
public:
  explicit ScopedFpSourceEvaluation(unsigned int& depth_)
      : depth(depth_), saved(depth_)
  {
    depth = 0;
  }

  ScopedFpSourceEvaluation(const ScopedFpSourceEvaluation&) = delete;
  ScopedFpSourceEvaluation& operator=(const ScopedFpSourceEvaluation&) = delete;

  ~ScopedFpSourceEvaluation() { depth = saved; }

private:
  unsigned int& depth;
  const unsigned int saved;
};

FpEncodingContext&
AbsRefine_CounterExample::requireFpEncodingContext() const
{
  if (fpEncodingContext == NULL)
    FatalError("floating-point model evaluation has no solve encoding "
               "context");
  return *fpEncodingContext;
}

/*FUNCTION: constructs counterexample from MINISAT counterexample
 * step1 : iterate through MINISAT counterexample and assemble the
 * bits for each AST term. Store it in a map from ASTNode to vector
 * of bools (bits).
 *
 * step2: Iterate over the map from ASTNodes->Vector-of-Bools and
 * populate the CounterExampleMap data structure (ASTNode -> BVConst)
 */
void AbsRefine_CounterExample::ConstructCounterExample(
    SATSolver& newS, const ToSATBase::ASTNodeToSATVar& satVarToSymbol,
    bool internalCandidateRequired)
{
  if (!newS.okay())
    return;
  if (!bm->UserFlags.construct_counterexample_flag &&
      !internalCandidateRequired)
    return;

  assert(CounterExampleMap.size() == 0);

  CopySolverMap_To_CounterExample();

  for (ToSATBase::ASTNodeToSATVar::const_iterator it = satVarToSymbol.begin();
       it != satVarToSymbol.end(); it++)
  {
    const ASTNode& symbol = it->first;
    const vector<unsigned>& v = it->second;

    // Not everything the bit-blaster registers here is a symbol. A BV
    // abstraction replaces a term -- a BVPLUS, BVMULT, BVDIV, BVMOD, ITE or
    // comparison -- with fresh combinational inputs and keys them by the term
    // itself, so that refinement can read back the bits the solver chose for
    // it. Those bits are the abstraction's value; until refinement has ruled
    // the abstraction out they are not the term's value.
    //
    // A model must not carry them, and not merely because the loop below
    // would take GetValueWidth() off a term. TermToConstTermUsingModel
    // answers from CounterExampleMap for any term it finds there, so an
    // abstracted term in the model is handed straight back to the check meant
    // to test it: ComputeFormulaUsingModel would confirm the candidate from
    // the abstraction instead of from the symbols underneath it, which is the
    // one thing that check exists to rule out. Skipping keeps it honest --
    // the term is recomputed from its operands, and the disagreement that
    // recomputation finds is what the next refinement round acts on.
    if (symbol.GetKind() != SYMBOL)
      continue;

    const unsigned int symbolWidth = symbol.GetValueWidth();
    vector<bool> bitVector_array(symbolWidth, false);

    for (size_t index = 0; index < v.size(); index++)
    {
      const unsigned sat_variable_index = v[index];

      if (sat_variable_index == ~((unsigned)0)) // not sent to the sat solver.
        continue;

      if (newS.modelValue(sat_variable_index) == newS.undef_literal())
        continue;

      // assemble the counterexample here
      if (symbol.GetType() == BITVECTOR_TYPE ||
          symbol.GetType() == FLOATINGPOINT_TYPE)
      {
        // Collect the bits of 'symbol' and store in v. Store
        // in reverse order.
        bitVector_array[(symbolWidth - 1) - index] =
            (newS.modelValue(sat_variable_index) == newS.true_literal());
      }
      else
      {
        assert(symbol.GetType() == BOOLEAN_TYPE);
        if (newS.modelValue(sat_variable_index) == newS.true_literal())
          CounterExampleMap[symbol] = ASTTrue;
        else if (newS.modelValue(sat_variable_index) == newS.false_literal())
          CounterExampleMap[symbol] = ASTFalse;
        else
          FatalError("never heres.");
      }
    }

    if (symbol.GetType() == BITVECTOR_TYPE ||
        symbol.GetType() == FLOATINGPOINT_TYPE)
    {
      const ASTNode assigned =
          BoolVectoBVConst(&bitVector_array, symbol.GetValueWidth());

      // Bits the solve left free arrive here as freely as bits it decided:
      // an undefined literal completes to zero just above, and a symbol
      // the current solve never constrained -- one whose pin was popped,
      // whose variables the persistent encoding still holds -- gets
      // whatever the backend happened to leave in them. Every carrier
      // pattern is a bitvector and every one is a float, so only
      // RoundingMode can be handed a pattern that denotes nothing.
      CounterExampleMap[symbol] = bm->isRoundingModeSortedTerm(symbol)
                                      ? completeRoundingMode(assigned)
                                      : assigned;
    }
  }

  // UFCHK consumes an internal scalar candidate independently of public
  // model settings. Backends may leave an unconstrained Boolean don't-care
  // undefined; complete every registered UF Boolean deterministically to false,
  // just as the BV path above completes undefined bits to zero.
  UFContext* ufContext = bm->getUFContextIfAny();
  if (ufContext != NULL && ufContext->activeInSolve())
  {
    for (const ASTNode& symbol : ufContext->getSolveScalars())
    {
      if (symbol.GetSourceSort().kind() != SourceSort::Kind::Bool)
        continue;
      ASTNodeMap::iterator assigned = CounterExampleMap.find(symbol);
      if (assigned == CounterExampleMap.end())
        CounterExampleMap[symbol] = ASTFalse;
      else if (assigned->second.GetKind() != TRUE &&
               assigned->second.GetKind() != FALSE)
        FatalError("UF solve scalar has a non-Boolean candidate value",
                   symbol);
    }
  }

  // In an active array-equality solve the consistency checker owns the
  // complete array graph. Its input is the scalar SAT assignment above;
  // do not pre-populate concrete READ(array, value(index)) entries here.
  // Two syntactically different indexes can have the same candidate value,
  // and collapsing their read abstractions into one map key before rule C
  // runs loses exactly the disagreement the checker must turn into a lemma.
  // A conflict-free check publishes one validated observation batch later.
  {
    ExtensionalityContext* ext = bm->getExtensionalityIfAny();
    if (ext != NULL && ext->active())
    {
      if (!ext->checkerReady())
        FatalError("array-equality: a SAT candidate was materialized before "
                   "the complete array graph was bound");
      // SAT backends may leave a don't-care Boolean literal undefined.
      // Complete such directly encoded symbols with false, just as the BV
      // loop above completes undefined bits with zero. Preserve any concrete
      // value copied from the solver map.
      for (ToSATBase::ASTNodeToSATVar::const_iterator it =
               satVarToSymbol.begin();
           it != satVarToSymbol.end(); ++it)
      {
        const ASTNode& symbol = it->first;
        if (symbol.GetType() != BOOLEAN_TYPE)
          continue;
        ASTNodeMap::const_iterator assigned = CounterExampleMap.find(symbol);
        if (assigned == CounterExampleMap.end())
          CounterExampleMap[symbol] = ASTFalse;
        else if (ext->isProtected(symbol) &&
                 !(assigned->second.GetKind() == TRUE ||
                   assigned->second.GetKind() == FALSE))
          FatalError("array-equality: a protected Boolean SAT name has a "
                     "non-Boolean counterexample value",
                     symbol);
      }

      for (ASTNodeMap::const_iterator it = CounterExampleMap.begin();
           it != CounterExampleMap.end(); ++it)
        if (it->first.GetKind() == READ)
          FatalError("array-equality: preprocessing placed an array-read "
                     "observation in the candidate before the complete "
                     "graph was checked",
                     it->first);
      return;
    }
  }

  for (ArrayTransformer::ArrType::const_iterator
           it = ArrayTransform->arrayToIndexToRead.begin(),
           itend = ArrayTransform->arrayToIndexToRead.end();
       it != itend; it++)
  {
    const ASTNode& array = it->first;
    const std::map<ASTNode, ArrayTransformer::ArrayRead>& mapper = it->second;

    for (std::map<ASTNode, ArrayTransformer::ArrayRead>::const_iterator
             it2 = mapper.begin(),
             it2end = mapper.end();
         it2 != it2end; it2++)
    {
      const ASTNode& index = it2->first;
      const ASTNode& value_ite = it2->second.ite;

      // convert it to a constant array-read and store it in the
      // counter-example. First convert the index into a constant. then
      // construct the appropriate array-read and store it in the
      // counterexample
      ASTNode arrayread_index = TermToConstTermUsingModel(index, false);
      ASTNode key = bm->defaultNodeFactory->CreateTerm(
          READ, array.GetValueWidth(), array, arrayread_index);

      // Get the ITE corresponding to the array-read and convert it
      // to a constant against the model
      ASTNode value = TermToConstTermUsingModel(value_ite);
      // save the result in the counter_example
      // As in TermToConstTermUsingModel: never record a read as its own value.
      if (!simp->InsideSubstitutionMap(key) && key != value)
        CounterExampleMap[key] = value;
    }
  }
}

// Where one evaluation has got to.
//
// The three functions this replaces called each other once per level of the
// input -- a formula's operands through the term evaluator, a term's
// if-then-else condition back through the formula evaluator, a read over a
// write through the expander and every term in the write chain back through
// the term evaluator -- so they are one walk with its frames on the heap
// rather than three sets of call frames. See DeepDag_Test.cpp.
//
// The evaluator owns the explicit continuation stack and keeps all of its
// suspension machinery out of AbsRefine_CounterExample's ordinary methods.
class AbsRefine_CounterExample::EvaluationDriver
{
  AbsRefine_CounterExample& owner;
  ASTNode& ASTTrue;
  ASTNode& ASTFalse;
  ASTNode& ASTUndefined;
  ASTNodeMap& CounterExampleMap;
  ASTNodeMap& ComputeFormulaMap;
  STPMgr* const bm;
  Simplifier* const simp;
  unsigned int& fpEncodedEvaluationDepth;

  FpEncodingContext& requireFpEncodingContext() const
  {
    return owner.requireFpEncodingContext();
  }

  bool arrayEqualityIsModelDecidable(const ASTNode& arrayTerm) const
  {
    return owner.arrayEqualityIsModelDecidable(arrayTerm);
  }

  bool ArraysEqualUsingModel(const ASTNode& left, const ASTNode& right)
  {
    return owner.ArraysEqualUsingModel(left, right);
  }

  ASTNode defaultCellValue(const ASTNode& arrayTerm)
  {
    return owner.defaultCellValue(arrayTerm);
  }

  ASTNode defaultRoundingMode() const { return owner.defaultRoundingMode(); }

  struct Frame
  {
    enum class FormulaPhase : uint8_t
    {
      Start,
      AfterSymbolValue,
      AfterDistinctLowering,
      AfterArrayEqualityLowering,
      AfterBoolExtractOperand,
      AfterOperand,
      AfterIteCondition,
      AfterIteSelectedBranch,
      AfterFpOperand,
      AfterFpOperandStrict,
      AfterFpRewrite,
      AfterFpBlast
    };

    enum class TermPhase : uint8_t
    {
      Start,
      PreparedRecordedValue,
      AfterRecordedValue,
      AfterEncodedValue,
      AfterDefinition,
      AfterCellIndex,
      AfterCellValue,
      AfterCellWriteIndex,
      AfterCellWrittenValue,
      AfterCellIteCondition,
      AfterExpansion,
      AfterExpandedValue,
      AfterReadIteIndex,
      AfterReadIteCondition,
      AfterReadIteSelectedBranch,
      AfterReadIndex,
      AfterReadValue,
      AfterIteCondition,
      AfterIteSelectedBranch,
      AfterOperand,
      AfterOperandStrict
    };

    enum class ExpansionPhase : uint8_t
    {
      Start,
      PreparedRecordedValue,
      AfterRecordedValue,
      AfterReadIndex,
      AfterWriteIndex,
      AfterWrittenValue,
      AfterPushedRead
    };

    Job job;
    union
    {
      FormulaPhase formulaPhase;
      TermPhase termPhase;
      ExpansionPhase expansionPhase;
    };
    ASTNode n;
    bool ArrayReadFlag;

    ASTVec parts; // operands evaluated so far
    size_t i = 0; // the operand being worked on

    // Locals that outlive one of their function's suspension points. Each is
    // one role, under whichever of the three names its function gave it: the
    // evaluated read index (`idxVal`, `indexVal`, `readIndex`), the array node
    // a walk down a chain has reached (`level`, `write`), and the read
    // renormalised over a constant index (`modelentry`).
    ASTNode index;
    ASTNode cursor;
    ASTNode entry;

    // Raised while an already-lowered float expression is evaluated and
    // lowered when this frame is dropped, which is where the scope guard the
    // recursive version held across the sub-evaluation used to end. Getting
    // this wrong changes float model values rather than crashing.
    ScopedFpEncodedEvaluation fpScope;

    Frame(const ASTNode& node, const bool flag, const FormulaPhase phase)
        : job(EvalFormula), formulaPhase(phase), n(node), ArrayReadFlag(flag)
    {
    }

    Frame(const ASTNode& node, const bool flag, const TermPhase phase)
        : job(EvalTerm), termPhase(phase), n(node), ArrayReadFlag(flag)
    {
    }

    Frame(const ASTNode& node, const bool flag, const ExpansionPhase phase)
        : job(EvalExpand), expansionPhase(phase), n(node), ArrayReadFlag(flag)
    {
    }

    void resumeAt(const FormulaPhase phase)
    {
      assert(job == EvalFormula);
      formulaPhase = phase;
    }
    void resumeAt(const TermPhase phase)
    {
      assert(job == EvalTerm);
      termPhase = phase;
    }
    void resumeAt(const ExpansionPhase phase)
    {
      assert(job == EvalExpand);
      expansionPhase = phase;
    }
  };

  // ComputeFormulaUsingModel, TermToConstTermUsingModel and
  // Expand_ReadOverWrite_UsingModel, walked together with their frames on the
  // heap. Everything the three did is here in the order they did it: the same
  // map reads and writes, the same node-factory calls, the same asserts, and
  // the same decisions about which operand is evaluated at all.
  //
  // That last one is why this is a state machine rather than a priming pass.
  // Three arms evaluate an if-then-else's condition and then only the branch it
  // leaves alive, and a dropped branch here is not merely wasted work: it can
  // be genuinely unevaluable against the model, and all three call FatalError
  // when it is.
  //
  // Two things a reader should check for, because both change the model
  // silently rather than crashing. The map writes are not uniform -- a term's
  // value is recorded by the tail its arm reaches, and five of the arms return
  // before that tail, three of them writing the map themselves on the way past.
  // And a term's answer is put into the plain bit-vector spelling once per
  // frame, where the wrapper around the old recursive evaluator did it once per
  // call.
  static_assert(sizeof(Frame) <= 88,
                "counterexample continuation frame unexpectedly grew");

  // The value the frame that finished last returned, which is what the frame
  // below it resumes with.
  ASTNode result;
  std::vector<Frame> stack;

  enum class StepResult
  {
    Finished,
    Pushed,
    Redispatch
  };

  // Run the non-recursive head of one of the three former functions. An
  // immediate answer lands in `result` and needs no frame. Otherwise `frame`
  // carries everything learned by the head into the walk below it, so a memo
  // miss is never probed for a second time when the frame starts.
  bool prepare(const Job j, const ASTNode& n, Frame& frame)
  {
    assert(frame.job == j && frame.n == n);
    if (j == EvalFormula)
    {
      if (!(is_Form_kind(n.GetKind()) && BOOLEAN_TYPE == n.GetType()))
      {
        FatalError(" ComputeConstFormUsingModel: "
                   "The input is a non-formula: ",
                   n);
      }

      const ASTNodeMap::const_iterator it = ComputeFormulaMap.find(n);
      if (it != ComputeFormulaMap.end())
      {
        if (ASTTrue != it->second && ASTFalse != it->second)
        {
          FatalError("ComputeFormulaUsingModel: "
                     "The value of a formula must be TRUE or FALSE:",
                     n);
        }

        result = it->second;
        return false;
      }

      // These are the formula equivalent of a term constant: the switch only
      // records and returns them, so do that without allocating a worklist.
      if (n.GetKind() == TRUE || n.GetKind() == FALSE)
      {
        ComputeFormulaMap[n] = n;
        result = n;
        return false;
      }

      return true;
    }

    if (j == EvalTerm)
    {
      // The recursive term evaluator returned constants before consulting the
      // model. Keeping that in the head matters here: constants are never
      // memoised, so otherwise every occurrence would allocate a frame.
      if (n.GetKind() == BVCONST)
      {
        result = plainModelCarrier(bm, n);
        return false;
      }

      assert(is_Term_kind(n.GetKind()));
      assert(WRITE != n.GetKind());
      assert(BOOLEAN_TYPE != n.GetType());

      // An array-typed entry is a definitional alias installed by equality
      // propagation (array symbol := array term), not a value. The READ arm
      // below resolves through it; evaluating it here would hand an array
      // term to a walk that only understands element-typed values.
      const ASTNodeMap::const_iterator it = CounterExampleMap.find(n);
      if (n.GetType() != ARRAY_TYPE && it != CounterExampleMap.end())
      {
        if (BVCONST == it->second.GetKind())
        {
          result = plainModelCarrier(bm, it->second);
          return false;
        }

        if (n == it->second)
        {
          FatalError("TermToConstTermUsingModel: "
                     "The input term is stored as-is "
                     "in the CounterExample: Not ok: ",
                     n);
        }

        frame.entry = it->second;
        frame.termPhase = Frame::TermPhase::PreparedRecordedValue;
        return true;
      }

      return true;
    }

    assert(j == EvalExpand);
    if (READ != n.GetKind() || WRITE != n[0].GetKind())
      FatalError("RemovesWrites: Input must be a READ over a WRITE", n);

    const ASTNodeMap::const_iterator it = CounterExampleMap.find(n);
    if (it != CounterExampleMap.end())
    {
      if (BVCONST == it->second.GetKind())
      {
        result = it->second;
        return false;
      }

      if (n == it->second)
      {
        FatalError("TermToConstTermUsingModel: The input term is "
                   "stored as-is "
                   "in the CounterExample: Not ok: ",
                   n);
      }

      frame.entry = it->second;
      frame.expansionPhase = Frame::ExpansionPhase::PreparedRecordedValue;
      return true;
    }

    return true;
  }

  // Ask for the value of `n`, and suspend this frame until it is known: it
  // picks up at `resume` with the answer in `result`. An immediate head answer
  // is redispatched within the same job; only a real child reaches the outer
  // worklist loop.
  template <typename ResumePhase>
  StepResult requestFormula(Frame& f, const ResumePhase resume,
                            const ASTNode& n, const bool flag = true)
  {
    f.resumeAt(resume);
    Frame below(n, flag, Frame::FormulaPhase::Start);
    if (!prepare(EvalFormula, n, below))
      return StepResult::Redispatch;
    stack.push_back(std::move(below));
    return StepResult::Pushed;
  }

  template <typename ResumePhase>
  StepResult requestTerm(Frame& f, const ResumePhase resume, const ASTNode& n,
                         const bool flag = true)
  {
    f.resumeAt(resume);
    Frame below(n, flag, Frame::TermPhase::Start);
    if (!prepare(EvalTerm, n, below))
      return StepResult::Redispatch;
    stack.push_back(std::move(below));
    return StepResult::Pushed;
  }

  template <typename ResumePhase>
  StepResult requestExpansion(Frame& f, const ResumePhase resume,
                              const ASTNode& n, const bool flag = true)
  {
    f.resumeAt(resume);
    Frame below(n, flag, Frame::ExpansionPhase::Start);
    if (!prepare(EvalExpand, n, below))
      return StepResult::Redispatch;
    stack.push_back(std::move(below));
    return StepResult::Pushed;
  }

  /* One actual of an uninterpreted-function application. Each is needed as a
   * constant to key the certified function seed, so anything but a Bool is
   * requested strictly (ArrayReadFlag false) rather than being allowed back
   * as a symbolic read. Bool is the only admitted domain sort that is not a
   * bit-vector carrier: RoundingMode is BITVECTOR_TYPE (five bits) and a
   * float is FLOATINGPOINT_TYPE, and both belong on the term walk, so the
   * split is on the carrier's type rather than on the source sort.
   * Both walks reach this, so the resume phase is the caller's own.
   */
  template <typename ResumePhase>
  StepResult requestUFActual(Frame& f, const ResumePhase resume,
                             const ASTNode& actual)
  {
    if (actual.GetType() == BOOLEAN_TYPE)
      return requestFormula(f, resume, actual);
    return requestTerm(f, resume, actual, false);
  }

  /* One step of ComputeFormulaUsingModel, which accepts a non-constant
   * formula and checks if the formula is ASTTrue or ASTFalse w.r.t to a
   * model.
   */
  StepResult stepFormula(Frame& f)
  {
    assert(f.job == EvalFormula);
    const ASTNode& form = f.n;
    const Kind k = form.GetKind();

    // The tail every path but the memo hit shares.
    auto finish = [&](const ASTNode& output)
    {
      assert(ASTUndefined != output);
      assert(output.isConstant());
      ComputeFormulaMap[form] = output;
      result = output;
      return StepResult::Finished;
    };

    // Unlike the term arm (TermToConstTermUsingModel), floating-point
    // *predicates* are not routed through encodeForModel. Encoding the whole
    // predicate and re-entering the evaluator runs the walk at
    // fpEncodedEvaluationDepth > 0, where the term arm's own encode step is
    // switched off -- so any float operand reached inside the encoded
    // predicate would fall through to the term switch's default. Instead the
    // FP_* predicate cases below resolve each operand to a constant at depth
    // 0 (where the term arm does encode floats correctly) and fold the
    // predicate over those constants.

    switch (k)
    {
      case TRUE:
      case FALSE:
        return finish(form);
      case SYMBOL:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterSymbolValue)
          return finish(result);

        if (BOOLEAN_TYPE != form.GetType())
          FatalError(" ComputeFormulaUsingModel: "
                     "Non-Boolean variables are not formulas",
                     form);
        const ASTNodeMap::const_iterator recorded =
            CounterExampleMap.find(form);
        if (recorded != CounterExampleMap.end())
        {
          const ASTNode counterexample_val = recorded->second;
          if (!bm->VarSeenInTerm(form, counterexample_val))
            return requestFormula(f, Frame::FormulaPhase::AfterSymbolValue,
                                  counterexample_val);
          return finish(counterexample_val);
        }
        // Has been simplified out. Can take any value.
        return finish(ASTFalse);
      }
      case REAL_LT:
      case REAL_LE:
      case REAL_GT:
      case REAL_GE:
      {
        // A Real predicate is not evaluated by resolving its operands to
        // constant nodes the way the bit-vector and float ones below are:
        // its operands are exact rationals the arithmetic holds, with no
        // node to fold them to. The model that does hold them answers
        // directly.
        //
        // Reached whenever a model is read back from a query with Real
        // syntax in it: the counterexample check walks the whole formula,
        // and until now this switch had no Real arm at all, so it declared
        // every such predicate unimplemented and took the process down.
        // A Real ite inside the predicate has a Boolean condition, which the
        // Real model does not hold. This walk does: lend it the counterexample
        // for the duration, which is the same thing the exact verifier does
        // with the same model. evaluate() builds a fresh driver per call, so
        // the nested query does not disturb this one.
        const auto condition_oracle = [this, &owner = owner](const ASTNode& condition) {
          const ASTNode decided = owner.ModelValueOfFormula(condition);
          if (decided == bm->ASTTrue) return true;
          if (decided == bm->ASTFalse) return false;
          throw std::runtime_error(
              "Real ite condition did not evaluate to a Boolean constant");
        };
        bool decided = false;
        bool evaluated = false;
        {
          ScopedFpSourceEvaluation source(fpEncodedEvaluationDepth);
          evaluated =
              bm->EvaluateRealPredicate(form, decided, condition_oracle);
        }
        if (evaluated)
          return finish(decided ? ASTTrue : ASTFalse);
        FatalError(" ComputeFormulaUsingModel: "
                   "the exact Real model does not decide this predicate",
                   form);
      }
      case DISTINCT:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterDistinctLowering)
          return finish(result);
        return requestFormula(f, Frame::FormulaPhase::AfterDistinctLowering,
                              lowerDistinct(bm, form));
      }
      case ARRAY_EQ:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterArrayEqualityLowering)
          return finish(result);

        ExtensionalityContext* ext = bm->getExtensionalityIfAny();
        ASTNode lowered;
        if (ext != NULL && ext->getCurrentLowering(form, lowered))
        {
          // This solve decided the equality; its lowering is the answer.
          return requestFormula(
              f, Frame::FormulaPhase::AfterArrayEqualityLowering, lowered);
        }

        // It did not: either the equality belongs to an earlier query,
        // or lowering discarded it -- an equality nested in a conjunct
        // that solving a write chain against its own base dropped as
        // shadowed. There is no abstraction variable to consult, and
        // the one that used to be consulted here had never been
        // assigned, so it read false while the model gave the two
        // arrays identical contents.
        //
        // Ask the model instead. It is the same model the caller is
        // about to print, so the answer agrees with it by construction,
        // which is the property the abstraction variable could not
        // offer.
        if (!arrayEqualityIsModelDecidable(form[0]) ||
            !arrayEqualityIsModelDecidable(form[1]))
          FatalError("array-equality: cannot evaluate an opaque equality "
                     "over float-indexed arrays that was not reachable in "
                     "the most recent solve",
                     form);
        return finish(ArraysEqualUsingModel(form[0], form[1]) ? ASTTrue
                                                              : ASTFalse);
      }
      case BOOLEXTRACT:
      {
        if (f.formulaPhase == Frame::FormulaPhase::Start)
          return requestTerm(f, Frame::FormulaPhase::AfterBoolExtractOperand,
                             form[0]);

        return finish(simp->BVConstEvaluator(
            bm->CreateNode(BOOLEXTRACT, result, form[1])));
      }
      case EQ:
        // An equality over two Real operands belongs with the Real
        // predicates above, not with the bit-vector comparisons it is
        // grouped with here, for the same reason: there is nothing to fold
        // its operands to. Every other equality falls through unchanged.
        if (form.Degree() == 2 &&
            form[0].GetSourceSort().kind() == SourceSort::Kind::Real &&
            form[1].GetSourceSort().kind() == SourceSort::Kind::Real)
        {
          const auto condition_oracle = [this, &owner = owner](const ASTNode& condition) {
            const ASTNode decided = owner.ModelValueOfFormula(condition);
            if (decided == bm->ASTTrue) return true;
            if (decided == bm->ASTFalse) return false;
            throw std::runtime_error(
                "Real ite condition did not evaluate to a Boolean constant");
          };
          bool decided = false;
          if (bm->EvaluateRealPredicate(form, decided, condition_oracle))
            return finish(decided ? ASTTrue : ASTFalse);
          FatalError(" ComputeFormulaUsingModel: "
                     "the exact Real model does not decide this equality",
                     form);
        }
        [[fallthrough]];
      case BVLT:
      case BVLE:
      case BVGT:
      case BVGE:
      case BVSLT:
      case BVSLE:
      case BVSGT:
      case BVSGE:
      case BVUADDO:
      case BVSADDO:
      case BVUMULO:
      case BVSMULO:
      case BVUSUBO:
      case BVSSUBO:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterOperand)
          f.parts.push_back(result);
        else
          f.parts.reserve(form.Degree());

        if (f.i < form.Degree())
          return requestTerm(f, Frame::FormulaPhase::AfterOperand, form[f.i++],
                             false);

        return finish(
            NonMemberBVConstEvaluator(bm, k, f.parts, form.GetValueWidth()));
      }

      case NAND:
      case NOR:
      case NOT:
      case AND:
      case XOR:
      case IFF:
      case IMPLIES:
      case OR:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterOperand)
          f.parts.push_back(result);
        else
          f.parts.reserve(form.Degree());

        if (f.i < form.Degree())
          return requestFormula(f, Frame::FormulaPhase::AfterOperand,
                                form[f.i++]);

        return finish(
            NonMemberBVConstEvaluator(bm, k, f.parts, form.GetValueWidth()));
      }

      case ITE:
      {
        if (f.formulaPhase == Frame::FormulaPhase::Start)
          return requestFormula(f, Frame::FormulaPhase::AfterIteCondition,
                                form[0]);

        if (f.formulaPhase == Frame::FormulaPhase::AfterIteCondition)
        {
          if (ASTTrue == result)
            return requestFormula(
                f, Frame::FormulaPhase::AfterIteSelectedBranch, form[1]);
          else if (ASTFalse == result)
            return requestFormula(
                f, Frame::FormulaPhase::AfterIteSelectedBranch, form[2]);
          else
            FatalError("ComputeFormulaUsingModel: ITE: "
                       "something is wrong with the formula: ",
                       form);
        }

        return finish(result);
      }
      case FP_LEQ:
      case FP_LT:
      case FP_GEQ:
      case FP_GT:
      case FP_EQ:
      case FP_ISNORMAL:
      case FP_ISSUBNORMAL:
      case FP_ISZERO:
      case FP_ISINFINITE:
      case FP_ISNAN:
      case FP_ISNEGATIVE:
      case FP_ISPOSITIVE:
      case FP_SMT_EQ:
      {
        if (f.formulaPhase == Frame::FormulaPhase::AfterFpRewrite ||
            f.formulaPhase == Frame::FormulaPhase::AfterFpBlast)
          return finish(result);

        // An operand must resolve to a constant, as in the float arm of
        // TermToConstTermUsingModel: the read-tolerant flag is on inside the
        // walk, so a float-element array read the solve never constrained
        // comes back as the symbolic READ (case 2 there) rather than a
        // value. Rebuilding the predicate over it is not evaluation -- the
        // blaster would carry the read along, and the same-operand folds
        // below can hand the bare READ back. The read is genuinely
        // unconstrained here, so resolve it to a concrete value.
        if (f.formulaPhase == Frame::FormulaPhase::AfterFpOperand &&
            BVCONST != result.GetKind())
          return requestTerm(f, Frame::FormulaPhase::AfterFpOperandStrict,
                             form[f.i], false);

        if (f.formulaPhase == Frame::FormulaPhase::AfterFpOperand ||
            f.formulaPhase == Frame::FormulaPhase::AfterFpOperandStrict)
        {
          assert(result.GetKind() == BVCONST);
          f.parts.push_back(FloatBlaster::withFormat(
              bm, result, form[f.i].GetExpWidth(), form[f.i].GetSigWidth()));
          f.i++;
        }
        else
        {
          // Rebuild at the node's real arity: the comparisons are binary but
          // the classification predicates are unary.
          f.parts.reserve(form.Degree());
        }

        if (f.i < form.Degree())
          return requestTerm(f, Frame::FormulaPhase::AfterFpOperand, form[f.i]);

        ASTNode temp(bm->CreateNode(k, f.parts));

        // Rebuilding through the simplifying factory may rewrite the predicate
        // rather than return it: constant operands fold to true/false outright,
        // and the same-operand rules fire here because interned constants
        // compare pointer-equal -- fp.leq of a value with itself comes back as
        // (not (fp.isNaN ...)). Whatever came back that is not this operation
        // is a formula; evaluate it, never blast it.
        if (temp.GetKind() != k)
          return requestFormula(f, Frame::FormulaPhase::AfterFpRewrite, temp);

        // One table, the same one the solver's lowering pass uses. temp's
        // operands were re-stamped with their formats above, so it is a
        // well-formed source node and its own sorts say what the formats are.
        ASTNode blasted(FloatBlast::lowerOperation(bm, temp));

        assert(blasted != temp);
        assert(blasted != form);

        return requestFormula(f, Frame::FormulaPhase::AfterFpBlast, blasted);
      }
      case UF_APPLY:
      {
        // A Bool-codomain application reaches the formula walk rather than the
        // term walk; the resolution is otherwise identical to the UF_APPLY arm
        // of stepTerm, which documents it.
        if (f.formulaPhase == Frame::FormulaPhase::AfterOperand)
        {
          f.parts.push_back(result);
          f.i++;
        }
        else
        {
          f.parts.reserve(form.Degree() - 1);
          f.i = 1;
        }

        if (f.i < form.Degree())
          return requestUFActual(f, Frame::FormulaPhase::AfterOperand,
                                 form[f.i]);

        ASTNode value;
        std::string diagnostic;
        if (!UFModel::evaluateApplicationInTerm(bm, owner.getUFTheoryAdapter(),
                                                form, f.parts, value,
                                                diagnostic, &owner))
          throw std::runtime_error("ComputeFormulaUsingModel: " + diagnostic);
        return finish(value);
      }
      default:
        cerr << _kind_names[k];
        FatalError(" ComputeFormulaUsingModel: "
                   "the kind has not been implemented",
                   ASTUndefined);
    }
  }

  /* One step of TermToConstTermUsingModel, which accepts a non-constant term
   * and returns the corresponding constant term with respect to a model.
   */
  StepResult stepTerm(Frame& f)
  {
    assert(f.job == EvalTerm);
    const ASTNode& term = f.n;
    const Kind k = term.GetKind();
    const bool ArrayReadFlag = f.ArrayReadFlag;

    // The tail the arms that run to their end share. Five arms return before
    // reaching it, and three of those record the term's value themselves.
    auto finish = [&](const ASTNode& output)
    {
      assert(ArrayReadFlag || (BVCONST == output.GetKind()));

      // when this flag is false, we should compute the arrayread to a
      // constant. this constant is stored in the counter_example
      // datastructure
      // if (!ArrayReadFlag)
      {
        // Don't memoise a read as its own value. With ArrayReadFlag true, a
        // read with no value in the model is returned unchanged (case 2 above)
        // -- this happens for an unconstrained read, such as the array that
        // totalising introduces for an out-of-range to_ubv/to_sbv. Caching
        // term -> term would put the term in its own value slot, violating the
        // invariant the lookups rely on: a later lookup then trips the "stored
        // as-is" fatal error, or leaves the read unresolved and non-constant.
        // Skipping the self-entry lets that later lookup fall through to the
        // documented arbitrary completion.
        if (term != output)
          CounterExampleMap[term] = output;
      }

      // cerr << "Output to TermToConstTermUsingModel: " << output << endl;
      result = output;
      return StepResult::Finished;
    };

    if (f.termPhase == Frame::TermPhase::PreparedRecordedValue)
      return requestTerm(f, Frame::TermPhase::AfterRecordedValue, f.entry,
                         ArrayReadFlag);

    if (f.termPhase == Frame::TermPhase::Start &&
        fpEncodedEvaluationDepth == 0 &&
        (is_FP_kind(k) || isFpIndexedArrayAccess(term)))
    {
      // FP source operations are evaluated through the solve-owned lowering
      // context. This is deliberately before the target-language switch below:
      // counterexample evaluation must not maintain a second implementation of
      // totalisation, operand reconstruction, and SymFPU lowering.
      const ASTNode encoded = requireFpEncodingContext().encodeForModel(term);
      if (encoded == term && is_FP_kind(k))
        FatalError("floating-point model encoding made no progress: ", term);

      // The invariant this arm exists to hold: *a float's model value is its
      // canonical carrier*. A float symbol's raw model bits are whichever NaN
      // payload the SAT solver happened to pick, and the solve compared
      // pack(unpack(x)); the two agree on everything except the payload, which
      // is exactly what an array index distinguishes. So any node the encoding
      // pass rewrote must be evaluated through that rewrite and never through
      // its raw bits.
      //
      // Whether a rewrite was needed is the pass's answer to give, not ours:
      // an access whose indexes are all already canonical comes back unchanged
      // and falls through to the ordinary switch below.
      if (encoded != term)
      {
        // The lowered DAG retains source-sort metadata on carrier reads and
        // leaves. Keep the entire evaluation below here in target mode so a
        // nested read-over-write cannot mistake that metadata for a fresh
        // source boundary and canonicalise it repeatedly. The scope ends
        // when this frame is dropped, which is where the guard the recursive
        // version held across the call to itself ended.
        f.fpScope.activate(fpEncodedEvaluationDepth);
        return requestTerm(f, Frame::TermPhase::AfterEncodedValue, encoded,
                           ArrayReadFlag);
      }
    }

    // The value the model already records for this term is the answer, and
    // the map already holds it.
    if (f.termPhase == Frame::TermPhase::AfterRecordedValue)
      return StepResult::Finished;

    if (f.termPhase == Frame::TermPhase::AfterEncodedValue)
    {
      const ASTNode value = result;
      if (term != value)
        CounterExampleMap[term] = value;
      result = value;
      return StepResult::Finished;
    }

    if (f.termPhase == Frame::TermPhase::AfterDefinition)
      return StepResult::Finished;

    // A Real term is answered by the Real model and by nothing below: it has
    // no carrier, so every arm of the switch that reaches for a width or a
    // zero constant is fatal on one -- which is what a Real symbol used as an
    // uninterpreted function's argument met, the walk descending into the
    // application to resolve its arguments.
    //
    // The counterpart of the Real arms in stepFormula. Deliberately not
    // routed through finish(), which asserts a BVCONST, and deliberately not
    // memoised into CounterExampleMap: that map is read as bit patterns, and
    // the Real model is the stable authority for these anyway.
    if (term.GetSourceSort().kind() == SourceSort::Kind::Real)
    {
      // A scalar-only UF solve need not install an arithmetic model. Exact
      // constants still denote themselves when used as function arguments.
      if (k == REAL_CONST)
      {
        result = term;
        return StepResult::Finished;
      }
      ASTNode value;
      bool valued = false;
      {
        ScopedFpSourceEvaluation source(fpEncodedEvaluationDepth);
        valued = bm->RealModelValueNode(term, value);
      }
      if (valued)
      {
        result = value;
        return StepResult::Finished;
      }
      throw std::runtime_error("TermToConstTermUsingModel: "
                               "the exact Real model does not value this term");
    }

    switch (k)
    {
      case BVCONST:
        return finish(term);
      case SYMBOL:
      {
        if (term.GetType() == ARRAY_TYPE)
        {
          result = term;
          return StepResult::Finished;
        }
        // Has been simplified out and can take any value. A RoundingMode's
        // 5-bit representation has 27 junk patterns, though, so complete that
        // sort with a real value rather than the ordinary all-zero default,
        // and a declared sort with one of the elements it was certified to
        // have, if it was.
        return finish(bm->isRoundingModeSortedTerm(term)
                          ? defaultRoundingMode()
                          : bm->declaredSortValue(
                                term.GetSourceSort(),
                                bm->CreateZeroConst(term.GetValueWidth())));
      }
      case READ:
      {
        const ASTNode& arrName = term[0];
        const ASTNode& index = term[1];

        // Which of the four shapes of read this frame is walking is settled
        // when it starts, and its phase says which from then on -- so each
        // gate below is asked exactly once, as it was.
        if (f.termPhase == Frame::TermPhase::Start)
        {
          if (0 == arrName.GetIndexWidth())
          {
            FatalError("TermToConstTermUsingModel: "
                       "array has 0 index width: ",
                       arrName);
          }

          // An array symbol that equality propagation substituted away is
          // defined by its array-typed counterexample entry. The vanished
          // symbol has no read abstraction in the solve, so evaluate a read
          // through its definition instead. Copy the definition before the
          // nested evaluation, which may restore the whole map.
          if (SYMBOL == arrName.GetKind())
          {
            const ASTNodeMap::const_iterator sub =
                CounterExampleMap.find(arrName);
            if (sub != CounterExampleMap.end() &&
                ARRAY_TYPE == sub->second.GetType())
            {
              const ASTNode definition = sub->second;
              const ASTNode throughDefinition =
                  bm->CreateTerm(READ, term.GetValueWidth(), definition, index);
              return requestTerm(f, Frame::TermPhase::AfterDefinition,
                                 throughDefinition, ArrayReadFlag);
            }
          }

          // With array equality active, every read in the solve is
          // evaluated through its read-abstraction variable -- never by
          // expanding its write chain against the model. The consistency
          // checker, not the model-side expander, is the authority for
          // these reads: the abstraction variable holds whatever the SAT
          // solver assigned, and any disagreement with the array axioms is
          // exactly what the checker turns into a lemma.
          //
          // An owned read with no recorded abstraction variable was
          // simplified out of the formula before solving; it is evaluated
          // from the certified array contents instead: the recorded
          // observation at the concrete index if one exists at this level,
          // else the concrete write-hit value, else descend into the base
          // array, defaulting to zero. This agrees with every recorded
          // access whenever the checker certifies the candidate.
          ExtensionalityContext* ext = bm->getExtensionalityIfAny();
          if (ext != NULL && ext->active() && ext->arrayGraphFrozen() &&
              ext->ownsArray(arrName))
            return requestTerm(f, Frame::TermPhase::AfterCellIndex, index,
                               false);

          if (WRITE == arrName.GetKind()) // READ over a WRITE
            return requestExpansion(f, Frame::TermPhase::AfterExpansion, term,
                                    ArrayReadFlag);

          if (ITE == arrName.GetKind()) // READ over an ITE
            return requestTerm(f, Frame::TermPhase::AfterReadIteIndex, index,
                               ArrayReadFlag);

          const ASTNodeMap::const_iterator recorded =
              CounterExampleMap.find(index);
          if (recorded != CounterExampleMap.end())
          {
            // Copy out of the map before the nested evaluation, which may
            // restore the map by whole-map assignment.
            const ASTNode indexEntry = recorded->second;
            return requestTerm(f, Frame::TermPhase::AfterReadIndex, indexEntry,
                               ArrayReadFlag);
          }
          // index does not have a const value in the
          // CounterExampleMap. compute it.
          return requestTerm(f, Frame::TermPhase::AfterReadIndex, index,
                             ArrayReadFlag);
        }

        // The walk down an owned array for the cell the model gives it. Every
        // turn of it but the last suspends, so what was a loop is the
        // sequence of resumes into the turn below.
        if (f.termPhase == Frame::TermPhase::AfterCellValue ||
            f.termPhase == Frame::TermPhase::AfterCellWrittenValue)
        {
          CounterExampleMap[term] = result;
          return StepResult::Finished;
        }

        if (f.termPhase == Frame::TermPhase::AfterCellIndex ||
            f.termPhase == Frame::TermPhase::AfterCellWriteIndex ||
            f.termPhase == Frame::TermPhase::AfterCellIteCondition)
        {
          if (f.termPhase == Frame::TermPhase::AfterCellIndex)
          {
            f.index = result;
            f.cursor = arrName;
          }
          else if (f.termPhase == Frame::TermPhase::AfterCellWriteIndex)
          {
            if (result == f.index)
              return requestTerm(f, Frame::TermPhase::AfterCellWrittenValue,
                                 f.cursor[2], false);
            f.cursor = f.cursor[0];
          }
          else
          {
            if (result == ASTTrue)
              f.cursor = f.cursor[1];
            else if (result == ASTFalse)
              f.cursor = f.cursor[2];
            else
              FatalError("array-equality: an owned array if-then-else "
                         "condition has no concrete model value",
                         f.cursor[0]);
          }

          NodeFactory* hf = bm->hashingNodeFactory;
          const ASTNode key =
              hf->CreateTerm(READ, f.cursor.GetValueWidth(), f.cursor, f.index);
          ASTNodeMap::const_iterator cit = CounterExampleMap.find(key);
          if (cit != CounterExampleMap.end())
          {
            const ASTNode val = cit->second;
            if (BVCONST != val.GetKind())
              return requestTerm(f, Frame::TermPhase::AfterCellValue, val,
                                 false);
            CounterExampleMap[term] = val;
            result = val;
            return StepResult::Finished;
          }
          if (WRITE == f.cursor.GetKind())
            return requestTerm(f, Frame::TermPhase::AfterCellWriteIndex,
                               f.cursor[1], false);
          if (ITE == f.cursor.GetKind() && f.cursor.GetType() == ARRAY_TYPE)
            return requestFormula(f, Frame::TermPhase::AfterCellIteCondition,
                                  f.cursor[0]);

          // base array with no observation
          const ASTNode val = defaultCellValue(f.cursor);
          CounterExampleMap[term] = val;
          result = val;
          return StepResult::Finished;
        }

        if (f.termPhase == Frame::TermPhase::AfterExpansion)
        {
          if (result == term)
          {
            FatalError("TermToConstTermUsingModel: "
                       "Read_Over_Write term must be expanded "
                       "into an ITE",
                       term);
          }
          return requestTerm(f, Frame::TermPhase::AfterExpandedValue, result,
                             ArrayReadFlag);
        }

        if (f.termPhase == Frame::TermPhase::AfterExpandedValue)
        {
          assert(ArrayReadFlag || (BVCONST == result.GetKind()));
          return StepResult::Finished;
        }

        if (f.termPhase == Frame::TermPhase::AfterReadIteIndex)
        {
          // The "then" and "else" branch are arrays.
          f.index = result;
          // Get the truth value.
          return requestFormula(f, Frame::TermPhase::AfterReadIteCondition,
                                arrName[0]);
        }

        if (f.termPhase == Frame::TermPhase::AfterReadIteCondition)
        {
          const unsigned int wid = arrName.GetValueWidth();
          if (ASTTrue == result)
            return requestTerm(f, Frame::TermPhase::AfterReadIteSelectedBranch,
                               bm->CreateTerm(READ, wid, arrName[1], f.index),
                               ArrayReadFlag);
          else if (ASTFalse == result)
            return requestTerm(f, Frame::TermPhase::AfterReadIteSelectedBranch,
                               bm->CreateTerm(READ, wid, arrName[2], f.index),
                               ArrayReadFlag);
          else
          {
            FatalError(" TermToConstTermUsingModel: termITE: "
                       "cannot compute ITE conditional against model: ",
                       term);
          }
        }

        if (f.termPhase == Frame::TermPhase::AfterReadIteSelectedBranch)
        {
          assert(ArrayReadFlag || (BVCONST == result.GetKind()));
          return StepResult::Finished;
        }

        if (f.termPhase == Frame::TermPhase::AfterReadIndex)
        {
          f.entry =
              bm->CreateTerm(READ, arrName.GetValueWidth(), arrName, result);
          // modelentry is now an arrayread over a constant index
          BVTypeCheck(f.entry);

          // if a value exists in the CounterExampleMap then return it
          const ASTNodeMap::const_iterator recorded =
              CounterExampleMap.find(f.entry);
          if (recorded != CounterExampleMap.end())
          {
            const ASTNode modelentryValue = recorded->second;
            return requestTerm(f, Frame::TermPhase::AfterReadValue,
                               modelentryValue, ArrayReadFlag);
          }

          if (ArrayReadFlag)
          {
            // return the array read over a constantindex
            return finish(f.entry);
          }

          {
            // Has been simplified out, so any value will do -- but only one
            // value agrees with the model that is published. With array
            // equality enabled the model surface prints a total
            // interpretation per array, and this is a cell of it that no
            // observation covers, so it is the completion or nothing.
            // Inventing something else makes evaluation disagree with every
            // other reader: an array equality evaluates false through its
            // lowering's reads while the printed arrays are identical, which
            // is the disagreement the post-solve audit trips on -- and,
            // unaudited, a (get-model) that falsifies the query it answered
            // sat. Both of this arm's former answers were such an invention:
            // all-ones for a bitvector cell the printer filled with zero,
            // and RNE for a RoundingMode cell that ReadUsingModel and the
            // checker were still completing with all-zero bits.
            //
            // Memoising the invented value instead cannot close that gap.
            // Model queries run inside a scope that restores the
            // counterexample map afterwards, so the entry is rolled back
            // and the next reader invents the value again against a model
            // that never recorded it. Agreeing with the completion the rest
            // of the model already uses needs no bookkeeping at all.
            //
            // This used to be gated on enable_array_equality, to keep the
            // historical all-one completion where the extension was off. It
            // cannot be: the printer prints one total interpretation per array
            // whatever the option says, so an all-one cell under
            // `array-equality off` published a model that contradicted itself
            // -- (get-value (a (select a #x0))) answering
            //
            //   ( |a| ((as const (Array (_ BitVec 4) (_ BitVec 6))) #b000000) )
            //   ( (select |a| #x0)  #b111111 )
            //
            // in one reply. `auto` reached it too, on any array logic the
            // logic table does not list (QF_ABV among them), so it was the
            // default behaviour and not an opt-in.
            return finish(defaultCellValue(arrName));
          }
        }

        return finish(result); // Frame::TermPhase::AfterReadValue
      }
      case ITE:
      {
        if (f.termPhase == Frame::TermPhase::Start)
          return requestFormula(f, Frame::TermPhase::AfterIteCondition,
                                term[0]);

        if (f.termPhase == Frame::TermPhase::AfterIteCondition)
        {
          if (ASTTrue == result)
            return requestTerm(f, Frame::TermPhase::AfterIteSelectedBranch,
                               term[1], ArrayReadFlag);
          else if (ASTFalse == result)
            return requestTerm(f, Frame::TermPhase::AfterIteSelectedBranch,
                               term[2], ArrayReadFlag);
          else
          {
            FatalError(" TermToConstTermUsingModel: termITE: cannot "
                       "compute ITE conditional against model: ",
                       term);
          }
        }

        return finish(result);
      }
      case UF_APPLY:
      {
        // Child 0 is the declaration identity, which is not a value; children
        // 1.. are the actuals. Evaluate each actual to a constant -- a Bool
        // one through the formula walk, as everywhere else -- then resolve the
        // application against the certified model. Reaching here at all means
        // the application sits inside a larger term, so refusing is not an
        // option: the enclosing operator needs a constant operand. UFModel
        // completes an application the solve never reached through the
        // certified function seed rather than failing.
        if (f.termPhase == Frame::TermPhase::AfterOperand)
        {
          f.parts.push_back(result);
          f.i++;
        }
        else
        {
          f.parts.reserve(term.Degree() - 1);
          f.i = 1;
        }

        if (f.i < term.Degree())
          return requestUFActual(f, Frame::TermPhase::AfterOperand,
                                 term[f.i]);

        ASTNode value;
        std::string diagnostic;
        if (!UFModel::evaluateApplicationInTerm(bm, owner.getUFTheoryAdapter(),
                                                term, f.parts, value,
                                                diagnostic, &owner))
          throw std::runtime_error("TermToConstTermUsingModel: " + diagnostic);
        return finish(value);
      }
      default:
      {
        // NonMemberBVConstEvaluator below needs every child to be a constant.
        // With ArrayReadFlag set, a read with no value in the model comes back
        // as a symbolic READ over the array (case 2 above) rather than a
        // constant -- this happens for the unconstrained array that totalising
        // introduces for an out-of-range to_ubv/to_sbv, reached here when the
        // enclosing ITE selects the unspecified branch and it feeds an ordinary
        // bit-vector operation. Its value is genuinely arbitrary, so resolve it
        // to a concrete constant rather than hand a non-constant to the
        // evaluator (which cannot read arrays and would abort on the array
        // symbol).
        if (f.termPhase == Frame::TermPhase::AfterOperand &&
            BVCONST != result.GetKind())
          return requestTerm(f, Frame::TermPhase::AfterOperandStrict, term[f.i],
                             false);

        if (f.termPhase == Frame::TermPhase::AfterOperand ||
            f.termPhase == Frame::TermPhase::AfterOperandStrict)
        {
          ASTNode ff = result;
          // A floating-point operand comes back as a bare bit-vector:
          // TermToConstTermUsingModel strips the format off every result it
          // returns. NonMemberBVConstEvaluator lowers through FloatBlast,
          // which reads each operand's format off its source sort, so restore
          // each float operand's own format here -- the same reattachment the
          // FP-predicate arm of ComputeFormulaUsingModel makes before rebuilding
          // a predicate. Non-float operands (bit-vectors, rounding modes) keep
          // their bare form.
          if (term[f.i].GetType() == FLOATINGPOINT_TYPE)
            ff = FloatBlaster::withFormat(bm, ff, term[f.i].GetExpWidth(),
                                          term[f.i].GetSigWidth());
          f.parts.push_back(ff);
          f.i++;
        }
        else
          f.parts.reserve(term.Degree());

        if (f.i < term.Degree())
          return requestTerm(f, Frame::TermPhase::AfterOperand, term[f.i],
                             ArrayReadFlag);

        return finish(
            NonMemberBVConstEvaluator(bm, k, f.parts, term.GetValueWidth()));
      }
    }
  }

  // One step of Expand_ReadOverWrite_UsingModel, which expands
  // read-over-write by evaluating (readIndex=writeIndex) for every writeindex
  // until, either it evaluates to TRUE or all (readIndex=writeIndex) evaluate
  // to FALSE.
  StepResult stepExpand(Frame& f)
  {
    assert(f.job == EvalExpand);
    const ASTNode& term = f.n;
    const bool arrayread_flag = f.ArrayReadFlag;

    // memoize
    auto finish = [&](const ASTNode& output)
    {
      CounterExampleMap[term] = output;
      result = output;
      return StepResult::Finished;
    };

    if (f.expansionPhase == Frame::ExpansionPhase::PreparedRecordedValue)
      return requestTerm(f, Frame::ExpansionPhase::AfterRecordedValue, f.entry,
                         arrayread_flag);

    if (f.expansionPhase == Frame::ExpansionPhase::Start)
      return requestTerm(f, Frame::ExpansionPhase::AfterReadIndex, term[1],
                         false);

    // The value the model already records for this read is the answer, and
    // the map already holds it.
    if (f.expansionPhase == Frame::ExpansionPhase::AfterRecordedValue)
      return StepResult::Finished;

    if (f.expansionPhase == Frame::ExpansionPhase::AfterWrittenValue ||
        f.expansionPhase == Frame::ExpansionPhase::AfterPushedRead)
      return finish(result);

    // iteratively expand read-over-write, and evaluate against the
    // model at every iteration
    if (f.expansionPhase == Frame::ExpansionPhase::AfterReadIndex)
    {
      f.index = result;
      f.cursor = term[0];
    }
    else // Frame::ExpansionPhase::AfterWriteIndex
    {
      if (result == f.index)
      {
        // found the write-value. return it
        return requestTerm(f, Frame::ExpansionPhase::AfterWrittenValue,
                           f.cursor[2], false);
      }

      f.cursor = f.cursor[0];
      if (WRITE != f.cursor.GetKind())
      {
        const unsigned int width = term.GetValueWidth();
        return requestTerm(f, Frame::ExpansionPhase::AfterPushedRead,
                           bm->CreateTerm(READ, width, f.cursor, f.index),
                           arrayread_flag);
      }
    }

    return requestTerm(f, Frame::ExpansionPhase::AfterWriteIndex, f.cursor[1],
                       false);
  }

public:
  explicit EvaluationDriver(AbsRefine_CounterExample& owner)
      : owner(owner), ASTTrue(owner.ASTTrue), ASTFalse(owner.ASTFalse),
        ASTUndefined(owner.ASTUndefined),
        CounterExampleMap(owner.CounterExampleMap),
        ComputeFormulaMap(owner.ComputeFormulaMap), bm(owner.bm),
        simp(owner.simp),
        fpEncodedEvaluationDepth(owner.fpEncodedEvaluationDepth)
  {
  }

  ASTNode run(const Job job, const ASTNode& top, const bool topArrayReadFlag)
  {
    result = ASTNode();
    stack.clear();

    // Most model expressions are shallow. Keep their frontier contiguous and
    // preallocate the common case; a request may move the current frame, so
    // every step returns immediately after one.
    if (job == EvalFormula)
    {
      Frame first(top, topArrayReadFlag, Frame::FormulaPhase::Start);
      if (!prepare(EvalFormula, top, first))
        return result;
      stack.reserve(8);
      stack.push_back(std::move(first));
    }
    else if (job == EvalTerm)
    {
      Frame first(top, topArrayReadFlag, Frame::TermPhase::Start);
      if (!prepare(EvalTerm, top, first))
        return result;
      stack.reserve(8);
      stack.push_back(std::move(first));
    }
    else
    {
      Frame first(top, topArrayReadFlag, Frame::ExpansionPhase::Start);
      if (!prepare(EvalExpand, top, first))
        return result;
      stack.reserve(8);
      stack.push_back(std::move(first));
    }

    while (true)
    {
      Frame& current = stack.back();

      StepResult stepResult = StepResult::Finished;
      switch (current.job)
      {
        case EvalFormula:
          do
            stepResult = stepFormula(current);
          while (stepResult == StepResult::Redispatch);
          break;
        case EvalTerm:
          do
            stepResult = stepTerm(current);
          while (stepResult == StepResult::Redispatch);
          break;
        case EvalExpand:
          do
            stepResult = stepExpand(current);
          while (stepResult == StepResult::Redispatch);
          break;
      }

      if (stepResult == StepResult::Pushed)
        continue;
      assert(stepResult == StepResult::Finished);

      // Dropping the frame is what lowers a float encoding's evaluation depth,
      // so it happens before the answer is handed up -- exactly where the scope
      // guard used to end. A term's answer is then put into the plain
      // bit-vector spelling, which is what the wrapper around the recursive
      // evaluator did to everything it returned.
      const bool wasTerm = (current.job == EvalTerm);
      stack.pop_back();
      if (wasTerm)
        result = plainModelCarrier(bm, result);

      if (stack.empty())
        return result;
    }
  }
};

ASTNode AbsRefine_CounterExample::evaluate(const Job job, const ASTNode& top,
                                           const bool topArrayReadFlag)
{
  return EvaluationDriver(*this).run(job, top, topArrayReadFlag);
}

// FUNCTION: accepts a non-constant term, and returns the
// corresponding constant term with respect to a model.
//
// term READ(A,i) is treated as follows:
//
// 1. If (the boolean variable 'ArrayReadFlag' is true && ArrayRead
// 1. has value in counterexample), then return the value of the
// 1. arrayread.
//
// 2. If (the boolean variable 'ArrayReadFlag' is true && ArrayRead
// 2. doesn't have value in counterexample), then return the
// 2. arrayread itself (normalized such that arrayread has a constant
// 2. index)
//
// 3. If (the boolean variable 'ArrayReadFlag' is false) && ArrayRead
// 3. has a value in the counterexample then return the value of the
// 3. arrayread.
//
// 4. If (the boolean variable 'ArrayReadFlag' is false) && ArrayRead
// 4. doesn't have a value in the counterexample then complete it with an
// 4. arbitrary concrete value. RoundingMode reads use RNE, because junk
// 4. patterns in their 5-bit carrier are not values of that sort.
ASTNode AbsRefine_CounterExample::TermToConstTermUsingModel(const ASTNode& term,
                                                            bool ArrayReadFlag)
{
  return evaluate(EvalTerm, term, ArrayReadFlag);
}

// Expands read-over-write by evaluating (readIndex=writeIndex) for
// every writeindex until, either it evaluates to TRUE or all
//(readIndex=writeIndex) evaluate to FALSE
ASTNode
AbsRefine_CounterExample::Expand_ReadOverWrite_UsingModel(const ASTNode& term,
                                                          bool arrayread_flag)
{
  return evaluate(EvalExpand, term, arrayread_flag);
}

/* FUNCTION: accepts a non-constant formula, and checks if the
 * formula is ASTTrue or ASTFalse w.r.t to a model
 */
ASTNode AbsRefine_CounterExample::ComputeFormulaUsingModel(const ASTNode& form)
{
  return evaluate(EvalFormula, form, true);
}

void AbsRefine_CounterExample::CheckCounterExample(
    bool t, const ASTNode& checked_input)
{
  // input is valid, no counterexample to check
  if (bm->ValidFlag)
    return;

  // t is true if SAT solver generated a counterexample, else it is false
  if (!t)
    FatalError("CheckCounterExample: "
               "No CounterExample to check",
               ASTUndefined);
  // Check the exact semantic root used by this solve. TopLevelSTP has already
  // totalised its floating-point operations and CallSAT_ResultCheck has kept
  // this root aligned with solve-boundary array-equality lowering; rebuilding
  // the check from the manager's parsed assertions would lose both facts.
  if (bm->UserFlags.stats_flag)
    std::cerr << "checking counterexample\n";

  if (debug_counterexample)
    cerr << "checking " << checked_input;

  // Drop the formula memo first. Its entries were produced while the
  // model was still being assembled -- before the array-equality
  // consistency check published its certified observations, in an
  // active solve -- and reusing them would let this check confirm the
  // answer with the very values it is supposed to be re-deriving. What
  // is deliberately kept is CounterExampleMap: that is the model, not a
  // cache of conclusions about it.
  ClearComputeFormulaMap();

  if (ASTFalse == ComputeFormulaUsingModel(checked_input))
    FatalError("CheckCounterExample:counterexample bogus: "
               "the submitted query evaluates to FALSE under the "
               "counterexample: NOT OK",
               checked_input);

  // The walk above resolves each opaque array equality through its
  // recorded lowering, so it re-derives the Boolean skeleton but takes
  // the equalities themselves on trust. Ask the other half of the
  // question here: does the model that is about to be printed give the
  // equalities the values the solver assigned them?
  // Deliberately not gated on active(): an equality lowering solved
  // outright -- a write chain against its own base, or a reflexive fold
  // -- mints no record, so there is nothing active to gate on, and it
  // is exactly the case with no consistency checker behind it.
  ExtensionalityContext* ext = bm->getExtensionalityIfAny();
  if (ext != NULL && ext->enabled())
  {
    const char* reason = ext->recheckCertifiedEqualities(this);
    if (reason != NULL)
      FatalError(reason);
  }
}

// Asking the model a question must not change it. Evaluation memoises,
// and where it cannot account for a read it invents a value and records
// it -- so a question would otherwise leave cells behind that the model
// printer and the API's model then report as part of the answer. Both
// public query entry points roll the model back to what it was; the
// invented values are deterministic, so anything that needs one again gets
// the same one.
namespace
{
class ModelQuery
{
  ASTNodeMap& cells;
  ASTNodeMap& formulas;
  const ASTNodeMap savedCells;
  const ASTNodeMap savedFormulas;

public:
  ModelQuery(ASTNodeMap& c, ASTNodeMap& f)
      : cells(c), formulas(f), savedCells(c), savedFormulas(f)
  {
  }
  ~ModelQuery()
  {
    cells = savedCells;
    formulas = savedFormulas;
  }
  ModelQuery(const ModelQuery&) = delete;
  ModelQuery& operator=(const ModelQuery&) = delete;
};
} // namespace

// See the header.
void AbsRefine_CounterExample::CollectArrayNodes(const ASTNode& arrayTerm,
                                                 ASTNodeSet& out) const
{
  ASTVec pending(1, arrayTerm);
  while (!pending.empty())
  {
    const ASTNode n = pending.back();
    pending.pop_back();
    if (!out.insert(n).second)
      continue;
    if (WRITE == n.GetKind())
      pending.push_back(n[0]);
    else if (ITE == n.GetKind() && ARRAY_TYPE == n.GetType())
    {
      pending.push_back(n[1]);
      pending.push_back(n[2]);
    }
    else if (SYMBOL == n.GetKind())
    {
      // A substituted-away symbol's cells live against its definition.
      const ASTNodeMap::const_iterator sub = CounterExampleMap.find(n);
      if (sub != CounterExampleMap.end() &&
          ARRAY_TYPE == sub->second.GetType())
        pending.push_back(sub->second);
    }
  }
}

// See the header. RNE -- the same choice cvc5 makes, and IEEE 754's
// default rounding direction.
ASTNode AbsRefine_CounterExample::defaultRoundingMode() const
{
  return bm->CreateBVConst(5, symbolic_fp::ROUND_NEAREST_TIES_TO_EVEN);
}

// See the header.
ASTNode
AbsRefine_CounterExample::completeRoundingMode(const ASTNode& carrier) const
{
  if (carrier.GetKind() != BVCONST || carrier.GetValueWidth() != 5)
    FatalError("a RoundingMode carrier is not a five-bit constant: ", carrier);

  // roundingModeName answers NULL for exactly the patterns that name no
  // mode -- the printers' own test for a carrier they can spell.
  if (printer::roundingModeName(carrier.GetUnsignedConst()) != NULL)
    return carrier;
  return defaultRoundingMode();
}

// See the header. Zero bits is +0.0 for a float element and a perfectly
// ordinary bitvector otherwise, so the only sort needing its own answer
// is RoundingMode, whose one-hot encoding leaves all-zero denoting
// nothing at all; the value is a don't-care, so what matters is that
// every site takes it from here and none of them invents its own.
//
// That includes the API, which fills a published array's unobserved cells
// with every bit set under model-array-fill = ones, for a bit-vector element
// only. The check that accepts a candidate reads such cells through here, so
// answering zero to it while the API publishes all-ones certified one model
// and published another.
ASTNode AbsRefine_CounterExample::defaultCellValue(const ASTNode& arrayTerm)
{
  ASTNode completed;
  if (arrayCompletion(arrayTerm, completed))
    return completed;
  if (bm->arrayHasRmElement(arrayTerm))
    return defaultRoundingMode();
  const SourceSort sort = arrayTerm.GetSourceSort();
  if (bm->UserFlags.model_array_fill_ones &&
      sort.kind() == SourceSort::Kind::Array &&
      sort.element().kind() == SourceSort::Kind::BitVector)
    return bm->CreateMaxConst(arrayTerm.GetValueWidth());
  const ASTNode zero = bm->CreateZeroConst(arrayTerm.GetValueWidth());
  return sort.kind() == SourceSort::Kind::Array
             ? bm->declaredSortValue(sort.element(), zero)
             : zero;
}

void AbsRefine_CounterExample::setArrayCompletions(
    const std::map<ASTNode, ASTNode>& completions)
{
  arrayCompletions = completions;
}

bool AbsRefine_CounterExample::indexesCoverSort(
    const SourceSort& index, unsigned width,
    const std::set<ASTNode>& indexes) const
{
  if (const std::set<ASTNode>* domain = bm->declaredSortDomain(index))
  {
    for (const ASTNode& element : *domain)
      if (indexes.find(element) == indexes.end())
        return false;
    return true;
  }
  return ExtChecker::indexValueCount(index, width) <= indexes.size();
}

// See the header. The base the array term is built over -- a write chain's
// unobserved cells are its base's, a substituted symbol's are its
// definition's, an if-then-else's are the selected branch's -- is a
// constant array (its default, evaluated under the model like any other
// term) or an array the checker connected to one (the published
// completion); anything else has no completion of its own.
bool AbsRefine_CounterExample::arrayCompletion(const ASTNode& array,
                                               ASTNode& out)
{
  const ASTNode base = BaseUnderModel(array);
  if (base.GetKind() == CONST_ARRAY)
  {
    out = plainBitVectorConstant(bm, TermToConstTermUsingModel(base[0], false));
    return true;
  }
  const std::map<ASTNode, ASTNode>::const_iterator it =
      arrayCompletions.find(base);
  if (it == arrayCompletions.end())
    return false;
  out = it->second;
  return true;
}

// See the header. This is the walk the read path already performs for
// an array the extensionality checker owns, lifted out so that it can
// be asked about any array term, including one from a solve that never
// owned anything.
void AbsRefine_CounterExample::CollectModelCells(const ASTNodeSet& arrays,
                                                 ModelCells& out)
{
  for (ASTNodeMap::const_iterator it = CounterExampleMap.begin();
       it != CounterExampleMap.end(); ++it)
  {
    if (READ != it->first.GetKind() || !it->first[1].isConstant() ||
        arrays.find(it->first[0]) == arrays.end())
      continue;
    const std::pair<ASTNode, ASTNode> key(
        it->first[0], plainBitVectorConstant(bm, it->first[1]));
    // One cell recorded under both spellings of its index must not
    // become two entries; the records agree, being the same cell.
    if (out.find(key) == out.end())
      out[key] = it->second;
  }
}

ASTNode AbsRefine_CounterExample::ReadUsingModel(const ASTNode& arrayTerm,
                                                 const ASTNode& concreteIndex,
                                                 const ModelCells& cells)
{
  ASTNode level = arrayTerm;
  while (true)
  {
    const ModelCells::const_iterator recorded =
        cells.find(std::make_pair(level, concreteIndex));
    if (recorded != cells.end())
      return BVCONST == recorded->second.GetKind()
                 ? recorded->second
                 : TermToConstTermUsingModel(recorded->second, false);

    if (WRITE == level.GetKind())
    {
      // Stepping over the write is a claim that the two indexes address
      // different cells, so it is asked on bits.
      if (!constantsDenoteDifferentValues(
              TermToConstTermUsingModel(level[1], false), concreteIndex))
        return TermToConstTermUsingModel(level[2], false);
      level = level[0];
      continue;
    }

    if (ITE == level.GetKind() && ARRAY_TYPE == level.GetType())
    {
      const ASTNode cond = ComputeFormulaUsingModel(level[0]);
      if (ASTTrue == cond)
        level = level[1];
      else if (ASTFalse == cond)
        level = level[2];
      else
        FatalError("ReadUsingModel: an array if-then-else condition has no "
                   "truth value in the model",
                   level[0]);
      continue;
    }

    // A symbol equality propagation substituted away holds exactly what
    // its definition holds.
    if (SYMBOL == level.GetKind())
    {
      const ASTNodeMap::const_iterator sub = CounterExampleMap.find(level);
      if (sub != CounterExampleMap.end() &&
          ARRAY_TYPE == sub->second.GetType())
      {
        level = sub->second;
        continue;
      }
    }

    // A base array the model records nothing for at this index. It
    // holds what the printer fills it with.
    return defaultCellValue(level);
  }
}

// See the header. The one restriction, in one place.
//
// A float-indexed array is answerable, but only through the solve's own
// encoding context: the solve canonicalises float indexes and records
// the model against the lowered carrier access, so the operands must be
// lowered the same way before the walk can find a cell. Without that
// context -- outside a solve, or in a unit fixture that never made one
// -- the question cannot be put.
bool AbsRefine_CounterExample::arrayEqualityIsModelDecidable(
    const ASTNode& arrayTerm) const
{
  const SourceSort sort = arrayTerm.GetSourceSort();
  return sort.kind() != SourceSort::Kind::Array ||
         !sort.index().usesFloatingPointTheory() || fpEncodingContext != NULL;
}

bool AbsRefine_CounterExample::ArraysEqualUsingModel(const ASTNode& left,
                                                     const ASTNode& right)
{
  if (left == right)
    return true;

  ModelQuery unchanged(CounterExampleMap, ComputeFormulaMap);

  // Two floating-point sorts, two independent problems; an array can
  // have either, both, or neither.
  //
  // A float *element* changes only the comparison: cells are compared
  // for the same value rather than the same bits, because NaN is one
  // value with many packings. The walk is unaffected.
  //
  // A float *index* changes where the cells are. The solve canonicalises
  // those indexes and records the model against the lowered carrier
  // access, so the operands have to be lowered the same way before a
  // cell can be found at all. Stay in encoded mode from there for the
  // reason the term evaluator gives where it does the same: the lowered
  // DAG keeps its source-sort metadata, and a nested access would
  // otherwise be taken for a fresh source boundary and canonicalised
  // again.
  SourceSort elementSort = SourceSort::unknown();
  bool encode = false;
  {
    const SourceSort arraySort = left.GetSourceSort();
    if (arraySort.kind() == SourceSort::Kind::Array)
    {
      elementSort = arraySort.element();
      encode = fpEncodingContext != NULL && fpEncodedEvaluationDepth == 0 &&
               arraySort.index().usesFloatingPointTheory();
    }
  }
  const ASTNode lowered_left =
      encode ? requireFpEncodingContext().encodeForModel(left) : left;
  const ASTNode lowered_right =
      encode ? requireFpEncodingContext().encodeForModel(right) : right;
  ScopedFpEncodedEvaluation evaluating;
  if (encode)
    evaluating.activate(fpEncodedEvaluationDepth);
  if (lowered_left == lowered_right)
    return true;

  ASTNodeSet arrays;
  CollectArrayNodes(lowered_left, arrays);
  CollectArrayNodes(lowered_right, arrays);
  ModelCells cells;
  CollectModelCells(arrays, cells);

  // Every cell the model records against one of those arrays, plus every
  // index a write in either term writes to -- a write's own cell need
  // not be recorded, and stepping over it is exactly what makes the
  // array above it differ from the one below.
  //
  // Both sources are already normalised, and both have to be: an index
  // is a value, and two spellings of one value would be two candidates,
  // the one that does not match the recorded cell finding nothing and
  // completing to zero. The cell keys are normalised where they are
  // built; a written index is whatever the term evaluator returns, and
  // that is documented to be a plain constant for this very reason.
  std::set<ASTNode> indexes;
  for (ModelCells::const_iterator it = cells.begin(); it != cells.end(); ++it)
    indexes.insert(it->first.second);
  for (ASTNodeSet::const_iterator it = arrays.begin(); it != arrays.end();
       ++it)
    if (WRITE == it->GetKind())
      indexes.insert(TermToConstTermUsingModel((*it)[1], false));

  // By value at the element's sort, never by node identity: a
  // float-element cell holds a floating-point constant, which interns
  // apart from the plain constant with the same bits -- and the zero an
  // unobserved cell completes to is exactly such a plain constant.
  for (std::set<ASTNode>::const_iterator it = indexes.begin();
       it != indexes.end(); ++it)
    if (constantsDenoteDifferentSourceValues(
            ReadUsingModel(lowered_left, *it, cells),
            ReadUsingModel(lowered_right, *it, cells), elementSort))
      return false;

  // Every other cell holds each side's completion, which differ when one
  // side is built over a constant array and the other is not, or over
  // constant arrays with different defaults. Such a cell exists unless
  // the indexes above exhaust the index sort's values -- five for a
  // rounding mode, one NaN per float format, a declared sort's elements --
  // as the array-equality checker counts them (indexesCoverSort), not as
  // the carrier's bit patterns, which would count a rounding-mode index 32
  // ways.
  const unsigned iw = lowered_left.GetIndexWidth();
  const SourceSort leftSort = left.GetSourceSort();
  const SourceSort indexSort = leftSort.kind() == SourceSort::Kind::Array
                                   ? leftSort.index()
                                   : SourceSort::bitVector(iw);
  const bool otherCellExists = !indexesCoverSort(indexSort, iw, indexes);
  if (otherCellExists &&
      constantsDenoteDifferentSourceValues(
          defaultCellValue(BaseUnderModel(lowered_left)),
          defaultCellValue(BaseUnderModel(lowered_right)), elementSort))
    return false;
  return true;
}

// The array a term is built over once the model has decided its
// if-then-elses and its writes are peeled: what its unobserved cells
// complete with is that array's completion.
ASTNode AbsRefine_CounterExample::BaseUnderModel(const ASTNode& arrayTerm)
{
  ASTNode level = arrayTerm;
  while (true)
  {
    if (WRITE == level.GetKind())
    {
      level = level[0];
      continue;
    }
    if (ITE == level.GetKind() && ARRAY_TYPE == level.GetType())
    {
      const ASTNode cond = ComputeFormulaUsingModel(level[0]);
      if (ASTTrue == cond)
        level = level[1];
      else if (ASTFalse == cond)
        level = level[2];
      else
        FatalError("BaseUnderModel: an array if-then-else condition has no "
                   "truth value in the model",
                   level[0]);
      continue;
    }
    if (SYMBOL == level.GetKind())
    {
      const ASTNodeMap::const_iterator sub = CounterExampleMap.find(level);
      if (sub != CounterExampleMap.end() &&
          ARRAY_TYPE == sub->second.GetType())
      {
        level = sub->second;
        continue;
      }
    }
    return level;
  }
}

// See the header.
ASTNode AbsRefine_CounterExample::QueryFormulaAgainstModel(const ASTNode& form)
{
  ModelQuery unchanged(CounterExampleMap, ComputeFormulaMap);
  return ComputeFormulaUsingModel(form);
}

/* FUNCTION: queries the value of expr given the current counterexample.
 */
ASTNode AbsRefine_CounterExample::GetCounterExample(const ASTNode& expr)
{
  // input is valid, no counterexample to get
  if (bm->ValidFlag)
    return ASTUndefined;

  if (BOOLEAN_TYPE == expr.GetType())
  {
    return ComputeFormulaUsingModel(expr);
  }

  // Model evaluation works in plain bit-vector constants throughout (see
  // TermToConstTermUsingModel, which strips the format off every result it
  // returns), but this is where a value crosses back out to the caller. A
  // float-sorted term's value has to be float-sorted again here: handed a
  // bare bit-vector, asserting (= term value) builds a float/bit-vector mix
  // that does not typecheck, so STP rejects its own model. Found by murxla's
  // -C model check, which re-asserts every reported value.
  return bm->LiftSourceValue(TermToConstTermUsingModel(expr, false),
                             expr.GetSourceSort());
}

// The observed (index, value) entries of each array symbol asked about,
// evaluated to constants, one entry per concrete index, in ascending
// unsigned index order -- so the programmatic model API is deterministic
// and agrees with the printed model. The CounterExampleMap is keyed by
// hash-consed READ(array, index) nodes, so one index can only carry one
// entry; conflicting duplicates would mean a broken model and fail loudly.
//
// One walk over the counterexample serves every array asked about: a model
// of many arrays read a few cells each would otherwise walk the whole map
// once per array.
std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>>
AbsRefine_CounterExample::GetSortedArrayModelEntries(
    const vector<ASTNode>& arraySyms)
{
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>> result;
  const auto byIndex = [](const std::pair<ASTNode, ASTNode>& x,
                          const std::pair<ASTNode, ASTNode>& y) {
    return CONSTANTBV::BitVector_Lexicompare(x.first.GetBVConst(),
                                             y.first.GetBVConst()) < 0;
  };

  // A symbol equality propagation or unconstrained-variable elimination
  // substituted away has no reads of its own in the model; it holds exactly
  // what its definition holds. Derive its entries from the definition: every
  // cell the model records against the definition's base arrays, plus every
  // index one of its writes covers. Only plain bitvector-sorted arrays are
  // substituted, so indexes and cells are plain constants here.
  std::map<ASTNode, std::pair<ASTNode, ASTNodeSet>> substituted;
  ASTNodeSet reached; // the array nodes of every definition
  ASTNodeSet own;     // the arrays whose cells are their own reads
  for (const ASTNode& arraySym : arraySyms)
  {
    const ASTNodeMap::const_iterator sub = CounterExampleMap.find(arraySym);
    if (sub != CounterExampleMap.end() &&
        ARRAY_TYPE == sub->second.GetType())
    {
      std::pair<ASTNode, ASTNodeSet>& definition = substituted[arraySym];
      definition.first = sub->second;
      CollectArrayNodes(definition.first, definition.second);
      reached.insert(definition.second.begin(), definition.second.end());
    }
    else
      own.insert(arraySym);
  }
  if (!substituted.empty())
  {
    ModelCells cells;
    CollectModelCells(reached, cells);
    for (const auto& entry : substituted)
    {
      const ASTNode& definition = entry.second.first;
      std::set<ASTNode> indexes;
      for (const ASTNode& n : entry.second.second)
      {
        // The cells recorded against n. ModelCells orders on the array node
        // first, and the null node sorts before every index.
        for (ModelCells::const_iterator it =
                 cells.lower_bound(std::make_pair(n, ASTNode()));
             it != cells.end() && it->first.first == n; ++it)
          indexes.insert(it->first.second);
        if (WRITE == n.GetKind())
          indexes.insert(TermToConstTermUsingModel(n[1], false));
      }
      vector<std::pair<ASTNode, ASTNode>>& entries = result[entry.first];
      for (const ASTNode& index : indexes)
        entries.push_back(
            std::make_pair(index, ReadUsingModel(definition, index, cells)));
      std::sort(entries.begin(), entries.end(), byIndex);
    }
  }
  if (own.empty())
    return result;

  // The other arrays' reads, taken out of the map before any is evaluated:
  // TermToConstTermUsingModel adds to the map, which breaks an iterator
  // over it.
  vector<std::pair<ASTNode, ASTNode>> reads;
  for (const auto& e : CounterExampleMap)
    if (e.first.GetKind() == READ && e.first[1].GetKind() == BVCONST &&
        own.find(e.first[0]) != own.end())
      reads.push_back(e);

  std::map<ASTNode, std::map<ASTNode, ASTNode>> cellsOf;
  for (const auto& e : reads)
  {
    const ASTNode& f = e.first;
    ASTNode rhs;
    if (BITVECTOR_TYPE == e.second.GetType() ||
        FLOATINGPOINT_TYPE == e.second.GetType())
    {
      rhs = TermToConstTermUsingModel(e.second, false);
    }
    else
    {
      rhs = ComputeFormulaUsingModel(e.second);
    }
    assert(rhs.isConstant());
    // The element sort decides when two recorded values for one cell are
    // really two values: NaN has many packings and one meaning.
    const SourceSort arraySort = f[0].GetSourceSort();
    const SourceSort elementSort =
        arraySort.kind() == SourceSort::Kind::Array ? arraySort.element()
                                                    : SourceSort::unknown();
    // Key on the plain spelling of the index, not on the node. A
    // rounding-mode or float constant interns apart from the plain
    // constant with its bits, so one cell can be recorded under two
    // index nodes -- and keying on the node makes that one cell two
    // entries, which the printer then emits as two stores of the same
    // value to the same index.
    auto ins = cellsOf[f[0]].insert(
        std::make_pair(plainBitVectorConstant(bm, f[1]), rhs));
    if (!ins.second && constantsDenoteDifferentSourceValues(
                           ins.first->second, rhs, elementSort))
      FatalError("GetSortedArrayModelEntries: conflicting model values "
                 "for one concrete array index",
                 f);
  }
  for (const auto& c : cellsOf)
  {
    vector<std::pair<ASTNode, ASTNode>>& entries = result[c.first];
    entries.assign(c.second.begin(), c.second.end());
    std::sort(entries.begin(), entries.end(), byIndex);
  }
  return result;
}

vector<std::pair<ASTNode, ASTNode>>
AbsRefine_CounterExample::GetSortedArrayModelEntries(const ASTNode& arraySym)
{
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>> all =
      GetSortedArrayModelEntries(vector<ASTNode>(1, arraySym));
  const auto it = all.find(arraySym);
  return it == all.end() ? vector<std::pair<ASTNode, ASTNode>>()
                         : std::move(it->second);
}

// FUNCTION: queries the counterexample, and returns the array locations
// recorded for each array asked about
std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>>
AbsRefine_CounterExample::GetCounterExampleArrays(bool t,
                                                  const vector<ASTNode>& arrays)
{
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>> result;

  // input is valid, no counterexample to print
  if (bm->ValidFlag)
  {
    return result;
  }

  // t is true if SAT solver generated a counterexample, else it is
  // false
  if (!t)
  {
    return result;
  }

  // One path whatever the array-equality switch. The extraction kept for
  // the switch's off state refused any array-typed entry anywhere in the
  // counterexample, and unconstrained-variable elimination leaves one for
  // every array it substitutes: a KLEE table indexed by a byte of an input
  // read once was enough. GetSortedArrayModelEntries derives such an array's
  // cells from its definition instead.
  vector<ASTNode> symbols;
  for (const ASTNode& e : arrays)
    if (e.GetKind() == SYMBOL)
      symbols.push_back(e);
  result = GetSortedArrayModelEntries(symbols);

  // Hand the pairs back at the array's declared sorts, for the reason
  // GetCounterExample re-stamps its result: an index that is a bare
  // bit-vector is not accepted back as an index of a float-indexed array,
  // and a bare element cannot be equated with a read of a float-element
  // one. Done here rather than in the extraction, so the model printer
  // keeps seeing GetSortedArrayModelEntries' raw constants.
  for (auto& r : result)
  {
    const SourceSort array_sort = r.first.GetSourceSort();
    assert(array_sort.kind() == SourceSort::Kind::Array);
    for (std::pair<ASTNode, ASTNode>& entry : r.second)
    {
      entry.first = bm->LiftSourceValue(entry.first, array_sort.index());
      entry.second = bm->LiftSourceValue(entry.second, array_sort.element());
    }
  }
  return result;
}

vector<std::pair<ASTNode, ASTNode>>
AbsRefine_CounterExample::GetCounterExampleArray(bool t, const ASTNode& e)
{
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>> all =
      GetCounterExampleArrays(t, vector<ASTNode>(1, e));
  const auto it = all.find(e);
  return it == all.end() ? vector<std::pair<ASTNode, ASTNode>>()
                         : std::move(it->second);
}

// TODO move to printer file.
//
// The value half of a get-value pair: what the model gives `n`, printed as a
// term of n's sort. The term half is the script's own spelling, which
// Cpp_interface::getValue prints before calling this. Arrays print as the
// store chain get-model would give them.
void AbsRefine_CounterExample::PrintValueSMTLIB2(std::ostream& os,
                                                 const ASTNode& n)
{
  if (n.GetType() == stp::ARRAY_TYPE)
    PrintArrayValueSMTLIB2(os, n);
  else if (bm->isRoundingModeSortedTerm(n))
  {
    // A RoundingMode value must print as a mode name -- a legal term of
    // the sort -- not as its raw 5-bit carrier. Every rounding mode a query
    // can name is pinned one-hot, so the model value always names a mode;
    // anything else would be a bug, but print the bits rather than crash.
    const ASTNode v = TermToConstTermUsingModel(n, false);
    const char* name = printer::roundingModeName(v.GetUnsignedConst());
    if (name != NULL)
      os << name;
    else
      printer::outputBitVecSMTLIB2(v, os);
  }
  else if (n.GetType() == stp::FLOATINGPOINT_TYPE)
    // A floating-point value must be printed in floating-point syntax
    // (fp #bS #bE #bM), not as the raw packed bit-vector -- the get-model
    // path (outputLine) does this; get-value must match, or it hands back a
    // bit-vector literal where an operand of floating-point sort is expected.
    printer::outputFloatingPointSMTLIB2(TermToConstTermUsingModel(n, false),
                                        os, n);
  else if (bm->isUninterpretedSortedTerm(n))
    // As in outputLine: an element of a declared sort has a name in the
    // model, not a carrier pattern. get-value must agree with get-model or a
    // caller is handed a bit-vector literal where a term of the sort belongs.
    bm->printUninterpretedElement(os, n.GetSourceSort(),
                                  TermToConstTermUsingModel(n, false));
  else if (n.GetType() == stp::BITVECTOR_TYPE)
    printer::outputBitVecSMTLIB2(TermToConstTermUsingModel(n, false), os);
  else
  {
    if (ASTTrue == ComputeFormulaUsingModel(n))
      os << "true";
    else
      os << "false";
  }
}

//todo does it need to be member?
void AbsRefine_CounterExample::outputLine(std::ostream& os, const ASTNode &f, ASTNode se)
{
    if (ARRAY_TYPE == se.GetType())
    {
      // A definitional alias installed by equality propagation (array
      // symbol := array term), not a cell of the model. The cells are
      // recorded against the definition's base arrays and print there.
      return;
    }

    // skip over introduced variables, and over the reads of an introduced
    // array -- those entries are keyed on the read, not on the array
    if (bm->isIntroducedCounterExampleEntry(f))
    {
      return;
    }

    if (f.GetKind() == SYMBOL)
    {
      // The solve-independent RealModel printer owns exact Real definitions;
      // this legacy counterexample channel has only packed SAT values and
      // must neither approximate nor attempt to reinterpret them.
      if (f.GetSourceSort().kind() == SourceSort::Kind::Real)
        return;
      os << "(define-fun ";
      os << "|";
      f.nodeprint(os);
      os << "|";

      if (bm->isRoundingModeSymbol(f))
      {
        // As in PrintValueSMTLIB2: the sort and value are RoundingMode, not the
        // 5-bit carrier.
        os << " () RoundingMode ";
        const ASTNode v = TermToConstTermUsingModel(se, false);
        const char* name = printer::roundingModeName(v.GetUnsignedConst());
        if (name != NULL)
          os << name;
        else
          printer::outputBitVecSMTLIB2(v, os);
      }
      else if (bm->isUninterpretedSortedTerm(f))
      {
        os << " () " << sourceSortToSMTLib(f.GetSourceSort()) << " ";
        bm->printUninterpretedElement(os, f.GetSourceSort(),
                                      TermToConstTermUsingModel(se, false));
      }
      else if (f.GetType() == stp::BITVECTOR_TYPE)
      {
        os << " () (";
        os << "_ BitVec " << f.GetValueWidth() << ")";
        printer::outputBitVecSMTLIB2(TermToConstTermUsingModel(se, false), os);
      }
      else if (f.GetType() == stp::BOOLEAN_TYPE)
      {
        se = ComputeFormulaUsingModel(f);
        assert (se == bm->ASTTrue || se == bm->ASTFalse);
        os << " () Bool " << ((se == bm->ASTTrue) ? "true" : "false");
      }
      else if (f.GetType() == stp::FLOATINGPOINT_TYPE)
      {
        os << " () (";
        os << "_ FloatingPoint " << f.GetExpWidth() << " " << f.GetSigWidth()
           << ") ";
        printer::outputFloatingPointSMTLIB2(
            TermToConstTermUsingModel(se, false), os, f);
      }
      else
      {
        FatalError("Wrong Type");
      }

      os << ")" << std::endl;
    }

    //TODO completely the wrong format.
    if ((f.GetKind() == READ && f[0].GetKind() == SYMBOL &&
         f[1].GetKind() == BVCONST))
    {
      const ASTNode& array = f[0];

      // The true sorts, so the line replays against the original
      // declaration: a float element's format is on the array node, while
      // a float index format and RoundingMode on either side come from the
      // manager's array registries.
      unsigned int idx_exp = 0;
      unsigned int idx_sig = 0;
      const bool fp_index = bm->arrayHasFpIndex(array, idx_exp, idx_sig);
      const bool rm_index = bm->arrayHasRmIndex(array);
      const bool rm_element = bm->arrayHasRmElement(array);
      const bool fp_element = array.GetExpWidth() != 0;

      os << "(define-fun ";

      os << "|";
      array.nodeprint(os);
      // No trailing space: the sorts and values below each supply their own
      // leading one, exactly as in the scalar branch above.
      os << "|";

      if (fp_index)
        os << " (_ FloatingPoint " << idx_exp << " " << idx_sig << ")";
      else if (rm_index)
        os << " RoundingMode";
      else
        os << " (_ BitVec " << array.GetIndexWidth() << ")";

      if (fp_element)
        os << " (_ FloatingPoint " << array.GetExpWidth() << " "
           << array.GetSigWidth() << ")";
      else if (rm_element)
        os << " RoundingMode";
      else
        os << " (_ BitVec " << array.GetValueWidth() << ")";

      // A RoundingMode cell or index prints by mode name when the bits name
      // one (they always should; print the bits rather than crash), a float
      // as an (fp ...) literal, exactly as scalar values of those sorts do.
      const ASTNode index = TermToConstTermUsingModel(f[1], false);
      if (fp_index)
      {
        os << " ";
        printer::outputFloatingPointSMTLIB2(index, os, idx_exp, idx_sig);
      }
      else if (rm_index)
      {
        const char* name = printer::roundingModeName(index.GetUnsignedConst());
        os << " ";
        if (name != NULL)
          os << name;
        else
          printer::outputBitVecSMTLIB2(index, os);
      }
      else
        printer::outputBitVecSMTLIB2(index, os);

      const ASTNode value = TermToConstTermUsingModel(se, false);
      if (fp_element)
      {
        os << " ";
        printer::outputFloatingPointSMTLIB2(value, os, array.GetExpWidth(),
                                            array.GetSigWidth());
      }
      else if (rm_element)
      {
        const char* name = printer::roundingModeName(value.GetUnsignedConst());
        os << " ";
        if (name != NULL)
          os << name;
        else
          printer::outputBitVecSMTLIB2(value, os);
      }
      else
        printer::outputBitVecSMTLIB2(value, os);

      os << ")" << endl;
    }

}

void AbsRefine_CounterExample::PrintArrayValueSMTLIB2(
    std::ostream& os, const ASTNode& array)
{
  // Peel a query's writes and conditionals iteratively. Its base uses the
  // same completed observations as get-model; applying the writes in source
  // order then preserves last-write-wins, including repeated indexes.
  ASTNode base = array;
  vector<std::pair<ASTNode, ASTNode>> writes;
  while (base.GetKind() == WRITE || base.GetKind() == ITE)
  {
    if (base.GetKind() == ITE)
      base = ComputeFormulaUsingModel(base[0]) == bm->ASTTrue ? base[1] : base[2];
    else
    {
      writes.emplace_back(TermToConstTermUsingModel(base[1], false),
                           TermToConstTermUsingModel(base[2], false));
      base = base[0];
    }
  }
  vector<std::pair<ASTNode, ASTNode>> entries = GetSortedArrayModelEntries(base);
  entries.insert(entries.end(), writes.rbegin(), writes.rend());
  const SourceSort arraySort = array.GetSourceSort();
  if (arraySort.kind() != SourceSort::Kind::Array)
    FatalError("array model: symbol has no array source sort", array);
  const SourceSort indexSort = arraySort.index();
  const SourceSort elementSort = arraySort.element();

  // The define-fun prints the array's true sorts -- the element float
  // format lives on the symbol, a float index format and RoundingMode
  // on either side in the manager's registries -- with (fp ...)
  // literals for float cells and indexes and mode names for
  // RoundingMode ones, so it replays against the original
  // declaration.
  const bool fpElement = elementSort.kind() == SourceSort::Kind::FloatingPoint;
  const unsigned eb = fpElement ? elementSort.exponentWidth() : 0;
  const unsigned sb = fpElement ? elementSort.significandWidth() : 0;
  const bool fpIndex = indexSort.kind() == SourceSort::Kind::FloatingPoint;
  const unsigned ieb = fpIndex ? indexSort.exponentWidth() : 0;
  const unsigned isb = fpIndex ? indexSort.significandWidth() : 0;
  const bool rmIndex = indexSort.kind() == SourceSort::Kind::RoundingMode;
  const bool rmElement = elementSort.kind() == SourceSort::Kind::RoundingMode;

  // The declaration and both `as const` occurrences must use the source
  // sorts, not their packed carriers. In particular, (Array Index Element)
  // is not (Array (_ BitVec 16) (_ BitVec 16)), even though that is how it
  // is represented below this boundary.
  const std::string sortText = sourceSortToSMTLib(arraySort);
  bm->noteUninterpretedSortPrinted(indexSort);
  bm->noteUninterpretedSortPrinted(elementSort);

  const auto printCell = [&](const ASTNode& cell) {
    if (elementSort.kind() == SourceSort::Kind::Bool)
    {
      os << (bm->LiftSourceValue(cell, elementSort) == bm->ASTTrue
                 ? " true" : " false");
      return;
    }
    if (elementSort.kind() == SourceSort::Kind::Uninterpreted)
    {
      os << " ";
      bm->printUninterpretedElement(os, elementSort, cell);
      return;
    }
    if (eb != 0)
    {
      os << " ";
      printer::outputFloatingPointSMTLIB2(cell, os, eb, sb);
      return;
    }
    if (rmElement)
    {
      const char* name = printer::roundingModeName(cell.GetUnsignedConst());
      if (name == NULL)
        FatalError("array-equality: a RoundingMode cell of the model "
                   "is not one of the five modes",
                   cell);
      os << " " << name;
      return;
    }
    printer::outputBitVecSMTLIB2(cell, os);
  };
  const auto printIndex = [&](const ASTNode& index) {
    if (indexSort.kind() == SourceSort::Kind::Bool)
    {
      os << (bm->LiftSourceValue(index, indexSort) == bm->ASTTrue
                 ? " true" : " false");
      return;
    }
    if (indexSort.kind() == SourceSort::Kind::Uninterpreted)
    {
      os << " ";
      bm->printUninterpretedElement(os, indexSort, index);
      return;
    }
    if (fpIndex)
    {
      os << " ";
      printer::outputFloatingPointSMTLIB2(index, os, ieb, isb);
      return;
    }
    if (rmIndex)
    {
      const char* name = printer::roundingModeName(index.GetUnsignedConst());
      if (name == NULL)
        FatalError("array-equality: a RoundingMode index of the model "
                   "is not one of the five modes",
                   index);
      os << " " << name;
      return;
    }
    printer::outputBitVecSMTLIB2(index, os);
  };

  // The unobserved cells' value, printed through the same cell
  // printer as an observed one, so that what is published here is
  // demonstrably the value every other reader completes with rather
  // than text that happens to match it. The cells are printed in the
  // canonical form the simplifying factory builds a constant array's
  // stores in (where the index sort has one), so a value prints one way
  // however its cells were observed.
  ASTNode fill = defaultCellValue(array);
  canonicaliseConstantArray(*bm, indexSort, fill, entries);

  for (size_t i = 0; i < entries.size(); i++)
    os << "(store ";
  os << "((as const " << sortText << ")";
  printCell(fill);
  os << ")";
  for (size_t i = 0; i < entries.size(); i++)
  {
    printIndex(entries[i].first);
    printCell(entries[i].second);
    os << ")";
  }
}

/*
 SMTLIB2 models are supposed to contain all variables.
 So we can't just use the counterexample - because some might have been eliminated from the problem
 before SAT solving.
*/
void AbsRefine_CounterExample::PrintFullCounterExampleSMTLIB2(
    std::ostream& os, const SymbolVisible& visible)
{
  const ASTNodeSet symbols = bm->getSymbols();
  // getSymbols() is the manager's whole intern table, which outlives every
  // scope: it keeps a declaration whose frame was popped, a node whose name a
  // later declaration rebound, and the solver's own symbols. A caller with a
  // notion of scope says which of them this model is about.
  // Only a symbol has a name to resolve. A read's array operand can be a
  // write chain, an if-then-else or a substituted definition, and asking those
  // for a name is fatal (GetName: Called GetName on a non-symbol), so they are
  // not the caller's to judge: they belong to whichever symbol the chain is
  // built over, which this is asked about separately.
  const auto entry = [&visible](const ASTNode& node) {
    return !visible || node.GetKind() != SYMBOL || visible(node);
  };

  // There used to be a second output path here, taken when array equality was
  // off, which printed arrays as one line per observed read:
  //
  //   (define-fun |a| (_ BitVec 2) (_ BitVec 8) #b01 #x00)
  //
  // That is not SMT-LIB -- the parameter list is not a list and there are two
  // body terms -- and an array with no observed read printed nothing at all, so
  // a query whose only symbol was an unconstrained array answered with an empty
  // model. A printer's format cannot depend on which theory machinery the solve
  // used, so there is one path now: the array define-funs below, which replay.
  // First what the model's declared sorts are, where a cover bounded one.
  bm->printDeclaredSortDomains(os, bm->declaredSortDomains(), "");

  for (ASTNode f: symbols)
  {
      if (ARRAY_TYPE != f.GetType() && entry(f))
        outputLine(os, f, f); // Arrays are printed below, from the reads.
  }

  // Arrays: emit one valid nullary define-fun per array symbol whose
  // body is the constant defaultCellValue array with every observed
  // (index, value) pair stored on top, in ascending concrete-index
  // order. The printed model replays in a conforming SMT-LIB2 solver.
  // This is the surface every other completion site has to match: what
  // is printed here is what the model says about a cell nothing
  // observed.
  vector<ASTNode> arrays;
  for (ASTNode f : symbols)
    if (ARRAY_TYPE == f.GetType() && !bm->FoundIntroducedSymbolSet(f) &&
        entry(f))
      arrays.push_back(f);
  std::sort(arrays.begin(), arrays.end(),
            [](const ASTNode& x, const ASTNode& y) {
              return strcmp(x.GetName(), y.GetName()) < 0;
            });

  for (const ASTNode& array : arrays)
  {
    os << "(define-fun |";
    array.nodeprint(os);
    os << "| () " << sourceSortToSMTLib(array.GetSourceSort()) << " ";
    PrintArrayValueSMTLIB2(os, array);
    os << ")" << std::endl;
  }

  PrintFunctionModelsSMTLIB2(os);
  os.flush();
}

void AbsRefine_CounterExample::requireCertifiedFunctionModel() const
{
  if (ufTheoryAdapter != NULL && !ufTheoryAdapter->hasCertifiedModel())
    FatalError("UF model: the solve lowered applications but certified no "
               "interpretation of their functions");
}

void AbsRefine_CounterExample::PrintFunctionModelsSMTLIB2(std::ostream& os)
{
  const UFTheoryAdapter* certified = NULL;
  if (ufTheoryAdapter != NULL && ufTheoryAdapter->hasCertifiedModel())
  {
    const UFFunctionModelSeedSet* seed =
        ufTheoryAdapter->certifiedModelSeed();
    if (seed == NULL)
      FatalError("certified UF adapter has no model seed");
    UFModel::printSMTLIB2(os, *seed);
    certified = ufTheoryAdapter;
  }
  else if (bm->UserFlags.enable_uninterpreted_functions &&
           bm->getUFContextIfAny() != NULL)
  {
    requireCertifiedFunctionModel();
    // A Real has no packed zero to seed with; those functions are printed
    // from the exact model below.
    std::vector<const UFDecl*> seeded;
    for (const UFDecl* d : bm->getUFContextIfAny()->activeDeclarations())
      if (d != NULL && !UFModel::hasRealPosition(d->signature()))
        seeded.push_back(d);
    UFModel::printSMTLIB2(os, UFModel::defaultSeed(seeded));
  }
  else
    return;
  UFModel::printRealPositionSMTLIB2(os, bm, certified, this);
}

// Prints Satisfying assignment directly, for debugging.
void AbsRefine_CounterExample::PrintSATModel(SATSolver& newS,
                                             ToSATBase::ASTNodeToSATVar& m)
{
  if (!newS.okay())
    FatalError("PrintSATModel: NO COUNTEREXAMPLE TO PRINT", ASTUndefined);
  if (!(bm->UserFlags.stats_flag && bm->UserFlags.print_nodes_flag))
    return;

  cerr << "Satisfying assignment: " << endl;
  for (ToSATBase::ASTNodeToSATVar::const_iterator it = m.begin(); it != m.end();
       it++)
  {
    ASTNode symbol = it->first;
    vector<unsigned> v = it->second;

    for (size_t i = 0; i < v.size(); i++)
    {
      if (v[i] == ~((unsigned)0)) // nb. special value.
        continue;

      if (newS.modelValue(v[i]) == newS.true_literal())
      {
        it->first.nodeprint(cerr);
        cerr << " {" << i << "}" << endl;
      }
      else if (newS.modelValue(v[i]) == newS.false_literal())
      {
        cerr << "NOT ";
        it->first.nodeprint(cerr);
        cerr << " {" << i << "}" << endl;
      }
    }
  }
}

// FUNCTION: this function accepts a boolvector and returns a BVConst
ASTNode AbsRefine_CounterExample::BoolVectoBVConst(const vector<bool>* w,
                                                   const unsigned int l)
{
  assert(l == (unsigned)w->size());

  CBV cc = CONSTANTBV::BitVector_Create(l, true);
  for (unsigned int jj = 0; jj < l; jj++)
  {
    if ((*w)[jj] == true)
      CONSTANTBV::BitVector_Bit_On(cc, l - 1 - jj);
  }

  return bm->CreateBVConst(cc, l);
}

void AbsRefine_CounterExample::CopySolverMap_To_CounterExample(void)
{

  if (!simp->Return_SolverMap()->empty())
  {
    CounterExampleMap.insert(simp->Return_SolverMap()->begin(),
                             simp->Return_SolverMap()->end());
  }
}

namespace
{
/* A coordinator that is no longer usable stopped for one of two reasons,
 * and the verdict differs: a budget that refused is a query this solve
 * could not finish and carries a reason, while a broken coordinator is a
 * fault of ours and keeps SOLVER_ERROR. `ready()` is false for both, so
 * every site that turns it into a verdict has to ask which. */
SOLVER_RETURN_TYPE lraStopped(STPMgr* bm, lra::LraCoordinator* coordinator,
                              const char* where)
{
  if (coordinator == NULL || !coordinator->gaveUp())
    return SOLVER_ERROR;
  bm->noteUnknown(UnknownReason::Incomplete,
                  !coordinator->failureDetail().empty()
                      ? std::string(where) + ": " + coordinator->failureDetail()
                      : std::string(where) +
                            ": the exact linear arithmetic solver ran out of "
                            "budget");
  return bm->unknownResult();
}
} // namespace

SOLVER_RETURN_TYPE
AbsRefine_CounterExample::CallSAT_ResultCheck(SATSolver& SatSolver,
                                              const ASTNode& modified_input,
                                              const ASTNode& original_input,
                                              const ASTNode& submitted_input,
                                              ToSATBase* tosat, bool refinement
                                              , lra::LraCoordinator* lra_coordinator
                                              )
{
  if (lra_coordinator != NULL && !lra_coordinator->beforeSolverCall())
    return lraStopped(bm, lra_coordinator, "preparing the arithmetic solve");
  struct SearchHookScope
  {
    ToSATBase* tosat;
    ~SearchHookScope() { tosat->clearBeforeSearch(); }
  } search_hook_scope{tosat};
  std::function<bool()> arithmetic_callback;
  if (lra_coordinator != NULL &&
      (bm->UserFlags.lra_first_search || bm->UserFlags.lra_persistent_state))
  {
    arithmetic_callback = [lra_coordinator, tosat]() {
      return lra_coordinator->afterCnf(*tosat);
    };
    tosat->setBeforeSearch(arithmetic_callback);
  }
  if (ufSearchPropagator != NULL)
    tosat->setBeforeSearch([this, tosat, &SatSolver]() {
      return ufSearchPropagator->connect(
                 SatSolver, *ufTheoryAdapter->applicationView(),
                 tosat->SATVar_to_SymbolIndexMap()) ||
             !ufSearchPropagator->failed();
    });
  if (STPMgr::BeforeSearchRequest* request = bm->before_search)
  {
    // A caller's hook (see STPMgr::before_search). It stands for the whole
    // check, so it is offered once, at the moment this solve's search would
    // start -- a solve that a shortcut decides never gets there. Arithmetic
    // may refine in each copy: the fork preserves the atom registry, CNF,
    // activation assumption and coordinator, and every theory clause is an
    // exact consequence of the same arithmetic. Other refinement still
    // refuses the point at that moment (NoSearchPoint).
    if (request->abandoned)
    {
      bm->noteUnknown(UnknownReason::Incomplete, request->reason);
      return bm->unknownResult();
    }
    if (request->offered && !request->refused && request->main == &SatSolver &&
        request->diversify_replacement && !request->diversification_applied)
    {
      // A reroute has a new encoding and cannot reuse the exchange. Restore
      // only the accepted Boolean search settings, after its CNF is loaded;
      // calling the original hook again could fork a second group.
      SATSolver* backend = &SatSolver;
      tosat->setBeforeSearch([request, backend, arithmetic_callback]() {
        if (arithmetic_callback && !arithmetic_callback())
          return false;
        if (!request->diversify_replacement(*backend))
        {
          request->abandoned = true;
          request->reason =
              "the replacement SAT backend could not restore search diversification";
          return false;
        }
        ++request->rediversifications;
        request->diversification_applied = true;
        return true;
      });
    }
    else if (!request->offered && !request->refused &&
             request->main == &SatSolver)
    {
      // The driver distinguishes arithmetic-only refinement from a mixed
      // query. Never infer that distinction from the script's logic label.
      // Clauses mentioning variables created after the fork are filtered by
      // the exchange's fixed cutoff. A full solver rebuild (e.g. a float
      // reroute) destroys that exchange, so its new numbering is never shared.
      const bool arithmetic_only =
          lra_coordinator != NULL && tosat->arithmeticOnlyRefinement();
      const char* refines = NULL;
      if (lra_coordinator != NULL && !arithmetic_only)
        refines = "Real arithmetic";
      else if (ufTheoryAdapter != NULL && ufTheoryAdapter->active())
        refines = "uninterpreted functions";
      else if (bm->UserFlags.bv_term_abstraction)
        refines = "the bit-vector term abstraction";
      else if (bm->UserFlags.bv_eq_abstraction)
        refines = "the bit-vector equality abstraction";
      else if (bm->UserFlags.fp_abstraction)
        refines = "the floating-point abstraction";
      else if (refinement && !arithmetic_only)
        refines = "lazy array axioms or uninterpreted functions";
      const std::string refusal =
          refines == NULL
              ? std::string()
              : std::string("the check may refine after its first solve (") +
                    refines + ")";
      SATSolver* backend = &SatSolver;
      if (refines != NULL && request->search_unoffered)
      {
        // Refused, and searched in place: the solve keeps the arithmetic
        // coordinator's callback, and the hook is never called.
        tosat->setBeforeSearch([request, refusal, arithmetic_callback]() {
          request->refused = true;
          request->refusal = refusal;
          return arithmetic_callback ? arithmetic_callback() : true;
        });
      }
      else
      {
        // When arithmetic connects before the first search, finish its
        // binding before offering the hook. Every fork then owns the same
        // prepared coordinator as well as the loaded SAT backend. Keeping
        // this callback is also required when the caller simply proceeds.
        tosat->setBeforeSearch(
            [request, backend, refusal, arithmetic_callback]() {
              if (refusal.empty() && arithmetic_callback &&
                  !arithmetic_callback())
                return false;
              request->offered = true;
              if (!refusal.empty())
              {
                request->refused = true;
                request->refusal = refusal;
                request->reason = "the before-search hook does not support "
                                  "this check: " +
                                  refusal + "; " + request->reason;
                request->abandoned = true;
                return false;
              }
              bool proceed = false;
              try
              {
                proceed = request->hook(*backend);
              }
              catch (...)
              {
                request->reason = "the before-search hook failed: " +
                                  request->reason;
              }
              request->abandoned = !proceed;
              return proceed;
            },
            request->reason);
      }
    }
  }
  bool sat = tosat->CallSAT(SatSolver, modified_input, refinement);
  if (ufSearchPropagator != NULL && ufSearchPropagator->failed())
  {
    std::cerr << "UF search propagator failed: "
              << ufSearchPropagator->diagnostic() << std::endl;
    return SOLVER_ERROR;
  }
  const bool ufActive =
      ufTheoryAdapter != NULL && ufTheoryAdapter->active();

  // A caller's hook abandoned the check (see STPMgr::before_search): unknown
  // with its reason, whatever else the check had in hand.
  if (tosat->hasInternalSolveFailure() && bm->before_search != NULL &&
      bm->before_search->abandoned)
  {
    if (lra_coordinator != NULL)
    {
      lra_coordinator->failClosed(bm->before_search->reason);
      ClearAllTables();
    }
    bm->noteUnknown(UnknownReason::Incomplete, bm->before_search->reason);
    return bm->unknownResult();
  }
  if (lra_coordinator != NULL && tosat->hasInternalSolveFailure())
  {
    lra_coordinator->failClosed(tosat->internalSolveFailureDetail());
    ClearAllTables();
    return SOLVER_ERROR;
  }
  // A solve abandoned before its search (a before-search callback said no, or
  // a required activation could not be bound) answers nothing; its `false`
  // is not "unsatisfiable". Every caller, not only the arithmetic one.
  if (tosat->hasInternalSolveFailure())
  {
    bm->noteUnknown(UnknownReason::Incomplete,
                    tosat->internalSolveFailureDetail());
    return bm->unknownResult();
  }

  if (bm->soft_timeout_expired)
  {
    if (lra_coordinator != NULL)
    {
      lra_coordinator->failClosed("public timeout before candidate certification");
      ClearAllTables();
    }
    return bm->unknownResult();
  }

  if (!sat)
  {
    if (ufActive)
      ufTheoryAdapter->invalidateCertifiedModel();
    if (lra_coordinator != NULL)
    {
      bm->InvalidateRealModel();
      ClearAllTables();
    }
    return SOLVER_VALID;
  }
  else if (SatSolver.okay())
  {
    // The congruence checker, ahead of the abstraction refinement, when
    // there is an abstraction that may refute this candidate. The
    // refinement is an over-approximation's: an abstracted operation is a
    // free vector of bits until refinement pins it to its operands, and a
    // candidate that gives it a value the operands do not justify is not
    // an assignment of the query -- which is why the refinement is
    // consulted before any model is read from the candidate, below.
    // Congruence asks nothing of the arithmetic between the application
    // scalars, though, only for their values: equal arguments implying
    // equal results is a theorem whatever values it is instantiated on, so
    // the checker's lemmas are as sound on such a candidate as on a faithful
    // one. Asked now, the congruence lemmas this candidate exposes go in
    // beside the abstraction's clauses and the next candidate answers to
    // both, as it does in a solver that consults every theory each round.
    // Left to wait for a faithful candidate they arrived only after the
    // abstraction had spent its rounds on candidates they would have refuted
    // outright: on 0884 of the Certora queries, thirty-seven solver calls
    // and sixty-seven value-blocking lemmas became three calls and one. It
    // runs first because the refinement writes clauses, which takes the
    // solver out of the state its model can be read in. Whatever it
    // certifies is withdrawn if the refinement then refutes the candidate,
    // since a model over an unfaithful layer is no model; a faithful
    // candidate is asked again below, in its turn after the array checker,
    // exactly as before.
    if (ufActive && bm->UserFlags.uf_check_during_bv_refinement &&
        tosat->hasAbstractions())
    {
      bm->GetRunTimes()->start(RunTimes::CounterExampleGeneration);
      CounterExampleMap.clear();
      ComputeFormulaMap.clear();
      arrayCompletions.clear();
      ConstructCounterExample(SatSolver, tosat->SATVar_to_SymbolIndexMap(),
                              ufActive);
      const UFCandidateOutcome early = ufTheoryAdapter->checkCandidate(*this);
      bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
      if (early == UFCandidateOutcome::InternalError)
        FatalError(("UFCHK internal error: " + ufTheoryAdapter->diagnostic())
                       .c_str());
      if (early == UFCandidateOutcome::Conflict &&
          !ufTheoryAdapter->hasPendingLemma())
        FatalError("UFCHK reported a conflict without a pending lemma");
    }

    // Before anything else reads a model from this candidate. Both theory
    // checkers' certification and the model evaluation below treat an
    // unfaithful bit-vector layer as an internal error -- they are entitled
    // to, since every other producer of a candidate hands them a faithful
    // one -- so the abstraction has to be the first refinement owner
    // consulted, not a later one in the driver's loop. It is also the only
    // one whose progress does not depend on a constructed counterexample:
    // it reads the SAT model directly, which is what lets it run ahead of
    // the shortcut below and keeps a query that asked for no model from
    // being answered from an unrefined abstraction.
    const AbstractionRefinementResult bvRefinement =
        tosat->refineAbstractions(SatSolver);
    if (bvRefinement.isUnknown())
      return bm->unknownResult();
    if (bvRefinement.madeProgress())
    {
      if (ufActive)
      {
        if (ufTheoryAdapter->hasPendingLemma())
        {
          if (bm->UserFlags.stats_flag)
            std::cerr << "Theory coordination: BV abstraction refined; UFCHK "
                         "conflict on the same candidate"
                      << std::endl;
        }
        else
          ufTheoryAdapter->invalidateCertifiedModel();
      }
      return SOLVER_UNDECIDED;
    }
    assert(bvRefinement.isFaithful());

    if (lra_coordinator != NULL)
    {
      const lra::CoordinatorCandidateOutcome lra_outcome =
          lra_coordinator->checkCompleteCandidate(*tosat);
      switch (lra_outcome)
      {
        case lra::CoordinatorCandidateOutcome::ConflictPending:
          // The outer owner encodes exactly this verified no-good and
          // re-solves the same SATSolver.  Array and ordinary checkers do not
          // inspect a candidate already rejected by LRA.
          ClearAllTables();
          return SOLVER_UNDECIDED;
        case lra::CoordinatorCandidateOutcome::ModelStaged:
          break;
        case lra::CoordinatorCandidateOutcome::Interrupted:
          bm->soft_timeout_expired = true;
          ClearAllTables();
          bm->noteUnknown(
              SatSolver.timeLimitExpired() ? UnknownReason::Timeout
                                           : UnknownReason::Incomplete,
              "exact LRA candidate checking was interrupted");
          return bm->unknownResult();
        case lra::CoordinatorCandidateOutcome::ResourceLimit:
          /* The candidate check stopped without deciding. That is a query
           * this solve cannot answer, not a call it should refuse: the
           * no-answer verdict carries a reason, whereas SOLVER_ERROR carries
           * none and reaches a C caller as a raw -100 on a boundary
           * documented to answer 0, 1, 2 or 3. */
          ClearAllTables();
          bm->noteUnknown(
              UnknownReason::Incomplete,
              !lra_coordinator->failureDetail().empty()
                  ? lra_coordinator->failureDetail()
                  : !lra_coordinator->resourceLimitDetail().empty()
                        ? "the exact linear arithmetic solver could not "
                          "decide this query within its resource budget: " +
                              lra_coordinator->resourceLimitDetail()
                        : std::string("the exact linear arithmetic "
                                      "candidate check reached no "
                                      "verdict"));
          return bm->unknownResult();
        case lra::CoordinatorCandidateOutcome::InternalNoResult:
          /* Kept as an error on purpose: this one says the coordinator found
           * its own state wrong, which is a bug here and worth reporting as
           * one rather than dressing up as a query we could not decide. */
          ClearAllTables();
          return SOLVER_ERROR;
      }
    }
    const bool fpActive = fpAbstraction != NULL && fpAbstraction->active();
    if (!bm->UserFlags.construct_counterexample_flag
        && !ufActive
        && lra_coordinator == NULL
        && !fpActive
        )
      return SOLVER_INVALID;

    bm->GetRunTimes()->start(RunTimes::CounterExampleGeneration);
    CounterExampleMap.clear();
    ComputeFormulaMap.clear();
    arrayCompletions.clear();

    // By reference: the map holds an entry for every symbol ever bit-blasted,
    // and copying it here cost that much again on every refinement round.
    // ConstructCounterExample only ever iterates it.
    const ToSATBase::ASTNodeToSATVar& satVarToSymbol =
        tosat->SATVar_to_SymbolIndexMap();
    ConstructCounterExample(SatSolver, satVarToSymbol, ufActive || fpActive);
    if (bm->UserFlags.stats_flag && bm->UserFlags.print_nodes_flag)
    {
      ToSATBase::ASTNodeToSATVar m = tosat->SATVar_to_SymbolIndexMap();
      PrintSATModel(SatSolver, m);
    }
    // Array equality: the consistency checker runs on every candidate
    // whenever the current solve has an active lowered equality -- even when
    // STP's ordinary model evaluation already failed -- and an array
    // conflict takes priority. In an active solve every read belongs to
    // this checker, so only its array lemmas can rule such a candidate
    // out; skipping an ordinary-false candidate could therefore loop
    // without progress.
    // A candidate is reported satisfiable only when both checks pass
    // on the same assignment. Any active satisfiable candidate is
    // required below to have a fully bound graph.
    //
    // The checker runs before the ordinary evaluation so that its
    // conflict-free fixed point can be published into the model first:
    // an owned read that was simplified out of the transformed formula
    // is evaluated from the certified array contents, which must agree
    // with every observation the propagation derived (e.g. a read
    // observing a value across a true array equality). Publication and
    // the verification of the scalar names against the completed model
    // happen inside checkCandidate.
    ExtensionalityContext* ext = bm->getExtensionalityIfAny();
    const bool extRegistered = ext != NULL && ext->active();
    if (extRegistered && !ext->checkerReady())
      FatalError("array-equality: a SAT candidate reached model checking "
                 "before the complete array graph was bound");
    const bool extActive = extRegistered;
    ExtensionalityContext::CandidateOutcome extOutcome =
        ExtensionalityContext::EXT_SKIPPED;
    if (extActive)
      extOutcome = ext->checkCandidate(this);

    // A conflicting candidate has no certified array model. Its complete
    // checker certificate is already pending, so do not run ordinary model
    // evaluation: that path is allowed to fill defaults and caches for a
    // completed model, which this candidate deliberately is not.
    if (extOutcome == ExtensionalityContext::EXT_CONFLICT)
    {
      if (lra_coordinator != NULL)
      {
        lra_coordinator->noteArrayOutcome(false);
        ClearAllTables();
      }
      if (!ext->hasPendingLemma())
        FatalError("array-equality: a checker conflict has no pending lemma");
      if (bm->UserFlags.stats_flag)
        std::cerr << "Theory coordination: EXTCHK conflict; UFCHK and "
                     "ordinary replay skipped"
                  << std::endl;
      bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
      return SOLVER_UNDECIDED;
    }
    if (extActive && extOutcome != ExtensionalityContext::EXT_CONSISTENT)
      FatalError("array-equality: the checker could neither certify nor "
                 "refute a materialized candidate");
    if (lra_coordinator != NULL && extActive)
    {
      lra_coordinator->noteArrayOutcome(true);
      if (!lra_coordinator->ready())
      {
        bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
        return lraStopped(bm, lra_coordinator, "recording an array outcome");
      }
    }
    if (lra_coordinator != NULL && !extActive)
    {
      lra_coordinator->noteArrayNotApplicable();
      if (!lra_coordinator->ready())
      {
        bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
        ClearAllTables();
        return lraStopped(bm, lra_coordinator, "recording an array outcome");
      }
    }

    // Theory ownership remains disjoint. The coordinator invokes UFCHK only
    // after EXTCHK accepted this exact candidate, and a UF conflict ends the
    // round before any ordinary model replay.
    UFCandidateOutcome ufOutcome = UFCandidateOutcome::Skipped;
    if (ufActive)
      ufOutcome = ufTheoryAdapter->checkCandidate(*this);
    if (ufOutcome == UFCandidateOutcome::Conflict)
    {
      if (!ufTheoryAdapter->hasPendingLemma())
        FatalError("UFCHK reported a conflict without a pending lemma");
      if (bm->UserFlags.stats_flag)
        std::cerr << "Theory coordination: EXTCHK "
                  << (extActive ? "accepted" : "skipped")
                  << "; UFCHK conflict; ordinary replay skipped"
                  << std::endl;
      bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
      return SOLVER_UNDECIDED;
    }
    if (ufOutcome == UFCandidateOutcome::InternalError)
      FatalError(("UFCHK internal error: " + ufTheoryAdapter->diagnostic())
                     .c_str());
    if (ufActive && ufOutcome != UFCandidateOutcome::Consistent)
      FatalError("UFCHK could neither certify nor refute an active candidate");

    // The floating-point abstraction, after every lower-level owner has
    // accepted the candidate: the bit-vector abstraction is faithful, and
    // any array or UF producer of an operand has been certified, so the
    // operand values the exact evaluator reads are the candidate's. A
    // disagreement leaves a lemma pending and ends the round before the
    // ordinary replay, which would otherwise re-evaluate the original
    // operation the surrogate stood for and reject the candidate without
    // anything to refine.
    ASTNode orig_result;
    if (fpAbstraction != NULL && fpAbstraction->active())
    {
      const FpAbstraction::Outcome fpOutcome =
          fpAbstraction->checkCandidate(*this);
      if (fpOutcome == FpAbstraction::Outcome::Conflict ||
          fpOutcome == FpAbstraction::Outcome::Restart)
      {
        if (fpOutcome == FpAbstraction::Outcome::Conflict &&
            !fpAbstraction->hasPendingLemma())
          FatalError("FPCHK reported a conflict without a pending lemma");
        // The surrogates are wrong; the candidate's values for the
        // original symbols may nevertheless satisfy the original formula,
        // which mentions no surrogate and evaluates every operation
        // exactly. When they do, the candidate is a model and nothing
        // needs refining: the ordinary replay, run before the lemmas
        // rather than after them. Not under an active array equality: the
        // replay decides such an equality by its lowering, and a read of
        // an owned array from the contents the checker certified, both
        // relative to the surrogates' values, so it is not an exact
        // evaluation of the original formula there and cannot certify a
        // candidate whose surrogates are wrong -- it accepted one that
        // equated an array to a store of a product the exact product
        // refuted. Nor after the eager arm decided the equalities: it
        // retires the records, so the checker is not active, but each
        // proxy is still the SAT solver's answer under the surrogates.
        if (bm->UserFlags.fp_abstraction_repair && fpRepairAllowed &&
            !extActive && !(ext != NULL && ext->lowersAnyEquality()))
          orig_result = ComputeFormulaUsingModel(original_input);
        if (orig_result == ASTTrue)
        {
          fpAbstraction->acceptRepairedCandidate();
          if (bm->UserFlags.stats_flag)
            std::cerr << "Theory coordination: FPCHK refuted the candidate; "
                         "the original formula holds under it anyway"
                      << std::endl;
        }
        else
        {
          if (bm->UserFlags.stats_flag)
            std::cerr << "Theory coordination: FPCHK "
                      << (fpOutcome == FpAbstraction::Outcome::Restart
                              ? "release by restart"
                              : "conflict")
                      << "; ordinary replay skipped" << std::endl;
          bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);
          return SOLVER_UNDECIDED;
        }
      }
    }

    // check if the counterexample is good or not
    if (orig_result.IsNull())
      orig_result = ComputeFormulaUsingModel(original_input);
    if (!(ASTTrue == orig_result || ASTFalse == orig_result))
      FatalError("TopLevelSat: Original input must compute to "
                 "true or false against model");
    bm->GetRunTimes()->stop(RunTimes::CounterExampleGeneration);

    // A consistency seed is certified only if the ordinary lowered-root
    // replay accepts the same candidate. Legacy array-read refinement can
    // still reject after both independent theory checkers accepted.
    if (ufActive && orig_result != ASTTrue)
      ufTheoryAdapter->invalidateCertifiedModel();

    // The scalar replay above deliberately sees the semantic root. Once it
    // accepts, complete the independently retained public root pointwise from
    // the certified durable-handle map and replay that too. This is both the
    // model sanity check and the proof that no public reader needs a lowered
    // @uf_result symbol. Publication in checkCandidate precedes both replays;
    // a failure withdraws it before reporting the integration error.
    if (ufActive && orig_result == ASTTrue)
    {
      std::string diagnostic;
      if (!UFModel::replayPublicRoot(*this, *ufTheoryAdapter, diagnostic))
      {
        ufTheoryAdapter->invalidateCertifiedModel();
        FatalError(("UF public-model replay failed: " + diagnostic).c_str());
      }
    }

    if (lra_coordinator != NULL)
    {
      lra_coordinator->noteOrdinaryOutcome(ASTTrue == orig_result);
      if (!lra_coordinator->ready())
      {
        ClearAllTables();
        return lraStopped(bm, lra_coordinator,
                          "recording an ordinary refinement outcome");
      }
      if (ASTFalse == orig_result)
        return SOLVER_UNDECIDED;
    }

    switch (ExtensionalityContext::decideCertification(
        ASTTrue == orig_result, extActive, extOutcome))
    {
      case ExtensionalityContext::ADD_EXT_LEMMA:
        // the pending certificate is retained; the extensionality refinement
        // driver installs its clause and re-solves
        return SOLVER_UNDECIDED;

      case ExtensionalityContext::INTERNAL_ERROR:
        FatalError("CallSAT_ResultCheck: the complete array checker and "
                   "the bit-blasted/model-evaluation path disagree on the "
                   "same candidate -- the array-equality integration is "
                   "broken");
        return SOLVER_ERROR; // unreachable

      case ExtensionalityContext::RETURN_SAT:
      {
        if (bm->UserFlags.check_counterexample_flag)
        {
          CheckCounterExample(SatSolver.okay(), submitted_input);
        }
        if (lra_coordinator != NULL)
        {
          const lra::CommitOutcome committed =
              lra_coordinator->verifyAndCommit(*this);
          if (committed == lra::CommitOutcome::ResourceLimit)
          {
            /* The same reading the candidate check's resource limit gets
             * above: a query this solve could not finish carries a reason,
             * where SOLVER_ERROR carries none and reaches a C caller as a
             * raw -100. */
            ClearAllTables();
            bm->noteUnknown(
                UnknownReason::Incomplete,
                !lra_coordinator->resourceLimitDetail().empty()
                    ? "the exact linear arithmetic solver could not publish "
                      "this query's model within its resource budget: " +
                          lra_coordinator->resourceLimitDetail()
                    : std::string("the exact linear arithmetic model "
                                  "publication reached no verdict"));
            return bm->unknownResult();
          }
          if (committed != lra::CommitOutcome::Committed)
          {
            ClearAllTables();
            return SOLVER_ERROR;
          }
        }

        // A caller that asked for the counterexample without an SMT-LIB 2
        // frontend to print it after the check (the API): the model in
        // SMT-LIB 2, as that frontend's -p prints it. Printed once the
        // arithmetic coordinator has committed the Real model, which an
        // uninterpreted function's Real arguments are read from.
        if ((bm->UserFlags.stats_flag ||
             bm->UserFlags.print_counterexample_flag) &&
            (!bm->UserFlags.smtlib2_parser_flag))
        {
          PrintFullCounterExampleSMTLIB2(cout);
          cout.flush();
        }
        return SOLVER_INVALID;
      }

      case ExtensionalityContext::RUN_HOST_REFINEMENT:
      default:
        return SOLVER_UNDECIDED;
    }
  }
  else
  {
    // Control should never reach here
    // PrintOutput(true);
    if (lra_coordinator != NULL)
    {
      lra_coordinator->failClosed("SAT solver became not-okay after a satisfiable result");
      ClearAllTables();
    }
    return SOLVER_ERROR;
  }
}
}
