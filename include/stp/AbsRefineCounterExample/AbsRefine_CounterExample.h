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

#ifndef CTREXAMPLE_H
#define CTREXAMPLE_H

#include "stp/AST/AST.h"
#include "stp/AbsRefineCounterExample/ArrayTransformer.h"
#include "stp/FloatBlaster/FloatBlaster.h"
#include "stp/FloatBlaster/rounding_modes.h"
#include "stp/STPManager/STPManager.h"
#include "stp/Simplifier/Simplifier.h"
#include "stp/ToSat/ToSATBase.h"
#include <functional>
#include <set>

namespace stp
{
// Polarity control for the reified bit-vector equality helper. LEFT_ONLY
// constrains (bits equal -> literal), RIGHT_ONLY constrains
// (literal -> bits equal), BOTH gives the full equivalence.
enum class Polarity
{
  LEFT_ONLY,
  RIGHT_ONLY,
  BOTH
};

// Resolve (or freshly allocate) the SAT variable vector of a SYMBOL.
void getSatVariables(const ASTNode& a, vector<unsigned>& v_a,
                     SATSolver& SatSolver, ToSATBase::ASTNodeToSATVar& satVar);

// Adds clauses constraining a fresh SAT variable to (partially) reify
// the bit-vector equality a = b, and returns that variable.
uint32_t getEquals(SATSolver& SatSolver, const ASTNode& a, const ASTNode& b,
                   ToSATBase::ASTNodeToSATVar& satVar,
                   Polarity polary = Polarity::BOTH);

class FpAbstraction;
class FpEncodingContext;
class ArrayReadRefinementProgress;
class UFTheoryAdapter;
class UFSearchPropagator;
namespace lra {
class LraCoordinator;
}

class AbsRefine_CounterExample // not copyable
{
private:
  // Handy defs
  ASTNode ASTTrue, ASTFalse, ASTUndefined;

  // Data structure that holds the counterexample
  ASTNodeMap CounterExampleMap;

  // This memo map is used by the ComputeFormulaUsingModel()
  ASTNodeMap ComputeFormulaMap;

  // Ptr to STPManager
  STPMgr* bm;

  // Ptr to Simplifier
  Simplifier* simp;

  // Ptr to ArrayTransformer
  ArrayTransformer* ArrayTransform;

  // Non-owning observer of STP's solve-local source-to-carrier mapping.
  // STP clears this before destroying or replacing the context.
  FpEncodingContext* fpEncodingContext;

  // Non-zero while an already-lowered source expression is being evaluated.
  // Its descendants retain source-sort metadata, but must not be lowered a
  // second time merely because of that metadata.
  unsigned int fpEncodedEvaluationDepth;

  // Non-owning current solve-mode coordinator. STP owns the fresh-query
  // adapter; IncrementalSolver owns the exact-stack adapter.
  UFTheoryAdapter* ufTheoryAdapter;
  UFSearchPropagator* ufSearchPropagator;

  // Non-owning floating-point abstraction of the current batch solve, NULL
  // when nothing was abstracted. Its checker runs on every candidate after
  // the array and UF checkers and before the ordinary replay.
  FpAbstraction* fpAbstraction;
  bool fpRepairAllowed;

  FpEncodingContext& requireFpEncodingContext() const;

  // Re-evaluates the query the user actually submitted against the
  // finished model. This must not reconstruct the formula from STPMgr's
  // assertion/query registry: solve-boundary passes (notably opaque
  // array-equality lowering) are local to the root handed to the solve
  // and deliberately do not mutate that public registry.
  //
  // checked_input is the root as submitted, *before* array-equality
  // lowering -- not the semantic root the solve ran on. Passing the
  // semantic root instead would re-ask a question the caller has
  // already had answered, and the memo would answer it from cache.
  //
  // Be precise about what the extra reach buys, because it is less than
  // it looks: an opaque ARRAY_EQ is still present in this root, but it
  // is evaluated through its recorded lowering, which is the value the
  // verdict already rested on. So this walk covers the Boolean skeleton
  // the lowering rebuilt around the equalities -- not the equalities.
  // Their own content is checked separately, by comparing each
  // abstraction variable against the array cells the model publishes
  // (ExtensionalityContext::recheckCertifiedEqualities, called at the
  // end of this function).
  void CheckCounterExample(bool t, const ASTNode& checked_input);

  // Accepts a term and turns it into a constant-term w.r.t
  // The cells the model records for a set of array nodes, keyed by
  // (array, index) with the index normalised to its plain bit-vector
  // spelling.
  //
  // Keyed that way on purpose. A cell is a property of the *value* of
  // its index, but a floating-point constant interns apart from the
  // plain constant with its bits -- so 1.0f and 0x3F800000 are two
  // nodes naming one cell, and looking a cell up by building a READ
  // node asks about the spelling. Whichever spelling the model happened
  // to record under would be found and the other missed, and the miss
  // completes to zero: one array reads a cell the other does not, and
  // two equal arrays are reported as differing.
  std::map<ASTNode, ASTNode> arrayCompletions; // see setArrayCompletions

  typedef std::map<std::pair<ASTNode, ASTNode>, ASTNode> ModelCells;
  void CollectModelCells(const ASTNodeSet& arrays, ModelCells& out);

  // The value the model gives one cell of an array term, without
  // recording anything: the recorded cell if there is one, else the
  // written value if a write at this level hits the index, else the
  // same question one level down, else defaultCellValue. Answers with a
  // plain bitvector constant, for the reason given on
  // TermToConstTermUsingModel below -- its results are compared by
  // node identity.
  ASTNode ReadUsingModel(const ASTNode& arrayTerm,
                         const ASTNode& concreteIndex,
                         const ModelCells& cells);

  // The array-valued nodes an array term is built from -- itself, the
  // base of every write, both branches of every array if-then-else.
  // These are the nodes the model can hold cells against.
  void CollectArrayNodes(const ASTNode& arrayTerm, ASTNodeSet& out) const;

  // counter_example. Always answers with a plain bitvector constant: a
  // float constant interns separately from the bitvector constant with
  // the same bits, and evaluation results are compared (write-hit
  // tests, counterexample-map keys) by node identity, so bits equal
  // must mean nodes equal.
  ASTNode TermToConstTermUsingModel(const ASTNode& term,
                                    bool ArrayReadFlag = true);

private:
  // Which of the three evaluations below a frame of the walk is running.
  enum Job
  {
    EvalFormula,
    EvalTerm,
    EvalExpand
  };

  // Evaluating a formula evaluates its terms, a term its if-then-else
  // condition, and a read over a write the expansion of that write chain and
  // then the terms in it -- once per level of the input, which is the input's
  // choice and can be deeper than the stack holds. So the three are one walk
  // with its frames on the heap rather than three sets of call frames. See
  // DeepDag_Test.cpp.
  class EvaluationDriver;
  ASTNode evaluate(Job job, const ASTNode& n, bool topArrayReadFlag);

public:

  ASTNode Expand_ReadOverWrite_UsingModel(const ASTNode& term,
                                          bool ArrayReadFlag = true);

  void CopySolverMap_To_CounterExample(void);

  // Converts a vector of bools to a BVConst
  ASTNode BoolVectoBVConst(const vector<bool>* w, const unsigned int l);

  // Converts MINISAT counterexample into an AST memotable (i.e. the
  // function populates the datastructure CounterExampleMap)
  void ConstructCounterExample(
      SATSolver& newS,
      const ToSATBase::ASTNodeToSATVar& satVarToSymbol,
      bool internalCandidateRequired = false);

  // Prints MINISAT assigment one bit at a time, for debugging.
  void PrintSATModel(SATSolver& S, ToSATBase::ASTNodeToSATVar& satVarToSymbol);

public:
  AbsRefine_CounterExample(STPMgr* b, Simplifier* s, ArrayTransformer* at)
      : bm(b), simp(s), ArrayTransform(at), fpEncodingContext(NULL),
        fpEncodedEvaluationDepth(0), ufTheoryAdapter(NULL),
        ufSearchPropagator(NULL),
        fpAbstraction(NULL), fpRepairAllowed(true)
  {
    ASTTrue = bm->CreateNode(TRUE);
    ASTFalse = bm->CreateNode(FALSE);
    ASTUndefined = bm->CreateNode(UNDEFINED);
  }

  void setFpEncodingContext(FpEncodingContext* context)
  {
    fpEncodingContext = context;
  }

  void setUFTheoryAdapter(UFTheoryAdapter* adapter)
  {
    ufTheoryAdapter = adapter;
  }
  void setUFSearchPropagator(UFSearchPropagator* propagator)
  {
    ufSearchPropagator = propagator;
  }
  void setFpAbstraction(FpAbstraction* abstraction)
  {
    fpAbstraction = abstraction;
  }
  // Whether a refuted floating-point candidate may be accepted because the
  // ordinary replay holds under it (--fp-abstraction-repair). The replay is
  // the certifier on the batch pipeline and on the incremental driver's
  // written-out routes, and the repair is sound exactly there; on the
  // driver's array-refinement routes the read table is still being refined
  // around the candidate, the replay is not the certifier, and an accept
  // wedges the refinement coordination, so those routes turn it off.
  void setFpRepairAllowed(bool allowed) { fpRepairAllowed = allowed; }
  UFTheoryAdapter* getUFTheoryAdapter() const { return ufTheoryAdapter; }

  // `visible` decides which of the manager's symbols are entries of this
  // model. The manager's table holds every symbol ever interned -- a
  // declaration a pop has since removed, a name a later declaration has
  // rebound, and the solver's own circuit-shape symbols among them -- so a
  // caller that has a notion of scope passes it. Without one every symbol is
  // printed, which is what the API's own debug print wants.
  using SymbolVisible = std::function<bool(const ASTNode&)>;
  void PrintFullCounterExampleSMTLIB2(std::ostream& os,
                                      const SymbolVisible& visible = {});
  // The define-fun of every active uninterpreted function.
  void PrintFunctionModelsSMTLIB2(std::ostream& os);
  // Fatal if applications were lowered and nothing is certified: the
  // defaults a sat model's readers fall back on are not a model then.
  void requireCertifiedFunctionModel() const;
  void outputLine(std::ostream& os, const ASTNode &f, ASTNode se);
  
  void PrintArrayValueSMTLIB2(std::ostream& os, const ASTNode& array);
  // The model value of n, printed as a term of n's sort.
  void PrintValueSMTLIB2(std::ostream& os, const ASTNode& n);

  void ClearCounterExampleMap(void) { CounterExampleMap.clear(); }

  void ClearComputeFormulaMap(void) { ComputeFormulaMap.clear(); }

  // Full incremental encoding-epoch reclamation. Ordinary solves retain the
  // buckets for model reuse; a relief rotation drops a previous model's hash
  // table high-water allocation after that model has been invalidated.
  void ReleaseModelStorage(void)
  {
    ASTNodeMap().swap(CounterExampleMap);
    ASTNodeMap().swap(ComputeFormulaMap);
  }

  // Publish an array observation certified by the array-equality
  // consistency check: READ over a constant index mapped to its
  // concrete value. A different existing value is an integration
  // error, never a choice between two model authorities.
  void InsertIntoCounterExampleMap(const ASTNode& key, const ASTNode& value)
  {
    ASTNodeMap::const_iterator it = CounterExampleMap.find(key);
    if (it != CounterExampleMap.end() && !(it->second == value))
      FatalError("array-equality: certified array observation conflicts with "
                 "an existing counterexample entry",
                 key);
    CounterExampleMap[key] = value;
  }

  // Exact lookup in the materialized SAT assignment. Unlike the general
  // model evaluator, this never invents a default for a symbol that was
  // absent from the bit-blast. The extensionality checker uses it for
  // every scalar name on which a refinement certificate depends.
  ASTNode LookupAssignedValue(const ASTNode& key) const
  {
    ASTNodeMap::const_iterator it = CounterExampleMap.find(key);
    return it == CounterExampleMap.end() ? ASTNode() : it->second;
  }

  // queries the counterexample, and returns the value corresponding
  // to e
  ASTNode GetCounterExample(const ASTNode& e);

  // Model access for the array-equality consistency checker: must work
  // mid-solve on the current candidate, regardless of the ValidFlag
  // left over from an earlier query in incremental use.
  ASTNode ModelValueOfTerm(const ASTNode& t)
  {
    return TermToConstTermUsingModel(t, false);
  }
  ASTNode ModelValueOfFormula(const ASTNode& f)
  {
    return ComputeFormulaUsingModel(f);
  }

  // queries the counterexample, and returns a vector of index-value pairs for e
  vector<std::pair<ASTNode, ASTNode>> GetCounterExampleArray(bool t,
                                                             const ASTNode& e);
  // The same for every array symbol in `arrays` at once, keyed by the array:
  // one walk over the counterexample however many arrays there are.
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>>
  GetCounterExampleArrays(bool t, const vector<ASTNode>& arrays);

  // The observed (index, value) model entries of one array symbol,
  // deduplicated per concrete index and sorted in ascending unsigned
  // index order. Shared by the programmatic model API and the SMT-LIB2
  // model printer so both surfaces expose the same deterministic
  // observations.
  vector<std::pair<ASTNode, ASTNode>>
  GetSortedArrayModelEntries(const ASTNode& arraySym);
  // The same for every array symbol in `arraySyms`, keyed by the array
  // (one with no entries has none), from one walk over the counterexample.
  std::map<ASTNode, vector<std::pair<ASTNode, ASTNode>>>
  GetSortedArrayModelEntries(const vector<ASTNode>& arraySyms);

  int CounterExampleSize(void) const
  {
    return static_cast<int>(CounterExampleMap.size());
  }

  // FIXME: This is bloody dangerous function. Hack attack to take
  // care of requests from users who want to store complete
  // counter-examples in their own data structures.
  ASTNodeMap GetCompleteCounterExample() { return CounterExampleMap; }

  // Computes the truth value of a formula w.r.t counter_example
  ASTNode ComputeFormulaUsingModel(const ASTNode& form);

  // QueryFormulaAgainstModel() saves and restores the two maps that
  // ComputeFormulaUsingModel() mutates (the model, CounterExampleMap, and
  // its memo, ComputeFormulaMap) on every call, so a caller that evaluates
  // many Boolean leaves of one formula against one model pays that
  // save/restore per leaf -- O(model size) each, and the model grows with an
  // incremental session's base. This holds one save for a whole run of
  // unguarded ComputeFormulaUsingModel() calls and restores once at scope
  // exit. Rollback semantics match the per-call guard: every entry the run
  // materialised is undone. Sound to batch because materialisation is
  // deterministic in the fixed model, so a default one leaf writes is the
  // same value the next leaf would have written.
  class ModelQueryScope
  {
    AbsRefine_CounterExample& ce_;
    ASTNodeMap savedCells_;
    ASTNodeMap savedFormulas_;

  public:
    explicit ModelQueryScope(AbsRefine_CounterExample& ce)
        : ce_(ce), savedCells_(ce.CounterExampleMap),
          savedFormulas_(ce.ComputeFormulaMap)
    {
    }
    ~ModelQueryScope()
    {
      ce_.CounterExampleMap = std::move(savedCells_);
      ce_.ComputeFormulaMap = std::move(savedFormulas_);
    }
    ModelQueryScope(const ModelQueryScope&) = delete;
    ModelQueryScope& operator=(const ModelQueryScope&) = delete;
  };

  // Do two array terms denote the same array in the finished model?
  //
  // Decided from the model alone -- no abstraction variable, no
  // record, no lowering -- so it can answer for an equality the solve
  // never reasoned about, and it is an independent opinion where the
  // solve did. Cells the model records nothing for read as
  // defaultCellValue, which is the completion the model printer and the
  // programmatic model API both apply, so the answer is the one a
  // reader of the printed model would get.
  //
  // The cells at which two array terms can differ are finite and
  // known: every index the model records against an array either term
  // is built from, plus every index written to by a write in either
  // term. Anywhere else both terms read the same default.
  bool ArraysEqualUsingModel(const ASTNode& left, const ASTNode& right);

  // The array a term is built over once the model decides its
  // if-then-elses and its writes are peeled (a substituted symbol is
  // followed to its definition): the array whose completion its
  // unobserved cells hold.
  ASTNode BaseUnderModel(const ASTNode& arrayTerm);

  // Whether ArraysEqualUsingModel can answer about this array term at
  // all. Ask before asking; see the definition for the one case it
  // cannot.
  bool arrayEqualityIsModelDecidable(const ASTNode& arrayTerm) const;

  // What a cell of this array holds when the model records nothing for
  // it.
  //
  // Every reader of a published model has to answer this identically:
  // the printer emits it as the constant array underneath the observed
  // cells, ReadUsingModel and the read evaluator return it for an index
  // with no entry, and the array-equality checker completes both sides
  // with it before comparing contents. A site that disagrees makes the
  // model contradict itself -- an equality reads false through its
  // lowering's reads while the printed arrays are identical -- and that
  // is invisible until something compares two of the answers. So the
  // value is decided once, here, and every site asks rather than
  // spelling it out.
  //
  // Keyed on the array because it is a property of the element sort,
  // not of the element width: RoundingMode is a one-hot encoding whose
  // all-zero pattern denotes no mode at all, so a five-bit array of
  // modes cannot be completed with the same constant a five-bit array
  // of bitvectors is.
  //
  // Two arrays answer with something other than the sort's plain default.
  // A constant array (a CONST_ARRAY node), or a write chain over one,
  // answers with the constant array's default. An array the array-equality
  // checker connected to a constant array in the certified candidate
  // (through a true equality, a selected if-then-else branch or a write)
  // answers with that default too: the checker publishes it through
  // setArrayCompletions, and without it the printed model of an array
  // equated with a constant array would fill its unobserved cells with
  // zero and fail to satisfy the equality.
  ASTNode defaultCellValue(const ASTNode& arrayTerm);

  // The unobserved-cell completions the array-equality checker certified
  // for one candidate: array node -> plain constant. Cleared with the
  // tables, so a completion never outlives the candidate it belongs to.
  void setArrayCompletions(const std::map<ASTNode, ASTNode>& completions);

  // Whether the distinct index values `indexes` (plain constants) are every
  // value of the index sort, so that no cell is left for a completion to
  // decide: a declared sort's elements where the array-equality checker
  // gave it some (STPMgr::declaredSortDomain), otherwise its values as
  // ExtChecker::indexValueCount counts them.
  bool indexesCoverSort(const SourceSort& index, unsigned width,
                        const std::set<ASTNode>& indexes) const;
  // The value an array term's unobserved cells hold when it is not the
  // sort's plain default: the default of the constant array it is built
  // over (directly, through a write chain, a selected if-then-else branch
  // or an equality propagation substituted away), or the checker's
  // completion for the array it is built over. False for a plain array.
  bool arrayCompletion(const ASTNode& array, ASTNode& out);

  // The mode a RoundingMode carrier with nothing behind it denotes.
  // defaultCellValue publishes it for an unobserved cell of an array of
  // modes, and the symbol and read arms of the evaluator publish it for a
  // term the model records nothing for. It is spelled out once here so
  // that a carrier the model *does* record, and no live constraint
  // reached, is completed with the same mode rather than a second choice.
  ASTNode defaultRoundingMode() const;

  // The value to publish for a RoundingMode-sorted term the solve
  // assigned `carrier` bits.
  //
  // Twenty-seven of the carrier's thirty-two patterns denote no mode, and
  // every mode the current formula names is pinned to the five -- by the
  // declaration, by UF lowering, by FpTotalise, by the array transform
  // where it mints a cell. So a carrier that denotes nothing did not
  // escape a pin: it is bits no constraint of this solve reached, a
  // don't-care exactly like the cell no observation covers, and owed the
  // same completion. Anything that does denote a mode is the solve's
  // answer and is returned untouched.
  ASTNode completeRoundingMode(const ASTNode& carrier) const;

  // ComputeFormulaUsingModel for a caller asking a question about the
  // model rather than assembling it: whatever the evaluation would
  // have recorded is rolled back. See the note on ModelQuery in the
  // implementation for why that matters.
  ASTNode QueryFormulaAgainstModel(const ASTNode& form);

  /****************************************************************
   * Array Refinement functions                                   *
   ****************************************************************/
  // original_input is the semantic root this solve ran on, and is what
  // the model is evaluated against to decide the verdict. submitted_input
  // is the root as the user handed it over, before array-equality
  // lowering; it differs only when lowering did something, and it is
  // what --check-counterexample re-evaluates. Callers with no lowered
  // form to distinguish pass the same node twice.
  SOLVER_RETURN_TYPE
  CallSAT_ResultCheck(SATSolver& SatSolver, const ASTNode& modified_input,
                      const ASTNode& original_input,
                      const ASTNode& submitted_input, ToSATBase* tosat,
                      bool refinement
                      , lra::LraCoordinator* lra_coordinator = NULL
                      );

  SOLVER_RETURN_TYPE
  SATBased_ArrayReadRefinement(SATSolver& newS, const ASTNode& original_input,
                               ToSATBase* tosat,
                               ArrayReadRefinementProgress* progress = NULL);

  // Per-refinement-call state for the chain lemmas: each row's emission
  // frontier and its guard-equality SAT variables, kept across rounds so
  // circuits are built once and clauses never repeat.
  struct ChainLemmaState
  {
    std::map<ASTNode, size_t> frontiers;
    std::map<ASTNode, std::vector<int64_t>> guards;
  };

  // One same-candidate legacy array-read refinement step.  It may encode one
  // deterministic checker-owned batch, but never invokes SAT; the LRA
  // coordinator's outer loop owns the following re-solve.
  bool AddArrayReadRefinementForCandidate(
      SATSolver& solver, ToSATBase* tosat,
      ArrayReadRefinementProgress* progress = NULL);

  // Path lemmas for the abstracted write-chain reads: with emitAll false,
  // every clause up to each violated row's model resolution point; with
  // emitAll true, every clause of every row (the complete case split, so
  // the next solve decides). Returns how many lemmas were added.
  size_t emitChainReadLemmas(SATSolver& SatSolver, ToSATBase* tosat,
                             bool emitAll,
                             ArrayReadRefinementProgress* progress,
                             ChainLemmaState* state);

  void ClearAllTables(void)
  {
    CounterExampleMap.clear();
    ComputeFormulaMap.clear();
    arrayCompletions.clear();
  }

  ~AbsRefine_CounterExample() { ClearAllTables(); }
};

} // end of namespace
#endif
