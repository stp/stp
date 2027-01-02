/********************************************************************
 * AUTHORS: Andrew Teylu
 *
 * BEGIN DATE: January 2021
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

#include "stp/FloatBlaster/FloatBlast.h"

#include "stp/FloatBlaster/FloatBlaster.h"

#include "stp/FloatBlaster/symbolic_fp.h"

#include <cassert>
#include <cstdint>
#include <limits>
#include <unordered_map>

namespace stp
{

class FloatBlast::Impl
{
public:
  Impl(STPMgr* bm_, bool lowerEverything)
      : bm(bm_), node_factory(bm_->defaultNodeFactory),
        lower_everything(lowerEverything)
  {
  }

  // Will the bit-blaster take this *value* operation natively, leaving the
  // source node for it to encode? Never in a context that lowers everything:
  // the model evaluator reduces a term over a model and has no native
  // circuits of its own, so it needs the operation spelled out whatever the
  // bit-blaster would do with it.
  //
  // Predicates are not asked. A surviving comparison or classification is a
  // Boolean over packed operands that the evaluator has always handled, and
  // the direct add-isZero encoding is a specialization of the SymFPU
  // construction rather than a hand-off to the bit-blaster.
  bool native(bool userFlag) const
  {
    return lower_everything ? false : userFlag;
  }

  ASTNode topLevel(const ASTNode& n)
  {
    if (bm->defaultNodeFactory != node_factory)
      FatalError("FloatBlast reused after the node factory changed");

    // SymFPU's STP backend is thread-local rather than object-local. Another
    // checker may have used this thread since our previous model query.
    symbolic_fp::init(bm);

    traversal_cache.clear();
    const ASTNode out = lower(n);
    traversal_cache.clear();
    assert(native_depth == 0 && native_log.empty() &&
           native_tentative.empty());
    return out;
  }

  const FloatBlast::Statistics& statistics() const noexcept { return stats; }

private:
  typedef std::unordered_map<ASTNode, std::unique_ptr<symbolic_fp::uf>,
                             ASTNode::ASTNodeHasher, ASTNode::ASTNodeEqual>
      UnpackedMap;

  // The native arithmetic circuits currently materialise IEEE biases and
  // exponent envelopes in `unsigned`, and their logarithmic-width helpers
  // use `1u << bit`. Keep every such value strictly below unsigned's sign
  // bit and every shift count within the host type. SMT-LIB admits wider
  // formats; those remain supported through the ordinary SymFPU lowering.
  static bool consumeNativeFpEnvelope(std::uintmax_t& remaining,
                                      std::uintmax_t amount)
  {
    if (amount >= remaining)
      return false;
    remaining -= amount;
    return true;
  }

  static bool nativeFpExponentIsSafe(unsigned eb)
  {
    const unsigned digits = std::numeric_limits<unsigned>::digits;
    return eb >= 2 && eb <= digits - 2;
  }

  static std::uintmax_t nativeFpBias(unsigned eb)
  {
    assert(nativeFpExponentIsSafe(eb));
    return (std::uintmax_t{1} << (eb - 1)) - 1;
  }

  static std::uintmax_t nativeFpEnvelopeLimit()
  {
    // 2^(digits - 1), without adding one to unsigned's maximum.
    return static_cast<std::uintmax_t>(std::numeric_limits<unsigned>::max() /
                                       2) +
           1;
  }

  static bool nativeFpArithmeticFormatIsSafe(const SourceSort& sort)
  {
    if (sort.kind() != SourceSort::Kind::FloatingPoint)
      return false;

    const unsigned eb = sort.exponentWidth();
    const unsigned sb = sort.significandWidth();
    if (sb < 2 || !nativeFpExponentIsSafe(eb))
      return false;

    // BBfpExpWidth must represent bias + 2*sb + 4 without reaching a
    // shift by numeric_limits<unsigned>::digits. This also bounds every
    // doubled width and logarithmic shift amount used by BBfpAdd/BBfpMul.
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    return consumeNativeFpEnvelope(remaining, nativeFpBias(eb)) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, 4);
  }

  // fp.rem's frame is one bit per unit of exponent difference, the same
  // count SymFPU would have unrolled, so it inherits the same support
  // limit: past it the circuit is not worth building at all.
  static bool nativeFpRemFormatIsSafe(const SourceSort& sort)
  {
    if (!nativeFpArithmeticFormatIsSafe(sort))
      return false;
    const unsigned eb = sort.exponentWidth();
    const unsigned sb = sort.significandWidth();
    if (!FloatBlaster::remSupported(eb, sb))
      return false;
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    return consumeNativeFpEnvelope(remaining, std::uintmax_t{1} << eb) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, 8);
  }

  static bool nativeFpConvFormatIsSafe(const SourceSort& sort, unsigned n)
  {
    if (!nativeFpArithmeticFormatIsSafe(sort))
      return false;

    // BBfpConvExpWidth must represent bias + n + 2*sb + 8, where n is the
    // integer's width: converting an n-bit integer produces an exponent
    // that large.
    const unsigned eb = sort.exponentWidth();
    const unsigned sb = sort.significandWidth();
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    return consumeNativeFpEnvelope(remaining, nativeFpBias(eb)) &&
           consumeNativeFpEnvelope(remaining, n) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, 8);
  }

  static bool nativeFpFmaFormatIsSafe(const SourceSort& sort)
  {
    if (!nativeFpArithmeticFormatIsSafe(sort))
      return false;

    // BBfpFmaExpWidth must represent 3*bias + 8*sb + 16: the adder frame is
    // about 4sb bits, so the leading-zero count subtracted from the
    // exponent is that large, over a product exponent spanning two biases.
    const unsigned eb = sort.exponentWidth();
    const unsigned sb = sort.significandWidth();
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    const std::uintmax_t bias = nativeFpBias(eb);
    return consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, 8 * std::uintmax_t{sb}) &&
           consumeNativeFpEnvelope(remaining, 16);
  }

  // fp.min, fp.max and FP_TO_IEEE_BV read packed fields and mux; they form
  // no exponent bounds at all, so they need only a well-formed format.
  static bool nativeFpFieldFormatIsSafe(const SourceSort& sort)
  {
    return sort.kind() == SourceSort::Kind::FloatingPoint &&
           sort.significandWidth() >= 2 && sort.exponentWidth() >= 2;
  }

  static bool nativeFpDivFormatIsSafe(const SourceSort& sort)
  {
    if (!nativeFpArithmeticFormatIsSafe(sort))
      return false;

    // BBfpDivExpWidth must represent 3*bias + 2*sb + 8: division normalises
    // both significands first, so each exponent moves by up to sb-1 and
    // their difference spans three biases rather than one.
    const unsigned eb = sort.exponentWidth();
    const unsigned sb = sort.significandWidth();
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    const std::uintmax_t bias = nativeFpBias(eb);
    return consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, bias) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, sb) &&
           consumeNativeFpEnvelope(remaining, 8);
  }

  static bool nativeFpToFpFormatsAreSafe(const SourceSort& source,
                                         const SourceSort& target)
  {
    if (source.kind() != SourceSort::Kind::FloatingPoint ||
        target.kind() != SourceSort::Kind::FloatingPoint)
      return false;

    const unsigned eb1 = source.exponentWidth();
    const unsigned sb1 = source.significandWidth();
    const unsigned eb2 = target.exponentWidth();
    const unsigned sb2 = target.significandWidth();
    if (sb1 < 2 || sb2 < 2 || !nativeFpExponentIsSafe(eb1) ||
        !nativeFpExponentIsSafe(eb2))
      return false;

    // BBfpToFp sizes its signed exponent for the complete source/target
    // envelope: bias1 + sb1 + bias2 + 2*sb2 + 4.
    std::uintmax_t remaining = nativeFpEnvelopeLimit();
    return consumeNativeFpEnvelope(remaining, nativeFpBias(eb1)) &&
           consumeNativeFpEnvelope(remaining, sb1) &&
           consumeNativeFpEnvelope(remaining, nativeFpBias(eb2)) &&
           consumeNativeFpEnvelope(remaining, sb2) &&
           consumeNativeFpEnvelope(remaining, sb2) &&
           consumeNativeFpEnvelope(remaining, 4);
  }

  symbolic_fp::floatingPointTypeInfo formatOf(const ASTNode& n) const
  {
    const SourceSort sort = n.GetSourceSort();
    if (sort.kind() != SourceSort::Kind::FloatingPoint)
      FatalError("FloatBlast expected a floating-point source expression: ",
                 n);

    const unsigned int exponent = sort.exponentWidth();
    const unsigned int significand = sort.significandWidth();
    return symbolic_fp::floatingPointTypeInfo(exponent, significand);
  }

  // fp.min, fp.max, fp.to_ubv and fp.to_sbv carry one more child after
  // FpTotalise has run -- the array read supplying their unspecified answer
  // -- and the operations cannot be lowered without it. BVTypeCheck
  // deliberately accepts both arities, so the requirement is not in the
  // node's type; it was an assert here, which under NDEBUG read past the end
  // of the children instead of saying so.
  void requireTotalised(const ASTNode& n, size_t expected) const
  {
    if (n.Degree() != expected)
      FatalError("FloatBlast: this partial floating-point operation has not "
                 "been totalised; FpTotalise has to run before it is "
                 "lowered: ",
                 n);
  }

  void requireSameFormat(const ASTNode& left, const ASTNode& right) const
  {
    if (left.GetSourceSort() != right.GetSourceSort())
      FatalError("FloatBlast received floating-point operands of different "
                 "source sorts");
  }

  // An array expression the array transform rewrites without losing element
  // formats: a declared array, or an if-then-else choosing among such
  // arrays (the transform pushes a read through the mux and abstracts each
  // arm to a format-stamped stand-in). A WRITE anywhere disqualifies it --
  // see the read arm of comparisonLeaf for why. A store chain answers false
  // at its outermost node, so this never walks one; only if-then-else
  // spines recurse.
  bool writesFreeArray(const ASTNode& n)
  {
    if (n.GetKind() == SYMBOL)
      return true;
    if (n.GetKind() == ITE && n.Degree() == 3)
      return writesFreeArray(n[1]) && writesFreeArray(n[2]);
    return false;
  }

  // A predicate operand that is (or resolves to) a packed view the lowering
  // leaves in the formula: a symbol or an interned constant, and structural
  // nodes built out of those. FP constant folding is deferred solver-wide,
  // so a literal usually arrives as to_fp's three-child reinterpret form
  // over constant bits; resolve it through the canonicalising funnel
  // (CreateFPConst), the same lookthrough RemoveUnconstrained's comparison
  // rule uses. Returns null for anything else -- in particular for FP
  // operations, whose values are cached unpacked and belong on the SymFPU
  // path.
  //
  // Everything returned here ends up as a child of a surviving predicate,
  // so it must be what lowering would have left in the formula anyway: each
  // case returns the node unchanged, or a node of the same kind whose
  // children are themselves resolved this way (or lowered, for the parts
  // that are not float-sorted).
  //
  // An operation is encoded one way only. The native arms of resolveLeaf
  // take an operation a native consumer reaches, and asUnpacked builds the
  // same operation in SymFPU for any other consumer, so a term both reach
  // -- an array index wraps it in FP_TO_IEEE_BV, a stored value is packed
  // -- used to get two circuits for one value, with nothing tying them
  // together. In a Murxla query, 13 Float32 fp.rem terms encoded both ways
  // added 1.6M clauses, and a refutation SymFPU alone finishes in half a
  // minute ran past 15. The first route to commit an operation decides it:
  // an operation SymFPU has already built sends a native consumer to the
  // SymFPU path as well, where it reads the cached unpacked record rather
  // than unpacking SymFPU's packed bits again; and a native circuit a
  // consumer has kept is what a later SymFPU consumer decodes (nativeBits).
  ASTNode comparisonLeaf(const ASTNode& n)
  {
    if (lower_everything || !isNativeOperation(n))
      return resolveLeaf(n);

    const ASTNodeMap::const_iterator kept = native_cache.find(n);
    if (kept != native_cache.end())
      return kept->second;
    const ASTNodeMap::const_iterator pending = native_tentative.find(n);
    if (pending != native_tentative.end())
      return pending->second;
    if (unpacked_cache.find(n) != unpacked_cache.end())
    {
      ++stats.symfpu_shares;
      return ASTNode();
    }

    const ASTNode out = resolveLeaf(n);
    if (!out.IsNull() && isNativeOperation(out))
    {
      native_tentative[n] = out;
      native_log.push_back(n);
    }
    return out;
  }

  // The operations the arms of resolveLeaf can leave for a native circuit.
  // fp.sub never arrives: the factory spells it as fp.add of a negation.
  static bool isNativeOperation(const ASTNode& n)
  {
    switch (n.GetKind())
    {
      case FP_ADD:
      case FP_MUL:
      case FP_DIV:
      case FP_REM:
      case FP_FMA:
      case FP_SQRT:
      case FP_ROUNDTOINTEGRAL:
      case FP_MIN:
      case FP_MAX:
      case FP_TOFP_SIGNED:
      case FP_TOFP_UNSIGNED:
        return true;
      case FP_TOFP:
        return n.Degree() == 4;
      default:
        return false;
    }
  }

  // A native survivor counts as the operation's encoding only once the
  // consumer it was built for keeps it; a consumer whose other operand has
  // no packed view goes to SymFPU instead, and then the survivors built for
  // it never reach the formula. So comparisonLeaf records them tentatively,
  // and each consumer that calls it brackets the call: a consumer that
  // gives up rolls back what it recorded, and the outermost one that keeps
  // its survivor commits everything recorded so far. (A consumer can be
  // nested in another's operand -- the condition of a float if-then-else is
  // lowered from inside comparisonLeaf -- and only the outermost decision
  // is final.)
  size_t beginNativeConsumer()
  {
    ++native_depth;
    return native_log.size();
  }

  void endNativeConsumer(size_t mark, bool kept)
  {
    assert(native_depth > 0 && mark <= native_log.size());
    --native_depth;
    if (!kept)
    {
      for (size_t i = mark; i < native_log.size(); ++i)
        native_tentative.erase(native_log[i]);
      native_log.resize(mark);
      return;
    }
    if (native_depth > 0)
      return;
    for (const ASTNode& n : native_log)
    {
      const ASTNodeMap::iterator it = native_tentative.find(n);
      if (it == native_tentative.end())
        continue; // already promoted by nativeBits
      native_cache[n] = it->second;
      native_tentative.erase(it);
    }
    native_log.clear();
  }

  // The packed bits of an operation whose native circuit a consumer has
  // kept, for a SymFPU consumer to read instead of building the operation a
  // second time. fp.to_canonical_ieee_bv over the survivor is what asPacked has
  // always produced for an operation -- its canonical bits, every NaN the
  // one SymFPU encodes -- and the shape the bit-blaster already takes for
  // an array index. A survivor still pending for an enclosing consumer is
  // in the formula from here on whatever that consumer decides, so it is
  // kept.
  ASTNode nativeBits(const ASTNode& n)
  {
    ASTNodeMap::const_iterator it = native_cache.find(n);
    if (it == native_cache.end())
    {
      const ASTNodeMap::iterator pending = native_tentative.find(n);
      if (pending == native_tentative.end())
        return ASTNode();
      it = native_cache.emplace(n, pending->second).first;
      native_tentative.erase(pending);
    }
    const ASTNodeMap::const_iterator done = canonical_packed_cache.find(n);
    if (done != canonical_packed_cache.end())
      return done->second;
    ++stats.native_shares;
    const ASTNode bits = node_factory->CreateTerm(
        FP_TO_IEEE_BV, n.GetValueWidth(), it->second);
    canonical_packed_cache[n] = bits;
    return bits;
  }

  ASTNode resolveLeaf(const ASTNode& n)
  {
    if (n.Degree() == 0)
      return n;
    if (n.GetKind() == FP_TOFP && n.Degree() == 3 &&
        n[2].GetKind() == BVCONST)
    {
      const SourceSort sort = n.GetSourceSort();
      return bm->CreateFPConst(n[2], sort.exponentWidth(),
                               sort.significandWidth());
    }
    // The same reinterpretation over symbolic bits. There is nothing to
    // compute: the operand already is the packed encoding, NaN payload
    // included, which is what asPacked would have preserved anyway. Letting
    // it survive is what keeps a bit-vector-to-float reinterpretation from
    // dragging SymFPU back in, and it is the commonest shape in the mixed
    // bit-vector and floating-point logics.
    if (n.GetKind() == FP_TOFP && n.Degree() == 3 &&
        native(bm->UserFlags.fp_native_pack) &&
        nativeFpFieldFormatIsSafe(n.GetSourceSort()))
    {
      const ASTNode bits = lower(n[2]);
      if (bits == n[2])
        return n;
      return node_factory->CreateTerm(FP_TOFP, n.GetValueWidth(), n[0], n[1],
                                      bits);
    }
    // fp.neg and fp.abs are sign-bit edits on the packed encoding (IEEE-754
    // 5.5.1 quiet operations: no rounding, NaN payload untouched), so either
    // wrapped around a packed view is still a packed view: resolve the
    // operand and keep the wrapper for the bit-blaster, whose FP_NEG/FP_ABS
    // arms negate or clear the top bit of the operand's bits. Rebuilding
    // through the factory matters when the operand resolved to something
    // new: a constant folds (foldFPSign), so the survivor functions'
    // constant rules see the folded form, and a collapsed mux re-enters the
    // involution rules (neg(neg x) = x).
    if (n.GetKind() == FP_NEG || n.GetKind() == FP_ABS)
    {
      const ASTNode inner = comparisonLeaf(n[0]);
      if (inner.IsNull())
        return ASTNode();
      if (inner == n[0])
        return n;
      return node_factory->CreateTerm(n.GetKind(), n.GetValueWidth(), inner);
    }
    // fp.mul and fp.add under --bb.fp-native-arith: the bit-blaster's
    // hand-written packed circuits (BBfpMul, BBfpAdd, BBfpDiv) take over from
    // SymFPU when both float operands resolve to packed views and the
    // rounding mode is immediate (a constant, or a declared symbol --
    // whose one-hot validity is asserted at declaration), and the format's
    // host-sized intermediate calculations are safe. Wider legal formats
    // fall back to SymFPU. The rebuild goes through the factory, so constant
    // operands fold (a fully constant operation never survives, keeping the
    // lowering-must-change invariant of constant folding and model
    // evaluation) and the identity rules still fire. fp.sub needs no arm:
    // the factory already lowers it to fp.add of the negation.
    const bool nativeArithKind =
        (n.GetKind() == FP_MUL || n.GetKind() == FP_ADD)
            ? native(bm->UserFlags.fp_native_arith)
            : (n.GetKind() == FP_DIV ? native(bm->UserFlags.fp_native_div)
                                     : false);
    if (nativeArithKind && n.Degree() == 3 &&
        (n[0].GetKind() == SYMBOL || n[0].GetKind() == BVCONST) &&
        (n.GetKind() == FP_DIV
             ? nativeFpDivFormatIsSafe(n.GetSourceSort())
             : nativeFpArithmeticFormatIsSafe(n.GetSourceSort())))
    {
      const ASTNode left = comparisonLeaf(n[1]);
      if (left.IsNull())
        return ASTNode();
      const ASTNode right = comparisonLeaf(n[2]);
      if (right.IsNull())
        return ASTNode();
      if (left == n[1] && right == n[2])
        return n;
      return node_factory->CreateTerm(n.GetKind(), n.GetValueWidth(), n[0],
                                      left, right);
    }
    // to_fp from a bit-vector, signed or unsigned. The integer operand is
    // a bit-vector already, so it lowers rather than resolving as a packed
    // float; only the result is a float.
    if ((n.GetKind() == FP_TOFP_SIGNED || n.GetKind() == FP_TOFP_UNSIGNED) &&
        native(bm->UserFlags.fp_native_conv) && n.Degree() == 4 &&
        (n[2].GetKind() == SYMBOL || n[2].GetKind() == BVCONST) &&
        nativeFpConvFormatIsSafe(n.GetSourceSort(), n[3].GetValueWidth()))
    {
      const ASTNode integer = lower(n[3]);
      if (integer.isConstant() && n[2].GetKind() == BVCONST)
        return ASTNode();
      if (integer == n[3])
        return n;
      ASTVec children;
      children.push_back(n[0]);
      children.push_back(n[1]);
      children.push_back(n[2]);
      children.push_back(integer);
      return node_factory->CreateTerm(n.GetKind(), n.GetValueWidth(),
                                      children);
    }
    // fp.rem, through one division rather than one step per unit of
    // exponent difference.
    if (n.GetKind() == FP_REM && native(bm->UserFlags.fp_native_rem) &&
        n.Degree() == 2 && nativeFpRemFormatIsSafe(n.GetSourceSort()))
    {
      const ASTNode left = comparisonLeaf(n[0]);
      if (left.IsNull())
        return ASTNode();
      const ASTNode right = comparisonLeaf(n[1]);
      if (right.IsNull())
        return ASTNode();
      if (left.isConstant() && right.isConstant())
        return ASTNode();
      if (left == n[0] && right == n[1])
        return n;
      const ASTNode rebuilt =
          node_factory->CreateTerm(FP_REM, n.GetValueWidth(), left, right);
      if (rebuilt.GetKind() != FP_REM)
        return comparisonLeaf(rebuilt);
      return rebuilt;
    }
    // fp.fma: BBfpAdd's datapath at a doubled significand width, so the
    // product reaches the adder exactly and there is a single rounding.
    if (n.GetKind() == FP_FMA && native(bm->UserFlags.fp_native_fma) &&
        n.Degree() == 4 &&
        (n[0].GetKind() == SYMBOL || n[0].GetKind() == BVCONST) &&
        nativeFpFmaFormatIsSafe(n.GetSourceSort()))
    {
      ASTVec children;
      children.push_back(n[0]);
      bool changed = false;
      for (unsigned i = 1; i < 4; i++)
      {
        const ASTNode operand = comparisonLeaf(n[i]);
        if (operand.IsNull())
          return ASTNode();
        changed = changed || operand != n[i];
        children.push_back(operand);
      }
      if (!changed)
        return n;
      const ASTNode rebuilt =
          node_factory->CreateTerm(FP_FMA, n.GetValueWidth(), children);
      if (rebuilt.GetKind() != FP_FMA)
        return comparisonLeaf(rebuilt);
      return rebuilt;
    }
    // fp.roundToIntegral: shift the fractional bits out of the significand,
    // round at the units place by the mode, and renormalise the exact
    // integer that results.
    if (n.GetKind() == FP_ROUNDTOINTEGRAL &&
        native(bm->UserFlags.fp_native_round) &&
        n.Degree() == 2 &&
        (n[0].GetKind() == SYMBOL || n[0].GetKind() == BVCONST) &&
        nativeFpDivFormatIsSafe(n.GetSourceSort()))
    {
      const ASTNode operand = comparisonLeaf(n[1]);
      if (operand.IsNull())
        return ASTNode();
      if (operand == n[1])
        return n;
      const ASTNode rebuilt = node_factory->CreateTerm(
          FP_ROUNDTOINTEGRAL, n.GetValueWidth(), n[0], operand);
      if (rebuilt.GetKind() != FP_ROUNDTOINTEGRAL)
        return comparisonLeaf(rebuilt);
      return rebuilt;
    }
    // fp.sqrt, through the same defining-relation idea as the divider:
    // Q*Q + R = N with R <= 2Q is the integer square root, and the squaring
    // is half a multiply's conjunctions. Needs the divider's wider exponent
    // envelope because it normalises its operand first.
    if (n.GetKind() == FP_SQRT && native(bm->UserFlags.fp_native_sqrt) &&
        n.Degree() == 2 &&
        (n[0].GetKind() == SYMBOL || n[0].GetKind() == BVCONST) &&
        nativeFpDivFormatIsSafe(n.GetSourceSort()))
    {
      const ASTNode operand = comparisonLeaf(n[1]);
      if (operand.IsNull())
        return ASTNode();
      if (operand == n[1])
        return n;
      const ASTNode rebuilt =
          node_factory->CreateTerm(FP_SQRT, n.GetValueWidth(), n[0], operand);
      // A constant operand folds at the factory, which is what keeps the
      // constant evaluator and this circuit from having to agree.
      if (rebuilt.GetKind() != FP_SQRT)
        return comparisonLeaf(rebuilt);
      return rebuilt;
    }
    // fp.min and fp.max never round: the result is one of the operands bit
    // for bit, so the native circuit is a total-order comparison and a mux
    // over the packed bits, with no unpack and no pack. FpTotalise has
    // already given the node its third child, the selector that decides
    // min(+0,-0), and that child is a bit-vector so it lowers either way.
    // Constant operands are allowed through: the factory does not fold a
    // partial operation, so leaving them to SymFPU would keep a dependency
    // alive for the commonest shape in the corpus, and the selector child
    // is never constant so the node is never fully constant either.
    if ((n.GetKind() == FP_MIN || n.GetKind() == FP_MAX) &&
        native(bm->UserFlags.fp_native_minmax) && n.Degree() == 3 &&
        nativeFpFieldFormatIsSafe(n.GetSourceSort()))
    {
      const ASTNode left = comparisonLeaf(n[0]);
      if (left.IsNull())
        return ASTNode();
      const ASTNode right = comparisonLeaf(n[1]);
      if (right.IsNull())
        return ASTNode();
      const ASTNode selector = lower(n[2]);
      if (left == n[0] && right == n[1] && selector == n[2])
        return n;
      ASTVec children;
      children.push_back(left);
      children.push_back(right);
      children.push_back(selector);
      const ASTNode rebuilt =
          node_factory->CreateTerm(n.GetKind(), n.GetValueWidth(), children);
      // The factory folds min/max of identical operands, and of a NaN or an
      // infinite operand, into something with no native arm of its own.
      if (rebuilt.GetKind() != FP_MIN && rebuilt.GetKind() != FP_MAX)
        return comparisonLeaf(rebuilt);
      return rebuilt;
    }
    // The float-to-float form of to_fp (four children: the two format
    // constants, the rounding mode, the float operand), under the same
    // flag: the bit-blaster re-rounds the packed source directly
    // (BBfpToFp). Unlike the arithmetic arms there is no factory fold for
    // a constant conversion, so a constant operand under a constant mode
    // must NOT survive -- constant folding and model evaluation rely on
    // the SymFPU lowering collapsing exactly that case.
    //
    // Targets with a 2-bit exponent stay on the SymFPU path: SymFPU's
    // convertFloatToFloat mis-rounds into such formats (e.g. converting
    // the (3, 4) value 3/32 to (2, 5) under RNE gives the odd neighbour
    // where IEEE ties-to-even picks 4/32; its own (2, 5) ADDITION is
    // clean, so this is specific to the conversion). The native circuit
    // rounds correctly there, but a circuit that disagrees with the
    // constant evaluator makes model validation reject its own models.
    // Until the evaluator side is fixed, the gate keeps the two aligned.
    if (n.GetKind() == FP_TOFP && native(bm->UserFlags.fp_native_arith) &&
        n.Degree() == 4 &&
        (n[2].GetKind() == SYMBOL || n[2].GetKind() == BVCONST) &&
        n[0].GetUnsignedConst() >= 3 &&
        nativeFpToFpFormatsAreSafe(n[3].GetSourceSort(), n.GetSourceSort()))
    {
      const ASTNode operand = comparisonLeaf(n[3]);
      if (operand.IsNull())
        return ASTNode();
      if (operand.isConstant() && n[2].GetKind() == BVCONST)
        return ASTNode();
      if (operand == n[3])
        return n;
      ASTVec children;
      children.push_back(n[0]);
      children.push_back(n[1]);
      children.push_back(n[2]);
      children.push_back(operand);
      return node_factory->CreateTerm(FP_TOFP, n.GetValueWidth(), children);
    }
    // A select from a float-element array already IS the packed element
    // bits: asPacked's READ arm only rebuilds the array and index if they
    // contain FP work, so it never builds a circuit for the element itself
    // and the predicate can consume those bits directly. The element format
    // lives on the array node and the read derives it (deriveFPFormat), so
    // it survives the array transform's rewriting of this operand -- every
    // stand-in it mints for a read carries the format (ArrayTransformer),
    // which is what the bit-blaster reads back here.
    //
    // That survival argument holds only while the array expression is free
    // of writes (writesFreeArray): the transform turns those reads into
    // format-stamped stand-ins, or muxes over them. A read over a WRITE is
    // instead expanded into a mux over the stored values, and once every
    // leaf of that mux folds to a packed circuit -- the stored values were
    // lowered, and the residual read can fold into one of them -- no node
    // of the result carries the element format for the bit-blaster to read
    // back. So reads over writes take the SymFPU path, which decodes the
    // same carrier.
    if (n.GetKind() == READ)
    {
      if (!writesFreeArray(n[0]))
        return ASTNode();
      // asPacked rebuilds the read through the simplifying factory, so
      // keep only a result that still carries the float sort; anything
      // else sends the predicate to SymFPU.
      const ASTNode packed = asPacked(n);
      if (packed.GetSourceSort().kind() != SourceSort::Kind::FloatingPoint)
        return ASTNode();
      return packed;
    }
    // A float-sorted ITE is a mux over packed bits once its branches are
    // packed views, and the bit-blaster muxes them for free (BBITE) -- while
    // SymFPU's ITE arm unpacks BOTH branches and muxes the unpacked records.
    // The branches recurse through here rather than through asPacked,
    // because asPacked would happily build an encode() circuit for an
    // FP-operation branch, which is exactly the case that belongs on the
    // SymFPU path.
    if (n.GetKind() == ITE && n.Degree() == 3)
    {
      const ASTNode thenLeaf = comparisonLeaf(n[1]);
      if (thenLeaf.IsNull())
        return ASTNode();
      const ASTNode elseLeaf = comparisonLeaf(n[2]);
      if (elseLeaf.IsNull())
        return ASTNode();
      // The condition is Boolean, so lower() is the right treatment: any FP
      // work inside it is lowered (possibly into further surviving native
      // predicates) exactly as it would be anywhere else.
      const ASTNode cond = lower(n[0]);
      if (cond == n[0] && thenLeaf == n[1] && elseLeaf == n[2])
        return n;
      // Through the factory, so a folded condition collapses the mux to one
      // branch here rather than leaving a dead one under the predicate. The
      // constant rules in the two survivor functions run after this and
      // still see the collapsed operand.
      return node_factory->CreateTerm(ITE, n.GetValueWidth(), cond, thenLeaf,
                                      elseLeaf);
    }
    return ASTNode();
  }

  // The six binary comparison predicates over packed-view operands skip
  // SymFPU entirely: the source comparison survives to the bit-blaster,
  // which compares the packed IEEE bits directly (BBcompareFP, BBeqFP).
  // Returns the surviving node -- `n` itself, or the comparison rebuilt
  // over resolved operands, both purely float-sorted so no FP node is ever
  // built over packed carriers -- or null when the comparison has to take
  // the SymFPU path. (nativeClassificationSurvivor is the unary
  // sibling, for the classification predicates.)
  //
  // A comparison of two constants must not survive: constant folding and
  // model evaluation lower the node over its constant children and rely on
  // the result collapsing to TRUE/FALSE through the simplifying factory
  // (ComputeFormulaUsingModel asserts lowering changed the node).
  ASTNode nativeComparisonSurvivor(const ASTNode& n)
  {
    if (!bm->UserFlags.fp_native_cmp)
      return ASTNode();
    const size_t mark = beginNativeConsumer();
    const ASTNode out = comparisonSurvivor(n);
    endNativeConsumer(mark, !out.IsNull());
    return out;
  }

  ASTNode comparisonSurvivor(const ASTNode& n)
  {
    const ASTNode left = comparisonLeaf(n[0]);
    if (left.IsNull())
      return ASTNode();
    const ASTNode right = comparisonLeaf(n[1]);
    if (right.IsNull())
      return ASTNode();
    if (left.isConstant() && right.isConstant())
      return ASTNode();
    if (left == n[0] && right == n[1])
      return n;
    // The rebuild goes through the simplifying factory, which may fold the
    // comparison into something the bit-blaster has no native arm for (it
    // already turns fp.geq(x,x) into not(fp.isNaN(x))). Anything but a
    // natively blasted comparison goes back to SymFPU.
    const ASTNode rebuilt = node_factory->CreateNode(n.GetKind(), left, right);
    if (!isNativelyBlasted(rebuilt.GetKind()))
      return ASTNode();
    return rebuilt;
  }

  // Unary sibling of nativeComparisonSurvivor for the classification
  // predicates, which the bit-blaster reads straight off the packed fields
  // (BBclassifyFP). Same three conditions, with the constant rule tightened:
  // for a unary predicate a constant operand means the whole node is
  // constant, and an all-constant node has to lower so that constant
  // folding and model evaluation see it collapse.
  ASTNode nativeClassificationSurvivor(const ASTNode& n)
  {
    if (!bm->UserFlags.fp_native_cmp)
      return ASTNode();
    const size_t mark = beginNativeConsumer();
    const ASTNode out = classificationSurvivor(n);
    endNativeConsumer(mark, !out.IsNull());
    return out;
  }

  ASTNode classificationSurvivor(const ASTNode& n)
  {
    const ASTNode leaf = comparisonLeaf(n[0]);
    if (leaf.IsNull() || leaf.isConstant())
      return ASTNode();
    if (leaf == n[0])
      return n;
    const ASTNode rebuilt = node_factory->CreateNode(n.GetKind(), leaf);
    if (!isNativelyBlasted(rebuilt.GetKind()))
      return ASTNode();
    return rebuilt;
  }

  static bool isNativelyBlasted(Kind k)
  {
    return k == FP_GT || k == FP_LT || k == FP_GEQ || k == FP_LEQ ||
           k == FP_EQ || k == FP_SMT_EQ || k == FP_ISNORMAL ||
           k == FP_ISSUBNORMAL || k == FP_ISZERO || k == FP_ISINFINITE ||
           k == FP_ISNAN || k == FP_ISNEGATIVE || k == FP_ISPOSITIVE;
  }

  ASTNode rebuild(const ASTNode& n, const ASTVec& children)
  {
    // Nothing rebuilds a UF application: every path that could reach one
    // returns it untouched (see lower). Substituting here would hand the
    // node factory an application whose actual sorts no longer match its
    // declaration, and the factory's job is to refuse that.
    assert(n.GetKind() != UF_APPLY);

    if (n.GetType() == BOOLEAN_TYPE)
      return node_factory->CreateNode(n.GetKind(), children);

    if (n.GetIndexWidth() > 0)
      return node_factory->CreateArrayTerm(n.GetKind(), n.GetIndexWidth(),
                                           n.GetValueWidth(), children);

    return node_factory->CreateTerm(n.GetKind(), n.GetValueWidth(), children);
  }

  // Target-language view. Source FP values are packed only if their caller
  // genuinely needs an AST carrier; FP predicates and conversions bypass
  // this function and consume the unpacked view directly.
  ASTNode lower(const ASTNode& n)
  {
    // A UF application is opaque to this pass, whatever its codomain. Its
    // actuals are stated in source sorts and the UF layer both validates and
    // compares them there, so lowering one underneath the application
    // changes what the application denotes -- when it is admitted at all;
    // an application of f to a float that arrives as the bits the float
    // lowered to is exactly what the declaration check refuses.
    //
    // There is nothing to lower in return for that. The application already
    // is the bits of its result: UFContext::apply builds it at the
    // codomain's packed width, and its actuals are resolved at their source
    // sorts by whoever consumes the application -- the UF lowering pass
    // before a solve, the model evaluator's UF_APPLY arm after one.
    if (n.GetKind() == UF_APPLY)
      return n;

    // A Real term is opaque too. The Real model values it by the nodes the
    // solve saw, and it has no widths to rebuild it with.
    if (n.isRealTerm())
      return n;

    if (n.GetSourceSort().kind() == SourceSort::Kind::FloatingPoint)
      return asPacked(n);

    if (n.Degree() == 0)
      return n;

    const ASTNodeMap::const_iterator persistent = terminal_cache.find(n);
    if (persistent != terminal_cache.end())
      return persistent->second;

    const ASTNodeMap::const_iterator current = traversal_cache.find(n);
    if (current != traversal_cache.end())
      return current->second;

    ASTNode out;
    if (is_FP_kind(n.GetKind()))
    {
      out = lowerFpTerminal(n);
      terminal_cache[n] = out;
    }
    else
    {
      ASTVec children;
      children.reserve(n.Degree());
      bool changed = false;
      const size_t cell = storedCellOperand(n);
      for (size_t i = 0; i < n.Degree(); ++i)
      {
        const ASTNode child = i == cell ? storedPacked(n[i]) : lower(n[i]);
        changed = changed || child != n[i];
        children.push_back(child);
      }
      out = changed ? rebuild(n, children) : n;
    }

    traversal_cache[n] = out;
    return out;
  }

  // Which operand of n is a float put into an array cell: a write's value
  // or a constant array's default. n.Degree() when there is none.
  static size_t storedCellOperand(const ASTNode& n)
  {
    const Kind k = n.GetKind();
    const size_t cell =
        k == WRITE ? 2 : k == CONST_ARRAY ? 0 : n.Degree();
    if (cell >= n.Degree() ||
        n[cell].GetSourceSort().kind() != SourceSort::Kind::FloatingPoint)
      return n.Degree();
    return cell;
  }

  // Whether the packed view of n can be a NaN other than the canonical
  // one with the formula unable to choose otherwise: a reinterpretation
  // of non-constant bits, a legacy carrier, or a mux with such a branch.
  // A symbol, a read and an application are free in their payload, and
  // an operation packs canonically.
  static bool packsFixedPayload(const ASTNode& n)
  {
    ASTVec pending(1, n);
    ASTNodeSet seen;
    while (!pending.empty())
    {
      const ASTNode current = pending.back();
      pending.pop_back();
      if (!seen.insert(current).second)
        continue;
      const Kind k = current.GetKind();
      if (current.Degree() == 0 || k == READ || k == UF_APPLY)
        continue;
      if (k == ITE)
      {
        pending.push_back(current[1]);
        pending.push_back(current[2]);
        continue;
      }
      if (k == FP_TOFP && current.Degree() == 3)
      {
        if (current[2].GetKind() != BVCONST)
          return true;
        continue;
      }
      if (!is_FP_kind(k))
        return true;
    }
    return false;
  }

  // Packed view of a float stored into an array cell. Whole arrays are
  // compared cell by cell on bits (extensionality lemmas, congruence over
  // array arguments), so a stored NaN must be the canonical one.
  ASTNode storedPacked(const ASTNode& n)
  {
    if (!packsFixedPayload(n))
      return asPacked(n);
    return lower(
        node_factory->CreateTerm(FP_TO_IEEE_BV, n.GetValueWidth(), n));
  }

  // One branch of a float-valued mux, as packed bits. A branch that names
  // the float sort has a packed view; one that does not is the packed
  // circuit lowering already built for it (deriveSourceSort's ITE rule is
  // what admits the mix, and it checks the widths agree), so it IS its
  // packed bits and lowers as the bitvector it is.
  ASTNode packedBranch(const ASTNode& n)
  {
    if (n.GetSourceSort().kind() == SourceSort::Kind::FloatingPoint)
      return asPacked(n);
    return lower(n);
  }

  // Ordinary packed view. Leaves and structural carrier nodes already are
  // the bits that store the source value, so preserve them (and any NaN
  // payload they happen to contain). A genuine FP operation has no such
  // target representation and is encoded lazily from its cached UF.
  ASTNode asPacked(const ASTNode& n)
  {
    const ASTNodeMap::const_iterator cached = packed_cache.find(n);
    if (cached != packed_cache.end())
      return cached->second;

    (void)formatOf(n); // exact source-sort/format validation at the boundary

    ASTNode out;
    if (n.Degree() == 0)
    {
      out = n;
    }
    else if (n.GetKind() == FP_TOFP && n.Degree() == 3 &&
             n[2].GetKind() != BVCONST)
    {
      // The reinterpretation of a non-constant bit-vector: its packed bits
      // are the operand's, payload included (canonicalPacked is where a
      // caller that needs the NaN quotient asks). The constant case keeps
      // its decode/encode route below so a constant reinterpretation still
      // folds to the interned constant.
      out = lower(n[2]);
    }
    else if (n.GetKind() == UF_APPLY)
    {
      // Opaque carrier, like a leaf: the application's own bits are the
      // packed value of its result, and nothing under it is lowered
      // (lower). Deliberately not canonicalised -- the payload of a NaN the
      // solve chose for an application is its payload, exactly as for a
      // float symbol; canonicalPacked is where a caller that needs the
      // quotient asks for it.
      out = n;
    }
    else if (n.GetKind() == READ)
    {
      ASTVec children;
      children.reserve(n.Degree());
      bool changed = false;
      for (size_t i = 0; i < n.Degree(); ++i)
      {
        const ASTNode child = lower(n[i]);
        changed = changed || child != n[i];
        children.push_back(child);
      }
      out = changed ? rebuild(n, children) : n;
    }
    else if (n.GetKind() == ITE)
    {
      assert(n.Degree() == 3);
      // The array transform can leave a float-valued mux holding one branch
      // as its packed circuit -- a plain bitvector of the float's packed
      // width (see deriveSourceSort's ITE rule). Such a branch already is
      // its packed bits: lower it as the bitvector it is rather than
      // asserting a float sort onto it (packedBranch).
      ASTVec children;
      children.reserve(3);
      children.push_back(lower(n[0]));
      children.push_back(packedBranch(n[1]));
      children.push_back(packedBranch(n[2]));
      out = (children[0] == n[0] && children[1] == n[1] &&
             children[2] == n[2])
                ? n
                : rebuild(n, children);
    }
    else if (!is_FP_kind(n.GetKind()))
    {
      // Compatibility for legacy carrier expressions which were explicitly
      // declared/stamped as FP. Rebuild their carrier children first, then
      // leave the operation itself in the target language.
      ASTVec children;
      children.reserve(n.Degree());
      bool changed = false;
      for (size_t i = 0; i < n.Degree(); ++i)
      {
        const ASTNode child = lower(n[i]);
        changed = changed || child != n[i];
        children.push_back(child);
      }
      out = changed ? rebuild(n, children) : n;
    }
    else
    {
      const ASTNodeMap::const_iterator canonical = canonical_packed_cache.find(n);
      if (canonical != canonical_packed_cache.end())
        out = canonical->second;
      else
      {
        out = nativeBits(n);
        if (out.IsNull())
        {
          out = symbolic_fp::unpacked::encode(formatOf(n), asUnpacked(n));
          ++stats.pack_builds;
        }
        canonical_packed_cache[n] = out;
      }
    }

    packed_cache[n] = out;
    return out;
  }

  // Canonical packed view. This is deliberately distinct from asPacked:
  // SMT FP equality identifies all NaNs, so semantic quotient boundaries
  // (FP_TO_IEEE_BV and totalisation/array indexes) must collapse payloads.
  ASTNode canonicalPacked(const ASTNode& n)
  {
    const ASTNodeMap::const_iterator cached = canonical_packed_cache.find(n);
    if (cached != canonical_packed_cache.end())
      return cached->second;

    const ASTNode shared = nativeBits(n);
    if (!shared.IsNull())
    {
      packed_cache[n] = shared;
      return shared;
    }

    const ASTNode out =
        symbolic_fp::unpacked::encode(formatOf(n), asUnpacked(n));
    ++stats.pack_builds;
    canonical_packed_cache[n] = out;

    // A real FP operation's ordinary packed representation is the same
    // SymFPU encoding. Raw leaves/READs/ITEs intentionally remain distinct.
    if (is_FP_kind(n.GetKind()))
      packed_cache[n] = out;
    return out;
  }

  const symbolic_fp::uf& remember(const ASTNode& n,
                                   std::unique_ptr<symbolic_fp::uf> value)
  {
    const std::pair<UnpackedMap::iterator, bool> inserted =
        unpacked_cache.emplace(n, std::move(value));
    assert(inserted.second);
    return *inserted.first->second;
  }

  const symbolic_fp::uf& decodeCarrier(const ASTNode& n,
                                        const ASTNode& carrier)
  {
    ++stats.unpack_builds;
    return remember(n, std::unique_ptr<symbolic_fp::uf>(
                           new symbolic_fp::uf(symbolic_fp::unpacked::decode(
                               formatOf(n), carrier))));
  }

  // Unpacked source view. Every entry is either one actual decode of an
  // opaque carrier or the final (already rounded) result of exactly one
  // source FP operation. References remain stable because values are owned
  // separately from the hash table's buckets.
  const symbolic_fp::uf& asUnpacked(const ASTNode& n)
  {
    const UnpackedMap::const_iterator cached = unpacked_cache.find(n);
    if (cached != unpacked_cache.end())
    {
      ++stats.unpacked_cache_hits;
      return *cached->second;
    }

    const symbolic_fp::floatingPointTypeInfo result_format = formatOf(n);
    const Kind kind = n.GetKind();

    if (n.Degree() == 0)
      return decodeCarrier(n, n);

    if (kind == UF_APPLY)
    {
      // An opaque packed cell whose subterms stay as they are: unlike a
      // READ, an application's children are its declaration identity and
      // its actuals, and neither may be rewritten into the target language
      // (lower).
      packed_cache[n] = n;
      return decodeCarrier(n, n);
    }

    if (kind == READ)
    {
      // Break the asPacked/asUnpacked recursion explicitly: a READ is an
      // opaque packed cell, but its array and index may still need lowering.
      ASTVec children;
      children.reserve(n.Degree());
      bool changed = false;
      for (size_t i = 0; i < n.Degree(); ++i)
      {
        const ASTNode child = lower(n[i]);
        changed = changed || child != n[i];
        children.push_back(child);
      }
      const ASTNode carrier = changed ? rebuild(n, children) : n;
      packed_cache[n] = carrier;
      return decodeCarrier(n, carrier);
    }

    // An operation a native consumer already keeps: decode its circuit's
    // bits rather than build the operation again (see comparisonLeaf).
    if (isNativeOperation(n))
    {
      const ASTNode shared = nativeBits(n);
      if (!shared.IsNull())
      {
        packed_cache[n] = shared;
        return decodeCarrier(n, shared);
      }
    }

    std::unique_ptr<symbolic_fp::uf> result;
    switch (kind)
    {
      case ITE:
        assert(n.Degree() == 3);
        // A mux holding one branch as its packed circuit (deriveSourceSort's
        // ITE rule) cannot unpack branchwise -- the circuit branch carries
        // no float sort. Both branches are packed bits, so the whole mux is
        // one packed carrier: decode that instead.
        if (n[1].GetSourceSort() != n[2].GetSourceSort())
          return decodeCarrier(n, asPacked(n));
        result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::select(
            lower(n[0]), asUnpacked(n[1]), asUnpacked(n[2]))));
        break;

      case FP_ABS:
        result.reset(new symbolic_fp::uf(
            symbolic_fp::unpacked::abs(result_format, asUnpacked(n[0]))));
        break;
      case FP_NEG:
        result.reset(new symbolic_fp::uf(
            symbolic_fp::unpacked::neg(result_format, asUnpacked(n[0]))));
        break;

      case FP_ADD:
      case FP_SUB:
      case FP_MUL:
      case FP_DIV:
        if (kind == FP_ADD)
          result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::add(
              result_format, lower(n[0]), asUnpacked(n[1]),
              asUnpacked(n[2]))));
        else if (kind == FP_SUB)
          result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::sub(
              result_format, lower(n[0]), asUnpacked(n[1]),
              asUnpacked(n[2]))));
        else if (kind == FP_MUL)
          result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::mul(
              result_format, lower(n[0]), asUnpacked(n[1]),
              asUnpacked(n[2]))));
        else
          result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::div(
              result_format, lower(n[0]), asUnpacked(n[1]),
              asUnpacked(n[2]))));
        break;

      case FP_FMA:
        requireSameFormat(n[1], n[3]);
        result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::fma(
            result_format, lower(n[0]), asUnpacked(n[1]), asUnpacked(n[2]),
            asUnpacked(n[3]))));
        break;

      case FP_SQRT:
        result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::sqrt(
            result_format, lower(n[0]), asUnpacked(n[1]))));
        break;

      case FP_REM:
      {
        const SourceSort sort = n.GetSourceSort();
        if (!FloatBlaster::remSupported(sort.exponentWidth(),
                                        sort.significandWidth()))
          FatalError("FloatBlast: fp.rem is not supported at this format: "
                     "its circuit is exponential in the exponent width");
        requireSameFormat(n[0], n[1]);
        result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::rem(
            result_format, asUnpacked(n[0]), asUnpacked(n[1]))));
        break;
      }

      case FP_MIN:
      case FP_MAX:
      {
        requireTotalised(n, 3);
        requireSameFormat(n[0], n[1]);
        const ASTNode choice = node_factory->CreateNode(
            EQ, lower(n[2]), bm->CreateOneConst(1));
        result.reset(new symbolic_fp::uf(
            kind == FP_MIN
                ? symbolic_fp::unpacked::min(result_format, asUnpacked(n[0]),
                                             asUnpacked(n[1]), choice)
                : symbolic_fp::unpacked::max(result_format, asUnpacked(n[0]),
                                             asUnpacked(n[1]), choice)));
        break;
      }

      case FP_ROUNDTOINTEGRAL:
      {
        result.reset(new symbolic_fp::uf(
            symbolic_fp::unpacked::roundToIntegral(
                result_format, lower(n[0]), asUnpacked(n[1]))));
        break;
      }

      case FP_TOFP:
        if (n.Degree() == 3)
        {
          ++stats.unpack_builds;
          result.reset(new symbolic_fp::uf(symbolic_fp::unpacked::decode(
              result_format, lower(n[2]))));
        }
        else
        {
          assert(n.Degree() == 4);
          result.reset(new symbolic_fp::uf(
              symbolic_fp::unpacked::convertFloatToFloat(
                  formatOf(n[3]), result_format, lower(n[2]),
                  asUnpacked(n[3]))));
        }
        break;

      case FP_TOFP_SIGNED:
      case FP_TOFP_UNSIGNED:
        assert(n.Degree() == 4);
        result.reset(new symbolic_fp::uf(
            symbolic_fp::unpacked::convertBVToFloat(
                result_format, lower(n[2]), lower(n[3]),
                kind == FP_TOFP_SIGNED)));
        break;

      default:
      {
        // A legacy non-FP carrier node may still have a declared/stored FP
        // source sort. Decode the rebuilt carrier once rather than guessing
        // an operation from its width.
        if (is_FP_kind(kind))
          FatalError("FloatBlast: unhandled floating-point result kind: ", n);

        ASTVec children;
        children.reserve(n.Degree());
        bool changed = false;
        for (size_t i = 0; i < n.Degree(); ++i)
        {
          const ASTNode child = lower(n[i]);
          changed = changed || child != n[i];
          children.push_back(child);
        }
        const ASTNode carrier = changed ? rebuild(n, children) : n;
        packed_cache[n] = carrier;
        return decodeCarrier(n, carrier);
      }
    }

    assert(result.get() != nullptr);
    if (kind != ITE)
      ++stats.unpacked_operation_builds;
    return remember(n, std::move(result));
  }

  ASTNode lowerFpTerminal(const ASTNode& n)
  {
    const Kind kind = n.GetKind();
    switch (kind)
    {
      case FP_TO_UBV:
      case FP_TO_SBV:
      {
        requireTotalised(n, 4);
        // Natively the significand shifts so its units place lands at a
        // fixed frame position, rounds there, and whatever is left above
        // the requested width says the value was out of range. The
        // rounding mode and the unspecified-value child are bit-vectors
        // and lower either way; only the float stays packed.
        if (native(bm->UserFlags.fp_native_conv) &&
            nativeFpConvFormatIsSafe(n[2].GetSourceSort(), n.GetValueWidth()))
        {
          const size_t mark = beginNativeConsumer();
          const ASTNode operand = comparisonLeaf(n[2]);
          const bool kept = !operand.IsNull() && !operand.isConstant();
          endNativeConsumer(mark, kept);
          if (kept)
          {
            ASTVec children;
            children.push_back(n[0]);
            children.push_back(lower(n[1]));
            children.push_back(operand);
            children.push_back(lower(n[3]));
            if (children[1] == n[1] && operand == n[2] &&
                children[3] == n[3])
              return n;
            return node_factory->CreateTerm(kind, n.GetValueWidth(),
                                            children);
          }
        }
        return symbolic_fp::unpacked::toBV(
            formatOf(n[2]), lower(n[1]), asUnpacked(n[2]),
            n[0].GetUnsignedConst(), lower(n[3]), kind == FP_TO_SBV);
      }

      case FP_TO_IEEE_BV:
      {
        assert(n.Degree() == 1);
        // Natively this is the operand's bits with NaN collapsed to the
        // canonical pattern: one mux, where canonicalPacked spells a full
        // unpack and re-encode. A constant operand must still fold through
        // SymFPU, as the constant evaluator does.
        if (native(bm->UserFlags.fp_native_pack) &&
            nativeFpFieldFormatIsSafe(n[0].GetSourceSort()))
        {
          const size_t mark = beginNativeConsumer();
          const ASTNode operand = comparisonLeaf(n[0]);
          const bool kept = !operand.IsNull() && !operand.isConstant();
          endNativeConsumer(mark, kept);
          if (kept)
            return operand == n[0]
                       ? n
                       : node_factory->CreateTerm(FP_TO_IEEE_BV,
                                                  n.GetValueWidth(), operand);
        }
        return canonicalPacked(n[0]);
      }

      case FP_SMT_EQ:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::smtEqual(
            formatOf(n[0]), asUnpacked(n[0]), asUnpacked(n[1]));
      }
      case FP_EQ:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::ieeeEqual(
            formatOf(n[0]), asUnpacked(n[0]), asUnpacked(n[1]));
      }
      case FP_LT:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::lessThan(
            formatOf(n[0]), asUnpacked(n[0]), asUnpacked(n[1]));
      }
      case FP_LEQ:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::lessThanOrEqual(
            formatOf(n[0]), asUnpacked(n[0]), asUnpacked(n[1]));
      }
      case FP_GT:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::lessThan(
            formatOf(n[0]), asUnpacked(n[1]), asUnpacked(n[0]));
      }
      case FP_GEQ:
      {
        requireSameFormat(n[0], n[1]);
        const ASTNode survivor = nativeComparisonSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::lessThanOrEqual(
            formatOf(n[0]), asUnpacked(n[1]), asUnpacked(n[0]));
      }

      case FP_ISNORMAL:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isNormal(formatOf(n[0]),
                                               asUnpacked(n[0]));
      }
      case FP_ISSUBNORMAL:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isSubnormal(formatOf(n[0]),
                                                  asUnpacked(n[0]));
      }
      case FP_ISZERO:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        if (bm->UserFlags.fp_native_add_iszero &&
            n[0].GetKind() == FP_ADD && n[0].Degree() == 3)
        {
          requireSameFormat(n[0][1], n[0][2]);
          ++stats.add_iszero_builds;
          return symbolic_fp::unpacked::addIsZero(
              formatOf(n[0]), asUnpacked(n[0][1]), asUnpacked(n[0][2]));
        }
        return symbolic_fp::unpacked::isZero(formatOf(n[0]),
                                             asUnpacked(n[0]));
      }
      case FP_ISINFINITE:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isInfinite(formatOf(n[0]),
                                                 asUnpacked(n[0]));
      }
      case FP_ISNAN:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isNaN(formatOf(n[0]),
                                            asUnpacked(n[0]));
      }
      case FP_ISNEGATIVE:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isNegative(formatOf(n[0]),
                                                 asUnpacked(n[0]));
      }
      case FP_ISPOSITIVE:
      {
        const ASTNode survivor = nativeClassificationSurvivor(n);
        if (!survivor.IsNull())
          return survivor;
        return symbolic_fp::unpacked::isPositive(formatOf(n[0]),
                                                 asUnpacked(n[0]));
      }

      default:
        FatalError("FloatBlast: unhandled target-valued floating-point kind: ",
                   n);
    }
  }

  STPMgr* bm;
  NodeFactory* node_factory;
  const bool lower_everything = false;
  FloatBlast::Statistics stats;

  // Only the source/target FP boundary survives between calls. Generic BV
  // traversal state is released after every root to avoid retaining whole
  // pre-simplification DAGs for the lifetime of a model.
  ASTNodeMap traversal_cache;
  ASTNodeMap terminal_cache;
  ASTNodeMap packed_cache;
  ASTNodeMap canonical_packed_cache;
  UnpackedMap unpacked_cache;

  // Native survivors by operation: those a consumer has kept, and those
  // built for a consumer still deciding (endNativeConsumer), in the order
  // they were recorded. Kept ones persist across roots like the caches
  // above, so an incremental session encodes an operation one way too.
  ASTNodeMap native_cache;
  ASTNodeMap native_tentative;
  std::vector<ASTNode> native_log;
  unsigned native_depth = 0;
};

FloatBlast::FloatBlast(STPMgr* bm_, bool lowerEverything)
    : impl(new Impl(bm_, lowerEverything))
{
}

FloatBlast::~FloatBlast() = default;

ASTNode FloatBlast::topLevel(const ASTNode& n) { return impl->topLevel(n); }

ASTNode FloatBlast::lowerOperation(STPMgr* bm, const ASTNode& n)
{
  // A context of its own: these callers lower one node, unrelated to the
  // solve's, and must not share or disturb its caches. They also want the
  // operation spelled out rather than left for a native circuit -- both are
  // evaluating it here and now.
  FloatBlast lower(bm, true /*lowerEverything*/);
  return lower.topLevel(n);
}

const FloatBlast::Statistics& FloatBlast::statistics() const noexcept
{
  return impl->statistics();
}

} // namespace stp
