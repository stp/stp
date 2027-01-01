; RUN: %solver %s | %OutputCheck %s
;
; fp.to_canonical_ieee_bv is total: a NaN has one pattern, the quiet one with
; sign 0 and only the top significand bit set. No other NaN encoding is a
; result.
(set-logic QF_BVFP)
(declare-fun g () (_ FloatingPoint 5 11))
(assert (fp.isNaN g))
(push 1)
(assert (= (fp.to_canonical_ieee_bv g) #x7e00))
(check-sat)
; CHECK: ^sat
(pop 1)
(assert (= (fp.to_canonical_ieee_bv g) #xffff))
(check-sat)
; CHECK-NEXT: ^unsat
