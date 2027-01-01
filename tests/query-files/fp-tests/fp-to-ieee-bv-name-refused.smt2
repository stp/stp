; RUN: not %solver %s 2>&1 | %OutputCheck %s
;
; STP's packing operator is total and spelled fp.to_canonical_ieee_bv. The
; name fp.to_ieee_bv is in use elsewhere for an operator whose value on a NaN
; is unconstrained, so STP refuses it instead of answering under a different
; meaning.
(set-logic QF_BVFP)
(declare-fun f () (_ FloatingPoint 5 11))
(assert (= (fp.to_ieee_bv f) #x3c00))
; CHECK: fp.to_ieee_bv
(check-sat)
