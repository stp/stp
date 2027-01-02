; RUN: %solver %s | %OutputCheck %s
; CHECK-NEXT: ^sat
; A float stored into a cell as reinterpreted bits can be a NaN with any
; payload, and is still the one NaN value: with e all ones the two
; stores write the same value, so the arrays are equal. The refinement
; lemmas compare cells on bits, so the stored bits have to be the
; canonical NaN's. (Answered unsat while the store kept the payload.)
(set-logic QF_ABVFP)
(declare-fun e () (_ BitVec 8))
(declare-fun a () (Array (_ BitVec 4) (_ FloatingPoint 8 24)))
(declare-fun b () (Array (_ BitVec 4) (_ FloatingPoint 8 24)))
(assert (= (store a #x8 (fp #b0 e (_ bv1 23))) (store b #x8 (_ NaN 8 24))))
(check-sat)
