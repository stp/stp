; RUN: %solver %s | %OutputCheck %s
; CHECK-NEXT: ^sat
; CHECK-NEXT: ^unsat
; The same through a mux branch and against a computed NaN, and the
; converse: two stores of a NaN, one of them reinterpreted bits, cannot
; make arrays over one base differ.
(set-logic QF_ABVFP)
(declare-fun e () (_ BitVec 8))
(declare-fun t () (_ BitVec 32))
(declare-fun c () Bool)
(declare-fun i () (_ BitVec 4))
(declare-fun x () (_ FloatingPoint 8 24))
(declare-fun a () (Array (_ BitVec 4) (_ FloatingPoint 8 24)))
(declare-fun b () (Array (_ BitVec 4) (_ FloatingPoint 8 24)))
(push 1)
(assert c)
(assert (fp.isNaN x))
(assert (= (store a i (ite c ((_ to_fp 8 24) (bvor t #x7f800001)) x))
           (store b i (fp.add RNE x x))))
(check-sat)
(pop 1)
(assert (fp.isNaN (fp #b0 e (_ bv1 23))))
(assert (not (= (store a i (fp #b0 e (_ bv1 23))) (store a i (_ NaN 8 24)))))
(check-sat)
