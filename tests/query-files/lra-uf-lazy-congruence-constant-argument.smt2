; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
;
; A function applied at a bit-vector constant and at a variable, in a query
; with Real terms. The lazy congruence lemma's premise is then an equality
; between a symbol and a constant, which the in-place clause encoder refused:
; the solve came back SOLVER_ERROR instead of an answer. x is one of 0, 4, 8
; and 12, so every one of the four constant applications has to be related to
; (f x) before the query is refuted.
(set-logic ALL)
(declare-fun f ((_ BitVec 4)) Real)
(declare-fun x () (_ BitVec 4))
(assert (= (bvmul x x) #x0))
(assert (< (f x) (f #x0)))
(assert (< (f #x4) (f x)))
(assert (< (f x) (f #x8)))
(assert (< (f #xc) (f x)))
; CHECK-NEXT: ^unsat
(check-sat)
