; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
;
; The satisfiable neighbour of lra-uf-lazy-congruence-constant-argument: x
; can still be 12, which no application names.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun f ((_ BitVec 4)) Real)
(declare-fun x () (_ BitVec 4))
(assert (= (bvmul x x) #x0))
(assert (< (f x) (f #x0)))
(assert (< (f #x4) (f x)))
(assert (< (f x) (f #x8)))
; CHECK-NEXT: ^sat
(check-sat)
; CHECK: ^\(x #xC\)
(get-value (x))
