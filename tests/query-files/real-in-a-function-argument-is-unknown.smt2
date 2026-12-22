; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
; RUN: %solver --SMTLIB2 --incremental=on %s | %OutputCheck %s
;
; A Real comparison inside a bit-vector term is not supported, and an
; assertion that holds one is refused when it is made. Inside the argument of
; a Boolean application it is not seen then: the application is one opaque
; atom to that walk. With a second application of the same function, lowering
; states their congruence over the arguments, and the Real frontend met the
; comparison there, at the check, and refused it. That refusal was answered
; with SOLVER_ERROR, "solver returned SOLVER_ERROR" and an internal error
; through the API, where it is no more than a query STP cannot decide.
;
; One application alone has no congruence constraint, and is still answered.
; CHECK-NEXT: ^sat$
; CHECK-NEXT: ^unknown$
; CHECK-NEXT-L: (:reason-unknown (incomplete "the exact linear arithmetic solver does not support this query: unsupported Real syntax crossed a Boolean abstraction boundary"))
; The solver is as it was: without the second application, sat again.
; CHECK-NEXT: ^sat$
(set-logic ALL)
(declare-fun v () (_ BitVec 4))
(declare-fun w () (_ BitVec 4))
(declare-fun r () Real)
(declare-fun p ((_ BitVec 4)) Bool)
(assert (p (ite (> 3.0 r) #x4 v)))
(check-sat)
(push 1)
(assert (p w))
(check-sat)
(get-info :reason-unknown)
(pop 1)
(check-sat)
(exit)
