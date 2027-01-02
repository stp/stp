; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
; RUN: %solver --SMTLIB2 --incremental=on %s | %OutputCheck %s
;
; A Real comparison in the condition of a bit-vector if-then-else, inside the
; argument of a Boolean application. The application is one opaque atom when
; the assertion is made, so the comparison is first seen at the check, in the
; definition lowering names the argument by once the function is applied
; twice. That used to be refused there: SOLVER_ERROR at first, then unknown
; with "unsupported Real syntax crossed a Boolean abstraction boundary". The
; comparison is an atom like any other and the query is decided.
;
; CHECK-NEXT: ^sat$
; The second application: still satisfiable, by r >= 3 or by p true at #x4.
; CHECK-NEXT: ^sat$
; CHECK-NEXT-L: (
; CHECK-NEXT-L: ((p w) false)
; CHECK-NEXT-L: )
; r < 2 selects #x4, which is w: the two applications are one.
; CHECK-NEXT: ^unsat$
; CHECK-NEXT: ^sat$
(set-logic ALL)
(set-option :produce-models true)
(declare-fun v () (_ BitVec 4))
(declare-fun w () (_ BitVec 4))
(declare-fun r () Real)
(declare-fun p ((_ BitVec 4)) Bool)
(assert (p (ite (> 3.0 r) #x4 v)))
(check-sat)
(push 1)
(assert (not (p w)))
(check-sat)
(get-value ((p w)))
(assert (= w #x4))
(assert (< r 2.0))
(check-sat)
(pop 1)
(check-sat)
(exit)
