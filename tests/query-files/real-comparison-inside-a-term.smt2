; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
; RUN: %solver --lra-presolve-subst=0 --lra-presolve-bounds=0 %s | %OutputCheck %s
;
; A Real comparison in the condition of an if-then-else that is not itself
; Real or Boolean: a bit-vector, a float, an array index. With no function
; to hide it the assertion was refused when it was made, "assertion could
; not be registered: unsupported Real syntax crossed a Boolean abstraction
; boundary".
(set-logic ALL)
(set-option :produce-models true)
(declare-fun v () (_ BitVec 4))
(declare-fun w () (_ BitVec 4))
(declare-fun i () (_ BitVec 4))
(declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))
(declare-fun x () (_ FloatingPoint 3 5))
(declare-fun y () (_ FloatingPoint 3 5))
(declare-fun r () Real)
(declare-fun s () Real)

; r = 5 is substituted for r by presolve everywhere a formula or a Real term
; holds it; the condition must see the same r.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (= v (ite (> 3.0 r) #x4 w)))
(assert (= r 5.0))
(assert (distinct v w))
(check-sat)
(pop 1)
; CHECK-NEXT: ^sat$
; CHECK-NEXT-L: (
; CHECK-NEXT-L: (v #x4)
; CHECK-NEXT-L: ((> 3.0 r) true)
; CHECK-NEXT-L: )
(push 1)
(assert (= v (ite (> 3.0 r) #x4 w)))
(assert (= r 1.0))
(assert (distinct v w))
(check-sat)
(get-value (v (> 3.0 r)))
(pop 1)

; Under arithmetic, and under a float operation.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (bvult (bvadd #x1 (ite (< r s) #x3 #x5)) #x5))
(assert (>= r s))
(check-sat)
(pop 1)
; CHECK-NEXT: ^unsat$
(push 1)
(assert (fp.lt (fp.abs (ite (= r (+ s 1.0)) x y)) (_ +zero 3 5)))
(check-sat)
(pop 1)
; CHECK-NEXT: ^sat$
(push 1)
(assert (fp.lt (ite (= r (+ s 1.0)) x y) (_ +zero 3 5)))
(assert (fp.gt x (_ +zero 3 5)))
(check-sat)
(pop 1)

; An array index.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (= v (select (store a (ite (< r s) i w) #x7) i)))
(assert (distinct v #x7))
(assert (< r s))
(check-sat)
(pop 1)

; A Real if-then-else whose condition compares such a term: the model check
; has to value the inner comparison before the Real model is committed.
; CHECK-NEXT: ^sat$
; CHECK-NEXT-L: (
; CHECK-NEXT-L: ((= v (ite (< r 0.0) w #x1)) true)
; CHECK-NEXT-L: )
(push 1)
(assert (> (ite (= v (ite (< r 0.0) w #x1)) r 2.0) 2.5))
(check-sat)
(get-value ((= v (ite (< r 0.0) w #x1))))
(pop 1)
; CHECK-NEXT: ^unsat$
(push 1)
(assert (> (ite (= v (ite (< r 0.0) w #x1)) r 2.0) 2.5))
(assert (distinct v #x1))
(check-sat)
(pop 1)
(exit)
