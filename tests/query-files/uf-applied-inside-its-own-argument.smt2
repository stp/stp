; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
; RUN: %solver --uf-ackermann=on %s | %OutputCheck %s
; RUN: %solver --uf-ackermann=off --uf-lemmas-per-round=0 %s | %OutputCheck %s
;
; A function applied inside its own argument, where the inner application is
; compared as a Real and the comparison selects the outer argument. The
; function is then applied twice, lowering names each argument, and the
; comparison stands in the condition of a float or bit-vector if-then-else.
; Every one of these answered unknown, "unsupported Real syntax crossed a
; Boolean abstraction boundary".
(set-logic ALL)
(set-option :produce-models true)
(declare-sort U 0)
(declare-fun x () (_ FloatingPoint 3 5))
(declare-fun v () (_ BitVec 4))
(declare-fun w () (_ BitVec 4))
(declare-fun a () U)
(declare-fun b () U)
(declare-fun r () Real)
(declare-fun f ((_ FloatingPoint 3 5)) Real)
(declare-fun h ((_ BitVec 4)) Real)
(declare-fun p ((_ BitVec 4)) Bool)
(declare-fun m (U) Real)

; Float argument, Real result.
; CHECK-NEXT: ^sat$
(push 1)
(assert (> (f (fp.neg (ite (>= 1.0 (f (fp.add RNE x x))) (_ +zero 3 5) x))) 0.0))
(check-sat)
(pop 1)

; The comparison holds, so the outer argument is v and the two applications
; are one.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (distinct (h (ite (> (h v) 1.0) v w)) (h v)))
(assert (> (h v) 1.0))
(check-sat)
(pop 1)

; It fails, and the applications differ at v and w.
; CHECK-NEXT: ^sat$
; CHECK-NEXT-L: (
; CHECK-NEXT-L: ((> (h v) 1.0) false)
; CHECK-NEXT-L: ((= v w) false)
; CHECK-NEXT-L: )
(push 1)
(assert (distinct (h (ite (> (h v) 1.0) v w)) (h v)))
(check-sat)
(get-value ((> (h v) 1.0) (= v w)))
(pop 1)

; Boolean result, with the comparison over a Real symbol.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (p (ite (> r 0.0) v w)))
(assert (not (p (ite (p w) v w))))
(assert (p w))
(assert (> r 0.0))
(check-sat)
(pop 1)
; CHECK-NEXT: ^sat$
(push 1)
(assert (p (ite (> r 0.0) v w)))
(assert (not (p (ite (p w) v w))))
(assert (p w))
(check-sat)
(pop 1)

; Declared-sort argument.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (> (m (ite (> (m a) 0.0) a b)) (m a)))
(assert (> (m a) 0.0))
(check-sat)
(pop 1)
; CHECK-NEXT: ^sat$
(push 1)
(assert (> (m (ite (> (m a) 0.0) a b)) (m a)))
(check-sat)
(pop 1)

; Two unrelated applications, one assertion and then two.
; CHECK-NEXT: ^unsat$
(push 1)
(assert (and (distinct (h (ite (> r 0.0) v w)) (h w)) (<= r 0.0)))
(check-sat)
(pop 1)
; CHECK-NEXT: ^sat$
(push 1)
(assert (distinct (h (ite (> r 0.0) v w)) (h w)))
(assert (> r 0.0))
(check-sat)
(pop 1)
(exit)
