; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --uf-ackermann=off %s | %OutputCheck %s
; RUN: %solver --uf-ackermann=on %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
; RUN: %solver -d %s | %OutputCheck %s
; As 74, for a term of the sort that occurs only as a function's argument.
; Lowering replaces the application by its result and keeps the argument
; beside the formula, so a walk of the formula alone never met b, the sort
; was bounded without it, and lazy congruence was free to give b a value no
; element has (#1398).
(set-logic ALL)
(declare-sort S 0)
(declare-const a S)
(declare-const b S)
(declare-const c S)
(declare-const x (_ BitVec 4))
(declare-const p Bool)
(declare-fun f (S) Real)
(declare-fun g (S) (_ BitVec 8))
(declare-fun h ((_ BitVec 4)) S)
(declare-fun q (S S) Bool)
(assert (= (store ((as const (Array S Bool)) false) a true)
           ((as const (Array S Bool)) true)))
; Every element is a, so the applications below agree.
(push 1)
(assert (distinct (f a) (f b)))
; CHECK: ^unsat$
(check-sat)
(pop 1)
(push 1)
(assert (distinct (g a) (g b)))
; CHECK: ^unsat$
(check-sat)
(pop 1)
; A result that is itself only an argument.
(push 1)
(assert (distinct (f a) (f (h x))))
; CHECK: ^unsat$
(check-sat)
(pop 1)
(push 1)
(assert (distinct (f a) (f (ite p b c))))
; CHECK: ^unsat$
(check-sat)
(pop 1)
(push 1)
(assert (q b c))
(assert (not (q c a)))
; CHECK: ^unsat$
(check-sat)
(pop 1)
(push 1)
(assert (= (f a) (f b)))
(assert (> (f b) 1.0))
(assert (= (g c) #x07))
; CHECK: ^sat$
(check-sat)
(pop 1)
