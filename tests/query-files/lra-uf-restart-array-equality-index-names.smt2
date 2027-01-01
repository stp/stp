; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
; RUN: %solver --SMTLIB2 --uf-lazy-in-place=0 %s | %OutputCheck %s
;
; With in-place congruence rounds off, each lazy congruence round is a new
; solve of the query. It inherited the previous round's array read table,
; whose rows already carried index variables, so the new formula never tied
; them to their indexes and the array-equality check failed with "a scalar
; name disagrees with its term". Each round now starts from an empty table.
; A witness, not a robust trigger.
;
; CHECK: ^sat$
(set-logic ALL)
(declare-sort S0 0)
(declare-fun v0 () Bool)
(declare-fun v1 () (_ BitVec 1))
(declare-fun v2 () (Array (_ BitVec 1) Bool))
(declare-fun v4 () S0)
(declare-fun v7 () (_ BitVec 1))
(declare-fun v8 () Bool)
(declare-fun v6 () Real)
(declare-fun f0 (S0 (_ BitVec 1)) Real)
(assert (xor (or (ite (= (store v2 v1 false) (ite v0 v2 ((as const (Array (_ BitVec 1) Bool)) false))) false v8) (= (f0 v4 v7) v6)) (< 3.25 (f0 v4 #b1))))
(check-sat)
