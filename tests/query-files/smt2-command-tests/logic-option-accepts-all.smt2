; RUN: %solver --logic=ALL %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic ALL %s 2>&1 | %OutputCheck %s
; ALL is a logic for set-logic, so it is one for the logic option: the
; switches of every fragment STP decides. The script's own set-logic still
; chooses the keywords it is read with.
; CHECK: ^sat
(set-logic QF_BV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= a b))
(assert (= (f (select a #x1)) #x2))
(check-sat)
