; RUN: not %solver %s 2>&1 | %OutputCheck %s
; A script names its logic once. (set-option :logic) after (set-logic) once
; took back the first logic's switches and left its keywords open.
; CHECK-L: set-option :logic names the logic, as set-logic does
; CHECK-NOT: ^sat
(set-logic QF_ABV)
(set-option :logic QF_BV)
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= a b))
(check-sat)
