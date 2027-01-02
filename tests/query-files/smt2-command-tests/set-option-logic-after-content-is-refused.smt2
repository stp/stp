; RUN: not %solver %s 2>&1 | %OutputCheck %s
; Content without a set-logic has chosen ALL, so the logic is named already.
; CHECK-L: set-option :logic names the logic, as set-logic does
; CHECK-NOT: ^sat
(declare-const x (_ BitVec 8))
(set-option :logic QF_BV)
(assert (= x #x01))
(check-sat)
