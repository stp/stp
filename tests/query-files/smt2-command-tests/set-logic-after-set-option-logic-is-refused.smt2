; RUN: not %solver %s 2>&1 | %OutputCheck %s
; CHECK-L: set-logic is not permitted in the current solver mode
; CHECK-NOT: ^sat
(set-option :logic QF_BV)
(set-logic QF_ABV)
(declare-const x (_ BitVec 8))
(assert (= x #x01))
(check-sat)
