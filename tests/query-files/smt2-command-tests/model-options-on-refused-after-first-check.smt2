; A check closes the window for turning a model option on, as an assertion
; does, with or without assertions to check.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-logic QF_BV)
(declare-const p Bool)
; CHECK: ^sat$
(check-sat)
; CHECK-NEXT: ^\(error "set-option :produce-models must come before anything is asserted or checked"\)$
(set-option :produce-models true)
; CHECK-NOT: ^sat$
(check-sat)
