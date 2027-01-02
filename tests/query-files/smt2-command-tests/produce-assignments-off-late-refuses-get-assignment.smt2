; With :produce-assignments turned off late, its query is refused while the other
; model option still answers.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
; RUN: not %solver --incremental=on %s 2>&1 | %OutputCheck %s
(set-option :produce-models true)
(set-option :produce-assignments true)
(set-logic QF_BV)
(declare-const p Bool)
(assert (! p :named np))
; CHECK: ^sat$
(check-sat)
(set-option :produce-assignments false)
(assert (not (not p)))
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: p
; CHECK-NEXT: ^\)$
(get-model)
; CHECK-NEXT: ^\(error "get-assignment requires :produce-assignments true"\)$
(get-assignment)
