; With both model options turned off late, checks go on and no model
; query is answered.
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
(set-option :produce-models false)
(assert (not (not p)))
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\(error "get-model requires :produce-models true"\)$
(get-model)
