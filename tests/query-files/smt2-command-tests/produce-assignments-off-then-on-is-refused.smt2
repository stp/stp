; Turned off after the first assertion, the option cannot be turned back
; on before reset: the model was not tracked in between.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-option :produce-assignments true)
(set-logic QF_BV)
(declare-const p Bool)
(assert (! p :named np))
(set-option :produce-assignments true)
(set-option :produce-assignments false)
(set-option :produce-assignments false)
; CHECK: ^\(error "set-option :produce-assignments must come before anything is asserted or checked"\)$
(set-option :produce-assignments true)
; CHECK-NOT: ^sat$
(check-sat)
