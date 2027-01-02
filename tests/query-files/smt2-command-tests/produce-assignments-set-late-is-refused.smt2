; Model construction is tracked from the first assertion, so the option
; cannot be turned on after one. Refused, and STP's :error-behavior
; is immediate-exit, so the check below never runs.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-logic QF_BV)
(declare-const p Bool)
(assert (! p :named np))
; CHECK: ^\(error "set-option :produce-assignments must come before anything is asserted or checked"\)$
(set-option :produce-assignments true)
; CHECK-NOT: ^sat$
(check-sat)
