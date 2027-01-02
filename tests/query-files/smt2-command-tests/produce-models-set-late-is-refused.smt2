; Model construction is tracked from the first assertion, so the option
; cannot be turned on after one. Refused, and STP's :error-behavior
; is immediate-exit, so the check below never runs.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-logic QF_BV)
(declare-const p Bool)
(assert p)
; CHECK: ^\(error "set-option :produce-models must come before anything is asserted or checked"\)$
(set-option :produce-models true)
; CHECK-NOT: ^sat$
(check-sat)
