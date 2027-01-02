; reset-assertions empties the assertion stack and keeps the options, and
; it does not reopen them: only reset returns to the state where a model
; option can be turned on.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-logic QF_BV)
(declare-const p Bool)
(push 1)
(assert p)
(pop 1)
(reset-assertions)
; CHECK: ^\(error "set-option :produce-assignments must come before anything is asserted or checked"\)$
(set-option :produce-assignments true)
; CHECK-NOT: ^sat$
(check-sat)
