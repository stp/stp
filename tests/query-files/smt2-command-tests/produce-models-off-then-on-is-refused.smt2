; Turned off after the first assertion, the option cannot be turned back
; on before reset: the model was not tracked in between.
; RUN: not %solver %s 2>&1 | %OutputCheck %s
(set-option :produce-models true)
(set-logic QF_BV)
(declare-const p Bool)
(assert (! p :named np))
(set-option :produce-models true)
(set-option :produce-models false)
(set-option :produce-models false)
; CHECK: ^\(error "set-option :produce-models must come before anything is asserted or checked"\)$
(set-option :produce-models true)
; CHECK-NOT: ^sat$
(check-sat)
