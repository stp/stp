; With :produce-models turned off late, its query is refused while the other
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
(set-option :produce-models false)
(assert (not (not p)))
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\(\(\|np\| true\)\)$
(get-assignment)
; CHECK-NEXT: ^\(error "get-value requires :produce-models true"\)$
(get-value (p))
