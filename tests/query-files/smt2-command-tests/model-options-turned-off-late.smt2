; A model option may be turned off at any time. The two share one model
; request, so with one off the other still answers, across a further
; assertion and check. reset makes both settable to true again.
; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
(set-option :produce-models true)
(set-option :produce-assignments true)
(set-logic QF_BV)
(declare-const p Bool)
(declare-const q Bool)
(assert (! p :named np))
; CHECK: ^sat$
(check-sat)
(set-option :produce-models false)
; CHECK-NEXT: ^false$
(get-option :produce-models)
; CHECK-NEXT: ^true$
(get-option :produce-assignments)
; CHECK-NEXT: ^\(\(\|np\| true\)\)$
(get-assignment)
(assert (! (not q) :named nq))
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\(\(\|np\| true\) \(\|nq\| true\)\)$
(get-assignment)
(reset)
(set-option :produce-models true)
(set-option :produce-assignments true)
(set-logic QF_BV)
(declare-const p Bool)
(declare-const q Bool)
(assert (! p :named np))
; CHECK-NEXT: ^sat$
(check-sat)
(set-option :produce-assignments false)
; CHECK-NEXT: ^true$
(get-option :produce-models)
; CHECK-NEXT: ^false$
(get-option :produce-assignments)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(p true\)$
; CHECK-NEXT: ^\)$
(get-value (p))
(assert (! (not q) :named nq))
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(p true\)$
; CHECK-NEXT: ^\(q false\)$
; CHECK-NEXT: ^\)$
(get-value (p q))
(set-option :produce-models false)
; CHECK-NEXT: ^sat$
(check-sat)
(reset)
(set-option :produce-models true)
(set-logic QF_BV)
(declare-const p Bool)
(assert p)
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(p true\)$
; CHECK-NEXT: ^\)$
(get-value (p))
