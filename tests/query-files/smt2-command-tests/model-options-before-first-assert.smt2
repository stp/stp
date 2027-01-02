; set-logic and declarations leave :produce-models and :produce-assignments
; settable, and a RoundingMode declaration counts as one although it pins
; the symbol with an internal assertion. After the first assertion,
; repeating true where it is already true is still accepted. reset lets
; both options be turned on again; reset-assertions and pop do not.
; RUN: %solver %s | %OutputCheck %s
(set-logic ALL)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r RoundingMode)
(set-option :produce-models true)
(set-option :produce-assignments true)
(set-option :produce-unsat-cores true)
(set-option :produce-unsat-assumptions true)
(assert (! p :named np))
(set-option :produce-models true)
(set-option :produce-assignments true)
(set-option :produce-unsat-cores true)
(set-option :produce-unsat-assumptions true)
; CHECK: ^sat$
(check-sat)
; CHECK-NEXT: ^\(\(\|?np\|? true\)\)$
(get-assignment)
(set-option :produce-models true)
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(p true\)$
; CHECK-NEXT: ^\)$
(get-value (p))
; CHECK-NEXT: ^unsat$
(check-sat-assuming ((not p)))
; CHECK-NEXT: ^\(\(not \|?p\|?\)\)$
(get-unsat-assumptions)
(assert (! (not p) :named nn))
; CHECK-NEXT: ^unsat$
(check-sat)
; CHECK-NEXT: ^\(\|?np\|? \|?nn\|?\)$
(get-unsat-core)
(reset)
(set-logic ALL)
(declare-const p Bool)
; CHECK-NEXT: ^false$
(get-option :produce-models)
(assert p)
(set-option :produce-models false)
(set-option :produce-assignments false)
; CHECK-NEXT: ^sat$
(check-sat)
(reset)
(set-logic ALL)
(declare-const p Bool)
(set-option :produce-models true)
(assert p)
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(p true\)$
; CHECK-NEXT: ^\)$
(get-value (p))
