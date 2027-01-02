; :produce-unsat-cores and :produce-unsat-assumptions may change value
; between checks, in either direction: the check after the change rebuilds
; what the option needs. Only the model options are fixed by the first
; assertion.
; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
(set-logic QF_BV)
(declare-const p Bool)
(declare-const q Bool)
(assert (! p :named np))
(push 1)
(assert (! (not p) :named nn))
; CHECK: ^unsat$
(check-sat)
(set-option :produce-unsat-cores true)
; CHECK-NEXT: ^unsat$
(check-sat)
; CHECK-NEXT: ^\(\|np\| \|nn\|\)$
(get-unsat-core)
(set-option :produce-unsat-cores false)
; CHECK-NEXT: ^false$
(get-option :produce-unsat-cores)
; CHECK-NEXT: ^unsat$
(check-sat)
(set-option :produce-unsat-cores true)
; CHECK-NEXT: ^unsat$
(check-sat)
; CHECK-NEXT: ^\(\|np\| \|nn\|\)$
(get-unsat-core)
(pop 1)
; CHECK-NEXT: ^unsat$
(check-sat-assuming (q (not p)))
(set-option :produce-unsat-assumptions true)
; CHECK-NEXT: ^unsat$
(check-sat-assuming (q (not p)))
; CHECK-NEXT: ^\(\(not p\)\)$
(get-unsat-assumptions)
(set-option :produce-unsat-assumptions false)
; CHECK-NEXT: ^false$
(get-option :produce-unsat-assumptions)
; CHECK-NEXT: ^unsat$
(check-sat-assuming (q (not p)))
(set-option :produce-unsat-assumptions true)
; CHECK-NEXT: ^unsat$
(check-sat-assuming (q (not p)))
; CHECK-NEXT: ^\(\(not p\)\)$
(get-unsat-assumptions)
