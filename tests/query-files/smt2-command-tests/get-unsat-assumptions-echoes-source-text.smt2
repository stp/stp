; get-unsat-assumptions returns the assumptions as check-sat-assuming was
; given them: a defined name is not its body, and a term is not the node
; the factory folded it to.
; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
(set-option :produce-unsat-assumptions true)
(set-logic QF_BV)
(declare-const v Bool)
(declare-const |a b| Bool)
(declare-const x (_ BitVec 8))
(define-fun w () Bool (distinct v true))
(define-fun f ((y (_ BitVec 8))) Bool (bvult y #x03))
; a defined name, in both polarities
(check-sat-assuming (v w))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(v w\)$
(check-sat-assuming ((not w) w))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(\(not w\) w\)$
; terms the factory rewrites; whitespace is normalised, comments dropped
(check-sat-assuming ( (not (not v)) ; comment
  (not
    v) ))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(\(not \(not v\)\) \(not v\)\)$
(check-sat-assuming ((let ((z x)) (f z)) (bvugt x #x05)))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(\(let \(\(z x\)\) \(f z\)\) \(bvugt x #x05\)\)$
; a quoted symbol keeps its quotes
(check-sat-assuming (|a b| (not |a b|)))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(\|a b\| \(not \|a b\|\)\)$
; a :named label is not the term it names
(assert (! (bvult x #x0a) :named small))
(check-sat-assuming ((not small)))
; CHECK-NEXT: ^unsat$
(get-unsat-assumptions)
; CHECK-NEXT: ^\(\(not small\)\)$
