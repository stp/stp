; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
;
; A function applied to a Real, with no Real symbol declared, next to an
; assertion or an assumption that makes the conjunction of its level fold to
; false. Whether the query holds Real syntax was judged on the folded
; conjunction, while the core terms and the assumptions kept the source
; terms, so the bit-vector incremental engine was handed a Real:
; "GetIndexWidth: mathematical Real has no array index width".
(set-option :produce-unsat-cores true)
(set-option :produce-unsat-assumptions true)
(set-logic ALL)
(declare-fun x () (_ FloatingPoint 11 53))
(declare-fun b () Bool)
(declare-fun f ((_ BitVec 8) Real) Bool)
(define-fun w () Bool (f #x02 (fp.to_real x)))
(define-fun z () Bool false)
(push 1)
(assert (! false :named A0))
(assert (! (f #x01 1.5) :named A1))
; CHECK: ^unsat
(check-sat)
(pop 1)
(push 1)
(assert (! (f #x01 (ite b 1.5 2.5)) :named A2))
(assert (! (not (f #x01 (ite b 1.5 2.5))) :named A3))
; CHECK-NEXT: ^unsat
(check-sat)
; CHECK-NEXT: ^\(\|A2\| \|A3\|\)
(get-unsat-core)
(pop 1)
; CHECK-NEXT: ^unsat
(check-sat-assuming (w (not w)))
; CHECK-NEXT: ^unsat
(check-sat-assuming (z w))
(set-option :produce-unsat-cores false)
; CHECK-NEXT: ^unsat
(check-sat-assuming (w (not w)))
; CHECK-NEXT: ^unsat
(check-sat-assuming (z w))
; CHECK-NEXT: ^sat
(check-sat-assuming (w))
