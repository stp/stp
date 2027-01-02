; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
;
; A Real term in a get-value, or under a named term get-assignment reads, need
; not be in the assertions: with no Real symbol declared and no Real syntax
; left in them, no Real solve runs and none commits an exact model. The term
; is still one over constants and the counterexample. A Real-sorted term used
; to answer "unsupported", and a comparison the parser does not fold ended the
; run with "the exact Real model does not decide this predicate".
;
; fp.to_real of NaN or an infinity is unspecified; with nothing constraining
; it the model gives zero, so (- (/ 1 3)) is not above it and 1.0 is.
(set-logic ALL)
(set-option :produce-models true)
(set-option :produce-assignments true)
(declare-fun p () Bool)
(declare-fun x () (_ FloatingPoint 3 2))
(assert p)
(assert (= x (fp #b0 #b011 #b1)))
(assert (or true (! (< 1.0 (fp.to_real x)) :named above_one)))
(check-sat)
(get-value (3.0))
(get-value ((* 2.0 0.5) (/ 1 3) (ite p 1.0 2.0) (fp.to_real x)))
(get-value ((fp.to_real (_ NaN 3 2)) (fp.to_real (_ -oo 3 2))))
(get-value ((> (- (/ 1 3)) (fp.to_real (_ -oo 3 2)))))
(get-value ((> 1.0 (fp.to_real (_ NaN 3 2))) (< (ite p 1.0 2.0) 1.5)))
(get-value ((= 1.5 (fp.to_real x)) (and p (<= 2.0 (fp.to_real x)))))
(get-value ((ite (< 1.0 (fp.to_real x)) #b01 #b10)))
(get-assignment)
(get-model)
; CHECK: ^sat
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(3\.0 3\)$
; CHECK: ^\(\(\* 2\.0 0\.5\) 1\)$
; CHECK-NEXT: ^\(\(/ 1 3\) \(/ 1 3\)\)$
; CHECK-NEXT: ^\(\(ite p 1\.0 2\.0\) 1\)$
; CHECK-NEXT: ^\(\(fp\.to_real x\) \(/ 3 2\)\)$
; CHECK: ^\(\(fp\.to_real \(_ NaN 3 2\)\) 0\)$
; CHECK-NEXT: ^\(\(fp\.to_real \(_ -oo 3 2\)\) 0\)$
; CHECK: ^\(\(> \(- \(/ 1 3\)\) \(fp\.to_real \(_ -oo 3 2\)\)\) false\)$
; CHECK: ^\(\(> 1\.0 \(fp\.to_real \(_ NaN 3 2\)\)\) true\)$
; CHECK-NEXT: ^\(\(< \(ite p 1\.0 2\.0\) 1\.5\) true\)$
; CHECK: ^\(\(= 1\.5 \(fp\.to_real x\)\) true\)$
; CHECK-NEXT: ^\(\(and p \(<= 2\.0 \(fp\.to_real x\)\)\) false\)$
; CHECK: ^\(\(ite \(< 1\.0 \(fp\.to_real x\)\) #b01 #b10\) #b01\)$
; CHECK: ^\(\(\|above_one\| true\)\)$
; CHECK: ^\(define-fun \|p\| \(\) Bool true\)$
; CHECK-NOT: Real
