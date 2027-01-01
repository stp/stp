; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
;
; A Real argument that is a constant, or a compound term no definition names,
; is not in the solved formula: with no Real symbol either, no Real solve runs
; and none commits an exact model. The function's model still has to give each
; observed argument a value. get-model used to abort on a constant with "no
; current exact Real model" and on a compound term with "an observed argument
; has no model value"; get-value with "certified application argument has no
; model value".
(set-logic ALL)
(set-option :produce-models true)
(declare-fun b () Bool)
(declare-fun x () (_ FloatingPoint 3 2))
(declare-fun f (Real) Bool)
(declare-fun g (Real) Bool)
(declare-fun h (Real (_ FloatingPoint 3 2)) Bool)
(assert (f 1.5))
(assert (not (f (- 2.0))))
(assert b)
(assert (g (ite b (/ 1.0 3.0) 2.0)))
(assert (= x (fp #b0 #b011 #b1)))
(assert (h (fp.to_real x) x))
(check-sat)
(get-model)
(get-value ((f 1.5) (f 7.0) (g (/ 1.0 3.0)) (g 2.0) (h 1.5 x)))
; CHECK: ^sat
; CHECK: ^\(define-fun \|f\| \(\(x0 Real\)\) Bool$
; CHECK-NEXT: ^  \(ite \(= x0 \(- 2\)\) false \(ite \(= x0 \(/ 3 2\)\) true false\)\)\)$
; CHECK: ^\(define-fun \|g\| \(\(x0 Real\)\) Bool$
; CHECK-NEXT: ^  \(ite \(= x0 \(/ 1 3\)\) true false\)\)$
; CHECK: ^\(define-fun \|h\| \(\(x0 Real\) \(x1 \(_ FloatingPoint 3 2\)\)\) Bool$
; CHECK-NEXT: ^  \(ite \(and \(= x0 \(/ 3 2\)\) \(= x1 \(fp #b0 #b011 #b1\)\)\) true false\)\)$
; CHECK: \(f 1\.5\) true
; CHECK: \(f 7\.0\) false
; CHECK: \(g \(/ 1\.0 3\.0\)\) true
; CHECK: \(g 2\.0\) false
; CHECK: \(h 1\.5 x\) true
