; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --uf-propagate-equalities=on %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
;
; A function's float argument whose value depends on a Real term, where the
; Real term in turn holds a float operation. Reading the argument's model
; value encodes the float term, and the encoding used to rewrite the float
; operation under the Real term and then rebuild the Real term by its widths:
; "GetIndexWidth: mathematical Real has no array index width".
;
; Each assertion reaches it by a different Real term: an application whose
; argument is a partial conversion, fp.to_real of an operation, and an ite
; whose condition holds a partial conversion. The last two assertions reach
; it only once the equality has been substituted for r.
(set-logic ALL)
(set-option :produce-models true)
(declare-fun x () (_ FloatingPoint 3 2))
(declare-fun r () Real)
(declare-fun f ((_ FloatingPoint 3 2)) Real)
(declare-fun g ((_ BitVec 5)) Real)
(declare-fun h ((_ FloatingPoint 3 2)) Real)
(declare-fun k ((_ FloatingPoint 3 2)) Real)
(declare-fun m ((_ FloatingPoint 3 2)) Real)
(declare-fun n ((_ BitVec 5)) Real)
(assert (> (f (fp.neg (ite (>= 1.0 (g ((_ fp.to_sbv 5) RTP x))) (_ +zero 3 2) x))) 0.0))
(assert (> (h (fp.neg (ite (>= 1.0 (fp.to_real (fp.add RNE x x))) (_ +zero 3 2) x))) 1.0))
(assert (> (k (fp.abs (ite (>= 1.0 (ite (= #b00001 ((_ fp.to_sbv 5) RTP x)) r 2.0)) (_ +zero 3 2) x))) 2.0))
(assert (= (m (fp.neg (ite (>= 1.0 r) (_ +zero 3 2) x))) r))
(assert (= (n ((_ fp.to_sbv 5) RTP x)) r))
(assert (fp.lt x (_ +zero 3 2)))
(check-sat)
(get-model)
; CHECK: ^sat
; CHECK: ^\(define-fun \|f\| \(\(x0 \(_ FloatingPoint 3 2\)\)\) Real$
; CHECK: ^\(define-fun \|h\| \(\(x0 \(_ FloatingPoint 3 2\)\)\) Real$
; CHECK: ^\(define-fun \|k\| \(\(x0 \(_ FloatingPoint 3 2\)\)\) Real$
; CHECK: ^\(define-fun \|m\| \(\(x0 \(_ FloatingPoint 3 2\)\)\) Real$
