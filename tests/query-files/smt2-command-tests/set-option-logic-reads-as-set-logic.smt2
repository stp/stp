; RUN: %solver %s 2>&1 | %OutputCheck %s
; (set-option :logic X) names the logic as (set-logic X) does: the same
; keywords, the same switches. It once switched on the functions and the
; array equality and left every theory keyword closed, so a script that
; began with it could not write (_ BitVec 8).
; CHECK: ^sat
; CHECK-NEXT: ^sat
; CHECK-NEXT: ^sat
; CHECK-NEXT: ^sat
(set-option :logic QF_ABV)
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= a b))
(assert (= (bvadd (select a #x1) #x1) #x2))
(check-sat)
(reset)
(set-option :logic QF_UFABVFPLRA)
(declare-fun f ((_ BitVec 4)) (_ FloatingPoint 5 11))
(declare-const a (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const b (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const r Real)
(assert (= a b))
(assert (fp.eq (select a #x1) (f #x1)))
(assert (< (fp.to_real (f #x1)) r))
(check-sat)
(reset)
(set-option :logic QF_UFLRA)
(declare-sort U 0)
(declare-fun k (U) Real)
(declare-const u U)
(assert (< (k u) 1.5))
(check-sat)
(reset)
(set-option :logic ALL)
(declare-fun g ((_ BitVec 4)) (_ FloatingPoint 5 11))
(declare-const c (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const d (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const s Real)
(assert (= c d))
(assert (fp.eq (select c #x1) (g #x1)))
(assert (< (fp.to_real (g #x1)) s))
(check-sat)
