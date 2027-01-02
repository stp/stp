; RUN: %solver %s 2>&1 | %OutputCheck %s
; QF_UFABVFP and QF_UFABVFPLRA are aliases of QF_AUFBVFP and QF_AUFBVFPLRA,
; so they switch on everything those do, equality between whole arrays
; included. They once kept the keywords and the functions and lost the
; equality, because it alone was decided from how the name begins.
; CHECK-NOT: array-equality
; CHECK: ^sat
; CHECK-NEXT: ^unsat
; CHECK-NEXT: ^sat
; CHECK-NEXT: ^unsat
(set-logic QF_UFABVFP)
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= a b))
(check-sat)
(assert (distinct (select a #x3) (select b #x3)))
(check-sat)
(reset)
(set-logic QF_UFABVFPLRA)
(declare-fun f ((_ BitVec 4)) (_ FloatingPoint 5 11))
(declare-const a (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const b (Array (_ BitVec 4) (_ FloatingPoint 5 11)))
(declare-const r Real)
(assert (= a b))
(assert (fp.eq (select a #x1) (f #x1)))
(assert (< (fp.to_real (f #x1)) r))
(check-sat)
(assert (fp.lt (select a #x1) (select b #x1)))
(check-sat)
