; REQUIRES: default-backend-propagator
; RUN: %solver --SMTLIB2 %s | %OutputCheck %s
; RUN: %solver --SMTLIB2 -s --lra-float-driver=1 --lra-float-reroute=1 --lra-float-reroute-floor=0 %s 2>&1 | %OutputCheck --check-prefix=REROUTE %s
;
; The array-equality form of lra-reroute-rebinds-array-index-anchors.smt2:
; the re-solve after a float-tier reroute inherited the abandoned solve's
; read table, so the index variable of the store at (bvnot v1) was never
; tied to its index. The consistency check read the free variable and the
; solve ended in "array-equality: a scalar name disagrees with its term".
; A witness, not a robust trigger: the reroute has to fire and the free
; variable has to take the other value, and neither holds under every option
; set the suite sweeps. The answer is checked, the reroute is not.
;
; CHECK: ^sat$
; REROUTE: ^sat$
(set-logic ALL)
(declare-fun v0 () (Array (_ BitVec 1) (_ FloatingPoint 3 2)))
(declare-fun v1 () (_ BitVec 1))
(declare-fun v2 () (_ FloatingPoint 3 2))
(declare-fun v3 () Real)
(assert (= (= (store v0 (bvnot v1) v2) (store v0 v1 (_ +zero 3 2))) (> (ite (= v1 #b0) v3 (* 2.0 v3)) (fp.to_real v2))))
(check-sat)
