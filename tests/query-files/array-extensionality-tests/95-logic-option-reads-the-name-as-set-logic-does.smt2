; RUN: %solver --logic=QF_ABV %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_ABVFP %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_ABVFPLRA %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_AX %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_AUFBV %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_UFABVFP %s 2>&1 | %OutputCheck %s
; RUN: %solver --logic=QF_UFABVFPLRA %s 2>&1 | %OutputCheck %s
; RUN: not %solver --logic=QF_BV %s 2>&1 | %OutputCheck --check-prefix=OFF %s
; RUN: not %solver --logic=QF_UFBV %s 2>&1 | %OutputCheck --check-prefix=OFF %s
; The logic option switches on what the name says, and the name is read the
; way a script's set-logic reads it: any logic with arrays brings equality
; between whole arrays. The script's own logic here has none.
; CHECK: ^sat
; CHECK-NEXT: ^unsat
; OFF: cannot decide equality between whole array terms
(set-logic QF_BV)
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-const b (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= a b))
(check-sat)
(assert (distinct (select a #x3) (select b #x3)))
(check-sat)
