; RUN: %solver %s | %OutputCheck %s
; RUN: %solver --incremental=on %s | %OutputCheck %s
; RUN: %solver -d %s | %OutputCheck %s
; An equality's operand is recovered from the witness read over it. Here
; the operand is an if-then-else between arrays whose condition holds a
; float conversion that is lowered late -- a Real is declared, so float
; totalisation waits for the arithmetic, and the constant is out of the
; target's range -- so the lowering rebuilds the read. The node factory
; distributed a read over an if-then-else with a constant-array branch,
; whatever owned the read, and the solve ended in a fatal error.
(set-logic ALL)
(declare-const x (_ BitVec 1))
(declare-const r Real)
(declare-const m (Array (_ BitVec 4) (_ BitVec 4)))
(assert (= m (ite (= x ((_ fp.to_ubv 1) RTZ ((_ to_fp 5 2) RTZ 3.0)))
                  ((as const (Array (_ BitVec 4) (_ BitVec 4))) #x0)
                  (store ((as const (Array (_ BitVec 4) (_ BitVec 4))) #x0)
                         #x1 #x1))))
; CHECK: ^sat$
(check-sat)
(assert (not (= (select m #x2) #x0)))
; CHECK: ^unsat$
(check-sat)
