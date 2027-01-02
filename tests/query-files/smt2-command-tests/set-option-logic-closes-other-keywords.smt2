; RUN: not %solver %s 2>&1 | %OutputCheck %s
; The keywords (set-option :logic X) opens are the ones X names and no
; others, as under (set-logic X): QF_BV has no floating-point names.
; CHECK-L: FloatingPoint is a floating-point name
; CHECK-NOT: ^sat
(set-option :logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ FloatingPoint 5 11))
(assert (= x #x01))
(check-sat)
