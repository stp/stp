; RUN: %solver --lra-incremental-session=1 %s | %OutputCheck %s
; RUN: %solver --incremental=on --lra-incremental-session=1 %s | %OutputCheck %s
; RUN: %solver %s | %OutputCheck %s
;
; The persistent Real session commits an exact Real model without running
; the batch solve. A reader of that model values a function argument of
; another sort from the counterexample. The session did not pass it on, so
; after a push get-value answered "unsupported" for (f true), and a
; comparison over it ended the run with "the exact Real model does not decide
; this predicate".
;
; No function is constrained, so each application has the default value 0;
; z is fixed by the assertions.
(set-logic ALL)
(set-option :produce-models true)
(set-option :produce-assignments true)
(declare-fun p () Bool)
(declare-fun q () Bool)
(declare-fun v () (_ BitVec 4))
(declare-fun z () Real)
(declare-fun f (Bool) Real)
(declare-fun g ((_ BitVec 4) Real) Real)
(declare-fun h (Real) Real)
(declare-fun r (Real Bool) Bool)
(push 1)
(assert p)
(assert (not q))
(assert (= z 2.5))
(assert (or true (! (< (f true) 1.0) :named below_one)))
; CHECK: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(\(f true\) 0\)$
; CHECK-NEXT: ^\(\(f q\) 0\)$
; CHECK-NEXT: ^\(\(g #x3 1\.5\) 0\)$
; CHECK-NEXT: ^\(\(g v z\) 0\)$
; CHECK-NEXT: ^\)$
(get-value ((f true) (f q) (g #x3 1.5) (g v z)))
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(\(< \(f true\) 1\.0\) true\)$
; CHECK-NEXT: ^\(\(\+ \(f p\) z\) \(/ 5 2\)\)$
; CHECK-NEXT: ^\(\(h \(f true\)\) 0\)$
; CHECK-NEXT: ^\(\(f \(r z p\)\) 0\)$
; CHECK-NEXT: ^\)$
(get-value ((< (f true) 1.0) (+ (f p) z) (h (f true)) (f (r z p))))
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(\(ite p z 1\.0\) \(/ 5 2\)\)$
; CHECK-NEXT: ^\(\(ite q \(f true\) 2\.0\) 2\)$
; CHECK-NEXT: ^\(\(<= \(ite q \(f true\) 2\.0\) 1\.0\) false\)$
; CHECK-NEXT: ^\)$
(get-value ((ite p z 1.0) (ite q (f true) 2.0) (<= (ite q (f true) 2.0) 1.0)))
; CHECK-NEXT: ^\(\(\|below_one\| true\)\)$
(get-assignment)
(pop 1)
(assert q)
; CHECK-NEXT: ^sat$
(check-sat)
; CHECK-NEXT: ^\($
; CHECK-NEXT: ^\(\(f q\) 0\)$
; CHECK-NEXT: ^\(\(> \(g v 0\.5\) \(- 1\.0\)\) true\)$
; CHECK-NEXT: ^\)$
(get-value ((f q) (> (g v 0.5) (- 1.0))))
