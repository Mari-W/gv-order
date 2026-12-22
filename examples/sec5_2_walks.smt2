; Section 5.2 (Context-free session types), PDF p.19 (not a numbered example).
; Facts as printed:
;   walks(x) = muX. {x} u { q+, q.l_i, dual(q.l_i) | q in X, i in {0,1} }
;   C = { q < zeta, q < q.l_i, q < dual(q.l_i) | q in walks(iota), i in {0,1} }
; DIFFERENT ENCODING (two coordinates, not the 8-argument format):
;   a point is (w, p).  w codes the word over {+, l0, l1} that leads from iota to
;   the point, in base 4 with digits + = 1, l0 = 2, l1 = 3 (iota is w = 0);
;   p = polarity of the last name.  q+ = (4w+1, p); q.l_i = (4w+2+i, 0), because
;   Fig. 4 gives dual(x).l = x.l, so a field step resets the polarity; dual(q.l_i)
;   = (4w+2+i, 1).  The base-4 code is injective, so the encoding is exact.
;   zeta = (-1, 0), a separate root.  zeta's own program order zeta < zeta+ is
;   left out: zeta is a sink of C and its chain never returns to a walk point.
;   W(w, p) is the least set walks(iota), defined by Horn clauses.
;   Program order q < q+ is stated for walk points (q+ is again a walk point).
;   Base clauses are guarded by W(w,p).  Step clauses are guarded by w >= 0
;   only, so they keep one predicate atom (linear).  This is exact: a path
;   starts at a walk point and every edge target is a walk point or zeta
;   (w = -1), so the end of a path with w >= 0 is a walk point.  (First version
;   had W(w,p) in the step body too, two atoms, non-linear; it timed out at 120 s.)
; Expected: sat (the paper types sendTree and the other programs under this C).

(set-logic HORN)
(declare-fun W (Int Int) Bool)
(declare-fun R (Int Int Int Int) Bool)

; walks(iota)
(assert (W 0 0))
(assert (forall ((w Int) (p Int)) (=> (W w p) (W (+ (* 4 w) 1) p))))
(assert (forall ((w Int) (p Int) (i Int)) (=> (and (W w p) (or (= i 0) (= i 1))) (W (+ (* 4 w) 2 i) 0))))
(assert (forall ((w Int) (p Int) (i Int)) (=> (and (W w p) (or (= i 0) (= i 1))) (W (+ (* 4 w) 2 i) 1))))

; program order q < q+
(assert (forall ((w Int) (p Int) (i Int)) (=> (W w p) (R w p (+ (* 4 w) 1) p))))
(assert (forall ((xw Int) (xp Int) (w Int) (p Int) (i Int)) (=> (and (>= w 0) (R xw xp w p)) (R xw xp (+ (* 4 w) 1) p))))
; q < zeta
(assert (forall ((w Int) (p Int) (i Int)) (=> (W w p) (R w p (- 1) 0))))
(assert (forall ((xw Int) (xp Int) (w Int) (p Int) (i Int)) (=> (and (>= w 0) (R xw xp w p)) (R xw xp (- 1) 0))))
; q < q.l_i
(assert (forall ((w Int) (p Int) (i Int)) (=> (and (W w p) (or (= i 0) (= i 1))) (R w p (+ (* 4 w) 2 i) 0))))
(assert (forall ((xw Int) (xp Int) (w Int) (p Int) (i Int)) (=> (and (and (>= w 0) (or (= i 0) (= i 1))) (R xw xp w p)) (R xw xp (+ (* 4 w) 2 i) 0))))
; q < dual(q.l_i)
(assert (forall ((w Int) (p Int) (i Int)) (=> (and (W w p) (or (= i 0) (= i 1))) (R w p (+ (* 4 w) 2 i) 1))))
(assert (forall ((xw Int) (xp Int) (w Int) (p Int) (i Int)) (=> (and (and (>= w 0) (or (= i 0) (= i 1))) (R xw xp w p)) (R xw xp (+ (* 4 w) 2 i) 1))))

(assert (forall ((w Int) (p Int)) (=> (R w p w p) false)))

(check-sat)
(get-model)
