; Theorem B.12, PDF p.33, Milner's scheduler.
; Facts as printed: the reversal asks r2 < r0 against r0 < r1 and r1 < r2.
; Mapping: a = 10, 11, 12 for r0, r1, r2 (opaque points).
; Expected: unsat.
;
; Encoding (all files): a point is (a, b, p, k). a = name id, b = index of
; the name (0 for unindexed names), p = 0 plain / 1 overlined (dual), k = offset,
; so (a,b,p,k) stands for n^{+k} or dual(n)^{+k}.  R(x, y) = "x strictly below y".
; Program order x < x+ is stated at every offset k >= 0 for both polarities
; (O-Po, O-DPo, p.6).  Each fact schema yields a base clause and a left-linear
; step clause.  Query R(x,x) => false: sat = acyclic (accepted), unsat = cycle.

(set-logic HORN)
(declare-fun R (Int Int Int Int Int Int Int Int) Bool)

; ---- program order -------------------------------------------------
; program order on name 10, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 10 b p k 10 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 10 b p k)) (R xa xb xp xk 10 b p (+ k 1)))))
; program order on name 11, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 11 b p k 11 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 11 b p k)) (R xa xb xp xk 11 b p (+ k 1)))))
; program order on name 12, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 12 b p k 12 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 12 b p k)) (R xa xb xp xk 12 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; r0 < r1
(assert (R 10 0 0 0 11 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 10 0 0 0)) (R xa xb xp xk 11 0 0 0))))
; r1 < r2
(assert (R 11 0 0 0 12 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 11 0 0 0)) (R xa xb xp xk 12 0 0 0))))
; reversal: r2 < r0
(assert (R 12 0 0 0 10 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 12 0 0 0)) (R xa xb xp xk 10 0 0 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
