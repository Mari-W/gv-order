; Section C "What stays out", PDF p.33 (not a numbered example).  Two threads
; joined by two channels that branch on the same bit and pick matching orders.
; Facts as printed: iota1 < dual(iota2) from one thread, dual(iota2) < iota1
; from the other.
; Mapping: a = 1 iota1, a = 2 iota2.
; Expected: unsat (the program does not type, although it is deadlock free).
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
; program order on name 1, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 1 b p k 1 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 1 b p k)) (R xa xb xp xk 1 b p (+ k 1)))))
; program order on name 2, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 2 b p k 2 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 2 b p k)) (R xa xb xp xk 2 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; iota1 < dual(iota2)
(assert (R 1 0 0 0 2 0 1 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 0 0)) (R xa xb xp xk 2 0 1 0))))
; dual(iota2) < iota1
(assert (R 2 0 1 0 1 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 2 0 1 0)) (R xa xb xp xk 1 0 0 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
