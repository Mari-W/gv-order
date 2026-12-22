; Example B.8 (The factorial server), PDF p.31-32.  p.32: "the constraint is the
; one of Example B.7".  This file is the B.7 encoding again.
; Facts as printed (n in N), hat = both ends (p.3: hat(x) < hat(y) stands for
; x<y, x<dual(y), dual(x)<y, dual(x)<dual(y); hat(x^+k) = hat(x)^+k):
;   C = { hat(iota.kappa^(n+1)) < hat(iota.kappa^n), hat(iota.kappa^(n+1))^+ < hat(iota.kappa^n) }
; Mapping: a = 0, b = n (depth), iota.kappa^0 = iota.  SECOND INDEX: b.
;   The order DESCENDS in n; there is no rank in N (paper), but over Int a rank
;   -2n + offset exists.
; Expected: sat (paper: the program is deadlock free).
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
; program order on name 0, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 0 b p k 0 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 0 b p k)) (R xa xb xp xk 0 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; hat(iota.kappa^(n+1)) < hat(iota.kappa^n): all four polarity pairs
(assert (forall ((n Int) (pp Int) (qq Int)) (=> (and (>= n 0) (or (= pp 0) (= pp 1)) (or (= qq 0) (= qq 1))) (R 0 (+ n 1) pp 0 0 n qq 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (n Int) (pp Int) (qq Int)) (=> (and (and (>= n 0) (or (= pp 0) (= pp 1)) (or (= qq 0) (= qq 1))) (R xa xb xp xk 0 (+ n 1) pp 0)) (R xa xb xp xk 0 n qq 0))))
; hat(iota.kappa^(n+1))^+ < hat(iota.kappa^n): all four polarity pairs
(assert (forall ((n Int) (pp Int) (qq Int)) (=> (and (>= n 0) (or (= pp 0) (= pp 1)) (or (= qq 0) (= qq 1))) (R 0 (+ n 1) pp 1 0 n qq 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (n Int) (pp Int) (qq Int)) (=> (and (and (>= n 0) (or (= pp 0) (= pp 1)) (or (= qq 0) (= qq 1))) (R xa xb xp xk 0 (+ n 1) pp 1)) (R xa xb xp xk 0 n qq 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
