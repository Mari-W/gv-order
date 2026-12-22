; Example 4.1 (The received chain), PDF p.17 (constraint), p.18 (rank).
; Same content as ../chain.smt2 in the general 8-argument format.
; Facts as printed (n in N):
;   (iota.kappa^n)+ < dual(iota.kappa^(n+1)),
;   dual(iota.kappa^n)+ < iota.kappa^(n+1),
;   dual(iota.kappa^n) < dual(iota.kappa^(n+1))
; Mapping: a = 0, b = n (depth), iota.kappa^0 = iota.  SECOND INDEX: b.
; Expected: sat (rank 2*depth + offset at either polarity).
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
; (iota.kappa^n)+ < dual(iota.kappa^(n+1))
(assert (forall ((n Int)) (=> (>= n 0) (R 0 n 0 1 0 (+ n 1) 1 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (n Int)) (=> (and (>= n 0) (R xa xb xp xk 0 n 0 1)) (R xa xb xp xk 0 (+ n 1) 1 0))))
; dual(iota.kappa^n)+ < iota.kappa^(n+1)
(assert (forall ((n Int)) (=> (>= n 0) (R 0 n 1 1 0 (+ n 1) 0 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (n Int)) (=> (and (>= n 0) (R xa xb xp xk 0 n 1 1)) (R xa xb xp xk 0 (+ n 1) 0 0))))
; dual(iota.kappa^n) < dual(iota.kappa^(n+1))
(assert (forall ((n Int)) (=> (>= n 0) (R 0 n 1 0 0 (+ n 1) 1 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (n Int)) (=> (and (>= n 0) (R xa xb xp xk 0 n 1 0)) (R xa xb xp xk 0 (+ n 1) 1 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
