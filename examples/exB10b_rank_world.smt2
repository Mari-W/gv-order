; Theorem B.10, PDF p.32, the witness.  p.32: the rank 10(k+1) for iota^+k and
; 15+k for iota'^+k, at either polarity, satisfies C1 and program order and puts
; dual(iota')+ below iota+.  This file adds that reversed fact to C1.
; Facts: C1 = { iota < dual(iota'), iota' < dual(iota)+ } plus dual(iota')+ < iota+.
; Mapping: a = 0 iota, a = 1 iota'.
; Expected: sat.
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
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 0 b p k 0 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 0 b p k)) (R xa xb xp xk 0 b p (+ k 1)))))
; program order on name 1, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 1 b p k 1 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 1 b p k)) (R xa xb xp xk 1 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; iota < dual(iota')
(assert (R 0 0 0 0 1 0 1 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 0 0 0 0)) (R xa xb xp xk 1 0 1 0))))
; iota' < dual(iota)+
(assert (R 1 0 0 0 0 0 1 1))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 0 0)) (R xa xb xp xk 0 0 1 1))))
; reversed obligation dual(iota')+ < iota+ (from the rank sentence)
(assert (R 1 0 1 1 0 0 0 1))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 1 1)) (R xa xb xp xk 0 0 0 1))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
