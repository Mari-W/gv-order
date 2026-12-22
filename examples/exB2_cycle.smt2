; Example B.2 (A cyclic topology), PDF p.29; facts from Section C, PDF p.33.
; ONE FACT DERIVED BY ME, NOT PRINTED IN THE PAPER FOR B.2 (iota1 < dual(iota2)).
; p.33 prints the spawned thread's fact for B.2: dual(iota1) < iota2.
; The main thread's fact iota1 < dual(iota2) is printed on p.33 for Example B.3,
; whose main thread is the same (B.3 reverses the closes of ONE thread of B.2,
; p.30).  Carrying that fact over to B.2 is MY READING; p.33 only says
; "owes dual(iota1) < iota2 instead".
; Facts: iota1 < dual(iota2), dual(iota1) < iota2
; Mapping: a = 1 iota1 (channel c), a = 2 iota2 (channel d).
; Expected: sat (p.33: "the facts stay acyclic").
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
; main: iota1 < dual(iota2)  (printed for B.3)
(assert (R 1 0 0 0 2 0 1 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 0 0)) (R xa xb xp xk 2 0 1 0))))
; spawned: dual(iota1) < iota2
(assert (R 1 0 1 0 2 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 1 0)) (R xa xb xp xk 2 0 0 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
