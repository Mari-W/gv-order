; Example 2.11 read by a priority system (PGV), PDF p.10 and Section C p.33.
; FACTS DERIVED BY ME, NOT PRINTED IN THE PAPER AS FACTS.  The paper says in
; words: a priority system gives c and c' one priority and d and d' another, the
; left branch asks the first below the second and the right branch the converse,
; and PGV rejects the program.  Section 6 (p.20) reads a priority assignment as
; hatted facts, mapping x and dual(x) to one point.  I apply that collapse to the
; union of the four facts above, so every point gets p = 0:
;   iota3+ < iota1, iota3+ < iota2, iota1 < iota2, iota2 < iota1
; Facts as printed (table on p.10, "owes" column):
;   both : iota3+ < dual(iota1), iota3+ < dual(iota2)
;   left : iota1 < dual(iota2)
;   right: iota2 < dual(iota1)
; Mapping: a = 1,2,3 for iota1, iota2, iota3 (b = 0).
; Expected: unsat (PGV rejects).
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
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (= p 0) (>= k 0)) (R 1 b p k 1 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (= p 0) (>= k 0)) (R xa xb xp xk 1 b p k)) (R xa xb xp xk 1 b p (+ k 1)))))
; program order on name 2, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (= p 0) (>= k 0)) (R 2 b p k 2 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (= p 0) (>= k 0)) (R xa xb xp xk 2 b p k)) (R xa xb xp xk 2 b p (+ k 1)))))
; program order on name 3, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (= b 0) (= p 0) (>= k 0)) (R 3 b p k 3 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (= b 0) (= p 0) (>= k 0)) (R xa xb xp xk 3 b p k)) (R xa xb xp xk 3 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; both, collapsed: iota3+ < iota1
(assert (R 3 0 0 1 1 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 3 0 0 1)) (R xa xb xp xk 1 0 0 0))))
; both, collapsed: iota3+ < iota2
(assert (R 3 0 0 1 2 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 3 0 0 1)) (R xa xb xp xk 2 0 0 0))))
; left, collapsed: iota1 < iota2
(assert (R 1 0 0 0 2 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 1 0 0 0)) (R xa xb xp xk 2 0 0 0))))
; right, collapsed: iota2 < iota1
(assert (R 2 0 0 0 1 0 0 0))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int)) (=> (and true (R xa xb xp xk 2 0 0 0)) (R xa xb xp xk 1 0 0 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
