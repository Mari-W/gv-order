; Theorem B.10 (One round is not enough), PDF p.32.
; Facts as printed: C1 = { iota < dual(iota'), iota' < dual(iota)+ }.
; The recursive call asks iota+ < dual(iota')+.
; QUERY IS DERIVABILITY, NOT A CYCLE.  The least model of the clauses is the
; closure of program order and C.  The query (R u v) => false is sat iff the fact
; u < v is NOT derivable, unsat iff it is derivable.  Points are variables, so a
; well-formed world adds no fact between them (Def. 3.1: only program order holds
; outside the support).
; Mapping: a = 0 iota, a = 1 iota'.
; Expected: sat (C1 does not derive iota+ < dual(iota')+).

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

; ---- query ------------------------------------------------------------
(assert (=> (R 0 0 0 1 1 0 1 1) false))

(check-sat)
(get-model)
