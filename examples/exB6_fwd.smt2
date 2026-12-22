; Example B.6 (The forwarder), PDF p.31.
; Facts as printed (k in N), with y_k = iota^+k.kappa and z_k = iota'^+k.kappa:
;   C_f = { iota^+k < iota'^+k, iota^+k < dual(iota')^+k }
;       u { iota'^+k < dual(iota)^+(k+1), iota'^+k < dual(z_k) }
;       u { y_k < z_k, dual(z_k) < dual(y_k) }
; Mapping: a = 0 iota, a = 1 iota' (b = 0); a = 2 y_k, a = 3 z_k with b = k.
;   SECOND INDEX: b carries the round k of the field names y_k, z_k.
;   Fig. 4: dual(iota^+k).kappa = iota^+k.kappa, so y_k has one name.
; Expected: sat (paper: fw types and is deadlock free; "the two directions form no cycle").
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
; program order on name 2, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 2 b p k 2 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 2 b p k)) (R xa xb xp xk 2 b p (+ k 1)))))
; program order on name 3, x < x+
(assert (forall ((b Int) (p Int) (k Int)) (=> (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R 3 b p k 3 b p (+ k 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (b Int) (p Int) (k Int)) (=> (and (and (>= b 0) (or (= p 0) (= p 1)) (>= k 0)) (R xa xb xp xk 3 b p k)) (R xa xb xp xk 3 b p (+ k 1)))))

; ---- facts of the constraint, base and step clause ------------------
; iota^+k < iota'^+k
(assert (forall ((kk Int)) (=> (>= kk 0) (R 0 0 0 kk 1 0 0 kk))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 0 0 0 kk)) (R xa xb xp xk 1 0 0 kk))))
; iota^+k < dual(iota')^+k
(assert (forall ((kk Int)) (=> (>= kk 0) (R 0 0 0 kk 1 0 1 kk))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 0 0 0 kk)) (R xa xb xp xk 1 0 1 kk))))
; iota'^+k < dual(iota)^+(k+1)
(assert (forall ((kk Int)) (=> (>= kk 0) (R 1 0 0 kk 0 0 1 (+ kk 1)))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 1 0 0 kk)) (R xa xb xp xk 0 0 1 (+ kk 1)))))
; iota'^+k < dual(z_k)
(assert (forall ((kk Int)) (=> (>= kk 0) (R 1 0 0 kk 3 kk 1 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 1 0 0 kk)) (R xa xb xp xk 3 kk 1 0))))
; y_k < z_k
(assert (forall ((kk Int)) (=> (>= kk 0) (R 2 kk 0 0 3 kk 0 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 2 kk 0 0)) (R xa xb xp xk 3 kk 0 0))))
; dual(z_k) < dual(y_k)
(assert (forall ((kk Int)) (=> (>= kk 0) (R 3 kk 1 0 2 kk 1 0))))
(assert (forall ((xa Int) (xb Int) (xp Int) (xk Int) (kk Int)) (=> (and (>= kk 0) (R xa xb xp xk 3 kk 1 0)) (R xa xb xp xk 2 kk 1 0))))

; ---- query ------------------------------------------------------------
(assert (forall ((a Int) (b Int) (p Int) (k Int)) (=> (R a b p k a b p k) false)))

(check-sat)
(get-model)
