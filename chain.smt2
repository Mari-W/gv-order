; Example 4.1 (the received chain) as constrained Horn clauses.
;
; A point is a pair (n, p). n is the depth, the number of kappa fields.
;   p = 0   iota.kappa^n            receive of the receiving end
;   p = 1   (iota.kappa^n)+         close of the receiving end
;   p = 2   dual(iota.kappa^n)      send of the sending end
;   p = 3   dual(iota.kappa^n)+     close of the sending end
;
; R(n, p, m, q) reads "point (n,p) is strictly below point (m,q)".
; The clauses make R contain the transitive closure of program order and C.
; The query forbids R(x, p, x, p). A model of R is an acyclicity witness.

(set-logic HORN)
(declare-fun R (Int Int Int Int) Bool)

; ---- edges, base case -------------------------------------------------
; program order, x < x+
(assert (forall ((n Int)) (=> (>= n 0) (R n 0 n 1))))
(assert (forall ((n Int)) (=> (>= n 0) (R n 2 n 3))))
; fact 1 of C, (iota.kappa^n)+ < dual(iota.kappa^(n+1))
(assert (forall ((n Int)) (=> (>= n 0) (R n 1 (+ n 1) 2))))
; fact 2 of C, dual(iota.kappa^n)+ < iota.kappa^(n+1)
(assert (forall ((n Int)) (=> (>= n 0) (R n 3 (+ n 1) 0))))
; fact 3 of C, dual(iota.kappa^n) < dual(iota.kappa^(n+1))
(assert (forall ((n Int)) (=> (>= n 0) (R n 2 (+ n 1) 2))))

; ---- edges, step case (left-linear transitive closure) ----------------
(assert (forall ((x Int) (p Int) (n Int)) (=> (R x p n 0) (R x p n 1))))
(assert (forall ((x Int) (p Int) (n Int)) (=> (R x p n 2) (R x p n 3))))
(assert (forall ((x Int) (p Int) (n Int)) (=> (R x p n 1) (R x p (+ n 1) 2))))
(assert (forall ((x Int) (p Int) (n Int)) (=> (R x p n 3) (R x p (+ n 1) 0))))
(assert (forall ((x Int) (p Int) (n Int)) (=> (R x p n 2) (R x p (+ n 1) 2))))

; ---- query: no point is below itself ----------------------------------
(assert (forall ((x Int) (p Int)) (=> (R x p x p) false)))

(check-sat)
(get-model)

; Expected: sat. One model is
;   R(n, p, m, q)  :=  2n + off(p) < 2m + off(q),  off(0)=off(2)=0, off(1)=off(3)=1
; which is the rank 2*depth + offset of the paper.
;
; To see a rejection, add a fact that closes a cycle, for instance
;   dual(iota.kappa^(n+1)) < (iota.kappa^n)+
; as the two clauses
;   (assert (forall ((n Int)) (=> (>= n 0) (R (+ n 1) 2 n 1))))
;   (assert (forall ((x Int) (p Int) (n Int)) (=> (R x p (+ n 1) 2) (R x p n 1))))
; Expected then: unsat.
