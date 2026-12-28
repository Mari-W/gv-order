From GV.definitions Require Import _2_Subst.

Module Type Subst.

(* ===== Substitution ===== *)

Parameter subst_var : ∀ n (e : expr n), subst e Var = e.

Parameter subst_subst : ∀ n m k (e : expr n) (σ : fin n → expr m) (τ : fin m → expr k),
  subst (subst e σ) τ = subst e (λ i, subst (σ i) τ).

Parameter rename_subst : ∀ n m (e : expr n) (ξ : fin n → fin m),
  rename e ξ = subst e (λ i, Var (ξ i)).

End Subst.
