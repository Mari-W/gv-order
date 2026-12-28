From GV.definitions Require Import _2_Subst.
From GV.theorems Require _2_Subst.

Module Subst <: GV.theorems._2_Subst.Subst.

(* ===== Extensionality ===== *)

Lemma up_ren_ext n m (ξ ξ' : fin n → fin m) :
  (∀ i, ξ i = ξ' i) → ∀ i, up_ren ξ i = up_ren ξ' i.
Proof. intros H i. inv_fin i; simpl; [done|]. intros j. by rewrite H. Qed.

Lemma rename_ext n (e : expr n) m (ξ ξ' : fin n → fin m) :
  (∀ i, ξ i = ξ' i) → rename e ξ = rename e ξ'.
Proof.
  induction e in m, ξ, ξ' |- *; intros H; simpl; f_equal;
    eauto using up_ren_ext.
Qed.

Lemma up_ext n m (σ σ' : fin n → expr m) :
  (∀ i, σ i = σ' i) → ∀ i, up σ i = up σ' i.
Proof. intros H i. inv_fin i; simpl; [done|]. intros j. by rewrite H. Qed.

Lemma subst_ext n (e : expr n) m (σ σ' : fin n → expr m) :
  (∀ i, σ i = σ' i) → subst e σ = subst e σ'.
Proof.
  induction e in m, σ, σ' |- *; intros H; simpl; f_equal;
    eauto using up_ext.
Qed.

(* ===== Renaming and substitution commute ===== *)

Lemma rename_rename n (e : expr n) m k (ξ : fin n → fin m) (ζ : fin m → fin k) :
  rename (rename e ξ) ζ = rename e (λ i, ζ (ξ i)).
Proof.
  induction e in m, k, ξ, ζ |- *; simpl; f_equal; auto;
    (etrans; [apply IHe || apply IHe1 || apply IHe2 || apply IHe3|]);
    apply rename_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i); done.
Qed.

Lemma subst_rename n (e : expr n) m k (ξ : fin n → fin m) (τ : fin m → expr k) :
  subst (rename e ξ) τ = subst e (λ i, τ (ξ i)).
Proof.
  induction e in m, k, ξ, τ |- *; simpl; f_equal; auto;
    (etrans; [apply IHe || apply IHe1 || apply IHe2 || apply IHe3|]);
    apply subst_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i); done.
Qed.

Lemma rename_subst' n (e : expr n) m k (σ : fin n → expr m) (ζ : fin m → fin k) :
  rename (subst e σ) ζ = subst e (λ i, rename (σ i) ζ).
Proof.
  induction e in m, k, σ, ζ |- *; simpl; f_equal; auto;
    (etrans; [apply IHe || apply IHe1 || apply IHe2 || apply IHe3|]);
    apply subst_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i);
    rewrite !rename_rename; apply rename_ext; done.
Qed.

(* ===== The theorems ===== *)

Lemma subst_var n (e : expr n) : subst e Var = e.
Proof.
  induction e; simpl; f_equal; auto;
    (etrans; [|apply IHe || apply IHe1 || apply IHe2 || apply IHe3]);
    apply subst_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i); done.
Qed.

Lemma subst_subst n m k (e : expr n) (σ : fin n → expr m) (τ : fin m → expr k) :
  subst (subst e σ) τ = subst e (λ i, subst (σ i) τ).
Proof.
  induction e in m, k, σ, τ |- *; simpl; f_equal; auto;
    (etrans; [apply IHe || apply IHe1 || apply IHe2 || apply IHe3|]);
    apply subst_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i);
    rewrite ?subst_rename, ?rename_subst'; apply subst_ext; intros j; simpl;
    rewrite ?subst_rename; done.
Qed.

Lemma rename_subst n m (e : expr n) (ξ : fin n → fin m) :
  rename e ξ = subst e (λ i, Var (ξ i)).
Proof.
  induction e in m, ξ |- *; simpl; f_equal; auto;
    (etrans; [apply IHe || apply IHe1 || apply IHe2 || apply IHe3|]);
    apply subst_ext; intros i; repeat (inv_fin i; simpl; [done|]; intros i); done.
Qed.

End Subst.
