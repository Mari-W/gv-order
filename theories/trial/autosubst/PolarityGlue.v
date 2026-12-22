(** * Autosubst trial: the polarity flag (R6.3)

    [types_p.sig]: the session variable α^p carries a polarity p, and
    duality flips p. Autosubst allows one variable constructor per sort,
    taking only an index, so the flag is the low bit of the index:
    α^+ is [SVar (2a)], α^- is [SVar (2a+1)], and every session binder
    binds the pair. A substitution is [paired] when its odd entries are
    the duals of its even ones; these are the only substitutions the
    development uses, and they are closed under composition, under the
    generated [up], and contain the identity and the instances of µ and
    ∀α. Everything else is the generated σ-calculus. *)

From GV.trial.autosubst Require Import core unscoped types_p_gen.
Import UnscopedNotations.
Local Open Scope subst_scope.

(** ** The flag *)

Fixpoint flipv (n : nat) : nat :=
  match n with 0 => 1 | 1 => 0 | S (S k) => S (S (flipv k)) end.

Definition pv (p : bool) (a : nat) : nat := if p then S (a + a) else a + a.
Definition SVarP (p : bool) (a : nat) : sty := SVar (pv p a).

Lemma flipv_flipv n : flipv (flipv n) = n.
Proof. revert n; fix IH 1; intros [|[|n]]; cbn; auto. Qed.

Lemma flipv_pv p a : flipv (pv p a) = pv (negb p) a.
Proof.
  unfold pv; induction a; destruct p; cbn in *; auto;
    rewrite <- !plus_n_Sm; cbn; now rewrite IHa.
Qed.

(** ** Duality flips every free flag. Below µ the bound pair is swapped
    back by [swap01], so it keeps its polarity at session positions and
    flips inside payloads (Gay, Thiemann and Vasconcelos; Types.v [dual]
    with [sflip 0]). *)

Definition swap01 : nat -> sty := SVar 1 .: (SVar 0 .: (shift >> (shift >> SVar))).

Fixpoint dual (s : sty) : sty :=
  match s with
  | SRcv m T => SSnd m T
  | SSnd m T => SRcv m T
  | SEnd => SEnd
  | SMu s' => SMu (subst_sty swap01 (dual s'))
  | SVar n => SVar (flipv n)
  | SSkip => SSkip
  | SSeq s1 s2 => SSeq (dual s1) (dual s2)
  | SPlus s1 s2 => SWith (dual s1) (dual s2)
  | SWith s1 s2 => SPlus (dual s1) (dual s2)
  end.

Lemma dual_var p a : dual (SVarP p a) = SVarP (negb p) a.
Proof. cbn. now rewrite flipv_pv. Qed.

Definition paired (σ : nat -> sty) : Prop := forall n, σ (flipv n) = dual (σ n).
Definition pairedR (ξ : nat -> nat) : Prop := forall n, ξ (flipv n) = flipv (ξ n).

Ltac unf := unfold upRen_sty_sty, up_sty_sty, up_ren, swap01, scons, funcomp, shift.

Lemma pairedR_up ξ : pairedR ξ -> pairedR (upRen_sty_sty (upRen_sty_sty ξ)).
Proof. intros H [|[|n]]; unf; cbn; try rewrite H; auto. Qed.

Lemma dual_ren s : forall ξ, pairedR ξ -> dual (ren_sty ξ s) = ren_sty ξ (dual s).
Proof.
  induction s; intros ξ H; cbn; f_equal; auto.
  rewrite IHs by now apply pairedR_up.
  rewrite renSubst_sty, substRen_sty. apply ext_sty. now intros [|[|n]].
Qed.

Lemma paired_up σ : paired σ -> paired (up_sty_sty (up_sty_sty σ)).
Proof.
  intros H [|[|n]]; unf; cbn; auto. rewrite H.
  rewrite !renRen_sty, dual_ren; auto. intros k; reflexivity.
Qed.

(** Duality commutes with every paired substitution. *)
Lemma dual_subst s : forall σ, paired σ -> dual (subst_sty σ s) = subst_sty σ (dual s).
Proof.
  induction s; intros σ H; cbn; f_equal; auto.
  rewrite IHs by now apply paired_up.
  rewrite !substSubst_sty. apply ext_sty. intros [|[|n]]; unf; cbn; auto.
  rewrite !renRen_sty, renSubst_sty, (rinstInst'_sty (funcomp S S)).
  apply ext_sty; reflexivity.
Qed.

Lemma paired_swap01 : paired swap01.
Proof. intros [|[|n]]; reflexivity. Qed.

Lemma dual_dual s : dual (dual s) = s.
Proof.
  induction s; cbn; f_equal; auto using flipv_flipv.
  rewrite dual_subst by apply paired_swap01. rewrite IHs, substSubst_sty.
  rewrite <- (idSubst_sty SVar (fun _ => eq_refl) s) at 2.
  apply ext_sty. now intros [|[|n]].
Qed.

(** ** Paired substitutions *)

Lemma paired_ids : paired SVar.
Proof. intros n; reflexivity. Qed.

Lemma paired_comp σ τ : paired σ -> paired τ -> paired (σ >> subst_sty τ).
Proof. intros Hs Ht n. unfold funcomp. now rewrite Hs, dual_subst. Qed.

(** Instantiating one binder (µ or one step of ∀α) with S. *)
Definition inst1 (S : sty) : nat -> sty := S .: (dual S .: SVar).

Lemma paired_inst1 S : paired (inst1 S).
Proof. intros [|[|n]]; cbn; auto. now rewrite dual_dual. Qed.

(** A polarity-free σ (index a ↦ S) as a paired substitution: the
    occurrence α^p of a becomes σ a or its dual, as the decision asks. *)
Fixpoint lift (σ : nat -> sty) (n : nat) : sty :=
  match n with
  | 0 => σ 0
  | 1 => dual (σ 0)
  | S (S k) => lift (shift >> σ) k
  end.

Lemma paired_lift σ : paired (lift σ).
Proof.
  intros n; revert n σ; fix IH 1; intros [|[|n]] σ; cbn.
  1, 2: now rewrite ?dual_dual.
  apply IH.
Qed.

Lemma lift_var σ p a :
  subst_sty (lift σ) (SVarP p a) = if p then dual (σ a) else σ a.
Proof.
  unfold SVarP, pv; cbn. revert σ; induction a; intros σ; destruct p; cbn; auto;
    rewrite <- plus_n_Sm; cbn; apply IHa.
Qed.

(** ** Contractive.v:24-156 and duality *)

Definition unroll (s : sty) : sty := subst_sty (inst1 (SMu s)) s.

Lemma sinst_unroll σ b : paired σ ->
  subst_sty σ (unroll b) = unroll (subst_sty (up_sty_sty (up_sty_sty σ)) b).
Proof.
  intros H. unfold unroll, inst1. asimpl.
  change (SMu (subst_sty (up_sty_sty (up_sty_sty σ)) b)) with (subst_sty σ (SMu b)).
  rewrite <- dual_subst by exact H. now asimpl.
Qed.

Lemma sinst_sinst σ τ s : subst_sty τ (subst_sty σ s) = subst_sty (σ >> subst_sty τ) s.
Proof. now asimpl. Qed.
Lemma sinst_sren r σ s : subst_sty σ (ren_sty r s) = subst_sty (r >> σ) s.
Proof. now asimpl. Qed.
Lemma sren_sinst r σ s : ren_sty r (subst_sty σ s) = subst_sty (σ >> ren_sty r) s.
Proof. now asimpl. Qed.
Lemma sinst_ids s : subst_sty SVar s = s.
Proof. now asimpl. Qed.

(** One-step ∀α instantiated at S, under a further paired substitution. *)
Lemma tinst_subst S σ T : paired σ ->
  subst_ty (inst1 (subst_sty σ S)) (subst_ty (up_sty_sty (up_sty_sty σ)) T) =
  subst_ty σ (subst_ty (inst1 S) T).
Proof.
  intros H. unfold inst1. asimpl.
  rewrite <- dual_subst by exact H. now asimpl.
Qed.

(** Duality of an instance, the form used by the session rules. *)
Lemma dual_inst S s : dual (subst_sty (inst1 S) s) = subst_sty (inst1 S) (dual s).
Proof. apply dual_subst, paired_inst1. Qed.

(** µα. !1.α: unrolling, and duality keeps the bound α positive. *)
Example unroll_flag :
  unroll (SSeq (SSnd 0 TUnit) (SVarP false 0)) =
  SSeq (SSnd 0 TUnit) (SMu (SSeq (SSnd 0 TUnit) (SVarP false 0))).
Proof. reflexivity. Qed.

Example dual_flag :
  dual (SMu (SSeq (SSnd 0 TUnit) (SVarP false 0))) =
  SMu (SSeq (SRcv 0 TUnit) (SVarP false 0)).
Proof. reflexivity. Qed.
