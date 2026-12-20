(** * Autosubst trial: hybrid types (points external)

    Session substitution generated, points left to the hand-written
    [pinst_ty]. The lemmas below are the ones Contractive.v lines 24-156
    prove by hand for [sren] and [sinst]. *)

From GV.trial.autosubst Require Import core unscoped types_h_gen.
Import UnscopedNotations.
Local Open Scope subst_scope.

Definition unroll (s : sty) : sty := subst_sty (SMu s .: SVar) s.

(** Contractive.v [sinst_unroll] (5 lines there, after 130 lines of
    composition lemmas). *)
Lemma sinst_unroll σ b :
  subst_sty σ (unroll b) = unroll (subst_sty (up_sty_sty σ) b).
Proof. unfold unroll. now asimpl. Qed.

(** Contractive.v [sinst_sinst], [sinst_sren], [sren_sinst], [sinst_ids]. *)
Lemma sinst_sinst σ τ s : subst_sty τ (subst_sty σ s) = subst_sty (funcomp (subst_sty τ) σ) s.
Proof. now asimpl. Qed.
Lemma sinst_sren r σ s : subst_sty σ (ren_sty r s) = subst_sty (funcomp σ r) s.
Proof. now asimpl. Qed.
Lemma sren_sinst r σ s : ren_sty r (subst_sty σ s) = subst_sty (funcomp (ren_sty r) σ) s.
Proof. now asimpl. Qed.
Lemma sinst_ids s : subst_sty SVar s = s.
Proof. now asimpl. Qed.

(** One-variable ∀α instantiated at S, under a further binder. *)
Lemma tinst_subst S σ T :
  subst_ty (subst_sty σ S .: SVar) (subst_ty (up_sty_sty σ) T) =
  subst_ty σ (subst_ty (S .: SVar) T).
Proof. now asimpl. Qed.
