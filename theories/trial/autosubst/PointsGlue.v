(** * Autosubst trial: points and types

    Autosubst generates substitution for a free syntax with one variable
    constructor per sort. The points of types/Points.v are not free
    syntax: they are normal forms (name, polarity, offset) of a small
    algebra with x‾‾ = x and x‾·κ = x·κ, and instantiating a variable
    applies the polarity and offset of the occurrence on top of the
    instance ([pt_inst]). This file connects the two: the generated
    [subst_pt] on the free syntax, read through the normal form [nf], is
    the hand-written [pt_inst]. *)

From GV.trial.autosubst Require Import core unscoped types_u_gen.
From GV Require types.Points.
Import UnscopedNotations.
Local Open Scope subst_scope.

Module P := GV.types.Points.

(** The normal form of a free point. *)
Fixpoint nf (x : pt) : P.point :=
  match x with
  | PVar a => P.pvar a
  | PConst a => P.MkPt (P.NConst a) true 0
  | PShift x => P.pt_shift 1 (nf x)
  | PDual x => P.pt_dual (nf x)
  | PField x κ => P.pt_field (nf x) κ
  end.

(** The one glue lemma: generated substitution commutes with the normal
    form, and becomes [pt_inst]. *)
Lemma nf_subst σ x : nf (subst_pt σ x) = P.pt_inst (funcomp nf σ) (nf x).
Proof.
  induction x as [a|a|x IH|x IH|x IH κ]; cbn [subst_pt nf].
  - symmetry. apply P.pt_inst_pvar_at.
  - unfold P.pt_inst. cbn. symmetry. apply P.pt_shift_0.
  - rewrite IH. symmetry. apply P.pt_inst_shift.
  - rewrite IH. symmetry. apply P.pt_inst_dual.
  - rewrite IH. symmetry. apply P.pt_inst_field.
Qed.

(** The free syntax distinguishes points the development identifies,
    so any statement that compares points (worlds, heads, the order)
    must go through [nf], and so must any comparison of types. *)
Lemma free_syntax_gap :
  PDual (PDual (PVar 0)) <> PVar 0 /\ nf (PDual (PDual (PVar 0))) = nf (PVar 0).
Proof.
  split; [discriminate|]. cbn. apply P.pt_dual_dual.
Qed.

Lemma free_syntax_gap_field κ :
  PField (PDual (PVar 0)) κ <> PField (PVar 0) κ /\
  nf (PField (PDual (PVar 0)) κ) = nf (PField (PVar 0) κ).
Proof. split; [discriminate|reflexivity]. Qed.

(** ** What the generated lemmas give for types

    Types.v [pinst_ty_comp] (24 lines with its helpers [ub_map_comp],
    [lb_map_comp], [bcs_inst_comp], [pup_comp]) is the generated
    [substSubst_ty] at the identity session substitution. *)
Lemma pinst_ty_comp T σ τ :
  subst_ty τ SVar (subst_ty σ SVar T) = subst_ty (funcomp (subst_pt τ) σ) SVar T.
Proof. now asimpl. Qed.

(** Types.v [pinst_ty_pvar]. *)
Lemma pinst_ty_pvar T : subst_ty PVar SVar T = T.
Proof. now asimpl. Qed.

(** Point and session substitution commute (Types.v needs [heads_sinst],
    [pinst_sty] being the identity, and the [sscoped] side condition
    for the corresponding fact). *)
Lemma pinst_sinst_comm T σ θ :
  subst_ty σ SVar (subst_ty PVar θ T) =
  subst_ty PVar (funcomp (subst_sty σ SVar) θ) (subst_ty σ SVar T).
Proof. now asimpl. Qed.

(** Unrolling µα.S: [unroll] of Types.v, with the generated session
    substitution. The dual variable α‾ is [SDual (SVar α)] here, so the
    substitution of S for α leaves [SDual S], where Types.v computes
    [dual S]. Unfolding has to push [SDual] inward, which [dual] did at
    substitution time. *)
Definition unroll (s : sty) : sty := subst_sty PVar (SMu s .: SVar) s.

Lemma unroll_dual_var : unroll (SDual (SVar 0)) = SDual (SMu (SDual (SVar 0))).
Proof. reflexivity. Qed.

(** Instantiating a one-variable point binder (unary [TAllP]) at x. *)
Definition inst1 (x : pt) (T : ty) : ty := subst_ty (x .: PVar) SVar T.

Lemma inst1_shift x T : inst1 x (ren_ty shift id T) = T.
Proof. unfold inst1. now asimpl. Qed.

Lemma inst1_subst x σ T :
  inst1 (subst_pt σ x) (subst_ty (up_pt_pt σ) SVar T) = subst_ty σ SVar (inst1 x T).
Proof. unfold inst1. now asimpl. Qed.
