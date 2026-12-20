(** * Autosubst trial: the term slice

    The hand-written counterparts are in lang/Syntax.v (rename, subst,
    up, upren and their lemmas), static/Weakening.v ([typed_rename], the
    E-Rec case), relation/Relation.v ([thunk_app]) and relation/MSem.v
    ([msemL_rec], the [Vm_box_eq] goal). Each lemma below names the one
    it replaces. *)

From GV.trial.autosubst Require Import core unscoped expr_gen.
From GV Require lang.Syntax.
From Stdlib Require Import List.
Import ListNotations UnscopedNotations.
Local Open Scope subst_scope.

(** β-substitution. [subst1] is taken by Autosubst's class method, so
    the β forms are [beta1] and [beta2]. *)
Definition beta1 (v e : expr) : expr := e[v..].
Definition beta2 (u v e : expr) : expr := e[v .: (u .: EVar)].

(** ** The lemmas of Syntax.v that become one-liners *)

(** Syntax.v [subst_ids]. *)
Lemma subst_ids e : e[EVar] = e.
Proof. asimpl. reflexivity. Qed.

(** Syntax.v [rename_rename]. *)
Lemma rename_rename e r r' : (e⟨r'⟩)⟨r⟩ = e⟨funcomp r r'⟩.
Proof. now asimpl. Qed.

(** Syntax.v [subst_rename], [rename_subst], [subst_subst]. *)
Lemma subst_rename e σ r : (e⟨r⟩)[σ] = e[funcomp σ r].
Proof. now asimpl. Qed.
Lemma rename_subst e r σ : (e[σ])⟨r⟩ = e[funcomp (ren_expr r) σ].
Proof. now asimpl. Qed.
Lemma subst_subst e σ τ : (e[τ])[σ] = e[funcomp (subst_expr σ) τ].
Proof. now asimpl. Qed.

(** Syntax.v [subst1_subst], [subst2_subst]: β after substitution under
    one or two binders. The hand-written proofs take 4 and 6 lines. *)
Lemma subst1_subst w γ e : beta1 w (e[up_expr_expr γ]) = e[w .: γ].
Proof. unfold beta1. now asimpl. Qed.

Lemma subst2_subst u w γ e :
  beta2 u w (e[up_expr_expr (up_expr_expr γ)]) = e[w .: (u .: γ)].
Proof. unfold beta2. now asimpl. Qed.

(** Relation.v [thunk_app]. *)
Lemma thunk_app w e : beta1 w ((beta1 (EBox e) e)⟨shift⟩) = beta1 (EBox e) e.
Proof. unfold beta1. now asimpl. Qed.

(** MSem.v [msemL_rec], line 1224: the goal handed to [Vm_box_eq]. The
    hand-written proof rewrites with [subst1_subst] twice and
    [subst_rename] and closes with [subst_ext]. *)
Lemma box_unroll γ e :
  let b2 := e[up_expr_expr γ] in
  let b1 := (e⟨shift⟩)[up_expr_expr (EBox b2 .: γ)] in
  beta1 (EBox b1) b1 = beta1 (EBox b2) b2.
Proof.
  (* [asimpl] alone stops at γ >> subst_expr (↑ >> var) on one side and
     γ >> ren_expr ↑ on the other: it does not identify a renaming with
     the substitution it induces. [substify] turns renamings into
     substitutions, then [asimpl] closes the goal. *)
  cbn zeta. unfold beta1. asimpl. substify. asimpl. reflexivity.
Qed.

(** ** let as a derived form (Syntax.v [ELet]) *)
Definition ELet (e1 e2 : expr) : expr := LetP (Pair e1 EUnit) (LetU (EVar 0) (e2⟨shift⟩)).

Lemma ELet_subst σ e1 e2 : (ELet e1 e2)[σ] = ELet (e1[σ]) (e2[up_expr_expr σ]).
Proof. unfold ELet. cbn. f_equal. f_equal. now asimpl. Qed.

(** ** Closing instances (R2.3)

    A thread is e[os]: the source e over variables, closed by the ends
    os. [ends_subst] is the closing substitution of the no-Θ experiment,
    variables past |os| move down. *)
Fixpoint ends_subst (os : list cend) : nat -> expr :=
  match os with
  | [] => EVar
  | o :: os => Chan o .: ends_subst os
  end.

(** Under a binder the closing substitution of os is up of it, so the
    closing instance commutes with the binders of the source. *)
Lemma ends_subst_lam os e : (Lam e)[ends_subst os] = Lam (e[up_expr_expr (ends_subst os)]).
Proof. reflexivity. Qed.

(** Closing by o :: os is closing by os after instantiating variable 0
    with o, the form a P-Term inversion works with. *)
Lemma ends_subst_cons o os e :
  e[ends_subst (o :: os)] = (e[up_expr_expr (ends_subst os)])[(Chan o)..].
Proof. cbn [ends_subst]. now asimpl. Qed.

(** Functions that are not substitutions, like the ends of a term, still
    need their own induction. Autosubst generates nothing for them. *)
Fixpoint fends (e : expr) : list cend :=
  match e with
  | EVar _ | EUnit | ENew => []
  | Chan o => [o]
  | Lam e | Inj _ e | EBox e | Op _ e => fends e
  | App e1 e2 | Pair e1 e2 | LetU e1 e2 | LetP e1 e2 => fends e1 ++ fends e2
  | Case e e1 e2 => fends e ++ fends e1 ++ fends e2
  end.

Lemma fends_ren e : forall r, fends (e⟨r⟩) = fends e.
Proof. induction e; intros r; cbn; rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; reflexivity. Qed.

(** ** A typing slice: renaming and substitution

    Simple types and unrestricted contexts [nat -> ty0], enough to replay
    the binder cases of [typed_rename] (Weakening.v): Lam, LetP, Case,
    and E-Rec, whose premise is stated at EBox (rename S e). *)
Inductive ty0 := TUnit0 | TArr0 (T U : ty0) | TProd0 (T U : ty0) | TSum0 (T U : ty0).

Inductive typed (Γ : nat -> ty0) : expr -> ty0 -> Prop :=
  | t_var x : typed Γ (EVar x) (Γ x)
  | t_unit : typed Γ EUnit TUnit0
  | t_lam e T U : typed (T .: Γ) e U -> typed Γ (Lam e) (TArr0 T U)
  | t_app e1 e2 T U : typed Γ e1 (TArr0 T U) -> typed Γ e2 T -> typed Γ (App e1 e2) U
  | t_pair e1 e2 T U : typed Γ e1 T -> typed Γ e2 U -> typed Γ (Pair e1 e2) (TProd0 T U)
  | t_letu e1 e2 T : typed Γ e1 TUnit0 -> typed Γ e2 T -> typed Γ (LetU e1 e2) T
  | t_letp e1 e2 T U V :
      typed Γ e1 (TProd0 T U) -> typed (U .: (T .: Γ)) e2 V -> typed Γ (LetP e1 e2) V
  | t_inj (b : bool) e T U : typed Γ e (if b then U else T) -> typed Γ (Inj b e) (TSum0 T U)
  | t_case e e1 e2 T U V :
      typed Γ e (TSum0 T U) -> typed (T .: Γ) e1 V -> typed (U .: Γ) e2 V ->
      typed Γ (Case e e1 e2) V
  | t_box e T : typed (T .: Γ) e T -> typed Γ (EBox e) T
  (** E-Rec: the premise reads the box at one more variable. *)
  | t_rec e T : typed (T .: Γ) (EBox (e⟨shift⟩)) T -> typed Γ (EBox e) T.

(** Weakening.v [typed_rename]. The E-Rec case there takes six lines of
    [rename_rename] and [rename_ext]; here [asimpl] closes it. *)
Lemma typed_rename Γ e T : typed Γ e T ->
  forall Δ r, (forall x, Δ (r x) = Γ x) -> typed Δ (e⟨r⟩) T.
Proof.
  induction 1; intros Δ r Hr; cbn.
  - rewrite <-Hr. constructor.
  - constructor.
  - constructor. apply IHtyped. intros [|x]; cbn; [reflexivity|apply Hr].
  - econstructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - econstructor; [eauto|]. apply IHtyped2. intros [|[|x]]; cbn; [reflexivity..|apply Hr].
  - constructor. eauto.
  - econstructor; [eauto| |].
    + apply IHtyped2. intros [|x]; cbn; [reflexivity|apply Hr].
    + apply IHtyped3. intros [|x]; cbn; [reflexivity|apply Hr].
  - constructor. apply IHtyped. intros [|x]; cbn; [reflexivity|apply Hr].
  - apply t_rec. specialize (IHtyped (T .: Δ) (upRen_expr_expr r)).
    revert IHtyped. asimpl. intros IH. apply IH.
    intros [|x]; cbn; [reflexivity|apply Hr].
Qed.

Corollary typed_weaken_head Γ e T U : typed Γ e T -> typed (U .: Γ) (e⟨shift⟩) T.
Proof. intros H. eapply typed_rename; [exact H|]. reflexivity. Qed.

Local Ltac by_up := let x := fresh "x" in
  intros x; match goal with H : forall Γ Δ σ U, _ -> _ |- _ => apply H; assumption end.

(** The substitution lemma, which the hand-written development never
    states (its fundamental theorem works over closing substitutions
    semantically). *)
Lemma typed_subst Γ e T : typed Γ e T ->
  forall Δ σ, (forall x, typed Δ (σ x) (Γ x)) -> typed Δ (e[σ]) T.
Proof.
  assert (Hup : forall Γ Δ σ U, (forall x, typed Δ (σ x) (Γ x)) ->
            forall x, typed (U .: Δ) (up_expr_expr σ x) ((U .: Γ) x)).
  { intros Γ' Δ σ U H [|x]; cbn; [constructor|].
    unfold funcomp. apply typed_weaken_head, H. }
  induction 1; intros Δ σ Hσ; cbn.
  - apply Hσ.
  - constructor.
  - constructor. apply IHtyped. by_up.
  - econstructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - econstructor; [eauto|]. apply IHtyped2. intros x. apply Hup. intros y. apply Hup, Hσ.
  - constructor. eauto.
  - econstructor; [eauto| |]; [apply IHtyped2|apply IHtyped3]; by_up.
  - constructor. apply IHtyped. by_up.
  - apply t_rec. specialize (IHtyped (T .: Δ) (up_expr_expr σ) ltac:(by_up)).
    revert IHtyped. asimpl. auto.
Qed.
