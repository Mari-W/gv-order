(** * Inversion of the typing judgment (next run, stage 4)

    The rules E-Eqv, E-Pack and E-Open apply to every term, so a
    derivation of a term of a given form ends with the rule of that form
    under a stack of them. E-Eqv and E-Pack change only the type, and the
    lemmas below forget the type of the conclusion. E-Open changes the
    context: it instantiates the point variables by [pshift m], opens an
    existential entry of Δ and adds its constraint to Γ. [opened] records
    a sequence of such steps, and each lemma states the premises of the
    rule of its form in a context [opened] from the given one.

    - [inv_close], [inv_case], [inv_letu], [inv_letp], [inv_pair] and
      [inv_let] for E-Close, E-Case, E-LetU, E-LetP, E-Pair and the
      derived E-Let.
    - [ptyped_one] and [ptyped_two]: a typed process of one thread ends
      with P-Term, a typed process of two threads ends with P-Connect
      over one thread on each side. *)

From GV Require Export static.PointSubst.
From GV Require Import static.Exact.

(** ** Contexts reached by E-Open *)

Inductive opened (W : sworld) : tenv → hctx → lenv → sfuture → tenv → hctx → lenv → sfuture → Prop :=
  | op_refl Θ Γ Δ F : opened W Θ Γ Δ F Θ Γ Δ F
  | op_step Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T :
      Δ !! i = Some (Some T0) → ex_open T0 m C T → ¬ unlimited T →
      opened W (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
        (<[i := Some T]> (lenv_pinst (pshift m) Δ)) (sf_pinst (pshift m) F) Θ' Γ' Δ' F' →
      opened W Θ Γ Δ F Θ' Γ' Δ' F'.

(** Contexts reached by E-Open and by E-Gen, which opens no entry and
    adds its constraint. The rules of an abstraction read through them. *)
Definition is_all (T : ty) : Prop :=
  match T with TAllP _ _ | TAllS _ _ | TImp _ _ _ _ => True | _ => False end.
Definition nall_form (e : expr) : Prop :=
  match e with EUnit | Chan _ | Pair _ _ | Inj _ _ => True | _ => False end.

Inductive gopened (W : sworld) : tenv → hctx → lenv → sfuture → tenv → hctx → lenv → sfuture → Prop :=
  | gop_refl Θ Γ Δ F : gopened W Θ Γ Δ F Θ Γ Δ F
  | gop_open Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T :
      Δ !! i = Some (Some T0) → ex_open T0 m C T → ¬ unlimited T →
      gopened W (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
        (<[i := Some T]> (lenv_pinst (pshift m) Δ)) (sf_pinst (pshift m) F) Θ' Γ' Δ' F' →
      gopened W Θ Γ Δ F Θ' Γ' Δ' F'
  | gop_genp Θ Γ Δ F Θ' Γ' Δ' F' m C :
      gopened W (tenv_pinst (pshift m) Θ) (hc_open m C Γ) (lenv_pinst (pshift m) Δ)
        (sf_pinst (pshift m) F) Θ' Γ' Δ' F' →
      gopened W Θ Γ Δ F Θ' Γ' Δ' F'
  | gop_gen Θ Θh Γ Δ Δh F Θ' Γ' Δ' F' m C a :
      thage a Θ Θh → lage a Δ Δh →
      gopened W (tenv_pinst (pshift m) Θh) (hc_open m C Γ) (lenv_pinst (pshift m) Δh)
        (sf_pinst (pshift m) F) Θ' Γ' Δ' F' →
      gopened W Θ Γ Δ F Θ' Γ' Δ' F'.

(** E-Gen applies only to an abstraction. *)
Local Ltac gen_absurd :=
  match goal with H : Is_true (is_abs ?x), He : ?x = _ |- _ => rewrite He in H; exact (False_ind _ H) end.

(** ** Term forms *)

Section inversion.
  Context (W : sworld) (N : mode).

  Lemma inv_close Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (EClose e) T c →
    ∃ Θ' Γ' Δ' F' S0 x a mS c0, opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      unfoldS S0 = SEnd ∧ ub_below_s W Γ' (Some x) F' ∧
      typed W N Θ' Γ' Δ' F' e (TSess S0 x a mS) c0.
  Proof.
    remember (EClose e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as ->. eexists _, _, _, _, _, _, _, _, _. split_and!; [constructor|done..].
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (Θ' & Γ' & Δ' & F' & S0 & x & a & mS & c0 & Ho & Hrest).
      exists Θ', Γ', Δ', F', S0, x, a, mS, c0. split; [|done]. by eapply op_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_case Θ Γ Δ F e e1 e2 T c :
    typed W N Θ Γ Δ F (Case e e1 e2) T c →
    ∃ Θ' Γ' Δ' F' Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T2 T' c0 c1 c2,
      opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧
      typed W N Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e (TSum T1 T2) c0 ∧
      thage c0 Θ2 Θ2' ∧ lage c0 Δ2 Δ2' ∧
      typed W N Θ2' Γ' (Some T1 :: Δ2') F' e1 T' c1 ∧
      typed W N Θ2' Γ' (Some T2 :: Δ2') F' e2 T' c2.
  Proof.
    remember (Case e e1 e2) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as -> -> ->.
      do 16 eexists. split_and!; [constructor|done..].
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (Θ' & Γ' & Δ' & F' & Hrest).
      exists Θ', Γ', Δ', F'. destruct Hrest as (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & T' & c0
        & c1 & c2 & Ho & Hr).
      exists Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T1, T2, T', c0, c1, c2.
      split; [|done]. by eapply op_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_letu Θ Γ Δ F e1 e2 T c :
    typed W N Θ Γ Δ F (LetU e1 e2) T c →
    ∃ Θ' Γ' Δ' F' Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T' c1 c2,
      opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧
      typed W N Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 TUnit c1 ∧
      thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
      typed W N Θ2' Γ' Δ2' F' e2 T' c2.
  Proof.
    remember (LetU e1 e2) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as -> ->. do 13 eexists. split_and!; [constructor|done..].
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (Θ' & Γ' & Δ' & F' & Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T' & c1
        & c2 & Ho & Hr).
      exists Θ', Γ', Δ', F', Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T', c1, c2.
      split; [|done]. by eapply op_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_letp Θ Γ Δ F e1 e2 T c :
    typed W N Θ Γ Δ F (LetP e1 e2) T c →
    ∃ Θ' Γ' Δ' F' Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T2 T' c1 c2,
      opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧
      typed W N Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 (TProd T1 T2) c1 ∧
      thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
      typed W N Θ2' Γ' (Some T2 :: Some T1 :: Δ2') F' e2 T' c2.
  Proof.
    remember (LetP e1 e2) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as -> ->. do 15 eexists. split_and!; [constructor|done..].
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (Θ' & Γ' & Δ' & F' & Hrest).
      exists Θ', Γ', Δ', F'. destruct Hrest as (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & T' & c1
        & c2 & Ho & Hr).
      exists Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T1, T2, T', c1, c2.
      split; [|done]. by eapply op_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_pair Θ Γ Δ F e1 e2 T c :
    typed W N Θ Γ Δ F (Pair e1 e2) T c →
    ∃ Θ' Γ' Δ' F' Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T2 c1 c2,
      opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧
      typed W N Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 T1 c1 ∧
      thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
      typed W N Θ2' Γ' Δ2' (sf_unionb F' (heads T1) (hbot T1)) e2 T2 c2.
  Proof.
    remember (Pair e1 e2) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as -> ->. do 14 eexists. split_and!; [constructor|done..].
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (Θ' & Γ' & Δ' & F' & Hrest).
      exists Θ', Γ', Δ', F'. destruct Hrest as (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & c1
        & c2 & Ho & Hr).
      exists Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T1, T2, c1, c2.
      split; [|done]. by eapply op_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  (** E-Let is the derived form [ELet] of lang/Syntax.v: a pair with the
      unit, unpacked, and the unit eliminated. Its first operand is typed
      in a context opened twice from the given one. *)
  Lemma inv_let Θ Γ Δ F e1 e2 T c :
    typed W N Θ Γ Δ F (ELet e1 e2) T c →
    ∃ Θ' Γ' Δ' F' Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T2 T' c1 c2,
      opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧
      (∃ Θ'' Γ'' Δ'' F'' Θ3 Θ4 Θ4' Δ3 Δ4 Δ4' T3 T4 c3 c4,
         opened W Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2))
           Θ'' Γ'' Δ'' F'' ∧ tsplit Θ'' Θ3 Θ4 ∧ lenv_split Δ'' Δ3 Δ4 ∧
         typed W N Θ3 Γ'' Δ3 (sf_unionb F'' (tenv_heads Θ4 ∪ lenv_heads Δ4) (lenv_bot Δ4)) e1 T3 c3 ∧
         thage c3 Θ4 Θ4' ∧ lage c3 Δ4 Δ4' ∧
         typed W N Θ4' Γ'' Δ4' (sf_unionb F'' (heads T3) (hbot T3)) EUnit T4 c4) ∧
      thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
      typed W N Θ2' Γ' (Some T2 :: Some T1 :: Δ2') F' (LetU (Var 0) (rename S e2)) T' c2.
  Proof.
    unfold ELet. intros H. apply inv_letp in H as (Θ' & Γ' & Δ' & F' & Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2'
      & T1 & T2 & T' & c1 & c2 & Ho & Hs & Hl & H1 & Ha & Hla & H2).
    exists Θ', Γ', Δ', F', Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T1, T2, T', c1, c2.
    split_and!; try done. by apply inv_pair in H1.
  Qed.

  (** A unit, a channel, a pair and an injection never type at a ∀: no
      rule gives them one, E-Eqv keeps the head of a type and E-Gen
      applies only to an abstraction. *)
  Lemma typed_nall Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c → nall_form e → is_all T → False.
  Proof.
    induction 1; intros Hf Ha; simpl in *; try done.
    all: first
      [ inversion H0; subst; simpl in *; try done; by apply IHtyped
      | apply IHtyped; [done|];
        match goal with Hq : teq ?A ?B |- _ => destruct A, B; unfold teq in Hq; simpl in *; done end
      | apply IHtyped; [done|]; by destruct U
      | by apply IHtyped
      | destruct e; simpl in *; done ].
  Qed.

  (** A channel typed at an end type sits at the point of that type in Θ.
      E-Eqv keeps the point of a session type, E-Pack yields no session
      type, and E-Open shifts Θ and the type alike. *)
  Lemma inv_chan Θ Γ Δ F o T c :
    typed W N Θ Γ Δ F (Chan o) T c →
    ∀ S x a mS, T = TSess S x a mS → ∃ e, Θ !! o = Some e ∧ te_pt e = x.
  Proof.
    remember (Chan o) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as ->. intros S' x' a' m' HT. injection HT as -> -> -> ->.
      exists (TE S' x' a' m'). split; [by simplify_map_eq|done].
    - intros S' x' a' m' ->. destruct T; unfold teq in H0; simpl in H0; try contradiction.
      destruct H0 as (-> & -> & -> & _). by eapply IHtyped.
    - intros S' x' a' m' ->. destruct (IHtyped He S' (pt_inst (pshift m) x') a' m' eq_refl) as (e' & Hl & Hx).
      unfold tenv_pinst in Hl. rewrite lookup_fmap in Hl.
      destruct (Θ !! o) as [e0|] eqn:E; [|discriminate]. injection Hl as <-.
      exists e0. split; [done|]. simpl in Hx.
      rewrite <-(pshift_back (replicate m (pvar 0)) m (te_pt e0)), <-(pshift_back (replicate m (pvar 0)) m x')
        by apply length_replicate.
      by rewrite Hx.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
  Qed.

  (** A channel typed at an end type has, in Θ, a session type
      ≈ to the one of that type. E-Eqv changes the session type
      along ≈, and E-Open leaves session types alone. *)
  Lemma inv_chan_sty Θ Γ Δ F o T c :
    typed W N Θ Γ Δ F (Chan o) T c →
    ∀ S x a mS, T = TSess S x a mS → ∃ e, Θ !! o = Some e ∧ sequiv (te_sty e) S.
  Proof.
    remember (Chan o) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as ->. intros S' x' a' m' HT. injection HT as -> -> -> ->.
      exists (TE S' x' a' m'). split; [by simplify_map_eq|apply sequiv_refl].
    - intros S' x' a' m' ->. destruct T; unfold teq in H0; simpl in H0; try contradiction.
      destruct H0 as (-> & -> & -> & Hq).
      destruct (IHtyped He _ _ _ _ eq_refl) as (e' & Hl & Hs).
      exists e'. split; [done|]. by eapply sequiv_trans.
    - intros S' x' a' m' ->. destruct (IHtyped He S' (pt_inst (pshift m) x') a' m' eq_refl) as (e' & Hl & Hs).
      unfold tenv_pinst in Hl. rewrite lookup_fmap in Hl.
      destruct (Θ !! o) as [e0|] eqn:E; [|discriminate]. injection Hl as <-.
      by exists e0.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
    - intros S' x' a' m' HT; exfalso;
      match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ =>
        eapply typed_nall; [exact Ht|by rewrite He|done] end.
  Qed.
End inversion.

(** ** Conservativity along openings

    A sequence of openings instantiates the points of Θ and F by one σ,
    the composite of the shifts. When no entry of Δ can reach a
    conjunction through existentials ([lenv_openfree]), every opening
    is E-Open-Ex, and every fact the opened context derives between
    instantiated points holds in the given one. E-Open-And adds the
    constraint of the conjunction to Γ, and is not conservative
    (2026-12-19, open-split). *)

(** The entries that E-Open-And can never reach. *)
Fixpoint openfree (T : ty) : Prop :=
  match T with
  | TExP _ T1 => openfree T1
  | TAnd _ _ _ => False
  | _ => True
  end.

Definition lenv_openfree (Δ : lenv) : Prop := ∀ i T, Δ !! i = Some (Some T) → openfree T.

Lemma openfree_pinst σ T : openfree T → openfree (pinst_ty σ T).
Proof. revert σ. induction T; intros σ H; simpl in *; try tauto; auto. Qed.

Lemma unlimited_openfree T : unlimited T → openfree T.
Proof. destruct T; simpl; tauto. Qed.

Lemma cons_open_true W Γ m : cons_open W Γ m bcs_true.
Proof. intros z y (_ & _ & [[[] _]|(v & u & [[] _] & _)]). Qed.

Lemma lenv_openfree_open Δ i T0 m C T σ : lenv_openfree Δ → Δ !! i = Some (Some T0) → ex_open T0 m C T →
  C = bcs_true ∧ lenv_openfree (<[i := Some T]> (lenv_pinst σ Δ)).
Proof.
  intros HΔ Hi Ho. pose proof (HΔ _ _ Hi) as H0. destruct Ho as [m' T'|lb C' T']; simpl in H0; [|done].
  split; [done|]. intros j U Hj.
  destruct (decide (i = j)) as [<-|Hne].
  - rewrite list_lookup_insert_eq in Hj; [by injection Hj as <-|].
    unfold lenv_pinst. rewrite length_fmap. apply lookup_lt_is_Some. by rewrite Hi.
  - rewrite list_lookup_insert_ne in Hj by done. unfold lenv_pinst in Hj.
    rewrite list_lookup_fmap in Hj. destruct (Δ !! j) as [[U0|]|] eqn:Ej; simpl in Hj; try done.
    injection Hj as <-. apply openfree_pinst. exact (HΔ _ _ Ej).
Qed.

(** A typed term whose free variables have entries [openfree] has an
    [openfree] Δ: every other entry is unlimited ([typed_tfacts]). *)
Lemma lenv_openfree_of W N Θ Γ Δ F e T c : typed W N Θ Γ Δ F e T c →
  (∀ i U, freevar i e → Δ !! i = Some (Some U) → openfree U) → lenv_openfree Δ.
Proof.
  intros H Hf i U Hi. destruct (typed_tfacts _ _ _ _ _ _ _ _ _ H) as [_ [_ Hv]].
  destruct (decide (unlimited U)) as [Hu|Hu]; [by apply unlimited_openfree|].
  exact (Hf i U (Hv i U Hi Hu) Hi).
Qed.

Lemma lenv_openfree_closed W N Θ Γ Δ F e T c : typed W N Θ Γ Δ F e T c →
  (∀ i, ¬ freevar i e) → lenv_openfree Δ.
Proof. intros H Hf. eapply lenv_openfree_of; [exact H|]. intros i U Hi. by destruct (Hf i). Qed.

Lemma tentry_pinst_pvar e : tentry_pinst pvar e = e.
Proof. destruct e. unfold tentry_pinst, pinst_sty. simpl. by rewrite pt_inst_pvar. Qed.

Lemma tentry_pinst_comp τ σ e : tentry_pinst τ (tentry_pinst σ e) = tentry_pinst (pt_inst τ ∘ σ) e.
Proof. destruct e. unfold tentry_pinst, pinst_sty. simpl. by rewrite pt_inst_comp. Qed.

Lemma opened_cons W Θ Γ Δ F Θ' Γ' Δ' F' : opened W Θ Γ Δ F Θ' Γ' Δ' F' →
  ∃ σ, (∀ o e, Θ !! o = Some e → Θ' !! o = Some (tentry_pinst σ e)) ∧
       (∀ y, y ∈ F.1 → pt_inst σ y ∈ F'.1) ∧
       (lenv_openfree Δ → ∀ x y, slt W Γ' (pt_inst σ x) (pt_inst σ y) → slt W Γ x y).
Proof.
  pose proof (facts_const_all W) as Hfc. induction 1 as [Θ Γ Δ F|Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T Hi Hop Hu _ (σ & Hl & Hf & Hs)].
  - exists pvar. split_and!.
    + intros o e ->. by rewrite tentry_pinst_pvar.
    + intros y Hy. by rewrite pt_inst_pvar.
    + intros _ x y. by rewrite !pt_inst_pvar.
  - exists (pt_inst σ ∘ pshift m). split_and!.
    + intros o e Ho. rewrite <-tentry_pinst_comp. apply Hl.
      unfold tenv_pinst. by rewrite lookup_fmap, Ho.
    + intros y Hy. rewrite <-pt_inst_comp. apply Hf. unfold sf_pinst. simpl.
      by apply elem_of_map_2.
    + intros HΔ x y H. rewrite <-!pt_inst_comp in H.
      destruct (lenv_openfree_open Δ i T0 m C T (pshift m) HΔ Hi Hop) as [-> HΔ'].
      by apply (cons_open_conservative W Γ m bcs_true (cons_open_true W Γ m)), (Hs HΔ').
Qed.

(** ** Processes *)

Lemma gms_size_1 (X : gmultiset expr) : size X = 1 → ∃ x, X = {[+ x +]}.
Proof.
  intros H. destruct (gmultiset_size_pos_elem_of X) as [x Hx]; [lia|]. exists x.
  rewrite (gmultiset_disj_union_difference' x X Hx) in H |- *.
  rewrite gmultiset_size_disj_union, gmultiset_size_singleton in H.
  assert (X ∖ {[+ x +]} = ∅) as -> by (apply gmultiset_size_empty_iff; lia).
  by rewrite gmultiset_disj_union_right_id.
Qed.

Lemma ptyped_nonempty N η W Σ p T : ptyped N η W Σ p T → p.2 ≠ ∅.
Proof. induction 1; simpl; multiset_solver. Qed.

(** A process of one thread ends with P-Term. *)
Lemma ptyped_one N η W Σ C0 t T :
  ptyped N η W Σ (C0, {[+ t +]}) T →
  ∃ ΘB c, tfree T ∧ (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) ∧ chans_of Σ ## C0 ∧ pfree Σ ∧
    (∀ o e, Σ !! o = Some e → scontr e.1) ∧
    (∀ ch, ch ∈ C0 → ∃ S x m m', tpair m m' ∧ tfin N m ∧ tfin N m' ∧ scontr S ∧
       ΘB !! (ch⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (ch⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) ∧
    (∀ o, o ∈ dom Σ → tfin N (η o).2) ∧
    typed W N (tenv_ofk η Σ ∪ ΘB) hc_empty [] (∅, None) t T c ∧
    wok N W.
Proof.
  intros H. remember (C0, {[+ t +]}) as p eqn:Hp. destruct H as [W' Σ' ΘB C0' t' T' c Hf HB HC Hpf HΣc HBs Htk Ht Hs|
    W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' H1 H2].
  - pose proof (f_equal fst Hp) as H1. pose proof (f_equal snd Hp) as Ht'. simpl in H1, Ht'. subst C0'.
    apply (inj (singletonMS (B := gmultiset expr))) in Ht' as ->.
    exists ΘB, c. split_and!; try done; apply Hs.
  - exfalso. pose proof (f_equal snd Hp) as HE. simpl in HE.
    apply ptyped_nonempty in H1, H2. simpl in *.
    assert (size (E1 ⊎ E2) = 1) as Hsz by (by rewrite HE, gmultiset_size_singleton).
    rewrite gmultiset_size_disj_union in Hsz.
    apply gmultiset_size_non_empty_iff in H1. apply gmultiset_size_non_empty_iff in H2. lia.
Qed.

(** A process of two threads ends with P-Connect over one thread on each
    side. *)
Lemma ptyped_two N η W Σ C t1 t2 T :
  ptyped N η W Σ (C, ({[+ t1 +]} ⊎ {[+ t2 +]})) T →
  ∃ W1 W2 Σ1 Σ2 ΣC C1 C2 u1 u2,
    W = W1 ⊔ W2 ∧ Σ = Σ1 ∪ Σ2 ∧ C = C1 ∪ C2 ∪ chans_of ΣC ∧
    (({[+ u1 +]} ⊎ {[+ u2 +]}) : gmultiset expr) = ({[+ t1 +]} ⊎ {[+ t2 +]}) ∧
    ptyped N η W1 (Σ1 ∪ ΣC) (C1, {[+ u1 +]}) T ∧
    ptyped N η W2 (Σ2 ∪ senv_dual ΣC) (C2, {[+ u2 +]}) TUnit ∧
    (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) ∧
    wok N (W1 ⊔ W2).
Proof.
  intros H. remember (C, ({[+ t1 +]} ⊎ {[+ t2 +]})) as p eqn:Hp. destruct H as [W' Σ' ΘB C0' t' T' c|
    W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' H1 H2 _ _ _ _ _ _ Hts HS].
  - exfalso. pose proof (f_equal snd Hp) as HE. simpl in HE.
    assert (size (({[+ t1 +]} ⊎ {[+ t2 +]}) : gmultiset expr) = 1) as Hsz by (by rewrite <-HE, gmultiset_size_singleton).
    rewrite gmultiset_size_disj_union, !gmultiset_size_singleton in Hsz. lia.
  - pose proof (f_equal fst Hp) as HC0. pose proof (f_equal snd Hp) as HE. simpl in HC0, HE. subst C.
    pose proof (ptyped_nonempty _ _ _ _ _ _ H1) as N1. pose proof (ptyped_nonempty _ _ _ _ _ _ H2) as N2.
    simpl in N1, N2.
    assert (size E1 = 1 ∧ size E2 = 1) as [S1 S2].
    { assert (size (E1 ⊎ E2) = 2) as Hsz by (by rewrite HE, gmultiset_size_disj_union, !gmultiset_size_singleton).
      rewrite gmultiset_size_disj_union in Hsz.
      apply gmultiset_size_non_empty_iff in N1. apply gmultiset_size_non_empty_iff in N2. lia. }
    apply gms_size_1 in S1 as [u1 ->]. apply gms_size_1 in S2 as [u2 ->].
    exists W1, W2, Σ1, Σ2, ΣC, C1, C2, u1, u2. split_and!; try done.
    apply wok_join_overlap; [exact (ptyped_wf _ _ _ _ _ _ H1)|exact (ptyped_wf _ _ _ _ _ _ H2)|exact HS].
Qed.

(** ** Variables and the unit (fx-open, 2026-11-22)

    A variable and the unit hold no end, and every other entry of Δ
    they see is unlimited ([inv_var_ctx], [inv_unit_ctx]). E-Open opens
    an entry to a type that is not unlimited, so an opened entry is never
    one of these. Along openings an empty Θ and an unlimited entry go
    back to the given context ([opened_tenv_empty], [opened_unl_back]).

    Over a Δ with no existential entry E-Open does not apply, and a
    derivation of a variable x is E-Var followed by E-Eqv and E-Pack.
    Its steps then apply to any term of the type of x
    ([inv_var_transfer]). *)

Definition is_ex (T : ty) : Prop := match T with TExP _ _ | TAnd _ _ _ => True | _ => False end.

Lemma ex_open_is_ex T0 m C T : ex_open T0 m C T → is_ex T0.
Proof. destruct 1; exact I. Qed.

(** No entry of Δ is an existential. *)
Definition lenv_noex (Δ : lenv) : Prop := ∀ i T, Δ !! i = Some (Some T) → ¬ is_ex T.

Lemma opened_tenv_empty W Θ Γ Δ F Θ' Γ' Δ' F' :
  opened W Θ Γ Δ F Θ' Γ' Δ' F' → Θ' = ∅ → Θ = ∅.
Proof.
  induction 1 as [|Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T _ _ _ _ IH]; [done|].
  intros H. specialize (IH H). unfold tenv_pinst in IH. by apply fmap_empty_iff in IH.
Qed.

Lemma opened_unl_back W Θ Γ Δ F Θ' Γ' Δ' F' :
  opened W Θ Γ Δ F Θ' Γ' Δ' F' → ∀ j,
  (∀ σ, Δ' !! j = Some (Some σ) → unlimited σ) → ∀ σ, Δ !! j = Some (Some σ) → unlimited σ.
Proof.
  induction 1 as [|Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T Hi _ Hu _ IH]; [done|].
  intros j Hj σ Hσ. specialize (IH j Hj).
  destruct (decide (j = i)) as [->|Hne].
  - exfalso. apply Hu, IH. rewrite list_lookup_insert_eq; [done|]. unfold lenv_pinst. rewrite length_fmap. by eapply lookup_lt_Some.
  - apply (unlimited_pinst_iff (pshift m)). apply IH.
    rewrite list_lookup_insert_ne by congruence. by rewrite lenv_pinst_lookup, Hσ.
Qed.

Section inversion_var.
  Context (W : sworld) (N : mode).

  Lemma inv_var_ctx Θ Γ Δ F i T c :
    typed W N Θ Γ Δ F (Var i) T c →
    Θ = ∅ ∧ (∃ T0, Δ !! i = Some (Some T0)) ∧
    ∀ j σ, j ≠ i → Δ !! j = Some (Some σ) → unlimited σ.
  Proof.
    remember (Var i) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. destruct H as [Hx Hu]. split_and!; eauto.
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (HΘ & (T00 & Hi0) & Hu). split_and!.
      + unfold tenv_pinst in HΘ. by apply fmap_empty_iff in HΘ.
      + destruct (decide (i = i0)) as [->|Hne]; [eauto|].
        rewrite list_lookup_insert_ne in Hi0 by congruence. rewrite lenv_pinst_lookup in Hi0.
        destruct (Δ !! i) as [[σ|]|]; simpl in Hi0; [eauto|discriminate|discriminate].
      + intros j σ Hj Hσ. destruct (decide (j = i0)) as [->|Hne].
        * exfalso. apply H1. apply (Hu i0 T Hj).
          rewrite list_lookup_insert_eq; [done|]. unfold lenv_pinst. rewrite length_fmap. by eapply lookup_lt_Some.
        * apply (unlimited_pinst_iff (pshift m)). apply (Hu j); [done|].
          rewrite list_lookup_insert_ne by congruence. by rewrite lenv_pinst_lookup, Hσ.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_unit_ctx Θ Γ Δ F T c :
    typed W N Θ Γ Δ F EUnit T c →
    Θ = ∅ ∧ ∀ j σ, Δ !! j = Some (Some σ) → unlimited σ.
  Proof.
    remember EUnit as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - split; [done|]. intros j σ Hσ. destruct (H (Some σ)) as [?|(U & [= <-] & HU)]; [|done|done].
      by apply list_elem_of_lookup_2 in Hσ.
    - by apply IHtyped.
    - by apply IHtyped.
    - destruct (IHtyped He) as (HΘ & Hu). split.
      + unfold tenv_pinst in HΘ. by apply fmap_empty_iff in HΘ.
      + intros j σ Hσ. destruct (decide (j = i)) as [->|Hne].
        * exfalso. apply H1. apply (Hu i T).
          rewrite list_lookup_insert_eq; [done|]. unfold lenv_pinst. rewrite length_fmap. by eapply lookup_lt_Some.
        * apply (unlimited_pinst_iff (pshift m)). apply (Hu j).
          rewrite list_lookup_insert_ne by congruence. by rewrite lenv_pinst_lookup, Hσ.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma fle_fadd_mono a a' b b' : fle a a' → fle b b' → fle (fadd a b) (fadd a' b').
  Proof. destruct a, a', b, b'; simpl; lia. Qed.

  Lemma fadd_0_r' a : fadd a (Some 0) = a.
  Proof. destruct a as [m|]; [simpl; by rewrite Nat.add_0_r|done]. Qed.

  Lemma inv_var_transfer Θ Γ Δ F i T c T0 :
    typed W N Θ Γ Δ F (Var i) T c → lenv_noex Δ → Δ !! i = Some (Some T0) →
    ∀ Θe Δe Fe e c0, typed W N Θe Γ Δe Fe e T0 c0 → typed W N Θe Γ Δe Fe e T (fadd c0 c).
  Proof.
    remember (Var i) as e0 eqn:He. induction 1; try discriminate; try gen_absurd; intros Hn Hi Θe Δe Fe e' c0 He'.
    - injection He as <-. destruct H as [Hx _]. rewrite Hx in Hi. injection Hi as ->.
      by rewrite fadd_0_r'.
    - eapply e_eqv; [by eapply IHtyped|exact H0|exact H1].
    - eapply e_pack; [exact H|by eapply IHtyped].
    - exfalso. exact (Hn _ _ H (ex_open_is_ex _ _ _ _ H0)).
    - eapply e_instp; [exact H|by eapply IHtyped].
    - eapply e_insts; [exact H|exact H0|by eapply IHtyped].
    - eapply e_instc; [exact H|by eapply IHtyped].
    - eapply e_conj; [exact H|exact H0|by eapply IHtyped].
  Qed.
End inversion_var.

(** ** The rules of boxes, closures, spawn, link and new (fx-rejects, 2026-11-22)

    A derivation of λe, e1 e2, spawn e, link e, force e, !e or new ends
    with the rule of its form under a stack of E-Eqv, E-Pack and E-Open.
    Each lemma states the premises of that rule in a context [opened]
    from the given one, and forgets the type of the conclusion, as the
    lemmas above do. The rejections of examples/Rejects.v read the same
    rules through the credit skeleton of static/Skeleton.v, whose
    inversions [sk_*_inv] keep the type up to [skle]. *)

Local Ltac inv_open_step :=
  match goal with IH : ?e0 = _ → ∃ _ _ _ _, _ , He : ?e0 = _ |- _ =>
    destruct (IH He) as (Θ' & Γ' & Δ' & F' & Ho & Hr);
    exists Θ', Γ', Δ', F'; split; [by eapply op_step|exact Hr] end.

Local Ltac ginv_open_step :=
  match goal with IH : ?e0 = _ → ∃ _ _ _ _, _ , He : ?e0 = _ |- _ =>
    destruct (IH He) as (Θ' & Γ' & Δ' & F' & Ho & Hr);
    exists Θ', Γ', Δ', F'; split; [by eapply gop_open|exact Hr] end.

Local Ltac ginv_genp_step :=
  match goal with IH : ?e0 = _ → ∃ _ _ _ _, _ , He : ?e0 = _ |- _ =>
    destruct (IH He) as (Θ' & Γ' & Δ' & F' & Ho & Hr);
    exists Θ', Γ', Δ', F'; split; [by eapply gop_genp|exact Hr] end.

Local Ltac ginv_gens_step N :=
  match goal with IH : ∀ ss, length ss = ?k → sinsts _ ss → ?e0 = _ → ∃ _ _ _ _, _ , He : ?e0 = _ |- _ =>
    destruct (sinsts_exist N k) as (ss & Hl & Hs);
    destruct (IH ss Hl Hs He) as (Θ' & Γ' & Δ' & F' & Ho & Hr);
    exists Θ', Γ', Δ', F'; split; [exact Ho|exact Hr] end.

Local Ltac ginv_gen_step :=
  match goal with IH : ?e0 = _ → ∃ _ _ _ _, _ , He : ?e0 = _ |- _ =>
    destruct (IH He) as (Θ' & Γ' & Δ' & F' & Ho & Hr);
    exists Θ', Γ', Δ', F'; split; [by eapply gop_gen|exact Hr] end.

Section inversion_rules.
  Context (W : sworld) (N : mode).

  Lemma inv_abs Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (Lam e) T c →
    ∃ Θ' Γ' Δ' F', gopened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      ∃ Θh Δh T1 U ub lb c1 a,
        lbx_below_h W Γ' lb (tenv_heads Θ' ∪ lenv_heads Δ') (lenv_bot Δ') ∧
        thage a Θ' Θh ∧ lage a Δ' Δh ∧ tcontr T1 ∧
        typed W N Θh Γ' (Some T1 :: Δh) (abs_fut ub) e U c1.
  Proof.
    remember (Lam e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. eexists _, _, _, _. split; [apply gop_refl|]. do 8 eexists. split_and!; done.
    - by apply IHtyped.
    - by apply IHtyped.
    - ginv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - ginv_genp_step.
    - ginv_gens_step N.
    - ginv_gen_step.
    - by apply IHtyped.
  Qed.

  Lemma inv_app Θ Γ Δ F e1 e2 T c :
    typed W N Θ Γ Δ F (App e1 e2) T c →
    ∃ Θ' Γ' Δ' F', opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      ∃ Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' ub lb c0 T1 T2 U a1 c1 c2,
        tsplit Θ' Θ1 Θ2 ∧ lenv_split Δ' Δ1 Δ2 ∧ ub_below_u W Γ' ub F' ∧
        typed W N Θ1 Γ' Δ1 (sf_unionb F' (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1
          (TLolli ub lb c0 T1 U a1) c1 ∧
        thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
        typed W N Θ2' Γ' Δ2' (sf_unionb F' (lb_heads lb) (lb_bot lb)) e2 T2 c2 ∧ crT T2 T1 ∧ fle c2 a1.
  Proof.
    remember (App e1 e2) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <- <-. eexists _, _, _, _. split; [constructor|]. do 15 eexists. split_and!; done.
    - by apply IHtyped.
    - by apply IHtyped.
    - inv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_spawn Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (ESpawn e) T c →
    ∃ Θ' Γ' Δ' F', opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      ∃ ub lb c' a c0, typed W N Θ' Γ' Δ' F' e (TLolli ub lb c' TUnit TUnit a) c0.
  Proof.
    remember (ESpawn e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. eexists _, _, _, _. split; [constructor|]. by do 5 eexists.
    - by apply IHtyped.
    - by apply IHtyped.
    - inv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_link Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (ELink e) T c →
    ∃ Θ' Γ' Δ' F', opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      ∃ S x a1 m1 a2 m2 c0,
        typed W N Θ' Γ' Δ' F' e (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) c0 ∧
        tlink a1 m2 ∧ tlink a2 m1.
  Proof.
    remember (ELink e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. eexists _, _, _, _. split; [constructor|]. do 7 eexists. split_and!; done.
    - by apply IHtyped.
    - by apply IHtyped.
    - inv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  Lemma inv_force Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (EForce e) T c →
    ∃ Θ' Γ' Δ' F', opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      ∃ ub cb U c0, ub_below_s W Γ' ub F' ∧ typed W N Θ' Γ' Δ' F' e (TBox ub cb U) c0.
  Proof.
    remember (EForce e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. eexists _, _, _, _. split; [constructor|]. do 4 eexists. split_and!; done.
    - by apply IHtyped.
    - by apply IHtyped.
    - inv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.

  (** A box types by E-Box or by E-Rec, under a stack of E-Eqv, E-Pack,
      E-Open, the instantiations and the generalizations. *)
  Lemma inv_box Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F (EBox e) T c →
    ∃ Θ' Γ' Δ' F', gopened W Θ Γ Δ F Θ' Γ' Δ' F' ∧ Θ' = ∅ ∧ lenv_unl Δ' ∧
      ((∃ ub cb U, tcontr U ∧ typed W N ∅ Γ' (None :: Δ') (∅, Some (rest_of ub)) e U cb) ∨
       (∃ T1 c1, tcontr T1 ∧ typed W N ∅ Γ' (Some T1 :: Δ') F' (EBox (rename S e)) T1 c1)).
  Proof.
    remember (EBox e) as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - injection He as <-. eexists _, _, _, _. split; [apply gop_refl|].
      split_and!; [done|done|]. left. do 3 eexists. split; done.
    - by apply IHtyped.
    - by apply IHtyped.
    - ginv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - ginv_genp_step.
    - ginv_gens_step N.
    - ginv_gen_step.
    - injection He as <-. eexists _, _, _, _. split; [apply gop_refl|].
      split_and!; [done|done|]. right. do 2 eexists. split; done.
    - by apply IHtyped.
  Qed.

  (** new types by E-New at a fresh base, under (wf-new) at N = ∞ and
      (gen-new) at a finite N ([new_ok]), or by E-New-At. *)
  Lemma inv_new Θ Γ Δ F T c :
    typed W N Θ Γ Δ F ENew T c →
    ∃ Θ' Γ' Δ' F', opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
      Θ' = ∅ ∧ lenv_unl Δ' ∧
      ((∃ C S m1 m2, new_ok N W Γ' C ∧ tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2 ∧ scontr S) ∨
       (∃ S m1 m2, tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2 ∧ scontr S)).
  Proof.
    remember ENew as e0 eqn:He. induction 1; try discriminate; try gen_absurd.
    - eexists _, _, _, _. split; [constructor|]. split_and!; [done|done|]. left. by do 4 eexists.
    - eexists _, _, _, _. split; [constructor|]. split_and!; [done|done|]. right. by do 3 eexists.
    - by apply IHtyped.
    - by apply IHtyped.
    - inv_open_step.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
    - by apply IHtyped.
  Qed.
End inversion_rules.
