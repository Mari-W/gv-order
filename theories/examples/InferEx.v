(** * Constraint inference on the examples

    The surface terms of [examples/ReplyField.v] and
    [examples/MilnerBases.v], with every let-bound creation at a fresh
    base left without a constraint. The inference of algorithmic/Infer.v
    runs on them by the tactic [run], which applies the one rule of each
    form and computes every premise that does not read Γ.

    - [rf_infer]: ReplyField. The carrier's inferred constraint is rf_L
      together with ρ·0 ≺ ρ⁺ and (ρ·0)‾ ≺ ρ‾⁺, which follow from rf_L by
      x ≺ x⁺ ([rf_inferred_iff], [rf_equiv]).
    - [mb_infer]: MilnerBases. Creation k receives the facts x ≺ y and
      x⁺ ≺ y for each fact of [mb_facts k] ([mb_inferred_iff]), which is
      entailment-equivalent to Φ_k ([mb_equiv]). *)

From GV Require Export algorithmic.Infer.
From GV Require Import static.PointSubst examples.ReplyField examples.MilnerSched examples.MilnerBases.

(** ** The tactic *)

Lemma ie_tpart_empty e : tpart e ∅ = (∅, ∅).
Proof. unfold tpart. by rewrite !map_filter_empty. Qed.

Lemma ie_thage_empty c : thage c ∅ ∅.
Proof. intros o. by rewrite !lookup_empty. Qed.

Ltac comp_eq :=
  lazymatch goal with
  | |- ?l = _ => let v := eval vm_compute in l in
      transitivity v; [vm_compute; reflexivity|reflexivity]
  end.

Ltac dec :=
  lazymatch goal with
  | |- lenv_unl ?D => apply (@bool_decide_unpack _ (lenv_unl_dec D))
  | |- lenv_contr ?D => apply (@bool_decide_unpack _ (lenv_contr_dec D))
  | |- _ => refine (bool_decide_unpack _ _)
  end; vm_compute; exact I.

Ltac side :=
  lazymatch goal with
  | |- tpart _ _ = _ => first [apply ie_tpart_empty | comp_eq]
  | |- lpart _ _ = _ => comp_eq
  | |- thage _ _ _ => first [apply ie_thage_empty | apply (proj2 (thage_f_spec _ _ _)); comp_eq]
  | |- lage _ _ _ => apply (proj2 (lage_f_spec _ _ _)); comp_eq
  | |- tage _ _ _ => apply (proj2 (tage_f_spec _ _ _)); comp_eq
  | |- lenv_only _ _ _ => apply lenv_only_iff; split; [comp_eq|dec]
  | |- unfoldS _ = _ => comp_eq
  | |- hbot _ = false => vm_compute; reflexivity
  | |- _ !! _ = _ => comp_eq
  | |- s_ubs None _ => left; reflexivity
  | |- s_ubs (Some _) _ => right; let Hc := fresh in intros Hc; vm_compute in Hc; discriminate Hc
  | |- s_ubu UNone _ => exact I
  | |- s_ubu UTop _ => vm_compute; reflexivity
  | |- s_ubu (UPt _) _ => right; let Hc := fresh in intros Hc; vm_compute in Hc; discriminate Hc
  | |- s_lbx LBot _ _ => exact I
  | |- by_sub _ = true => reflexivity
  | |- length _ = _ => reflexivity
  | |- aopen _ _ _ _ _ => econstructor
  | |- ¬ unlimited _ => cbn; tauto
  | |- (Is_true (tcontr _) → Is_true (tcontr _)) => intros _; dec
  | |- ?G => first [dec | idtac "SIDE" G; fail]
  end.

Ltac inf_syn :=
  lazymatch goal with
  | |- isyn _ _ _ _ _ _ ?s _ _ _ _ _ =>
      lazymatch s with
      | SUnit => eapply i_unit
      | SVr _ => eapply i_var
      | SChan _ => eapply i_chan
      | SApp _ _ => eapply i_app
      | SPair _ _ => eapply i_pair
      | SLetU _ _ => eapply i_letu
      | SLetP _ _ => eapply i_letp
      | SForce _ _ _ => eapply i_force
      | SOp PSend _ => eapply i_send
      | SOp PRecv _ => eapply i_recv
      | SOp PClose _ => eapply i_close
      | SOp (PSel _) _ => eapply i_select
      | SOp PBra _ => eapply i_branch
      | SOp PLink _ => eapply i_link
      | SOp PSpawn _ => eapply i_spawn
      | SNewC _ _ _ _ => eapply i_new
      | SNewF _ _ _ _ _ => eapply i_new_fld
      | SAsc _ _ _ => eapply i_asc
      | SOpen _ _ _ _ => eapply i_open
      | SLetNew _ _ _ _ _ => eapply i_letnew
      | SRec _ _ => eapply i_rec
      end
  end.

Ltac inf_chk :=
  lazymatch goal with
  | |- ichk _ _ _ _ _ _ ?s _ _ _ _ _ =>
      lazymatch s with
      | SLam _ => eapply i_lam
      | SInj _ _ => eapply i_inj
      | SCase _ _ _ => eapply i_case
      | SBox _ => eapply i_box
      | SPack _ _ => eapply i_pack
      | SConj _ => eapply i_conj
      | SLetU _ _ => eapply i_letu_c
      | SLetP _ _ => eapply i_letp_c
      | SPair _ _ => eapply i_pair_c
      | SLetNew _ _ _ _ _ => eapply i_letnew_c
      | _ => eapply i_sub
      end
  end.

Ltac run :=
  lazymatch goal with
  | |- isyn _ _ _ _ _ _ _ _ _ _ _ _ => inf_syn; run
  | |- ichk _ _ _ _ _ _ _ _ _ _ _ _ => inf_chk; run
  | |- _ => side
  end.

(** Membership in a concrete list as a disjunction of equations. *)
Ltac lmem Hy :=
  lazymatch type of Hy with
  | ?y ∈ ?L =>
      let l := eval vm_compute in L in change (y ∈ l) in Hy;
      repeat (apply elem_of_cons in Hy as [Hy|Hy]);
      try (apply elem_of_nil in Hy; contradiction)
  end.

Lemma fact_unshift g z : fact_map (pt_inst (pshift 1)) g = z →
  g = fact_map (pt_inst (plist (ids 1))) z ∧
  fact_map (pt_inst (pshift 1)) (fact_map (pt_inst (plist (ids 1))) z) = z.
Proof. intros <-. destruct g as [a b]. cbn. rewrite !pshift_back by done. done. Qed.

(** An emission read through [pass]: solve the shifted equation for the
    fact, or refute it when the fact touches the tree. *)
Ltac unshift_eqs :=
  repeat match goal with
  | E : fact_map (pt_inst (pshift 1)) ?g = ?z |- _ =>
      let Ec := fresh "Ec" in
      apply fact_unshift in E as [E Ec]; vm_compute in Ec;
      first [discriminate Ec | clear Ec]
  end.

(** Unfolding the emissions of a finished derivation. [qcases] splits a
    hypothesis Q g into its leaves, [qleaf] turns each leaf into the
    equations g = FLt x y with y listed, and [qfind] proves Q (FLt x y)
    by searching the leaves. *)
Ltac qcases H :=
  repeat match type of H with
  | qor _ _ _ => destruct H as [H|H]
  | q_new _ _ _ => unfold q_new in H
  | pass _ _ _ => unfold pass in H
  end.

(** Points of a gset are compared by unfolding the set expression: the
    sets of points do not compute, because the encoding of points is
    opaque. *)
Ltac gcbn H :=
  cbn [fst snd sf_unionb fut1 abs_fut lenv_heads lenv_bot hbot orb heads lb_heads payload_at ty_inst pinst_ty sf_pinst] in H.

Ltac gmem Hy :=
  gcbn Hy;
  repeat first
    [ rewrite elem_of_union in Hy; destruct Hy as [Hy|Hy]
    | rewrite elem_of_singleton in Hy
    | rewrite elem_of_empty in Hy; contradiction
    | rewrite elem_of_map in Hy; destruct Hy as (? & ? & Hy)
    | rewrite elem_of_tenv_heads in Hy; destruct Hy as (? & ? & Hy & ?); cbn in Hy; discriminate Hy ].

Ltac gin :=
  rewrite ?lenv_heads_pinst, ?tenv_heads_pinst, ?heads_pinst;
  cbn [fst snd sf_unionb fut1 abs_fut lenv_heads lenv_bot hbot orb heads lb_heads payload_at ty_inst pinst_ty sf_pinst];
  first [ apply elem_of_singleton; vm_compute; reflexivity
        | apply elem_of_union_l; gin
        | apply elem_of_union_r; gin
        | lazymatch goal with |- ?b ∈ set_map (pt_inst _) _ =>
            apply elem_of_map; exists (pt_inst (plist (ids 1)) b); split; [vm_compute; reflexivity|gin] end ].

Ltac gin0 := gin.

Ltac qleaf :=
  repeat match goal with
  | H : qnil _ |- _ => destruct H
  | H : e_ubu _ _ _ |- _ => cbn [e_ubu] in H
  | H : e_lbx _ _ _ |- _ => destruct H
  | H : e_ubs _ _ _ |- _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in let u := fresh "u" in
      let Hu := fresh "Hu" in let Hne := fresh "Hne" in
      let Eg := fresh "Eg" in
      destruct H as [(y & Hy & Eg)|(u & Hu & Hne & Eg)]; [gmem Hy|vm_compute in Hu; discriminate Hu]
  | H : e_bty _ _ _ |- _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in let Eg := fresh "Eg" in
      destruct H as (y & Hy & Eg); gmem Hy
  end; subst; unshift_eqs; subst.

Ltac qfind :=
  try (cbn [fact_map]);
  cbv beta;
  lazymatch goal with
  | |- qor _ _ _ => first [left; qfind | right; qfind]
  | |- q_new _ _ _ => unfold q_new; qfind
  | |- pass _ _ _ => unfold pass; cbn [fact_map]; qfind
  | |- e_ubu (UPt _) _ _ => cbn [e_ubu]; qfind
  | |- e_ubs (Some _) _ (FLt _ ?b) => left; exists b; split; [gin0|reflexivity]
  | |- e_bty _ _ (FLt _ ?b) => exists b; split; [gin0|reflexivity]
  end.

Ltac disj_refl := vm_compute; repeat first [left; reflexivity | right]; reflexivity.

(** ** ReplyField *)

Definition rf_lolli : ty := TLolli UTop LBot None TUnit TUnit (Some 0).

Definition rf_server_s : iexpr :=
  SLetP (SOp PRecv (SVr 1))
    (SLetP (SPair (SOp PSend (SPair SUnit (SVr 1))) SUnit)
       (SLetU (SVr 0) (SLetU (SOp PClose (SVr 1)) (SOp PClose (SVr 2))))).

Definition rf_client_s : iexpr :=
  SLetP (SPair (SVr 1) (SNewF (pvar 0) 0 Sd tinf tinf))
    (SLetP (SVr 0)
      (SLetP (SPair (SOp PSend (SPair (SVr 1) (SVr 3))) SUnit)
        (SLetU (SVr 0)
          (SLetP (SOp PRecv (SVr 2))
            (SLetU (SVr 1) (SLetU (SOp PClose (SVr 0)) (SOp PClose (SVr 3)))))))).

Definition rf_s : iexpr :=
  SLetNew Sa tinf tinf TUnit
    (SLetU (SVr 0) (SLetP (SVr 1)
      (SLetU (SOp PSpawn (SAsc rf_lolli (Some 0) (SLam (SLetU (SVr 0) rf_server_s)))) rf_client_s))).

Lemma rf_s_erase : surf_erase rf_s = rf_main.
Proof. vm_compute. reflexivity. Qed.

(** The facts of the inferred constraint of the carrier. *)
Definition rf_inf : list fact :=
  FLt ρ (ρ·0) :: FLt ρ (ρ·0)‾ :: FLt (ρ·0)⁺ ρ⁺ :: FLt (ρ·0)‾⁺ ρ‾⁺ ::
  FLt (ρ·0) ρ⁺ :: FLt (ρ·0)‾ ρ‾⁺ :: nil.

Lemma rf_infer : ∃ t c Qb P,
  isyn sw_empty None 0 ∅ [] (∅, None) rf_s (newopen (infC 0 Qb) Sa tinf tinf TUnit t) TUnit c
    (q_new 0 Qb) P ∧
  ∀ g, bc_facts (infC 0 Qb) g ↔ g ∈ rf_inf.
Proof.
  eexists _, _, _, _. split.
  - unfold rf_s, rf_server_s, rf_client_s, rf_lolli. run.
  - intros g. cbn [bc_facts infC]. split.
    + intros (Hq & Ht & _). qcases Hq. all: qleaf. all: dec.
    + intros Hg. lmem Hg; subst; split_and!; first [qfind | left; cbn; lia | cbn; split; lia].
Qed.

(** The hand-written rf_L is part of the inferred constraint, and the
    two other inferred facts follow from rf_L by x ≺ x⁺. *)
Lemma rf_equiv :
  (∀ g, rf_L g → g ∈ rf_inf) ∧
  (∀ x y, FLt x y ∈ rf_inf → rf_L (FLt x y) ∨ rf_L (FLt x⁺ y)).
Proof.
  split.
  - intros g [->|[->|[->| ->]]]; dec.
  - intros x y Hg. lmem Hg; simplify_eq; [left..|right|right]; unfold rf_L; disj_refl.
Qed.

(** ** MilnerBases *)

(** The surface term of a program whose creations are let-bound at the
    protocol S0 and whose spawned threads are λ-terms. *)
Fixpoint sfrom (S0 : sty) (e : expr) : iexpr :=
  match e with
  | Var x => SVr x
  | EUnit => SUnit
  | LetP (Pair ENew EUnit) e2 => SLetNew S0 tinf tinf TUnit (sfrom S0 e2)
  | LetP e1 e2 => SLetP (sfrom S0 e1) (sfrom S0 e2)
  | LetU e1 e2 => SLetU (sfrom S0 e1) (sfrom S0 e2)
  | Pair e1 e2 => SPair (sfrom S0 e1) (sfrom S0 e2)
  | Op PSpawn (Lam b) => SOp PSpawn (SAsc rf_lolli (Some 0) (SLam (sfrom S0 b)))
  | Op k e1 => SOp k (sfrom S0 e1)
  | Lam b => SLam (sfrom S0 b)
  | _ => SUnit
  end.

Definition mb_s : iexpr := sfrom Sm mb_main.

Lemma mb_s_erase : surf_erase mb_s = mb_main.
Proof. vm_compute. reflexivity. Qed.

(** Creation k is inferred the facts x ≺ y and x⁺ ≺ y of [mb_facts k]. *)
Definition mb_inf (k : nat) : list fact :=
  flat_map (λ f, match f with FLt x y => FLt x y :: FLt x⁺ y :: nil end) (mb_facts k (λ j, nb k j)).

Ltac mb_level :=
  intros g; cbn [bc_facts infC]; split;
  [ intros (Hq & Ht & _); qcases Hq; qleaf;
    try match goal with H : bq _ _ |- _ =>
      exfalso; eapply bq_infC_noexit; [|exact H]; intros ? ? Hf _;
      match goal with Hc : ∀ g, bc_facts _ g ↔ _ |- _ =>
        apply Hc in Hf; lmem Hf; simplify_eq; cbn; lia end end;
    try (exfalso; cbn in Ht; lia); try dec
  | intros Hg; lmem Hg; subst; split_and!; first [qfind | left; cbn; lia | right; cbn; lia | cbn; split; lia] ].

Lemma mb_infer : ∃ t c Q P C0 C1 C2 C3 C4 C5,
  isyn sw_empty None 0 ∅ [] (∅, None) mb_s t TUnit c Q P ∧
  anews t = C0 :: C1 :: C2 :: C3 :: C4 :: C5 :: nil ∧
  (∀ g, bc_facts C5 g ↔ g ∈ mb_inf 5) ∧ (∀ g, bc_facts C4 g ↔ g ∈ mb_inf 4) ∧
  (∀ g, bc_facts C3 g ↔ g ∈ mb_inf 3) ∧ (∀ g, bc_facts C2 g ↔ g ∈ mb_inf 2) ∧
  (∀ g, bc_facts C1 g ↔ g ∈ mb_inf 1) ∧ (∀ g, bc_facts C0 g ↔ g ∈ mb_inf 0).
Proof.
  do 10 eexists. split.
  { unfold mb_s. let v := eval vm_compute in (sfrom Sm mb_main) in change (sfrom Sm mb_main) with v.
    run. }
  split; [cbn [anews app]; reflexivity|].
  lazymatch goal with |- (∀ g, bc_facts ?C g ↔ _) ∧ _ =>
    assert (Hc5 : ∀ g, bc_facts C g ↔ g ∈ mb_inf 5) by mb_level end.
  split; [exact Hc5|].
  lazymatch goal with |- (∀ g, bc_facts ?C g ↔ _) ∧ _ =>
    assert (Hc4 : ∀ g, bc_facts C g ↔ g ∈ mb_inf 4) by mb_level end.
  split; [exact Hc4|].
  lazymatch goal with |- (∀ g, bc_facts ?C g ↔ _) ∧ _ =>
    assert (Hc3 : ∀ g, bc_facts C g ↔ g ∈ mb_inf 3) by mb_level end.
  split; [exact Hc3|].
  lazymatch goal with |- (∀ g, bc_facts ?C g ↔ _) ∧ _ =>
    assert (Hc2 : ∀ g, bc_facts C g ↔ g ∈ mb_inf 2) by mb_level end.
  split; [exact Hc2|].
  lazymatch goal with |- (∀ g, bc_facts ?C g ↔ _) ∧ _ =>
    assert (Hc1 : ∀ g, bc_facts C g ↔ g ∈ mb_inf 1) by mb_level end.
  split; [exact Hc1|].
  mb_level.
Qed.

(** Φ_k of [mb_C k] states x⁺ ≺ y for each fact x ≺ y of [mb_facts k]: it
    is part of the inferred constraint, and each other inferred fact
    x ≺ y follows from its fact x⁺ ≺ y by x ≺ x⁺. *)
Lemma mb_equiv k :
  (∀ g, bc_facts (mb_C k) g → g ∈ mb_inf k) ∧
  (∀ x y, FLt x y ∈ mb_inf k → bc_facts (mb_C k) (FLt x y) ∨ bc_facts (mb_C k) (FLt x⁺ y)).
Proof.
  split.
  - intros g (x & y & Hin & ->). unfold mb_inf. apply list_elem_of_In, in_flat_map.
    exists (FLt x y). split; [done|]. right. left. reflexivity.
  - intros x y Hg. unfold mb_inf in Hg. apply list_elem_of_In, in_flat_map in Hg as ([x0 y0] & Hin & Hg).
    cbn in Hg. destruct Hg as [E|[E|[]]]; injection E as <- <-.
    + right. exists x0, y0. done.
    + left. exists x0, y0. done.
Qed.

(** ** Chk-Pair

    A pair checks against a product with no ascription. The first
    component synthesizes, the λ in the second is checked against the
    second component of the expected type. *)
Example chk_pair_unannotated W N Γ F ub a :
  chk W N ∅ Γ [] F (APair AUnit (ALam (AVar 0)))
    (TProd TUnit (TLolli ub LBot (Some 0) TUnit TUnit a)) (fadd (Some 0) (Some 0)).
Proof.
  eapply c_pair; [apply ie_tpart_empty|reflexivity| |apply ie_thage_empty|apply lage_nil| |
                  apply age_free, tfree_unit|exact I|exact I].
  - apply a_unit. intros o Ho. set_solver.
  - eapply c_lam; [exact I|apply ie_thage_empty|apply lage_nil|done|exact I| |apply fle_refl].
    eapply c_sub; [reflexivity| |apply tsub_refl|done].
    apply a_var. split; [done|]. intros [|y] σ' Hy Hl; [done|]. simpl in Hl. discriminate Hl.
Qed.
