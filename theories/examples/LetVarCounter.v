(** * e and let x = e in x differ (fx-open, 2026-11-22)

    f : □(∃ι. Unit), the box of an existential, is unlimited, and
    force f types at ∃ι. Unit. The let puts that value into Δ, where
    E-Open opens it, so let x = force f in x types at Unit
    ([let_force_typed]). The term force f types only at existentials
    ([force_types_ex]): E-Force reads the result of the box, E-Sub keeps
    an existential an existential, and E-Pack makes one. No rule opens
    the result of a term that is no variable. So e : T does not follow
    from let x = e in x : T ([let_var_counter]), although Δ holds no
    existential and every context is contractive, the setting of
    [let_elim] (static/LetVar.v). There the type T1 of the binder is
    the existential ∃ι. Unit, the one case [let_elim] leaves out. *)

From GV Require Export static.LetVar examples.Tools.

Definition Cnil : bcs := BCs [] (λ _, False).
Definition Ucx : ty := TEx LBot 1 Cnil TUnit.
Definition Bcx : ty := tbox 0 0 Cnil None (Some 0) Ucx.
Definition Δcx : lenv := [Some Bcx].
Definition ecx : expr := EForce (Var 0).

Lemma hold_cnil W Γ xs : hold_at W Γ Cnil xs.
Proof. apply hold_at_nil. by intros f []. Qed.

Lemma force_typed N : typed sw_empty N ∅ hc_empty Δcx (∅, None) ecx Ucx (Some 1).
Proof.
  assert (Ucx = sinst_ty (slist []) (ty_inst [] Ucx)) as E by reflexivity.
  unfold ecx. rewrite E. change (Some 1) with (fadd (Some 0) (fadd (Some 1) (Some 0))).
  eapply (e_force_at _ _ _ _ _ _ _ 0 0 Cnil None (Some 0) Ucx [] []); [done|apply hold_cnil|done| |done|].
  - split; [split; constructor|]. intros _. constructor.
  - apply e_var. split; [done|]. intros [|y] σ Hne Hy; [done|]. destruct y; discriminate.
Qed.

Theorem let_force_typed N : typed sw_empty N ∅ hc_empty Δcx (∅, None) (ELet ecx (Var 0)) TUnit (Some 1).
Proof.
  change (Some 1) with (fadd (Some 1) (Some 0)).
  eapply (e_let _ _ ∅ ∅ ∅ ∅ _ Δcx Δcx [None] [None]); [shelve|..].
  - split; [apply map_disjoint_empty_r|by rewrite map_union_empty].
  - repeat constructor.
  - change (tenv_heads ∅ ∪ lenv_heads [None]) with (tenv_heads ∅ ∪ ∅).
    rewrite tenv_heads_empty', (right_id_L ∅ (∪)).
    change (lenv_bot [None]) with false. rewrite sf_unionb_nil. apply force_typed.
  - apply thage_nil'.
  - repeat constructor.
  - eapply (e_open_ex _ _ _ _ _ _ _ 0 LBot 1 Cnil TUnit TUnit); [done|by intros []| |].
    + intros z y (_ & _ & [[Hf _]|(v & u & [Hf _] & _)]); destruct Hf.
    + apply e_var. split; [done|]. intros [|y] σ Hne Hy; [done|]. destruct y as [|y]; [discriminate|].
      destruct y; discriminate.
  Unshelve. all: exact I.
Qed.

(** *** force f types only at existentials *)

Definition box_or_ex (T : ty) : Prop :=
  (∃ Cb a c U, T = TAllP 0 (TImp LNone Cb (TAllS 0 (TBox None c U)) a) ∧ is_ex U) ∨
  (∃ Cb a c U, T = TImp LNone Cb (TAllS 0 (TBox None c U)) a ∧ is_ex U) ∨
  (∃ c U, T = TAllS 0 (TBox None c U) ∧ is_ex U) ∨
  (∃ c U, T = TBox None c U ∧ is_ex U) ∨ is_ex T.

Lemma is_ex_pinst σ U : is_ex U → is_ex (pinst_ty σ U).
Proof. destruct U; simpl; tauto. Qed.

Lemma is_ex_sinst σ U : is_ex U → is_ex (sinst_ty σ U).
Proof. destruct U; simpl; tauto. Qed.

Local Lemma tsub_box_l W Γ ub c U T : tsub W Γ (TBox ub c U) T → ∃ c' U', T = TBox ub c' U' ∧ teq U U'.
Proof. inversion 1; subst. eauto. Qed.
Local Lemma tsub_alls_l W Γ k U T : tsub W Γ (TAllS k U) T → ∃ U', T = TAllS k U' ∧ tsub W Γ U U'.
Proof. inversion 1; subst. eauto. Qed.
Local Lemma tsub_imp_l W Γ lb C U a T :
  tsub W Γ (TImp lb C U a) T → ∃ U' a', T = TImp lb C U' a' ∧ tsub W (hc_open 0 C Γ) U U'.
Proof. inversion 1; subst. eauto. Qed.
Local Lemma tsub_allp_l W Γ m U T :
  tsub W Γ (TAllP m U) T → ∃ U', T = TAllP m U' ∧ tsub W (hc_open m bcs_true Γ) U U'.
Proof. inversion 1; subst. eauto. Qed.

Local Ltac abs_absurd :=
  match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; destruct H end.

Lemma eqT_is_ex ρ T U : eqT ρ T U → is_ex T → is_ex U.
Proof. destruct T, U; simpl; tauto. Qed.

Lemma tsub_is_ex W Γ T U : tsub W Γ T U → is_ex T → is_ex U.
Proof. destruct 1; simpl; tauto. Qed.

Local Lemma tsub_boxish W Γ c U T : tsub W Γ (TBox None c U) T → is_ex U →
  ∃ c' U', T = TBox None c' U' ∧ is_ex U'.
Proof.
  intros (c' & U' & -> & Hq)%tsub_box_l HU. exists c', U'. split; [done|].
  unfold teq in Hq. by eapply eqT_is_ex.
Qed.

Lemma var_box_types W N Θ Γ F T c :
  typed W N Θ Γ Δcx F (Var 0) T c → box_or_ex T.
Proof.
  remember (Var 0) as e0 eqn:He. remember Δcx as Δ0 eqn:HΔ.
  induction 1; try discriminate; try abs_absurd.
  - subst Δ. injection He as ->. destruct H as [Hx _]. simpl in Hx. injection Hx as <-.
    left. eexists _, None, (Some 0), Ucx. done.
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & -> & HU)|[(Cb & a0 & c0 & U & -> & HU)
      |[(c0 & U & -> & HU)|[(c0 & U & -> & HU)|Hx]]]].
    + apply tsub_allp_l in H0 as (U1 & -> & G1). apply tsub_imp_l in G1 as (U2 & a1 & -> & G2).
      apply tsub_alls_l in G2 as (U3 & -> & G3). destruct (tsub_boxish _ _ _ _ _ G3 HU) as (c1 & U4 & -> & HU4).
      left. by eexists _, _, _, _.
    + apply tsub_imp_l in H0 as (U2 & a1 & -> & G2).
      apply tsub_alls_l in G2 as (U3 & -> & G3). destruct (tsub_boxish _ _ _ _ _ G3 HU) as (c1 & U4 & -> & HU4).
      right; left. by eexists _, _, _, _.
    + apply tsub_alls_l in H0 as (U3 & -> & G3). destruct (tsub_boxish _ _ _ _ _ G3 HU) as (c1 & U4 & -> & HU4).
      right; right; left. by eexists _, _.
    + destruct (tsub_boxish _ _ _ _ _ H0 HU) as (c1 & U4 & -> & HU4).
      right; right; right; left. by eexists _, _.
    + right; right; right; right. by eapply tsub_is_ex.
  - by right; right; right; right.
  - exfalso. subst Δ. destruct i as [|[|i]]; simpl in H; try discriminate.
    injection H as <-. revert H0. unfold Bcx. intros H0. inversion H0.
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & E & HU)|[(Cb & a0 & c0 & U & E & HU)
      |[(c0 & U & E & HU)|[(c0 & U & E & HU)|Hx]]]]; try discriminate; [|destruct Hx].
    injection E as -> ->. right; left. unfold ty_inst. cbn [pinst_ty lb_map].
    eexists _, _, _, _. split; [reflexivity|by apply is_ex_pinst].
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & E & HU)|[(Cb & a0 & c0 & U & E & HU)
      |[(c0 & U & E & HU)|[(c0 & U & E & HU)|Hx]]]]; try discriminate; [|destruct Hx].
    injection E as -> ->. right; right; right; left. cbn [sinst_ty].
    eexists _, _. split; [reflexivity|by apply is_ex_sinst].
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & E & HU)|[(Cb & a0 & c0 & U & E & HU)
      |[(c0 & U & E & HU)|[(c0 & U & E & HU)|Hx]]]]; try discriminate; [|destruct Hx].
    injection E as -> -> -> ->. right; right; left. by eexists _, _.
  - by right; right; right; right.
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & E & HU)|[(Cb & a0 & c0 & U & E & HU)
      |[(c0 & U & E & HU)|[(c0 & U & E & HU)|Hx]]]]; try discriminate; destruct Hx.
  - destruct (IHtyped He HΔ) as [(Cb & a0 & c0 & U & E & HU)|[(Cb & a0 & c0 & U & E & HU)
      |[(c0 & U & E & HU)|[(c0 & U & E & HU)|Hx]]]]; try discriminate; destruct Hx.
Qed.

Theorem force_types_ex W N Θ Γ F T c : typed W N Θ Γ Δcx F ecx T c → is_ex T.
Proof.
  remember ecx as e0 eqn:He. remember Δcx as Δ0 eqn:HΔ.
  induction 1; try discriminate; try abs_absurd.
  - injection He as ->. subst Δ.
    match goal with Hv : typed _ _ _ _ _ _ (Var 0) _ _ |- _ =>
      destruct (var_box_types _ _ _ _ _ _ _ Hv) as [(Cb & a1 & c1 & U1 & E & HU)|[(Cb & a1 & c1 & U1 & E & HU)
        |[(c1 & U1 & E & HU)|[(c1 & U1 & E & HU)|Hx]]]] end;
      try discriminate; [|done].
    injection E as -> -> ->. done.
  - eapply tsub_is_ex; [exact H0|by apply IHtyped].
  - done.
  - exfalso. subst Δ. destruct i as [|[|i]]; simpl in H; try discriminate.
    injection H as <-. revert H0. unfold Bcx. intros H0. inversion H0.
  - destruct (IHtyped He HΔ).
  - destruct (IHtyped He HΔ).
  - destruct (IHtyped He HΔ).
  - done.
  - destruct (IHtyped He HΔ).
  - destruct (IHtyped He HΔ).
Qed.

(** The converse of [let_intro] fails. *)
Theorem let_var_counter N :
  typed sw_empty N ∅ hc_empty Δcx (∅, None) (ELet ecx (Var 0)) TUnit (Some 1) ∧
  ∀ Θ c, ¬ typed sw_empty N Θ hc_empty Δcx (∅, None) ecx TUnit c.
Proof.
  split; [apply let_force_typed|]. intros Θ c H. exact (force_types_ex _ _ _ _ _ _ _ H).
Qed.

(** The setting of [let_elim]: Δ holds no existential and is contractive. *)
Lemma Δcx_noex : lenv_noex Δcx.
Proof. intros [|i] T Hi; simpl in Hi; [injection Hi as <-; simpl; tauto|destruct i; discriminate]. Qed.

Lemma Δcx_contr : lenv_contr Δcx.
Proof. intros [|i] T Hi; simpl in Hi; [injection Hi as <-; done|destruct i; discriminate]. Qed.
