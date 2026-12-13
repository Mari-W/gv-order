(** * The fork-join worker as a plain box over a ∀-typed λ (2026-12-13)

    E-Box concludes at ∀ιs. (C ⇒ ∀αs. □^u U), and the question of
    .claude/notes/redesign/bounds-per-former-2026-12-13.md is whether
    the quantifier prefix outside the box earns its place, or whether a
    box could conclude at □^u U with the quantifiers added by E-Gen. The
    recursive examples force the self reference f at another instance
    of ιs, so f needs a polymorphic type inside the body. One way to get
    it without a prefix on the box is to put the quantifiers inside the
    box, over the λ, and type the body by E-Gen-Pt and E-Gen-Imp.

    This file carries that out for the recursive fork-join worker [wkr]
    of examples/ForkJoin.v, with the same term. The worker gets the type

      wkr_in = □ (∀ι. (H(ι) ⇒ Close@ι ⊸^⊤ ∗))

    a box with no binders (the notation [tbox 0 0 C0], instantiated at
    the empty lists) over a λ generalized in its point. The recursive
    call forces f, instantiates the ∀ at (ι·κ)‾ and discharges H there
    by descent, where ForkJoin.v instantiates the box type at (ι·κ)‾
    and then forces. Main forces, instantiates at ρ‾ and discharges H
    from the laws of the creation.

    - [wkr_in_typed]: the worker at [wkr_in], in the deadlock-free
      judgment.
    - [fjr_in_dftyped]: main types with this worker, the same statement
      as [fjr_dftyped]. *)

From GV Require Export examples.ForkJoin.

(** ** The type *)

Definition C0 : bcs := bcs_of (λ _, False).

Lemma C0_hold W Γ : hold_at W Γ C0 [].
Proof. intros x y (g0 & (f & Hf & _) & _). done. Qed.

(** ∀ι. (H(ι) ⇒ Close@ι ⊸^⊤ ∗), the result of the box. *)
Definition wkr_U : ty := TAllP 1 (TImp LNone (bcs_bind 1 fjr_H) wkr_arr None).

(** □ wkr_U, and the same box under the empty quantifiers of E-Box. *)
Definition wkr_bx : ty := TBox None None wkr_U.
Definition wkr_in : ty := tbox 0 0 C0 None None wkr_U.

(** Both types are closed, so every point instantiation fixes them. *)
Lemma wkr_bx_pinst σ : pinst_ty σ wkr_bx = wkr_bx.
Proof. reflexivity. Qed.

Lemma wkr_in_pinst σ : pinst_ty σ wkr_in = wkr_in.
Proof. reflexivity. Qed.

Lemma wkr_bx_inst : sinst_ty (slist []) (ty_inst [] wkr_bx) = wkr_bx.
Proof. rewrite sinst_nil. apply wkr_bx_pinst. Qed.

Lemma wkr_in_shift σ n :
  lenv_pinst σ (Some wkr_in :: nones n) = Some wkr_in :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

(** ** The context of the body

    E-Box opens the empty constraint at no variable, E-Gen-Pt opens
    one variable, and E-Gen-Imp states H at it. *)
Definition Γin (Γ : hctx) : hctx :=
  hc_open 0 (bcs_bind 1 fjr_H) (hc_open 1 bcs_true (hc_open 0 C0 Γ)).

Lemma Γin_in Γ : (bcs_inst (pshift 0) (bcs_bind 1 fjr_H), ids 0) ∈ hc_hyps (Γin Γ).
Proof. unfold Γin, hc_open. simpl. apply elem_of_app. right. by left. Qed.

Lemma ρ_root : pt_root ρ = NVar 0.
Proof. reflexivity. Qed.

(** A fact of H at ι holds in the body context. *)
Lemma Γin_fact W Γ u v : fjH ρ (FLt u v) → slt W (Γin Γ) u v.
Proof.
  intros Hf. destruct (fjH_root ρ u v Hf) as [Hu Hv]. pose proof ρ_root as Hρ.
  apply fl_h. exists (bcs_inst (pshift 0) (bcs_bind 1 fjr_H)), (ids 0). split; [apply Γin_in|].
  apply bcs_at_iff. exists (FLt u v). split; [exact Hf|]. split.
  - split; apply pn_vb_root0; [change (pt_root u = NVar 0)|change (pt_root v = NVar 0)]; congruence.
  - cbn [fact_map].
    change (ids 0 ++ bc_env (bcs_inst (pshift 0) (bcs_bind 1 fjr_H))) with [ρ].
    by rewrite !pt_inst_id0 by congruence.
Qed.

(** H at (ι·κ)‾ from H at ι, by descent. *)
Lemma Γin_desc_hold W Γ κ : hold_at W (Γin Γ) fjr_H [(ρ·κ)‾].
Proof.
  apply hold_at_nil. intros f Hf _.
  pose proof (fjH_inst (plist [(ρ·κ)‾]) ρ f Hf) as H.
  assert (pt_inst (plist [(ρ·κ)‾]) ρ = (ρ·κ)‾) as E by (rewrite pt_inst_pvar_at; reflexivity).
  rewrite E in H. apply fjH_desc in H.
  destruct (fact_map (pt_inst (plist [(ρ·κ)‾])) f) as [u v]. by apply Γin_fact.
Qed.

(** ** The recursive call

    force f, then E-Inst-Pt at x and E-Inst-Imp with H at x. The box
    variable carries the empty quantifiers of E-Box, instantiated first. *)
Lemma wkr_in_force_var W Γ Δ F i x :
  Δ !! i = Some (Some wkr_in) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  hold_at W Γ fjr_H [x] →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess SEnd x None tinf) TUnit None).
Proof.
  intros Hi Hs HC. rewrite <-wkr_arr_inst.
  eapply (d_instc _ _ _ _ _ _ LNone (bcs_inst (plist [x]) (bcs_bind 1 fjr_H)) _ None).
  { exact (hold_at_bind W Γ 1 fjr_H [x] eq_refl HC). }
  change (TImp LNone (bcs_inst (plist [x]) (bcs_bind 1 fjr_H)) (ty_inst [x] wkr_arr) None)
    with (ty_inst [x] (TImp LNone (bcs_bind 1 fjr_H) wkr_arr None)).
  eapply d_instp; [reflexivity|].
  eapply d_force with (ub := None) (c := None); [exact I|].
  pose proof (d_inst W ∅ Γ Δ F (Var i) LNone 0 0 C0 wkr_bx None [] [] eq_refl (C0_hold W Γ) eq_refl
    (conj (conj (Forall_nil _) (Forall_nil _)) (λ _, Forall_nil _))
    (d_var' W Γ Δ F i wkr_in Hi Hs)) as H.
  rewrite wkr_bx_inst in H. exact H.
Qed.

(** ** The body, as in ForkJoin.v with the new force and the new facts *)
Lemma wkr_in_body W Γ n :
  dftyped W ∅ (Γin Γ) (Some (TSess SEnd ρ None tinf) :: Some wkr_in :: nones n)
    (∅, None) wkr_body TUnit.
Proof.
  unfold wkr_body.
  eapply d_letp; [apply tsplit_empty|lsplit_tac ENew EUnit| |].
  { apply (d_new_fld _ _ _ _ ρ 0 SEnd); [apply spare_unl; spare_tac|contr_tac]. }
  eapply d_letp; [apply tsplit_empty|lsplit_tac ENew EUnit| |].
  { apply (d_new_fld _ _ _ _ ρ 1 SEnd); [apply spare_unl; spare_tac|contr_tac]. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 6)) (Var 3))))) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [apply tsplit_empty|lsplit_tac (EForce (Var 6)) EUnit|done| |].
    + apply wkr_in_force_var; [reflexivity|spare_tac|apply Γin_desc_hold].
    + eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 6)) (Var 1))))) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [apply tsplit_empty|lsplit_tac (EForce (Var 6)) EUnit|done| |].
    + apply wkr_in_force_var; [reflexivity|spare_tac|apply Γin_desc_hold].
    + eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 3)) EUnit| |].
  { eapply d_close with (S0 := SEnd) (x := ρ·0); [by left| |].
    - cbn [lenv_bot hbot orb]. rewrite lenv_bot_nones. cbn [sf_unionb].
      split_and!; [|done]. intros y Hy. cbn [fst] in Hy. heads_simpl Hy.
      destruct Hy as [[]|[[]|[->|[->|[[]|[]]]]]]; apply Γin_fact;
        [left; left; reflexivity|left; right; left; reflexivity].
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 1)) EUnit| |].
  { eapply d_close with (S0 := SEnd) (x := ρ·1); [by left| |].
    - cbn [lenv_bot hbot orb]. rewrite lenv_bot_nones. cbn [sf_unionb].
      split_and!; [|done]. intros y Hy. cbn [fst] in Hy. heads_simpl Hy.
      destruct Hy as [[]|[[]|[->|[[]|[]]]]].
      apply Γin_fact. left; right; right; reflexivity.
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_close with (S0 := SEnd) (x := ρ); [by left|apply ub_below_empty|].
  eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact None|exact tinf].
Qed.

(** ** The box

    E-Box with no binders, then E-Gen-Pt and E-Gen-Imp on the λ. *)
Lemma wkr_in_typed W Γ n F : dftyped W ∅ Γ (nones n) F wkr wkr_in.
Proof.
  eapply d_box.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil.
  change (tbox 0 0 C0 None None wkr_U) with wkr_in. rewrite wkr_in_shift.
  apply d_genp; [done|].
  rewrite tenv_pinst_empty, wkr_in_shift.
  apply d_genc; [done|apply lb_below_none; spare_tac|].
  rewrite tenv_pinst_empty, wkr_in_shift.
  eapply d_abs.
  { apply lb_below_none. spare_tac. }
  { done. }
  apply wkr_in_body.
Qed.

(** ** Main

    force wkr, E-Inst-Pt at ρ‾ and E-Inst-Imp with H at ρ‾ from the laws. *)
Lemma wkr_in_force W n F :
  dftyped W ∅ Γr (nones n) F (EForce wkr) (TLolli UTop LNone None (TSess SEnd ρ‾ None tinf) TUnit None).
Proof.
  rewrite <-wkr_arr_inst.
  assert (hold_at W Γr fjr_H [ρ‾]) as HC.
  { apply hold_at_nil. intros f Hf _.
    pose proof (fjH_inst (plist [ρ‾]) ρ f Hf) as H.
    assert (pt_inst (plist [ρ‾]) ρ = ρ‾) as E by (rewrite pt_inst_pvar_at; reflexivity).
    rewrite E in H.
    destruct (fact_map (pt_inst (plist [ρ‾])) f) as [u v]. by apply fjr_law. }
  eapply (d_instc _ _ _ _ _ _ LNone (bcs_inst (plist [ρ‾]) (bcs_bind 1 fjr_H)) _ None).
  { exact (hold_at_bind W Γr 1 fjr_H [ρ‾] eq_refl HC). }
  change (TImp LNone (bcs_inst (plist [ρ‾]) (bcs_bind 1 fjr_H)) (ty_inst [ρ‾] wkr_arr) None)
    with (ty_inst [ρ‾] (TImp LNone (bcs_bind 1 fjr_H) wkr_arr None)).
  eapply d_instp; [reflexivity|].
  eapply d_force with (ub := None) (c := None); [exact I|].
  pose proof (d_inst W ∅ Γr (nones n) F wkr LNone 0 0 C0 wkr_bx None [] [] eq_refl (C0_hold W Γr) eq_refl
    (conj (conj (Forall_nil _) (Forall_nil _)) (λ _, Forall_nil _))
    (wkr_in_typed W Γr n F)) as H.
  rewrite wkr_bx_inst in H. exact H.
Qed.

(** The same statement as [fjr_dftyped], through [wkr_in]. *)
Theorem fjr_in_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) fjr_main TUnit.
Proof.
  unfold fjr_main, let_new.
  eapply d_let; [apply tsplit_empty|apply lsplit_nil| |].
  { apply (d_new_acyc _ _ _ _ (bcs_of fjr_L) SEnd None None tinf tinf);
      [apply spare_unl; spare_tac|apply fjr_acyc|contr_tac]. }
  eapply d_open with (i := 0); [reflexivity|cbn; tauto|apply cons_tree, fjr_tree_ends|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γr.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce wkr) (Var 1))))) EUnit| |].
  - apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [apply tsplit_empty|lsplit_tac (EForce wkr) EUnit|done| |].
    + apply (wkr_in_force _ 4).
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact None|exact tinf].
Qed.
