(** * The fork-join worker as a plain box, with finite constraints (retype-finite, 2026-12-15)

    examples/BoxInside.v types the recursive worker [wkr] at
    □ (∀ι. (H(ι) ⇒ Close@ι ⊸^⊤ ∗)) through E-Rec and E-Box, with the
    infinite hypothesis H of examples/ForkJoin.v. The retyped worker
    [wkrf] of examples/ForkJoinFin.v creates its children by E-Fresh and
    forces itself at new points, so its precondition is empty:

      wkrf_in = □ (∀ι. (∅ ⇒ Close@ι ⊸^⊤ ∗))

    The body is [wkrf_body_typed] of ForkJoinFin.v, the term is [wkrf],
    which differs from [wkr] as ForkJoinFin.v states. Main is
    [fjrf_main], with no laws.

    - [wkrf_in_typed]  : the worker at [wkrf_in].
    - [fjrf_in_dftyped]: main types with this worker. *)

From GV Require Export examples.BoxInside examples.ForkJoinFin.

Definition wkrf_U : ty := TAllP 1 (TImp LNone (bcs_bind 1 bcs_true) wkr_arr None).
Definition wkrf_in : ty := TBox None None wkrf_U.

Lemma wkrf_in_shift σ n :
  lenv_pinst σ (Some wkrf_in :: nones n) = Some wkrf_in :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

Lemma wkrf_in_force_var W Γ Δ F i x :
  Δ !! i = Some (Some wkrf_in) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess SEnd x None tinf) TUnit None).
Proof.
  intros Hi Hs. rewrite <-wkr_arr_inst.
  eapply (d_instc _ _ _ _ _ _ LNone (bcs_inst (plist [x]) (bcs_bind 1 bcs_true)) _ None).
  { exact (hold_at_bind W Γ 1 bcs_true [x] eq_refl (hold_btrue W Γ [x])). }
  change (TImp LNone (bcs_inst (plist [x]) (bcs_bind 1 bcs_true)) (ty_inst [x] wkr_arr) None)
    with (ty_inst [x] (TImp LNone (bcs_bind 1 bcs_true) wkr_arr None)).
  eapply d_instp; [reflexivity|].
  eapply d_force with (ub := None) (c := None); [exact I|].
  exact (d_var' W Γ Δ F i wkrf_in Hi Hs).
Qed.

Ltac fwf := first [ hypf fw_in1 (pvar 0) (pvar 1)‾
                  | hypf fw_in2 (pvar 1) (pvar 0)‾ | hypf fw_in2 (pvar 0) (pvar 2)‾ ].

(** The body of ForkJoinFin.v with the box variable at [wkrf_in]. *)
Lemma wkrf_in_body W Γw n :
  dftyped W ∅ Γw (Some (TSess SEnd ρ None tinf) :: Some wkrf_in :: nones n)
    (∅, None) wkrf_body TUnit.
Proof.
    unfold wkrf_body, let_new.
    (* c1 at a fresh base π1, with Φ1 *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ rcc_C SEnd None None tinf tinf); [apply spare_unl; spare_tac|apply rcc_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply rcc_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some wkrf_in) = Some wkrf_in) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* c2 at a fresh base π2, with Φ2 *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ fw2_C SEnd None None tinf tinf); [apply spare_unl; spare_tac|apply fw2_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply fw2_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some wkrf_in) = Some wkrf_in) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* the children force the box at π1‾ and π2‾ *)
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply wkrf_in_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 1))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply wkrf_in_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    (* close c1 asks π1 ≺ π2‾ (Φ2) and π1 ≺ ῑ (Φ1) *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 4)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := pvar 1); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy; fwf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    (* close c2 asks π2 ≺ ῑ (Φ2) *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 1)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := pvar 0); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy; fwf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := pvar 2); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
    Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Lemma wkrf_in_typed W Γ n F : dftyped W ∅ Γ (nones n) F wkrf wkrf_in.
Proof.
  apply d_rec.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  apply d_box.
  { intros o [->|Ho]%elem_of_cons; [right; by exists wkrf_in|].
    apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  apply dftyped_weaken_head.
  apply d_genp; [done|].
  rewrite tenv_pinst_empty, wkrf_in_shift.
  apply d_genc; [done|apply lb_below_none; spare_tac|].
  rewrite tenv_pinst_empty, wkrf_in_shift.
  eapply d_abs; [exact I|..].
  { apply lb_below_none. spare_tac. }
  { done. }
  apply wkrf_in_body.
Qed.

Lemma wkrf_in_force W n F :
  dftyped W ∅ Γfin (nones n) F (EForce wkrf) (TLolli UTop LNone None (TSess SEnd ρ‾ None tinf) TUnit None).
Proof.
  rewrite <-wkr_arr_inst.
  eapply (d_instc _ _ _ _ _ _ LNone (bcs_inst (plist [ρ‾]) (bcs_bind 1 bcs_true)) _ None).
  { exact (hold_at_bind W Γfin 1 bcs_true [ρ‾] eq_refl (hold_btrue W Γfin [ρ‾])). }
  change (TImp LNone (bcs_inst (plist [ρ‾]) (bcs_bind 1 bcs_true)) (ty_inst [ρ‾] wkr_arr) None)
    with (ty_inst [ρ‾] (TImp LNone (bcs_bind 1 bcs_true) wkr_arr None)).
  eapply d_instp; [reflexivity|].
  eapply d_force with (ub := None) (c := None); [exact I|].
  apply wkrf_in_typed.
Qed.

Theorem fjrf_in_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) fjrf_main TUnit.
Proof.
  unfold fjrf_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { apply (d_new_acyc _ _ _ _ bcs_true SEnd None None tinf tinf);
      [apply spare_unl; spare_tac|apply true_acyc|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply true_acyc|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γfin.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce wkrf) (Var 1))))) EUnit| |].
  - apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce wkrf) EUnit|done| |].
    + apply (wkrf_in_force _ 4).
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.
