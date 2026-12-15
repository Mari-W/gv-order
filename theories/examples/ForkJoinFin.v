(** * Recursive fork-join with finite constraints (retype-finite, 2026-12-15)

    The three recursive workers of examples/ForkJoin.v, retyped after
    .claude/notes/redesign/constraint-theory-2026-12-15.md, section 1.2.
    ForkJoin.v creates each child channel at a field ι·κ of the
    parameter by E-At and recurses at (ι·κ)‾, an old point, so its box
    hypotheses are infinite families over field paths. Here each child
    channel is created at a fresh base by E-Fresh and opened by E-Open,
    the child forces the box at the dual of that base, a new point, and
    every constraint is finite.

    The term changes. ForkJoin.v writes a creation in a body as
    LetP ENew e, which splits the pair at once. E-Open opens a variable
    only, so the existential of E-Fresh cannot be opened there, and with
    the same term the only placement of the creation is E-At at a point
    that already exists. The workers below write let_new e′ instead,
    ELet ENew (LetP (Var 0) e′), where e′ is e with every variable that
    is free outside the two components raised by one. The mains are
    unchanged apart from the worker they force.

      wkr   Φ1 = {π1 ≺ ῑ},  Φ2 = {π1 ≺ π2‾, π2 ≺ ῑ}
      fct   Φa = {πa⁺ ≺ ῑ}
      fib   Φa = {πa⁺ ≺ ῑ},  Φb = {πb⁺ ≺ πa‾, πb⁺ ≺ ῑ}
      box precondition ∅ and laws of main ∅ for all three

    Φ2 has the entry π1 ≺ π2‾ and the exit π2 ≺ ῑ. Program order leads
    from π2‾ only to points of larger offset, so no path of the tree
    joins them and there is no bridge ([noint_acyc]). The other
    constraints have exits only ([exit_acyc]).

    - [fjrf_dftyped], [fjrf_term], [fjrf_deadlock_free]: the worker wkr.
    - [fctf_dftyped], [fctf_term], [fctf_deadlock_free]: fact.
    - [fibf_dftyped], [fibf_term], [fibf_deadlock_free]: fibo. *)

From GV Require Export examples.ForkJoin examples.RxChainFin.

(** ** wkr *)

(** Φ2: variable 0 is π2, variable 1 is π1, variable 2 is ι. *)
Definition fw2_P (g : fact) : Prop := g = FLt (pvar 1) (pvar 0)‾ ∨ g = FLt (pvar 0) (pvar 2)‾.
Definition fw2_C : bcs := BCs (pvar 0 :: pvar 1 :: []) fw2_P.

Lemma fw2_acyc W Γ : acyc_new W Γ fw2_C.
Proof.
  apply noint_acyc.
  - intros x y [Hf _]. hnf in Hf. unfold in_tree0.
    destruct Hf as [E|E]; injection E as -> ->; cbn; [right|left]; done.
  - intros x y [Hf _] Hx Hy. hnf in Hf. unfold in_tree0 in *.
    destruct Hf as [E|E]; injection E as -> ->; cbn in *; congruence.
  - intros z v u y [Hf1 _] Hv [Hf2 _] Hu. hnf in Hf1, Hf2. unfold in_tree0 in *.
    destruct Hf1 as [E1|E1]; injection E1 as -> ->; cbn in Hv; [|congruence].
    destruct Hf2 as [E2|E2]; injection E2 as -> ->; cbn in Hu; [congruence|].
    split; [intros E; apply (f_equal pt_pol) in E; cbn in E; congruence|cbn; lia].
Qed.

Definition wkrf_body : expr :=
  let_new (let_new
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4)))))
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 1)))))
    (LetU (EClose (Var 4))
    (LetU (EClose (Var 1))
          (EClose (Var 6))))))).

Definition wkrf : expr := EBox (Lam wkrf_body).

Definition fjrf_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce wkrf) (Var 1))))) (EClose (Var 1))).

Definition wkrf_box : ty := tbox 1 0 bcs_true None None wkr_arr.

Lemma wkrf_box_shift n :
  lenv_pinst (pshift 1) (Some wkrf_box :: nones n) = Some wkrf_box :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

Lemma wkrf_force_var W Γ Δ F i x :
  Δ !! i = Some (Some wkrf_box) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess SEnd x None tinf) TUnit None).
Proof.
  intros Hi Hs. rewrite <-wkr_arr_inst, <-(sinst_nil (ty_inst [x] wkr_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
  by eapply d_var'.
Qed.

(** A fact of a hypothesis of Γ, given as s ≺ y in the variables of C. *)
Ltac hypf Hin s y :=
  eapply (slt_hyp_env _ _ _ _ (FLt s y)); [apply Hin|disj_tac|cbn; lia|reflexivity].

Section fworker.
  (** The body over any context Γw, so that examples/BoxInsideFin.v
      can reuse the facts [fw_in1] and [fw_in2]. *)
  Context (W : sworld) (Γw : hctx).
  Local Definition Γ1 : hctx := hc_open 1 rcc_C Γw.
  Local Definition Γ2 : hctx := hc_open 1 fw2_C Γ1.

  Lemma fw_in1 : (bcs_inst (pshift 1) (bcs_inst (pshift 1) rcc_C), pt_inst (pshift 1) <$> ids 1) ∈ hc_hyps Γ2.
  Proof. apply in_open_old, in_open_new. Qed.
  Lemma fw_in2 : (bcs_inst (pshift 1) fw2_C, ids 1) ∈ hc_hyps Γ2.
  Proof. apply in_open_new. Qed.

  Ltac fwf := first [ hypf fw_in1 (pvar 0) (pvar 1)‾
                    | hypf fw_in2 (pvar 1) (pvar 0)‾ | hypf fw_in2 (pvar 0) (pvar 2)‾ ].

  Lemma wkrf_body_typed n :
    dftyped W ∅ Γw (Some (TSess SEnd ρ None tinf) :: Some wkrf_box :: nones n)
      (∅, None) wkrf_body TUnit.
  Proof.
    unfold wkrf_body, let_new.
    (* c1 at a fresh base π1, with Φ1 *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ rcc_C SEnd None None tinf tinf); [apply spare_unl; spare_tac|apply rcc_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply rcc_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some wkrf_box) = Some wkrf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γ1.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* c2 at a fresh base π2, with Φ2 *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ fw2_C SEnd None None tinf tinf); [apply spare_unl; spare_tac|apply fw2_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply fw2_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some wkrf_box) = Some wkrf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γ2.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* the children force the box at π1‾ and π2‾ *)
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply wkrf_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 1))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply wkrf_force_var; [reflexivity|spare_tac].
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
End fworker.

Lemma wkrf_typed W Γ n F : dftyped W ∅ Γ (nones n) F wkrf wkrf_box.
Proof.
  eapply d_box_tbox.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil, wkrf_box_shift.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { done. }
  apply wkrf_body_typed.
Unshelve. all: exact I.
Qed.

(** main, with no laws. *)
Definition Γfin : hctx := hc_open 1 bcs_true hc_empty.

Lemma wkrf_force W n F :
  dftyped W ∅ Γfin (nones n) F (EForce wkrf) (TLolli UTop LNone None (TSess SEnd ρ‾ None tinf) TUnit None).
Proof.
  rewrite <-wkr_arr_inst, <-(sinst_nil (ty_inst [ρ‾] wkr_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|apply wkrf_typed].
Unshelve. all: exact I.
Qed.

Theorem fjrf_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) fjrf_main TUnit.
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
    + apply (wkrf_force _ 4).
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem fjrf_term : ptyped None (khalf None) sw_empty ∅ (∅, {[+ fjrf_main +]}) TUnit.
Proof.
  apply (p_term_half None sw_empty ∅ ∅ ∅ _ TUnit None).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - unfold chans_of. rewrite dom_empty_L. set_solver.
  - apply pfree_empty.
  - intros o e He. by rewrite lookup_empty in He.
  - set_solver.
  - assert (tenv_of (fhalf None) None ∅ ∪ ∅ = tenv_df ∅) as ->.
    { unfold tenv_of, tenv_df. by rewrite !fmap_empty, map_union_empty. }
    apply fjrf_dftyped.
  - apply sw_empty_wok.
Qed.

Theorem fjrf_deadlock_free : deadlock_free (∅, {[+ fjrf_main +]}).
Proof. exact (soundness _ _ TUnit fjrf_term). Qed.

(** ** fact *)

(** Φa: variable 0 is πa, variable 1 is ι. *)
Definition fa1_P (g : fact) : Prop := g = FLt (pvar 0)⁺ (pvar 1)‾.
Definition fa1_C : bcs := BCs [ρ] fa1_P.

Lemma fa1_acyc W Γ : acyc_new W Γ fa1_C.
Proof.
  apply exit_acyc. intros x y [Hf _]. hnf in Hf. injection Hf as -> ->.
  unfold in_tree0. cbn. split; [done|congruence].
Qed.

Definition fctf_body : expr :=
  let_new
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 5)) (Var 1)))))
    (LetP (ERecv (Var 1))
    (LetU (Var 1)
    (LetU (EClose (Var 0))
    (ELet (ESend (Pair EUnit (Var 5)))
          (EClose (Var 0))))))).

Definition fctf : expr := EBox (Lam fctf_body).

Definition fctf_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce fctf) (Var 1)))))
    (LetP (ERecv (Var 1)) (LetU (Var 1) (EClose (Var 0))))).

Definition fctf_box : ty := tbox 1 0 bcs_true None None fct_arr.

Lemma fctf_box_shift n :
  lenv_pinst (pshift 1) (Some fctf_box :: nones n) = Some fctf_box :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

Lemma fctf_force_var W Γ Δ F i x :
  Δ !! i = Some (Some fctf_box) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess Sy x None tinf) TUnit None).
Proof.
  intros Hi Hs. rewrite <-fct_arr_inst, <-(sinst_nil (ty_inst [x] fct_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
  by eapply d_var'.
Qed.

Section faworker.
  Context (W : sworld) (Γ : hctx).
  Local Definition Γfw : hctx := hc_open 1 bcs_true Γ.
  Local Definition Γfa1 : hctx := hc_open 1 fa1_C Γfw.

  Lemma fa1_in : (bcs_inst (pshift 1) fa1_C, ids 1) ∈ hc_hyps Γfa1.
  Proof. apply in_open_new. Qed.

  Lemma fctf_body_typed n :
    dftyped W ∅ Γfw (Some (TSess Sy ρ None tinf) :: Some fctf_box :: nones n)
      (∅, None) fctf_body TUnit.
  Proof.
    unfold fctf_body, let_new.
    (* a at a fresh base πa, with Φa *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ fa1_C Sa None None tinf tinf); [apply spare_unl; spare_tac|apply fa1_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply fa1_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some fctf_box) = Some fctf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γfa1.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 5)) (Var 1))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 5)) EUnit|done| |].
      + apply fctf_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    (* recv a at πa asks πa ≺ ῑ, from πa ≺ πa⁺ ≺ ῑ *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sa); [reflexivity|exact I| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        eapply sl_trans; [apply sl_po|]. hypf fa1_in ((pvar 0)⁺) ((pvar 1)‾).
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* close a at πa⁺ asks πa⁺ ≺ ῑ (Φa) *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        hypf fa1_in ((pvar 0)⁺) ((pvar 1)‾).
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 5))) EUnit| |].
    { eapply d_send with (x := pvar 1) (m := 0) (T := TUnit) (S0 := Sy);
        [reflexivity|exact I|done|cbn; set_solver| |].
      { apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 5)| |].
      - apply d_unit'. spare_tac.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
    Unshelve. all: first [exact I|exact None|exact tinf].
  Qed.
End faworker.

Lemma fctf_typed W Γ n F : dftyped W ∅ Γ (nones n) F fctf fctf_box.
Proof.
  eapply d_box_tbox.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil, fctf_box_shift.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { done. }
  apply fctf_body_typed.
Unshelve. all: exact I.
Qed.

Lemma fctf_force W n F :
  dftyped W ∅ Γfin (nones n) F (EForce fctf) (TLolli UTop LNone None (TSess Sy ρ‾ None tinf) TUnit None).
Proof.
  rewrite <-fct_arr_inst, <-(sinst_nil (ty_inst [ρ‾] fct_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|apply fctf_typed].
Unshelve. all: exact I.
Qed.

Theorem fctf_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) fctf_main TUnit.
Proof.
  unfold fctf_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { apply (d_new_acyc _ _ _ _ bcs_true Sa None None tinf tinf);
      [apply spare_unl; spare_tac|apply true_acyc|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply true_acyc|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γfin.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce fctf) (Var 1))))) EUnit| |].
  - apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce fctf) EUnit|done| |].
    + apply (fctf_force _ 4).
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := ρ) (m := 0) (T := TUnit) (S0 := Sa); [reflexivity|exact I|apply ub_below_empty|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem fctf_term : ptyped None (khalf None) sw_empty ∅ (∅, {[+ fctf_main +]}) TUnit.
Proof.
  apply (p_term_half None sw_empty ∅ ∅ ∅ _ TUnit None).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - unfold chans_of. rewrite dom_empty_L. set_solver.
  - apply pfree_empty.
  - intros o e He. by rewrite lookup_empty in He.
  - set_solver.
  - assert (tenv_of (fhalf None) None ∅ ∪ ∅ = tenv_df ∅) as ->.
    { unfold tenv_of, tenv_df. by rewrite !fmap_empty, map_union_empty. }
    apply fctf_dftyped.
  - apply sw_empty_wok.
Qed.

Theorem fctf_deadlock_free : deadlock_free (∅, {[+ fctf_main +]}).
Proof. exact (soundness _ _ TUnit fctf_term). Qed.

(** ** fibo *)

(** Φb: variable 0 is πb, variable 1 is πa, variable 2 is ι. *)
Definition fb2_P (g : fact) : Prop := g = FLt (pvar 0)⁺ (pvar 1)‾ ∨ g = FLt (pvar 0)⁺ (pvar 2)‾.
Definition fb2_C : bcs := BCs (pvar 0 :: pvar 1 :: []) fb2_P.

Lemma fb2_acyc W Γ : acyc_new W Γ fb2_C.
Proof.
  apply exit_acyc. intros x y [Hf _]. hnf in Hf.
  unfold in_tree0. destruct Hf as [E|E]; injection E as -> ->; cbn; split; congruence.
Qed.

Definition fibf_body : expr :=
  let_new (let_new
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4)))))
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 1)))))
    (LetP (ERecv (Var 1))
    (LetU (Var 1)
    (LetU (EClose (Var 0))
    (LetP (ERecv (Var 6))
    (LetU (Var 1)
    (LetU (EClose (Var 0))
    (ELet (ESend (Pair EUnit (Var 10)))
          (EClose (Var 0)))))))))))).

Definition fibf : expr := EBox (Lam fibf_body).

Definition fibf_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce fibf) (Var 1)))))
    (LetP (ERecv (Var 1)) (LetU (Var 1) (EClose (Var 0))))).

Definition fibf_box : ty := tbox 1 0 bcs_true None None fib_arr.

Lemma fibf_box_shift n :
  lenv_pinst (pshift 1) (Some fibf_box :: nones n) = Some fibf_box :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

Lemma fibf_force_var W Γ Δ F i x :
  Δ !! i = Some (Some fibf_box) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess Sy x None tinf) TUnit None).
Proof.
  intros Hi Hs. rewrite <-fib_arr_inst, <-(sinst_nil (ty_inst [x] fib_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
  by eapply d_var'.
Qed.

Section fbworker.
  Context (W : sworld) (Γ : hctx).
  Local Definition Γbw : hctx := hc_open 1 bcs_true Γ.
  Local Definition Γba : hctx := hc_open 1 fa1_C Γbw.
  Local Definition Γbb : hctx := hc_open 1 fb2_C Γba.

  Lemma fb_ina : (bcs_inst (pshift 1) (bcs_inst (pshift 1) fa1_C), pt_inst (pshift 1) <$> ids 1) ∈ hc_hyps Γbb.
  Proof. apply in_open_old, in_open_new. Qed.
  Lemma fb_inb : (bcs_inst (pshift 1) fb2_C, ids 1) ∈ hc_hyps Γbb.
  Proof. apply in_open_new. Qed.

  Ltac fbf := first [ hypf fb_ina ((pvar 0)⁺) (pvar 1)‾
                    | hypf fb_inb ((pvar 0)⁺) (pvar 1)‾ | hypf fb_inb ((pvar 0)⁺) (pvar 2)‾ ].

  Lemma fibf_body_typed n :
    dftyped W ∅ Γbw (Some (TSess Sy ρ None tinf) :: Some fibf_box :: nones n)
      (∅, None) fibf_body TUnit.
  Proof.
    unfold fibf_body, let_new.
    (* a at a fresh base πa, with Φa *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ fa1_C Sa None None tinf tinf); [apply spare_unl; spare_tac|apply fa1_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply fa1_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some fibf_box) = Some fibf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γba.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* b at a fresh base πb, with Φb *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ fb2_C Sa None None tinf tinf); [apply spare_unl; spare_tac|apply fb2_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply fb2_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some fibf_box) = Some fibf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γbb.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply fibf_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 1))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply fibf_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    (* recv b at πb, then close b at πb⁺: Φb *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sa); [reflexivity|exact I| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy;
          (eapply sl_trans; [apply sl_po|]); fbf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy; fbf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    (* recv a at πa, then close a at πa⁺: Φa *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 6)) EUnit| |].
    { eapply d_recv with (x := pvar 1) (m := 0) (T := TUnit) (S0 := Sa); [reflexivity|exact I| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy;
          (eapply sl_trans; [apply sl_po|]); fbf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 1)⁺); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy; fbf.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 10))) EUnit| |].
    { eapply d_send with (x := pvar 2) (m := 0) (T := TUnit) (S0 := Sy);
        [reflexivity|exact I|done|cbn; set_solver| |].
      { apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 10)| |].
      - apply d_unit'. spare_tac.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
    Unshelve. all: first [exact I|exact None|exact tinf].
  Qed.
End fbworker.

Lemma fibf_typed W Γ n F : dftyped W ∅ Γ (nones n) F fibf fibf_box.
Proof.
  eapply d_box_tbox.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil, fibf_box_shift.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { done. }
  apply fibf_body_typed.
Unshelve. all: exact I.
Qed.

Lemma fibf_force W n F :
  dftyped W ∅ Γfin (nones n) F (EForce fibf) (TLolli UTop LNone None (TSess Sy ρ‾ None tinf) TUnit None).
Proof.
  rewrite <-fib_arr_inst, <-(sinst_nil (ty_inst [ρ‾] fib_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|apply fibf_typed].
Unshelve. all: exact I.
Qed.

Theorem fibf_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) fibf_main TUnit.
Proof.
  unfold fibf_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { apply (d_new_acyc _ _ _ _ bcs_true Sa None None tinf tinf);
      [apply spare_unl; spare_tac|apply true_acyc|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply true_acyc|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γfin.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce fibf) (Var 1))))) EUnit| |].
  - apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce fibf) EUnit|done| |].
    + apply (fibf_force _ 4).
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := ρ) (m := 0) (T := TUnit) (S0 := Sa); [reflexivity|exact I|apply ub_below_empty|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem fibf_term : ptyped None (khalf None) sw_empty ∅ (∅, {[+ fibf_main +]}) TUnit.
Proof.
  apply (p_term_half None sw_empty ∅ ∅ ∅ _ TUnit None).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - unfold chans_of. rewrite dom_empty_L. set_solver.
  - apply pfree_empty.
  - intros o e He. by rewrite lookup_empty in He.
  - set_solver.
  - assert (tenv_of (fhalf None) None ∅ ∪ ∅ = tenv_df ∅) as ->.
    { unfold tenv_of, tenv_df. by rewrite !fmap_empty, map_union_empty. }
    apply fibf_dftyped.
  - apply sw_empty_wok.
Qed.

Theorem fibf_deadlock_free : deadlock_free (∅, {[+ fibf_main +]}).
Proof. exact (soundness _ _ TUnit fibf_term). Qed.
