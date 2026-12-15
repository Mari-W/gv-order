(** * rx-chain with finite constraints (retype-finite, 2026-12-15)

    The program [rc_main] of examples/Descent.v, the same term as in
    examples/RxChain.v, retyped after .claude/notes/redesign/
    constraint-theory-2026-12-15.md, section 1.2. RxChain.v creates c at
    the field ι·0 by E-At and recurses at (ι·0)‾, an old point, so its
    box hypothesis is the infinite family H(ι) over all field paths.
    Here c is created at a fresh base π_c by E-Fresh, and the child
    forces the box at π_c‾, a new point. Every constraint is finite.

      box precondition   ∅
      Φ_c = {π_c ≺ ῑ}                                        env [ι]
      Φ_d = {π_d ≺ y, π_d⁺ ≺ y | y ∈ {ῑ, π_c‾, π_c}}        env [ι, π_c]
      laws of main       ∅

    Every fact of Φ_c and Φ_d leaves its new tree, so neither has a
    bridge, and program order alone is acyclic on the new tree
    ([exit_acyc]).

    - [rcf_dftyped]      : main types at N = ∞ over the empty world.
    - [rcf_term]         : P-Term types the closed program.
    - [rcf_deadlock_free]: the program is deadlock free, without
                           excluded middle. *)

From GV Require Export examples.Descent examples.GenNew.
From GV Require Import examples.ForkJoin examples.RxChain.

(** ** Constraints whose facts all leave the new tree *)

Lemma exit_acyc W Γ C :
  (∀ x y, cfact C x y → in_tree0 x ∧ ¬ in_tree0 y) → acyc_new W Γ C.
Proof.
  intros HC. split.
  - intros x _ Hc. apply rc_po_lt in Hc; [lia|]. intros u v Hf _ Hv. exact (proj2 (HC u v Hf) Hv).
  - apply cons_open_1. intros z y (Hz & _ & [Hf|(v & u & Hf & _)]); exfalso; apply Hz; exact (proj1 (HC _ _ Hf)).
Qed.

(** The empty constraint: the box precondition and the laws of main. *)
Lemma true_acyc W Γ : acyc_new W Γ bcs_true.
Proof. apply exit_acyc. intros x y [[] _]. Qed.

Lemma hold_btrue W Γ xs : hold_at W Γ bcs_true xs.
Proof. intros x y (g & (f & [] & _) & _). Qed.

(** Constraints with entries and exits but no fact inside the new tree.
    A bridge enters at v and leaves at u. When no exit source u lies at
    or above an entry target v by program order, there is no bridge. *)
Lemma rtc_po_le C v u : (∀ x y, cfact C x y → in_tree0 x → in_tree0 y → False) →
  rtc (new_step C) v u → v = u ∨ pt_off v < pt_off u.
Proof.
  intros HC H. destruct H as [|v w u Hs Hr]; [by left|right].
  apply (rc_po_lt C v u HC). apply (tc_rtc_r _ w); [by apply tc_once|exact Hr].
Qed.

Lemma noint_acyc W Γ C :
  (∀ x y, cfact C x y → in_tree0 x ∨ in_tree0 y) →
  (∀ x y, cfact C x y → in_tree0 x → in_tree0 y → False) →
  (∀ z v u y, cfact C z v → in_tree0 v → cfact C u y → in_tree0 u → v ≠ u ∧ pt_off u ≤ pt_off v) →
  acyc_new W Γ C.
Proof.
  intros Hio Hin Hb. split.
  - intros x _ Hc. apply rc_po_lt in Hc; [lia|exact Hin].
  - apply cons_open_1. intros z y (Hz & Hy & [Hf|(v & u & Hf1 & Hv & Hr & Hf2)]); exfalso.
    + by destruct (Hio z y Hf).
    + destruct (Hb z v u y Hf1 Hv Hf2 (rtc_new_step_tree C v u Hv Hr)) as [Hne Hle].
      destruct (rtc_po_le C v u Hin Hr) as [E|Hlt]; [exact (Hne E)|lia].
Qed.

(** ** The constraints of c and d

    Φ_c: variable 0 is π_c, variable 1 is ι. *)

Definition rcc_P (g : fact) : Prop := g = FLt (pvar 0) (pvar 1)‾.
Definition rcc_C : bcs := BCs [ρ] rcc_P.

Lemma rcc_acyc W Γ : acyc_new W Γ rcc_C.
Proof.
  apply exit_acyc. intros x y [Hf _]. hnf in Hf. injection Hf as -> ->.
  unfold in_tree0. cbn. split; [done|congruence].
Qed.

(** Φ_d: variable 0 is π_d, variable 1 is ι, variable 2 is π_c. *)
Definition rcd_P (g : fact) : Prop :=
  g = FLt (pvar 0) (pvar 1)‾ ∨ g = FLt (pvar 0) (pvar 2)‾ ∨ g = FLt (pvar 0) (pvar 2) ∨
  g = FLt (pvar 0)⁺ (pvar 1)‾ ∨ g = FLt (pvar 0)⁺ (pvar 2)‾ ∨ g = FLt (pvar 0)⁺ (pvar 2).
Definition rcd_C : bcs := BCs (pvar 1 :: pvar 0 :: []) rcd_P.

Lemma rcd_acyc W Γ : acyc_new W Γ rcd_C.
Proof.
  apply exit_acyc. intros x y [Hf _]. hnf in Hf.
  unfold in_tree0. destruct Hf as [E|[E|[E|[E|[E|E]]]]]; injection E as -> ->; cbn; split; congruence.
Qed.

(** ** The box *)

Definition rcf_box : ty := tbox 1 0 bcs_true None None rc_arr.

Lemma rcf_box_shift n :
  lenv_pinst (pshift 1) (Some rcf_box :: nones n) = Some rcf_box :: nones n.
Proof. unfold lenv_pinst. rewrite fmap_cons, fmap_replicate. reflexivity. Qed.

(** The recursive call at any point: the precondition is empty. *)
Lemma rcf_force_var W Γ Δ F i x :
  Δ !! i = Some (Some rcf_box) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess SEnd x None tinf) TUnit None).
Proof.
  intros Hi Hs. rewrite <-rc_arr_inst, <-(sinst_nil (ty_inst [x] rc_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
  by eapply d_var'.
Qed.

Section fbody.
  Context (W : sworld) (Γ : hctx).
  Local Definition Γb : hctx := hc_open 1 bcs_true Γ.
  Local Definition Γc : hctx := hc_open 1 rcc_C Γb.
  Local Definition Γd : hctx := hc_open 1 rcd_C Γc.

  Lemma rcf_in_c : (bcs_inst (pshift 1) (bcs_inst (pshift 1) rcc_C), pt_inst (pshift 1) <$> ids 1) ∈ hc_hyps Γd.
  Proof. apply in_open_old, in_open_new. Qed.

  Ltac rcd_fact1 s y :=
    eapply (slt_hyp_env _ _ _ _ (FLt s y));
      [apply in_open_new|disj_tac|cbn; lia|reflexivity].
  Ltac rcd_fact s :=
    first [ rcd_fact1 s (pvar 1)‾ | rcd_fact1 s (pvar 2)‾ | rcd_fact1 s (pvar 2) ].

  Lemma rcf_body_typed n :
    dftyped W ∅ Γb (Some (TSess SEnd ρ None tinf) :: Some rcf_box :: nones n)
      (∅, None) rc_body TUnit.
  Proof.
    unfold rc_body, let_new.
    (* c at a fresh base π_c, with Φ_c *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ rcc_C SEnd None None tinf tinf); [apply spare_unl; spare_tac|apply rcc_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply rcc_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rcf_box) = Some rcf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γc.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* d at a fresh base π_d, with Φ_d *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { apply (d_new_acyc _ _ _ _ rcd_C rc_Sd None None tinf tinf); [apply spare_unl; spare_tac|apply rcd_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply rcd_acyc|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rcf_box) = Some rcf_box) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert].
    fold Γd.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* spawn (λ_. recvclose d′) *)
    eapply d_letu; [apply tsplit_empty
      |lsplit_tac (ESpawn (Lam (LetU (Var 0) (LetP (ERecv (Var 1)) (LetU (Var 1) (EClose (Var 0))))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
      - eapply d_recv with (x := (pvar 0)‾) (m := 0) (T := TUnit) (S0 := dual rc_Sd);
          [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
        apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      - eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
        { eapply d_var'; [reflexivity|]. spare_tac. }
        eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [by left|apply ub_below_empty|].
        eapply d_var'; [reflexivity|]. spare_tac. }
    (* close (send ⟨∗, d⟩) *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (ESend (Pair EUnit (Var 1)))) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy;
          rcd_fact ((pvar 0)⁺).
      - eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := rc_Sd);
          [done|exact I|done|cbn; set_solver| |].
        + apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy;
            rcd_fact (pvar 0).
        + eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 1)
                         |apply d_unit'; spare_tac|eapply d_var'; [reflexivity|spare_tac]]. }
    (* spawn (λ_. (force f) c′), at the new point π_c‾ *)
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4))))) EUnit| |].
    { apply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 8)) EUnit|done| |].
      + apply rcf_force_var; [reflexivity|spare_tac].
      + eapply d_var'; [reflexivity|]. spare_tac. }
    (* close c, which asks π_c ≺ ῑ (Φ_c); close w *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 4)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := pvar 1); [by left| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        eapply (slt_hyp_env _ _ _ _ (FLt (pvar 0) (pvar 1)‾));
          [apply rcf_in_c|reflexivity|cbn; lia|reflexivity].
      - eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := pvar 2); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
    Unshelve. all: first [exact I|exact None|exact tinf].
  Qed.
End fbody.

Lemma rcf_typed W Γ n F : dftyped W ∅ Γ (nones n) F rc_grow rcf_box.
Proof.
  eapply d_box_tbox.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { cbn [tcontr]. repeat (apply Is_true_andb; split); done. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil, rcf_box_shift.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { done. }
  apply rcf_body_typed.
Unshelve. all: exact I.
Qed.

(** ** main, with no laws *)

Definition Γrcf : hctx := hc_open 1 bcs_true hc_empty.

Lemma rcf_force W n F :
  dftyped W ∅ Γrcf (nones n) F (EForce rc_grow) (TLolli UTop LNone None (TSess SEnd ρ None tinf) TUnit None).
Proof.
  rewrite <-rc_arr_inst, <-(sinst_nil (ty_inst [ρ] rc_arr)).
  eapply d_force_at with (C := bcs_true) (ub := None) (c := None);
    [done|apply hold_btrue|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|apply rcf_typed].
Unshelve. all: exact I.
Qed.

Theorem rcf_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) rc_main TUnit.
Proof.
  unfold rc_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { apply (d_new_acyc _ _ _ _ bcs_true SEnd None None tinf tinf);
      [apply spare_unl; spare_tac|apply true_acyc|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply true_acyc|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γrcf.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty
                 |lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 1))))) EUnit| |].
  - apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce rc_grow) EUnit|done| |].
    + apply (rcf_force _ 3).
    + eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** P-Term types the closed program over the empty world. *)
Theorem rcf_term : ptyped None (khalf None) sw_empty ∅ (∅, {[+ rc_main +]}) TUnit.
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
    apply rcf_dftyped.
  - apply sw_empty_wok.
Qed.

(** rx-chain is deadlock free with finite constraints, without excluded
    middle. *)
Theorem rcf_deadlock_free : deadlock_free (∅, {[+ rc_main +]}).
Proof. exact (soundness _ _ TUnit rcf_term). Qed.
