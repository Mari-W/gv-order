(** * The growing ring with finite constraints (retype-finite, 2026-12-15)

    The program [rg_main] of examples/GrowRing.v, the same term, retyped
    after .claude/notes/redesign/constraint-theory-2026-12-15.md,
    section 1.2. GrowRing.v creates a and b by E-At at the fields Y·0
    and X·1 and calls the box at (X·0, (X·1)‾) and (X·1, (Y·0)‾), old
    points, so its box constraint holds five facts at every pair
    reachable from (ι₁, ι₂), an inductive family. Here a and b are
    created at fresh bases π_a and π_b by E-Fresh, and the protocol
    changes so that the received end z sits at a new point κ:

      Sch  = µα. ?(α@x·0).Close                              GrowRing.v
      Schf = µα. ?(∃κ. C_pay ∧_{(x·0)‾} α@κ).Close           here
      C_pay = {(x·0)‾ ≺ κ‾,  κ+1 ≺ (κ·0)‾}

    with x·0 the payload point of the carrier. The term is unchanged.
    The types of ring and of main change with the protocol. The
    constraints are finite.

      P(X, Y) = {Y ≺ (Y·0)‾,  X+1 ≺ (X·0)‾}                    box precondition
      Φ_a = {X+1 ≺ π_a, (Y·0)‾ ≺ π_a‾, π_a‾ ≺ (π_a·0)‾, π_a+1 ≺ (π_a·0)‾}   env [X, Y]
      Φ_b = {X+1 ≺ π_b, X+1 ≺ π_b‾, π_b+1 ≺ (π_b·0)‾, π_b‾ ≺ (π_b·0)‾}     env [X]
      laws of main = P(ρ, ρ‾) = {ρ‾ ≺ (ρ·0)‾, ρ+1 ≺ (ρ·0)‾}

    The send of a on y packs a at π_a. The receive on x gets z as a
    package, which the body opens at κ. The calls are at (κ, π_b‾) and
    (π_b, π_a‾), where C_pay, Φ_a and Φ_b give P. Every constraint has
    entries and facts inside its tree and no exit, so it has no bridge.
    Every fact inside a tree raises the depth, and program order keeps
    it, so each constraint is well-founded ([wf_new_env]).

    - [rgf_dftyped]      : main types at N = ∞ over the empty world.
    - [rgf_deadlock_free]: deadlock freedom by [soundness_source]. *)

From GV Require Export examples.GrowRing examples.GenNew.

(** ** Tools *)

Lemma hold_env W Γ env P xs :
  (∀ f x y, P f → fact_scoped (length xs + length env) f →
     fact_map (pt_inst (plist xs)) (fact_map (pt_inst (pup (length xs) (plist env))) f) = FLt x y →
     slt W Γ x y) →
  hold_at W Γ (BCs env P) xs.
Proof. intros H x y (g0 & (f & Hf & Hs & ->) & Hxy). exact (H f x y Hf Hs (eq_sym Hxy)). Qed.

(** (wf-new) for a constraint with outer points, by a measure that
    rises along its facts inside the tree and along program order. *)
Lemma wf_new_env (C : bcs) (m : point → nat * nat * nat) :
  (∀ x y, cfact C x y → in_tree0 y) →
  (∀ x, lex3 (m x) (m x⁺) ∧ lex3 (m x) (m x‾⁺)) →
  (∀ x y, cfact C x y → in_tree0 x → lex3 (m x) (m y)) →
  wf_new C.
Proof.
  intros HC Hpo Hm. split.
  - intros x y Hf Hs. exact (HC x y (conj Hf Hs)).
  - assert (∀ a x, m x = a → Acc (new_step C) x) as Hacc.
    { intros a. induction (lex3_wf a) as [a _ IH]. intros x <-. constructor.
      intros y (Hy & _ & [Hf|[->| ->]]); eapply IH; try reflexivity.
      - by apply Hm.
      - apply Hpo.
      - apply Hpo. }
    intros x. by apply (Hacc (m x)).
Qed.

Lemma wf_acyc W Γ C : wf_new C → acyc_new W Γ C.
Proof. intros H. apply gen_new_acyc, wf_new_gen, H. Qed.

Ltac dm_po := intros x; unfold lex3, pt_depth; simpl; lia.

(** A fact of a hypothesis of Γ, reached by the membership tactic Hin. *)
Ltac hypc Hin s y :=
  eapply (slt_hyp_env _ _ _ _ (FLt s y)); [Hin|disj_tac|cbn; lia|reflexivity].

Ltac psc_go := first
  [ exact I | lia
  | match goal with |- _ ∧ _ => split | |- Forall _ _ => constructor end
  | let a := fresh "a" in let E := fresh "E" in intros a E; cbn in E;
    first [discriminate E | injection E; intros; subst] ].
Ltac psc := cbn; repeat psc_go.

(** ** The protocol *)

(** C_pay over κ = 0 and the payload point x·0 = 1. *)
Definition pay_P (g : fact) : Prop := g = FLt (pvar 1)‾ (pvar 0)‾ ∨ g = FLt (pvar 0)⁺ ((pvar 0)·0)‾.

Definition Schf : sty :=
  SMu (SSeq (SRcv 1 (TEx (LPt (pvar 0)‾) 1 (BCs [pvar 0] pay_P) (TSess (SVar 0) (pvar 0) None tinf))) SEnd).

(** The payload, ∃_{(x·0)‾} κ. C_pay. Schf@κ, with x·0 at variable 0. *)
Definition Tpay : ty := TEx (LPt (pvar 0)‾) 1 (BCs [pvar 0] pay_P) (TSess Schf (pvar 0) None tinf).

Lemma unfold_Schf : unfoldS Schf = SSeq (SRcv 1 Tpay) SEnd.
Proof. done. Qed.
Lemma unfold_dSchf : unfoldS (dual Schf) = SSeq (SSnd 1 Tpay) SEnd.
Proof. done. Qed.
Lemma pscoped_Tpay : pscoped 1 Tpay.
Proof. unfold Tpay. psc. Qed.
Lemma hbot_Tpay : hbot Tpay = false.
Proof. unfold Tpay. by rewrite hbot_tex. Qed.

(** ** The box *)

(** P over X = 0 and Y = 1. *)
Definition rgf_P (g : fact) : Prop := g = FLt (pvar 1) ((pvar 1)·0)‾ ∨ g = FLt (pvar 0)⁺ ((pvar 0)·0)‾.
Definition rgf_C : bcs := BCs [] rgf_P.

Definition rgf_T : ty := TProd (TSess Schf (pvar 0) None tinf) (TSess (dual Schf) (pvar 1) None tinf).
Definition rgf_ty : ty := box1 2 rgf_C (sh 1 (pvar 0)) rgf_T.

(** Φ_a over π_a = 0, X = 1, Y = 2. *)
Definition rga_P (g : fact) : Prop :=
  g = FLt (pvar 1)⁺ (pvar 0) ∨ g = FLt ((pvar 2)·0)‾ (pvar 0)‾ ∨
  g = FLt (pvar 0)‾ ((pvar 0)·0)‾ ∨ g = FLt (pvar 0)⁺ ((pvar 0)·0)‾.
Definition rga_C : bcs := BCs (pvar 0 :: pvar 1 :: []) rga_P.

(** Φ_b over π_b = 0, X = 1. *)
Definition rgb_P (g : fact) : Prop :=
  g = FLt (pvar 1)⁺ (pvar 0) ∨ g = FLt (pvar 1)⁺ (pvar 0)‾ ∨
  g = FLt (pvar 0)⁺ ((pvar 0)·0)‾ ∨ g = FLt (pvar 0)‾ ((pvar 0)·0)‾.

Lemma rga_wf : wf_new rga_C.
Proof.
  apply (wf_new_env _ (λ x, (pt_depth x, pt_off x, 0))); [| dm_po |].
  - intros x y [Hf _]. hnf in Hf. unfold in_tree0.
    destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; reflexivity.
  - intros x y [Hf _] Hx. hnf in Hf. unfold in_tree0 in Hx.
    destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; cbn in Hx; try discriminate Hx;
      unfold lex3, pt_depth; simpl; lia.
Qed.

(** Φ_b in the context after the opening of π_a, where X is variable 1. *)
Definition rgb_C : bcs := BCs [pvar 1] rgb_P.

Lemma rgb_wf : wf_new rgb_C.
Proof.
  apply (wf_new_env _ (λ x, (pt_depth x, pt_off x, 0))); [| dm_po |].
  - intros x y [Hf _]. hnf in Hf. unfold in_tree0.
    destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; reflexivity.
  - intros x y [Hf _] Hx. hnf in Hf. unfold in_tree0 in Hx.
    destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; cbn in Hx; try discriminate Hx;
      unfold lex3, pt_depth; simpl; lia.
Qed.

(** C_pay at the payload point X·0, X variable 2 after the openings of
    π_a and π_b. It has an entry and a fact inside the tree of κ. *)
Definition pay_C (X : point) : bcs := BCs [X·0] pay_P.

Lemma pay_wf X : wf_new (pay_C X).
Proof.
  apply (wf_new_env _ (λ x, (pt_depth x, pt_off x, 0))); [| dm_po |].
  - intros x y [Hf _]. hnf in Hf. unfold in_tree0.
    destruct Hf as [E|E]; injection E as -> ->; reflexivity.
  - intros x y [Hf _] Hx. hnf in Hf. unfold in_tree0 in Hx.
    destruct Hf as [E|E]; injection E as -> ->; cbn in Hx; try discriminate Hx;
      unfold lex3, pt_depth; simpl; lia.
Qed.

Section body.
  Context (W : sworld) (Γ : hctx) (n : nat).
  Local Abbreviation Γb := (Γbox 2 rgf_C (sh 1 (pvar 0)) Γ).

  (** A call at the pair (X1, Y1), where P holds. *)
  Lemma rgf_call Γ' Δ F e X1 Y1 :
    hold_at W Γ' rgf_C (X1 :: Y1 :: []) →
    dftyped W ∅ Γ' Δ F e rgf_ty →
    dftyped W ∅ Γ' Δ F (EForce e)
      (TLolli (UPt (sh 1 X1)) LNone None (TProd (TSess Schf X1 None tinf) (TSess (dual Schf) Y1 None tinf)) TUnit None).
  Proof.
    intros HC H.
    assert (sinst_ty (slist []) (ty_inst (X1 :: Y1 :: [])
              (TLolli (UPt (sh 1 (pvar 0))) LNone None rgf_T TUnit None)) =
      TLolli (UPt (sh 1 X1)) LNone None (TProd (TSess Schf X1 None tinf) (TSess (dual Schf) Y1 None tinf)) TUnit None) as <-.
    { rewrite sinst_nil. unfold ty_inst, rgf_T. cbn [pinst_ty fmap option_fmap option_map ub_map lb_map].
      rewrite pt_inst_shift, !pt_inst_pvar_at. reflexivity. }
    eapply d_force_at with (ub := None) (c := None) (C := rgf_C);
      [done|exact HC|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|exact H].
  Qed.

  Ltac normF :=
    cbn [lenv_bot hbot orb]; rewrite ?lenv_bot_nones; unfold rgf_ty, box1;
    cbn [hbot orb sf_unionb fst snd].

  Ltac fut x u gf :=
    apply (ub_below_gen _ _ x u);
      [ let y := fresh "y" in let Hy := fresh "Hy" in
        intros y Hy; revert Hy; normF; intros Hy; heads_cases Hy;
        first [gf | eapply sl_trans; [apply sl_po|gf]]
      | normF; reflexivity
      | first [by left | right; apply sl_po] ].

  (** The facts after the openings of π_a and π_b (π_b = 0, π_a = 1,
      X = 2, Y = 3). *)
  Ltac gf2 := first
    [ hypc ltac:(apply in_open_new) ((pvar 1)⁺) (pvar 0)
    | hypc ltac:(apply in_open_new) ((pvar 1)⁺) (pvar 0)‾
    | hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0) ].

  (** The facts after the opening of κ (κ = 0, π_b = 1, π_a = 2, X = 3,
      Y = 4). *)
  Ltac gf3 := first
    [ hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)
    | hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)‾
    | hypc ltac:(apply in_open_old, in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)
    | apply (sl_trans _ _ _ ((pvar 3)·0)‾);
      [ hypc ltac:(apply in_open_old, in_open_old, in_open_old, Γbox_in) ((pvar 0)⁺) ((pvar 0)·0)‾
      | hypc ltac:(apply in_open_new) ((pvar 1)‾) (pvar 0)‾ ] ].

  Lemma rgf_body :
    dftyped W ∅ Γb (Some rgf_T :: Some rgf_ty :: nones n) (∅, Some (RAbove (sh 1 (pvar 0)))) rg_e TUnit.
  Proof.
    unfold rg_e.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* ⟨y, new⟩, a at a fresh base π_a with Φ_a *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Pair (Var 0) ENew) EUnit| |].
    { eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 0) ENew| |].
      - eapply d_var'; [reflexivity|]. spare_tac.
      - apply (d_new_acyc _ _ _ _ rga_C Schf None None tinf tinf);
          [apply spare_unl; spare_tac|apply wf_acyc, rga_wf|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, rga_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rgf_ty) = Some rgf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* the y-thread sends a on y, packed at π_a (π_a = 0, X = 1, Y = 2) *)
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (ESend (Pair (Var 2) (Var 4))))))) EUnit| |].
    { eapply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_close with (S0 := SEnd) (x := sh 1 (pvar 2)); [by left|apply ub_below_empty|].
      eapply d_send with (x := pvar 2) (m := 1) (T := Tpay) (S0 := dual Schf);
        [exact unfold_dSchf|exact pscoped_Tpay|exact hbot_Tpay| |apply ub_below_empty|].
      { (* Y ≺ (Y·0)‾, the lower bound of the payload *)
        intros y Hy. cbn in Hy. set_unfold in Hy.
        destruct Hy as (? & -> & _ & ->).
        hypc ltac:(apply in_open_old, Γbox_in) (pvar 1) ((pvar 1)·0)‾. }
      eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 2) (Var 4)| |].
      - (* pack[π_a] a *)
        change (payload_at 1 Tpay (pvar 2)) with
          (TEx (LPt ((pvar 2)·0)‾) 1 (BCs [(pvar 2)·0] pay_P) (TSess Schf (pvar 0) None tinf)).
        eapply d_pack_ex with (xs := pvar 0 :: []); [done| | | |shelve].
        + apply hold_env. intros f x y [-> | ->] _ E; injection E as <- <-.
          * hypc ltac:(apply in_open_new) ((pvar 2)·0)‾ (pvar 0)‾.
          * hypc ltac:(apply in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾.
        + split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
          hypc ltac:(apply in_open_new) ((pvar 1)‾) (pvar 0)‾.
        + eapply d_var'; [reflexivity|]. spare_tac.
      - eapply d_var'; [reflexivity|]. spare_tac. }
    (* ⟨x, new⟩, b at a fresh base π_b with Φ_b *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Pair (Var 5) ENew) EUnit| |].
    { eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 5) ENew| |].
      - eapply d_var'; [reflexivity|]. spare_tac.
      - apply (d_new_acyc _ _ _ _ rgb_C Schf None None tinf tinf);
          [apply spare_unl; spare_tac|apply wf_acyc, rgb_wf|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, rgb_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rgf_ty) = Some rgf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* recv x at X = 2: X ≺ X+1 below π_b‾, π_b, π_a *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 3)) EUnit| |].
    { eapply d_recv with (x := pvar 2) (m := 1) (T := Tpay) (S0 := Schf);
        [exact unfold_Schf|exact pscoped_Tpay|fut (pvar 2) (sh 1 (pvar 2)) ltac:(gf2)|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    (* open z at κ *)
    eapply d_open_ex with (i := 1) (lb := LPt ((pvar 2)·0)‾) (m := 1) (C := pay_C (pvar 2))
      (T := TSess Schf (pvar 0) None tinf); [reflexivity|cbn; tauto|apply cons_new, pay_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rgf_ty) = Some rgf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    (* close x at X+1 (X = 3) *)
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := sh 1 (pvar 3)); [by left|fut (sh 1 (pvar 3)) (sh 1 (pvar 3)) ltac:(gf3)|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    (* the call at (κ, π_b‾) *)
    eapply d_letu; [apply tsplit_empty
                   |lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 14)) (Pair (Var 2) (Var 3)))))) EUnit
                   | |].
    { eapply d_spawn_lam.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_app; [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 14)) (Pair (Var 2) (Var 3))|apply ubu_below_empty| |].
      - eapply (rgf_call _ _ _ _ (pvar 0) (pvar 1)‾); [|eapply d_var'; [reflexivity|spare_tac]].
        apply hold_at_nil. intros f [-> | ->] _; cbn [fact_map].
        + hypc ltac:(apply in_open_old, in_open_new) ((pvar 0)‾) ((pvar 0)·0)‾.
        + hypc ltac:(apply in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾.
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 2) (Var 3)| |].
        + eapply d_var'; [reflexivity|]. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    (* the call at (π_b, π_a‾) *)
    eapply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app; [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 14)) (Pair (Var 4) (Var 7))|apply ubu_below_empty| |].
    - eapply (rgf_call _ _ _ _ (pvar 1) (pvar 2)‾); [|eapply d_var'; [reflexivity|spare_tac]].
      apply hold_at_nil. intros f [-> | ->] _; cbn [fact_map].
      + hypc ltac:(apply in_open_old, in_open_old, in_open_new) ((pvar 0)‾) ((pvar 0)·0)‾.
      + hypc ltac:(apply in_open_old, in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾.
    - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 4) (Var 7)| |].
      + eapply d_var'; [reflexivity|]. spare_tac.
      + eapply d_var'; [reflexivity|]. spare_tac.
    Unshelve. all: first [exact I|exact None|exact tinf].
  Qed.
End body.

Lemma ringf_typed W Γ n F : dftyped W ∅ Γ (nones n) F ring rgf_ty.
Proof. apply box1_typed; [contr_tac|exact I|reflexivity|apply rgf_body]. Qed.

(** ** main *)

(** The laws, P at (ρ, ρ‾). *)
Definition rgf_L (g : fact) : Prop :=
  g = FLt (pvar 0)‾ ((pvar 0)·0)‾ ∨ g = FLt (pvar 0)⁺ ((pvar 0)·0)‾.

Lemma rgf_wf_new : wf_new (bcs_of rgf_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_depth x, pt_off x, 0))).
  - intros x y [E|E]; injection E as -> ->; split; reflexivity.
  - dm_po.
  - intros x y [E|E]; injection E as -> ->; unfold lex3, pt_depth; simpl; lia.
Qed.
#[global] Hint Resolve rgf_wf_new : wfnew.

Lemma rgf_hold : hold_at W_rg (Γnew rgf_L) rgf_C rg_xs.
Proof.
  apply hold_at_nil. intros f Hf _.
  destruct (fact_map (pt_inst (plist rg_xs)) f) as [x y] eqn:E.
  destruct Hf as [-> | ->]; simpl in E; injection E as <- <-;
    (apply law_slt'; [disj_tac|simpl; lia]).
Qed.

Lemma rgf_force n F e :
  dftyped W_rg ∅ (Γnew rgf_L) (nones n) F e rgf_ty →
  dftyped W_rg ∅ (Γnew rgf_L) (nones n) F (EForce e)
    (TLolli (UPt (sh 1 (pvar 0))) LNone None (TProd (TSess Schf (pvar 0) None tinf) (TSess (dual Schf) (pvar 0)‾ None tinf)) TUnit None).
Proof.
  intros H.
  assert (sinst_ty (slist []) (ty_inst rg_xs
            (TLolli (UPt (sh 1 (pvar 0))) LNone None rgf_T TUnit None)) =
    TLolli (UPt (sh 1 (pvar 0))) LNone None (TProd (TSess Schf (pvar 0) None tinf) (TSess (dual Schf) (pvar 0)‾ None tinf)) TUnit None) as <-.
  { rewrite sinst_nil. reflexivity. }
  eapply d_force_at with (ub := None) (c := None) (C := rgf_C);
    [done|apply rgf_hold|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|exact H].
Qed.

Theorem rgf_dftyped : dftyped W_rg ∅ hc_empty [] (∅, None) rg_main TUnit.
Proof.
  unfold rg_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Schf None None); [spare_tac|apply rgf_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew rgf_L).
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_app; [shelve|apply tsplit_empty|lsplit_tac (EForce ring) EUnit|apply ubu_below_empty| |].
  - apply (rgf_force 3). by apply ringf_typed.
  - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    + eapply d_var'; [reflexivity|]. spare_tac.
    + eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** Deadlock freedom of the growing ring with finite constraints. *)
Theorem rgf_deadlock_free : deadlock_free (∅, {[+ rg_main +]}).
Proof. exact (soundness_source W_rg rg_main TUnit (swf_sacyc _ W_rg_wf) ltac:(constructor) rgf_dftyped). Qed.
