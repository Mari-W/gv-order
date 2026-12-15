(** * The growing ring is lock free with finite constraints (retype-finite, 2026-12-15)

    examples/LFGrowRing.v with the protocol and the finite constraints
    of examples/GrowRingFin.v, at the bound N = 8. The term is
    [rg_main]. The payload of the protocol is the existential package

      Schlf = µα. ?(∃κ. C_pay ∧_{(x·0)‾} α@κ^{2, (4, 8)}).Close

    whose end carries credit 2 and tickets (4, 8), as in [Schl]. The
    credits and tickets of the existential payload go through as in
    LFGrowRing.v. The sender holds a at credit 3 after the spawn, packs
    it at credit 3, and the send ages the package by 1 to the payload at
    credit 2 (Age-Ex). The receiver opens z at credit 2 and passes it on
    at credit 0. a and b are created by E-Fresh with the tickets
    (4, 8) and (4, 8) that E-At gave them in LFGrowRing.v. Φ_a, Φ_b and
    C_pay have no exit and are well-founded, so (gen-new) holds by
    [wf_new_gen], with the partner relation empty.

    - [rgf_lftyped]  : main types at N = 8 over the empty world.
    - [rgf_lock_free]: lock freedom, under excluded middle and
                       functional choice as hypotheses. *)

From GV Require Export examples.LFGrowRing examples.GrowRingFin.

(** ** Types at a finite refill *)

Definition Schlf : sty :=
  SMu (SSeq (SRcv 1 (TEx (LPt (pvar 0)‾) 1 (BCs [pvar 0] pay_P)
    (TSess (SVar 0) (pvar 0) (Some 2) (Some 4, Some 8)))) SEnd).

Definition Tpayl : ty := TEx (LPt (pvar 0)‾) 1 (BCs [pvar 0] pay_P) (TSess Schlf (pvar 0) (Some 2) (Some 4, Some 8)).

Lemma unfold_Schlf : unfoldS Schlf = SSeq (SRcv 1 Tpayl) SEnd.
Proof. done. Qed.
Lemma unfold_dSchlf : unfoldS (dual Schlf) = SSeq (SSnd 1 Tpayl) SEnd.
Proof. done. Qed.
Lemma pscoped_Tpayl : pscoped 1 Tpayl.
Proof. unfold Tpayl. psc. Qed.
Lemma hbot_Tpayl : hbot Tpayl = false.
Proof. unfold Tpayl. by rewrite hbot_tex. Qed.

Definition rglf_T : ty :=
  TProd (TSess Schlf (pvar 0) (Some 0) (Some 4, Some 8)) (TSess (dual Schlf) (pvar 1) (Some 1) (Some 4, Some 8)).
Definition rglf_ty : ty := lbox 2 rgf_C (Some (sh 1 (pvar 0))) rglf_T TUnit.

Section body.
  Context (W : sworld) (Γ : hctx) (n : nat).
  Local Abbreviation Γb := (Γbox 2 rgf_C (sh 1 (pvar 0)) Γ).

  (** A call at the pair (X1, Y1), where P holds. *)
  Lemma rglf_call Γ' Δ F e X1 Y1 c0 :
    hold_at W Γ' rgf_C (X1 :: Y1 :: []) →
    typed W (Some tt) ∅ Γ' Δ F e rglf_ty c0 →
    typed W (Some tt) ∅ Γ' Δ F (EForce e) (TLolli (UPt (sh 1 X1)) LNone None (TProd (TSess Schlf X1 (Some 0) (Some 4, Some 8)) (TSess (dual Schlf) Y1 (Some 1) (Some 4, Some 8))) TUnit None) (fadd c0 (Some 1)).
  Proof.
    intros HC H.
    eapply (lbox_force_eq _ _ _ _ _ _ 2 rgf_C (Some (sh 1 (pvar 0))) rglf_T TUnit (X1 :: Y1 :: []));
      [done|exact HC| | |done|exact H].
    - cbn [fmap option_fmap option_map]. by rewrite pt_inst_shift, pt_inst_pvar_at.
    - unfold ty_inst, rglf_T. cbn [pinst_ty]. by rewrite !pt_inst_pvar_at.
  Qed.

  Ltac normF :=
    cbn [lenv_bot hbot orb]; rewrite ?lenv_bot_nones; unfold rglf_ty, lbox;
    cbn [hbot orb sf_unionb fst snd].

  Ltac fut x u gf :=
    apply (ub_below_gen _ _ x u);
      [ let y := fresh "y" in let Hy := fresh "Hy" in
        intros y Hy; revert Hy; normF; intros Hy; heads_cases Hy;
        first [gf | eapply sl_trans; [apply sl_po|gf]]
      | normF; reflexivity
      | first [by left | right; apply sl_po] ].

  Ltac gf2 := first
    [ hypc ltac:(apply in_open_new) ((pvar 1)⁺) (pvar 0)
    | hypc ltac:(apply in_open_new) ((pvar 1)⁺) (pvar 0)‾
    | hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0) ].

  Ltac gf3 := first
    [ hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)
    | hypc ltac:(apply in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)‾
    | hypc ltac:(apply in_open_old, in_open_old, in_open_new) ((pvar 1)⁺) (pvar 0)
    | apply (sl_trans _ _ _ ((pvar 3)·0)‾);
      [ hypc ltac:(apply in_open_old, in_open_old, in_open_old, Γbox_in) ((pvar 0)⁺) ((pvar 0)·0)‾
      | hypc ltac:(apply in_open_new) ((pvar 1)‾) (pvar 0)‾ ] ].

  Lemma rglf_body : ∃ c,
    typed W (Some tt) ∅ Γb (Some rglf_T :: Some rglf_ty :: nones n) (∅, Some (RAbove (sh 1 (pvar 0)))) rg_e TUnit c.
  Proof.
    eexists _.
    { unfold rg_e.
    eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    (* ⟨y, new⟩, a at a fresh base π_a with Φ_a *)
    eapply e_letp_; [lsplit_tac (Pair (Var 0) ENew) EUnit| | | ].
    { eapply e_pair_; [shelve|shelve|lsplit_tac (Var 0) ENew| | | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      { apply (e_new_ex _ _ _ _ _ rga_C Schlf (Some 4, Some 8) (Some 4, Some 8));
          [apply spare_unl; spare_tac|apply gen_new_ok, wf_new_gen, rga_wf|split; simpl; lia|intros _; by eexists|intros _; by eexists|contr_tac]. }
      age_tac. }
    lage_tac.
    eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, rga_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rglf_ty) = Some rglf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    (* the y-thread sends a on y, packed at π_a (π_a = 0, X = 1, Y = 2) *)
    eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (ESend (Pair (Var 2) (Var 4))))))) EUnit
                    | | |].
    { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
      eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      eapply e_close with (S0 := SEnd) (x := sh 1 (pvar 2)); [by left|apply ub_below_empty|].
      eapply e_send with (x := pvar 2) (m := 1) (T := Tpayl) (S0 := dual Schlf)
        (Tp := TEx (LPt ((pvar 2)·0)‾) 1 (BCs [(pvar 2)·0] pay_P) (TSess Schlf (pvar 0) (Some 3) (Some 4, Some 8)));
        [exact unfold_dSchlf|exact pscoped_Tpayl|split; [rewrite hbot_payload_at; apply hbot_Tpayl|]|apply ub_below_empty| | |].
      { intros y Hy. cbn in Hy. set_unfold in Hy.
        destruct Hy as (? & -> & _ & ->).
        hypc ltac:(apply in_open_old, Γbox_in) (pvar 1) ((pvar 1)·0)‾. }
      { eapply e_pair_; [shelve|shelve|lsplit_tac (Var 2) (Var 4)| | | | ].
        { (* pack[π_a] a, at credit 3 *)
          eapply e_pack_ex with (lb := LPt ((pvar 2)·0)‾) (m := 1) (C := BCs [(pvar 2)·0] pay_P)
            (T := TSess Schlf (pvar 0) (Some 3) (Some 4, Some 8)) (xs := pvar 0 :: []); [done| | | |shelve].
          + apply hold_env. intros f x y [-> | ->] _ E; injection E as <- <-.
            * hypc ltac:(apply in_open_new) ((pvar 2)·0)‾ (pvar 0)‾.
            * hypc ltac:(apply in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾.
          + split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
            hypc ltac:(apply in_open_new) ((pvar 1)‾) (pvar 0)‾.
          + eapply e_sub; [eapply e_var'; [reflexivity|spare_tac]
                          |apply sub_sess; [apply ssub_refl|simpl; lia]
                          |apply fle_refl|intros HC; exact HC]. }
        lage_tac.
        { eapply e_var'; [reflexivity|]. spare_tac. }
        age_tac. }
      age_tac.
      apply tsub_refl. }
    lage_tac.
    (* ⟨x, new⟩, b at a fresh base π_b with Φ_b *)
    eapply e_letp_; [lsplit_tac (Pair (Var 5) ENew) EUnit| | | ].
    { eapply e_pair_; [shelve|shelve|lsplit_tac (Var 5) ENew| | | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      { apply (e_new_ex _ _ _ _ _ rgb_C Schlf (Some 4, Some 8) (Some 4, Some 8));
          [apply spare_unl; spare_tac|apply gen_new_ok, wf_new_gen, rgb_wf|split; simpl; lia|intros _; by eexists|intros _; by eexists|contr_tac]. }
      age_tac. }
    lage_tac.
    eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, rgb_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rglf_ty) = Some rglf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    (* recv x at X = 2 *)
    eapply e_letp_; [lsplit_tac (ERecv (Var 3)) EUnit| | | ].
    { eapply e_recv with (x := pvar 2) (m := 1) (T := Tpayl) (S0 := Schlf);
        [exact unfold_Schlf|exact pscoped_Tpayl|fut (pvar 2) (sh 1 (pvar 2)) ltac:(gf2)|].
      eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    (* open z at κ, credit 2 *)
    eapply e_open_ex with (i := 1) (lb := LPt ((pvar 2)·0)‾) (m := 1) (C := pay_C (pvar 2))
      (T := TSess Schlf (pvar 0) (Some 2) (Some 4, Some 8)); [reflexivity|cbn; tauto|apply cons_new, pay_wf|].
    rewrite tenv_pinst_empty, sf_pinst_nil'.
    rewrite !lenv_pinst_cons', lenv_pinst_nones.
    assert (fmap (M:=option) (pinst_ty (pshift 1)) (Some rglf_ty) = Some rglf_ty) as -> by reflexivity.
    cbn [fmap option_fmap option_map pinst_ty insert list_insert frest_pinst].
    (* close x at X+1 (X = 3) *)
    eapply e_letu_; [lsplit_tac (EClose (Var 0)) EUnit| | | ].
    { eapply e_close with (S0 := SEnd) (x := sh 1 (pvar 3)); [by left|fut (sh 1 (pvar 3)) (sh 1 (pvar 3)) ltac:(gf3)|].
      eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    (* the call at (κ, π_b‾) *)
    eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 14)) (Pair (Var 2) (Var 3))))))
                       EUnit| | |].
    { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
      eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      eapply e_app_; [shelve|lsplit_tac (EForce (Var 14)) (Pair (Var 2) (Var 3))|apply ubu_below_empty| | | |shelve].
      { eapply (rglf_call _ _ _ _ (pvar 0) (pvar 1)‾); [|eapply e_var'; [reflexivity|spare_tac]].
        apply hold_at_nil. intros f [-> | ->] _; cbn [fact_map].
        + hypc ltac:(apply in_open_old, in_open_new) ((pvar 0)‾) ((pvar 0)·0)‾.
        + hypc ltac:(apply in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾. }
      lage_tac.
      eapply e_sub_sess2; [|shelve|shelve].
      eapply e_pair_; [shelve|shelve|lsplit_tac (Var 2) (Var 3)| | | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      { eapply e_var'; [reflexivity|]. spare_tac. }
      age_tac. }
    lage_tac.
    (* the call at (π_b, π_a‾) *)
    eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_app_; [shelve|lsplit_tac (EForce (Var 14)) (Pair (Var 4) (Var 7))|apply ubu_below_empty| | | |shelve].
    { eapply (rglf_call _ _ _ _ (pvar 1) (pvar 2)‾); [|eapply e_var'; [reflexivity|spare_tac]].
      apply hold_at_nil. intros f [-> | ->] _; cbn [fact_map].
      + hypc ltac:(apply in_open_old, in_open_old, in_open_new) ((pvar 0)‾) ((pvar 0)·0)‾.
      + hypc ltac:(apply in_open_old, in_open_new) ((pvar 0)⁺) ((pvar 0)·0)‾. }
    lage_tac.
    eapply e_sub_sess2; [|shelve|shelve].
    eapply e_pair_; [shelve|shelve|lsplit_tac (Var 4) (Var 7)| | | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    { eapply e_var'; [reflexivity|]. spare_tac. }
    age_tac. }
    Unshelve. all: first [exact I | age_tac | tsub_tac | exact None | simpl; lia | simpl; done].
  Qed.
End body.

Lemma ringlf_typed W Γ n F : typed W (Some tt) ∅ Γ (nones n) F ring rglf_ty (Some 0).
Proof.
  destruct (rglf_body W Γ n) as (c & Hb).
  eapply lbox_typed; [contr_tac|contr_tac|exact I|reflexivity|exact Hb].
Qed.

(** ** main *)

Lemma rglf_typedN : ∃ c, typed W_rg (Some tt) ∅ hc_empty [] (∅, None) rg_main TUnit c.
Proof.
  eexists _.
  { unfold rg_main, let_new.
  eapply e_let_; [shelve|apply lsplit_nil| | | ].
  { eapply (e_new' _ (Some 8) _ _ _ _ Schlf); [spare_tac|apply rgf_wf_new|contr_tac]. }
  lage_tac.
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew rgf_L).
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_app_; [shelve|lsplit_tac (EForce ring) EUnit|apply ubu_below_empty| | | |shelve].
  { eapply (lbox_force_eq _ _ _ _ _ _ 2 rgf_C (Some (sh 1 (pvar 0))) rglf_T TUnit rg_xs _ (UPt (sh 1 (pvar 0))) (TProd (TSess Schlf (pvar 0) (Some 0) (Some 4, Some 8)) (TSess (dual Schlf) (pvar 0)‾ (Some 1) (Some 4, Some 8))));
      [done|apply rgf_hold|done|done|done|].
    apply (ringlf_typed _ _ 3). }
  lage_tac.
  eapply e_sub_sess2; [|shelve|shelve].
  eapply e_pair_; [shelve|shelve|lsplit_tac (Var 1) EUnit| | | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  { eapply e_var'; [reflexivity|]. spare_tac. }
  age_tac. }
  Unshelve. all: first [exact I | exact None | simpl; lia | simpl; done].
Qed.

Theorem rgf_lftyped : ∃ N, ∅ ⊩^(khalf (Some N)) _ W_rg (∅, {[+ rg_main +]}) : TUnit.
Proof.
  destruct rglf_typedN as (c & Ht). exists 8.
  eapply lf_main_typed; [apply W_rg_wf|constructor|exact Ht].
Qed.

Theorem rgf_lock_free : excluded_middle → functional_choice → lock_free (∅, {[+ rg_main +]}).
Proof.
  intros EM FC. destruct rglf_typedN as (c & Ht).
  eapply (lf_main EM FC); [apply W_rg_wf|constructor|exact Ht].
Qed.
