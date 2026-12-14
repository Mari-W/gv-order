(** * The packed reply end is lock free over C_a′

    The program [rp_main] of examples/ReplyPack.v, variant 1, in the
    lock-free mode. The carrier a is created with C_a′ ([a1r_L]), which
    reserves the field δ = (ρ·0)·1 between ρ·0 and (ρ·0)⁺, and the reply
    end r with C_r ([r1_C]), which (gen-new) accepts under C_a′
    ([r1_new_ok]). This is the first lock-free example whose creation
    has exits.

    a and a′ take 2 of 4 tickets each, r and r′ 1 of 2. The packed end r
    ages by 1 on the send of the package, so the package type [Tpk 0]
    holds r at credit 0. r′ loses 1 while a sends, a⁺ loses 1 on the
    receive of r′ and 1 on its close, and a′⁺ loses 1 on the send and 1
    on the close of r. [rpl_typed] types [rp_main], [rp1_lock_free]
    proves it lock free by [lf_soundness]. *)

From GV Require Export examples.LFTools examples.ReplyPack.

(** The package type with the packed end at credit k and tickets 1 of 2. *)
Definition Tpk (k : nat) : ty :=
  TEx (LPt (pvar 0)) 1 (BCs [pvar 0] p1_P) (TSess Sd (pvar 0) (Some k) (Some 1, Some 2)).
Definition SaL : sty := SSeq (SSnd 1 (Tpk 0)) SEnd.

Lemma Tpk_scoped k : pscoped 1 (Tpk k).
Proof.
  cbn. split_and!.
  - intros x [= <-] a Ha. cbn in Ha. injection Ha as <-. lia.
  - constructor; [|constructor; [|constructor]]; intros a Ha; cbn in Ha; injection Ha as <-; lia.
  - done.
  - done.
  - intros a Ha. cbn in Ha. injection Ha as <-. lia.
Qed.

Lemma pk1r_cons : cons_open sw_empty (Γnew a1r_L) 1 (BCs [ρ·0] p1_P).
Proof.
  intros z y (Hz & Hy & [Hf|(v & u & Hzv & Hv & Hvu & Huy)]).
  - exfalso. destruct Hf as [[E|E] _]; injection E as -> ->; first [apply Hz; cbn; lia | apply Hy; cbn; lia].
  - destruct Hzv as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hz; cbn; lia).
    destruct Huy as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hy; cbn; lia).
    apply (sl_po _ _ (ρ·0)).
Qed.

Lemma rpl_typed : ∃ c, typed sw_empty (Some tt) ∅ hc_empty [] (∅, None) rp_main TUnit c.
Proof.
  eexists _.
  { unfold rp_main, let_new.
  eapply e_let_; [shelve|apply lsplit_nil| | | ].
  { eapply (e_new_tk _ _ _ _ _ a1r_L SaL (Some 2, Some 4) (Some 2, Some 4));
      [spare_tac|apply a1r_wf_new|split_and!; [split; simpl; lia|apply tfin_fin; by eexists..]|contr_tac]. }
  lage_tac.
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew a1r_L).
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (server 1)))) EUnit| | | ].
  { (* the server, a′ at ρ‾ *)
    eapply e_spawn_lam; [apply thage_empty|lage_tac|]. unfold server.
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_letp_; [lsplit_tac (ERecv (Var 1)) EUnit| | | ].
    { eapply e_recv with (x := ρ‾) (m := 1) (T := Tpk 0) (S0 := dual SaL);
        [done|apply Tpk_scoped
        |apply ub_below_nil; [bot_false|intros y Hy; heads_cases Hy]
        |eapply e_var'; [reflexivity|spare_tac]]. }
    lage_tac.
    (* open the package: σ′ = 0, ρ = 1 *)
    eapply e_open_ex with (i := 1) (lb := LPt (ρ·0)) (m := 1) (C := BCs [ρ·0] p1_P)
      (T := TSess Sd (pvar 0) (Some 0) (Some 1, Some 2)); [reflexivity|cbn; tauto|apply pk1r_cons|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply e_let_; [shelve|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| | | ].
    { eapply e_send with (x := pvar 0) (m := 0) (T := TUnit) (Tp := TUnit) (S0 := Sd);
        [done|exact I|split; [done|cbn; set_solver]| | |age_tac|apply tsub_refl].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        apply (sl_trans _ _ _ (pvar 0)⁺); [apply sl_po|].
        apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
        + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
        + old_fact (FLt (ρ·0)⁺ ρ⁺).
      - eapply e_pair_; [shelve|shelve|lsplit_tac EUnit (Var 1)| | | | ].
        { apply e_unit'. spare_tac. }
        lage_tac.
        { eapply e_var'; [reflexivity|]. spare_tac. }
        age_tac. }
    lage_tac.
    eapply e_letu_; [lsplit_tac (EClose (Var 0)) EUnit| | | ].
    { eapply e_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |eapply e_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
      + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
      + old_fact (FLt (ρ·0)⁺ ρ⁺). }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := (pvar 1)‾⁺); [by left|apply ub_below_empty|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* the client, a at ρ *)
  unfold client. cbn [Nat.add].
  eapply e_let_; [shelve|lsplit_tac ENew EUnit| | | ].
  { eapply (e_new_ex _ _ _ _ _ r1_C Sd (Some 1, Some 2) (Some 1, Some 2));
      [apply spare_unl; spare_tac|apply r1_new_ok|split; simpl; lia
      |apply tfin_fin; by eexists|apply tfin_fin; by eexists|contr_tac]. }
  lage_tac.
  (* open r's existential: σ = 0, ρ = 1 *)
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_gen, r1_gen|].
  rewrite tenv_pinst_empty, sf_pinst_empty.
  cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* r at σ, r′ at σ‾, a at ρ *)
  eapply e_let_; [shelve|lsplit_tac (ESend (Pair (Var 1) (Var 4))) EUnit| | | ].
  { eapply e_send with (x := pvar 1) (m := 1) (T := Tpk 0) (S0 := SaL)
      (Tp := TEx (LPt ((pvar 1)·0)) 1 (BCs [(pvar 1)·0] p1_P) (TSess Sd (pvar 0) (Some 1) (Some 1, Some 2)));
      [done|apply Tpk_scoped| | | |age_tac|first [apply tsub_refl|cbn; apply tsub_refl]].
    - split; [rewrite hbot_payload_at; by unfold Tpk; rewrite hbot_tex|]. intros y Hy. cbn in Hy. set_unfold in Hy. destruct Hy as (? & -> & _ & ->). old_fact (FLt ρ (ρ·0)).
    - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      new_fact (FLt (pvar 1) (pvar 0)).
    - eapply e_pair_; [shelve|shelve|lsplit_tac (Var 1) (Var 4)| | | | ].
      { (* pack[σ] r *)
        eapply e_pack_ex with (lb := LPt ((pvar 1)·0)) (m := 1) (C := BCs [(pvar 1)·0] p1_P)
          (T := TSess Sd (pvar 0) (Some 1) (Some 1, Some 2)) (xs := pvar 0 :: []); [done| | | |shelve].
        - apply hold_at_env. intros f x y [-> | ->] _ E; injection E as <- <-.
          + new_fact (FLt ((pvar 1)·0) (pvar 0)‾).
          + new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)⁺).
        - split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
          new_fact (FLt (pvar 1) (pvar 0)‾).
        - eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      { eapply e_var'; [reflexivity|]. spare_tac. }
      age_tac. }
  lage_tac.
  (* a at ρ⁺ *)
  eapply e_letp_; [lsplit_tac (ERecv (Var 1)) EUnit| | | ].
  { eapply e_recv with (x := (pvar 0)‾) (m := 0) (T := TUnit) (S0 := dual Sd);
      [done|exact I| |eapply e_var'; [reflexivity|spare_tac]].
    apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
    apply (sl_trans _ _ _ (pvar 0)‾⁺); [apply sl_po|].
    new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
  lage_tac.
  eapply e_letu_; [lsplit_tac (Var 1) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letu_; [lsplit_tac (EClose (Var 0)) EUnit| | | ].
  { eapply e_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [by left| |eapply e_var'; [reflexivity|spare_tac]].
    apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
    new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
  lage_tac.
  eapply e_close with (S0 := SEnd) (x := (pvar 1)⁺); [by left|apply ub_below_empty|].
  eapply e_var'; [reflexivity|]. spare_tac. }
  Unshelve. all: first [exact I | exact None | simpl; lia | simpl; done].
Qed.

Theorem rp1_lftyped : ∃ N, ∅ ⊩^(khalf (Some N)) _ sw_empty (∅, {[+ rp_main +]}) : TUnit.
Proof.
  destruct rpl_typed as (c & Ht). exists 4.
  eapply lf_main_typed; [apply sw_empty_ok|constructor|exact Ht].
Qed.

Theorem rp1_lock_free : excluded_middle → functional_choice → lock_free (∅, {[+ rp_main +]}).
Proof.
  intros EM FC. destruct rpl_typed as (c & Ht).
  eapply (lf_main EM FC); [apply sw_empty_ok|constructor|exact Ht].
Qed.
