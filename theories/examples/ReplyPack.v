(** * A request with its reply end, created at a fresh base and packed

    The program of examples/ReplyField.v, with the reply end r created
    at its own fresh base σ and sent as an existential package

      a : !(ι₀. ∃_ℓ σ′. C_p. (!∗.Close)@σ′).Close

    The lower bound ℓ is a point of the payload scope, so it names ι₀ or
    a constant and never σ′. E-Send asks ρ ≺ ℓ[ρ·0] and no ⊥ flag, and
    E-Pack asks C_p at the witness and C_p ⊢ ℓ ≼ σ′‾ under the binder
    ([ex_wf]), which give ℓ ≼ σ‾ at the witness. ℓ = ⊥ fails E-Send, no bound fails E-Pack (the package
    holds an end), so ℓ is a point, and only C_p can give ℓ ≼ σ′‾.

    The fact σ′⁺ ≺ ι₀ together with ℓ = ι₀ gives the cycle
    σ′⁺ ≺ ι₀ ≼ σ′‾ ≺ σ′⁺, the last step program order (x ≺ x‾⁺). At the
    witness the pack derives σ⁺ ≺ σ⁺ ([rp_bad_cycle]), and the opening
    in the server meets the bridge ρ·0 ≺ ρ·0. Two variants type.

    Variant 1, ℓ = ι₀ and the server bound at ι₀⁺:

      C_p = {ι₀ ≺ σ′‾, σ′⁺ ≺ ι₀⁺}
      C_a = {ρ ≺ ρ·0, ρ·0 ≺ ρ‾⁺, (ρ·0)⁺ ≺ ρ⁺}
      C_r = {ρ ≺ σ, ρ·0 ≺ σ‾, σ⁺ ≺ (ρ·0)⁺, σ‾⁺ ≺ ρ‾⁺}

    Variant 2 keeps σ′⁺ ≺ ι₀ and moves ℓ to the other end of the field,
    which C_a places below ρ·0:

      C_p = {ι₀‾ ≺ σ′‾, σ′⁺ ≺ ι₀}
      C_a = {ρ ≺ (ρ·0)‾, (ρ·0)‾ ≺ ρ·0, (ρ·0)‾ ≺ ρ‾⁺, ρ·0 ≺ ρ⁺}
      C_r = {ρ ≺ σ, (ρ·0)‾ ≺ σ‾, σ⁺ ≺ ρ·0, σ‾⁺ ≺ ρ‾⁺}

    In both, C_a holds only facts on the tree of ρ and C_r all facts
    on σ. C_a must hold every fact between points of the tree of ρ that
    the later constraints derive, because E-New and E-Open ask their
    constraints conservative. These are the bridges of C_r and C_p and
    the head check of E-Send:

    - ρ ≺ ℓ, from E-Send,
    - ℓ ≺ ρ‾⁺, the bridge ℓ ≼ σ‾ ≺ σ‾⁺ ≺ ρ‾⁺ of C_r,
    - the bound of σ′⁺ in C_p at or below ρ⁺, for the server.

    The annotated term (alg-annot), variant 1:

      main   = let ⟨a, a′⟩ = new[C_a, S_a] in …
      client = let ⟨r, r′⟩ = new[C_r, !∗.Close] in
               let a = send ⟨pack[σ] r : ∃_{ρ·0} σ′. C_p[ρ·0]. (!∗.Close)@σ′, a⟩ in …
      server = let ⟨r, a′⟩ = recv a′ in
               open r : ∗ in let r = send ⟨∗, r⟩ in …

    [rp1_dftyped], [rp2_dftyped] type main, [rp1_deadlock_free],
    [rp2_deadlock_free] prove it deadlock free by soundness. *)

From GV Require Export examples.GenNew.
From GV Require Import static.FundamentalProc examples.Descent.

(** r : !∗.Close, r′ : ?∗.Close. *)
Definition Sd : sty := SSeq (SSnd 0 TUnit) SEnd.

Abbreviation ρ := (pvar 0).

(** ** Tools *)

Lemma hold_at_env W Γ env P xs :
  (∀ f x y, P f → fact_scoped (length xs + length env) f →
     fact_map (pt_inst (plist xs)) (fact_map (pt_inst (pup (length xs) (plist env))) f) = FLt x y →
     slt W Γ x y) →
  hold_at W Γ (BCs env P) xs.
Proof. intros H x y (g0 & (f & Hf & Hs & ->) & Hxy). exact (H f x y Hf Hs (eq_sym Hxy)). Qed.

Lemma wf_tree_acyclic C : well_founded (new_step C) → tree_acyclic C.
Proof.
  intros Hwf x _ Hx. assert (well_founded (tc (new_step C))) as Htc.
  { intros a. apply (acc_tc (new_step C)), Hwf. }
  induction (Htc x) as [x _ IH]. by apply (IH x).
Qed.

Lemma sl_dpo W Γ x : slt W Γ x x‾⁺.
Proof. apply sl_w, sw_lt_dpo. Qed.

Fixpoint pn_roff (p : pname) (o : nat) : nat :=
  match p with NField q b _ => pn_roff q b | _ => o end.
Definition pt_roff (x : point) : nat := pn_roff (pt_name x) (pt_off x).
Definition pt_pn (x : point) : nat := 2 * pt_off x + (if pt_pol x then 1 else 0).

(** ** Why σ′⁺ ≺ ι₀ fails with ℓ = ι₀

    The client packs r at the witness σ, variable 0, with ρ at variable
    1. E-Pack asks C_p at σ, which gives ℓ ≼ σ‾. With ℓ = ρ·0 and
    C_p = {ι₀ ≺ σ′‾, σ′⁺ ≺ ι₀} its premises derive σ⁺ ≺ σ⁺. *)

Definition bad_P (g : fact) : Prop := g = FLt (pvar 1) (pvar 0)‾ ∨ g = FLt (pvar 0)⁺ (pvar 1).

Lemma rp_bad_cycle W Γ :
  hold_at W Γ (BCs [(pvar 1)·0] bad_P) [pvar 0] → slt W Γ (pvar 0)⁺ (pvar 0)⁺.
Proof.
  intros H.
  assert (slt W Γ ((pvar 1)·0) (pvar 0)‾) as H1.
  { apply H. exists (fact_map (pt_inst (pup 1 (plist [(pvar 1)·0]))) (FLt (pvar 1) (pvar 0)‾)).
    split; [|reflexivity].
    exists (FLt (pvar 1) (pvar 0)‾). split; [by left|]. split; [cbn; lia|]. reflexivity. }
  assert (slt W Γ (pvar 0)⁺ ((pvar 1)·0)) as H2.
  { apply H. exists (fact_map (pt_inst (pup 1 (plist [(pvar 1)·0]))) (FLt (pvar 0)⁺ (pvar 1))).
    split; [|reflexivity].
    exists (FLt (pvar 0)⁺ (pvar 1)). split; [by right|]. split; [cbn; lia|]. reflexivity. }
  eapply sl_trans; [exact H2|]. eapply sl_trans; [exact H1|].
  pose proof (sl_dpo W Γ (pvar 0)‾) as H3. rewrite pt_dual_dual in H3. exact H3.
Qed.

(** For any lower bound ℓ the fact σ′⁺ ≺ ι₀ of C_p gives ℓ ≺ ρ·0,
    because E-Pack gives ℓ ≼ σ‾ and σ‾ ≺ σ⁺ ≺ ρ·0. With E-Send, ρ ≺ ℓ ≺ ρ·0,
    so ℓ = ρ·0 is excluded and ℓ must lie strictly between ρ and ρ·0. *)
Lemma rp_bad_bound W Γ l :
  hold_at W Γ (BCs [(pvar 1)·0] bad_P) [pvar 0] → sle W Γ l (pvar 0)‾ → slt W Γ l ((pvar 1)·0).
Proof.
  intros H Hl.
  assert (slt W Γ (pvar 0)⁺ ((pvar 1)·0)) as H2.
  { apply H. exists (fact_map (pt_inst (pup 1 (plist [(pvar 1)·0]))) (FLt (pvar 0)⁺ (pvar 1))).
    split; [|reflexivity].
    exists (FLt (pvar 0)⁺ (pvar 1)). split; [by right|]. split; [cbn; lia|]. reflexivity. }
  assert (slt W Γ (pvar 0)‾ (pvar 0)⁺) as H3.
  { pose proof (sl_dpo W Γ (pvar 0)‾) as H3. by rewrite pt_dual_dual in H3. }
  destruct Hl as [->|Hl]; [by eapply sl_trans|].
  eapply sl_trans; [exact Hl|]. by eapply sl_trans.
Qed.

(** ** The program *)

Definition server (k : nat) : expr :=
  LetP (ERecv (Var k)) (ELet (ESend (Pair EUnit (Var 1))) (LetU (EClose (Var 0)) (EClose (Var 1)))).

Definition client (k : nat) : expr :=
  ELet ENew (LetP (Var 0)
    (ELet (ESend (Pair (Var 1) (Var (k + 3))))
      (LetP (ERecv (Var 1)) (LetU (Var 1) (LetU (EClose (Var 0)) (EClose (Var 2))))))).

Definition rp_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (server 1)))) (client 1)).

(** ** Variant 1: ℓ = ι₀, C_p = {ι₀ ≺ σ′‾, σ′⁺ ≺ ι₀⁺} *)

(** C_p over σ′ = 0 and ι₀ = 1, the point of its environment. *)
Definition p1_P (g : fact) : Prop := g = FLt (pvar 1) (pvar 0)‾ ∨ g = FLt (pvar 0)⁺ (pvar 1)⁺.
Definition Tpk1 : ty := TEx (LPt (pvar 0)) 1 (BCs [pvar 0] p1_P) (TSess Sd (pvar 0) None tinf).
Definition Sa1 : sty := SSeq (SSnd 1 Tpk1) SEnd.

Lemma Tpk1_scoped : pscoped 1 Tpk1.
Proof.
  cbn. split_and!.
  - intros x [= <-] a Ha. cbn in Ha. injection Ha as <-. lia.
  - constructor; [|constructor; [|constructor]]; intros a Ha; cbn in Ha; injection Ha as <-; lia.
  - done.
  - done.
  - intros a Ha. cbn in Ha. injection Ha as <-. lia.
Qed.

(** C_a over ρ = 0. *)
Definition a1_L (g : fact) : Prop :=
  g = FLt ρ (ρ·0) ∨ g = FLt (ρ·0) ρ‾⁺ ∨ g = FLt (ρ·0)⁺ ρ⁺.

Lemma a1_wf_new : wf_new (bcs_of a1_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_roff x, pt_depth x, pt_off x))).
  - intros x y [E|[E|E]]; injection E as -> ->; split; reflexivity.
  - intros [p b o]. unfold lex3, pt_roff, pt_depth. destruct p; simpl; lia.
  - intros x y [E|[E|E]]; injection E as -> ->; unfold lex3, pt_roff, pt_depth; simpl; lia.
Qed.
#[global] Hint Resolve a1_wf_new : wfnew.

(** C_r over σ = 0 and ρ = 1, the point of its environment. *)
Definition r1_P (g : fact) : Prop :=
  g = FLt (pvar 1) (pvar 0) ∨ g = FLt ((pvar 1)·0) (pvar 0)‾ ∨
  g = FLt (pvar 0)⁺ ((pvar 1)·0)⁺ ∨ g = FLt (pvar 0)‾⁺ (pvar 1)‾⁺.
Definition r1_C : bcs := BCs [ρ] r1_P.

Lemma a1_law x y : a1_L (FLt x y) → slt sw_empty (Γnew a1_L) x y.
Proof. intros Hf. apply law_slt'; [done|]. destruct Hf as [E|[E|E]]; injection E as -> ->; cbn; lia. Qed.

Ltac law1 := apply a1_law; disj_tac.

Lemma r1_acyc : acyc_new sw_empty (Γnew a1_L) r1_C.
Proof.
  split.
  - apply wf_tree_acyclic, wf_step_po.
    intros x y [[E|[E|[E|E]]] _] Hx Hy; injection E as -> ->; first [nt Hx | nt Hy].
  - intros z y (Hz & Hy & [Hf|(v & u & Hzv & Hv & Hvu & Huy)]).
    + exfalso. destruct Hf as [[E|[E|[E|E]]] _]; injection E as -> ->;
        first [apply Hz; cbn; lia | apply Hy; cbn; lia].
    + destruct Hzv as [[E|[E|[E|E]]] _]; injection E as -> ->;
        try (exfalso; apply Hz; cbn; lia);
      destruct Huy as [[E|[E|[E|E]]] _]; injection E as -> ->;
        try (exfalso; apply Hy; cbn; lia).
      * apply (sl_trans _ _ _ (ρ·0)); [law1|apply (sl_po _ _ (ρ·0))].
      * apply (sl_dpo _ _ ρ).
      * apply (sl_po _ _ (ρ·0)).
      * law1.
Qed.

Lemma pk1_cons : cons_open sw_empty (Γnew a1_L) 1 (BCs [ρ·0] p1_P).
Proof.
  intros z y (Hz & Hy & [Hf|(v & u & Hzv & Hv & Hvu & Huy)]).
  - exfalso. destruct Hf as [[E|E] _]; injection E as -> ->; first [apply Hz; cbn; lia | apply Hy; cbn; lia].
  - destruct Hzv as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hz; cbn; lia).
    destruct Huy as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hy; cbn; lia).
    apply (sl_po _ _ (ρ·0)).
Qed.

Theorem rp1_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) rp_main TUnit.
Proof.
  unfold rp_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Sa1 None None); [spare_tac|apply a1_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew a1_L).
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (server 1)))) EUnit| |].
  - (* the server, a′ at ρ‾ *)
    eapply d_spawn_lam. unfold server.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := ρ‾) (m := 1) (T := Tpk1) (S0 := dual Sa1);
        [done|apply Tpk1_scoped
        |apply ub_below_nil; [bot_false|intros y Hy; heads_cases Hy]
        |eapply d_var'; [reflexivity|spare_tac]]. }
    (* open the package: σ′ = 0, ρ = 1 *)
    eapply d_open_ex with (i := 1) (lb := LPt (ρ·0)) (m := 1) (C := BCs [ρ·0] p1_P)
      (T := TSess Sd (pvar 0) None tinf); [reflexivity|cbn; tauto|apply pk1_cons|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| |].
    { eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sd);
        [done|exact I|done|cbn; set_solver| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        apply (sl_trans _ _ _ (pvar 0)⁺); [apply sl_po|].
        apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
        + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
        + old_fact (FLt (ρ·0)⁺ ρ⁺).
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
      + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
      + old_fact (FLt (ρ·0)⁺ ρ⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)‾⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* the client, a at ρ *)
    unfold client. cbn [Nat.add].
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { eapply d_new_acyc with (S := Sd) (a1 := None) (a2 := None) (m1 := tinf) (m2 := tinf);
        [apply spare_unl; spare_tac|apply r1_acyc|contr_tac]. }
    (* open r's existential: σ = 0, ρ = 1 *)
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply (proj2 r1_acyc)|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* r at σ, r′ at σ‾, a at ρ *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair (Var 1) (Var 4))) EUnit| |].
    { eapply d_send with (x := pvar 1) (m := 1) (T := Tpk1) (S0 := Sa1);
        [done|apply Tpk1_scoped|by unfold Tpk1; rewrite hbot_tex| | |].
      - intros y Hy. cbn in Hy. set_unfold in Hy. destruct Hy as (? & -> & _ & ->). old_fact (FLt ρ (ρ·0)).
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        new_fact (FLt (pvar 1) (pvar 0)).
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 1) (Var 4)| |].
        + (* pack[σ] r *)
          change (payload_at 1 Tpk1 (pvar 1)) with (TEx (LPt ((pvar 1)·0)) 1 (BCs [(pvar 1)·0] p1_P) (TSess Sd (pvar 0) None tinf)).
          eapply d_pack_ex with (xs := pvar 0 :: []); [done| | | |shelve].
          * apply hold_at_env. intros f x y [-> | ->] _ E; injection E as <- <-.
            -- new_fact (FLt ((pvar 1)·0) (pvar 0)‾).
            -- new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)⁺).
          * split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
            new_fact (FLt (pvar 1) (pvar 0)‾).
          * eapply d_var'; [reflexivity|]. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    (* a at ρ⁺ *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := (pvar 0)‾) (m := 0) (T := TUnit) (S0 := dual Sd);
        [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ (pvar 0)‾⁺); [apply sl_po|].
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem rp1_typed : typed sw_empty None ∅ hc_empty [] (∅, None) rp_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ rp1_dftyped). Qed.

Theorem rp1_deadlock_free : deadlock_free (∅, {[+ rp_main +]}).
Proof.
  apply (soundness_source sw_empty rp_main TUnit); [apply sw_empty_acyc|constructor|].
  exact rp1_dftyped.
Qed.

(** ** Variant 2: ℓ = ι₀‾, C_p = {ι₀‾ ≺ σ′‾, σ′⁺ ≺ ι₀} *)

Definition p2_P (g : fact) : Prop := g = FLt (pvar 1)‾ (pvar 0)‾ ∨ g = FLt (pvar 0)⁺ (pvar 1).
Definition Tpk2 : ty := TEx (LPt (pvar 0)‾) 1 (BCs [pvar 0] p2_P) (TSess Sd (pvar 0) None tinf).
Definition Sa2 : sty := SSeq (SSnd 1 Tpk2) SEnd.

Lemma Tpk2_scoped : pscoped 1 Tpk2.
Proof.
  cbn. split_and!.
  - intros x [= <-] a Ha. cbn in Ha. injection Ha as <-. lia.
  - constructor; [|constructor; [|constructor]]; intros a Ha; cbn in Ha; injection Ha as <-; lia.
  - done.
  - done.
  - intros a Ha. cbn in Ha. injection Ha as <-. lia.
Qed.

Definition a2_L (g : fact) : Prop :=
  g = FLt ρ (ρ·0)‾ ∨ g = FLt (ρ·0)‾ (ρ·0) ∨ g = FLt (ρ·0)‾ ρ‾⁺ ∨ g = FLt (ρ·0) ρ⁺.

Lemma a2_wf_new : wf_new (bcs_of a2_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_roff x, pt_depth x, pt_pn x))).
  - intros x y [E|[E|[E|E]]]; injection E as -> ->; split; reflexivity.
  - intros [p b o]. unfold lex3, pt_roff, pt_depth, pt_pn. destruct p, b; simpl; lia.
  - intros x y [E|[E|[E|E]]]; injection E as -> ->; unfold lex3, pt_roff, pt_depth, pt_pn; simpl; lia.
Qed.
#[global] Hint Resolve a2_wf_new : wfnew.

Definition r2_P (g : fact) : Prop :=
  g = FLt (pvar 1) (pvar 0) ∨ g = FLt ((pvar 1)·0)‾ (pvar 0)‾ ∨
  g = FLt (pvar 0)⁺ ((pvar 1)·0) ∨ g = FLt (pvar 0)‾⁺ (pvar 1)‾⁺.
Definition r2_C : bcs := BCs [ρ] r2_P.

Lemma a2_law x y : a2_L (FLt x y) → slt sw_empty (Γnew a2_L) x y.
Proof. intros Hf. apply law_slt'; [done|]. destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; cbn; lia. Qed.

Ltac law2 := apply a2_law; disj_tac.

Lemma r2_acyc : acyc_new sw_empty (Γnew a2_L) r2_C.
Proof.
  split.
  - apply wf_tree_acyclic, wf_step_po.
    intros x y [[E|[E|[E|E]]] _] Hx Hy; injection E as -> ->; first [nt Hx | nt Hy].
  - intros z y (Hz & Hy & [Hf|(v & u & Hzv & Hv & Hvu & Huy)]).
    + exfalso. destruct Hf as [[E|[E|[E|E]]] _]; injection E as -> ->;
        first [apply Hz; cbn; lia | apply Hy; cbn; lia].
    + destruct Hzv as [[E|[E|[E|E]]] _]; injection E as -> ->;
        try (exfalso; apply Hz; cbn; lia);
      destruct Huy as [[E|[E|[E|E]]] _]; injection E as -> ->;
        try (exfalso; apply Hy; cbn; lia).
      * apply (sl_trans _ _ _ (ρ·0)‾); law2.
      * apply (sl_dpo _ _ ρ).
      * law2.
      * law2.
Qed.

Lemma pk2_cons : cons_open sw_empty (Γnew a2_L) 1 (BCs [ρ·0] p2_P).
Proof.
  intros z y (Hz & Hy & [Hf|(v & u & Hzv & Hv & Hvu & Huy)]).
  - exfalso. destruct Hf as [[E|E] _]; injection E as -> ->; first [apply Hz; cbn; lia | apply Hy; cbn; lia].
  - destruct Hzv as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hz; cbn; lia).
    destruct Huy as [[E|E] _]; injection E as -> ->; try (exfalso; apply Hy; cbn; lia).
    law2.
Qed.

Theorem rp2_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) rp_main TUnit.
Proof.
  unfold rp_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Sa2 None None); [spare_tac|apply a2_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew a2_L).
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (server 1)))) EUnit| |].
  - eapply d_spawn_lam. unfold server.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := ρ‾) (m := 1) (T := Tpk2) (S0 := dual Sa2);
        [done|apply Tpk2_scoped
        |apply ub_below_nil; [bot_false|intros y Hy; heads_cases Hy]
        |eapply d_var'; [reflexivity|spare_tac]]. }
    eapply d_open_ex with (i := 1) (lb := LPt (ρ·0)‾) (m := 1) (C := BCs [ρ·0] p2_P)
      (T := TSess Sd (pvar 0) None tinf); [reflexivity|cbn; tauto|apply pk2_cons|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| |].
    { eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sd);
        [done|exact I|done|cbn; set_solver| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        apply (sl_trans _ _ _ (pvar 0)⁺); [apply sl_po|].
        apply (sl_trans _ _ _ ((pvar 1)·0)).
        + new_fact (FLt (pvar 0)⁺ (pvar 1)).
        + old_fact (FLt (ρ·0) ρ⁺).
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ ((pvar 1)·0)).
      + new_fact (FLt (pvar 0)⁺ (pvar 1)).
      + old_fact (FLt (ρ·0) ρ⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)‾⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - unfold client. cbn [Nat.add].
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { eapply d_new_acyc with (S := Sd) (a1 := None) (a2 := None) (m1 := tinf) (m2 := tinf);
        [apply spare_unl; spare_tac|apply r2_acyc|contr_tac]. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply (proj2 r2_acyc)|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair (Var 1) (Var 4))) EUnit| |].
    { eapply d_send with (x := pvar 1) (m := 1) (T := Tpk2) (S0 := Sa2);
        [done|apply Tpk2_scoped|by unfold Tpk2; rewrite hbot_tex| | |].
      - intros y Hy. cbn in Hy. set_unfold in Hy. destruct Hy as (? & -> & _ & ->). old_fact (FLt ρ (ρ·0)‾).
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        new_fact (FLt (pvar 1) (pvar 0)).
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 1) (Var 4)| |].
        + change (payload_at 1 Tpk2 (pvar 1)) with (TEx (LPt ((pvar 1)·0)‾) 1 (BCs [(pvar 1)·0] p2_P) (TSess Sd (pvar 0) None tinf)).
          eapply d_pack_ex with (xs := pvar 0 :: []); [done| | | |shelve].
          * apply hold_at_env. intros f x y [-> | ->] _ E; injection E as <- <-.
            -- new_fact (FLt ((pvar 1)·0)‾ (pvar 0)‾).
            -- new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)).
          * split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
            new_fact (FLt (pvar 1)‾ (pvar 0)‾).
          * eapply d_var'; [reflexivity|]. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := (pvar 0)‾) (m := 0) (T := TUnit) (S0 := dual Sd);
        [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ (pvar 0)‾⁺); [apply sl_po|].
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem rp2_typed : typed sw_empty None ∅ hc_empty [] (∅, None) rp_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ rp2_dftyped). Qed.

Theorem rp2_deadlock_free : deadlock_free (∅, {[+ rp_main +]}).
Proof.
  apply (soundness_source sw_empty rp_main TUnit); [apply sw_empty_acyc|constructor|].
  exact rp2_dftyped.
Qed.

(** ** The lock-free mode: the reply end needs room the carrier did not leave

    The lock-free judgment asks (gen-new) of C_r ([new_ok] at [Some tt],
    static/Contexts.v). C_r has the entry ρ·0 ≺ σ‾ and the exit
    σ⁺ ≺ (ρ·0)⁺, with the program-order step σ‾ ≺ σ⁺ between them, so
    (gen-new) asks Γ_a for two points t′, t with ρ·0 ≺ t′ ≺ t ≺ (ρ·0)⁺.
    Under C_a the only step from ρ·0 up to (ρ·0)⁺ is program order. The
    ranks 3·off at the base and 3·roff + 1 + off at a field model Γ_a
    with ϱ(ρ·0) = 1 and ϱ((ρ·0)⁺) = 2, and no ordinal lies between
    them. [rp1_not_gen_new] rejects C_r, without excluded middle, and
    [rp_pack_no_room] rejects every constraint of r that (gen-new)
    accepts under Γ_a and whose opening derives the two facts, through
    the creation of [gen_new_ext]. This is the restriction of
    .claude/notes/redesign/check-layers-open.md, section 1, between two
    points of the carrier instead of below a context point.

    The carrier can reserve the room. C_a′ ([a1r_L]) adds the field
    δ = (ρ·0)·1 with ρ·0 ≺ δ, δ⁺ ≺ (ρ·0)⁺ and δ⁺ ≺ ρ‾⁺, which (wf-new)
    accepts ([a1r_wf_new]), and C_r meets (gen-new) under it with the
    partners δ for σ and σ‾ and δ⁺ for σ⁺ and σ‾⁺ ([r1_gen],
    [r1_new_ok]). *)

Lemma w_lt_rank_lt W x y : wranked W → rin W x → W ⊢ x ≺ y → rin W y ∧ olt (w_rank W x) (w_rank W y).
Proof.
  intros HW Hx [Hp|(_ & Hy & Ho)].
  - split; [by apply (rin_po W x y)|by apply rank_po].
  - split; [done|by apply w_ord_rank].
Qed.

(** No ordinal lies strictly between n and n + 1 with another below it. *)
Lemma no_room_between n (a b : rank_ord) : olt (onat n : rank_ord) a → olt a b → olt b (onat (S n) : rank_ord) → False.
Proof.
  intros H1 H2 H3. rewrite onat_S in H3. apply olt_succ_iff in H3.
  apply (olt_irrefl (onat n)). eapply olt_trans_le; [eapply olt_trans; [exact H1|exact H2]|exact H3].
Qed.

(** The model of Γ_a: ρ at the constant 0, ranks 3·off at the base and
    3·roff + 1 + off at a field. *)
Definition rp_c : point := MkPt (NConst 0) true 0.

Definition rp_f (x : point) : nat :=
  match pt_name x with NField _ _ _ => 3 * pt_roff x + 1 + pt_off x | _ => 3 * pt_off x end.

Lemma rp_f_po : ranks_po {[NConst 0]} (λ x, onat (rp_f x)).
Proof. intros [p b o] _. split; apply onat_lt; unfold rp_f, pt_roff; destruct p; simpl; lia. Qed.

Definition rp_R : world := wranked_of {[NConst 0]} (λ x, onat (rp_f x)) rp_f_po.

Lemma rp_R_models : wmodels rp_R sw_empty.
Proof. split; [intros a Ha; set_solver|intros x y []]. Qed.

Lemma rp_R_rin x : pt_root x = NConst 0 → rin rp_R x.
Proof. intros Hx. change (pt_root x ∈ ({[NConst 0]} : gset pname)). rewrite Hx. set_solver. Qed.

Lemma rp_R_lt x y : pt_root x = NConst 0 → pt_root y = NConst 0 → rp_f x < rp_f y → rp_R ⊢ x ≺ y.
Proof. intros Hx Hy H. right. split_and!; [by apply rp_R_rin|by apply rp_R_rin|]. exact (onat_lt _ _ H). Qed.

Definition rp_σ : nat → point := pclose [rp_c] 1 pvar.

Lemma rp_σ_0 : rp_σ 0 = rp_c.
Proof. vm_compute. reflexivity. Qed.

Lemma rp_hsat : hsat rp_R rp_σ (Γnew a1_L).
Proof.
  unfold rp_σ, Γnew. apply hsat_open; [done|apply hsat_empty|].
  intros x y (g0 & (f & Hf & _ & ->) & E).
  destruct Hf as [->|[->| ->]]; vm_compute in E; injection E as -> ->;
    (apply rp_R_lt; [reflexivity|reflexivity|vm_compute; lia]).
Qed.

(** The ranks of ρ·0 and (ρ·0)⁺ in the model. *)
Lemma rp_rank_1 : w_rank rp_R (rp_c·0) = onat 1.
Proof. vm_compute. reflexivity. Qed.
Lemma rp_rank_2 : w_rank rp_R (rp_c·0)⁺ = onat 2.
Proof. vm_compute. reflexivity. Qed.

(** C_r of variant 1 fails (gen-new) under C_a. *)
Theorem rp1_not_gen_new : ¬ gen_new sw_empty (Γnew a1_L) r1_C.
Proof.
  intros (_ & _ & Sr & _ & Hex & Hst & Hen).
  destruct (Hex (pvar 0)⁺ ((pvar 1)·0)⁺ ltac:(split; [disj_tac|cbn; lia]) eq_refl ltac:(intros H; nt H))
    as (T & HT & HTy).
  destruct (Hst (pvar 0)⁺ T (pvar 0)‾ HT ltac:(split_and!; [reflexivity|reflexivity|right; right; reflexivity]))
    as (T' & HT' & HT'T).
  destruct (Hen (pvar 0)‾ T' ((pvar 1)·0) HT' ltac:(split; [disj_tac|cbn; lia]) ltac:(intros H; nt H))
    as (t' & Ht' & Hzt').
  destruct (HT'T t' Ht') as (t & Ht & Ht't). specialize (HTy t Ht).
  apply (slt_sem sw_empty rp_R rp_R_models rp_σ _ _ _ rp_hsat) in Hzt', Ht't, HTy.
  replace (pt_inst rp_σ (ctx_pt r1_C ((pvar 1)·0))) with (rp_c·0) in Hzt' by (vm_compute; reflexivity).
  replace (pt_inst rp_σ (ctx_pt r1_C ((pvar 1)·0)⁺)) with ((rp_c·0)⁺) in HTy by (vm_compute; reflexivity).
  destruct (w_lt_rank_lt rp_R _ _ (wranked_of_ranked _ _ _) (rp_R_rin (rp_c·0) eq_refl) Hzt') as [Hr1 H1].
  destruct (w_lt_rank_lt rp_R _ _ (wranked_of_ranked _ _ _) Hr1 Ht't) as [Hr2 H2].
  destruct (w_lt_rank_lt rp_R _ _ (wranked_of_ranked _ _ _) Hr2 HTy) as [_ H3].
  rewrite rp_rank_1 in H1. rewrite rp_rank_2 in H3.
  exact (no_room_between 1 _ _ H1 H2 H3).
Qed.

Theorem rp1_not_new_ok : ¬ new_ok (Some tt) sw_empty (Γnew a1_L) r1_C.
Proof. intros H. apply rp1_not_gen_new. by apply (new_ok_gen (Some tt)). Qed.

(** Every constraint of r that (gen-new) accepts under Γ_a and whose
    opening derives ρ·0 ≺ σ‾ and σ⁺ ≺ (ρ·0)⁺ is impossible: the
    creation of [gen_new_ext] would rank σ‾ and σ⁺ strictly between
    the ranks 1 and 2 of ρ·0 and (ρ·0)⁺. *)
Theorem rp_pack_no_room (EM : excluded_middle) C :
  gen_new sw_empty (Γnew a1_L) C →
  slt sw_empty (hc_open 1 C (Γnew a1_L)) ((pvar 1)·0) (pvar 0)‾ →
  slt sw_empty (hc_open 1 C (Γnew a1_L)) (pvar 0)⁺ ((pvar 1)·0)⁺ → False.
Proof.
  intros HC H1 H2.
  pose proof (gen_new_sem_of sw_empty rp_R (Γnew a1_L) rp_σ C rp_R_models rp_hsat HC) as Hsem.
  destruct (gen_new_ext EM rp_R _ (wranked_of_ranked _ _ _) Hsem) as (π & W' & Hext & Hh).
  pose proof (wmodels_mono _ _ _ Hext rp_R_models) as HW'.
  pose proof (hsat_open W' rp_σ (Γnew a1_L) 1 C [π] eq_refl (hsat_mono _ _ _ _ Hext rp_hsat) Hh) as Hs'.
  apply (slt_sem sw_empty W' HW' _ _ _ _ Hs') in H1, H2.
  set (τ := pclose [π] 1 rp_σ) in *.
  assert (pt_inst τ (pvar 0) = π) as E0.
  { rewrite pt_inst_pvar_at. unfold τ, pclose, pup. rewrite decide_True by lia. by rewrite pt_inst_pvar_at. }
  assert (pt_inst τ (pvar 1) = rp_c) as E1.
  { change (pvar 1) with (pshift 1 0). unfold τ. rewrite pclose_shift by done. apply rp_σ_0. }
  rewrite pt_inst_field, pt_inst_dual, E0, E1 in H1.
  rewrite !pt_inst_shift, pt_inst_field, E0, E1 in H2.
  pose proof (w_lt_dpo W' π‾) as Hm. rewrite pt_dual_dual in Hm.
  pose proof (proj1 (wext_ranked _ _ Hext) (wranked_of_ranked _ _ _)) as HWr.
  assert (rin W' (rp_c·0)) as Hin by (apply (wext_roots _ _ Hext), rp_R_rin; reflexivity).
  destruct (w_lt_rank_lt W' _ _ HWr Hin H1) as [Hr1 K1].
  destruct (w_lt_rank_lt W' _ _ HWr Hr1 Hm) as [Hr2 K2].
  destruct (w_lt_rank_lt W' _ _ HWr Hr2 H2) as [_ K3].
  rewrite (wext_rank _ _ (rp_c·0) Hext (wranked_of_ranked _ _ _)) in K1 by (apply rp_R_rin; reflexivity).
  rewrite (wext_rank _ _ (rp_c·0)⁺ Hext (wranked_of_ranked _ _ _)) in K3 by (apply rp_R_rin; reflexivity).
  rewrite rp_rank_1 in K1. rewrite rp_rank_2 in K3.
  exact (no_room_between 1 _ _ K1 K2 K3).
Qed.

Corollary rp1_no_room (EM : excluded_middle) : ¬ gen_new sw_empty (Γnew a1_L) r1_C.
Proof.
  intros H. apply (rp_pack_no_room EM r1_C H).
  - new_fact (FLt ((pvar 1)·0) (pvar 0)‾).
  - new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)⁺).
Qed.

(** ** The carrier reserves the room: C_a′ *)

Abbreviation δ := ((ρ·0)·1).

Definition a1r_L (g : fact) : Prop :=
  g = FLt ρ (ρ·0) ∨ g = FLt (ρ·0) ρ‾⁺ ∨ g = FLt (ρ·0)⁺ ρ⁺ ∨
  g = FLt (ρ·0) δ ∨ g = FLt δ⁺ (ρ·0)⁺ ∨ g = FLt δ⁺ ρ‾⁺.

(** The offset of the field of depth one a point descends from. *)
Fixpoint pn_o1 (p : pname) (o : nat) : nat :=
  match p with NField (NField _ _ _ as q) b _ => pn_o1 q b | _ => o end.

(** The second component of the measure: 0 at the base, 1 + 2·off at
    depth one, 2 + 2·o1 deeper, so that ρ·0 ≺ δ ≺ δ⁺ ≺ (ρ·0)⁺ rises. *)
Definition rp_g (x : point) : nat :=
  match pt_name x with
  | NField (NField _ _ _) _ _ => 2 + 2 * pn_o1 (pt_name x) (pt_off x)
  | NField _ _ _ => 1 + 2 * pt_off x
  | _ => 0
  end.

Lemma a1r_wf_new : wf_new (bcs_of a1r_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_roff x, rp_g x, pt_off x))).
  - intros x y [E|[E|[E|[E|[E|E]]]]]; injection E as -> ->; split; reflexivity.
  - intros [p b o]. unfold lex3, pt_roff, rp_g. destruct p as [a|a|[a|a|q b' κ'] b1 κ]; simpl; lia.
  - intros x y [E|[E|[E|[E|[E|E]]]]]; injection E as -> ->; unfold lex3, pt_roff, rp_g; simpl; lia.
Qed.
#[global] Hint Resolve a1r_wf_new : wfnew.

Lemma a1r_law x y : a1r_L (FLt x y) → slt sw_empty (Γnew a1r_L) x y.
Proof.
  intros Hf. apply law_slt'; [done|].
  destruct Hf as [E|[E|[E|[E|[E|E]]]]]; injection E as -> ->; cbn; lia.
Qed.

Ltac lawr := apply a1r_law; disj_tac.

Lemma shift_inv x y : y⁺ = x⁺ → y = x.
Proof. destruct x as [p b o], y as [q c o']. injection 1 as -> -> Ho. f_equal. lia. Qed.

Lemma dshift_inv x y : y‾⁺ = x⁺ → y = x‾.
Proof.
  destruct x as [p b o], y as [q c o']. injection 1 as -> <- Ho.
  unfold pt_dual. simpl. rewrite negb_involutive. f_equal. lia.
Qed.

Lemma ctx_r1_0 : ctx_pt r1_C (pvar 1) = ρ.
Proof. vm_compute. reflexivity. Qed.
Lemma ctx_r1_f : ctx_pt r1_C ((pvar 1)·0) = ρ·0.
Proof. vm_compute. reflexivity. Qed.
Lemma ctx_r1_fs : ctx_pt r1_C ((pvar 1)·0)⁺ = (ρ·0)⁺.
Proof. vm_compute. reflexivity. Qed.
Lemma ctx_r1_ds : ctx_pt r1_C (pvar 1)‾⁺ = ρ‾⁺.
Proof. vm_compute. reflexivity. Qed.

(** The partners: δ⁺ for σ⁺ and σ‾⁺, δ for σ and σ‾. *)
Definition r1_S (s t : point) : Prop :=
  ((s = (pvar 0)⁺ ∨ s = (pvar 0)‾⁺) ∧ t = δ⁺) ∨ ((s = pvar 0 ∨ s = (pvar 0)‾) ∧ t = δ).

Lemma r1_gen1 : gen_new1 sw_empty (Γnew a1r_L) r1_C.
Proof.
  split_and!.
  - apply wf_step_po. intros x y [[E|[E|[E|E]]] _] Hx Hy; injection E as -> ->; first [nt Hx | nt Hy].
  - intros x y [[E|[E|[E|E]]] _] Hx Hy; injection E as -> ->; exfalso;
      first [apply Hx; reflexivity | apply Hy; reflexivity].
  - exists r1_S. split_and!.
    + intros u y [[E|[E|[E|E]]] _] Hu Hy; injection E as -> ->; try (exfalso; nt Hu).
      * exists δ⁺. split; [left; split; [by left|done]|]. rewrite ctx_r1_fs. lawr.
      * exists δ⁺. split; [left; split; [by right|done]|]. rewrite ctx_r1_ds. lawr.
    + intros s t s' Hst (Hs' & _ & Hstep). destruct Hst as [[[-> | ->] ->]|[[-> | ->] ->]].
      * destruct Hstep as [[Hf _]|[E|E]].
        -- exfalso. destruct Hf as [E|[E|[E|E]]]; injection E as _ E; nt E.
        -- symmetry in E. apply shift_inv in E as ->. exists δ. split; [right; split; [by left|done]|apply sl_po].
        -- symmetry in E. apply dshift_inv in E as ->. exists δ. split; [right; split; [by right|done]|apply sl_po].
      * destruct Hstep as [[Hf _]|[E|E]].
        -- exfalso. destruct Hf as [E|[E|[E|E]]]; injection E as _ E; nt E.
        -- symmetry in E. apply shift_inv in E as ->. exists δ. split; [right; split; [by right|done]|apply sl_po].
        -- symmetry in E. apply dshift_inv in E as ->. rewrite pt_dual_dual. exists δ. split; [right; split; [by left|done]|apply sl_po].
      * exfalso. destruct Hstep as [[Hf _]|[E|E]].
        -- destruct Hf as [E|[E|[E|E]]]; injection E; intros; subst;
             first [nt Hs' | match goal with H : _ = _ |- _ => nt H end].
        -- apply (f_equal pt_off) in E. simpl in E. lia.
        -- apply (f_equal pt_off) in E. simpl in E. lia.
      * exfalso. destruct Hstep as [[Hf _]|[E|E]].
        -- destruct Hf as [E|[E|[E|E]]]; injection E; intros; subst;
             first [nt Hs' | match goal with H : _ = _ |- _ => nt H end].
        -- apply (f_equal pt_off) in E. simpl in E. lia.
        -- apply (f_equal pt_off) in E. simpl in E. lia.
    + intros s t z Hst [Hf _] Hz. destruct Hst as [[[-> | ->] ->]|[[-> | ->] ->]];
        destruct Hf as [E|[E|[E|E]]]; injection E; intros; subst;
        try (match goal with H : _ = _ |- _ => nt H end).
      all: rewrite ?ctx_r1_0, ?ctx_r1_f.
      all: first [ apply (sl_trans _ _ _ (ρ·0)); lawr | lawr ].
Qed.

Lemma r1_gen : gen_new sw_empty (Γnew a1r_L) r1_C.
Proof. apply gen_new1_gen, r1_gen1. Qed.

(** The premise of E-New in the lock-free mode. *)
Lemma r1_new_ok : new_ok (Some tt) sw_empty (Γnew a1r_L) r1_C.
Proof. apply gen_new_ok, r1_gen. Qed.
