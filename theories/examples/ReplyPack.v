(** * A request with its reply end, created at a fresh base and packed

    The program of examples/ReplyField.v, with the reply end r created
    at its own fresh base σ and sent as an existential package

      a : !(ι₀. ∃^ℓ σ′. C_p. (!∗.Close)@σ′).Close

    The lower bound ℓ is a point of the payload scope, so it names ι₀ or
    a constant and never σ′. E-Send asks ρ ≺ ℓ[ρ·0] and no ⊥ flag, and
    E-Pack asks ℓ ≼ σ‾ at the witness and C_p ⊢ ℓ ≼ σ′‾ under the binder
    ([ex_wf]). ℓ = ⊥ fails E-Send, no bound fails E-Pack (the package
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
               let a = send ⟨pack[σ] r : ∃^{ρ·0} σ′. C_p[ρ·0]. (!∗.Close)@σ′, a⟩ in …
      server = let ⟨r, a′⟩ = recv a′ in
               open r : ∗ in let r = send ⟨∗, r⟩ in …

    [rp1_dftyped], [rp2_dftyped] type main, [rp1_deadlock_free],
    [rp2_deadlock_free] prove it deadlock free by soundness. *)

From GV Require Export examples.GenNew.
From GV Require Import static.FundamentalProc.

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
    1. E-Pack asks ℓ ≼ σ‾ and C_p at σ. With ℓ = ρ·0 and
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
    because E-Pack asks ℓ ≼ σ‾ and σ‾ ≺ σ⁺ ≺ ρ·0. With E-Send, ρ ≺ ℓ ≺ ρ·0,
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
  - constructor; [|constructor]. intros a Ha. cbn in Ha. injection Ha as <-. lia.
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
  eapply d_let; [apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Sa1 None None); [spare_tac|apply a1_wf_new|contr_tac]. }
  eapply d_open with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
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
    eapply d_open with (i := 1) (lb := LPt (ρ·0)) (m := 1) (C := BCs [ρ·0] p1_P)
      (T := TSess Sd (pvar 0) None tinf); [reflexivity|cbn; tauto|apply pk1_cons|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_let; [apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| |].
    { eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sd);
        [done|exact I|done|cbn; set_solver| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        apply (sl_trans _ _ _ (pvar 0)⁺); [apply sl_po|].
        apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
        + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
        + old_fact (FLt (ρ·0)⁺ ρ⁺).
      - eapply d_pair; [apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [done| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ ((pvar 1)·0)⁺).
      + new_fact (FLt (pvar 0)⁺ (pvar 1)⁺).
      + old_fact (FLt (ρ·0)⁺ ρ⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)‾⁺); [done|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* the client, a at ρ *)
    unfold client. cbn [Nat.add].
    eapply d_let; [apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { eapply d_new_acyc with (S := Sd) (a1 := None) (a2 := None) (m1 := tinf) (m2 := tinf);
        [apply spare_unl; spare_tac|apply r1_acyc|contr_tac]. }
    (* open r's existential: σ = 0, ρ = 1 *)
    eapply d_open with (i := 0); [reflexivity|cbn; tauto|apply (proj2 r1_acyc)|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* r at σ, r′ at σ‾, a at ρ *)
    eapply d_let; [apply tsplit_empty|lsplit_tac (ESend (Pair (Var 1) (Var 4))) EUnit| |].
    { eapply d_send with (x := pvar 1) (m := 1) (T := Tpk1) (S0 := Sa1);
        [done|apply Tpk1_scoped|done| | |].
      - intros y Hy. cbn in Hy. set_unfold in Hy. subst. old_fact (FLt ρ (ρ·0)).
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        new_fact (FLt (pvar 1) (pvar 0)).
      - eapply d_pair; [apply tsplit_empty|lsplit_tac (Var 1) (Var 4)| |].
        + (* pack[σ] r *)
          eapply d_pack with (xs := pvar 0 :: []); [done| | | |].
          * apply hold_at_env. intros f x y [-> | ->] _ E; injection E as <- <-.
            -- new_fact (FLt ((pvar 1)·0) (pvar 0)‾).
            -- new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)⁺).
          * split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
            new_fact (FLt ((pvar 1)·0) (pvar 0)‾).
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
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [done| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)⁺); [done|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact None|exact tinf].
Qed.

Theorem rp1_typed : typed sw_empty None ∅ hc_empty [] (∅, None) rp_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ rp1_dftyped). Qed.

Theorem rp1_deadlock_free : deadlock_free (∅, {[+ rp_main +]}).
Proof.
  apply (soundness_source sw_empty rp_main TUnit); [apply sw_empty_acyc|apply sw_empty_acyc|constructor|].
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
  - constructor; [|constructor]. intros a Ha. cbn in Ha. injection Ha as <-. lia.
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
  eapply d_let; [apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Sa2 None None); [spare_tac|apply a2_wf_new|contr_tac]. }
  eapply d_open with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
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
    eapply d_open with (i := 1) (lb := LPt (ρ·0)‾) (m := 1) (C := BCs [ρ·0] p2_P)
      (T := TSess Sd (pvar 0) None tinf); [reflexivity|cbn; tauto|apply pk2_cons|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_let; [apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| |].
    { eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := Sd);
        [done|exact I|done|cbn; set_solver| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        apply (sl_trans _ _ _ (pvar 0)⁺); [apply sl_po|].
        apply (sl_trans _ _ _ ((pvar 1)·0)).
        + new_fact (FLt (pvar 0)⁺ (pvar 1)).
        + old_fact (FLt (ρ·0) ρ⁺).
      - eapply d_pair; [apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺); [done| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      apply (sl_trans _ _ _ ((pvar 1)·0)).
      + new_fact (FLt (pvar 0)⁺ (pvar 1)).
      + old_fact (FLt (ρ·0) ρ⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)‾⁺); [done|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - unfold client. cbn [Nat.add].
    eapply d_let; [apply tsplit_empty|lsplit_tac ENew EUnit| |].
    { eapply d_new_acyc with (S := Sd) (a1 := None) (a2 := None) (m1 := tinf) (m2 := tinf);
        [apply spare_unl; spare_tac|apply r2_acyc|contr_tac]. }
    eapply d_open with (i := 0); [reflexivity|cbn; tauto|apply (proj2 r2_acyc)|].
    rewrite tenv_pinst_empty, sf_pinst_empty.
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty].
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_let; [apply tsplit_empty|lsplit_tac (ESend (Pair (Var 1) (Var 4))) EUnit| |].
    { eapply d_send with (x := pvar 1) (m := 1) (T := Tpk2) (S0 := Sa2);
        [done|apply Tpk2_scoped|done| | |].
      - intros y Hy. cbn in Hy. set_unfold in Hy. subst. old_fact (FLt ρ (ρ·0)‾).
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        new_fact (FLt (pvar 1) (pvar 0)).
      - eapply d_pair; [apply tsplit_empty|lsplit_tac (Var 1) (Var 4)| |].
        + eapply d_pack with (xs := pvar 0 :: []); [done| | | |].
          * apply hold_at_env. intros f x y [-> | ->] _ E; injection E as <- <-.
            -- new_fact (FLt ((pvar 1)·0)‾ (pvar 0)‾).
            -- new_fact (FLt (pvar 0)⁺ ((pvar 1)·0)).
          * split; [|done]. intros y Hy. cbn in Hy. set_unfold in Hy. subst. right.
            new_fact (FLt ((pvar 1)·0)‾ (pvar 0)‾).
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
    { eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺); [done| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      new_fact (FLt (pvar 0)‾⁺ (pvar 1)‾⁺). }
    eapply d_close with (S0 := SEnd) (x := (pvar 1)⁺); [done|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact None|exact tinf].
Qed.

Theorem rp2_typed : typed sw_empty None ∅ hc_empty [] (∅, None) rp_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ rp2_dftyped). Qed.

Theorem rp2_deadlock_free : deadlock_free (∅, {[+ rp_main +]}).
Proof.
  apply (soundness_source sw_empty rp_main TUnit); [apply sw_empty_acyc|apply sw_empty_acyc|constructor|].
  exact rp2_dftyped.
Qed.
