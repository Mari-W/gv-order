(** * A request with its reply end, created at the payload field

      main   = let ⟨a, a′⟩ = new in
               let ∗ = spawn (λu. let ∗ = u in server a′) in client a
      client = let ⟨a, ⟨r, r′⟩⟩ = ⟨a, new⟩ in let a = send ⟨r, a⟩ in
               let ⟨u, r′⟩ = recv r′ in let ∗ = u in let ∗ = close r′ in close a
      server = let ⟨r, a′⟩ = recv a′ in let r = send ⟨∗, r⟩ in
               let ∗ = close r in close a′

    The carrier a sits at a fresh base ρ with the session
    !(ι₀. (!∗.Close)@ι₀).Close. The reply end r is created at the
    payload field ρ·0, so the message delivers it where it already
    sits, and r′ at (ρ·0)‾. A creation at a field states no fact, so
    every fact goes into the constraint of a:

      C_a = {ρ ≺ ρ·0, ρ ≺ (ρ·0)‾, (ρ·0)⁺ ≺ ρ⁺, (ρ·0)‾⁺ ≺ ρ‾⁺}

    - ρ ≺ ρ·0: the client sends on a at ρ while it holds r′ at (ρ·0)‾.
    - ρ ≺ (ρ·0)‾: E-Send asks ρ below the heads of the payload, the
      dual point (ρ·0)‾ of r.
    - (ρ·0)‾⁺ ≺ ρ‾⁺: the client receives on r′ at (ρ·0)‾ and closes it
      at (ρ·0)‾⁺ while it holds a at ρ⁺, whose head is ρ‾⁺.
    - (ρ·0)⁺ ≺ ρ⁺: the server sends on r at ρ·0 and closes it at (ρ·0)⁺
      while it holds a′ at ρ‾⁺, whose head is ρ⁺.

    The annotated term (alg-annot):

      main   = let ⟨a, a′⟩ = new[C_a, S_a] in …
      client = let ⟨a, ⟨r, r′⟩⟩ = ⟨a, new[ρ·0, !∗.Close]⟩ in …

    [rf_dftyped] types main and [rf_deadlock_free] proves it deadlock
    free by soundness. *)

From GV Require Export examples.Tools2.
From GV Require Import static.FundamentalProc.

(** r : !∗.Close, r′ : ?∗.Close. *)
Definition Sd : sty := SSeq (SSnd 0 TUnit) SEnd.
(** The payload, an end of Sd at the field ι₀. *)
Definition Tr : ty := TSess Sd (pvar 0) None tinf.
(** a : !(ι₀. (!∗.Close)@ι₀).Close. *)
Definition Sa : sty := SSeq (SSnd 1 Tr) SEnd.

Abbreviation ρ := (pvar 0).

(** The constraint of a, over ρ = 0. *)
Definition rf_L (g : fact) : Prop :=
  g = FLt ρ (ρ·0) ∨ g = FLt ρ (ρ·0)‾ ∨ g = FLt (ρ·0)⁺ ρ⁺ ∨ g = FLt (ρ·0)‾⁺ ρ‾⁺.

(** The offset of the base a point descends from. *)
Fixpoint pn_roff (p : pname) (o : nat) : nat :=
  match p with NField q b _ => pn_roff q b | _ => o end.
Definition pt_roff (x : point) : nat := pn_roff (pt_name x) (pt_off x).

Lemma rf_wf_new : wf_new (bcs_of rf_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_roff x, pt_depth x, pt_off x))).
  - intros x y [E|[E|[E|E]]]; injection E as -> ->; split; reflexivity.
  - intros [p b o]. unfold lex3, pt_roff, pt_depth. destruct p; simpl; lia.
  - intros x y [E|[E|[E|E]]]; injection E as -> ->; unfold lex3, pt_roff, pt_depth; simpl; lia.
Qed.
#[global] Hint Resolve rf_wf_new : wfnew.

Abbreviation Γrf := (Γnew rf_L).

Lemma rf_law x y : rf_L (FLt x y) → slt sw_empty Γrf x y.
Proof.
  intros Hf. apply law_slt'; [done|].
  destruct Hf as [E|[E|[E|E]]]; injection E as -> ->; cbn; lia.
Qed.

Ltac law := apply rf_law; hnf; repeat first [left; reflexivity | right]; reflexivity.

(** ** The server *)

Definition server (k : nat) : expr :=
  LetP (ERecv (Var k)) (ELet (ESend (Pair EUnit (Var 1))) (LetU (EClose (Var 0)) (EClose (Var 1)))).

(** ** The client *)

Definition client (k : nat) : expr :=
  LetP (Pair (Var k) ENew) (LetP (Var 0)
    (ELet (ESend (Pair (Var 1) (Var 3)))
      (LetP (ERecv (Var 1)) (LetU (Var 1) (LetU (EClose (Var 0)) (EClose (Var 2))))))).

Definition rf_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (server 1)))) (client 1)).

Theorem rf_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) rf_main TUnit.
Proof.
  unfold rf_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ Sa None None); [spare_tac|apply rf_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γrf.
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (server 1)))) EUnit| |].
  - (* the server, a′ at ρ‾ *)
    eapply d_spawn_lam. unfold server.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := ρ‾) (m := 1) (T := Tr) (S0 := dual Sa);
        [done|split; [split; done|intros a Ha; injection Ha as <-; lia]
        |apply ub_below_nil; [bot_false|intros y Hy; heads_cases Hy]
        |eapply d_var'; [reflexivity|spare_tac]]. }
    (* r at ρ·0, a′ at ρ‾⁺ *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 1))) EUnit| |].
    { eapply d_send with (x := ρ·0) (m := 0) (T := TUnit) (S0 := Sd);
        [done|exact I|done|cbn; set_solver| |].
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
        eapply sl_trans; [apply sl_po|law].
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (ρ·0)⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. law. }
    eapply d_close with (S0 := SEnd) (x := ρ‾⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* the client, a at ρ *)
    unfold client.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Pair (Var 1) ENew) EUnit| |].
    { eapply (d_new_at _ _ _ _ _ _ 0 Sa ρ Sd); [done|reflexivity| |contr_tac]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* r at ρ·0, r′ at (ρ·0)‾ *)
    eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair (Var 1) (Var 3))) EUnit| |].
    { eapply d_send with (x := ρ) (m := 1) (T := Tr) (S0 := Sa);
        [done|split; [split; done|intros a Ha; injection Ha as <-; lia]|done| | |].
      - intros y Hy. cbn in Hy. set_unfold in Hy. subst. law.
      - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. law.
      - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 1) (Var 3)| |].
        + eapply d_var'; [reflexivity|]. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    (* a at ρ⁺ *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
    { eapply d_recv with (x := (ρ·0)‾) (m := 0) (T := TUnit) (S0 := dual Sd);
        [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
      eapply sl_trans; [apply sl_po|law]. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 0)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := (ρ·0)‾⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. law. }
    eapply d_close with (S0 := SEnd) (x := ρ⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** The merged judgment at N = ∞ types main, by conservativity. *)
Theorem rf_typed : typed sw_empty None ∅ hc_empty [] (∅, None) rf_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ rf_dftyped). Qed.

(** Deadlock freedom of the program, by soundness of one closed thread. *)
Theorem rf_deadlock_free : deadlock_free (∅, {[+ rf_main +]}).
Proof.
  apply (soundness_source sw_empty rf_main TUnit); [apply sw_empty_acyc|constructor|].
  exact rf_dftyped.
Qed.
