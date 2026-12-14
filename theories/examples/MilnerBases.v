(** * Milner's cyclic scheduler with one fresh base per channel

    The program of [examples/MilnerSched.v] with the same agents, where
    each of the six creations binds its own base. Channel k sits at the
    base ι_k, its sending end at ι_k, its receiving end at ι_k‾.

      c_0, d_1 : ι_0    a_1, b_1 : ι_1    c_1, d_2 : ι_2
      a_2, b_2 : ι_3    c_2, d_0 : ι_4    a_0, b_0 : ι_5

    main creates the six channels in this order and opens each
    existential right after its creation. Then it takes the six pairs
    apart. The ends then sit at the same variables as in
    [ms_main], so the agents are the terms [ms_ag0] to [ms_col2] of
    MilnerSched.v.

    Each fact of [ms_base] relates the points of two channels, and its
    lower point lies at the older one. The creation of channel k states
    the facts whose upper point lies at ι_k, each at the shift of its
    lower point, x⁺ ≺ y. The fact x ≺ y follows from x⁺ ≺ y and the
    law x ≺ x⁺ of the world.

      Φ_0 = ∅
      Φ_1 = {ι_0‾⁺ ≺ ι_1‾}
      Φ_2 = {ι_0‾⁺ ≺ ι_2‾, ι_1⁺ ≺ ι_2‾}
      Φ_3 = {ι_2‾⁺ ≺ ι_3‾}
      Φ_4 = {ι_2‾⁺ ≺ ι_4‾, ι_3⁺ ≺ ι_4‾, ι_0⁺ ≺ ι_4}
      Φ_5 = {ι_0⁺ ≺ ι_5‾, ι_4‾⁺ ≺ ι_5‾}

    Every upper point lies in the tree of the new base and no lower
    point does, so each Φ_k is (wf-new) ([mb_wf_new]). It orders new
    points above old ones and no two old points, and conservativity
    holds at each opening.

    - [mb_dftyped]      : the program types at N = ∞ over the empty world.
    - [mb_deadlock_free]: the closed program is deadlock free. *)

From GV Require Export examples.GenNew.
From GV Require Import examples.MilnerSched.

(** ** The program *)

(** Six creations, each pair bound and its existential opened, then the
    six pairs taken apart, the first creation first. Pair k sits at
    variable 5 + k when it is taken apart. *)
Definition mb_main : expr :=
  ELet ENew (ELet ENew (ELet ENew (ELet ENew (ELet ENew (ELet ENew
  (LetP (Var 5) (LetP (Var 6) (LetP (Var 7) (LetP (Var 8) (LetP (Var 9) (LetP (Var 10)
    (LetU (ESpawn ms_ag1)
      (LetU (ESpawn ms_ag2)
        (LetU (ESpawn ms_col0)
          (LetU (ESpawn ms_col1)
            (LetU (ESpawn ms_col2) ms_ag0)))))))))))))))).

(** ** The constraints of the creations *)

(** The facts x ≺ y whose shifts x⁺ ≺ y the creation of channel k
    states, with ι j the base of channel j. *)
Definition mb_facts (k : nat) (ι : nat → point) : list fact :=
  match k with
  | 1 => FLt (ι 0)‾ (ι 1)‾ :: nil
  | 2 => FLt (ι 0)‾ (ι 2)‾ :: FLt (ι 1) (ι 2)‾ :: nil
  | 3 => FLt (ι 2)‾ (ι 3)‾ :: nil
  | 4 => FLt (ι 2)‾ (ι 4)‾ :: FLt (ι 3) (ι 4)‾ :: FLt (ι 0) (ι 4) :: nil
  | 5 => FLt (ι 0) (ι 5)‾ :: FLt (ι 4)‾ (ι 5)‾ :: nil
  | _ => []
  end.

(** In Φ_k the new base ι_k is variable 0 and ι_j for j < k is variable
    k - j, the point k - j - 1 of the environment [ids k]. *)
Abbreviation nb k j := (pvar (k - j)).

Definition mb_P (k : nat) (g : fact) : Prop :=
  ∃ x y, In (FLt x y) (mb_facts k (λ j, nb k j)) ∧ g = FLt x⁺ y.

Definition mb_C (k : nat) : bcs := BCs (ids k) (mb_P k).

Lemma mb_P_tree k x y : mb_P k (FLt x y) → in_tree0 y ∧ ¬ in_tree0 x.
Proof.
  intros (x0 & y0 & Hin & E); injection E as -> ->;
    destruct k as [|[|[|[|[|[|k]]]]]]; cbn in Hin;
    repeat match type of Hin with _ ∨ _ => destruct Hin as [Hin|Hin] end;
    try contradiction; injection Hin as <- <-; (split; [reflexivity|intros Hx; nt Hx]).
Qed.

Lemma mb_wf_new k : wf_new (mb_C k).
Proof.
  split.
  - intros x y Hf _. exact (proj1 (mb_P_tree k x y Hf)).
  - apply wf_step_po. intros x y [Hf _] Hx _. exact (proj2 (mb_P_tree k x y Hf) Hx).
Qed.

(** The context after the six openings. *)
Fixpoint mbΓ (k : nat) : hctx :=
  match k with 0 => hc_empty | S k => hc_open 1 (mb_C k) (mbΓ k) end.

(** In the context after the six openings ι_j is variable 5 - j. *)
Abbreviation mbp j := (pvar (5 - j)).

(** A fact of Φ_k after the 5 - k later openings, given at its creation
    as x ≺ y in the naming of Φ_k. *)
Ltac mb_mem n :=
  lazymatch n with
  | 0 => apply in_open_new
  | S ?m => apply in_open_old; mb_mem m
  end.

Ltac mb_hyp n f :=
  eapply (slt_hyp_env _ _ _ _ f);
  [mb_mem n| |cbn; lia|reflexivity];
  cbn [bc_facts bcs_inst mb_C]; unfold mb_P.

(** Φ_k states x⁺ ≺ y. The fact x ≺ y follows with the law x ≺ x⁺. *)
Ltac mb_fact n x y :=
  first [ mb_hyp n (FLt x⁺ y); exists x, y; split; [cbn; disj_tac|reflexivity]
        | eapply sl_trans; [apply sl_po|];
          mb_hyp n (FLt x⁺ y); exists x, y; split; [cbn; disj_tac|reflexivity] ].

Ltac mb_any :=
  first [ mb_fact 4 ((nb 1 0)‾) ((nb 1 1)‾)
        | mb_fact 3 ((nb 2 0)‾) ((nb 2 2)‾) | mb_fact 3 (nb 2 1) ((nb 2 2)‾)
        | mb_fact 2 ((nb 3 2)‾) ((nb 3 3)‾)
        | mb_fact 1 ((nb 4 2)‾) ((nb 4 4)‾) | mb_fact 1 (nb 4 3) ((nb 4 4)‾)
        | mb_fact 1 (nb 4 0) (nb 4 4)
        | mb_fact 0 (nb 5 0) ((nb 5 5)‾) | mb_fact 0 ((nb 5 4)‾) ((nb 5 5)‾) ].

(** ** The derivation *)

Ltac mb_ub :=
  apply ub_below_novar;
    [intros ? Hy; cbn [sf_unionb fst snd lenv_bot hbot orb] in Hy; heads_cases Hy; mb_any|reflexivity].

Ltac mb_recvclose y pp :=
  unfold recvclose;
  eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var y)) EUnit| |];
  [ eapply d_recv with (x := pp) (m := 0) (T := TUnit) (S0 := dual Sm);
      [done|exact I| |eapply d_var'; [reflexivity|spare_tac]];
    mb_ub
  | eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |];
    [ eapply d_var'; [reflexivity|]; spare_tac
    | eapply d_close with (S0 := SEnd) (x := pp⁺); [by left| |eapply d_var'; [reflexivity|spare_tac]];
      first [apply ub_below_empty|mb_ub] ] ].

Ltac mb_sendclose y pp :=
  unfold sendclose;
  eapply d_close with (S0 := SEnd) (x := pp⁺); [by left| |];
  [ first [apply ub_below_empty|mb_ub]
  | eapply d_send with (x := pp) (m := 0) (T := TUnit) (S0 := Sm);
      [done|exact I|done|cbn; set_solver| |];
    [ first [apply ub_below_empty|mb_ub]
    | eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var y)
                     |apply d_unit'; spare_tac|eapply d_var'; [reflexivity|spare_tac]] ] ].

(** Creation k at a fresh base with Φ_k, and the opening of its
    existential. *)
Ltac mb_new k :=
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |];
  [ eapply (d_new_gen _ _ _ _ (mb_C k) Sm None None);
      [spare_tac|apply wf_new_gen, mb_wf_new|contr_tac]
  | eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, mb_wf_new|];
    rewrite tenv_pinst_empty, sf_pinst_empty;
    cbn [lenv_pinst fmap list_fmap insert list_insert option_fmap option_map pinst_ty] ].

Ltac mb_unpack i :=
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var i) EUnit| |];
  [eapply d_var'; [reflexivity|]; spare_tac|].

Theorem mb_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) mb_main TUnit.
Proof.
  unfold mb_main.
  mb_new 0. mb_new 1. mb_new 2. mb_new 3. mb_new 4. mb_new 5.
  mb_unpack 5. mb_unpack 6. mb_unpack 7. mb_unpack 8. mb_unpack 9. mb_unpack 10.
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn ms_ag1) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (recvclose (Var 11)) EUnit| |].
    { mb_recvclose 11 ((mbp 0)‾). }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (sendclose (Var 10)) EUnit| |].
    { mb_sendclose 10 (mbp 1). }
    mb_sendclose 8 (mbp 2). }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn ms_ag2) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (recvclose (Var 7)) EUnit| |].
    { mb_recvclose 7 ((mbp 2)‾). }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (sendclose (Var 6)) EUnit| |].
    { mb_sendclose 6 (mbp 3). }
    mb_sendclose 4 (mbp 4). }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn ms_col0) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    mb_recvclose 1 ((mbp 5)‾). }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn ms_col1) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    mb_recvclose 9 ((mbp 1)‾). }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn ms_col2) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    mb_recvclose 5 ((mbp 3)‾). }
  unfold ms_ag0.
  eapply d_letu; [apply tsplit_empty|lsplit_tac (sendclose (Var 11)) EUnit| |].
  { mb_sendclose 11 (mbp 0). }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (recvclose (Var 2)) EUnit| |].
  { mb_recvclose 2 ((mbp 4)‾). }
  mb_sendclose 1 (mbp 5).
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem mb_deadlock_free : deadlock_free (∅, {[+ mb_main +]}).
Proof.
  apply (soundness_source sw_empty mb_main TUnit); [apply sw_empty_acyc|constructor|].
  exact mb_dftyped.
Qed.

Print Assumptions mb_dftyped.
Print Assumptions mb_deadlock_free.
