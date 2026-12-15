(** * many with a finite constraint (retype-finite, 2026-12-15)

    The program [fm_main] of examples/FreshMany.v, the same term,
    retyped after .claude/notes/redesign/constraint-theory-2026-12-15.md,
    section 1.2. FreshMany.v states the box constraint with the family
    δ+k ≺ κ, δ+k ≺ κ‾ for every k. The body acts at δ, δ+1 and δ+2
    only, and program order puts δ+j below δ+2, so five facts suffice:

      Φ = {ι ≺ κ, ι ≺ κ‾, ι ≺ δ‾, δ+2 ≺ κ, δ+2 ≺ κ‾}      δ = ι·0

    The laws of main are Φ at (ρ, ρ·1), five facts.

    - [fmf_dftyped]      : main types at N = ∞ over the empty world.
    - [fmf_deadlock_free]: deadlock freedom by [soundness_source]. *)

From GV Require Export examples.FreshMany.
From GV Require Import static.FundamentalProc.

Definition fmf_P (g : fact) : Prop :=
  g = FLt (pvar 0) (pvar 1) ∨ g = FLt (pvar 0) (pvar 1)‾ ∨ g = FLt (pvar 0) (fmd 0)‾ ∨
  g = FLt (fmd 2) (pvar 1) ∨ g = FLt (fmd 2) (pvar 1)‾.
Definition fmf_C : bcs := BCs [] fmf_P.

Definition fmf_ty : ty := box1 2 fmf_C (pvar 1) fm_T.

Ltac fin_disj := hnf; repeat first [left; reflexivity | right]; reflexivity.

Section body.
  Context (W : sworld) (Γ : hctx) (n : nat).
  Local Abbreviation Γb := (Γbox 2 fmf_C (pvar 1) Γ).

  Lemma fmf_hyp x y : fmf_P (FLt x y) → fact_scoped 2 (FLt x y) → slt W Γb x y.
  Proof. intros Hf Hs. eapply (hyp_slt_ids _ _ fmf_P 2); [exact (Γbox_in 2 fmf_C (pvar 1) Γ)|done|done]. Qed.

  (** A fact of Φ, or one reached from δ or δ+1 by program order. *)
  Ltac fmf0 := apply fmf_hyp; [fin_disj|simpl; lia].
  Ltac fmf := first [ fmf0
                    | eapply sl_trans; [apply sl_po|]; fmf0
                    | eapply sl_trans; [apply sl_po|]; eapply sl_trans; [apply sl_po|]; fmf0 ].

  Ltac normF :=
    cbn [lenv_bot hbot orb]; rewrite ?lenv_bot_nones; unfold fmf_ty, box1;
    cbn [hbot orb sf_unionb fst snd].

  Ltac fut x :=
    apply (ub_below_gen _ _ x (pvar 1));
      [ let y := fresh "y" in let Hy := fresh "Hy" in
        intros y Hy; revert Hy; normF; intros Hy; heads_cases Hy; fmf
      | normF; reflexivity  | right; fmf ].

  Lemma fmf_body :
    dftyped W ∅ Γb (Some fm_T :: Some fmf_ty :: nones n) (∅, Some (RAbove (pvar 1))) fm_e TUnit.
  Proof.
    unfold fm_e.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Pair (Var 1) ENew) EUnit| |].
    { eapply (d_new_at _ _ _ _ _ _ 0 SEnd (pvar 0) Sdd); [done|reflexivity| |contr_tac]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn fm_thunk) EUnit| |].
    { eapply d_spawn_lam. unfold fm_thunk.
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 1)) EUnit| |].
      { eapply d_recv with (x := (fmd 0)‾) (m := 0) (T := TUnit) (S0 := dual Sdd);
          [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
        apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 0)) EUnit| |].
      { eapply d_recv with (x := pt_shift 1 (fmd 0)‾) (m := 0) (T := TUnit) (S0 := dual Sd1);
          [done|exact I| |eapply d_var'; [reflexivity|spare_tac]].
        apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
      { eapply d_var'; [reflexivity|]. spare_tac. }
      eapply d_close with (S0 := SEnd) (x := pt_shift 1 (pt_shift 1 (fmd 0)‾)); [by left|apply ub_below_empty|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 3)) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := pvar 0); [by left|fut (pvar 0)|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (ESend (Pair EUnit (ESend (Pair EUnit (Var 1)))))) EUnit| |].
    { eapply d_close with (S0 := SEnd) (x := pt_shift 1 (pt_shift 1 (fmd 0))); [by left|fut (fmd 2)|].
      eapply d_send with (x := pt_shift 1 (fmd 0)) (m := 0) (T := TUnit) (S0 := Sd1);
        [done|exact I|done|cbn; set_solver|fut (fmd 1)|].
      eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (ESend (Pair EUnit (Var 1)))| |].
      - apply d_unit'. spare_tac.
      - eapply d_send with (x := fmd 0) (m := 0) (T := TUnit) (S0 := Sdd);
          [done|exact I|done|cbn; set_solver|fut (fmd 0)|].
        eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 1)| |].
        + apply d_unit'. spare_tac.
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := pvar 1); [by left| |eapply d_var'; [reflexivity|spare_tac]].
    apply (ub_below_var _ _ _ (pvar 1) _); [set_solver|by left].
    Unshelve. all: first [exact I|exact None|exact tinf].
  Qed.
End body.

Lemma fmf_box_typed W Γ n F : dftyped W ∅ Γ (nones n) F fm_box fmf_ty.
Proof. apply box1_typed; [contr_tac|exact I|reflexivity|apply fmf_body]. Qed.

(** ** main *)

(** The laws, Φ at (ρ, ρ·1). *)
Definition fmf_L (g : fact) : Prop :=
  g = FLt (pvar 0) ((pvar 0)·1) ∨ g = FLt (pvar 0) ((pvar 0)·1)‾ ∨ g = FLt (pvar 0) ((pvar 0)·0)‾ ∨
  g = FLt (pt_shift 2 ((pvar 0)·0)) ((pvar 0)·1) ∨ g = FLt (pt_shift 2 ((pvar 0)·0)) ((pvar 0)·1)‾.

Lemma fmf_wf_new : wf_new (bcs_of fmf_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_fsum x, pt_off x, pt_depth x))).
  - intros x y Hf. destruct Hf as [E|[E|[E|[E|E]]]]; injection E as -> ->; split; reflexivity.
  - intros x. unfold lex3, pt_fsum, pt_depth. simpl. lia.
  - intros x y Hf. destruct Hf as [E|[E|[E|[E|E]]]]; injection E as -> ->; unfold pt_fsum, pt_depth; simpl; lia.
Qed.
#[global] Hint Resolve fmf_wf_new : wfnew.

Lemma fmf_hold : hold_at W_fm (Γnew fmf_L) fmf_C fm_xs.
Proof.
  apply hold_at_nil. intros f Hf _.
  destruct (fact_map (pt_inst (plist fm_xs)) f) as [x y] eqn:E.
  destruct Hf as [->|[->|[->|[->| ->]]]]; simpl in E; injection E as <- <-;
    (apply law_slt'; [fin_disj|simpl; lia]).
Qed.

Lemma fmf_force n F e :
  dftyped W_fm ∅ (Γnew fmf_L) (nones n) F e fmf_ty →
  dftyped W_fm ∅ (Γnew fmf_L) (nones n) F (EForce e)
    (TLolli (UPt ((pvar 0)·1)) LNone None (TProd (TSess SEnd (pvar 0) None tinf) (TSess SEnd ((pvar 0)·1) None tinf)) TUnit None).
Proof.
  intros H.
  assert (sinst_ty (slist []) (ty_inst fm_xs
            (TLolli (UPt (pvar 1)) LNone None fm_T TUnit None)) =
    TLolli (UPt ((pvar 0)·1)) LNone None (TProd (TSess SEnd (pvar 0) None tinf) (TSess SEnd ((pvar 0)·1) None tinf)) TUnit None) as <-.
  { rewrite sinst_nil. reflexivity. }
  eapply d_force_at with (ub := None) (c := None) (C := fmf_C);
    [done|apply fmf_hold|done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|exact H].
Qed.

Theorem fmf_dftyped : dftyped W_fm ∅ hc_empty [] (∅, None) fm_main TUnit.
Proof.
  unfold fm_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ fmf_L SEnd None None); [spare_tac|apply fmf_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew fmf_L).
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Pair (Var 1) ENew) EUnit| |].
  { eapply (d_new_at _ _ _ _ _ _ 1 SEnd (pvar 0) SEnd); [done|reflexivity| |contr_tac]. spare_tac. }
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 5))))) EUnit| |].
  { eapply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := (pvar 0)‾); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 1))))) EUnit| |].
  { eapply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := ((pvar 0)·1)‾); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_app; [shelve|apply tsplit_empty|lsplit_tac (EForce fm_box) EUnit|apply ubu_below_empty| |].
  - apply (fmf_force 7). by apply fmf_box_typed.
  - eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac (Var 3) EUnit| |].
    + eapply d_var'; [reflexivity|]. spare_tac.
    + eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** Deadlock freedom of the program with five facts. *)
Theorem fmf_deadlock_free : deadlock_free (∅, {[+ fm_main +]}).
Proof. exact (soundness_source W_fm fm_main TUnit (swf_sacyc _ W_fm_wf) ltac:(constructor) fmf_dftyped). Qed.
