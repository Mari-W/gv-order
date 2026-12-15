(** * many is lock free with a finite constraint (retype-finite, 2026-12-15)

    examples/LFFreshMany.v with the five facts of examples/FreshManyFin.v
    in place of the infinite family. The term, the bound N = 8, the
    tickets and the credits are those of LFFreshMany.v. Only the box
    constraint and the laws of main change. *)

From GV Require Export examples.LFFreshMany examples.FreshManyFin.

Definition fmlf_ty : ty := lbox 2 fmf_C (Some (pvar 1)) fml_T TUnit.

Section body.
  Context (W : sworld) (Γ : hctx) (n : nat).
  Local Abbreviation Γb := (Γbox 2 fmf_C (pvar 1) Γ).

  Lemma fmlf_hyp x y : fmf_P (FLt x y) → fact_scoped 2 (FLt x y) → slt W Γb x y.
  Proof. intros Hf Hs. eapply (hyp_slt_ids _ _ fmf_P 2); [exact (Γbox_in 2 fmf_C (pvar 1) Γ)|done|done]. Qed.

  Ltac fmf0 := apply fmlf_hyp; [fin_disj|simpl; lia].
  Ltac fmf := first [ fmf0
                    | eapply sl_trans; [apply sl_po|]; fmf0
                    | eapply sl_trans; [apply sl_po|]; eapply sl_trans; [apply sl_po|]; fmf0 ].

  Ltac normF :=
    cbn [lenv_bot hbot orb]; rewrite ?lenv_bot_nones; unfold fmlf_ty, lbox;
    cbn [hbot orb sf_unionb fst snd].

  Ltac fut x :=
    apply (ub_below_gen _ _ x (pvar 1));
      [ let y := fresh "y" in let Hy := fresh "Hy" in
        intros y Hy; revert Hy; normF; intros Hy; heads_cases Hy; fmf
      | normF; reflexivity  | right; fmf ].

  Lemma fmlf_body : ∃ c,
    typed W (Some tt) ∅ Γb (Some fml_T :: Some fmlf_ty :: nones n) (∅, Some (RAbove (pvar 1))) fm_e TUnit c.
  Proof.
    eexists _.
    { unfold fm_e.
    eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_letp_; [lsplit_tac (Pair (Var 1) ENew) EUnit| | | ].
    { eapply (e_new_at' _ (Some 8) _ _ _ _ _ 0 SEnd (pvar 0) _ _ Sdd); [done|shelve|reflexivity| |contr_tac]. spare_tac. }
    lage_tac.
    eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_letu_; [lsplit_tac (ESpawn fm_thunk) EUnit| | | ].
    { (* the thunk receives twice on d′ and closes it *)
      eapply e_spawn_lam; [apply thage_empty|lage_tac|]. unfold fm_thunk.
      eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      eapply e_letp_; [lsplit_tac (ERecv (Var 1)) EUnit| | | ].
      { eapply e_recv with (x := (fmd 0)‾) (m := 0) (T := TUnit) (S0 := dual Sdd);
          [done|exact I| |eapply e_var'; [reflexivity|spare_tac]].
        apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      lage_tac.
      eapply e_letu_; [lsplit_tac (Var 1) EUnit| | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      eapply e_letp_; [lsplit_tac (ERecv (Var 0)) EUnit| | | ].
      { eapply e_recv with (x := pt_shift 1 (fmd 0)‾) (m := 0) (T := TUnit) (S0 := dual Sd1);
          [done|exact I| |eapply e_var'; [reflexivity|spare_tac]].
        apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy. }
      lage_tac.
      eapply e_letu_; [lsplit_tac (Var 1) EUnit| | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      eapply e_close with (S0 := SEnd) (x := pt_shift 1 (pt_shift 1 (fmd 0)‾)); [by left|apply ub_below_empty|].
      eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_letu_; [lsplit_tac (EClose (Var 3)) EUnit| | | ].
    { eapply e_close with (S0 := SEnd) (x := pvar 0); [by left|fut (pvar 0)|].
      eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_letu_; [lsplit_tac (EClose (ESend (Pair EUnit (ESend (Pair EUnit (Var 1)))))) EUnit| | | ].
    { eapply e_close with (S0 := SEnd) (x := pt_shift 1 (pt_shift 1 (fmd 0))); [by left|fut (fmd 2)|].
      eapply e_send with (x := pt_shift 1 (fmd 0)) (m := 0) (T := TUnit) (Tp := TUnit) (S0 := Sd1);
        [done|exact I|split; [done|cbn; set_solver]|fut (fmd 1)| |age_tac|shelve].
      eapply e_pair_; [shelve|shelve|lsplit_tac EUnit (ESend (Pair EUnit (Var 1)))| | | | ].
      { apply e_unit'. spare_tac. }
      lage_tac.
      { eapply e_send with (x := fmd 0) (m := 0) (T := TUnit) (Tp := TUnit) (S0 := Sdd);
          [done|exact I|split; [done|cbn; set_solver]|fut (fmd 0)| |age_tac|shelve].
        eapply e_pair_; [shelve|shelve|lsplit_tac EUnit (Var 1)| | | | ].
        { apply e_unit'. spare_tac. }
        lage_tac.
        { eapply e_var'; [reflexivity|]. spare_tac. }
        age_tac. }
      age_tac. }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := pvar 1); [by left| |eapply e_var'; [reflexivity|spare_tac]].
    apply (ub_below_var _ _ _ (pvar 1) _); [set_solver|by left]. }
    Unshelve. all: first [exact I | apply tsub_refl | exact None | simpl; lia].
  Qed.
End body.

Lemma fmlf_box_typed W Γ n F : typed W (Some tt) ∅ Γ (nones n) F fm_box fmlf_ty (Some 0).
Proof.
  destruct (fmlf_body W Γ n) as (c & Hb).
  eapply lbox_typed; [contr_tac|contr_tac|exact I|reflexivity|exact Hb].
Qed.

Lemma fmlf_typedN : ∃ c, typed W_fm (Some tt) ∅ hc_empty [] (∅, None) fm_main TUnit c.
Proof.
  eexists _.
  { unfold fm_main, let_new.
  eapply e_let_; [shelve|apply lsplit_nil| | | ].
  { eapply (e_new_tk _ _ _ _ _ _ SEnd (Some 5, Some 8) (Some 3, Some 8)); [spare_tac|apply fmf_wf_new|split_and!; [split; simpl; lia|apply tfin_fin; by eexists..]|contr_tac]. }
  lage_tac.
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew fmf_L).
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letp_; [lsplit_tac (Pair (Var 1) ENew) EUnit| | | ].
  { eapply (e_new_at' _ (Some 8) _ _ _ _ _ 1 SEnd (pvar 0) _ _ SEnd); [done|shelve|reflexivity| |contr_tac]. spare_tac. }
  lage_tac.
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 5))))) EUnit| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := (pvar 0)‾); [by left|apply ub_below_empty|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 1))))) EUnit| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := ((pvar 0)·1)‾); [by left|apply ub_below_empty|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_app_; [shelve|lsplit_tac (EForce fm_box) EUnit|apply ubu_below_empty| | | |shelve].
  { eapply (lbox_force_eq _ _ _ _ _ _ 2 fmf_C (Some (pvar 1)) fml_T TUnit fm_xs _ (UPt ((pvar 0)·1)) (TProd (TSess SEnd (pvar 0) (Some 4) (Some 5, Some 8)) (TSess SEnd ((pvar 0)·1) (Some 4) (Some 5, Some 8))));
      [done|apply fmf_hold|done|done|done|].
    apply (fmlf_box_typed _ _ 7). }
  lage_tac.
  eapply e_pair_; [shelve|shelve|lsplit_tac (Var 3) EUnit| | | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  { eapply e_var'; [reflexivity|]. spare_tac. }
  age_tac. }
  Unshelve. all: first [exact I | apply tsub_refl | exact None | simpl; lia | simpl; done].
Qed.

Theorem fmf_lftyped : ∃ N, ∅ ⊩^(khalf (Some N)) _ W_fm (∅, {[+ fm_main +]}) : TUnit.
Proof.
  destruct fmlf_typedN as (c & Ht). exists 8.
  eapply lf_main_typed; [apply W_fm_wf|constructor|exact Ht].
Qed.

Theorem fmf_lock_free : excluded_middle → functional_choice → lock_free (∅, {[+ fm_main +]}).
Proof.
  intros EM FC. destruct fmlf_typedN as (c & Ht).
  eapply (lf_main EM FC); [apply W_fm_wf|constructor|exact Ht].
Qed.
