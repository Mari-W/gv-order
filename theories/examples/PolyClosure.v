(** * A closure polymorphic in the point of its argument

      main = let (d, d′) = new in                       d at ρ, d′ at ρ‾
             spawn (λu. let () = u in close d′);
             let f = λc. let () = close d in close c in
             let (c, c′) = new in                       c at σ, c′ at σ‾
             spawn (λu. let () = u in close c′);
             f c

    f holds the end d and closes it while it holds its argument c, so
    its body needs ρ ≺ ι‾ for the point ι of c. The channel c is created
    after f, at a fresh base σ, so no point in scope where f is formed
    names σ. E-Gen-Pt and E-Gen-Imp give f the type

      f : ∀ι. ({ρ ≺ ι‾} ⇒_⊥ Close@ι ⊸^⊤ ∗),

    and E-Inst-Pt and E-Inst-Imp instantiate it at σ, where the
    constraint of the second creation gives ρ ≺ σ‾. The constraint
    [pc_C] serves both: variable 0 is the bound point, variable 1 the
    outer point ρ ([bcs_bind] reads it under the binder of ι).

    In the bundled system a point binder sits only on a box, and E-Box
    asks an unlimited context, so a closure that holds d has a binder
    free arrow type over points of its own scope. [pc_dftyped] types the
    program, [pc_deadlock_free] proves it deadlock free. *)

From GV Require Export examples.GenNew.

Definition W_pc : sworld := sw_empty.

Lemma W_pc_wf : swf W_pc.
Proof. apply sw_empty_ok. Qed.

(** The constraint ρ ≺ ι‾, with ρ the point of the environment. *)
Definition pc_P (g : fact) : Prop := g = FLt (pvar 1) (pvar 0)‾.
Definition pc_C : bcs := BCs [pvar 0] pc_P.

(** The first creation has no constraint. *)
Definition pc_L0 (g : fact) : Prop := False.

Lemma pc_L0_wf_new : wf_new (bcs_of pc_L0).
Proof. split; [by intros ? ? []|]. apply wf_step_po. by intros ? ? [[] _]. Qed.

Lemma pc_wf_new : wf_new pc_C.
Proof.
  split.
  - intros x y Hf _. hnf in Hf. injection Hf as -> ->. reflexivity.
  - apply wf_step_po. intros x y [Hf _] Hx _. hnf in Hf. injection Hf as -> ->. nt Hx.
Qed.
#[local] Hint Resolve pc_L0_wf_new pc_wf_new : wfnew.

Definition pc_S : ty := TSess SEnd (pvar 0) None tinf.
Definition pc_fun : ty := TLolli UTop LBot None pc_S TUnit None.
Definition pc_all : ty := TAllP 1 (TImp LBot (bcs_bind 1 pc_C) pc_fun None).

Definition pc_thunk : expr := Lam (LetU (Var 0) (EClose (Var 1))).
Definition pc_fn : expr := Lam (LetU (EClose (Var 2)) (EClose (Var 0))).

Definition pc_main : expr :=
  let_new (LetU (ESpawn pc_thunk) (ELet pc_fn
    (let_new (LetU (ESpawn pc_thunk) (App (Var 3) (Var 1)))))).

Abbreviation Γ1 := (Γnew pc_L0).

(** ρ ≺ ι‾ under the binder of ι and the constraint, over any context. *)
Lemma pc_hyp W Γ : slt W (hc_open 0 (bcs_bind 1 pc_C) Γ) (pvar 1) (pvar 0)‾.
Proof.
  eapply (slt_hyp_env _ _ (bcs_inst (pshift 0) (bcs_bind 1 pc_C)) (ids 0) (FLt (pvar 1) (pvar 0)‾));
    [exact (Γbox_in 0 (bcs_bind 1 pc_C) (pvar 0) Γ)|reflexivity|cbn; lia|reflexivity].
Qed.

(** The same fact at the instance, under the opening of the second creation. *)
Lemma pc_hyp1 W Γ : slt W (hc_open 1 pc_C Γ) (pvar 1) (pvar 0)‾.
Proof.
  eapply (slt_hyp_env _ _ (bcs_inst (pshift 1) pc_C) (ids 1) (FLt (pvar 1) (pvar 0)‾));
    [exact (Γbox_in 1 pc_C (pvar 0) Γ)|reflexivity|cbn; lia|reflexivity].
Qed.

(** The closure, generalized over the point of its argument. *)
Lemma pc_fn_typed F :
  dftyped W_pc ∅ Γ1 (None :: Some (TSess SEnd (pvar 0) None tinf) :: None :: []) F pc_fn pc_all.
Proof.
  apply d_genp; [exact I|]. rewrite tenv_pinst_empty.
  apply d_genc; [exact I|done|]. rewrite tenv_pinst_empty.
  cbn [lenv_pinst fmap list_fmap option_fmap option_map pinst_ty].
  apply d_abs; [shelve|done|contr_tac|].
  eapply d_letu; [apply tsplit_empty|lsplit_tac (EClose (Var 2)) EUnit| |].
  - eapply d_close with (S0 := SEnd) (x := pvar 1); [by left| |].
    + apply ub_below_nil; [bot_false|]. intros y Hy. unfold pc_S in Hy. heads_cases Hy. apply pc_hyp.
    + eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_close with (S0 := SEnd) (x := pvar 0); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
Unshelve. all: exact I.
Qed.

(** C at σ after the second creation: ρ ≺ σ‾. *)
Lemma pc_hold : hold_at W_pc (hc_open 1 pc_C Γ1) (bcs_inst (pshift 1) pc_C) [pvar 0].
Proof.
  intros x y (g0 & (f & Hf & Hs & ->) & E). hnf in Hf. subst f.
  cbn [fact_map] in E. injection E as -> ->. exact (pc_hyp1 W_pc Γ1).
Qed.

Theorem pc_dftyped : dftyped W_pc ∅ hc_empty [] (∅, None) pc_main TUnit.
Proof.
  unfold pc_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ _ SEnd None None tinf); [spare_tac|apply pc_L0_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold (Γnew pc_L0).
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn pc_thunk) EUnit| |].
  { eapply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := (pvar 0)‾); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac pc_fn EUnit|apply pc_fn_typed|].
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac ENew EUnit| |].
  { eapply (d_new_gen _ _ _ _ pc_C SEnd None None tinf); [spare_all|apply wf_new_gen, pc_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty.
  cbn [lenv_pinst fmap list_fmap option_fmap option_map insert list_insert replicate].
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn pc_thunk) EUnit| |].
  { eapply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := (pvar 0)‾); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply (d_app _ _ _ _ _ _ _ _ _ _ _ UTop LBot None pc_S TUnit None);
    [shelve|apply tsplit_empty|lsplit_tac (Var 3) (Var 1)|done| |].
  - assert (ty_inst [pvar 0] pc_fun = pc_fun) as Hi by reflexivity.
    change (TLolli UTop LBot None pc_S TUnit None) with pc_fun. rewrite <-Hi.
    eapply (d_instc _ _ _ _ _ _ LBot (bcs_inst (plist [pvar 0]) (bcs_bind 1 (bcs_inst (pshift 1) pc_C))) _ None).
    { apply hold_at_bind; [done|exact pc_hold]. }
    eapply (d_instp _ _ _ _ _ _ 1 (TImp LBot (bcs_bind 1 (bcs_inst (pshift 1) pc_C)) pc_fun None) [pvar 0]);
      [done|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - eapply d_var'; [reflexivity|]. spare_tac.
Unshelve. all: exact I.
Qed.

Theorem pc_typed : typed W_pc None ∅ hc_empty [] (∅, None) pc_main TUnit None.
Proof. apply (dftyped_typed _ _ _ _ _ _ _ pc_dftyped). Qed.

(** Deadlock freedom of the program, by soundness of one closed thread. *)
Theorem pc_deadlock_free : deadlock_free (∅, {[+ pc_main +]}).
Proof. exact (soundness_source W_pc pc_main TUnit (swf_sacyc _ W_pc_wf) ltac:(constructor) pc_dftyped). Qed.
