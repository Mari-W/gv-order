(** * The forwarder of S7.1, after decision Q15 (stage S7)

    Before Q15, a value of the counter relation could be the closure
      dead_thunk q = λ_. let ∗ = Ω in close q,
    which mentions q and holds nothing, and the thread
      fw o = let ⟨w, c⟩ = recv o in let ∗ = close c in spawn w
    was typed by P-Term at every bound and had no counters
    (.claude/notes/redesign/progress.md, S7.1). The failure came from a
    spawn that moved the ends the thunk mentions. Since clean scope
    (.claude/notes/redesign/clean-scope.md) no update of held ends reads
    the ends of a value. The moved ends of a spawn and of a send are
    chosen, and a closure may mention ends it does not hold
    ([dead_branch_value]). An offered send extrudes the channels its
    value mentions, and Q-Send continues under the restricted channels
    before the step minus those of the ends it moves
    (.claude/notes/redesign/v3-new-2026-12-08.md). [fw_typed] and [fw_ptyped] keep the typing of
    the forwarder, whose thread [lf_thread] (relation/MFund.v) puts in
    the relation of mode Some N. *)

From GV Require Export relation.MClosure static.Typing.
From GV Require Import relation.MRedex.


(** ** A closure that mentions an end it does not hold *)

Definition div_ω : expr := Lam (App (Var 0) (Var 0)).
Definition div_Ω : expr := App div_ω div_ω.

Definition dead_thunk (q : cend) : expr := Lam (LetU div_Ω (EClose (Chan q))).

(** The thunk type (∗ ⊸ ∗)^2 with frame 0 and credit 2. *)
Definition T_thk : ty := TLolli UNone LNone (Some 0) TUnit TUnit (Some 2).

Lemma fends_dead q : q ∈ fends (dead_thunk q).
Proof. simpl. set_solver. Qed.

(** The closure dead_branch q = λ_. case inl ∗ of inl _ ⇒ ∗ | inr _ ⇒ close q
    mentions q only in the branch that no run takes. Under A1 a value
    held exactly the ends it mentions, so this closure was a value at no
    environment without q. Now it is a value at the empty environment, at
    every mode and every index. *)
Definition dead_body (q : cend) : expr := Case (Inj false EUnit) EUnit (EClose (Chan q)).
Definition dead_branch (q : cend) : expr := Lam (dead_body q).

(** The type ∗ ⊸ ∗ with no bound, no frame and no credit. *)
Definition T_unit_fn : ty := TLolli UNone LBot None TUnit TUnit None.

Lemma fends_dead_branch q : q ∈ fends (dead_branch q).
Proof. simpl. set_solver. Qed.

Lemma dead_branch_value κ cm n W q : Vm κ cm n W ∅ T_unit_fn (dead_branch q).
Proof.
  apply Vm_lolli_iff. exists (dead_body q).
  split; [done|]. split; [exact I|]. split.
  { destruct cm as [N|]; [|exact I]. cbn [cnt]. unfold cabove. intros o f Hf.
    unfold mctr in Hf. rewrite fmap_empty, lookup_empty in Hf. discriminate. }
  intros W' j Ψ0 Ψ' w F _ _ _ _ Hp _ Hw.
  apply Vm_unit_iff in Hw as [-> ->].
  assert (Ψ0 = ∅) as ->.
  { apply map_eq. intros o. rewrite lookup_empty. destruct (Ψ0 !! o) as [en|] eqn:E; [|done].
    assert (mproj Ψ0 !! o = Some en.1) as A by (unfold mproj; by rewrite lookup_fmap, E).
    rewrite Hp in A. unfold mproj in A. rewrite fmap_empty, lookup_empty in A. discriminate. }
  rewrite map_union_empty.
  change (subst1 EUnit (dead_body q)) with (dead_body q).
  apply (Em_beta κ cm j W' ∅ TUnit F None _ EUnit).
  - intros α e'' Hs. unfold dead_body in Hs.
    assert (head_step (Case (Inj false EUnit) EUnit (EClose (Chan q))) α e'') as Hh by head_only.
    inversion Hh; subst; split; reflexivity.
  - apply (tstep_head _ _ (subst1 EUnit EUnit)). by apply t_act_case_inl.
  - intros j' _. apply Vm_Em. by apply Vm_unit_iff.
Qed.



(** ** The spawn forwarder *)

Definition S_fw : sty := SSeq (SRcv 0 T_thk) SEnd.

(** let ⟨w, c⟩ = recv o in let ∗ = close c in spawn w *)
Definition fw (o : cend) : expr := LetP (ERecv (Chan o)) (LetU (EClose (Var 0)) (ESpawn (Var 1))).

(** ** The forwarder types, at every bound *)

Definition W_fw : sworld := sw_empty.

Definition fw_cost : fuel := fadd (fadd (Some 0) (Some 1)) (fadd (fadd (Some 0) (Some 1)) (Some 0)).

Lemma tenv_heads_nil : tenv_heads ∅ = ∅.
Proof. apply set_eq. intros y. rewrite elem_of_tenv_heads. setoid_rewrite lookup_empty. set_solver. Qed.

Lemma fw_typed N o x a m :
  fle a m.1 →
  typed W_fw N {[o := TE S_fw x a m]} hc_empty [] (∅, None) (fw o) TUnit fw_cost.
Proof.
  intros Ham. unfold fw, fw_cost.
  eapply (e_letp W_fw N {[o := TE S_fw x a m]} {[o := TE S_fw x a m]} ∅ ∅ hc_empty [] [] [] [] (∅, None)
            _ _ T_thk _ _).
  - split; [apply map_disjoint_empty_r|by rewrite map_union_empty].
  - constructor.
  - eapply (e_recv W_fw N _ _ _ _ _ S_fw x 0 T_thk SEnd).
    + reflexivity.
    + simpl. split_and!; done.
    + simpl. rewrite tenv_heads_nil. split_and!; [set_solver|done].
    + apply e_chan; [intros ? Hin; inversion Hin|exact Ham].
  - intros o'. by rewrite lookup_empty.
  - constructor.
  - eapply (e_letu W_fw N ∅ ∅ ∅ ∅ hc_empty _ _ _ _ (∅, None)).
    + split; [apply map_disjoint_empty_l|by rewrite map_union_empty].
    + apply lsplit_l, lsplit_r, lsplit_nil.
    + eapply (e_close W_fw N _ _ _ _ _ SEnd); [reflexivity| |].
      * simpl. rewrite tenv_heads_nil. split_and!; [intros y Hy; exfalso; set_solver|done].
      * apply e_var. split; [done|]. intros [|[|y]] σ' Hne Hy; simpl in Hy; [done|done|].
        rewrite lookup_nil in Hy. done.
    + intros o'. by rewrite lookup_empty.
    + apply lage_none, lage_some; [|apply lage_nil]. apply age_arr. simpl. lia.
    + eapply e_spawn.
      * apply e_var. split; [done|]. intros [|[|y]] σ' Hne Hy; simpl in Hy; [done|done|].
        rewrite lookup_nil in Hy. done.
Qed.

Theorem fw_ptyped N (η : iann) o x : fle (η o).1 (η o).2.1 → tfin N (η o).2 →
  ptyped N η W_fw {[o := (S_fw, x)]} (∅, {[+ fw o +]}) TUnit.
Proof.
  intros Ham HmN.
  eapply (p_term N η W_fw _ ∅ ∅ _ TUnit fw_cost).
  - constructor.
  - intros o'. rewrite dom_empty_L. set_solver.
  - set_solver.
  - apply pfree_singleton.
  - intros o' e' He. apply lookup_singleton_Some in He as [_ <-]. vm_compute. exact I.
  - set_solver.
  - intros o' Ho'. rewrite dom_singleton_L, elem_of_singleton in Ho'. by subst o'.
  - rewrite map_union_empty.
    assert (tenv_ofk η {[o := (S_fw, x)]} = {[o := TE S_fw x (η o).1 (η o).2]}) as ->.
    { apply map_eq. intros o'. rewrite lookup_tenv_ofk. destruct (decide (o' = o)) as [->|Hne].
      - by rewrite !lookup_singleton_eq.
      - by rewrite !lookup_singleton_ne. }
    by apply fw_typed.
  - apply sw_empty_wok.
Qed.
