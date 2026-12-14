(** * A server that links each new client to a new worker, forever

      srv  = !(f = λa. let ⟨c, a⟩ = recv a in        c at ι·0
                       let ⟨w′, w⟩ = new in           w′ at ι·0, w at (ι·0)‾
                       let ∗ = spawn (λ_. close w′) in
                       let ∗ = link ⟨c, w⟩ in          the client now talks to w′
                       (force f) a)
      gen  = !(g = λa′. let ⟨c, c̄⟩ = new in           c at ι·0, c̄ at (ι·0)‾
                        let ∗ = spawn (λ_. close c̄) in
                        let a′ = send ⟨c, a′⟩ in (force g) a′)
      main = let ⟨a, a′⟩ = new in let ∗ = spawn (λ_. (force gen) a′) in (force srv) a

    The server links once per round and never stops. Per-thread link
    tickets (lock-freedom plan §18.3) reject it, because each round spends
    one ticket and a thread starts with finitely many. With tickets and a
    bound per end (co-tickets) the program types in the lock-free mode and
    is lock free.

    The accept channel carries the client end c at the field of its point
    with credit 1, tickets 2 and bound 2. The worker channel is created at
    the same field, w′ with tickets 0 and bound 1, w with credit, tickets
    and bound 1. E-Link asks 1 + 1 > 1 of c against w and 1 + 2 > 2 of w
    against c ([ls_tlink_c], [ls_tlink_w]). The point of w is the dual of
    the point of c, as E-Link asks, because both channels sit at the field
    ι·0 of the accept end. The loops take their ends at credit 1, and a
    self call passes them at credit 1 again: the action refills to 2 and
    the force costs 1. Both arrows have the upper point ⊤, so their bodies
    run under the empty future.

    - [ls_srv_typed], [ls_gen_typed]: the two boxes.
    - [ls_typed]: main types in the lock-free mode over the empty world.
    - [ls_lock_free]: main is lock free, by [lf_soundness]. *)

From GV Require Export examples.LFTools.

Abbreviation sh := pt_shift.

(** ** Types *)

(** The client end, at the field of the carrier: credit 1, tickets 2, bound 2. *)
Definition ls_Tc : ty := TSess SEnd (pvar 0) (Some 1) (Some 2, Some 2).

(** The accept protocol at the server. *)
Definition ls_Sacc : sty := SMu (SSeq (SRcv 1 ls_Tc) (SVar 0)).

Lemma unfold_Sacc : unfoldS ls_Sacc = SSeq (SRcv 1 ls_Tc) ls_Sacc.
Proof. done. Qed.
Lemma unfold_dSacc : unfoldS (dual ls_Sacc) = SSeq (SSnd 1 ls_Tc) (dual ls_Sacc).
Proof. vm_compute. reflexivity. Qed.
Lemma pscoped_Tc : pscoped 1 ls_Tc.
Proof. simpl. split_and?; try done; intros a Ha; injection Ha as <-; lia. Qed.

(** A box of one arrow with upper point ⊤ and one point parameter. *)
Definition ubox (C : bcs) (T : ty) : ty :=
  tbox 1 0 C None (Some 0) (TLolli UTop LNone None T TUnit None).

Lemma ubox_typed W N Γ n F C T e c :
  tcontr (TLolli UTop LNone None T TUnit None) → tcontr T → plain T →
  pinst_ty (pshift 1) (ubox C T) = ubox C T →
  typed W N ∅ (hc_open 1 C Γ) (Some T :: Some (ubox C T) :: nones n) (∅, None) e TUnit c →
  typed W N ∅ Γ (nones n) F (EBox (Lam e)) (ubox C T) (Some 0).
Proof.
  intros HL HT Hp HB He. unfold ubox at 1. eapply e_box_tbox.
  { intros o Ho. apply elem_of_replicate in Ho as [-> _]. by left. }
  { exact HL. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil.
  rewrite lenv_pinst_cons'. cbn [fmap option_fmap option_map]. fold (ubox C T).
  rewrite HB, lenv_pinst_nones.
  eapply e_abs with (a := None) (Θh := ∅).
  { apply lb_below_none. spare_tac. }
  { intros o. by rewrite !lookup_empty. }
  { apply lage_some; [apply age_free; repeat constructor|apply lage_nones]. }
  { exact HT. }
  { exact Hp. }
  eapply e_sub; [exact He|apply tsub_refl|apply fle_inf|by intros].
Qed.

Lemma ubox_force W N Γ Δ F e C T x c0 :
  hold_at W Γ C [x] →
  typed W N ∅ Γ Δ F e (ubox C T) c0 →
  typed W N ∅ Γ Δ F (EForce e) (TLolli UTop LNone None (ty_inst [x] T) TUnit None) (fadd c0 (Some 1)).
Proof.
  intros HC He.
  assert (TLolli UTop LNone None (ty_inst [x] T) TUnit None =
          sinst_ty (slist []) (ty_inst [x] (TLolli UTop LNone None T TUnit None))) as ->.
  { rewrite sinst_nil. reflexivity. }
  eapply (e_force_at W N ∅ Γ Δ F e 1 0 C None (Some 0) (TLolli UTop LNone None T TUnit None) [x] []);
    first [done | split; [split; apply Forall_nil|intros _; apply Forall_nil] | exact I].
Qed.

(** ** The server *)

Definition ls_Cs : bcs := BCs [] (λ _, False).
Definition ls_Ts : ty := TSess ls_Sacc (pvar 0) (Some 1) (Some 2, Some 4).

Definition ls_srv_e : expr :=
  LetP (ERecv (Var 0)) (LetP ENew
    (LetU (ESpawn (Lam (LetU (Var 0) (EClose (Var 2)))))
      (LetU (ELink (Pair (Var 3) (Var 0)))
        (App (EForce (Var 5)) (Var 2))))).

Definition ls_srv : expr := EBox (Lam ls_srv_e).

(** The two premises of E-Link at the link of c with w. *)
Lemma ls_tlink_c : tlink (Some 1) (Some 1, Some 1).
Proof. unfold tlink. simpl. lia. Qed.
Lemma ls_tlink_w : tlink (Some 1) (Some 2, Some 2).
Proof. unfold tlink. simpl. lia. Qed.

Lemma ls_srv_body W Γ n : ∃ c,
  typed W (Some tt) ∅ (hc_open 1 ls_Cs Γ) (Some ls_Ts :: Some (ubox ls_Cs ls_Ts) :: nones n) (∅, None)
    ls_srv_e TUnit c.
Proof.
  eexists _.
  { unfold ls_srv_e.
  (* let ⟨c, a⟩ = recv a *)
  eapply e_letp_; [lsplit_tac (ERecv (Var 0)) EUnit| | | ].
  { eapply e_recv with (x := pvar 0) (m := 1) (T := ls_Tc) (S0 := ls_Sacc);
      [exact unfold_Sacc|exact pscoped_Tc| |].
    - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
    - eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* let ⟨w′, w⟩ = new at ι·0 *)
  eapply e_letp_; [lsplit_tac ENew EUnit| | | ].
  { apply (e_new_fld W (Some tt) _ _ _ (pvar 0) 0 SEnd (Some 0, Some 1) (Some 1, Some 1));
      [apply spare_unl; spare_tac|split; simpl; lia|apply tfin_fin; by eexists|apply tfin_fin; by eexists|contr_tac]. }
  lage_tac.
  (* spawn the worker on w′ *)
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 2))))) EUnit| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := (pvar 0)·0); [by left|apply ub_below_empty|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* link ⟨c, w⟩ *)
  eapply e_letu_; [lsplit_tac (ELink (Pair (Var 3) (Var 0))) EUnit| | | ].
  { eapply e_link with (S := SEnd) (x := (pvar 0)·0) (a1 := Some 1) (m1 := (Some 2, Some 2))
      (a2 := Some 1) (m2 := (Some 1, Some 1)); [|exact ls_tlink_c|exact ls_tlink_w].
    eapply e_pair_; [shelve|shelve|lsplit_tac (Var 3) (Var 0)| | | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    { eapply e_var'; [reflexivity|]. spare_tac. }
    age_tac. }
  lage_tac.
  (* (force f) a *)
  eapply e_app_; [shelve|lsplit_tac (EForce (Var 5)) (Var 2)|apply ubu_below_empty| | | |shelve].
  { apply (ubox_force _ _ _ _ _ _ ls_Cs ls_Ts (sh 1 (pvar 0))); [apply hold_at_nil; intros f []|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_var'; [reflexivity|]. spare_tac. }
  Unshelve. all: first [exact I | exact I | done].
Qed.

Lemma ls_srv_typed W Γ n F : typed W (Some tt) ∅ Γ (nones n) F ls_srv (ubox ls_Cs ls_Ts) (Some 0).
Proof.
  destruct (ls_srv_body W Γ n) as (c & Hb).
  eapply ubox_typed; [contr_tac|contr_tac|exact I|reflexivity|exact Hb].
Qed.

(** ** The generator *)

Definition ls_P (g : fact) : Prop := ∃ k, g = FLt (sh k (pvar 0)) ((sh k (pvar 0))·0)‾.
Definition ls_Cg : bcs := BCs [] ls_P.
Definition ls_Tg : ty := TSess (dual ls_Sacc) (pvar 0) (Some 1) (Some 2, Some 4).

Lemma ls_fact W Γ x y :
  (ls_Cg, ids 1) ∈ hc_hyps Γ →
  (∃ k, FLt x y = FLt (sh k (pvar 0)) ((sh k (pvar 0))·0)‾) → slt W Γ x y.
Proof.
  intros Hin (k & Hk). eapply (slt_hyp _ _ ls_P (ids 1) (FLt x y)); [done|by exists k| |].
  - injection Hk as -> ->. simpl. lia.
  - injection Hk as -> ->. fact_eq.
Qed.

Lemma ls_in Γ : (ls_Cg, ids 1) ∈ hc_hyps (hc_open 1 ls_Cg Γ).
Proof. unfold hc_open. simpl. apply elem_of_app. right. by left. Qed.

Definition ls_gen_e : expr :=
  LetP ENew
    (LetU (ESpawn (Lam (LetU (Var 0) (EClose (Var 1)))))
      (ELet (ESend (Pair (Var 1) (Var 2)))
        (App (EForce (Var 4)) (Var 0)))).

Definition ls_gen : expr := EBox (Lam ls_gen_e).

Lemma ls_gen_body W Γ n : ∃ c,
  typed W (Some tt) ∅ (hc_open 1 ls_Cg Γ) (Some ls_Tg :: Some (ubox ls_Cg ls_Tg) :: nones n) (∅, None)
    ls_gen_e TUnit c.
Proof.
  eexists _.
  { unfold ls_gen_e.
  (* let ⟨c, c̄⟩ = new at ι·0 *)
  eapply e_letp_; [lsplit_tac ENew EUnit| | | ].
  { apply (e_new_fld W (Some tt) _ _ _ (pvar 0) 0 SEnd (Some 2, Some 2) (Some 0, Some 2));
      [apply spare_unl; spare_tac|split; simpl; lia|apply tfin_fin; by eexists|apply tfin_fin; by eexists|contr_tac]. }
  lage_tac.
  (* spawn the client on c̄ *)
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (EClose (Var 1))))) EUnit| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_close with (S0 := SEnd) (x := ((pvar 0)·0)‾); [by left|apply ub_below_empty|].
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* let a′ = send ⟨c, a′⟩ *)
  eapply e_let_; [shelve|lsplit_tac (ESend (Pair (Var 1) (Var 2))) EUnit| | | ].
  { eapply e_send with (x := pvar 0) (m := 1) (T := ls_Tc) (S0 := dual ls_Sacc);
      [exact unfold_dSacc|exact pscoped_Tc|split; [done|]| | | |].
    - intros y Hy. cbn in Hy. apply elem_of_singleton in Hy as ->.
      apply ls_fact; [apply ls_in|exists 0; fact_eq].
    - apply ub_below_nil; [bot_false|]. intros y Hy. heads_cases Hy.
    - eapply e_pair_; [shelve|shelve|lsplit_tac (Var 1) (Var 2)| | | | ].
      { eapply e_var'; [reflexivity|]. spare_tac. }
      lage_tac.
      { eapply e_var'; [reflexivity|]. spare_tac. }
      age_tac.
    - age_tac.
    - apply sub_sess; [apply ssub_refl|simpl; lia]. }
  lage_tac.
  (* (force g) a′ *)
  eapply e_app_; [shelve|lsplit_tac (EForce (Var 4)) (Var 0)|apply ubu_below_empty| | | |shelve].
  { apply (ubox_force _ _ _ _ _ _ ls_Cg ls_Tg (sh 1 (pvar 0))).
    - apply hold_at_nil. intros f (k & ->) _. simpl.
      apply ls_fact; [apply ls_in|exists (S k); fact_eq].
    - eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  eapply e_var'; [reflexivity|]. spare_tac. }
  Unshelve. all: first [exact I | exact I | done].
Qed.

Lemma ls_gen_typed W Γ n F : typed W (Some tt) ∅ Γ (nones n) F ls_gen (ubox ls_Cg ls_Tg) (Some 0).
Proof.
  destruct (ls_gen_body W Γ n) as (c & Hb).
  eapply ubox_typed; [contr_tac|contr_tac|exact I|reflexivity|exact Hb].
Qed.

(** ** main *)

(** The laws of the accept channel at its base ρ: the facts the generator
    asks, at ρ‾ and every offset. *)
Definition ls_L (g : fact) : Prop := ∃ k, g = FLt (sh k (pvar 0)‾) ((sh k (pvar 0)‾)·0)‾.

Lemma ls_wf_new : wf_new (bcs_of ls_L).
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_depth x, pt_off x, pt_fsum x))).
  - intros x y (k & Hk). injection Hk as -> ->. split; reflexivity.
  - intros x. unfold lex3, pt_fsum, pt_depth. simpl. lia.
  - intros x y (k & Hk). injection Hk as -> ->. unfold pt_fsum, pt_depth. simpl. lia.
Qed.
#[global] Hint Resolve ls_wf_new : wfnew.

Definition Γls : hctx := hc_open 1 (bcs_of ls_L) hc_empty.

Lemma ls_law x y :
  (∃ k, FLt x y = FLt (sh k (pvar 0)‾) ((sh k (pvar 0)‾)·0)‾) → slt sw_empty Γls x y.
Proof.
  intros (k & Hk). eapply (slt_hyp _ _ ls_L (ids 1) (FLt x y)).
  - unfold Γls, hc_open. simpl. by left.
  - by exists k.
  - injection Hk as -> ->. simpl. lia.
  - injection Hk as -> ->. fact_eq.
Qed.

Definition ls_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce ls_gen) (Var 1)))))
    (App (EForce ls_srv) (Var 1))).

Lemma ls_typedN : ∃ c, typed sw_empty (Some tt) ∅ hc_empty [] (∅, None) ls_main TUnit c.
Proof.
  eexists _.
  { unfold ls_main, let_new.
  eapply e_let_; [shelve|apply lsplit_nil| | | ].
  { apply (e_new_ex sw_empty (Some tt) hc_empty [] _ (bcs_of ls_L) ls_Sacc (Some 2, Some 4) (Some 2, Some 4));
      [apply spare_unl; spare_tac|by apply gen_new_ok, wf_new_gen, ls_wf_new|split; simpl; lia
      |apply tfin_fin; by eexists|apply tfin_fin; by eexists|contr_tac]. }
  lage_tac.
  eapply e_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  fold Γls.
  eapply e_letp_; [lsplit_tac (Var 0) EUnit| | | ].
  { eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* spawn the generator on a′ at ρ‾ *)
  eapply e_letu_; [lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce ls_gen) (Var 1))))) EUnit| | | ].
  { eapply e_spawn_lam; [apply thage_empty|lage_tac|].
    eapply e_letu_; [lsplit_tac (Var 0) EUnit| | | ].
    { eapply e_var'; [reflexivity|]. spare_tac. }
    lage_tac.
    eapply e_app_; [shelve|lsplit_tac (EForce ls_gen) (Var 1)|apply ubu_below_empty| | | |shelve].
    { apply (ubox_force _ _ _ _ _ _ ls_Cg ls_Tg (pvar 0)‾).
      - apply hold_at_nil. intros f (k & ->) _. simpl. apply ls_law. exists k. fact_eq.
      - apply (ls_gen_typed _ _ 4). }
    lage_tac.
    eapply e_var'; [reflexivity|]. spare_tac. }
  lage_tac.
  (* the server on a at ρ *)
  eapply e_app_; [shelve|lsplit_tac (EForce ls_srv) (Var 1)|apply ubu_below_empty| | | |shelve].
  { apply (ubox_force _ _ _ _ _ _ ls_Cs ls_Ts (pvar 0)).
    - apply hold_at_nil. intros f [].
    - apply (ls_srv_typed _ _ 3). }
  lage_tac.
  eapply e_var'; [reflexivity|]. spare_tac. }
  Unshelve. all: first [exact I | exact I | done].
Qed.

Theorem ls_typed : ∅ ⊩^(khalf (Some 4)) _ sw_empty (∅, {[+ ls_main +]}) : TUnit.
Proof.
  destruct ls_typedN as (c & Ht).
  eapply lf_main_typed; [apply sw_empty_ok|constructor|exact Ht].
Qed.

Theorem ls_lock_free : excluded_middle → functional_choice → lock_free (∅, {[+ ls_main +]}).
Proof.
  intros EM FC. destruct ls_typedN as (c & Ht).
  eapply (lf_main EM FC); [apply sw_empty_ok|constructor|exact Ht].
Qed.
