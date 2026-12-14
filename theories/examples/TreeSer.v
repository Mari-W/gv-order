(** * Tree serialization, a context-free protocol closed at Skip

      Tree = µα.⊕(Skip, α;!∗;α)        T̄ree = µα.&(Skip, α;?∗;α)
      rcv  = !(λc. case branch c of
                     inl c ⇒ c
                   | inr c ⇒ let c = (force rcv) c in       ᾱ := ?∗;T̄ree;ᾱ
                             let ⟨u, c⟩ = recv c in let ∗ = u in
                             (force rcv) c)                  ᾱ := ᾱ
           : □∀ι ᾱ. (T̄ree;ᾱ)@ι ⊸^⊤ ∃ι′. ᾱ@ι′
      main = let ⟨a, b⟩ = new in                             a : Tree at ρ, b at ρ̄
             let ∗ = spawn (λu. let ∗ = u in
                               let c = (force rcv) b in close c) in   ᾱ := Skip
             let a = select₂ a in let a = select₁ a in       node(leaf, leaf)
             let a = send ⟨∗, a⟩ in let a = select₁ a in close a

    The sender serializes the tree node(leaf, leaf) in prefix order. The
    receiver is a recursive box, polymorphic in the rest ᾱ of the
    protocol, and its first recursive call instantiates ᾱ at ?∗;T̄ree;ᾱ,
    a type that grows with the depth of the tree. Both threads end with
    their end at Skip and close it, which the deadlock-free mode allows
    ([close_ok], types/Types.v). The close removes the channel, so the
    run terminates with no restricted channel left.

    How the points move through sequencing. A sequential composition
    S;S′ sits at one point. Skip;S′ is S′ at the same point, and an
    action of S moves the point of the whole S;S′, x⁺ for a message, the
    field x·κ (its dual on the selecting side) for a choice. So the
    point at which S′ starts is the point where S ended, and it depends
    on the shape of the subtree that S serialized. The receiver cannot
    name it statically, and its box returns the end under an existential
    point ∃ι′. The leaf arm packs the end at ι·0, the node arm returns
    what the second call returns. The node arm opens the result of the
    first call, receives at the opened point ι′ and calls the box at ι′⁺.
    The constraint of the box and of the existential is empty, because
    each thread holds one end and the arrow has upper point ⊤.

    - [tr_dftyped]: main types at N = ∞ over the empty world.
    - [tr_deadlock_free]: the closed program is deadlock free. *)

From GV Require Export examples.ChoiceLoop.

(** ** The protocols *)

Definition Tree : sty := SMu (SPlus SSkip (SSeq (SVar 0) (SSeq (SSnd 0 TUnit) (SVar 0)))).
Definition TreeR : sty := SMu (SWith SSkip (SSeq (SVar 0) (SSeq (SRcv 0 TUnit) (SVar 0)))).

Lemma dual_Tree : dual Tree = TreeR.
Proof. reflexivity. Qed.

Lemma unfold_Tree : unfoldS Tree = SPlus SSkip (SSeq Tree (SSeq (SSnd 0 TUnit) Tree)).
Proof. reflexivity. Qed.

Lemma unfold_TreeR_seq s :
  unfoldS (SSeq TreeR s) = SWith (SSeq SSkip s) (SSeq (SSeq TreeR (SSeq (SRcv 0 TUnit) TreeR)) s).
Proof. reflexivity. Qed.

Lemma unfold_rcv_seq s :
  unfoldS (SSeq (SSeq (SRcv 0 TUnit) TreeR) s) = SSeq (SRcv 0 TUnit) (SSeq TreeR s).
Proof. reflexivity. Qed.

Lemma TreeR_contr : scontr TreeR.
Proof. contr_tac. Qed.

Lemma TreeR_df : sty_df TreeR = TreeR.
Proof. reflexivity. Qed.

(** ** The receiver *)

(** (T̄ree;ᾱ)@ι ⊸^⊤ ∃ι′. ᾱ@ι′. *)
Definition U_tr : ty :=
  TLolli UTop LNone None (TSess (SSeq TreeR (SVar 0)) (pvar 0) None tinf)
    (TEx LBot 1 C_none (TSess (SVar 0) (pvar 0) None tinf)) None.
Definition T_tr : ty := tbox 1 1 C_none None None U_tr.

Ltac unfold_boxes ::= try unfold T_snd; try unfold T_rcv; try unfold T_tr.

(** The result at the rest S. *)
Definition R_tr (S : sty) : ty := TEx LBot 1 C_none (TSess S (pvar 0) None tinf).

(** In the arm inr: c 0, the self at 2. After the first call: c 0, the
    self at 3. After the receive: c 0, u 1, the self at 5. *)
Definition tr_rcv : expr :=
  EBox (Lam (Case (EBra (Var 0)) (Var 0)
    (ELet (App (EForce (Var 2)) (Var 0))
      (LetP (ERecv (Var 0)) (LetU (Var 1) (App (EForce (Var 5)) (Var 0))))))).

(** A force of the box at the point x and the rest S. *)
Lemma tr_force Γ Δ F x S e :
  scontr S → sscoped S → sty_df S = S →
  dftyped sw_empty ∅ Γ Δ F e T_tr →
  dftyped sw_empty ∅ Γ Δ F (EForce e)
    (TLolli UTop LNone None (TSess (SSeq TreeR S) x None tinf) (R_tr S) None).
Proof.
  intros HS Hsc Hdf He.
  assert (sinst_ty (slist [S]) (ty_inst [x] U_tr) =
    TLolli UTop LNone None (TSess (SSeq TreeR S) x None tinf) (R_tr S) None) as <-.
  { unfold ty_inst; cbn -[pt_inst]; rewrite ?pt_inst_shift, ?pt_inst_pvar_at; reflexivity. }
  eapply d_force_at with (ub := None) (c := None) (C := C_none);
    [done| |done|split; [split; by apply Forall_singleton|intros _; by apply Forall_singleton]|exact I|exact He].
  apply hold_at_nil. intros f [].
Qed.

Lemma pinst_T_tr σ : pinst_ty σ T_tr = T_tr.
Proof. reflexivity. Qed.

Lemma pinst_R_tr S : pinst_ty (pshift 1) (R_tr S) = R_tr S.
Proof. reflexivity. Qed.

Lemma tr_rcv_typed Γ n F : dftyped sw_empty ∅ Γ (nones n) F tr_rcv T_tr.
Proof.
  eapply d_box_tbox.
  { apply spare_unl. intros y o Hy. by apply nones_spare in Hy. }
  { contr_tac. }
  intros ss Hk Hss. destruct ss as [|s [|]]; try discriminate.
  destruct Hss as [[Hc Hsc] Hdf]. pose proof (Forall_inv Hc) as Hs. pose proof (Forall_inv Hsc) as Hss.
  specialize (Hdf eq_refl). pose proof (Forall_inv Hdf) as Hdfs.
  assert (sinst_ty (slist [s]) U_tr =
    TLolli UTop LNone None (TSess (SSeq TreeR s) (pvar 0) None tinf) (R_tr s) None) as -> by reflexivity.
  rewrite lenv_pinst_cons', lenv_pinst_nones. cbn [fmap option_fmap option_map]. rewrite pinst_T_tr.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { cbn [tcontr]. apply sc_seq; [shelve|apply TreeR_contr|exact Hs]. }
  eapply d_case; [apply tsplit_empty|lsplit_tac (EBra (Var 0)) EUnit| | |].
  - (* the branch at ι *)
    eapply d_branch with (x := pvar 0) (S0 := SSeq TreeR s) (a1 := None) (m1 := tinf) (a2 := None) (m2 := tinf);
      [apply unfold_TreeR_seq|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* leaf: the end at ι·0, packed *)
    eapply d_pack_ex with (xs := [bra_pt (pvar 0) false]); [done|apply hold_at_nil; intros f [|shelve]|exact I|].
    assert (ty_inst [bra_pt (pvar 0) false] (TSess s (pvar 0) None tinf) = TSess s (bra_pt (pvar 0) false) None tinf)
      as -> by reflexivity.
    apply (d_conv_sess _ _ _ _ _ _ (SSeq SSkip s)); [|exact Hs|].
    { cbn [sty_df]. rewrite Hdfs. by apply seq_skip_l. }
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* node: the left subtree at ι·1 with the rest ?∗;T̄ree;ᾱ *)
    eapply d_let with (T1 := R_tr (SSeq (SSeq (SRcv 0 TUnit) TreeR) s));
      [shelve|apply tsplit_empty|lsplit_tac (App (EForce (Var 2)) (Var 0)) EUnit| |].
    { eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 2)) EUnit|futT| |].
      - apply (tr_force _ _ _ (bra_pt (pvar 0) true) (SSeq (SSeq (SRcv 0 TUnit) TreeR) s)).
        + apply sc_seq; [apply sc_seq; [exact I|apply TreeR_contr]|exact Hs].
        + split; [split; [exact I|done]|exact Hss].
        + cbn [sty_df]. by rewrite Hdfs.
        + eapply d_var'; [reflexivity|]. spare_tac.
      - apply (d_conv_sess _ _ _ _ _ _ (SSeq (SSeq TreeR (SSeq (SRcv 0 TUnit) TreeR)) s)).
        + cbn [sty_df]. rewrite Hdfs. rewrite ?TreeR_df. apply seq_assoc; [apply TreeR_contr|apply sc_seq; [exact I|apply TreeR_contr]|exact Hs].
        + apply sc_seq; [apply TreeR_contr|apply sc_seq; [apply sc_seq; [exact I|apply TreeR_contr]|exact Hs]].
        + eapply d_var'; [reflexivity|]. spare_tac. }
    (* open the end returned by the left subtree *)
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, none_wf_new|].
    rewrite tenv_pinst_empty, sf_pinst_empty, pinst_R_tr.
    rewrite !lenv_pinst_cons', lenv_pinst_nones. cbn [fmap option_fmap option_map insert list_insert].
    rewrite pinst_T_tr.
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 0)) EUnit| |].
    { eapply d_recv with (x := pvar 0) (m := 0) (T := TUnit) (S0 := SSeq (SSeq (SRcv 0 TUnit) TreeR) s)
        (a' := None) (mS' := tinf); [apply unfold_rcv_seq|exact I|fut0|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    (* the right subtree at the opened point, shifted *)
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 5)) EUnit|done| |].
    + apply (tr_force _ _ _ (pvar 0)⁺ s); [exact Hs|exact Hss|exact Hdfs|]. eapply d_var'; [reflexivity|]. spare_tac.
    + eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** ** main *)

Definition tr_snd : expr :=
  ELet (ESel true (Var 1)) (ELet (ESel false (Var 0)) (ELet (ESend (Pair EUnit (Var 0)))
    (ELet (ESel false (Var 0)) (EClose (Var 0))))).

(** After the creation: b 0, a 1. In the thread after the call: c 0. *)
Definition tr_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (ELet (App (EForce tr_rcv) (Var 1)) (EClose (Var 0)))))) tr_snd).

Theorem tr_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) tr_main TUnit.
Proof.
  unfold tr_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ (λ _, False) Tree None None); [spare_tac|apply none_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  (* the receiving thread, at ᾱ := Skip *)
  eapply d_letu; [apply tsplit_empty
    |lsplit_tac (ESpawn (Lam (LetU (Var 0) (ELet (App (EForce tr_rcv) (Var 1)) (EClose (Var 0)))))) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_let with (T1 := R_tr SSkip); [shelve|apply tsplit_empty|lsplit_tac (App (EForce tr_rcv) (Var 1)) EUnit| |].
    { eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce tr_rcv) EUnit|futT| |].
      - apply (tr_force _ _ _ (pvar 0)‾ SSkip); [exact I|exact I|reflexivity|]. apply (tr_rcv_typed _ 4).
      - apply (d_conv_sess _ _ _ _ _ _ (dual Tree)).
        + rewrite dual_Tree. cbn [sty_df]. rewrite ?TreeR_df.
          apply sequiv_sym, seq_skip_r, TreeR_contr.
        + apply sc_seq; [apply TreeR_contr|exact I].
        + eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|apply cons_new, none_wf_new|].
    rewrite tenv_pinst_empty, sf_pinst_empty. cbn [pinst_ty lenv_pinst fmap list_fmap option_fmap option_map insert list_insert].
    eapply d_close with (S0 := SSkip) (x := pvar 0); [exact close_ok_skip|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  (* the sender: node(leaf, leaf) *)
  unfold tr_snd.
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel true (Var 1)) EUnit| |].
  { eapply (d_select _ true) with (x := pvar 0) (S0 := Tree); [exact unfold_Tree|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel false (Var 0)) EUnit| |].
  { eapply (d_select _ false) with (x := sel_pt (pvar 0) true) (S0 := SSeq Tree (SSeq (SSnd 0 TUnit) Tree));
      [reflexivity|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 0))) EUnit| |].
  { eapply d_send with (x := sel_pt (sel_pt (pvar 0) true) false) (m := 0) (T := TUnit)
      (S0 := SSeq SSkip (SSeq (SSnd 0 TUnit) Tree)); [reflexivity|exact I|done|cbn; set_solver|fut0|].
    eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 0)| |].
    - apply d_unit'. spare_tac.
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel false (Var 0)) EUnit| |].
  { eapply (d_select _ false) with (x := (sel_pt (sel_pt (pvar 0) true) false)⁺) (S0 := Tree);
      [exact unfold_Tree|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  (* the end is at Skip, and the deadlock-free mode closes it *)
  eapply d_close with (S0 := SSkip); [exact close_ok_skip|apply ub_below_empty|].
  eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem tr_deadlock_free : deadlock_free (∅, {[+ tr_main +]}).
Proof.
  exact (soundness_source sw_empty tr_main TUnit (swf_sacyc _ sw_empty_ok) ltac:(constructor) tr_dftyped).
Qed.

Print Assumptions tr_dftyped.
Print Assumptions tr_deadlock_free.
