(** * A choice inside a recursive protocol, accepted

      S    = µα.⊕(Close, !∗;α)           the sender's protocol
      S̄    = µα.&(Close, ?∗;α)
      rcv  = !(λc. case branch c of inl c ⇒ close c
                                 | inr c ⇒ let ⟨u, c⟩ = recv c in let ∗ = u in (force rcv) c)
           : □∀ι. S̄@ι ⊸^⊤ ∗
      main = let ⟨a, b⟩ = new in            a : S at ρ, b : S̄ at ρ̄
             let ∗ = spawn (λu. let ∗ = u in (force rcv) b) in
             let a = select₂ a in let a = send ⟨∗, a⟩ in
             let a = select₂ a in let a = send ⟨∗, a⟩ in
             let a = select₁ a in close a

    The receiver is a recursive box at one point ι. A branch at ι moves
    the end to the field ι·0 or ι·1. The arm inl closes at ι·0. The arm
    inr receives at ι·1 and calls the box at (ι·1)⁺. The sender selects
    at ρ, which moves its end to (ρ·1)‾, the dual of the receiver's
    ρ̄·1 = ρ·1, sends at (ρ·1)‾ and continues at (ρ·1)‾⁺. Each round
    nests one more field, so the receiver's call instance follows the
    tree of fields under ρ. The box asks no constraint, because the
    receiver holds one end and its arrow has upper point ⊤.
    BranchExt.v shows a rejection with choice. This program is accepted.

    - [ch_dftyped]: main types at N = ∞ over the empty world.
    - [ch_deadlock_free]: the closed program is deadlock free. *)

From GV Require Export examples.SessPoly.

(** ** The program *)

Definition Sst : sty := SMu (SPlus SEnd (SSeq (SSnd 0 TUnit) (SVar 0))).
Definition Rst : sty := SMu (SWith SEnd (SSeq (SRcv 0 TUnit) (SVar 0))).

Lemma dual_Sst : dual Sst = Rst.
Proof. reflexivity. Qed.

Lemma unfold_Sst : unfoldS Sst = SPlus SEnd (SSeq (SSnd 0 TUnit) Sst).
Proof. reflexivity. Qed.
Lemma unfold_Rst : unfoldS Rst = SWith SEnd (SSeq (SRcv 0 TUnit) Rst).
Proof. reflexivity. Qed.

(** The result of the box: S̄@ι ⊸^⊤ ∗. *)
Definition U_rcv : ty := TLolli UTop LNone None (TSess Rst (pvar 0) None tinf) TUnit None.
Definition T_rcv : ty := tbox 1 0 C_none None None U_rcv.

Ltac unfold_boxes ::= try unfold T_snd; try unfold T_rcv.

(** In the arm inr after the receive: c 0, u 1, the self at 4. *)
Definition ch_rcv : expr :=
  EBox (Lam (Case (EBra (Var 0)) (EClose (Var 0))
    (LetP (ERecv (Var 0)) (LetU (Var 1) (App (EForce (Var 4)) (Var 0)))))).

Definition ch_snd : expr :=
  ELet (ESel true (Var 1)) (ELet (ESend (Pair EUnit (Var 0)))
    (ELet (ESel true (Var 0)) (ELet (ESend (Pair EUnit (Var 0)))
      (ELet (ESel false (Var 0)) (EClose (Var 0)))))).

(** After the creation: b 0, a 1. *)
Definition ch_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce ch_rcv) (Var 1))))) ch_snd).

(** ** The receiver *)

Lemma pinst_T_rcv σ : pinst_ty σ T_rcv = T_rcv.
Proof. reflexivity. Qed.

Lemma ch_self_force W Γ Δ F x i :
  Δ !! i = Some (Some T_rcv) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped W ∅ Γ Δ F (EForce (Var i)) (TLolli UTop LNone None (TSess Rst x None tinf) TUnit None).
Proof.
  intros Hi Hsp.
  assert (sinst_ty (slist []) (ty_inst [x] U_rcv) = TLolli UTop LNone None (TSess Rst x None tinf) TUnit None)
    as <-.
  { unfold ty_inst; cbn -[pt_inst]; rewrite ?pt_inst_shift, ?pt_inst_pvar_at; reflexivity. }
  eapply d_force_at with (ub := None) (c := None) (C := C_none);
    [done| |done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
  - apply hold_at_nil. intros f [].
  - eapply d_var'; [exact Hi|exact Hsp].
Qed.

Lemma ch_rcv_typed W Γ n F : dftyped W ∅ Γ (nones n) F ch_rcv T_rcv.
Proof.
  eapply d_box_tbox.
  { apply spare_unl. intros y o Hy. by apply nones_spare in Hy. }
  { contr_tac. }
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil, lenv_pinst_cons', lenv_pinst_nones.
  cbn [fmap option_fmap option_map]. rewrite pinst_T_rcv.
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { contr_tac. }
  eapply d_case; [shelve|apply tsplit_empty|lsplit_tac (EBra (Var 0)) EUnit| | |].
  - eapply d_branch with (x := pvar 0) (S0 := Rst) (a1 := None) (m1 := tinf) (a2 := None) (m2 := tinf);
      [exact unfold_Rst|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* inl: close at ι·0 *)
    eapply d_close with (S0 := SEnd) (x := bra_pt (pvar 0) false); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac.
  - (* inr: receive at ι·1, call at (ι·1)⁺ *)
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 0)) EUnit| |].
    { eapply d_recv with (x := bra_pt (pvar 0) true) (m := 0) (T := TUnit) (S0 := SSeq (SRcv 0 TUnit) Rst);
        [reflexivity|exact I|fut0|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 4)) EUnit|done| |].
    + apply (ch_self_force _ _ _ _ (bra_pt (pvar 0) true)⁺); [reflexivity|spare_tac].
    + eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** ** main *)

Theorem ch_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) ch_main TUnit.
Proof.
  unfold ch_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ (λ _, False) Sst None None); [spare_tac|apply none_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  (* the receiving thread *)
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) (App (EForce ch_rcv) (Var 1))))) EUnit| |].
  { apply d_spawn_lam.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce ch_rcv) EUnit|done| |].
    - assert (sinst_ty (slist []) (ty_inst [(pvar 0)‾] U_rcv) =
        TLolli UTop LNone None (TSess Rst (pvar 0)‾ None tinf) TUnit None) as <- by reflexivity.
      eapply d_force_at with (ub := None) (c := None) (C := C_none);
        [done| |done|split; [split; apply Forall_nil|intros _; apply Forall_nil]|exact I|].
      + apply hold_at_nil. intros f [].
      + apply (ch_rcv_typed _ _ 4).
    - eapply d_var'; [reflexivity|]. spare_tac. }
  (* the sender: two rounds and the stop *)
  unfold ch_snd.
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel true (Var 1)) EUnit| |].
  { eapply (d_select _ true) with (x := pvar 0) (S0 := Sst); [exact unfold_Sst|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 0))) EUnit| |].
  { eapply d_send with (x := sel_pt (pvar 0) true) (m := 0) (T := TUnit) (S0 := SSeq (SSnd 0 TUnit) Sst);
      [reflexivity|exact I|done|cbn; set_solver|fut0|].
    eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 0)| |].
    - apply d_unit'. spare_tac.
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel true (Var 0)) EUnit| |].
  { eapply (d_select _ true) with (x := (sel_pt (pvar 0) true)⁺) (S0 := Sst); [exact unfold_Sst|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESend (Pair EUnit (Var 0))) EUnit| |].
  { eapply d_send with (x := sel_pt (sel_pt (pvar 0) true)⁺ true) (m := 0) (T := TUnit)
      (S0 := SSeq (SSnd 0 TUnit) Sst); [reflexivity|exact I|done|cbn; set_solver|fut0|].
    eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 0)| |].
    - apply d_unit'. spare_tac.
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (ESel false (Var 0)) EUnit| |].
  { eapply (d_select _ false) with (x := (sel_pt (sel_pt (pvar 0) true)⁺ true)⁺) (S0 := Sst);
      [exact unfold_Sst|fut0|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_close with (S0 := SEnd); [by left|apply ub_below_empty|].
  eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem ch_deadlock_free : deadlock_free (∅, {[+ ch_main +]}).
Proof.
  exact (soundness_source sw_empty ch_main TUnit (swf_sacyc _ sw_empty_ok) ltac:(constructor) ch_dftyped).
Qed.

Print Assumptions ch_dftyped.
Print Assumptions ch_deadlock_free.
