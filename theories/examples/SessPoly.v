(** * One box at two protocols (session polymorphism)

      snd  = !(λc. send ⟨∗, c⟩)      : □∀ι ᾱ. (!∗;ᾱ)@ι ⊸^⊤ ᾱ@ι⁺
      main = let ⟨a, b⟩ = new in        a : !∗;!∗;Close at ρ, b at ρ̄
             let s = snd in
             let ∗ = spawn (λ_. let ⟨u, b⟩ = recv b in let ∗ = u in
                                let ⟨u, b⟩ = recv b in let ∗ = u in close b) in
             let a = (force s) a in        ᾱ := !∗;Close, ι := ρ
             let a = (force s) a in        ᾱ := Close,    ι := ρ⁺
             close a                       at ρ⁺⁺

    The box quantifies one point ι and one session variable ᾱ. The two
    forces instantiate ᾱ at two different protocols. The send of the
    first force acts at ρ and returns the end at ρ⁺. The second acts at
    ρ⁺ and returns it at ρ⁺⁺, where main closes it. The point of the
    rest ᾱ is the shift of the point of the whole, so a sequential
    composition !∗;ᾱ moves the point by one action and leaves the rest
    of the protocol to the instance. The arrow has the upper point ⊤, so
    a call asks the empty future of its caller, and main holds no other
    end at a call.

    - [po_dftyped]: main types at N = ∞ over the empty world.
    - [po_deadlock_free]: the closed program is deadlock free. *)

From GV Require Export examples.Tools2 static.FundamentalProc.

(** ** The program *)

(** !∗;!∗;Close. *)
Definition Spo : sty := SSeq (SSnd 0 TUnit) (SSeq (SSnd 0 TUnit) SEnd).

(** The result of the box: (!∗;ᾱ)@ι ⊸^⊤ ᾱ@ι⁺. *)
Definition U_snd : ty :=
  TLolli UTop LNone None (TSess (SSeq (SSnd 0 TUnit) (SVar 0)) (pvar 0) None tinf)
    (TSess (SVar 0) (pvar 0)⁺ None tinf) None.

Definition C_none : bcs := bcs_of (λ _, False).

Definition T_snd : ty := tbox 1 1 C_none None None U_snd.

Definition po_snd : expr := EBox (Lam (ESend (Pair EUnit (Var 0)))).

(** The receiving thread, after [spawn]: b at 2. *)
Definition po_rcv : expr :=
  LetP (ERecv (Var 2)) (LetU (Var 1) (LetP (ERecv (Var 0)) (LetU (Var 1) (EClose (Var 0))))).

(** After the creation: b 0, a 1. After the box: s 0, b 1, a 2. *)
Definition po_main : expr :=
  let_new (ELet po_snd
    (LetU (ESpawn (Lam (LetU (Var 0) po_rcv)))
      (ELet (App (EForce (Var 0)) (Var 2))
        (ELet (App (EForce (Var 1)) (Var 0)) (EClose (Var 0)))))).

(** ** The creation, without constraint *)

Lemma none_wf_new : wf_new C_none.
Proof.
  apply (wf_new_lex3 _ (λ x, (pt_off x, 0, 0))); [done| |done].
  intros x. unfold lex3. cbn. lia.
Qed.
#[global] Hint Resolve none_wf_new : wfnew.

(** ** The box *)

Lemma sinst_U_snd s :
  sinst_ty (slist [s]) U_snd =
  TLolli UTop LNone None (TSess (SSeq (SSnd 0 TUnit) s) (pvar 0) None tinf) (TSess s (pvar 0)⁺ None tinf) None.
Proof. reflexivity. Qed.

Lemma unfold_snd_seq s : unfoldS (SSeq (SSnd 0 TUnit) s) = SSeq (SSnd 0 TUnit) s.
Proof. reflexivity. Qed.

(** The box types of the examples, unfolded so that their heads compute.
    Later files extend it. *)
Ltac unfold_boxes := try unfold T_snd.

(** A future that holds no point and no rest. *)
Ltac fut0 :=
  unfold_boxes;
  apply ub_below_novar;
  [let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; exfalso;
   cbn [sf_unionb lenv_heads lenv_bot heads lb_heads hbot orb] in Hy;
   rewrite ?tenv_heads_empty, ?lenv_heads_nones, ?lenv_bot_nones in Hy; cbn [fst] in Hy; set_solver
  |cbn [sf_unionb lenv_bot hbot orb]; rewrite ?lenv_bot_nones; reflexivity].

(** The empty future that a call of an arrow with upper point ⊤ asks. *)
Ltac futT :=
  unfold_boxes;
  cbn [ub_below_u sf_unionb lenv_heads lenv_bot heads lb_heads hbot orb];
  rewrite ?tenv_heads_empty, ?lenv_heads_nones, ?lenv_bot_nones; cbn [fst snd]; f_equal; set_solver.

(** E-Sub at an end, up to ≈ of the erased protocols. *)
Lemma d_conv_sess W Θ Γ Δ F e S S' x :
  sequiv (sty_df S) (sty_df S') → scontr S' →
  dftyped W Θ Γ Δ F e (TSess S x None tinf) → dftyped W Θ Γ Δ F e (TSess S' x None tinf).
Proof.
  intros Hq Hc H. eapply d_conv; [|intros _; exact Hc|exact H].
  cbn [ty_df]. apply sub_sess; [by apply sequiv_ssub|apply fle_refl].
Qed.

Lemma sc_seq a b : scontr a → scontr b → scontr (SSeq a b).
Proof. intros. cbn [scontr]. by apply Is_true_andb. Qed.

(** An end at Skip closes in the deadlock-free mode. *)
Lemma close_ok_skip : close_ok None SSkip.
Proof. right. split; [done|]. unfold idle. reflexivity. Qed.

Lemma po_snd_typed W Γ n F : dftyped W ∅ Γ (nones n) F po_snd T_snd.
Proof.
  eapply d_box_tbox.
  { apply spare_unl. intros y o Hy. by apply nones_spare in Hy. }
  { cbn [tcontr scontr]. exact I. }
  intros ss Hk Hss. destruct ss as [|s [|]]; try discriminate.
  destruct Hss as [[Hc _] _]. pose proof (Forall_inv Hc) as Hs.
  rewrite sinst_U_snd, lenv_pinst_cons', lenv_pinst_nones. cbn [fmap option_fmap option_map].
  eapply d_abs; [shelve|..].
  { apply lb_below_none. spare_tac. }
  { cbn [tcontr]. apply sc_seq; [shelve|exact I|exact Hs]. }
  eapply d_send with (x := pvar 0) (m := 0) (T := TUnit) (S0 := SSeq (SSnd 0 TUnit) s);
    [apply unfold_snd_seq|exact I|done|cbn; set_solver|apply ub_below_empty|].
  eapply d_pair; [shelve|shelve|apply tsplit_empty|lsplit_tac EUnit (Var 0)| |].
  - apply d_unit'. spare_tac.
  - eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

(** ** main *)

Definition Γpo : hctx := hc_open 1 C_none hc_empty.

(** A force of s at the point x and the rest S. *)
Lemma po_force_typed Δ F x S i :
  scontr S → sty_df S = S → sscoped S →
  Δ !! i = Some (Some T_snd) → (∀ y o, y ≠ i → Δ !! y = Some o → spare o) →
  dftyped sw_empty ∅ Γpo Δ F (EForce (Var i))
    (TLolli UTop LNone None (TSess (SSeq (SSnd 0 TUnit) S) x None tinf) (TSess S x⁺ None tinf) None).
Proof.
  intros HS Hdf Hsc Hi Hsp.
  assert (sinst_ty (slist [S]) (ty_inst [x] U_snd) =
    TLolli UTop LNone None (TSess (SSeq (SSnd 0 TUnit) S) x None tinf) (TSess S x⁺ None tinf) None) as <-.
  { unfold ty_inst; cbn -[pt_inst]; rewrite ?pt_inst_shift, ?pt_inst_pvar_at; reflexivity. }
  eapply d_force_at with (ub := None) (c := None) (C := C_none);
    [done| |done|split; [split; by apply Forall_singleton|intros _; by apply Forall_singleton]|exact I|].
  - apply hold_at_nil. intros f [].
  - eapply d_var'; [exact Hi|exact Hsp].
Qed.

Theorem po_dftyped : dftyped sw_empty ∅ hc_empty [] (∅, None) po_main TUnit.
Proof.
  unfold po_main, let_new.
  eapply d_let; [shelve|apply tsplit_empty|apply lsplit_nil| |].
  { eapply (d_new' _ _ _ _ (λ _, False) Spo None None); [spare_tac|apply none_wf_new|contr_tac]. }
  eapply d_open_ex with (i := 0); [reflexivity|cbn; tauto|cons_tac|].
  rewrite tenv_pinst_empty, sf_pinst_empty. cbn [lenv_pinst fmap list_fmap insert list_insert].
  eapply d_letp; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
  { eapply d_var'; [reflexivity|]. spare_tac. }
  (* the box *)
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac po_snd EUnit| |].
  { apply (po_snd_typed _ _ 3). }
  (* the receiving thread *)
  eapply d_letu; [apply tsplit_empty|lsplit_tac (ESpawn (Lam (LetU (Var 0) po_rcv))) EUnit| |].
  { apply d_spawn_lam. unfold po_rcv.
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 0) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 2)) EUnit| |].
    { eapply d_recv with (x := (pvar 0)‾) (m := 0) (T := TUnit) (S0 := dual Spo); [reflexivity|exact I|fut0|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letp; [apply tsplit_empty|lsplit_tac (ERecv (Var 0)) EUnit| |].
    { eapply d_recv with (x := (pvar 0)‾⁺) (m := 0) (T := TUnit) (S0 := SSeq (SRcv 0 TUnit) SEnd);
        [reflexivity|exact I|fut0|].
      eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_letu; [apply tsplit_empty|lsplit_tac (Var 1) EUnit| |].
    { eapply d_var'; [reflexivity|]. spare_tac. }
    eapply d_close with (S0 := SEnd) (x := (pvar 0)‾⁺⁺); [by left|apply ub_below_empty|].
    eapply d_var'; [reflexivity|]. spare_tac. }
  (* the first force, at ᾱ := !∗;Close *)
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (App (EForce (Var 0)) (Var 2)) EUnit| |].
  { eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 0)) EUnit| | |].
    - futT.
    - apply (po_force_typed _ _ (pvar 0) (SSeq (SSnd 0 TUnit) SEnd)); [contr_tac|reflexivity|cbn; tauto|reflexivity|spare_tac].
    - eapply d_var'; [reflexivity|]. spare_tac. }
  (* the second force, at ᾱ := Close *)
  eapply d_let; [shelve|apply tsplit_empty|lsplit_tac (App (EForce (Var 1)) (Var 0)) EUnit| |].
  { eapply d_app with (ub := UTop); [shelve|apply tsplit_empty|lsplit_tac (EForce (Var 1)) EUnit| | |].
    - futT.
    - apply (po_force_typed _ _ (pvar 0)⁺ SEnd); [contr_tac|reflexivity|cbn; tauto|reflexivity|spare_tac].
    - eapply d_var'; [reflexivity|]. spare_tac. }
  eapply d_close with (S0 := SEnd) (x := (pvar 0)⁺⁺); [by left|apply ub_below_empty|].
  eapply d_var'; [reflexivity|]. spare_tac.
  Unshelve. all: first [exact I|exact None|exact tinf].
Qed.

Theorem po_deadlock_free : deadlock_free (∅, {[+ po_main +]}).
Proof.
  exact (soundness_source sw_empty po_main TUnit (swf_sacyc _ sw_empty_ok) ltac:(constructor) po_dftyped).
Qed.

Print Assumptions po_dftyped.
Print Assumptions po_deadlock_free.
