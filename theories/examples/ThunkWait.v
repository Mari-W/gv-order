(** * A thread that runs a received thunk before it serves an end

      tw_thread  = let (f, t) = recv t⁻ in let ∗ = close t in
                   let ∗ = f ∗ in close s⁺
      tw_env k   = let ∗ = close (send ⟨tw_thunk k, t⁺⟩) in close s⁻
      tw_thunk k = λu. let ∗ = u in (force !∗; …; force !∗)     (k forces)

    The thread receives a thunk on t⁻, runs it, and then closes s⁺,
    whose partner waits all the while. The closed program tw_thread ∥
    tw_env k ends after four synchronizations and k forces, so it is
    lock free for every k. The wait on s⁻ lasts k forces, finite on
    every run and unbounded across the family.

    The static system types the thread over an interface whose payload
    type is t⁻ : ?(∗ ⊸^c ∗).End at a cost c, and the cost has to be a
    number. At c = ∞ the call f ∗ ages s⁺ by ∞, s⁺ is not idle, so its
    credit and with it its tickets would be ∞, which the lock-free mode
    forbids ([tw_thread_rejected], [tw_rejected]). At a finite c the
    environment has to type tw_thunk k at a cost at most c, and
    tw_thunk k costs at least k ([tw_thunk_cost]). So no fixed natural
    cost types the thread against the whole family. The semantic side
    is the same ([tw_sem_rejected]): at payload cost ∞ the relation
    admits the arrival of a thunk that spins, and each force of the spin
    lowers the credit of s⁺, a natural number. *)

From GV Require Export examples.LFSemSpin.
From GV Require Import compat.Fusion examples.Tools2 static.LetVar relation.MFund soup.SoupCompose soup.LFCompose lockfree.PAdequacy.

(** ** The program *)

Definition tw_tc : chan := "t".
Definition tw_sc : chan := "s".
Definition tw_tm : cend := (tw_tc⁻)%cend.
Definition tw_tp : cend := (tw_tc⁺)%cend.
Definition tw_sp : cend := (tw_sc⁺)%cend.
Definition tw_sm : cend := (tw_sc⁻)%cend.

Definition tw_thread : expr :=
  LetP (ERecv (Chan tw_tm)) (LetU (EClose (Var 0)) (LetU (App (Var 1) EUnit) (EClose (Chan tw_sp)))).

(** k forces of a box of cost 0. *)
Fixpoint tw_body (k : nat) : expr :=
  match k with 0 => EUnit | S k => LetU (EForce (EBox EUnit)) (tw_body k) end.

Definition tw_thunk (k : nat) : expr := Lam (LetU (Var 0) (tw_body k)).

Definition tw_env (k : nat) : expr :=
  LetU (EClose (ESend (Pair (tw_thunk k) (Chan tw_tp)))) (EClose (Chan tw_sm)).

Definition tw_config (k : nat) : proc := ({[tw_tc]} ∪ {[tw_sc]},{[+ tw_thread +]} ⊎ {[+ tw_env k +]}).

(** ** Inversions *)

(** A receive yields the payload of its end type and the continuation,
    up to [skle] on skeletons. *)
Lemma inv_recv_sk W N Θ Γ Δ F e T c :
  typed W N Θ Γ Δ F (ERecv e) T c →
  ∃ Θ' Γ' Δ' F' S0 x a mS c0 m T0 S, opened W Θ Γ Δ F Θ' Γ' Δ' F' ∧
    unfoldS S0 = SSeq (SRcv m T0) S ∧ typed W N Θ' Γ' Δ' F' e (TSess S0 x a mS) c0 ∧
    skle (TProd (skel T0) (TSess S pd mS.1 mS)) (skel T).
Proof.
  remember (ERecv e) as e0 eqn:He. induction 1; try discriminate.
  - injection He as ->. do 12 eexists. split_and!; [constructor|done|done|].
    simpl. rewrite skel_payload. apply skle_refl.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. eapply skle_trans; [done|]. by eapply tsub_skle.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. simpl. by rewrite skel_ty_inst in Hs.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [by eapply op_step|done|done|]. by rewrite skel_pinst in Hs.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. rewrite skel_ty_inst. exact Hs.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. eapply skle_trans; [exact Hs|].
    rewrite skel_sinst. eapply skl_insts; [done| |apply skle_refl].
    match goal with H : sinsts _ ss |- _ => split; [exact (proj1 H)|done] end.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. eapply skle_trans; [exact Hs|]. apply skl_instc, skle_refl.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. exact Hs.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. rewrite skel_ty_inst. exact Hs.
  - destruct (IHtyped He) as (Θr & Γr & Δr & Fr & Sr0 & xr & ar & mSr & cr0 & mr & Tr0 & Sr & Ho & Hu & Ht & Hs).
    do 12 eexists. split_and!; [done|done|done|]. exact Hs.
Qed.

(** Openings leave the skeleton of Δ alone. *)
Lemma opened_lskel W Θ Γ Δ F Θ' Γ' Δ' F' : opened W Θ Γ Δ F Θ' Γ' Δ' F' → lskel Δ' = lskel Δ.
Proof. induction 1 as [|Θ Γ Δ F Θ' Γ' Δ' F' i T0 m C T Hi Hex _ _ _ IH]; [done|]. rewrite IH. exact (lskel_insert_ex _ _ _ _ _ _ Hi Hex). Qed.

Lemma sk_app_cost N Δ e1 e2 T c : sktyped N Δ (App e1 e2) T c →
  ∃ Δ1 Δ2 c0 T1 U a1 c1 c2, lenv_split Δ Δ1 Δ2 ∧
    sktyped N Δ1 e1 (TLolli UNone LNone c0 T1 U a1) c1 ∧ fle (fadd c1 (fadd c2 c0)) c.
Proof.
  remember (App e1 e2) as e0 eqn:He. induction 1; try discriminate.
  - injection He as <- <-. do 8 eexists. split_and!; [done|done|apply fle_refl].
  - destruct (IHsktyped He) as (? & ? & ? & ? & ? & ? & ? & ? & Hsx & Hx1 & Hcx).
    do 8 eexists. split_and!; [done|done|by eapply fle_trans].
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
Qed.

Lemma tw_letu_cost N Δ e1 e2 T c : sktyped N Δ (LetU e1 e2) T c →
  ∃ Δ1 Δ2' T' c1 c2, sktyped N Δ1 e1 TUnit c1 ∧ sktyped N Δ2' e2 T' c2 ∧ fle (fadd c1 c2) c.
Proof.
  remember (LetU e1 e2) as e0 eqn:He. induction 1; try discriminate.
  - injection He as <- <-. do 5 eexists. split_and!; [done|done|apply fle_refl].
  - destruct (IHsktyped He) as (? & ? & ? & ? & ? & Hx1 & Hx2 & Hcx).
    do 5 eexists. split_and!; [done|done|by eapply fle_trans].
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
Qed.

(** One let: an end that the first operand does not mention passes to
    the second operand aged by the cost of the first, at the same
    protocol and tickets. *)
Lemma tw_hop W Θ Γ Δ F Θ' Γ' Δ' F' Θ1 Θ2 Θ2' c o e :
  facts_const W → opened W Θ Γ Δ F Θ' Γ' Δ' F' → tsplit Θ' Θ1 Θ2 → o ∉ dom Θ1 →
  thage c Θ2 Θ2' → Θ !! o = Some e →
  ∃ e', Θ2' !! o = Some e' ∧ te_sty e' = te_sty e ∧ te_tk e' = te_tk e ∧
    (fle c (te_cr e) ∨ idle (te_sty e)) ∧ fle (te_cr e) (te_tk e).1.
Proof.
  intros Hfc Ho Hs Hn Ha He.
  destruct (opened_cons _ _ _ _ _ _ _ _ _ Ho) as (σ & Hσl & _ & _).
  pose proof (tsplit_lookup_r _ _ _ _ _ Hs Hn (Hσl _ _ He)) as H2.
  specialize (Ha o). rewrite H2 in Ha. destruct (Θ2' !! o) as [e'|]; [|done].
  destruct Ha as (Hsty & _ & Htk & Hc & _ & Hle). exists e'. by split_and!.
Qed.

(** ** The static rejection *)

(** The thread at a payload of cost ∞. The call f ∗ costs ∞ and ages
    s⁺, which a close later uses, so s⁺ would have credit ∞, and its
    tickets with it. *)
Theorem tw_thread_rejected W Θ Γ Δ F T c et e0 m P S' :
  typed W (Some tt) Θ Γ Δ F tw_thread T c → facts_const W →
  Θ !! tw_tm = Some et → unfoldS (te_sty et) = SSeq (SRcv m P) S' →
  (∃ ub lb T1 U1 a1, P = TLolli ub lb None T1 U1 a1) →
  Θ !! tw_sp = Some e0 → unfoldS (te_sty e0) = SEnd → (te_tk e0).1 ≠ None → False.
Proof.
  intros H Hfc Het Hu (ub & lb & A1 & B1 & aP & ->) He0 Hend Htk.
  apply inv_letp in H as (Θ' & Γ' & Δ' & F' & Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & T' & c1 & c2
    & Ho & Hs & _ & H1 & Hage & _ & H2).
  pose proof (typed_tfacts _ _ _ _ _ _ _ _ _ H1) as [Hd1 _]. simpl in Hd1.
  (* the payload type is an arrow of cost ∞ *)
  assert (∃ A B a', skel T1 = TLolli UNone LNone None A B a') as (A & B & a' & HT1).
  { destruct (opened_cons _ _ _ _ _ _ _ _ _ Ho) as (σ & Hσl & _ & _).
    assert (Θ1 !! tw_tm = Some (tentry_pinst σ et)) as Ht1.
    { destruct Hs as [Hdisj HΘ]. pose proof (Hσl _ _ Het) as Hl. rewrite HΘ in Hl.
      apply lookup_union_Some_raw in Hl as [Hl|[Hn _]]; [done|].
      exfalso. assert (tw_tm ∈ dom Θ1) as Hin by (rewrite <-Hd1; simpl; set_solver).
      apply elem_of_dom in Hin as [? Hin]. by rewrite Hn in Hin. }
    apply inv_recv_sk in H1 as (Θ'' & Γ'' & Δ'' & F'' & S0 & x & a & mS & c0 & m0 & T0 & S & Ho1 & Hu0 & Hch & Hsk).
    destruct (opened_cons _ _ _ _ _ _ _ _ _ Ho1) as (σ1 & Hσl1 & _ & _).
    edestruct (inv_chan_sty _ _ _ _ _ _ _ _ _ Hch) as (e1 & He1 & Hss); [reflexivity|].
    rewrite (Hσl1 _ _ Ht1) in He1. injection He1 as <-. simpl in Hss.
    destruct (ssub_unfold_rcv' _ _ _ _ _ Hss Hu0) as (T0' & S'' & Hu' & Hcr).
    change (unfoldS (te_sty et) = SSeq (SRcv m0 T0') S'') in Hu'. rewrite Hu in Hu'. injection Hu' as <- <- <-.
    destruct T0 as [| ub' lb' c' A' B' a''| | | | | | | | | |]; simpl in Hcr; try done.
    destruct Hcr as (<- & <- & <- & _). simpl in Hsk.
    apply skle_prod_l in Hsk as (X1 & X2 & HX & Hle & _).
    apply skle_arr_l in Hle as (cx & A0 & B0 & ax & -> & Hc & _).
    destruct cx; [done|]. simpl in HX. injection HX as HX _. eauto. }
  (* the body *)
  apply inv_letu in H2 as (Θ3' & Γ3 & Δ3' & F3 & Θ3 & Θ4 & Θ4' & Δ3 & Δ4 & Δ4' & T3 & c3 & c4
    & Ho2 & Hs2 & Hl2 & H3 & Hage2 & Hlage2 & H4).
  apply inv_letu in H4 as (Θ5' & Γ5 & Δ5' & F5 & Θ5 & Θ6 & Θ6' & Δ5 & Δ6 & Δ6' & T5 & c5 & c6
    & Ho3 & Hs3 & Hl3 & H5 & Hage3 & _ & H6).
  pose proof (typed_tfacts _ _ _ _ _ _ _ _ _ H3) as [Hd3 _]. simpl in Hd3.
  pose proof (typed_tfacts _ _ _ _ _ _ _ _ _ H5) as [Hd5 _]. simpl in Hd5.
  (* the call costs ∞ *)
  assert (c5 = None) as ->.
  { apply typed_skel in H5. apply sk_app_cost in H5 as (D1 & D2 & cz & X1 & X2 & ax & k1 & k2 & HsD & Hv & Hc).
    apply sk_var_anc in Hv. apply (anc_split_l _ _ _ _ _ HsD) in Hv.
    apply (anc_split_l _ _ _ _ _ (lenv_split_skel _ _ _ Hl3)) in Hv. rewrite (opened_lskel _ _ _ _ _ _ _ _ _ Ho3) in Hv.
    apply (anc_lage _ _ _ _ _ (lage_skel _ _ _ Hlage2)) in Hv.
    apply (anc_split_r _ _ _ _ _ (lenv_split_skel _ _ _ Hl2)) in Hv. rewrite (opened_lskel _ _ _ _ _ _ _ _ _ Ho2) in Hv.
    simpl in Hv. apply anc_cons, anc_top in Hv. rewrite HT1 in Hv.
    apply skle_arr_l in Hv as (cx & Ay & By & ay & Heq & Hcx & _). injection Heq as E1 _ _ _. subst cz.
    destruct cx; [done|]. destruct k1, k2, c5; simpl in Hc; done. }
  (* s⁺ passes three lets, the last at cost ∞ *)
  destruct (tw_hop _ _ _ _ _ _ _ _ _ _ _ _ _ tw_sp _ Hfc Ho Hs ltac:(rewrite <-Hd1; simpl; set_solver) Hage He0)
    as (e1 & He1 & Hsty1 & Htk1 & _ & _).
  destruct (tw_hop _ _ _ _ _ _ _ _ _ _ _ _ _ tw_sp _ Hfc Ho2 Hs2 ltac:(rewrite <-Hd3; simpl; set_solver) Hage2 He1)
    as (e2 & He2 & Hsty2 & Htk2 & _ & _).
  destruct (tw_hop _ _ _ _ _ _ _ _ _ _ _ _ _ tw_sp _ Hfc Ho3 Hs3 ltac:(rewrite <-Hd5; simpl; set_solver) Hage3 He2)
    as (e3 & _ & _ & _ & [Hc|Hidle] & Hle).
  - rewrite Htk2, Htk1 in Hle. destruct (te_cr e2); simpl in Hc; [done|].
    destruct (te_tk e0) as [[k|] u]; simpl in *; done.
  - rewrite Hsty2, Hsty1 in Hidle. exact (end_not_idle _ Hend Hidle).
Qed.

(** The closed thread over an interface whose payload costs ∞, at any
    annotation and in any world. *)
Theorem tw_rejected η W Σ C T S x Sc y m P S' :
  Σ !! tw_tm = Some (S, x) → unfoldS S = SSeq (SRcv m P) S' →
  (∃ ub lb T1 U1 a1, P = TLolli ub lb None T1 U1 a1) →
  Σ !! tw_sp = Some (Sc, y) → unfoldS Sc = SEnd →
  ¬ ptyped (Some tt) η W Σ (C, {[+ tw_thread +]}) T.
Proof.
  intros HS Hu HP HSc Hend H.
  apply ptyped_one in H as (ΘB & c & _ & HB & HC & _ & _ & _ & Htk & Ht & _).
  assert (ΘB !! tw_tm = None) as HBt.
  { apply not_elem_of_dom. rewrite HB. intros Hin. apply (HC tw_tc); [|done].
    unfold chans_of. apply elem_of_map. exists tw_tm. split; [done|]. by apply elem_of_dom_2 in HS. }
  assert (ΘB !! tw_sp = None) as HBs.
  { apply not_elem_of_dom. rewrite HB. intros Hin. apply (HC tw_sc); [|done].
    unfold chans_of. apply elem_of_map. exists tw_sp. split; [done|]. by apply elem_of_dom_2 in HSc. }
  apply (tw_thread_rejected W _ _ _ _ _ _ (TE S x (η tw_tm).1 (η tw_tm).2) (TE Sc y (η tw_sp).1 (η tw_sp).2)
    m P S' Ht (facts_const_all _)); try done.
  - apply lookup_union_Some_l. rewrite lookup_tenv_ofk, HS. done.
  - apply lookup_union_Some_l. rewrite lookup_tenv_ofk, HSc. done.
  - simpl. destruct (Htk tw_sp ltac:(by apply elem_of_dom_2 in HSc) ltac:(done)) as [k Ek]. by rewrite Ek.
Qed.

(** ** The cost of the thunks *)

Lemma tw_body_cost N Δ k T c : sktyped N Δ (tw_body k) T c → fle (Some k) c.
Proof.
  revert Δ T c. induction k as [|k IH]; intros Δ T c H; simpl in H.
  - destruct c; simpl; lia.
  - apply tw_letu_cost in H as (Δ1 & Δ2' & T' & c1 & c2 & H1 & H2 & Hc).
    apply sk_force_cost in H1 as (cb & U & c0 & _ & _ & Hc1).
    apply IH in H2. destruct c0, cb, c1, c2, c; simpl in *; lia.
Qed.

(** tw_thunk k types at no arrow of cost below k. *)
Theorem tw_thunk_cost W N Θ Γ Δ F k ub lb n T U a c :
  typed W N Θ Γ Δ F (tw_thunk k) (TLolli ub lb (Some n) T U a) c → k ≤ n.
Proof.
  intros H. apply typed_skel in H. simpl in H.
  apply sk_abs_cost in H as (Δh & T1 & U1 & c1 & Hb & c' & Hc' & Hc). simpl in Hc'. injection Hc' as <-.
  apply tw_letu_cost in Hb as (Δ1 & Δ2' & T' & k1 & k2 & _ & H2 & Hc2).
  apply tw_body_cost in H2. destruct k1, k2, c1; simpl in *; lia.
Qed.

(** ** The semantic rejection

    The interface of [tw_Σ] has t⁻ : ?(∗ ⊸^∞ ∗).End and s⁺ : End. Q-Recv
    has to admit the thunk λu. let ∗ = u in spin, which is in V at cost ∞
    at every level ([tw_spin_V]). After the arrival, the close of t and
    three β steps, the thread forces spin forever while it holds s⁺. Each
    force lowers the credit of s⁺ strictly (hlow), a natural number below
    the tickets of s⁺, and P at a level above that number fails
    ([tw_spin_core]). *)

Definition tw_pay : ty := TLolli UNone LNone None TUnit TUnit (Some 0).
Definition tw_spin_thunk : expr := Lam (LetU (Var 0) sp_spin).
Definition tw_Σ (x y : point) : senv :=
  <[tw_tm := (SSeq (SRcv 0 tw_pay) SEnd, x)]> {[tw_sp := (SEnd, y)]}.
Definition tw_loop : expr := LetU sp_spin (EClose (Chan tw_sp)).

Abbreviation LF := (Some (Some tt)).

Lemma spin_typed_lf W Γ F n : typed W (Some tt) ∅ Γ (nones n) F sp_spin TUnit None.
Proof.
  unfold sp_spin.
  apply (force_unit W (Some tt) Γ (nones n) F _ bcs0 None (Some 0)); [apply hold_bcs0'|].
  apply e_box_tbox; [apply spare_unl, nones_spare|done|].
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil.
  rewrite lenv_pinst_cons', lenv_pinst_nones. cbn [fmap option_fmap option_map pinst_ty].
  apply (force_unit W (Some tt) _ _ _ (Var 0) (bcs_inst (pshift 0) bcs0) None (Some 0)); [apply hold_bcs0|].
  apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
Qed.

Lemma tw_spin_thunk_typed : typed W_cl (Some tt) ∅ hc_empty [] (∅, None) tw_spin_thunk tw_pay (Some 0).
Proof.
  eapply e_abs with (Θh := ∅) (Δh := []) (T := TUnit) (U := TUnit).
  - apply lb_below_none. intros y o Hy. by rewrite lookup_nil in Hy.
  - apply thage_nil'.
  - constructor.
  - done.
  - exact I.
  - eapply e_letu with (Θ1 := ∅) (Θ2 := ∅) (Θ2' := ∅) (Δ1 := [Some TUnit]) (Δ2 := [None]) (Δ2' := [None])
      (c1 := Some 0) (c2 := None).
    + apply tsplit_empty.
    + constructor. constructor.
    + apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
    + apply thage_nil'.
    + constructor. constructor.
    + apply (spin_typed_lf W_cl _ _ 1).
Qed.

Lemma tw_spin_V (EM : excluded_middle) R n : Vm live LF n R ∅ tw_pay tw_spin_thunk.
Proof.
  assert (wmodels R W_cl) as HR.
  { split; [intros a Ha; simpl in Ha; set_solver|intros ? ? []]. }
  pose proof (lf_thread EM W_cl R ∅ tw_spin_thunk tw_pay (Some 0) tw_spin_thunk_typed HR n) as H.
  unfold tkm in H. rewrite fmap_empty in H.
  apply (Em_stop live LF _ _ _ tw_pay _ _ _ I) in H; [done|]. by apply val_irred.
Qed.

(** One step of the thread alone. A β step keeps Ξ and the level, a force
    lowers every non-idle end of the thread and the level. *)
Lemma tw_tau_beta n W Ξ T e e' : olt ozero n → tstep e LBeta e' →
  Pm live LF n W Ξ T (∅, {[0 := e]}) → ∃ W', Pm live LF n W' Ξ T (∅, {[0 := e']}).
Proof.
  intros H0 Hs HP. rewrite Pm_iff in HP. destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (HP H0) (wext_refl W)) as (_ & _ & _ & Htau & _).
  assert (istep (∅, {[0 := e]}) (EvSolo 0 LBeta PickNone) (∅, <[0 := e']> {[0 := e]})) as Hi.
  { apply (p_act_beta _ _ _ _ e); [by rewrite lookup_singleton|done|by left]. }
  destruct (Htau _ _ Hi eq_refl ltac:(simpl; set_solver)) as (W' & Ξ' & _ & Hn & Hc).
  destruct Hn as (Ξ0 & Hst & Hg). simpl in Hst, Hg. subst Ξ0. apply hghost_empty in Hg as ->.
  exists W'. rewrite insert_singleton in Hc. exact (proj1 Hc eq_refl).
Qed.

Lemma tw_tau_force n W Ξ T e e' : olt ozero n → tstep e LForce e' →
  Pm live LF n W Ξ T (∅, {[0 := e]}) →
  ∃ W' Ξ', hlow 0 ∅ Ξ Ξ' ∧ ∀ j, ole (oadd j 1) n → Pm live LF j W' Ξ' T (∅, {[0 := e']}).
Proof.
  intros H0 Hs HP. rewrite Pm_iff in HP. destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (HP H0) (wext_refl W)) as (_ & _ & _ & Htau & _).
  assert (istep (∅, {[0 := e]}) (EvSolo 0 LForce PickNone) (∅, <[0 := e']> {[0 := e]})) as Hi.
  { apply (p_act_beta _ _ _ _ e); [by rewrite lookup_singleton|done|by right]. }
  destruct (Htau _ _ Hi eq_refl ltac:(simpl; set_solver)) as (W' & Ξ' & _ & Hn & Hc).
  destruct Hn as (Ξ0 & Hst & Hg). simpl in Hst, Hg. apply hghost_empty in Hg as ->.
  exists W', Ξ0. split; [done|]. rewrite insert_singleton in Hc. exact (proj2 Hc ltac:(done)).
Qed.

Lemma tw_loop_step : tstep tw_loop LForce tw_loop.
Proof.
  apply (tstep_fill (FLetU (EClose (Chan tw_sp))) sp_spin LForce sp_spin I).
  apply tstep_head. exact (t_act_force (EForce (Var 0))).
Qed.

(** The spin while s⁺ is held at credit a: P fails at every level above a. *)
Lemma tw_spin_core a : ∀ n W Ξ Sc y t, ¬ idle Sc →
  Ξ !! tw_sp = Some (0, ((Sc, y), (Some a, t))) → ole (onat (S a)) n →
  Pm live LF n W Ξ TUnit (∅, {[0 := tw_loop]}) → False.
Proof.
  induction a as [a IH] using (well_founded_induction lt_wf).
  intros n W Ξ Sc y t Hid HΞ Hn HP.
  assert (olt ozero n) as H0.
  { eapply ole_trans; [|exact Hn]. apply (onat_le 1 (S a)). lia. }
  destruct (tw_tau_force _ _ _ _ _ _ H0 tw_loop_step HP) as (W' & Ξ' & (_ & _ & Hdec) & HP').
  destruct (Hdec tw_sp _ HΞ ltac:(set_solver) ltac:(set_solver)) as [_ D].
  destruct (D Hid) as (a' & E' & Hlt). simpl in E'.
  destruct a' as [a'|]; unfold flt in Hlt; simpl in Hlt; [|done].
  apply (IH a' ltac:(lia) (onat a) W' Ξ' Sc y t Hid E').
  - apply onat_le. lia.
  - apply HP'. rewrite oadd_onat, Nat.add_1_r. exact Hn.
Qed.

Lemma mproj_empty : mproj ∅ = ∅.
Proof. unfold mproj. apply fmap_empty. Qed.

Lemma recv_env_empty Σ : recv_env Σ ∅ = Σ.
Proof. unfold recv_env. rewrite dom_empty_L, map_filter_empty, map_union_empty. apply map_filter_id. set_solver. Qed.

Lemma hifc_empty_view (Ξ : held) : hifc ∅ Ξ = hview Ξ.
Proof. unfold hifc. apply map_filter_id. intros. set_solver. Qed.

Lemma hforget_empty (Ξ : held) : hforget ∅ Ξ = Ξ.
Proof.
  apply map_eq. intros o. unfold hforget. rewrite map_lookup_imap.
  destruct (Ξ !! o); simpl; [|done]. by rewrite decide_False by set_solver.
Qed.

(** The entries of Ξ at the start: both ends held by thread 0, at the
    counters and tickets of η. *)
Lemma tw_start η x y (Ξ : held) T o S z :
  hifc ∅ Ξ = tkmenv (tenv_ofk η (tw_Σ x y)) → hok T (∅, {[0 := tw_thread]}) Ξ →
  tw_Σ x y !! o = Some (S, z) → Ξ !! o = Some (0, ((S, z), ((η o).2.1, (η o).2))).
Proof.
  intros Hifc Hh Ho. rewrite hifc_empty_view in Hifc.
  assert (hview Ξ !! o = Some ((S, z), ((η o).2.1, (η o).2))) as Hv.
  { rewrite Hifc. unfold tkmenv. rewrite lookup_fmap, lookup_tenv_ofk, Ho. done. }
  unfold hview in Hv. rewrite lookup_fmap in Hv. destruct (Ξ !! o) as [[i en]|] eqn:E; [|done].
  injection Hv as ->. destruct (hk_thread Hh o i _ E) as [e He]. simpl in He.
  destruct (decide (i = 0)) as [->|Hne]; [done|]. by rewrite lookup_singleton_ne in He.
Qed.

Lemma tw_Σ_tm x y : tw_Σ x y !! tw_tm = Some (SSeq (SRcv 0 tw_pay) SEnd, x).
Proof. unfold tw_Σ. by rewrite lookup_insert. Qed.

Lemma tw_Σ_sp x y : tw_Σ x y !! tw_sp = Some (SEnd, y).
Proof. unfold tw_Σ. rewrite lookup_insert_ne by discriminate. by rewrite lookup_singleton. Qed.

Definition tw_after_recv : expr :=
  LetU (EClose (Chan tw_tm)) (LetU (App tw_spin_thunk EUnit) (EClose (Chan tw_sp))).

Lemma tw_app_step : tstep (LetU (App tw_spin_thunk EUnit) (EClose (Chan tw_sp))) LBeta
  (LetU (LetU EUnit sp_spin) (EClose (Chan tw_sp))).
Proof.
  apply (tstep_fill (FLetU (EClose (Chan tw_sp))) (App tw_spin_thunk EUnit) LBeta (LetU EUnit sp_spin) I).
  apply tstep_head. exact (t_act_app (LetU (Var 0) sp_spin) EUnit ltac:(done)).
Qed.

Lemma tw_unit_step : tstep (LetU (LetU EUnit sp_spin) (EClose (Chan tw_sp))) LBeta tw_loop.
Proof.
  apply (tstep_fill (FLetU (EClose (Chan tw_sp))) (LetU EUnit sp_spin) LBeta sp_spin I).
  apply tstep_head. constructor.
Qed.

(** The thread at payload cost ∞ is in lf_semx at no annotation, in no
    world. *)
Theorem tw_sem_rejected (EM : excluded_middle) η R x y :
  ¬ lf_semx η R (tw_Σ x y) (∅, {[0 := tw_thread]}) TUnit.
Proof.
  intros H.
  destruct ((η tw_sp).2.1) as [k|] eqn:Ek.
  2:{ destruct (H (onat 1)) as (Ξ & Hifc & HP). rewrite Pm_iff in HP.
      destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (HP (onat_lt 0 1 ltac:(lia))) (wext_refl R)) as (_ & _ & Hh & _). simpl in Hh.
      pose proof (tw_start η x y Ξ _ _ _ _ Hifc Hh (tw_Σ_sp x y)) as Hs.
      destruct (hk_cap Hh tw_sp _ (lookup_hentry _ _ _ _ Hs)) as (_ & _ & Hk). simpl in Hk.
      rewrite Ek in Hk. by destruct Hk. }
  destruct (H (onat (k + 4))) as (Ξ & Hifc & HP). rewrite Pm_iff in HP.
  destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (HP (onat_lt 0 (k + 4) ltac:(lia))) (wext_refl R)) as (_ & _ & Hh & _ & _ & Hrecv & _). simpl in Hh.
  pose proof (tw_start η x y Ξ _ _ _ _ Hifc Hh (tw_Σ_tm x y)) as Htm.
  pose proof (tw_start η x y Ξ _ _ _ _ Hifc Hh (tw_Σ_sp x y)) as Hsp. rewrite Ek in Hsp.
  (* the arrival of the spinning thunk *)
  set (e1 := LetP (Pair tw_spin_thunk (Chan tw_tm)) (LetU (EClose (Var 0)) (LetU (App (Var 1) EUnit) (EClose (Chan tw_sp))))).
  assert (istep (∅, {[0 := tw_thread]}) (EvOffer 0 (SRecv tw_tm tw_spin_thunk)) (∅ ∖ ∅, <[0 := e1]> {[0 := tw_thread]})) as Hi.
  { eapply p_act_session; [by rewrite lookup_singleton| |simpl; set_solver].
    apply (tstep_fill (FLetP _) (ERecv (Chan tw_tm)) _ (Pair tw_spin_thunk (Chan tw_tm)) I).
    apply tstep_head. by constructor. }
  destruct (Hrecv _ _ _ _ Hi) as (S0 & x0 & fm & m & U & S & Hl & Hu & Hlow0 & Hall).
  rewrite hifc_empty_view in Hl. unfold hview in Hl. rewrite lookup_fmap, Htm in Hl. injection Hl as <- <- <-.
  assert (unfoldS (SSeq (SRcv 0 tw_pay) SEnd) = SSeq (SRcv 0 tw_pay) SEnd) as Hu0 by reflexivity.
  rewrite Hu0 in Hu. injection Hu as <- <- <-.
  destruct Hlow0 as [Ξ1 Hlow1]. pose proof (hpay_of_hlow _ _ _ _ Hlow1) as Hpay.
  set (Ξ' := hforget ∅ (<[tw_tm := (0, ((SEnd, pt_shift 1 x), ((η tw_tm).2.1, (η tw_tm).2)))]> (hlmax 0 {[tw_tm]} Ξ)
                          ∪ ((λ en, (0, en)) <$> (∅ : menv)))).
  assert (Pm live LF (onat (k + 3)) R Ξ' TUnit (∅ ∖ ∅ ∪ ∅, <[0 := e1]> {[0 := tw_thread]})) as HP1.
  { apply (Hall (onat (k + 3)) ∅ Ξ' ∅).
    - rewrite oadd_onat. apply onat_le. simpl. lia.
    - set_solver.
    - split.
      + unfold ifc_closed. rewrite mproj_empty, dom_empty_L. set_solver.
      + rewrite mproj_empty. split; [set_solver|]. intros o S1 y1 S2 y2 Ho. by rewrite lookup_empty in Ho.
    - simpl. replace (∅ ∖ ∅ ∪ ∅ : gset chan) with (∅ : gset chan) by set_solver.
      rewrite mproj_empty, recv_env_empty, !hifc_empty_view. unfold Ξ'. rewrite fmap_empty, map_union_empty, hforget_empty.
      apply map_eq. intros o. unfold mproj, hview. rewrite !lookup_fmap.
      destruct (decide (o = tw_tm)) as [->|Hne].
      + by rewrite !lookup_insert.
      + rewrite !lookup_insert_ne by done. rewrite lookup_fmap, lookup_hlmax, lookup_fmap.
        destruct (Ξ !! o) as [he|]; [|done]. simpl. by case_decide.
    - split_and!.
      + intros o en Ho. by rewrite lookup_empty in Ho.
      + intros o en Ho. by rewrite lookup_empty in Ho.
      + intros o en en' Ho. by rewrite lookup_empty in Ho.
      + exists (SSeq (SRcv 0 tw_pay) SEnd), x, ((η tw_tm).2.1), ((η tw_tm).2), 0, tw_pay, SEnd, (hlmax 0 {[tw_tm]} Ξ).
        split_and!; [exact Htm|done|by apply hlmax_hlow|done|done].
    - change (payload_at 0 tw_pay x) with tw_pay. apply (tw_spin_V EM). }
  rewrite insert_singleton in HP1.
  replace (∅ ∖ ∅ ∪ ∅ : gset chan) with (∅ : gset chan) in HP1 by set_solver.
  assert (Ξ' !! tw_sp = Some (0, ((SEnd, y), (Some (k - 1), (η tw_sp).2)))) as Hsp1.
  { unfold Ξ'. rewrite fmap_empty, map_union_empty, hforget_empty.
    rewrite lookup_insert_ne by discriminate. rewrite lookup_hlmax, Hsp. simpl.
    rewrite decide_True; [done|]. split_and!; [done|set_solver|]. apply end_not_idle. reflexivity. }
  (* the β step of the pair *)
  destruct (tw_tau_beta _ _ _ _ e1 tw_after_recv (onat_lt 0 (k + 3) ltac:(lia))
    ltac:(apply tstep_head; by constructor) HP1) as (W2 & HP2).
  (* the close of t, an offer *)
  rewrite Pm_iff in HP2.
  destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (HP2 (onat_lt 0 (k + 3) ltac:(lia))) (wext_refl W2)) as (_ & _ & _ & _ & _ & _ & Hclose & _).
  set (e3 := LetU EUnit (LetU (App tw_spin_thunk EUnit) (EClose (Chan tw_sp)))).
  assert (istep (∅, {[0 := tw_after_recv]}) (EvOffer 0 (SClose tw_tm)) (∅ ∖ ∅, <[0 := e3]> {[0 := tw_after_recv]})) as Hi3.
  { eapply p_act_session; [by rewrite lookup_singleton| |simpl; set_solver].
    apply (tstep_fill (FLetU _) (EClose (Chan tw_tm)) _ EUnit I). apply tstep_head. constructor. }
  destruct (Hclose _ _ _ Hi3) as (S3 & x3 & fm3 & Ξ3 & _ & _ & _ & Hn3 & Hc3).
  destruct Hn3 as (Ξ0 & Hst3 & Hg3). simpl in Hg3. apply hghost_empty in Hg3 as ->.
  destruct Hst3 as (Ξa & _ & (_ & _ & Hdec3) & ->).
  destruct (Hdec3 tw_sp _ Hsp1 ltac:(set_solver) ltac:(set_solver)) as [_ D3].
  destruct (D3 ltac:(apply end_not_idle; reflexivity)) as (a3 & E3 & Hlt3). simpl in E3.
  destruct a3 as [a3|]; unfold flt in Hlt3; simpl in Hlt3; [|done].
  assert (Pm live LF (onat (k + 2)) W2 (delete tw_tm Ξa) TUnit (∅, {[0 := e3]})) as HP3.
  { rewrite insert_singleton in Hc3. replace (∅ ∖ ∅ : gset chan) with (∅ : gset chan) in Hc3 by set_solver.
    apply (proj2 Hc3 ltac:(done)). rewrite oadd_onat. apply onat_le. simpl. lia. }
  assert (delete tw_tm Ξa !! tw_sp = Some (0, ((SEnd, y), (Some a3, (η tw_sp).2)))) as Hsp3.
  { by rewrite lookup_delete_ne by discriminate. }
  (* three β steps reach the spin *)
  destruct (tw_tau_beta _ _ _ _ e3 (LetU (App tw_spin_thunk EUnit) (EClose (Chan tw_sp)))
    (onat_lt 0 (k + 2) ltac:(lia)) ltac:(apply tstep_head; constructor) HP3) as (W4 & HP4).
  destruct (tw_tau_beta _ _ _ _ _ (LetU (LetU EUnit sp_spin) (EClose (Chan tw_sp)))
    (onat_lt 0 (k + 2) ltac:(lia)) tw_app_step HP4)
    as (W5 & HP5).
  destruct (tw_tau_beta _ _ _ _ _ tw_loop
    (onat_lt 0 (k + 2) ltac:(lia)) tw_unit_step HP5)
    as (W6 & HP6).
  apply (tw_spin_core a3 (onat (k + 2)) W6 _ SEnd y _ ltac:(apply end_not_idle; reflexivity) Hsp3); [|exact HP6].
  apply onat_le. lia.
Qed.

Print Assumptions tw_rejected.
Print Assumptions tw_thunk_cost.
Print Assumptions tw_sem_rejected.
