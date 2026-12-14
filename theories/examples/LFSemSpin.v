(** * A thread that would spin while it holds an end, lock free in the relation

      spin       = force !(f = force f)
      sp_thread  = let ∗ = case sb_not (inj₂ ∗) of inl w ⇒ w | inr w ⇒ (let ∗ = w in spin)
                   in close d⁺
      sp_partner = close d⁻

    The flag is always inj₁ ∗, so the thread closes d⁺ after three β
    steps and the arm that spins is dead. Both arms read their binder,
    because a unit is not unlimited and E-Unit asks the rest of Δ
    unlimited. Run alone, the dead arm would hold d⁺ forever and the
    partner would wait forever.

    The static system rejects the thread at every finite bound N, by
    counting alone. A force costs 1 on top of the cost of its box, so the
    box of spin has a cost c with 1 + c ≤ c, and c = ∞. E-Case costs the
    maximum of its arms, so the case costs ∞. E-LetU ages d⁺ by the cost
    of the case, and an end that is not idle covers the cost by its
    credit, at most its tickets, at most N ([sp_thread_rejected]). No
    world, annotation or finite bound types the closed process
    ([sp_rejected]). At N = ∞ the credit of d⁺ is ∞ and the process types
    ([sp_df_typed], so [sp_deadlock_free] by [soundness]). The rejection
    is the counting alone.

    The relation does not read the dead arm. The thread is in E at mode
    Some 2 by hand: three deterministic β steps, which cost nothing at
    κ_L and leave every counter alone, reach let ∗ = ∗ in close d⁺, which
    [lf_thread] types at the tickets of d⁺. [lf_p_term_gen] makes it a
    component, the partner is typed statically, [lf_p_connect] composes
    the two, and [lf_sems_adequacy] gives lock freedom
    ([sp_lock_free]). *)

From GV Require Export examples.SemBranch examples.LFClose examples.Rejects.
From GV Require Import static.Inversion static.Exact relation.MRedex relation.MFund.
From GV Require Import soup.SoupCompose soup.LFCompose soup.LFTyped lockfree.FairRun.
From GV Require Import examples.Tools2 static.LetVar.
From GV Require compat.PTermLF.

(** ** The program *)

(** spin = force !(f = force f). Inside the box, Var 0 is the box itself. *)
Definition sp_spin : expr := EForce (EBox (EForce (Var 0))).

Definition dc : chan := "d".
Definition dp : cend := (dc⁺)%cend.
Definition dm : cend := (dc⁻)%cend.

Definition sp_thread : expr := LetU (Case sb_flag (Var 0) (LetU (Var 0) sp_spin)) (cl dp).
Definition sp_partner : expr := cl dm.

Definition sp_config : proc := ({[dc]}, {[+ sp_thread +]} ⊎ {[+ sp_partner +]}).

(** ** The thread in E at mode Some 2 *)

Lemma det_beta_letu e e' k : det_beta e e' → det_beta (LetU e k) (LetU e' k).
Proof.
  intros [Hs Hd]. split; [by apply (tstep_fill (FLetU k))|].
  assert (¬ is_val e) as Hv by (intros Hv; exact (val_no_tstep _ _ _ Hs Hv)).
  intros α e'' H. destruct (tstep_fill_inv (FLetU k) e α e'' I Hv H) as (e0 & Hs0 & ->).
  destruct (Hd _ _ Hs0) as [-> ->]. done.
Qed.

Lemma Em_det κ cm n W Ψ T F d e e' : det_beta e e' →
  (∀ j, ole (oadd j (c_beta κ)) n → Em κ cm j W Ψ T F d e') → Em κ cm n W Ψ T F d e.
Proof. intros [Hs Hd] H. exact (Em_beta κ cm n W Ψ T F d e e' Hd Hs H). Qed.

(** d⁺ at credit and tickets 1, the half of N = 2. *)
Definition sp_x : point := MkPt (NConst 0) true 0.
Definition sp_η : iann := khalf (Some 2).
Definition ΣS : senv := {[dp := (SEnd, sp_x)]}.

Lemma Θ_thread : tenv_ofk sp_η ΣS ∪ ∅ = {[dp := TE SEnd sp_x (Some 1) (Some 1, Some 2)]}.
Proof. unfold sp_η. rewrite tenv_ofk_half. unfold tenv_of, ΣS. by rewrite map_union_empty, map_fmap_singleton. Qed.

Lemma thage_0_single o S x a m : fle (Some 0) a → fle a m.1 →
  thage (Some 0) {[o := TE S x a m]} {[o := TE S x a m]}.
Proof.
  intros H0 Ham o'. destruct (decide (o' = o)) as [->|Hne].
  - rewrite lookup_singleton. simpl. destruct (decide (o = o)) as [_|]; [|done]. simpl.
    split_and!; try done.
    + by left.
    + destruct a as [k|]; simpl; [f_equal; lia|done].
  - by rewrite lookup_singleton_ne.
Qed.

(** The live continuation is typed statically, at d⁺ alone. *)
Lemma live_typed :
  typed W_cl (Some tt) (tenv_ofk sp_η ΣS ∪ ∅) hc_empty [] (∅, None) (LetU EUnit (cl dp)) TUnit
    (fadd (Some 0) (fadd (Some 0) (Some 1))).
Proof.
  rewrite Θ_thread.
  eapply e_letu with (Θ1 := ∅) (Θ2 := {[dp := TE SEnd sp_x (Some 1) (Some 1, Some 2)]})
    (Θ2' := {[dp := TE SEnd sp_x (Some 1) (Some 1, Some 2)]}) (Δ1 := []) (Δ2 := []) (Δ2' := []).
  - split; [apply map_disjoint_empty_l|by rewrite map_empty_union].
  - apply lsplit_nil.
  - apply e_unit. intros ? Hin. inversion Hin.
  - apply thage_0_single; simpl; lia.
  - constructor.
  - apply cl_typed. simpl. lia.
Qed.

Section sem.
  Context (EM : excluded_middle).

(** The thread: three deterministic β steps, then the live continuation. *)
Lemma sp_thread_E R n :
  wmodels R W_cl →
  Em live (Some (Some tt)) n R (tkmenv (tenv_ofk sp_η ΣS ∪ ∅)) TUnit ∅ None sp_thread.
Proof.
  intros HR. unfold sp_thread, sb_flag, sb_not.
  apply (Em_det _ _ _ _ _ _ _ _ _
    (LetU (Case (Case (Inj true EUnit) (Inj true (Var 0)) (Inj false (Var 0))) (Var 0) (LetU (Var 0) sp_spin)) (cl dp))).
  { apply det_beta_letu, det_beta_case, det_beta_app. done. }
  intros j1 _. apply (Em_det _ _ _ _ _ _ _ _ _ (LetU (Case (Inj false EUnit) (Var 0) (LetU (Var 0) sp_spin)) (cl dp))).
  { apply det_beta_letu, det_beta_case, (det_beta_inr EUnit). done. }
  intros j2 _. apply (Em_det _ _ _ _ _ _ _ _ _ (LetU EUnit (cl dp))).
  { apply det_beta_letu, (det_beta_inl EUnit). done. }
  intros j3 _. exact (lf_thread EM W_cl R _ _ TUnit _ live_typed HR j3).
Qed.

Lemma sp_thread_sems : lf_sems sp_η W_cl ΣS (∅, {[0 := sp_thread]}) TUnit.
Proof.
  apply (lf_p_term_gen W_cl sp_η ΣS ∅ ∅ sp_thread TUnit).
  - constructor.
  - intros o. unfold ΣS. rewrite !dom_singleton_L, !elem_of_singleton. intros ->. discriminate.
  - intros o. rewrite dom_empty_L. set_solver.
  - set_solver.
  - intros; apply tfin_fin; by eexists.
  - set_solver.
  - intros R HR _ n. by apply sp_thread_E.
Qed.

Lemma ΣS_dual : senv_dual ΣS = {[dm := (SEnd, pt_dual sp_x)]}.
Proof. unfold senv_dual, ΣS. by rewrite map_fmap_singleton, kmap_singleton. Qed.

Lemma sp_partner_sems : lf_sems sp_η W_cl (senv_dual ΣS) (∅, {[1 := sp_partner]}) TUnit.
Proof. rewrite ΣS_dual. apply (lf_fundamental EM). rewrite PTermLF.erase_one. apply (cl_term (Some 2)). Qed.

Lemma chans_ΣS : chans_of ΣS = {[dc]}.
Proof. unfold chans_of, ΣS. by rewrite dom_singleton_L, set_map_singleton_L. Qed.

(** The program with its two threads named 0 and 1. *)
Definition sp_q : config := ({[dc]}, {[0 := sp_thread]} ∪ {[1 := sp_partner]}).

Lemma sp_q_erase : erase sp_q = sp_config.
Proof. by apply erase_two. Qed.

Lemma sp_sems : lf_sems sp_η (swjoin W_cl W_cl) ∅ sp_q TUnit.
Proof.
  assert (chans_of (∅ : senv) = ∅) as E0 by (unfold chans_of; by rewrite dom_empty_L, set_map_empty).
  pose proof (lf_p_connect sp_η W_cl W_cl ∅ ∅ ΣS ∅ ∅ {[0 := sp_thread]} {[1 := sp_partner]} TUnit) as H.
  rewrite E0, chans_ΣS, !(left_id_L ∅ (∪)) in H. apply H; clear H.
  - exact sp_thread_sems.
  - exact sp_partner_sems.
  - apply map_disjoint_singleton_l. by rewrite lookup_singleton_ne.
  - intros o _. apply tpair_half.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
Qed.
End sem.

Theorem sp_lock_free : excluded_middle → functional_choice → lock_free sp_config.
Proof.
  intros EM FC. rewrite <-sp_q_erase. apply (lf_sems_adequacy EM FC sp_η (swjoin W_cl W_cl) sp_q TUnit).
  - apply swf_bare. intros g [Hg|Hg]; destruct Hg.
  - exact (sp_sems EM).
Qed.

(** ** The static rejection *)

Lemma sk_case_inv N Δ e e1 e2 T c : sktyped N Δ (Case e e1 e2) T c →
  ∃ Δ2' T2 T' c0 c1 c2, sktyped N (Some T2 :: Δ2') e2 T' c2 ∧ fle (fadd c0 (fmax c1 c2)) c.
Proof.
  remember (Case e e1 e2) as e0 eqn:He. induction 1; try discriminate.
  - injection He as <- <- <-. do 6 eexists. split; [done|apply fle_refl].
  - destruct (IHsktyped He) as (? & ? & ? & ? & ? & ? & Hr & Hc).
    do 6 eexists. split; [done|by eapply fle_trans].
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
Qed.

(** The box of spin costs ∞. Its body forces the box once more through
    the self of an E-Rec, at cost 1 plus the cost of the box. At the
    instance at the cost of [bcore] the body costs at most that cost. *)
Lemma sk_spin_cost N Δ T c : (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
  sktyped N Δ sp_spin T c → c = None.
Proof.
  intros HN H. unfold sp_spin in H.
  apply sk_force_cost in H as (cb & U & c0 & Hbox & _ & Hc).
  destruct (sk_box_body _ _ _ _ _ HN Hbox _ _ (skle_refl _))
    as (_ & Γb & ρ & cb1 & UB1 & τ1 & Hb & _ & _ & _ & Hself).
  simpl in Hb. apply sk_force_cost in Hb as (cb2 & U2 & c2 & Hv & _ & _).
  apply sk_var_anc, Hself in Hv as (T1 & c1 & cS & _ & _ & Hle1 & Hrec & _).
  destruct (sk_box_inst _ _ _ _ _ HN Hrec) as (cB & UB & τ & HB & HleB).
  destruct (sk_box_body _ _ _ _ _ HN Hrec _ _ HleB)
    as (_ & Γb' & ρ' & cb3 & UB3 & τ3 & Hb' & Hc3 & _ & Hout & _).
  simpl in Hb'. apply sk_force_cost in Hb' as (cb4 & U4 & c4 & Hv' & _ & Hc4).
  apply sk_var_anc, Hout, anc_top in Hv'.
  destruct (callbox_gen _ _ _ Hv') as (cB' & UB' & τ' & HB' & HcB & _).
  rewrite HB in HB'. injection HB' as <- <-.
  destruct (callbox_gen _ _ _ Hle1) as (cB' & UB' & τ'' & HB' & HcB' & _).
  rewrite HB in HB'. injection HB' as <- <-.
  clear - Hc Hc3 Hc4 HcB HcB'.
  repeat match goal with x : fuel |- _ => destruct x end; simpl in *; try done; lia.
Qed.

Lemma sk_letu_cost N Δ e1 e2 T c : sktyped N Δ (LetU e1 e2) T c →
  ∃ Δ2' T' c1 c2, sktyped N Δ2' e2 T' c2 ∧ fle (fadd c1 c2) c.
Proof.
  remember (LetU e1 e2) as e0 eqn:He. induction 1; try discriminate.
  - injection He as <- <-. do 4 eexists. split; [done|apply fle_refl].
  - destruct (IHsktyped He) as (? & ? & ? & ? & Hr & Hc).
    do 4 eexists. split; [done|by eapply fle_trans].
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
  - exfalso. match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact H end.
Qed.

(** The dead arm, let ∗ = w in spin, costs ∞, and so does the case. *)
Lemma sk_case_cost N Δ e T c : (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
  sktyped N Δ (Case e (Var 0) (LetU (Var 0) sp_spin)) T c → c = None.
Proof.
  intros HN H. apply sk_case_inv in H as (Δ2' & T2 & T' & c0 & c1 & c2 & Hs & Hc).
  apply sk_letu_cost in Hs as (Δ3 & T3 & c3 & c4 & Hs & Hc').
  apply (sk_spin_cost _ _ _ _ HN) in Hs as ->. destruct c0, c1, c2, c3, c; simpl in *; done.
Qed.

Lemma te_cr_pinst σ e : te_cr (tentry_pinst σ e) = te_cr e.
Proof. done. Qed.

Lemma te_tk_pinst σ e : te_tk (tentry_pinst σ e) = te_tk e.
Proof. done. Qed.

Lemma te_sty_pinst σ e : te_sty (tentry_pinst σ e) = te_sty e.
Proof. done. Qed.

(** The thread holds d⁺ across a case of cost ∞, and closes d⁺ after, so
    d⁺ is not idle. Its credit would have to be ∞, and its tickets with
    it. *)
Theorem sp_thread_rejected W Θ Γ Δ F T c e0 :
  typed W (Some tt) Θ Γ Δ F sp_thread T c → facts_const W →
  Θ !! dp = Some e0 → (te_tk e0).1 ≠ None → False.
Proof.
  intros H Hfc He0 Htk.
  apply inv_letu in H as (Θ' & Γ' & Δ' & F' & Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T' & c1 & c2
    & Ho & Hs & _ & H1 & Hage & _ & H2).
  destruct (opened_cons _ _ _ _ _ _ _ _ _ Ho) as (σ & Hσl & _ & _).
  pose proof (typed_tfacts _ _ _ _ _ _ _ _ _ H1) as [Hd1 _].
  unfold sb_flag, sb_not, sp_spin in Hd1. simpl in Hd1.
  assert (Θ2 !! dp = Some (tentry_pinst σ e0)) as Hd2.
  { eapply tsplit_lookup_r; [done| |by apply Hσl]. rewrite <-Hd1. set_solver. }
  apply typed_skel in H1. apply (sk_case_cost _ _ _ _ _ (λ ss Hs, Hs)) in H1 as ->.
  specialize (Hage dp). rewrite Hd2 in Hage. destruct (Θ2' !! dp) as [e2|] eqn:He2; [|done].
  destruct Hage as (Hsty & _ & _ & [Hc|Hidle] & _ & Hcrtk).
  - rewrite te_cr_pinst in Hc. rewrite te_cr_pinst, te_tk_pinst in Hcrtk.
    destruct (te_cr e0), (te_tk e0) as [[k|] u]; simpl in *; try done; congruence.
  - unfold cl in H2. apply inv_close in H2 as (Θ'' & Γ'' & Δ'' & F'' & S0 & x & a & mS & c0 & Ho2 & HS0 & _ & Hch).
    destruct (opened_cons _ _ _ _ _ _ _ _ _ Ho2) as (σ2 & Hl2 & _ & _).
    edestruct (inv_chan_sty _ _ _ _ _ _ _ _ _ Hch) as (e3 & He3 & Hss); [reflexivity|].
    rewrite (Hl2 _ _ He2) in He3. injection He3 as <-.
    destruct HS0 as [HS0|[Hm _]]; [|discriminate].
    apply (end_not_idle S0 HS0). apply (idle_ssub _ _ Hss).
    rewrite te_sty_pinst, Hsty, te_sty_pinst. exact Hidle.
Qed.

(** Every end of a typed thread has finite tickets in the lock-free mode,
    an interface end and an end of a restricted channel alike ([tfin]). *)
Lemma sp_thread_side_rejected η W Σ C T : ¬ ptyped (Some tt) η W Σ (C, {[+ sp_thread +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & HB & _ & _ & _ & HBs & Htk & Ht & _).
  pose proof (typed_tfacts _ _ _ _ _ _ _ _ _ Ht) as [Hd _].
  assert (dp ∈ dom (tenv_ofk η Σ ∪ ΘB)) as Hin.
  { rewrite <-Hd. unfold sp_thread, cl, sb_flag, sb_not, sp_spin. simpl. set_solver. }
  apply elem_of_dom in Hin as [e0 He0].
  apply (sp_thread_rejected W _ _ _ _ _ _ e0 Ht (facts_const_all _) He0).
  apply lookup_union_Some_raw in He0 as [He0|[_ He0]].
  - rewrite lookup_tenv_ofk in He0. destruct (Σ !! dp) eqn:HΣ; [|done]. injection He0 as <-. simpl.
    pose proof (Htk dp ltac:(by apply elem_of_dom)) as Hle.
    intros E. destruct (Hle ltac:(done)) as [k Ek]. congruence.
  - assert (dc ∈ C) as HC by (apply (HB dp), elem_of_dom; eauto).
    destruct (HBs dc HC) as (S & x & m & m' & _ & Hfm & _ & _ & Hp & _).
    unfold dp in He0. rewrite Hp in He0. injection He0 as <-. simpl.
    intros E. destruct (Hfm ltac:(done)) as [k Ek]. congruence.
Qed.

Lemma sp_thread_partner_ne : sp_thread ≠ sp_partner.
Proof. discriminate. Qed.

(** No bound, annotation or world types the closed process. *)
Theorem sp_rejected η W : ¬ ptyped (Some tt) η W ∅ sp_config TUnit.
Proof.
  intros H.
  apply ptyped_two in H as (W1 & W2 & Σ1 & Σ2 & ΣC & C1 & C2 & u1 & u2 & _ & _ & _ & Hu & H1 & H2 & _ & _).
  assert (u1 = sp_thread ∨ u2 = sp_thread) as [->| ->].
  { assert (sp_thread ∈ ({[+ u1 +]} ⊎ {[+ u2 +]} : gmultiset expr)) as Ht by (rewrite Hu; multiset_solver).
    apply gmultiset_elem_of_disj_union in Ht. rewrite !gmultiset_elem_of_singleton in Ht.
    destruct Ht as [Ht|Ht]; auto. }
  - exact (sp_thread_side_rejected _ _ _ _ _ H1).
  - exact (sp_thread_side_rejected _ _ _ _ _ H2).
Qed.

(** ** At N = ∞ the static system accepts the process

    At N = ∞ the credit of d⁺ is ∞, so E-LetU covers the cost ∞ of the
    case, and the process types ([sp_df_typed]). The rejection at a
    finite N comes from the counting alone. Deadlock freedom follows by
    [soundness] ([sp_deadlock_free]). *)

Lemma force_unit W N Γ Δ F e C cb c0 :
  hold_at W Γ C [] → typed W N ∅ Γ Δ F e (tbox 0 0 C None cb TUnit) c0 →
  typed W N ∅ Γ Δ F (EForce e) TUnit (fadd c0 (fadd (Some 1) cb)).
Proof.
  intros HC He.
  pose proof (e_force_at W N ∅ Γ Δ F e 0 0 C None cb TUnit [] [] c0 eq_refl HC eq_refl (sinsts_repeat_end N 0) I He) as H.
  rewrite sinst_nil in H. exact H.
Qed.

Lemma hold_bcs0 W Γ σ : hold_at W Γ (bcs_inst σ bcs0) [].
Proof. intros x y (g0 & Ho & _). unfold bcs_open in Ho. simpl in Ho. by destruct Ho as (? & [] & _). Qed.

Lemma hold_bcs0' W Γ : hold_at W Γ bcs0 [].
Proof. intros x y (g0 & Ho & _). unfold bcs_open in Ho. simpl in Ho. by destruct Ho as (? & [] & _). Qed.

(** spin types at N = ∞, at cost ∞. *)
Lemma spin_typed W Γ F n : typed W None ∅ Γ (nones n) F sp_spin TUnit None.
Proof.
  unfold sp_spin.
  apply (force_unit W None Γ (nones n) F _ bcs0 None (Some 0)); [apply hold_bcs0'|].
  apply e_box_tbox; [apply spare_unl, nones_spare|done|].
  intros ss Hk _. destruct ss; [|done]. rewrite sinst_nil.
  rewrite lenv_pinst_cons', lenv_pinst_nones. cbn [fmap option_fmap option_map pinst_ty].
  apply (force_unit W None _ _ _ (Var 0) (bcs_inst (pshift 0) bcs0) None (Some 0)); [apply hold_bcs0|].
  apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
Qed.

Definition BB : ty := TSum TUnit TUnit.

Lemma not_body_typed W N Γ F :
  typed W N ∅ Γ [Some BB] F (Case (Var 0) (Inj true (Var 0)) (Inj false (Var 0))) BB (Some 0).
Proof.
  eapply e_case with (Θ1 := ∅) (Θ2 := ∅) (Θ2' := ∅) (Δ1 := [Some BB]) (Δ2 := [None]) (Δ2' := [None])
    (c0 := Some 0) (c1 := Some 0) (c2 := Some 0).
  - apply tsplit_empty.
  - constructor. constructor.
  - apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
  - apply thage_nil'.
  - constructor. constructor.
  - apply e_inj; [contr_tac|exact I|exact I|]. apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
  - apply e_inj; [contr_tac|exact I|exact I|]. apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
Qed.

Lemma flag_typed W N Γ F : typed W N ∅ Γ [] F sb_flag BB (Some 0).
Proof.
  unfold sb_flag, sb_not.
  eapply e_app with (Θ1 := ∅) (Θ2 := ∅) (Θ2' := ∅) (Δ1 := []) (Δ2 := []) (Δ2' := []) (ub := UNone) (lb := LNone)
    (c := Some 0) (a1 := Some 0) (c1 := Some 0) (c2 := Some 0).
  - apply tsplit_empty.
  - constructor.
  - done.
  - shelve.
  - eapply e_abs with (Θh := ∅) (Δh := []) (T := BB) (U := BB).
    + apply lb_below_none. spare_tac.
    + apply thage_nil'.
    + constructor.
    + contr_tac.
    + exact I.
    + apply not_body_typed.
  - apply thage_nil'.
  - constructor.
  - apply e_inj; [contr_tac|exact I|exact I|]. apply e_unit. apply spare_unl. spare_tac.
  - simpl; lia.
  Unshelve. all: exact I.
Qed.

(** Each arm types alone: the case at N = ∞, at cost ∞. *)
Lemma case_typed W Γ F :
  typed W None ∅ Γ [] F (Case sb_flag (Var 0) (LetU (Var 0) sp_spin)) TUnit None.
Proof.
  eapply e_case with (Θ1 := ∅) (Θ2 := ∅) (Θ2' := ∅) (Δ1 := []) (Δ2 := []) (Δ2' := [])
    (T1 := TUnit) (T2 := TUnit) (c0 := Some 0) (c1 := Some 0) (c2 := None).
  - apply tsplit_empty.
  - constructor.
  - apply flag_typed.
  - apply thage_nil'.
  - constructor.
  - apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
  - eapply e_letu with (Θ1 := ∅) (Θ2 := ∅) (Θ2' := ∅) (Δ1 := [Some TUnit]) (Δ2 := [None]) (Δ2' := [None])
      (c1 := Some 0) (c2 := None).
    + apply tsplit_empty.
    + constructor. constructor.
    + apply e_var. apply spare_only; [done|]. apply spare_but. spare_tac.
    + apply thage_nil'.
    + constructor. constructor.
    + apply (spin_typed W Γ F 1).
Qed.

Lemma thage_inf_single o S x : thage None {[o := TE S x None (None, None)]} {[o := TE S x None (None, None)]}.
Proof.
  intros o'. destruct (decide (o' = o)) as [->|Hne].
  - rewrite lookup_singleton. simpl. destruct (decide (o = o)) as [_|]; [|done]. simpl.
    split_and!; try done. by left.
  - by rewrite lookup_singleton_ne.
Qed.

Lemma thread_df_typed :
  typed W_cl None (tenv_of (fhalf None) None ΣS ∪ ∅) hc_empty [] (∅, None) sp_thread TUnit None.
Proof.
  assert (tenv_of (fhalf None) None ΣS ∪ ∅ = {[dp := TE SEnd sp_x None (None, None)]}) as ->.
  { unfold tenv_of, ΣS. by rewrite map_union_empty, map_fmap_singleton. }
  eapply e_letu with (Θ1 := ∅) (Θ2 := {[dp := TE SEnd sp_x None (None, None)]})
    (Θ2' := {[dp := TE SEnd sp_x None (None, None)]}) (Δ1 := []) (Δ2 := []) (Δ2' := []) (c1 := None).
  - split; [apply map_disjoint_empty_l|by rewrite map_empty_union].
  - apply lsplit_nil.
  - apply case_typed.
  - apply thage_inf_single.
  - constructor.
  - apply cl_typed. done.
Qed.

Theorem sp_df_typed : ∅ ⊢_(swjoin W_cl W_cl) sp_config : TUnit.
Proof.
  assert (chans_of (∅ : senv) = ∅) as E0 by (unfold chans_of; by rewrite dom_empty_L, set_map_empty).
  pose proof (p_connect_half None W_cl W_cl ∅ ∅ ΣS ∅ ∅ {[+ sp_thread +]} {[+ sp_partner +]} TUnit) as H.
  rewrite E0, chans_ΣS, !(left_id_L ∅ (∪)) in H. apply H; clear H.
  - apply (p_term_half None W_cl ΣS ∅ ∅ sp_thread TUnit None).
    + constructor.
    + intros o. rewrite dom_empty_L. set_solver.
    + set_solver.
    + apply pfree_singleton.
    + intros o e He. unfold ΣS in He. apply lookup_singleton_Some in He as [_ <-]. done.
    + set_solver.
    + exact thread_df_typed.
    + apply sw_empty_wok.
  - rewrite ΣS_dual. apply (cl_term None).
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - apply wok_overlap_join, swf_wok, swf_bare. intros g [Hg|Hg]; destruct Hg.
Qed.

Theorem sp_deadlock_free : deadlock_free sp_config.
Proof. exact (soundness _ _ _ sp_df_typed). Qed.

Print Assumptions sp_lock_free.
Print Assumptions sp_rejected.
Print Assumptions sp_deadlock_free.
