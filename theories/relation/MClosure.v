(** * Downward closure and monotonicity of the one relation, at every mode

    The lemmas of relation/Closure.v for V[κ,cm] and E[κ,cm]: values
    are values ([Vm_val]), values are terms
    ([Vm_Em]), both are monotone in the world ([Vm_mono], [Em_mono]),
    downward closed in the index ([Vm_down], [Em_down]), and E is
    antitone in the future ([Em_future]). *)

From GV Require Export relation.Closure.

Lemma cnt_sinsts_end cm k : cnt cm (λ N, sinsts N (repeat SEnd k)).
Proof. destruct cm; simpl; [apply sinsts_repeat_end|done]. Qed.

Section mclosure.
  Context (κ : ctable) (cm : option mode).

  Lemma Vm_val n W Ψ T v : Vm κ cm n W Ψ T v → is_val v.
  Proof.
    revert W Ψ v. induction T as [T IH] using tsize_ind. intros W Ψ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by intros [_ ->]%Vm_unit_iff.
    - by intros (e & -> & _)%Vm_lolli_iff.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & _ & H1 & H2)%Vm_prod_iff. simpl.
      apply andb_True. split; [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff; simpl;
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - by intros (_ & e & -> & _)%Vm_box_iff.
    - by intros (o & s' & fm & -> & _)%Vm_sess_iff.
    - intros (xs & _ & H)%Vm_exp_iff. eapply (IH (ty_inst xs T1)); [|exact H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vm_allp_iff in H.
      eapply (IH (ty_inst (repeat (pvar 0) m) T1)); [|apply H, repeat_length].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vm_alls_iff in H.
      eapply (IH (sinst_ty (slist (repeat SEnd kk)) T1));
        [|apply H; [apply repeat_length|apply (proj1 (sinsts_repeat_end None kk))|apply cnt_sinsts_end]].
      rewrite tsize_sinst. simpl. lia.
    - by intros (Hv & _)%Vm_imp_iff.
    - intros (_ & _ & H)%Vm_and_iff. eapply (IH T1); [simpl; lia|exact H].
    - by intros ?%Vm_fresh_iff.
  Qed.

  Lemma Vm_mono n W W' Ψ T v : W ⊑ W' → Vm κ cm n W Ψ T v → Vm κ cm n W' Ψ T v.
  Proof.
    intros HW. revert W W' HW Ψ v. induction T as [T IH] using tsize_ind. intros W W' HW Ψ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by rewrite !Vm_unit_iff.
    - rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hc & H). exists e.
      split_and!; [done|by eapply lbx_le_mono|done|].
      intros W'' j Ψ0 Ψ' w F HW'' Hj Hd Hub Hp Hc' Hw.
      apply H; [by eapply wext_trans|done..].
    - rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Ψ1, Ψ2. split_and!; [done|done|done| |];
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v';
        (split; [done|]); [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_box_iff. intros (-> & e & -> & H). split; [done|]. exists e. split; [done|].
      intros W'' j F HW'' Hj Hub.
      apply H; [by eapply wext_trans|done..].
    - by rewrite !Vm_sess_iff.
    - rewrite !Vm_exp_iff. intros (xs & Hxs & H).
      exists xs. split; [done|]. eapply (IH (ty_inst xs T1)); [|done|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_allp_iff. intros H xs Hxs. eapply (IH (ty_inst xs T1)); [|done|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_alls_iff. intros H ss Hss Hsc Hsi. eapply (IH (sinst_ty (slist ss) T1)); [|done|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - rewrite !Vm_imp_iff. intros (Hv & Hlb & Hab & H). split_and!; [done|by eapply lbx_le_mono|done|].
      intros W'' Ψ0 HW'' HC Hp Hcc. apply H; [by eapply wext_trans|done..].
    - rewrite !Vm_and_iff. intros (Hlb & HC & H). split_and!; [by eapply lbx_le_mono|by eapply wholds_mono|].
      eapply (IH T1); [simpl; lia|done|done].
    - by rewrite !Vm_fresh_iff.
  Qed.

  (** The body of E in the form with a Kripke quantifier over all three
      clauses, by [Vm_mono]. *)
  Lemma Em_body_elim n X W Ψ T F d e W1 :
    plain T →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) X W Ψ T F d e → W ⊑ W1 →
    (irred e → Vm κ cm n W1 Ψ T e) ∧ (¬ irred e → ready _ W1(mproj Ψ ∣ F, e)) ∧
    MEsteps_r κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) X W1 Ψ T F d e.
  Proof.
    intros Hp H HW1. revert W1 HW1. apply MEbody_elim; [done| |exact H].
    intros W1 HW1. by apply Vm_mono.
  Qed.

  (** E equals the relation of the earlier definition, with a readiness
      clause and the step obligations without the order condition, all
      read in every W1 ⊒ W. *)
  Lemma Em_iff_ready n W Ψ T F d e :
    plain T →
    Em κ cm n W Ψ T F d e ↔
    ∀ W1, W ⊑ W1 →
      (irred e → Vm κ cm n W1 Ψ T e) ∧ (¬ irred e → ready _ W1(mproj Ψ ∣ F, e)) ∧
      MEsteps_r κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W1 Ψ T F d e.
  Proof.
    intros Hp. rewrite Em_iff. split; [intros H W1 HW1; exact (Em_body_elim _ _ _ _ _ _ _ _ _ Hp H HW1)|].
    by apply MEbody_intro.
  Qed.

  (** The body of P as its clauses in every W1 ⊒ W, by [Vm_mono]. *)
  Lemma Pm_body_elim n Vl Pl X W Ξ T q W1 :
    MPbody κ cm n Vl Pl (Vm κ cm n) X W Ξ T q → W ⊑ W1 →
    MPclauses κ cm n Vl Pl (Vm κ cm n) X W1 Ξ T q.
  Proof.
    intros H HW1. revert W1 HW1. apply MPbody_elim; [|exact H].
    intros W1 v HW1. by apply Vm_mono.
  Qed.

  Lemma Pm_clauses n W Ψ T p :
    olt ozero n → Pm κ cm n W Ψ T p → ∀ W1, W ⊑ W1 →
    MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 Ψ T p.
  Proof. intros H0 H W1 HW1. apply (Pm_body_elim _ _ _ _ W); [|done]. by apply Pm_iff. Qed.

  Lemma Vm_Em n W Ψ T F d v : Vm κ cm n W Ψ T v → Em κ cm n W Ψ T F d v.
  Proof.
    intros HV. pose proof (Vm_val _ _ _ _ _ HV) as Hv.
    assert (plain T) as Hp by (destruct T; try done; by apply Vm_fresh_iff in HV).
    apply Em_iff, MEbody_intro; [done|]. intros W1 HW1.
    split_and!.
    - intros _. by eapply Vm_mono.
    - intros Hirr. exfalso. by apply Hirr, val_irred.
    - split_and!; intros; exfalso; eauto using val_no_tstep.
  Qed.

  Lemma Em_mono n W W' Ψ T F d e : W ⊑ W' → Em κ cm n W Ψ T F d e → Em κ cm n W' Ψ T F d e.
  Proof.
    intros HW. destruct T as [| | | | | | | | | | |T0]; try (
      rewrite !Em_iff; intros H; apply MEbody_intro; [done|]; intros W1 HW1;
      eapply Em_body_elim; [done|exact H|by eapply wext_trans]).
    rewrite !Em_fresh_iff. intros H W1 ρ HW1 Hρ. apply H; [by eapply wext_trans|done].
  Qed.

  Lemma Vm_down n m W Ψ T v : ole m n → Vm κ cm n W Ψ T v → Vm κ cm m W Ψ T v.
  Proof.
    intros Hmn. revert W Ψ v. induction T as [T IH] using tsize_ind. intros W Ψ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m' T1|m' T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by rewrite !Vm_unit_iff.
    - rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hc & H). exists e.
      split_and!; [done|done|done|]. intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc' Hw.
      apply H; [done|exact (ole_trans _ _ _ Hj Hmn)|done..].
    - rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Ψ1, Ψ2. split_and!; [done|done|done| |];
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v';
        (split; [done|]); [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_box_iff. intros (-> & e & -> & H). split; [done|]. exists e. split; [done|].
      intros W' j F HW Hj Hub.
      apply H; [done|exact (ole_trans _ _ _ Hj Hmn)|done].
    - by rewrite !Vm_sess_iff.
    - rewrite !Vm_exp_iff. intros (xs & Hxs & H).
      exists xs. split; [done|]. eapply (IH (ty_inst xs T1)); [|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_allp_iff. intros H xs Hxs. eapply (IH (ty_inst xs T1)); [|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_alls_iff. intros H ss Hss Hsc Hsi. eapply (IH (sinst_ty (slist ss) T1)); [|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - rewrite !Vm_imp_iff. intros (Hv & Hlb & Hab & H). split_and!; [done|done|done|].
      intros W' Ψ0 HW HC Hp Hcc. eapply (IH T1); [simpl; lia|by apply H].
    - rewrite !Vm_and_iff. intros (Hlb & HC & H). split_and!; [done|done|].
      eapply (IH T1); [simpl; lia|done].
    - by rewrite !Vm_fresh_iff.
  Qed.

  Lemma mat_cost_V_down n m c W Ψ T v :
    ole m n → mat_cost_V n c (Vm κ cm) (Vm κ cm n) W Ψ T v → mat_cost_V m c (Vm κ cm) (Vm κ cm m) W Ψ T v.
  Proof.
    intros Hmn [H1 H2]. split; intros Hc; [eapply Vm_down; [exact Hmn|by apply H1]|].
    intros j Hj Hj'. apply H2; [done|exact (olt_trans_le _ _ _ Hj Hmn)|].
    destruct Hj' as [Hj2|Hj2]; [left; exact (ole_trans _ _ _ Hj2 Hmn)|by right].
  Qed.

  (** E at level n and future F is E at every level m ≤ n and every
      future F' ⊆ F. *)
  Lemma Em_weaken m : ∀ n W Ψ T F F' d e,
    ole m n → F' ⊆ F → Em κ cm n W Ψ T F d e → Em κ cm m W Ψ T F' d e.
  Proof.
    induction m as [m IHm] using oind. intros n W Ψ T F F' d e Hmn HF HE.
    revert W Ψ T F d e HE F' HF.
    refine (Em_ind κ cm n (λ W Ψ T F d e, ∀ F', F' ⊆ F → Em κ cm m W Ψ T F' d e) _).
    intros W Ψ T F d e H F' HF.
    destruct (plain_or_fresh T) as [HpT|(T0 & ->)].
    2: { apply Em_fresh_iff. intros W1 ρ HW1 Hρ. apply MEbody_fresh in H.
         destruct (H W1 ρ HW1 Hρ) as [_ HΦ]. by apply HΦ. }
    apply Em_iff, MEbody_intro; [done|]. intros W1 HW1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ HpT H HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (∀ c W Ψ T0 F0 F0' d0 e', F0' ⊆ F0 →
      mat_cost_E n c (Em κ cm) (λ W Ψ T F d e, Em κ cm n W Ψ T F d e ∧
                                     ∀ F', F' ⊆ F → Em κ cm m W Ψ T F' d e) W Ψ T0 F0 d0 e' →
      mat_cost_E m c (Em κ cm) (Em κ cm m) W Ψ T0 F0' d0 e') as Hac.
    { intros c W0 Ψ0 T0 F0 F0' d0 e' HF0 [A1 A2]. split.
      - intros Hc. by apply A1.
      - intros Hc j Hj. apply (IHm j (oadd_lt _ _ _ Hc Hj) j W0 Ψ0 T0 F0 F0' d0 e');
          [apply ole_refl|done|]. apply A2; [done|exact (ole_trans _ _ _ Hj Hmn)]. }
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - intros Hirr. eapply Vm_down; [exact Hmn|by apply Hs].
    - intros Hirr. eapply ready_t_future; [done|by apply Hr].
    - intros e' Hst. eapply Hac; [done|by apply H1].
    - intros e' Hst. destruct (H3 e' Hst) as [A1 A2]. split; [done|]. eapply Hac; [done|exact A2].
    - intros c e' Hst Hc. destruct (H2 c e' Hst Hc) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|]. eapply Hac; [done|exact HS].
    - intros v e' Hst. destruct (H4 v e' Hst) as (ΨM & Ψr & A1 & A2 & A4 & A5).
      exists ΨM, Ψr. split_and!; [done|done| |eapply Hac; [done|exact A5]].
      destruct A4 as (eb & -> & Hlb & Hc & A4). exists eb. split_and!; [done|done|done|].
      intros W' j Ψ0 Ψ' w F0 HW Hj Hd Hub Hp Hc'.
      destruct (A4 W' j Ψ0 Ψ' w F0 HW (ole_trans _ _ _ Hj Hmn) Hd Hub Hp Hc') as [B1 B2].
      split; [intros Hjm; apply B1; exact (olt_trans_le _ _ _ Hjm Hmn)|].
      intros Hb Hw. apply (B2 Hb Hw). done.
    - intros o w e' Hst.
      destruct (H5 o w e' Hst) as (S0 & x & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      exists S0, x, fm, m', U, S, ΨM, Ψr. split_and!; [done..| |eapply Hac; [done|exact A7]].
      eapply mat_cost_V_down; [exact Hmn|exact A6].
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A2' & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done|done|].
      intros j Ψin Hj Hd Hw.
      apply (IHm j (c_take_lt κ m j Hj) j W1 _ T F F'); [apply ole_refl|done|].
      apply A3; [exact (ole_trans _ _ _ Hj Hmn)|done|done].
    - intros o e' Hst. destruct (H7 o e' Hst) as (S0 & x & fm & A1 & A2 & A2' & A3).
      exists S0, x, fm. split_and!; [done|done|done|eapply Hac; [done|exact A3]].
    - intros o i e' Hst. destruct (H8 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|eapply Hac; [done|exact A3]].
    - intros o i e' Hst. destruct (H9 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|eapply Hac; [done|exact A3]].
    - intros os e' Hst.
      destruct (H10 os e' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|eapply Hac; [done|exact A6]].
  Qed.

  Lemma Em_down n m W Ψ T F d e : ole m n → Em κ cm n W Ψ T F d e → Em κ cm m W Ψ T F d e.
  Proof. intros Hmn. by apply Em_weaken. Qed.

  Lemma Em_future n W Ψ T F F' d e : F' ⊆ F → Em κ cm n W Ψ T F d e → Em κ cm n W Ψ T F' d e.
  Proof. intros HF. apply Em_weaken; [apply ole_refl|done]. Qed.

  (** ** The step clauses, read off the label *)

  Lemma Em_step n W W1 Ψ T F d e α e' :
    plain T → Em κ cm n W Ψ T F d e → W ⊑ W1 → tstep e α e' →
    MEobl_r κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W1 Ψ T F d α e'.
  Proof.
    intros Hp HE HW Hst. apply Em_iff in HE. destruct (Em_body_elim _ _ _ _ _ _ _ _ _ Hp HE HW) as (_ & _ & H).
    exact (proj1 (MEsteps_r_iff _ _ _ _ _ _ _ _ _ _ _ _ _) H α e' Hst).
  Qed.

  (** The step clauses at any type: at a И type they are read at a
      placement of the type, at any point. *)
  Lemma Em_step_desc n W W1 Ψ T F d e α e' :
    Em κ cm n W Ψ T F d e → W ⊑ W1 → tstep e α e' →
    ∃ T', fdesc T T' ∧ plain T' ∧
      MEobl_r κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W1 Ψ T' F d α e'.
  Proof.
    remember (fdepth T) as k eqn:Hk. revert W T Hk. induction k as [k IH] using lt_wf_ind.
    intros W T -> HE HW Hst. destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    - exists T. split_and!; [apply fdesc_refl|done|]. exact (Em_step _ _ _ _ _ _ _ _ _ _ Hp HE HW Hst).
    - pose proof (proj1 (Em_fresh_iff _ _ _ _ _ _ _ _ _) HE W1 (PAt (pvar 0)) HW I) as HE'.
      assert (fdepth (placed T0 (PAt (pvar 0))) < fdepth (TFresh T0)) as Hlt by (rewrite fdepth_placed_at; simpl; lia).
      destruct (IH _ Hlt W1 _ eq_refl HE' (wext_refl W1) Hst) as (T' & Hd & Hp & Hob).
      exists T'. split_and!; [|done|done]. eapply fdesc_trans; [|exact Hd]. by apply fdesc_place, fdesc_refl.
  Qed.

  Lemma Em_stop n W Ψ T F d e : plain T → Em κ cm n W Ψ T F d e → irred e → Vm κ cm n W Ψ T e.
  Proof. intros Hp HE. apply Em_iff in HE. by destruct (Em_body_elim _ _ _ _ _ _ _ _ _ Hp HE (wext_refl W)) as (? & _). Qed.

  (** A term at a И type is ready at its placement at any point. *)
  Lemma Em_ready n W Ψ T F d e :
    Em κ cm n W Ψ T F d e → ¬ irred e → ready _ W(mproj Ψ ∣ F, e).
  Proof.
    remember (fdepth T) as k eqn:Hk. revert T Hk. induction k as [k IH] using lt_wf_ind.
    intros T -> HE. destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    - apply Em_iff in HE. eapply Em_body_elim in HE; [|done|apply wext_refl]. by destruct HE as (_ & ? & _).
    - pose proof (proj1 (Em_fresh_iff _ _ _ _ _ _ _ _ _) HE W (PAt (pvar 0)) (wext_refl W) I) as HE'.
      refine (IH _ _ _ eq_refl HE'). rewrite fdepth_placed_at. simpl. lia.
  Qed.
End mclosure.
