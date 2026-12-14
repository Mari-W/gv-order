(** * Downward closure and monotonicity of R^κ (stage S3)

    For every cost table κ:

    - members of V are values ([Vrel_val]), and values in V are in E
      under any future ([Vrel_Erel]);
    - V, E and P are monotone in the world ([Vrel_mono], [Erel_mono],
      [Prel_mono]), E and P by the Kripke quantifier of every unfolding;
    - V, E and P are downward closed in the step index ([Vrel_down],
      [Erel_down], [Prel_down]), and E is antitone in the future
      ([Erel_future]). *)

From GV Require Export relation.Relation.

(** Induction on the size of a type. *)
Lemma tsize_ind (P : ty → Prop) :
  (∀ T, (∀ T', tsize T' < tsize T → P T') → P T) → ∀ T, P T.
Proof.
  intros Hind T. remember (tsize T) as k eqn:Hk. revert T Hk.
  induction k as [k IH] using lt_wf_ind. intros T ->. apply Hind.
  intros T' HT'. by apply (IH (tsize T')).
Qed.

Section closure.
  Context (κ : ctable).

  (** ** Values *)

  Lemma Vrel_val n W Θ T v : Vrel κ n W Θ T v → is_val v.
  Proof.
    revert W Θ v. induction T as [T IH] using tsize_ind. intros W Θ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by intros [_ ->]%Vrel_unit_iff.
    - by intros (e & -> & _)%Vrel_lolli_iff.
    - intros (v1 & v2 & Θ1 & Θ2 & -> & _ & _ & H1 & H2)%Vrel_prod_iff. simpl.
      apply andb_True. split; [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - intros [(v' & -> & H)|(v' & -> & H)]%Vrel_sum_iff; simpl;
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - by intros (_ & e & -> & _)%Vrel_box_iff.
    - by intros (o & s' & -> & _)%Vrel_sess_iff.
    - intros (xs & _ & H)%Vrel_exp_iff. eapply (IH (ty_inst xs T1)); [|exact H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vrel_allp_iff in H.
      eapply (IH (ty_inst (repeat (pvar 0) m) T1)); [|apply H, repeat_length].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vrel_alls_iff in H.
      eapply (IH (sinst_ty (slist (repeat SEnd kk)) T1));
        [|apply H; [apply repeat_length|apply (proj1 (sinsts_repeat_end None kk))]].
      rewrite tsize_sinst. simpl. lia.
    - by intros (Hv & _)%Vrel_imp_iff.
    - intros (_ & _ & H)%Vrel_and_iff. eapply (IH T1); [simpl; lia|exact H].
    - by intros ?%Vrel_fresh_iff.
  Qed.

  (** ** Monotone in the world *)

  Lemma Vrel_mono n W W' Θ T v : W ⊑ W' → Vrel κ n W Θ T v → Vrel κ n W' Θ T v.
  Proof.
    intros HW. revert W W' HW Θ v. induction T as [T IH] using tsize_ind. intros W W' HW Θ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by rewrite !Vrel_unit_iff.
    - rewrite !Vrel_lolli_iff. intros (e & -> & Hlb & H). exists e.
      split_and!; [done|by eapply lbx_le_mono|]. intros W'' j Θ' w F HW'' Hj Hd Hub Hw.
      apply H; [by eapply wext_trans|done..].
    - rewrite !Vrel_prod_iff. intros (v1 & v2 & Θ1 & Θ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Θ1, Θ2. split_and!; [done|done|done| |];
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vrel_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v';
        (split; [done|]); [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vrel_box_iff. intros (-> & e & -> & H). split; [done|]. exists e. split; [done|].
      intros W'' j F HW'' Hj Hub. apply H; [by eapply wext_trans|done..].
    - by rewrite !Vrel_sess_iff.
    - rewrite !Vrel_exp_iff. intros (xs & Hxs & H).
      exists xs. split; [done|]. eapply (IH (ty_inst xs T1)); [|done|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vrel_allp_iff. intros H xs Hxs. eapply (IH (ty_inst xs T1)); [|done|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vrel_alls_iff. intros H ss Hss Hsc. eapply (IH (sinst_ty (slist ss) T1)); [|done|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - rewrite !Vrel_imp_iff. intros (Hv & Hlb & H). split_and!; [done|by eapply lbx_le_mono|].
      intros W'' HW'' HC. apply H; [by eapply wext_trans|done].
    - rewrite !Vrel_and_iff. intros (Hlb & HC & H). split_and!; [by eapply lbx_le_mono|by eapply wholds_mono|].
      eapply (IH T1); [simpl; lia|done|done].
    - by rewrite !Vrel_fresh_iff.
  Qed.

  (** The body of E in the form with a Kripke quantifier over all three
      clauses, by [Vrel_mono]. *)
  Lemma Erel_body_elim n X W Θ T F e W1 :
    plain T →
    Ebody κ n (Vrel κ) (Erel κ) (Vrel κ n) X W Θ T F e → W ⊑ W1 →
    (irred e → Vrel κ n W1 Θ T e) ∧ (¬ irred e → ready _ W1(Θ ∣ F, e)) ∧
    Esteps_r κ n (Vrel κ) (Erel κ) (Vrel κ n) X W1 Θ T F e.
  Proof.
    intros Hp H HW1. revert W1 HW1. apply Ebody_elim; [done| |exact H].
    intros W1 HW1. by apply Vrel_mono.
  Qed.

  (** E equals the relation of the earlier definition, with a readiness
      clause and the step obligations without the order condition. *)
  Lemma Erel_iff_ready n W Θ T F e :
    plain T →
    Erel κ n W Θ T F e ↔
    ∀ W1, W ⊑ W1 →
      (irred e → Vrel κ n W1 Θ T e) ∧ (¬ irred e → ready _ W1(Θ ∣ F, e)) ∧
      Esteps_r κ n (Vrel κ) (Erel κ) (Vrel κ n) (Erel κ n) W1 Θ T F e.
  Proof.
    intros Hp. rewrite Erel_iff. split; [intros H W1 HW1; exact (Erel_body_elim _ _ _ _ _ _ _ _ Hp H HW1)|].
    by apply Ebody_intro.
  Qed.

  (** The body of P as its clauses in every W1 ⊒ W, by [Vrel_mono]. *)
  Lemma Prel_body_elim n Vl Pl X W Σ T p W1 :
    Pbody κ n Vl Pl (Vrel κ n) X W Σ T p → W ⊑ W1 →
    Pclauses κ n Vl Pl (Vrel κ n) X W1 Σ T p.
  Proof.
    intros H HW1. revert W1 HW1. apply Pbody_elim; [|exact H].
    intros W1 v HW1. by apply Vrel_mono.
  Qed.

  Lemma Prel_clauses n W Σ T p :
    olt ozero n → Prel κ n W Σ T p → ∀ W1, W ⊑ W1 →
    Pclauses κ n (Vrel κ) (Prel κ) (Vrel κ n) (Prel κ n) W1 Σ T p.
  Proof. intros H0 H W1 HW1. apply (Prel_body_elim _ _ _ _ W); [|done]. by apply Prel_iff. Qed.

  Lemma Vrel_Erel n W Θ T F v : Vrel κ n W Θ T v → Erel κ n W Θ T F v.
  Proof.
    intros HV. pose proof (Vrel_val _ _ _ _ _ HV) as Hv.
    assert (plain T) as Hp by (destruct T; try done; by apply Vrel_fresh_iff in HV).
    apply Erel_iff, Ebody_intro; [done|]. intros W1 HW1.
    split_and!.
    - intros _. by eapply Vrel_mono.
    - intros Hirr. exfalso. by apply Hirr, val_irred.
    - split_and!; intros; exfalso; eauto using val_no_tstep.
  Qed.

  Lemma Erel_mono n W W' Θ T F e : W ⊑ W' → Erel κ n W Θ T F e → Erel κ n W' Θ T F e.
  Proof.
    intros HW. destruct T as [| | | | | | | | | | |T0]; try (
      rewrite !Erel_iff; intros H; apply Ebody_intro; [done|]; intros W1 HW1;
      eapply Erel_body_elim; [done|exact H|by eapply wext_trans]).
    rewrite !Erel_fresh_iff. intros H W1 ρ HW1 Hρ. apply H; [by eapply wext_trans|done].
  Qed.

  Lemma Prel_mono n W W' Σ T p : W ⊑ W' → Prel κ n W Σ T p → Prel κ n W' Σ T p.
  Proof.
    intros HW. rewrite !Prel_iff.
    intros H H0. apply Pbody_intro. intros W1 HW1. apply (Prel_body_elim _ _ _ _ _ _ _ _ _ (H H0)). by eapply wext_trans.
  Qed.

  (** ** Downward closed in the step index *)

  Lemma Vrel_down n m W Θ T v : ole m n → Vrel κ n W Θ T v → Vrel κ m W Θ T v.
  Proof.
    intros Hmn. revert W Θ v. induction T as [T IH] using tsize_ind. intros W Θ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m' T1|m' T1|kk T1|lb C T1 ac|lb C T1|T1].
    - by rewrite !Vrel_unit_iff.
    - rewrite !Vrel_lolli_iff. intros (e & -> & Hlb & H). exists e.
      split_and!; [done|done|]. intros W' j Θ' w F HW Hj Hd Hub Hw.
      apply H; [done|exact (ole_trans _ _ _ Hj Hmn)|done..].
    - rewrite !Vrel_prod_iff. intros (v1 & v2 & Θ1 & Θ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Θ1, Θ2. split_and!; [done|done|done| |];
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vrel_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v';
        (split; [done|]); [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vrel_box_iff. intros (-> & e & -> & H). split; [done|]. exists e. split; [done|].
      intros W' j F HW Hj Hub.
      apply H; [done|exact (ole_trans _ _ _ Hj Hmn)|done].
    - by rewrite !Vrel_sess_iff.
    - rewrite !Vrel_exp_iff. intros (xs & Hxs & H).
      exists xs. split; [done|]. eapply (IH (ty_inst xs T1)); [|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vrel_allp_iff. intros H xs Hxs. eapply (IH (ty_inst xs T1)); [|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vrel_alls_iff. intros H ss Hss Hsc. eapply (IH (sinst_ty (slist ss) T1)); [|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - rewrite !Vrel_imp_iff. intros (Hv & Hlb & H). split_and!; [done|done|].
      intros W' HW HC. eapply (IH T1); [simpl; lia|by apply H].
    - rewrite !Vrel_and_iff. intros (Hlb & HC & H). split_and!; [done|done|].
      eapply (IH T1); [simpl; lia|done].
    - by rewrite !Vrel_fresh_iff.
  Qed.

  Lemma at_cost_V_down n m c W Θ T v :
    ole m n → at_cost_V n c (Vrel κ) (Vrel κ n) W Θ T v → at_cost_V m c (Vrel κ) (Vrel κ m) W Θ T v.
  Proof.
    intros Hmn [H1 H2]. split; intros Hc; [eapply Vrel_down; [exact Hmn|by apply H1]|].
    intros j Hj Hj'. apply H2; [done|exact (olt_trans_le _ _ _ Hj Hmn)|].
    destruct Hj' as [Hj2|Hj2]; [left; exact (ole_trans _ _ _ Hj2 Hmn)|by right].
  Qed.

  (** E at level n and future F is E at every level m ≤ n and every
      future F' ⊆ F. *)
  Lemma Erel_weaken m : ∀ n W Θ T F F' e,
    ole m n → F' ⊆ F → Erel κ n W Θ T F e → Erel κ m W Θ T F' e.
  Proof.
    induction m as [m IHm] using oind. intros n W Θ T F F' e Hmn HF HE.
    revert W Θ T F e HE F' HF.
    refine (Erel_ind κ n (λ W Θ T F e, ∀ F', F' ⊆ F → Erel κ m W Θ T F' e) _).
    intros W Θ T F e H F' HF.
    destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    2: { apply Erel_fresh_iff. intros W1 ρ HW1 Hρ. apply Ebody_fresh in H.
         destruct (H W1 ρ HW1 Hρ) as [_ HΦ]. by apply HΦ. }
    apply Erel_iff, Ebody_intro; [done|]. intros W1 HW1.
    destruct (Erel_body_elim _ _ _ _ _ _ _ _ Hp H HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    (* the continuation after a step of cost c *)
    assert (∀ c W Θ T0 F0 F0' e', F0' ⊆ F0 →
      at_cost_E n c (Erel κ) (λ W Θ T F e, Erel κ n W Θ T F e ∧
                                     ∀ F', F' ⊆ F → Erel κ m W Θ T F' e) W Θ T0 F0 e' →
      at_cost_E m c (Erel κ) (Erel κ m) W Θ T0 F0' e') as Hac.
    { intros c W0 Θ0 T0 F0 F0' e' HF0 [A1 A2]. split.
      - intros Hc. by apply A1.
      - intros Hc j Hj. apply (IHm j (oadd_lt _ _ _ Hc Hj) j W0 Θ0 T0 F0 F0' e');
          [apply ole_refl|done|]. apply A2; [done|exact (ole_trans _ _ _ Hj Hmn)]. }
    split; [|split; [|unfold Esteps_r; split_and!]].
    - intros Hirr. eapply Vrel_down; [exact Hmn|by apply Hs].
    - intros Hirr. eapply ready_t_future; [done|by apply Hr].
    - intros e' Hst. eapply Hac; [done|by apply H1].
    - intros e' Hst. eapply Hac; [done|by apply H3].
    - intros c e' Hst Hc. destruct (H2 c e' Hst Hc) as (S & π & Wn & HWn & HS).
      exists S, π, Wn. split; [done|]. eapply Hac; [done|exact HS].
    - intros v e' Hst. destruct (H4 v e' Hst) as (ΘM & Θr & A1 & A2 & A4 & A5).
      exists ΘM, Θr. split_and!; [done|done| |eapply Hac; [done|exact A5]].
      destruct A4 as (eb & -> & Hlb & A4). exists eb. split_and!; [done|done|].
      intros W' j Θ' w F0 HW Hj Hd Hub.
      destruct (A4 W' j Θ' w F0 HW (ole_trans _ _ _ Hj Hmn) Hd Hub) as [B1 B2].
      split; [intros Hjm; apply B1; exact (olt_trans_le _ _ _ Hjm Hmn)|].
      intros Hb Hw. apply (B2 Hb Hw). done.
    - intros o w e' Hst.
      destruct (H5 o w e' Hst) as (S0 & x & m' & U & S & ΘM & Θr & A1 & A2 & A3 & A4 & A6 & A7).
      exists S0, x, m', U, S, ΘM, Θr. split_and!; [done..| |eapply Hac; [done|exact A7]].
      eapply at_cost_V_down; [exact Hmn|exact A6].
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & m' & U & S & A1 & A2 & A3).
      exists S0, x, m', U, S. split_and!; [done|done|].
      intros j Θin Hj Hd Hw.
      apply (IHm j (c_take_lt κ m j Hj) j W1 _ T F F'); [apply ole_refl|done|].
      apply A3; [exact (ole_trans _ _ _ Hj Hmn)|done|done].
    - intros o e' Hst. destruct (H7 o e' Hst) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split_and!; [done|done|eapply Hac; [done|exact A3]].
    - intros o i e' Hst. destruct (H8 o i e' Hst) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|eapply Hac; [done|exact A3]].
    - intros o i e' Hst. destruct (H9 o i e' Hst) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|eapply Hac; [done|exact A3]].
    - intros os e' Hst. destruct (H10 os e' Hst) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split_and!; [done..|eapply Hac; [done|exact A6]].
  Qed.

  Lemma Erel_down n m W Θ T F e : ole m n → Erel κ n W Θ T F e → Erel κ m W Θ T F e.
  Proof. intros Hmn. by apply Erel_weaken. Qed.

  Lemma Erel_future n W Θ T F F' e : F' ⊆ F → Erel κ n W Θ T F e → Erel κ n W Θ T F' e.
  Proof. intros HF. apply Erel_weaken; [apply ole_refl|done]. Qed.

  Lemma Prel_down m : ∀ n W Σ T p, ole m n → Prel κ n W Σ T p → Prel κ m W Σ T p.
  Proof.
    induction m as [m IHm] using oind. intros n W Σ T p Hmn HP.
    apply Prel_iff. intros Hm0. assert (olt ozero n) as Hn0 by exact (olt_trans_le _ _ _ Hm0 Hmn).
    revert W Σ T p HP.
    refine (Prel_ind κ n (λ W Σ T p, Pbody κ m (Vrel κ) (Prel κ) (Vrel κ m) (Prel κ m) W Σ T p) Hn0 _).
    intros W Σ T p H. apply Pbody_intro. intros W1 HW1.
    destruct (Prel_body_elim _ _ _ _ _ _ _ _ _ H HW1) as (Hs & Hr & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    assert (∀ c W Σ T0 p', at_cost_P n c (Prel κ)
        (λ W Σ T p, Prel κ n W Σ T p ∧ Pbody κ m (Vrel κ) (Prel κ) (Vrel κ m) (Prel κ m) W Σ T p)
        W Σ T0 p' →
      at_cost_P m c (Prel κ) (Prel κ m) W Σ T0 p') as Hac.
    { intros c W0 Σ0 T0 p' [A1 A2]. split.
      - intros Hc. apply Prel_iff. intros _. by apply A1.
      - intros Hc j Hj. apply (IHm j (oadd_lt _ _ _ Hc Hj) j); [apply ole_refl|].
        apply A2; [done|exact (ole_trans _ _ _ Hj Hmn)]. }
    split; [|split; [|unfold Psteps; split_and!]].
    - intros Hirr. destruct (Hs Hirr) as (v & E & -> & Hv & HE). exists v, E.
      split_and!; [done| |done]. eapply Vrel_down; [exact Hmn|exact Hv].
    - done.
    - intros q ev q' Hq Hst Hτ Hd. destruct (H1 q ev q' Hq Hst Hτ Hd) as (Wn & HWn & Hqn). exists Wn. split; [done|]. apply Hac. exact Hqn.
    - intros q i o w q' Hq Hst.
      destruct (H2 q i o w q' Hq Hst)
        as (S0 & x & m' & U & S & Σv & Σr & Θe & Σe & A1 & A2 & A3 & A4 & A5 & A7 & A8 & A9).
      exists S0, x, m', U, S, Σv, Σr, Θe, Σe. split_and!; [done..| |by apply Hac].
      eapply at_cost_V_down; [exact Hmn|exact A8].
    - intros q i o w q' Hq Hst. destruct (H3 q i o w q' Hq Hst) as (S0 & x & m' & U & S & A1 & A2 & A3).
      exists S0, x, m', U, S. split_and!; [done|done|].
      intros j Θ2 K Hj Hd Hok Hw. apply (A3 _ Θ2 K); [exact (ole_trans _ _ _ Hj Hmn)|done..].
    - intros q i o q' Hq Hst. destruct (H4 q i o q' Hq Hst) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hst. destruct (H5 q i o b q' Hq Hst) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hst. destruct (H6 q i o b q' Hq Hst) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i os q' Hq Hst.
      destruct (H7 q i os q' Hq Hst) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split_and!; [done..|by apply Hac].
  Qed.

  (** ** The step clauses, read off the label *)

  Lemma Erel_step n W W1 Θ T F e α e' :
    plain T → Erel κ n W Θ T F e → W ⊑ W1 → tstep e α e' →
    Eobl_r κ n (Vrel κ) (Erel κ) (Vrel κ n) (Erel κ n) W1 Θ T F α e'.
  Proof.
    intros Hp HE HW Hst. apply Erel_iff in HE. destruct (Erel_body_elim _ _ _ _ _ _ _ _ Hp HE HW) as (_ & _ & H).
    exact (proj1 (Esteps_r_iff _ _ _ _ _ _ _ _ _ _ _) H α e' Hst).
  Qed.

  (** The step clauses at any type: at a И type they are read at a
      placement of the type, at any point. *)
  Lemma Erel_step_desc n W W1 Θ T F e α e' :
    Erel κ n W Θ T F e → W ⊑ W1 → tstep e α e' →
    ∃ T', fdesc T T' ∧ plain T' ∧
      Eobl_r κ n (Vrel κ) (Erel κ) (Vrel κ n) (Erel κ n) W1 Θ T' F α e'.
  Proof.
    remember (fdepth T) as k eqn:Hk. revert W T Hk. induction k as [k IH] using lt_wf_ind.
    intros W T -> HE HW Hst. destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    - exists T. split_and!; [apply fdesc_refl|done|]. exact (Erel_step _ _ _ _ _ _ _ _ _ Hp HE HW Hst).
    - pose proof (proj1 (Erel_fresh_iff _ _ _ _ _ _ _) HE W1 (PAt (pvar 0)) HW I) as HE'.
      assert (fdepth (placed T0 (PAt (pvar 0))) < fdepth (TFresh T0)) as Hlt by (rewrite fdepth_placed_at; simpl; lia).
      destruct (IH _ Hlt W1 _ eq_refl HE' (wext_refl W1) Hst) as (T' & Hd & Hp & Hob).
      exists T'. split_and!; [|done|done]. eapply fdesc_trans; [|exact Hd]. by apply fdesc_place, fdesc_refl.
  Qed.

  (** The thunk of O-Spawn is read at the level of the parent, inside
      the fixpoint when β is free. A value at 1 ⊸^ub_lb 1 is a value at
      1 ⊸^⊤_⊥ 1, which O-Spawn reads (entry 12): its body is read at the
      empty future, above every upper point, and ⊥ claims no bound. *)
  Lemma Vrel_thunk n W Θ ub lb v :
    Vrel κ n W Θ (TLolli ub lb None TUnit TUnit None) v →
    Varr κ n (Vrel κ) (Erel κ) (λ _ _ Θ' w, Θ' = ∅ ∧ w = EUnit)
      (λ _ W' Θ' F e, Erel κ n W' Θ' TUnit F e) TUnit TUnit UTop LBot W Θ v.
  Proof.
    rewrite Vrel_lolli_iff. intros (e & -> & _ & H). exists e. split_and!; [done|done|].
    intros W' j Θ' w F HW Hj Hd Hub. simpl in Hub. subst F. split.
    - intros Hjn Hw. apply H; [done|done|done|apply ub_ltu_empty|exact Hw].
    - intros Hb [-> ->]. apply (H W' n); [done|rewrite Hb; apply ole_refl|done|apply ub_ltu_empty
        |by apply Vrel_unit_iff].
  Qed.

End closure.
