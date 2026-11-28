(** * Closure of P at every mode (P_LF stage 1)

    The lemmas of relation/Closure.v for P[κ,cm]: monotone in the world
    ([Pm_mono]) and downward closed in the index ([Pm_down]). Q-Send
    names the payload environment Ψout, which holds exactly the ends of
    the payload ([mq_send_exact]). At mode None the lemmas are those of
    [Prel] through [Pm_none_rel]. *)

From GV Require Export relation.MClosure.

Section mpclosure.
  Context (κ : ctable) (cm : option fuel).

  Lemma Pm_mono n W W' Ψ T p : W ⊑ W' → Pm κ cm n W Ψ T p → Pm κ cm n W' Ψ T p.
  Proof.
    intros HW. rewrite !Pm_iff.
    intros H H0 W1 HW1. apply H; [done|]. by eapply wext_trans.
  Qed.

  Lemma Pm_down m : ∀ n W Ψ T p, ole m n → Pm κ cm n W Ψ T p → Pm κ cm m W Ψ T p.
  Proof.
    induction m as [m IHm] using oind. intros n W Ψ T p Hmn HP.
    apply Pm_iff. intros Hm0. assert (olt ozero n) as Hn0 by exact (olt_trans_le _ _ _ Hm0 Hmn).
    revert W Ψ T p HP.
    refine (Pm_ind κ cm n (λ W Ψ T p, MPbody κ cm m (Vm κ cm) (Pm κ cm) (Vm κ cm m) (Pm κ cm m) W Ψ T p)
      Hn0 _).
    intros W Ψ T p H. intros W1 HW1.
    destruct (H W1 HW1) as (Hs & Hr & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    assert (∀ c W Ψ T0 p', mat_cost_P n c (Pm κ cm)
        (λ W Ψ T p, Pm κ cm n W Ψ T p ∧ MPbody κ cm m (Vm κ cm) (Pm κ cm) (Vm κ cm m) (Pm κ cm m) W Ψ T p)
        W Ψ T0 p' →
      mat_cost_P m c (Pm κ cm) (Pm κ cm m) W Ψ T0 p') as Hac.
    { intros c W0 Ψ0 T0 p' [A1 A2]. split.
      - intros Hc. apply Pm_iff. intros _. by apply A1.
      - intros Hc j Hj. apply (IHm j (oadd_lt _ _ _ Hc Hj) j); [apply ole_refl|].
        apply A2; [done|exact (ole_trans _ _ _ Hj Hmn)]. }
    split; [|split; [|unfold MPsteps; split_and!]].
    - intros Hirr. destruct (Hs Hirr) as (v & E & -> & Hv & HE). exists v, E.
      split_and!; [done| |done]. eapply Vm_down; [exact Hmn|exact Hv].
    - done.
    - intros q ev q' Hq Hst Hτ Hd. destruct (H1 q ev q' Hq Hst Hτ Hd) as (Wn & Ψn & HWn & Hc & Hqn).
      exists Wn, Ψn. split_and!; [done|done|]. apply Hac. exact Hqn.
    - intros q i o w q' Hq Hst.
      destruct (H2 q i o w q' Hq Hst)
        as (S0 & x & fm & m' & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      exists S0, x, fm, m', U, S, Ψv, Ψr, Θe, Σe, Ψout, Ψe. split_and!; [done..| |by apply Hac].
      eapply mat_cost_V_down; [exact Hmn|exact A10].
    - intros q i o w q' Hq Hst. destruct (H3 q i o w q' Hq Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done|].
      intros j Ψin Hj Hd Hok Hwf Hw. apply A3; [exact (ole_trans _ _ _ Hj Hmn)|done..].
    - intros q i o q' Hq Hst. destruct (H4 q i o q' Hq Hst) as (S0 & x & fm & A1 & A2 & A3).
      exists S0, x, fm. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hst. destruct (H5 q i o b q' Hq Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hst. destruct (H6 q i o b q' Hq Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i os q' Hq Hst.
      destruct (H7 q i os q' Hq Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|by apply Hac].
  Qed.

  Lemma mat_cost_P_down n m c W Ψ T p :
    ole m n → mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ψ T p → mat_cost_P m c (Pm κ cm) (Pm κ cm m) W Ψ T p.
  Proof.
    intros Hmn [H1 H2]. split; intros Hc; [eapply Pm_down; [exact Hmn|by apply H1]|].
    intros j Hj. apply H2; [done|exact (ole_trans _ _ _ Hj Hmn)].
  Qed.

  (** The payload environment of Q-Send holds exactly the ends of the
      payload, at a positive level. *)
  Lemma Vm_tfree_nil n W Ψ T v : tfree T → Vm κ cm n W Ψ T v → Ψ = ∅.
  Proof.
    intros Hp. revert Ψ v. induction Hp as [|m k C ub c U|U V HU IHU HV IHV|U V HU IHU HV IHV];
      intros Ψ v.
    - by intros [-> _]%Vm_unit_iff.
    - by intros [-> _]%Vm_box_iff.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & -> & H1 & H2)%Vm_prod_iff.
      rewrite (IHU _ _ H1), (IHV _ _ H2). by rewrite (left_id_L ∅ (∪)).
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff; eauto.
  Qed.

  Lemma mat_cost_V_exact n c W Ψ T v :
    olt ozero n → mat_cost_V n c (Vm κ cm) (Vm κ cm n) W Ψ T v → dom Ψ = fends v.
  Proof.
    intros Hn [H1 H2]. destruct (decide (c = 0)) as [->|Hc].
    - by eapply Vm_exact, H1.
    - eapply Vm_exact. apply (H2 Hc ozero Hn). by right.
  Qed.
End mpclosure.


(** ** Views

    [mle Ψ Ψ'] reads Ψ' as the views of Ψ: the same protocols and points,
    every counter and every tickets at least those of Ψ. P at a type
    without ends is closed upward in the views ([Pm_cle]): every clause
    reads a counter or tickets of the interface monotonically. *)

Definition eleq (en en' : mentry) : Prop := en.1 = en'.1 ∧ fle en.2.1 en'.2.1 ∧ fle en.2.2 en'.2.2.
Definition mle (Ψ Ψ' : menv) : Prop := ∀ o, option_Forall2 eleq (Ψ !! o) (Ψ' !! o).

(** Whether an event is a mixed link, decided. *)
Lemma mlinked_dec C Ψ ev : {o | mlinked C Ψ ev o} + (∀ o, ¬ mlinked C Ψ ev o).
Proof.
  destruct ev as [i α k|i j σ|i σ]; try (right; intros o (? & ? & ? & _); discriminate).
  destruct k as [| |c o]; try (right; intros o' (? & ? & ? & _); discriminate).
  destruct (decide (α = LSess (SLink ({[c]} ∪ {[o]})) ∧ ech c ∈ C ∧ o ∈ dom Ψ)) as [(-> & H1 & H2)|Hn].
  - left. exists o, i, c. done.
  - right. intros o' (i' & c' & E & H1 & H2). injection E. intros; subst. apply Hn. done.
Qed.

Section mle.
  Implicit Types (Ψ : menv).

  Lemma eleq_refl en : eleq en en.
  Proof. split_and!; [done|apply fle_refl|apply fle_refl]. Qed.

  Lemma eleq_trans a b c : eleq a b → eleq b c → eleq a c.
  Proof. intros (A1&A2&A3) (B1&B2&B3). split_and!; [congruence|by eapply fle_trans|by eapply fle_trans]. Qed.

  Lemma mle_refl Ψ : mle Ψ Ψ.
  Proof. intros o. destruct (Ψ !! o); constructor. apply eleq_refl. Qed.

  Lemma mle_trans Ψ1 Ψ2 Ψ3 : mle Ψ1 Ψ2 → mle Ψ2 Ψ3 → mle Ψ1 Ψ3.
  Proof.
    intros H1 H2 o. specialize (H1 o). specialize (H2 o).
    destruct (Ψ1 !! o), (Ψ2 !! o), (Ψ3 !! o); inversion H1; inversion H2; constructor.
    by eapply eleq_trans.
  Qed.

  Lemma mle_lookup Ψ Ψ' o en : mle Ψ Ψ' → Ψ !! o = Some en → ∃ en', Ψ' !! o = Some en' ∧ eleq en en'.
  Proof. intros H Ho. specialize (H o). rewrite Ho in H. inversion H. eauto. Qed.

  Lemma mle_lookup_r Ψ Ψ' o en' : mle Ψ Ψ' → Ψ' !! o = Some en' → ∃ en, Ψ !! o = Some en ∧ eleq en en'.
  Proof. intros H Ho. specialize (H o). rewrite Ho in H. inversion H. eauto. Qed.

  Lemma mle_mproj Ψ Ψ' : mle Ψ Ψ' → mproj Ψ = mproj Ψ'.
  Proof.
    intros H. apply map_eq. intros o. rewrite !lookup_mproj. specialize (H o).
    inversion H as [a b (Hab & _ & _)|]; simpl; [by rewrite Hab|done].
  Qed.

  Lemma mpen_mle Ψ Ψ' : mle Ψ Ψ' → mpen Ψ = mpen Ψ'.
  Proof.
    intros H. apply map_eq. intros o. unfold mpen. rewrite !lookup_fmap. specialize (H o).
    inversion H as [a b (Hab & _ & _)|]; simpl; [by rewrite Hab|done].
  Qed.

  Lemma mle_dom Ψ Ψ' : mle Ψ Ψ' → dom Ψ = dom Ψ'.
  Proof. intros H. by rewrite <-dom_mproj, (mle_mproj _ _ H), dom_mproj. Qed.

  Lemma mle_insert Ψ Ψ' o en en' : mle Ψ Ψ' → eleq en en' → mle (<[o := en]> Ψ) (<[o := en']> Ψ').
  Proof.
    intros H He o'. destruct (decide (o = o')) as [->|Hne].
    - rewrite !lookup_insert_eq. by constructor.
    - rewrite !lookup_insert_ne by done. apply H.
  Qed.

  Lemma mle_delete Ψ Ψ' o : mle Ψ Ψ' → mle (delete o Ψ) (delete o Ψ').
  Proof.
    intros H o'. destruct (decide (o = o')) as [->|Hne].
    - rewrite !lookup_delete_eq. constructor.
    - rewrite !lookup_delete_ne by done. apply H.
  Qed.

  Lemma mle_union Ψ1 Ψ1' Ψ2 Ψ2' : mle Ψ1 Ψ1' → mle Ψ2 Ψ2' → mle (Ψ1 ∪ Ψ2) (Ψ1' ∪ Ψ2').
  Proof.
    intros H1 H2 o. rewrite !lookup_union. specialize (H1 o). specialize (H2 o).
    destruct (Ψ1 !! o), (Ψ1' !! o), (Ψ2 !! o), (Ψ2' !! o); inversion H1; inversion H2; simpl;
      constructor; done.
  Qed.

  Lemma mle_filter (P : cend * mentry → Prop) `{∀ x, Decision (P x)} Ψ Ψ' :
    (∀ o en en', eleq en en' → P (o, en) ↔ P (o, en')) →
    mle Ψ Ψ' → mle (filter P Ψ) (filter P Ψ').
  Proof.
    intros HP Hm o. rewrite !map_lookup_filter. specialize (Hm o).
    destruct (Ψ !! o) as [a|], (Ψ' !! o) as [b|]; inversion Hm as [? ? Hab|]; simpl; [|constructor].
    destruct (decide (P (o, a))) as [Ha|Ha].
    - rewrite option_guard_True by done. rewrite option_guard_True by (by apply (HP o a b)).
      by constructor.
    - rewrite option_guard_False by done. rewrite option_guard_False by (by rewrite <-(HP o a b)).
      constructor.
  Qed.

  Lemma mle_split Ψ Ψ' Ψ1 Ψ2 : mle Ψ Ψ' → Ψ = Ψ1 ∪ Ψ2 → Ψ1 ##ₘ Ψ2 →
    ∃ Ψ1' Ψ2', Ψ' = Ψ1' ∪ Ψ2' ∧ Ψ1' ##ₘ Ψ2' ∧ mle Ψ1 Ψ1' ∧ mle Ψ2 Ψ2'.
  Proof.
    intros H -> Hd.
    exists (filter (λ kv : cend * mentry, kv.1 ∈ dom Ψ1) Ψ'), (filter (λ kv : cend * mentry, kv.1 ∉ dom Ψ1) Ψ').
    split; [symmetry; apply map_filter_union_complement|].
    split; [apply map_disjoint_filter_complement|].
    split; intros o; rewrite map_lookup_filter; specialize (H o); rewrite lookup_union in H.
    - destruct (Ψ1 !! o) as [a|] eqn:E1.
      + assert (Ψ2 !! o = None) as E2 by (by eapply map_disjoint_Some_l).
        rewrite E2 in H. simpl in H. destruct (Ψ' !! o) as [b|]; inversion H. simpl.
        rewrite option_guard_True by (by eapply elem_of_dom_2). by constructor.
      + destruct (Ψ' !! o); simpl; [|constructor].
        rewrite option_guard_False by (by apply not_elem_of_dom). constructor.
    - destruct (Ψ1 !! o) as [a|] eqn:E1.
      + assert (Ψ2 !! o = None) as E2 by (by eapply map_disjoint_Some_l).
        rewrite E2. destruct (Ψ' !! o); simpl; [|constructor].
        rewrite option_guard_False by (intros Hn; apply Hn; by eapply elem_of_dom_2). constructor.
      + simpl in H. destruct (Ψ2 !! o) eqn:E2, (Ψ' !! o); inversion H; simpl; [|constructor].
        rewrite option_guard_True by (by apply not_elem_of_dom). by constructor.
  Qed.

  Lemma mle_mrecv_env Ψ Ψ' Ψin : mle Ψ Ψ' → mle (mrecv_env Ψ Ψin) (mrecv_env Ψ' Ψin).
  Proof.
    intros H. unfold mrecv_env. rewrite <-(mle_dom _ _ H).
    apply mle_union; [apply mle_filter; [by intros|done]|apply mle_refl].
  Qed.

  Lemma mle_empty Ψ : mle ∅ Ψ → Ψ = ∅.
  Proof.
    intros H. apply map_eq. intros o. specialize (H o). rewrite lookup_empty in H |- *.
    destruct (Ψ !! o); by inversion H.
  Qed.

  Local Lemma mctr_back Ψ Ψ' o p' : mle Ψ Ψ' → mctr Ψ' !! o = Some p' →
    ∃ p, mctr Ψ !! o = Some p ∧ fle p.1 p'.1 ∧ fle p.2 p'.2.
  Proof.
    intros H Ho. unfold mctr in Ho. rewrite lookup_fmap in Ho.
    destruct (Ψ' !! o) as [en'|] eqn:E; [|done]. simpl in Ho. injection Ho as <-.
    destruct (mle_lookup_r _ _ _ _ H E) as (en & E0 & _ & A2 & A3).
    exists en.2. unfold mctr. rewrite lookup_fmap, E0. done.
  Qed.

  Lemma lok_mle N Ψ Ψ' os : mle Ψ Ψ' → lok N (mctr Ψ) os → lok N (mctr Ψ') os.
  Proof.
    intros H Hl o1 o2 p1 p2 Hos Hne H1 H2.
    destruct (mctr_back _ _ _ _ H H1) as (q1 & Q1 & B1 & B2).
    destruct (mctr_back _ _ _ _ H H2) as (q2 & Q2 & C1 & C2).
    destruct (Hl o1 o2 q1 q2 Hos Hne Q1 Q2) as [L1 L2].
    split; eapply lgt_mono; eauto.
  Qed.

  Lemma fspare_mle Ψ Ψ' X : mle Ψ Ψ' → fspare (mpen Ψ) (mctr Ψ) X → fspare (mpen Ψ') (mctr Ψ') X.
  Proof.
    intros H Hs o f Ho Hf Hi.
    unfold mctr in Hf. rewrite lookup_fmap in Hf.
    destruct (Ψ' !! o) as [en'|] eqn:E; [|done]. simpl in Hf. injection Hf as <-.
    destruct (mle_lookup_r _ _ _ _ H E) as (en & E0 & A1 & A2 & A3).
    eapply fle_trans; [|exact A2]. apply (Hs o en.2 Ho); [unfold mctr; by rewrite lookup_fmap, E0|].
    intros (S & HS & Hid). apply Hi. exists S. split; [|done].
    unfold mpen in *. rewrite lookup_fmap in HS |- *. rewrite E0 in HS. rewrite E. simpl in *.
    rewrite <-A1. done.
  Qed.

  Lemma mhop_mle Ψv Ψv' Ψout : mle Ψv Ψv' → mhop Ψv Ψout → mhop Ψv' Ψout.
  Proof.
    intros H [Hs Hh]. split.
    - rewrite <-(mle_dom _ _ H). by eapply fspare_mle.
    - intros o en en' E1 E2. destruct (mle_lookup_r _ _ _ _ H E1) as (e0 & E0 & _ & A2 & A3).
      destruct (Hh o e0 en' E0 E2) as [B1 B2]. split.
      + eapply fle_trans; [exact B1|]. by apply fle_ftick.
      + by eapply fle_trans.
  Qed.

  Lemma mrecv_ok_mle N Ψ Ψ' Ψin : mle Ψ Ψ' → mrecv_ok N Ψ' Ψin → mrecv_ok N Ψ Ψin.
  Proof.
    intros H Hr o en en' Ho Hd. apply lookup_union_Some_raw in Hd as [Hd|[Nd Hd]].
    - pose proof (H (edual o)) as Hu. rewrite Hd in Hu. inversion Hu as [a b (B1 & B2 & B3) Ea Eb|]. subst a.
      destruct (Hr o en b Ho ltac:(by apply lookup_union_Some_l)) as [C1 C2]. split.
      + eapply tsum_ok_mono; [apply fle_refl|exact B3|exact C1].
      + by rewrite B1.
    - apply (Hr o en en' Ho). apply lookup_union_Some_raw. right. split; [|done].
      apply not_elem_of_dom. rewrite <-(mle_dom _ _ H). by apply not_elem_of_dom.
  Qed.

  Lemma mixfit_mle N en en1 en' : eleq en en1 → mixfit N en en' → mixfit N en1 en'.
  Proof.
    intros (A1 & A2 & A3) (B0 & B1 & B2 & mc & fc & C1 & C2 & C3 & C4).
    split; [by rewrite <-A1|]. split; [by rewrite <-A1|]. split; [done|].
    exists mc, fc. split_and!; [done|done|eapply lgt_mono; [exact A2|apply fle_refl|done]
      |eapply lgt_mono; [apply fle_refl|exact A3|done]].
  Qed.

  Lemma mlinked_mle C Ψ Ψ' ev o : mle Ψ Ψ' → mlinked C Ψ ev o ↔ mlinked C Ψ' ev o.
  Proof. intros H. unfold mlinked. by rewrite (mle_dom _ _ H). Qed.
End mle.

Section cle.
  Context (κ : ctable) (cm : option fuel).

  Lemma Pm_cle n : ∀ W Ψ Ψ' T p, tfree T → mle Ψ Ψ' → Pm κ cm n W Ψ T p → Pm κ cm n W Ψ' T p.
  Proof.
    induction n as [n IHn] using oind. intros W Ψ Ψ' T p HT HΨ HP.
    apply Pm_iff. intros Hn0. revert W Ψ T p HP Ψ' HT HΨ.
    refine (Pm_ind κ cm n (λ W Ψ T p, ∀ Ψ', tfree T → mle Ψ Ψ' →
      MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W Ψ' T p) Hn0 _).
    intros W Ψ T p H Ψ' HT HΨ W1 HW1.
    destruct (H W1 HW1) as (Hs & Hr & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    assert (∀ c W Ψa Ψb p', mle Ψa Ψb → mat_cost_P n c (Pm κ cm)
        (λ W Ψ T p, Pm κ cm n W Ψ T p ∧ ∀ Ψ', tfree T → mle Ψ Ψ' →
          MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W Ψ' T p) W Ψa T p' →
      mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ψb T p') as Hac.
    { intros c W0 Ψa Ψb p' Hab [A1 A2]. split.
      - intros Hc. apply Pm_iff. intros _. by apply A1.
      - intros Hc j Hj. apply (IHn j (oadd_lt _ _ _ Hc Hj) _ Ψa); [done|done|]. by apply A2. }
    pose proof (mle_mproj _ _ HΨ) as Hp. pose proof (mle_dom _ _ HΨ) as Hd.
    split; [|split; [|unfold MPsteps; split_and!]].
    - intros Hirr. destruct (Hs Hirr) as (v & E & -> & Hv & HE). exists v, E.
      pose proof (Vm_tfree_nil _ _ _ _ _ _ _ HT Hv) as ->. pose proof (mle_empty _ HΨ) as ->.
      split_and!; done.
    - rewrite <-Hp. done.
    - intros q ev q' Hq Hst Hτ Hc. rewrite <-Hp in Hc.
      destruct (H1 q ev q' Hq Hst Hτ Hc) as (Wn & Ψn & HWn & Hcn & Hqn).
      destruct cm as [N|].
      + destruct Hcn as [[Hm1 Hm2] Hh].
        destruct (mlinked_dec p.1 Ψ ev) as [[o Ho]|Hno].
        * destruct (Hm1 o Ho) as (en & en' & E & Hfit & ->).
          destruct (mle_lookup _ _ _ _ HΨ E) as (en1 & E1 & Hen).
          exists Wn, (<[o := en']> Ψ'). split_and!; [done| |].
          -- split; [split|by unfold mheld in *; rewrite <-Hd].
             ++ intros o' Ho'. pose proof Ho' as Ho''. apply (mlinked_mle _ _ _ _ _ HΨ) in Ho''.
                destruct Ho as (i & c & Hev & _ & _). destruct Ho' as (i' & c' & Hev' & _ & _).
                rewrite Hev in Hev'. injection Hev'. intros; subst.
                exists en1, en'. split_and!; [done|by eapply mixfit_mle|done].
             ++ intros Hn. exfalso. apply (Hn o). by apply (mlinked_mle _ _ _ _ _ HΨ).
          -- eapply Hac; [|exact Hqn]. apply mle_insert; [done|apply eleq_refl].
        * assert (Ψn = Ψ) as -> by (apply Hm2; exact Hno).
          exists Wn, Ψ'. split_and!; [done| |by eapply Hac].
          split; [split|by unfold mheld in *; rewrite <-Hd].
          -- intros o Ho. exfalso. apply (Hno o). by apply (mlinked_mle _ _ _ _ _ HΨ).
          -- done.
      + exists Wn, Ψn. split_and!; [done|simpl in *; by rewrite Hcn|]. eapply Hac; [apply mle_refl|exact Hqn].
    - intros q i o w q' Hq Hst.
      destruct (H2 q i o w q' Hq Hst)
        as (S0 & x & fm & m' & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      destruct (mle_lookup _ _ _ _ HΨ A1) as ([sx fm'] & A1' & Hsx & Hf1 & Hf2). simpl in Hsx. subst sx.
      destruct (mle_split _ _ _ _ (mle_delete _ _ o HΨ) A4 A3) as (Ψv' & Ψr' & A4' & A3' & Hv & Hr').
      exists S0, x, fm', m', U, S, Ψv', Ψr', Θe, Σe, Ψout, Ψe.
      split_and!; [done|done|done|done|done|by rewrite <-Hp|by rewrite <-(mle_mproj _ _ Hv)|done| |done|].
      + destruct cm; [|done]. destruct A9 as [B1 B2]. split; [by eapply mhop_mle|done].
      + eapply Hac; [|exact A11]. apply mle_insert; [apply mle_union; [done|apply mle_refl]|].
        split_and!; [done|done|done].
    - intros q i o w q' Hq Hst. destruct (H3 q i o w q' Hq Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A3).
      destruct (mle_lookup _ _ _ _ HΨ A1) as ([sx fm'] & A1' & Hsx & Hf1 & Hf2). simpl in Hsx. subst sx.
      exists S0, x, fm', m', U, S. split_and!; [done|done|].
      assert (mle (<[o := ((S, x⁺), (fm.2, fm.2))]> Ψ) (<[o := ((S, x⁺), (fm'.2, fm'.2))]> Ψ')) as HΨ2
        by (apply mle_insert; [done|split_and!; done]).
      intros j Ψin Hj Hdj Hok Hwf Hw.
      assert (cnt cm (λ N, mwf Ψin ∧ mrecv_ok N (<[o := ((S, x⁺), (fm.2, fm.2))]> Ψ) Ψin)) as Hwf'.
      { destruct cm; [|done]. destruct Hwf as [Hwf1 Hwf2]. split; [done|]. by eapply mrecv_ok_mle. }
      clear Hwf. rename Hwf' into Hwf. rewrite <-(mle_mproj _ _ HΨ2) in Hok |- *.
      apply (IHn j (c_take_lt κ n j Hj) _ (mrecv_env (<[o := ((S, x⁺), (fm.2, fm.2))]> Ψ) Ψin)); [done| |].
      + by apply mle_mrecv_env.
      + by apply A3.
    - intros q i o q' Hq Hst. destruct (H4 q i o q' Hq Hst) as (S0 & x & fm & A1 & A2 & A3).
      destruct (mle_lookup _ _ _ _ HΨ A1) as ([sx fm'] & A1' & Hsx & _ & _). simpl in Hsx. subst sx.
      exists S0, x, fm'. split_and!; [done|done|]. eapply Hac; [|exact A3]. by apply mle_delete.
    - intros q i o b q' Hq Hst. destruct (H5 q i o b q' Hq Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A3).
      destruct (mle_lookup _ _ _ _ HΨ A1) as ([sx fm'] & A1' & Hsx & Hf1 & Hf2). simpl in Hsx. subst sx.
      exists S0, x, fm', S1, S2. split_and!; [done|done|]. eapply Hac; [|exact A3].
      apply mle_insert; [done|split_and!; done].
    - intros q i o b q' Hq Hst. destruct (H6 q i o b q' Hq Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A3).
      destruct (mle_lookup _ _ _ _ HΨ A1) as ([sx fm'] & A1' & Hsx & Hf1 & Hf2). simpl in Hsx. subst sx.
      exists S0, x, fm', S1, S2. split_and!; [done|done|]. eapply Hac; [|exact A3].
      apply mle_insert; [done|split_and!; done].
    - intros q i os q' Hq Hst.
      destruct (H7 q i os q' Hq Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      destruct (mle_lookup _ _ _ _ HΨ A3) as ([sx1 fm1'] & A3' & Hs1 & _ & _). simpl in Hs1. subst sx1.
      destruct (mle_lookup _ _ _ _ HΨ A4) as ([sx2 fm2'] & A4' & Hs2 & _ & _). simpl in Hs2. subst sx2.
      exists o1, o2, S1, S2, x, fm1', fm2'. split_and!; [done..| |].
      + destruct cm; [|done]. destruct A6 as [A6 A6']. split; [by eapply lok_mle|by rewrite <-(mpen_mle _ _ HΨ)].
      + eapply Hac; [|exact A7]. by apply mle_delete, mle_delete.
  Qed.
End cle.


(** The two ends of a channel, in either order. *)
Lemma mpair_sym N en en' : mpair N en en' → mpair N en' en.
Proof.
  intros [H1 H2]. split; [by apply tsum_ok_comm|].
  apply ssub_dual in H2. by rewrite dual_involutive in H2.
Qed.

(** A pair stays a pair when one end falls to lower tickets and moves up
    in ⊑. *)
Lemma mpair_mono N en en1 en' : fle en1.2.2 en.2.2 → ssub en.1.1 en1.1.1 → mpair N en en' → mpair N en1 en'.
Proof.
  intros Ht Hs [H1 H2]. split; [by eapply tsum_ok_mono; [exact Ht|apply fle_refl|]|].
  eapply ssub_trans; [apply ssub_dual; exact Hs|exact H2].
Qed.

(** A mixed link keeps the pair of the linked end with its old partner. *)
Lemma mpair_mixfit N en en' ep : fle en.2.1 en.2.2 → mixfit N en en' → mpair N en ep → mpair N en' ep.
Proof.
  intros Hw (_ & Hs & _ & mc & fc & H1 & _ & H3 & _) [P1 P2]. split.
  - unfold tsum_ok, lgt in *. destruct N as [k|]; [|apply fle_inf].
    destruct en as [sx [f m]], en' as [sx' [f' m']], ep as [sp [fp mp]]; simpl in *.
    destruct f, m, m', mp, mc; simpl in *; try done; lia.
  - eapply ssub_trans; [apply ssub_dual; exact Hs|exact P2].
Qed.
(** At mode None, P is [Prel] at the projection. *)
Lemma Pm_none_lift κ n W Σ T p : Pm κ None n W (mlift Σ) T p ↔ Prel κ n W Σ T p.
Proof. done. Qed.
