(** * P-Connect, P-Held and P-Ready of the composite (on held ends)

    At mode [Some N] the composite's held ends, Ξ1 ∪ Ξ2 with the cut
    channels forgotten, are consistent ([hok_comp]): the cut channels are
    restricted in the composite, an idle end of one leaves, a live one is
    held at the restricted protocol, and its two ends pair by [hcut]. A thread of
    the composite is a thread of one side, so P-Ready's order condition
    is that side's ([hready_comp]). *)

From GV Require Export compat.ConnectCross.

(** A thread with a redex rules out P-Stop's irreducible configuration. *)
Lemma waits_not_irred κ cm n Vl Pl X W1 Ξ T (q : config) s o :
  MPclauses κ cm n Vl Pl (Vm κ cm n) X W1 Ξ T q → waits q s o → ¬ pirred (erase q).
Proof.
  intros (Hs & _) (e & σ & e' & He & Hst & _) Hi. destruct (Hs Hi) as (v & E & Eq & Hv & HE).
  assert (e ∈ (erase q).2) as Hin by (apply elem_of_soup; eauto). rewrite Eq in Hin. simpl in Hin.
  apply gmultiset_elem_of_disj_union in Hin as [Hin|Hin].
  - apply gmultiset_elem_of_singleton in Hin as ->. apply (val_no_tstep v _ e' Hst). by eapply Vm_val.
  - rewrite (HE e Hin) in Hst. by apply (val_no_tstep EUnit _ e' Hst).
Qed.

Lemma lfit_sym σ σ' : lfit σ σ' → lfit σ' σ.
Proof. destruct σ, σ'; simpl; tauto. Qed.

(** A session step other than a link: its thread has no link redex. *)
Lemma notlink_at (q : config) s e σ f : q.2 !! s = Some e → tstep e (LSess σ) f → ¬ slink σ → ¬ link_at q s.
Proof.
  intros He Hst Nl (e0 & os & f0 & He0 & Hst0). rewrite He in He0. injection He0 as <-.
  destruct (act_step _ _ _ Hst) as (a & Ha & Hoa). destruct (act_step _ _ _ Hst0) as (a' & Ha' & Hoa').
  rewrite Ha in Ha'. injection Ha' as <-. destruct (offers_link _ _ Hoa') as (b1 & b2 & -> & _).
  destruct σ; simpl in Hoa; try done.
Qed.

(** A link redex on an end off the restricted channels: the end is held
    (the τ link and the offered link both read its entry). *)
Lemma link_held_side κ cm n Vl Pl VN X W Ξ T (q : config) N s e os f o : cm = Some N →
  MPsteps κ cm n Vl Pl VN X W Ξ T q → q.2 !! s = Some e → tstep e (LSess (SLink os)) f → o ∈ os → ech o ∉ q.1 →
  o ∈ dom Ξ.
Proof.
  intros HN HS He Hst Ho Nc. destruct (act_step _ _ _ Hst) as (a & Ha & Hoa).
  destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & ->).
  assert (∃ z, ({[b1]} ∪ {[b2]} : gset cend) = {[o]} ∪ {[z]}) as [z Ez].
  { apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; [by exists b2|exists b1; set_solver]. }
  rewrite Ez in Hst. pose proof HS as (Htau & _ & _ & _ & _ & _ & Hlnk).
  destruct q as [C M]. simpl in He, Nc.
  destruct (decide (ech z ∈ C)) as [Hz0|Hz0].
  - assert (tstep e (LSess (SLink ({[z]} ∪ {[o]}))) f) as Hst' by (by rewrite (comm_L (∪) {[z]})).
    pose proof (p_act_link C M s e z o f He Hst' Hz0) as St.
    destruct (Htau _ _ St eq_refl) as (W' & Ξ' & _ & Hht & _).
    { simpl. intros c Hc1 Hc2. apply elem_of_difference in Hc1 as [Hc1 _].
      apply chans_of_elem in Hc2 as (u & Hu & <-). rewrite dom_mproj in Hu. apply dom_hifc in Hu as [Hu _]. done. }
    rewrite HN in Hht. destruct Hht as (Ξ0 & Hs0 & _). simpl in Hs0.
    destruct Hs0 as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _)|(_ & _ & Hs0)]; [by eapply elem_of_dom_2|].
    destruct (Hs0 Nc) as (t & j & S2 & x & fm & _ & _ & E & _). by eapply elem_of_dom_2.
  - assert (istep (C, M) (EvOffer s (SLink ({[o]} ∪ {[z]}))) (C ∖ ∅, <[s := f]> M)) as St.
    { eapply p_act_session; [done|exact Hst|]. simpl. intros c (u & -> & Hu)%elem_of_map Hc.
      apply elem_of_union in Hu as [Hu|Hu]; apply elem_of_singleton in Hu as ->; done. }
    destruct (Hlnk _ _ _ St) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & Eos & _ & L1 & L2 & _).
    assert (o = o1 ∨ o = o2) as [->| ->].
    { assert (o ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A by (rewrite <-Eos; apply elem_of_union_l, elem_of_singleton; done).
      clear -A. set_solver. }
    + apply lookup_hifc_Some in L1 as [_ [t L1]]. by eapply elem_of_dom_2.
    + apply lookup_hifc_Some in L2 as [_ [t L2]]. by eapply elem_of_dom_2.
Qed.

Section held.
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hok1 N : cm = Some N → hok T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma HS1 : MPsteps κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 Ξ1 T q1.
  Proof. by pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). Qed.
  Local Lemma HS2 : MPsteps κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 Ξ2 TUnit q2.
  Proof. by pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). Qed.
  Local Lemma hcut0 N : cm = Some N → hcut K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma nd12 t : t ∈ dom q1.2 → t ∉ dom q2.2.
  Proof. intros A B. pose proof HMd as H. apply map_disjoint_dom in H. by apply (H t). Qed.
  Local Lemma lkΞ1 o he : Ξ1 !! o = Some he → (Ξ1 ∪ Ξ2) !! o = Some he.
  Proof. intros E. by apply lookup_union_Some_l. Qed.
  Local Lemma lkΞ2 o he : Ξ2 !! o = Some he → (Ξ1 ∪ Ξ2) !! o = Some he.
  Proof. intros E. rewrite lookup_union_r_held; [done|]. intros A. apply (Hdis o); [done|by eapply elem_of_dom_2]. Qed.
  Local Lemma lkΞ o he : (Ξ1 ∪ Ξ2) !! o = Some he → Ξ1 !! o = Some he ∨ Ξ2 !! o = Some he.
  Proof. intros E. apply lookup_union_Some_raw in E as [?|[_ ?]]; auto. Qed.
  Local Lemma lkq t e : qc.2 !! t = Some e → q1.2 !! t = Some e ∨ q2.2 !! t = Some e.
  Proof. intros E. apply lookup_union_Some_raw in E as [?|[_ ?]]; auto. Qed.
  Local Lemma K1 : K ## q1.1.
  Proof. pose proof Hc as [_ _ _ _ _ _ _ _ _ _ HC1 _]. clear -HC1. set_solver. Qed.
  Local Lemma K2 : K ## q2.1.
  Proof. pose proof Hc as [_ _ _ _ _ _ _ _ _ _ _ HC2]. clear -HC2. set_solver. Qed.
  Local Lemma D2q1 o : o ∈ dom Ξ2 → ech o ∉ q1.1.
  Proof.
    intros Ho A. pose proof Hc as [_ _ _ _ _ _ _ _ _ HCC HC1 _].
    destruct (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o Ho) as [B|[B|B]]; clear -A B HCC HC1; set_solver.
  Qed.
  Local Lemma D1q2 o : o ∈ dom Ξ1 → ech o ∉ q2.1.
  Proof.
    intros Ho A. pose proof Hc as [_ _ _ _ _ _ _ _ _ HCC _ HC2].
    destruct (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o Ho) as [B|[B|B]]; clear -A B HCC HC2; set_solver.
  Qed.

  (** The entries of the composite: those of the two sides, an idle end of
      a cut channel left out, a live one at the restricted protocol. *)
  Local Lemma lkC o he : hforget K (Ξ1 ∪ Ξ2) !! o = Some he → ∃ he0, (Ξ1 ∪ Ξ2) !! o = Some he0 ∧ he.1 = he0.1 ∧
    he.2.1.2 = he0.2.1.2 ∧ he.2.2 = he0.2.2 ∧ (ech o ∉ K → he = he0) ∧ (ech o ∈ K → ¬ idle he0.2.1.1 ∧ he.2.1.1 = sres).
  Proof.
    intros E. apply hforget_lookup_Some in E as (he0 & E0 & [[Nk ->]|(Hk & Li & ->)]); exists he0.
    - split_and!; [done|done|done|done|intros _; done|intros A; by destruct Nk].
    - split_and!; [done|done|done|done|intros A; by destruct A|intros _; by split].
  Qed.
  Local Lemma domC o he : (Ξ1 ∪ Ξ2) !! o = Some he → (ech o ∈ K → ¬ idle he.2.1.1) → o ∈ dom (hforget K (Ξ1 ∪ Ξ2)).
  Proof.
    intros E L. apply elem_of_dom. rewrite lookup_hforget, E. simpl.
    destruct (decide (ech o ∈ K)) as [Hk|Hk]; [rewrite decide_False by (by apply L); by eexists|by eexists].
  Qed.
  Local Lemma holdsC s o en : (Ξ1 ∪ Ξ2) !! o = Some (s, en) → o ∈ dom (hforget K (Ξ1 ∪ Ξ2)) →
    holds (hforget K (Ξ1 ∪ Ξ2)) s o.
  Proof. intros E Hd. apply holds_hforget_r; [by exists en|done]. Qed.

  Local Lemma one1 o : ech o ∈ K → o ∈ dom Ξ1 → edual o ∈ dom Ξ2.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_dom1 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; clear -Ho A HC1; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. apply Hcd. by rewrite edual_edual.
  Qed.
  Local Lemma one2 o : ech o ∈ K → o ∈ dom Ξ2 → edual o ∈ dom Ξ1.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (hc_KD _ _ _ _ _ _ _ _ _ Hm) as HKD.
    destruct (hc_dom2 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; clear -Ho A HC2; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H2C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. by apply Hcd.
  Qed.

  (** A thread of q1 acts on no end that q2 holds. *)
  Local Lemma side1_not2 N s e σ e' o : cm = Some N → q1.2 !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ →
    o ∈ dom Ξ2 → False.
  Proof.
    intros Hcm He Hst Ho Hd. assert (waits q1 s o) as W by (by exists e, σ, e').
    destruct σ as [o1 w|o1 w|o1|o1 b|o1 b|os].
    6: { destruct (decide (ech o ∈ q1.1)) as [Hq|Hq]; [exact (D2q1 o Hd Hq)|].
         apply (Hdis o); [|done]. exact (link_held_side κ cm n _ _ _ _ W1 Ξ1 T q1 N s e os e' o Hcm HS1 He Hst Ho Hq). }
    all: destruct (hk_redex (hok1 N Hcm) s o W (or_intror (notlink_at q1 s e _ e' He Hst (λ x, x)))) as [en En];
         apply (Hdis o); [by eapply elem_of_dom_2|done].
  Qed.
  Local Lemma side2_not1 N s e σ e' o : cm = Some N → q2.2 !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ →
    o ∈ dom Ξ1 → False.
  Proof.
    intros Hcm He Hst Ho Hd. assert (waits q2 s o) as W by (by exists e, σ, e').
    destruct σ as [o1 w|o1 w|o1|o1 b|o1 b|os].
    6: { destruct (decide (ech o ∈ q2.1)) as [Hq|Hq]; [exact (D1q2 o Hd Hq)|].
         apply (Hdis o); [done|]. exact (link_held_side κ cm n _ _ _ _ W1 Ξ2 TUnit q2 N s e os e' o Hcm HS2 He Hst Ho Hq). }
    all: destruct (hk_redex (hok2 N Hcm) s o W (or_intror (notlink_at q2 s e _ e' He Hst (λ x, x)))) as [en En];
         apply (Hdis o); [done|by eapply elem_of_dom_2].
  Qed.

  (** A non-link redex of the composite: held by its thread on its side,
      live when it is an end of a cut channel. *)
  Local Lemma redexC N s o : cm = Some N → waits qc s o → ¬ link_at qc s →
    ∃ en, (Ξ1 ∪ Ξ2) !! o = Some (s, en) ∧ (ech o ∈ K → ¬ idle en.1.1) ∧
      (s ∈ dom q1.2 → Ξ1 !! o = Some (s, en)) ∧ (s ∈ dom q2.2 → Ξ2 !! o = Some (s, en)).
  Proof.
    intros Hcm (e & σ & e' & He & Hst & Ho) Nl.
    assert (¬ slink σ) as Nσ.
    { intros Hσ. apply Nl. destruct σ as [o1 w|o1 w|o1|o1 b|o1 b|os]; try done. by exists e, os, e'. }
    destruct (lkq _ _ He) as [A|A].
    - assert (waits q1 s o) as W by (by exists e, σ, e').
      destruct (hk_redex (hok1 N Hcm) s o W (or_intror (notlink_at q1 s e σ e' A Hst Nσ))) as [en E].
      exists en. split_and!; [by apply lkΞ1| |done|intros B; exfalso; apply (nd12 s); [by eapply elem_of_dom_2|done]].
      intros HK. apply (skind_live σ en.1.1); [|done].
      eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ1 T q1.1 q1.2); [by rewrite Hcm| |exact A|exact Hst|exact Ho| |].
      + pose proof HS1 as HS. rewrite (surjective_pairing q1) in HS. exact HS.
      + intros B. by apply (K1 (ech o)).
      + unfold hview. by rewrite lookup_fmap, E.
    - assert (waits q2 s o) as W by (by exists e, σ, e').
      destruct (hk_redex (hok2 N Hcm) s o W (or_intror (notlink_at q2 s e σ e' A Hst Nσ))) as [en E].
      exists en. split_and!; [by apply lkΞ2| |intros B; exfalso; apply (nd12 s B); by eapply elem_of_dom_2|done].
      intros HK. apply (skind_live σ en.1.1); [|done].
      eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ2 TUnit q2.1 q2.2); [by rewrite Hcm| |exact A|exact Hst|exact Ho| |].
      + pose proof HS2 as HS. rewrite (surjective_pairing q2) in HS. exact HS.
      + intros B. by apply (K2 (ech o)).
      + unfold hview. by rewrite lookup_fmap, E.
  Qed.

  (** The entries of the two ends of a channel of the composite. *)
  Local Lemma both N o he he' : cm = Some N → ech o ∈ qc.1 → (Ξ1 ∪ Ξ2) !! o = Some he → (Ξ1 ∪ Ξ2) !! edual o = Some he' →
    (Ξ1 !! o = Some he ∧ Ξ1 !! edual o = Some he' ∧ ech o ∈ q1.1) ∨
    (Ξ2 !! o = Some he ∧ Ξ2 !! edual o = Some he' ∧ ech o ∈ q2.1) ∨
    (Ξ1 !! o = Some he ∧ Ξ2 !! edual o = Some he' ∧ ech o ∈ K) ∨
    (Ξ2 !! o = Some he ∧ Ξ1 !! edual o = Some he' ∧ ech o ∈ K).
  Proof.
    intros Hcm Ho E1 E2. pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (hc_KD _ _ _ _ _ _ _ _ _ Hm) as HKD.
    destruct (lkΞ _ _ E1) as [A|A], (lkΞ _ _ E2) as [B|B].
    - left. split_and!; [done|done|]. apply (hk_both T q1 Ξ1 o (hok1 N Hcm)); by eapply elem_of_dom_2.
    - right; right; left. split_and!; [done|done|]. pose proof (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o (elem_of_dom_2 _ _ _ A)) as Z.
      pose proof (hc_ch2 _ _ _ _ _ _ _ _ _ Hm (edual o) (elem_of_dom_2 _ _ _ B)) as Z'.
      rewrite ech_edual in Z'. destruct Z as [Z|[Z|Z]], Z' as [Z'|[Z'|Z']]; try done; clear -Z Z' H12 H1C H2C HCC HC1 HC2; set_solver.
    - right; right; right. split_and!; [done|done|]. pose proof (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o (elem_of_dom_2 _ _ _ A)) as Z.
      pose proof (hc_ch1 _ _ _ _ _ _ _ _ _ Hm (edual o) (elem_of_dom_2 _ _ _ B)) as Z'.
      rewrite ech_edual in Z'. destruct Z as [Z|[Z|Z]], Z' as [Z'|[Z'|Z']]; try done; clear -Z Z' H12 H1C H2C HCC HC1 HC2; set_solver.
    - right; left. split_and!; [done|done|]. apply (hk_both TUnit q2 Ξ2 o (hok2 N Hcm)); by eapply elem_of_dom_2.
  Qed.

  Lemma hok_comp N : cm = Some N → hok T qc (hforget K (Ξ1 ∪ Ξ2)).
  Proof.
    intros Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2. pose proof (hcut0 N Hcm) as Hct.
    pose proof Hc as [Hd1 Hd2 [Hcd Hcl] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (hc_KD _ _ _ _ _ _ _ _ _ Hm) as HKD.
    (* the protocols and points of the two ends of a cut channel *)
    assert (∀ o t t' S x S' x' fm fm', ech o ∈ K → Ξ1 !! o = Some (t, ((S, x), fm)) → Ξ2 !! edual o = Some (t', ((S', x'), fm')) →
      x' = x‾) as Pt.
    { intros o t t' S x S' x' fm fm' Ho E1 E2.
      assert ((Σ1 ∪ ΣC) !! o = Some (S, x)) as L1.
      { rewrite (hc_look1 _ _ _ _ _ _ _ _ _ Hm). rewrite decide_False by (intros A; by apply (K1 (ech o))). by rewrite lookup_hfst, E1. }
      assert ((Σ2 ∪ ΣD) !! edual o = Some (S', x')) as L2.
      { rewrite (hc_look2 _ _ _ _ _ _ _ _ _ Hm). rewrite decide_False by (rewrite ech_edual; intros A; by apply (K2 (ech o))).
        by rewrite lookup_hfst, E2. }
      apply lookup_union_Some_raw in L1 as [L1|[_ L1]].
      { exfalso. apply (H1C (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done]. }
      apply lookup_union_Some_raw in L2 as [L2|[_ L2]].
      { exfalso. apply (H2C (ech o)); [rewrite <-ech_edual; apply elem_of_chans_of; by eapply elem_of_dom_2|done]. }
      destruct (Hcl _ _ _ L1) as (S'' & L2' & _). rewrite L2 in L2'. by injection L2' as _ ->. }
    (* the two ends of a cut channel pair up to idleness *)
    assert (∀ o he he', ech o ∈ K → (Ξ1 ∪ Ξ2) !! o = Some he → (Ξ1 ∪ Ξ2) !! edual o = Some he' → mpairi he.2 he'.2) as Hpc.
    { intros o he he' Ho E1 E2. destruct (lkΞ _ _ E1) as [A|A], (lkΞ _ _ E2) as [B|B].
      - exfalso. apply (K1 (ech o) Ho). apply (hk_both T q1 Ξ1 o Hk1); by eapply elem_of_dom_2.
      - exact (Hct o _ _ Ho A B).
      - apply mpairi_sym. apply (Hct (edual o) _ _); [by rewrite ech_edual|exact B|by rewrite edual_edual].
      - exfalso. apply (K2 (ech o) Ho). apply (hk_both TUnit q2 Ξ2 o Hk2); by eapply elem_of_dom_2. }
    assert (∀ o, ech o ∉ K → hforget K (Ξ1 ∪ Ξ2) !! o = (Ξ1 ∪ Ξ2) !! o) as FK by (intros o Ho; by apply hforget_lookup_ifc).
    constructor.
    - exact (hk_tfree Hk1).
    - intros o i en E. destruct (lkC _ _ E) as ([t0 en0] & E0 & Q1 & _). simpl in Q1. subst t0.
      destruct (lkΞ _ _ E0) as [A|A].
      + destruct (hk_thread Hk1 o i en0 A) as [e He]. exists e. by apply lookup_union_Some_l.
      + destruct (hk_thread Hk2 o i en0 A) as [e He]. exists e. apply lookup_union_Some_r; [exact HMd|done].
    - intros o Ho Hd. simpl in Ho. apply elem_of_dom in Hd as [he E].
      destruct (decide (ech o ∈ K)) as [Hk|Hk].
      + destruct (lkC _ _ E) as (he0 & E0 & _ & _ & _ & _ & HL). destruct (HL Hk) as [L0 _].
        assert (∃ he1, (Ξ1 ∪ Ξ2) !! edual o = Some he1) as [he1 E1].
        { destruct (lkΞ _ _ E0) as [A|A].
          - pose proof (one1 o Hk (elem_of_dom_2 _ _ _ A)) as B. apply elem_of_dom in B as [he1 B]. exists he1. by apply lkΞ2.
          - pose proof (one2 o Hk (elem_of_dom_2 _ _ _ A)) as B. apply elem_of_dom in B as [he1 B]. exists he1. by apply lkΞ1. }
        apply (domC _ he1 E1). intros _. pose proof (mpairi_live _ _ (Hpc o _ _ Hk E0 E1) L0) as Hp.
        rewrite <-(mpair_idle _ _ Hp). exact L0.
      + rewrite FK in E by done. apply elem_of_dom. rewrite FK by (by rewrite ech_edual).
        destruct (lkΞ _ _ E) as [A|A].
        * assert (ech o ∈ q1.1) as H1.
          { apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union in Ho as [Ho|Ho]|]; [done| |done].
            exfalso. exact (D1q2 o (elem_of_dom_2 _ _ _ A) Ho). }
          pose proof (hk_restr Hk1 o H1 (elem_of_dom_2 _ _ _ A)) as B. apply elem_of_dom in B as [he1 B].
          exists he1. by apply lkΞ1.
        * assert (ech o ∈ q2.1) as H2.
          { apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union in Ho as [Ho|Ho]|]; [|done|done].
            exfalso. exact (D2q1 o (elem_of_dom_2 _ _ _ A) Ho). }
          pose proof (hk_restr Hk2 o H2 (elem_of_dom_2 _ _ _ A)) as B. apply elem_of_dom in B as [he1 B].
          exists he1. by apply lkΞ2.
    - intros o i S x fm Ho E. destruct (decide (ech o ∈ K)) as [Hk|Hk]; [exact (hforget_shape _ _ _ _ _ _ _ Hk E)|].
      rewrite FK in E by done. simpl in Ho. destruct (lkΞ _ _ E) as [A|A].
      + apply (hk_shape Hk1 o i S x fm); [|done]. pose proof (D1q2 o (elem_of_dom_2 _ _ _ A)) as Z. clear -Ho Hk Z. set_solver.
      + apply (hk_shape Hk2 o i S x fm); [|done]. pose proof (D2q1 o (elem_of_dom_2 _ _ _ A)) as Z. clear -Ho Hk Z. set_solver.
    - intros o i i' S x S' x' fm fm' Ho E1 E2.
      destruct (lkC _ _ E1) as ([t0 [[S0 x0] f0]] & F1 & _ & P1 & _). destruct (lkC _ _ E2) as ([t1 [[S1 x1] f1]] & F2 & _ & P2 & _).
      simpl in P1, P2. subst x0 x1.
      destruct (both N o _ _ Hcm Ho F1 F2) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]].
      + exact (hk_dual Hk1 o _ _ _ _ _ _ _ _ C A B).
      + exact (hk_dual Hk2 o _ _ _ _ _ _ _ _ C A B).
      + exact (Pt o _ _ _ _ _ _ _ _ C A B).
      + pose proof (Pt (edual o) _ _ _ _ _ _ _ _ ltac:(by rewrite ech_edual) B ltac:(by rewrite edual_edual; exact A)) as P.
        rewrite P. by rewrite pt_dual_dual.
    - rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). by apply pfree_union.
    - intros o en E. unfold hview in E. rewrite lookup_fmap in E. apply fmap_Some in E as (he & E & ->).
      destruct (lkC _ _ E) as (he0 & E0 & _ & _ & P3 & _). rewrite P3.
      destruct (lkΞ _ _ E0) as [A|A]; [apply (hk_cap Hk1 o)|apply (hk_cap Hk2 o)]; unfold hview; by rewrite lookup_fmap, A.
    - intros o en en' Ho E1 E2. unfold hview in E1, E2. rewrite lookup_fmap in E1, E2.
      apply fmap_Some in E1 as (he & E1 & ->). apply fmap_Some in E2 as (he' & E2 & ->).
      destruct (lkC _ _ E1) as (he0 & F1 & _ & _ & P3 & _ & HL). destruct (lkC _ _ E2) as (he1 & F2 & _ & _ & P3' & _).
      rewrite P3, P3'.
      destruct (both N o _ _ Hcm Ho F1 F2) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]].
      + apply (hk_tsum Hk1 o); [done|unfold hview; by rewrite lookup_fmap, A|unfold hview; by rewrite lookup_fmap, B].
      + apply (hk_tsum Hk2 o); [done|unfold hview; by rewrite lookup_fmap, A|unfold hview; by rewrite lookup_fmap, B].
      + exact (proj1 (mpairi_live _ _ (Hpc o _ _ C F1 F2) (proj1 (HL C)))).
      + exact (proj1 (mpairi_live _ _ (Hpc o _ _ C F1 F2) (proj1 (HL C)))).
    - intros s o W Hor. destruct Hor as [Hd|Nl].
      + pose proof W as (e & σ & e' & He & Hst & Ho).
        pose proof Hd as Hd'. apply elem_of_dom in Hd' as [he E]. destruct (lkC _ _ E) as (he0 & E0 & _).
        destruct (lkq _ _ He) as [A|A].
        * assert (o ∈ dom Ξ1) as Hdo1.
          { destruct (lkΞ _ _ E0) as [B|B]; [by eapply elem_of_dom_2|].
            exfalso. exact (side1_not2 N s e σ e' o Hcm A Hst Ho (elem_of_dom_2 _ _ _ B)). }
          destruct (hk_redex Hk1 s o ltac:(by exists e, σ, e') (or_introl Hdo1)) as [en En].
          exact (holdsC s o en (lkΞ1 _ _ En) Hd).
        * assert (o ∈ dom Ξ2) as Hdo2.
          { destruct (lkΞ _ _ E0) as [B|B]; [|by eapply elem_of_dom_2].
            exfalso. exact (side2_not1 N s e σ e' o Hcm A Hst Ho (elem_of_dom_2 _ _ _ B)). }
          destruct (hk_redex Hk2 s o ltac:(by exists e, σ, e') (or_introl Hdo2)) as [en En].
          exact (holdsC s o en (lkΞ2 _ _ En) Hd).
      + destruct (redexC N s o Hcm W Nl) as (en & E & L & _). exact (holdsC s o en E (domC o _ E L)).
    - intros s s' e e' f f' σ σ' o Ho He Hst Hos Hf Hst' Hos'.
      assert (slink σ ∨ slink σ' ∨ (¬ slink σ ∧ ¬ slink σ')) as [Ls|[Ls|[Ns Ns']]] by (destruct σ, σ'; simpl; tauto).
      { destruct σ; simpl in Ls; try contradiction. destruct σ'; exact I. }
      { destruct σ'; simpl in Ls; try contradiction. destruct σ; exact I. }
      destruct (lkq _ _ He) as [A|A], (lkq _ _ Hf) as [B|B].
      + destruct (hk_redex Hk1 s o ltac:(by exists e, σ, e') (or_intror (notlink_at q1 s e σ e' A Hst Ns))) as [en1 E1].
        destruct (hk_redex Hk1 s' (edual o) ltac:(by exists f, σ', f') (or_intror (notlink_at q1 s' f σ' f' B Hst' Ns'))) as [en2 E2].
        apply (hk_fit Hk1 s s' e e' f f' σ σ' o); try done.
        apply (hk_both T q1 Ξ1 o Hk1); by eapply elem_of_dom_2.
      + destruct (hk_redex Hk1 s o ltac:(by exists e, σ, e') (or_intror (notlink_at q1 s e σ e' A Hst Ns))) as [en1 E1].
        destruct (hk_redex Hk2 s' (edual o) ltac:(by exists f, σ', f') (or_intror (notlink_at q2 s' f σ' f' B Hst' Ns'))) as [en2 E2].
        destruct (both N o _ _ Hcm Ho (lkΞ1 _ _ E1) (lkΞ2 _ _ E2)) as [(_ & B' & _)|[(A' & _ & _)|[(_ & _ & Hk)|(A' & _ & _)]]];
          [exfalso; apply (Hdis (edual o)); by eapply elem_of_dom_2|exfalso; apply (Hdis o); by eapply elem_of_dom_2
          | |exfalso; apply (Hdis o); by eapply elem_of_dom_2].
        assert (skind σ en1.1.1) as Kd1.
        { eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ1 T q1.1 q1.2); [by rewrite Hcm| |exact A|exact Hst|exact Hos|intros Z; by apply (K1 (ech o))|].
          - pose proof HS1 as HS. rewrite (surjective_pairing q1) in HS. exact HS.
          - unfold hview. by rewrite lookup_fmap, E1. }
        assert (skind σ' en2.1.1) as Kd2.
        { eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ2 TUnit q2.1 q2.2); [by rewrite Hcm| |exact B|exact Hst'|exact Hos'|rewrite ech_edual; intros Z; by apply (K2 (ech o))|].
          - pose proof HS2 as HS. rewrite (surjective_pairing q2) in HS. exact HS.
          - unfold hview. by rewrite lookup_fmap, E2. }
        apply (skind_fit σ σ' en1.1.1 en2.1.1 Kd1 Kd2).
        exact (proj2 (mpairi_live _ _ (Hct o _ _ Hk E1 E2) (skind_live σ _ Kd1 Ns))).
      + destruct (hk_redex Hk2 s o ltac:(by exists e, σ, e') (or_intror (notlink_at q2 s e σ e' A Hst Ns))) as [en1 E1].
        destruct (hk_redex Hk1 s' (edual o) ltac:(by exists f, σ', f') (or_intror (notlink_at q1 s' f σ' f' B Hst' Ns'))) as [en2 E2].
        destruct (both N o _ _ Hcm Ho (lkΞ2 _ _ E1) (lkΞ1 _ _ E2)) as [(A' & _ & _)|[(_ & B' & _)|[(A' & _ & _)|(_ & _ & Hk)]]];
          [exfalso; apply (Hdis o); by eapply elem_of_dom_2|exfalso; apply (Hdis (edual o)); by eapply elem_of_dom_2
          |exfalso; apply (Hdis o); by eapply elem_of_dom_2|].
        assert (skind σ' en2.1.1) as Kd2.
        { eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ1 T q1.1 q1.2); [by rewrite Hcm| |exact B|exact Hst'|exact Hos'|rewrite ech_edual; intros Z; by apply (K1 (ech o))|].
          - pose proof HS1 as HS. rewrite (surjective_pairing q1) in HS. exact HS.
          - unfold hview. by rewrite lookup_fmap, E2. }
        assert (skind σ en1.1.1) as Kd1.
        { eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ2 TUnit q2.1 q2.2); [by rewrite Hcm| |exact A|exact Hst|exact Hos|intros Z; by apply (K2 (ech o))|].
          - pose proof HS2 as HS. rewrite (surjective_pairing q2) in HS. exact HS.
          - unfold hview. by rewrite lookup_fmap, E1. }
        apply lfit_sym. apply (skind_fit σ' σ en2.1.1 en1.1.1 Kd2 Kd1).
        exact (proj2 (mpairi_live _ _ (Hct (edual o) _ _ ltac:(by rewrite ech_edual) E2 ltac:(by rewrite edual_edual; exact E1))
          (skind_live σ' _ Kd2 Ns'))).
      + destruct (hk_redex Hk2 s o ltac:(by exists e, σ, e') (or_intror (notlink_at q2 s e σ e' A Hst Ns))) as [en1 E1].
        destruct (hk_redex Hk2 s' (edual o) ltac:(by exists f, σ', f') (or_intror (notlink_at q2 s' f σ' f' B Hst' Ns'))) as [en2 E2].
        apply (hk_fit Hk2 s s' e e' f f' σ σ' o); try done.
        apply (hk_both TUnit q2 Ξ2 o Hk2); by eapply elem_of_dom_2.
    - intros o i en E Hid. destruct (lkC _ _ E) as ([t0 en0] & E0 & Q1 & _ & _ & Q4 & Q5). simpl in Q1. subst t0.
      assert (¬ idle en0.1.1) as Hid0.
      { destruct (decide (ech o ∈ K)) as [Hk|Hk]; [exact (proj1 (Q5 Hk))|]. specialize (Q4 Hk). injection Q4 as Q4. by rewrite <-Q4. }
      destruct (lkΞ _ _ E0) as [B|B].
      + destruct (hk_busy Hk1 o i en0 B Hid0) as (e & α & e' & He & Hs). exists e, α, e'. split; [by apply lookup_union_Some_l|done].
      + destruct (hk_busy Hk2 o i en0 B Hid0) as (e & α & e' & He & Hs). exists e, α, e'.
        split; [apply lookup_union_Some_r; [exact HMd|done]|done].
  Qed.

  Lemma hready_comp N : cm = Some N → hready W1 qc (hforget K (Ξ1 ∪ Ξ2)).
  Proof.
    intros Hcm s o W Nl k en Ek Nk Nid.
    destruct (redexC N s o Hcm W Nl) as (eno & Eo & Lo & Q1o & Q2o).
    assert (hpt (hforget K (Ξ1 ∪ Ξ2)) o = eno.1.2) as Hp.
    { unfold hpt. rewrite lookup_hforget, Eo. simpl.
      destruct (decide (ech o ∈ K)) as [Hk|Hk]; [rewrite decide_False by (by apply Lo)|]; done. }
    rewrite Hp. destruct (lkC _ _ Ek) as ([t0 en0] & E0 & Q1 & Q2 & _ & Q4 & Q5). simpl in Q1, Q2. subst t0. rewrite Q2.
    assert (¬ idle en0.1.1) as Nid0.
    { destruct (decide (ech k ∈ K)) as [Hk|Hk]; [exact (proj1 (Q5 Hk))|]. specialize (Q4 Hk). injection Q4 as Q4. by rewrite <-Q4. }
    pose proof W as (e & σ & e' & He & Hst & Ho). destruct (lkq _ _ He) as [A|A].
    - pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as H1. pose proof H1 as (_ & Hr & _).
      assert (waits q1 s o) as W' by (by exists e, σ, e').
      destruct (Hr (waits_not_irred _ _ _ _ _ _ _ _ _ _ _ _ H1 W')) as [_ Hrd]. rewrite Hcm in Hrd.
      destruct (lkΞ _ _ E0) as [B|B].
      + pose proof (Q1o ltac:(by eapply elem_of_dom_2)) as Eo1.
        assert (¬ link_at q1 s) as Nl1 by (intros (e1 & os & e1' & E1 & S1); apply Nl; exists e1, os, e1'; split; [by apply lookup_union_Some_l|done]).
        pose proof (Hrd s o W' Nl1 k en0 B Nk Nid0) as R. unfold hpt in R. by rewrite Eo1 in R.
      + exfalso. destruct (hk_thread (hok2 N Hcm) k s en0 B) as [? ?]. apply (nd12 s); by eapply elem_of_dom_2.
    - pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as H2. pose proof H2 as (_ & Hr & _).
      assert (waits q2 s o) as W' by (by exists e, σ, e').
      destruct (Hr (waits_not_irred _ _ _ _ _ _ _ _ _ _ _ _ H2 W')) as [_ Hrd]. rewrite Hcm in Hrd.
      destruct (lkΞ _ _ E0) as [B|B].
      + exfalso. destruct (hk_thread (hok1 N Hcm) k s en0 B) as [? ?]. apply (nd12 s); by eapply elem_of_dom_2.
      + pose proof (Q2o ltac:(by eapply elem_of_dom_2)) as Eo2.
        assert (¬ link_at q2 s) as Nl1.
        { intros (e1 & os & e1' & E1 & S1). apply Nl. exists e1, os, e1'. split; [apply lookup_union_Some_r; [exact HMd|done]|done]. }
        pose proof (Hrd s o W' Nl1 k en0 B Nk Nid0) as R. unfold hpt in R. by rewrite Eo2 in R.
  Qed.
End held.
