(** * P-Connect, offers of the composite on interface ends (on held ends)

    An offer of the composite is an offer of the side of its thread on an
    interface end. The side's clause gives its successor and its held
    ends; the composite's held ends are those with the other side's
    unchanged ([hnext_frame]). The lemmas are stated for an acting side
    A and a passive side B ([offers]); compat/ConnectExtMsg.v
    instantiates them with A = q1 and with A = q2. Close, select, branch
    and link change the interface of side A only. *)

From GV Require Export compat.ConnectLink compat.ConnectSendEnv.
From GV Require Import compat.Blind.

Lemma qconn_comm (q1 q2 : config) K : q1.2 ##ₘ q2.2 → qconn q1 q2 K = qconn q2 q1 K.
Proof. intros H. unfold qconn. f_equal; [clear; set_solver|by apply map_union_comm]. Qed.

Lemma conn_del_iface1 Σ1 ΣC C1 Σ2 ΣD C2 o :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → conn (delete o Σ1) ΣC C1 Σ2 ΣD C2.
Proof.
  intros [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (chans_of (delete o Σ1) ⊆ chans_of Σ1) as Hs by (apply chans_of_mono; rewrite dom_delete_L; set_solver).
  constructor; try done.
  - by apply map_disjoint_delete_l.
  - apply (pfree_sub _ Σ1); [rewrite dom_delete_L; set_solver|done].
  - clear -Hs H12. set_solver.
  - clear -Hs H1C. set_solver.
  - clear -Hs HC1. set_solver.
  - clear -Hs HC2. set_solver.
Qed.

(** The steps of an offer. *)
Lemma off_inv (q : config) i σ q' : istep q (EvOffer i σ) q' →
  ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q' = (q.1 ∖ sentc σ, <[i := e']> q.2).
Proof. intros H. inversion H; subst. simpl. eauto 10. Qed.

(** An offer on ends outside K keeps the entries of K. *)
Lemma off_shD N C i σ (Ξ Ξ' : held) (K : gset chan) : hnext N C (EvOffer i σ) Ξ Ξ' →
  (∀ o, o ∈ sends σ → ech o ∉ K) → (∀ o, ech o ∈ K → ech o ∉ C) → hshD id K Ξ Ξ'.
Proof.
  intros Hnx HK HKC. destruct σ as [o w|o w|o|o b|o b|os]; simpl in Hnx, HK.
  - destruct Hnx as (S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & _ & _ & _ & Hl & Hq & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. apply hshD_filter.
    eapply hshD_trans; [by eapply hshD_hlow|]. apply (hshD_hreq _ _ C); [|exact Hq].
    intros k Hk. unfold id in Hk. by apply HKC.
  - done.
  - destruct Hnx as (Ξ1 & _ & Hl & ->). apply hshD_delete. by eapply hshD_hlow.
  - destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & _ & _ & Hl & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. by eapply hshD_hlow.
  - destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & _ & _ & Hl & ->).
    apply hshD_insert; [simpl; apply HK; clear; set_solver|]. by eapply hshD_hlow.
  - destruct Hnx as (o1 & o2 & _ & _ & _ & ->). apply hshD_delete, hshD_delete, hshD_refl.
Qed.

(** Helpers of the send and receive cases. *)
Local Notation fin := GV.compat.ConnectSplit.fin.
Definition mfin (Σ : senv) (Ψ : menv) : menv := filter (λ kv : cend * mentry, kv.1 ∈ dom Σ) Ψ.

Lemma mproj_mfin Σ Ψ : mproj (mfin Σ Ψ) = fin Σ (mproj Ψ).
Proof.
  apply map_eq. intros k. apply option_eq. intros v. unfold mproj, mfin.
  rewrite fin_lookup, !lookup_fmap, !fmap_Some. setoid_rewrite map_lookup_filter_Some. simpl.
  split; [intros (en & [E D] & ->); split; [by exists en|done]|intros [(en & E & ->) D]; by exists en].
Qed.

Lemma sub_K (C1 C2 K M K' : gset chan) : (C1 ∪ C2 ∪ K) ∖ M = (C1 ∖ M) ∪ C2 ∪ K' → (C1 ∖ M) ## K' → C2 ## K' → K' ⊆ K.
Proof. set_solver. Qed.

Lemma hsub3 (ΞA ΞB : held) (X Y Z : menv) : dom ΞA ## dom ΞB → X ⊆ hview ΞA → Y ⊆ hview ΞA → Z ⊆ hview ΞB →
  X ∪ (Y ∪ Z) ⊆ hview (ΞA ∪ ΞB).
Proof.
  intros Hd HX HY HZ. unfold hview. rewrite map_fmap_union.
  assert (snd <$> ΞA ##ₘ snd <$> ΞB) as Hd' by (apply map_disjoint_dom; rewrite !dom_fmap_L; done).
  apply map_union_least; [etransitivity; [exact HX|by apply map_union_subseteq_l]|].
  apply map_union_least; [etransitivity; [exact HY|by apply map_union_subseteq_l]|].
  etransitivity; [exact HZ|by apply map_union_subseteq_r].
Qed.

Lemma chans_of_insert_dom (Σ : senv) o v : o ∈ dom Σ → chans_of (<[o := v]> Σ) = chans_of Σ.
Proof. intros Ho. unfold chans_of. rewrite dom_insert_L. f_equal. clear -Ho. set_solver. Qed.

(** A decrement of a union whose second part has other holders. *)
Lemma hlow_split i X (Ξa Ξb Ξq : held) : hlow i X (Ξa ∪ Ξb) Ξq → (∀ o he, Ξb !! o = Some he → he.1 ≠ i) →
  dom Ξa ## dom Ξb → ∃ Ξqa, hlow i X Ξa Ξqa ∧ Ξq = Ξqa ∪ Ξb.
Proof.
  intros (Hd & Hk & Hdec) Hb Hdj.
  assert (∀ o he, Ξb !! o = Some he → Ξq !! o = Some he) as Kb.
  { intros o he E. apply Hk; [|left; by apply (Hb o)]. rewrite lookup_union_r; [done|].
    apply not_elem_of_dom. intros A. apply (Hdj o A). by eapply elem_of_dom_2. }
  exists (filter (λ kv : cend * hentry, kv.1 ∈ dom Ξa) Ξq). split; [unfold hlow; split_and!|].
  - apply set_eq. intros k. rewrite elem_of_dom. split.
    + intros [v Hv]. apply map_lookup_filter_Some in Hv as [_ Hv]. done.
    + intros Hka. assert (k ∈ dom Ξq) as Hkq by (rewrite Hd, dom_union_L; clear -Hka; set_solver).
      apply elem_of_dom in Hkq as [v Hv]. exists v. by apply map_lookup_filter_Some.
  - intros o he E Hc. apply map_lookup_filter_Some. split; [|by eapply elem_of_dom_2].
    apply Hk; [by apply lookup_union_Some_l|done].
  - intros o en E HoX HoM. destruct (Hdec o en (lookup_union_Some_l _ _ _ _ E) HoX HoM) as [A B]. split.
    + intros Hid. apply map_lookup_filter_Some. split; [by apply A|by eapply elem_of_dom_2].
    + intros Hid. destruct (B Hid) as (a' & E' & Ha). exists a'. split; [|done].
      apply map_lookup_filter_Some. split; [done|by eapply elem_of_dom_2].
  - apply map_eq. intros k. rewrite lookup_union. destruct (decide (k ∈ dom Ξa)) as [Ka|Ka].
    + destruct (Ξq !! k) as [v|] eqn:Eq.
      * rewrite (map_lookup_filter_Some_2 _ _ _ _ Eq) by done. by destruct (Ξb !! k).
      * exfalso. apply not_elem_of_dom in Eq. rewrite Hd, dom_union_L in Eq. clear -Eq Ka. set_solver.
    + assert (filter (λ kv : cend * hentry, kv.1 ∈ dom Ξa) Ξq !! k = None) as ->.
      { apply map_lookup_filter_None. right. intros ? _. done. }
      destruct (Ξb !! k) as [he|] eqn:Eb; simpl; [by rewrite (Kb k he Eb)|].
      apply not_elem_of_dom. rewrite Hd, dom_union_L. apply not_elem_of_union. split; [done|by apply not_elem_of_dom].
Qed.

Section offers.
  #[local] Set Default Proof Using "All".
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T TA TB : ty) (X : mprel).
  Context (ΞA ΞB : held) (ΣA ΣCA ΣB ΣDB : senv) (qA qB : config).
  Context (Hn : olt ozero n) (HTA : tfree TA).
  Context (HA : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W1 ΞA TA qA).
  Context (Hm : hconn cm ΞA qA ΞB qB ΣA ΣCA ΣB ΣDB).
  Context (hokB : ∀ N, cm = Some N → hok N TB qB ΞB).
  Context (Comp : ∀ c ΞA' qA' ΣA' ΣCA' ΣB' ΣDB', mat_cost_P n c (Pm κ cm) X W1 ΞA' TA qA' →
     hconn cm ΞA' qA' ΞB qB ΣA' ΣCA' ΣB' ΣDB' →
     mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (ΞA' ∪ ΞB) T (qconn qA' qB (chans_of ΣCA'))).
  Context (CompL : ∀ j ΞA' qA' ΣA' ΣCA' ΣB' ΣDB', olt j n → Pm κ cm j W1 ΞA' TA qA' →
     hconn cm ΞA' qA' ΞB qB ΣA' ΣCA' ΣB' ΣDB' → Pm κ cm j W1 (ΞA' ∪ ΞB) T (qconn qA' qB (chans_of ΣCA'))).
  Local Abbreviation K := (chans_of ΣCA).
  Local Abbreviation qc := (qconn qA qB (chans_of ΣCA)).

  Local Lemma Hc : conn ΣA ΣCA qA.1 ΣB ΣDB qB.1.
  Proof. exact (hc_conn _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma EA : mproj (hifc qA.1 ΞA) = ΣA ∪ ΣCA.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma EB : mproj (hifc qB.1 ΞB) = ΣB ∪ ΣDB.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : qA.2 ##ₘ qB.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom ΞA ## dom ΞB.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Ec : mproj (hifc qc.1 (ΞA ∪ ΞB)) = ΣA ∪ ΣB.
  Proof. exact (hc_iface _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hcutA N : cm = Some N → hcut N K ΞA ΞB.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma hokA N : cm = Some N → hok N TA qA ΞA.
  Proof. intros Hcm. pose proof HA as (_ & _ & H & _). by rewrite Hcm in H. Qed.

  (** The other side's entries have other holders. *)
  Local Lemma othB N i : cm = Some N → i ∈ dom qA.2 → ∀ o he, ΞB !! o = Some he → he.1 ∉ ({[i]} : gset nat).
  Proof.
    intros Hcm Hi o [t en] E Ht. apply elem_of_singleton in Ht. simpl in Ht. subst t.
    pose proof (hk_thread (hokB N Hcm) o i en E) as Hs. apply elem_of_dom in Hs.
    pose proof HMd as HM. apply map_disjoint_dom in HM. by apply (HM i).
  Qed.

  Local Lemma lkA o sx fm : hifc qA.1 ΞA !! o = Some (sx, fm) → (ΣA ∪ ΣCA) !! o = Some sx.
  Proof. intros H. rewrite <-EA. unfold mproj. by rewrite lookup_fmap, H. Qed.

  (** An interface end of the side is one of the composite with the same entry. *)
  Local Lemma hifc_lk o en : hifc qA.1 ΞA !! o = Some en → ech o ∉ qc.1 → hifc qc.1 (ΞA ∪ ΞB) !! o = Some en.
  Proof.
    intros H Ho. unfold hifc in H |- *. apply map_lookup_filter_Some in H as [H _].
    apply map_lookup_filter_Some. split; [|done].
    unfold hview in H |- *. rewrite lookup_fmap in H |- *. rewrite lookup_union.
    destruct (ΞA !! o) as [he|] eqn:E; [|done]. simpl in H |- *.
    destruct (ΞB !! o) eqn:E'; [|done]. exfalso. apply (Hdis o); by eapply elem_of_dom_2.
  Qed.

  Local Lemma not_K o sx fm : hifc qA.1 ΞA !! o = Some (sx, fm) → ech o ∉ qc.1 → ΣA !! o = Some sx ∧ o ∈ dom ΣA.
  Proof.
    intros H Ho. pose proof (lkA _ _ _ H) as L. destruct (lookup_1C _ _ _ _ L) as [[A B]|[A B]]; [done|].
    exfalso. apply Ho. simpl. apply elem_of_union_r. by apply elem_of_chans_of.
  Qed.

  Local Lemma sub_off i σ e e' : qA.2 !! i = Some e → tstep e (LSess σ) e' → subjs σ ## qc.1 →
    istep qA (EvOffer i σ) (qA.1 ∖ sentc σ, <[i := e']> qA.2).
  Proof.
    intros Hi He Hs. rewrite (surjective_pairing qA) at 1. eapply p_act_session; [exact Hi|exact He|].
    simpl in Hs. clear -Hs. set_solver.
  Qed.

  Local Lemma side_A i e : (qA.2 ∪ qB.2) !! i = Some e → i ∈ dom qA.2 → qA.2 !! i = Some e.
  Proof.
    intros H Hi. apply lookup_union_Some_raw in H as [H|[Hn' H]]; [done|].
    exfalso. apply elem_of_dom in Hi as [? ?]. congruence.
  Qed.

  Local Lemma qc_ins i e' (C : gset chan) : C = qA.1 →
    (qc.1, <[i := e']> qc.2) = qconn (C, <[i := e']> qA.2) qB K.
  Proof. intros ->. unfold qconn. simpl. by rewrite insert_union_l. Qed.

  Local Lemma frameB N i σ ΞA' : cm = Some N → i ∈ dom qA.2 → hnext N qA.1 (EvOffer i σ) ΞA ΞA' →
    hnext N qc.1 (EvOffer i σ) (ΞA ∪ ΞB) (ΞA' ∪ ΞB).
  Proof.
    intros Hcm Hi Hnx. apply (hnext_frame N qA.1); [simpl; clear; set_solver|done|exact Hdis| |intros; discriminate|intros; discriminate].
    exact (othB N i Hcm Hi).
  Qed.

  (** The cut channels are not restricted in side A. *)
  Local Lemma K_notA o : ech o ∈ K → ech o ∉ qA.1.
  Proof.
    intros Ho. apply chans_of_elem in Ho as (u & Hu & Eu). pose proof (cls_C _ _ _ _ _ _ Hc u Hu) as P.
    rewrite <-Eu. tauto.
  Qed.

  Local Lemma hcut_off N i σ ΞA' : cm = Some N → hnext N qA.1 (EvOffer i σ) ΞA ΞA' → subjs σ ## qc.1 →
    hcut N K ΞA' ΞB.
  Proof.
    intros Hcm Hnx Hs. apply (hcut_shD N K ΞA ΞA' ΞB); [|exact (hcutA N Hcm)].
    apply (off_shD N qA.1 i σ); [done| |exact K_notA]. intros o Ho Hk. apply (Hs (ech o)); [|simpl; clear -Hk; set_solver].
    destruct σ; simpl in Ho |- *; try (apply elem_of_singleton in Ho; subst; clear; set_solver).
    by apply elem_of_map_2.
  Qed.

  (** An end of A whose dual end is held by B is a cut end. *)
  Local Lemma cut_of o : o ∈ dom ΞA → edual o ∈ dom ΞB → ech o ∈ K.
  Proof.
    intros DA DB. destruct (decide (ech o ∈ K)) as [|NK]; [done|exfalso].
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o DA) as [A|[A|A]]; [| |done];
      destruct (hc_ch2 _ _ _ _ _ _ _ _ _ Hm (edual o) DB) as [B|[B|B]]; rewrite ech_edual in B;
      clear -A B NK HCC HC1 HC2 H12 H1C H2C; set_solver.
  Qed.

  (** Q-Close of the composite. *)
  Lemma off_close i o q' : istep qc (EvOffer i (SClose o)) q' → i ∈ dom qA.2 →
    mq_close κ cm n (Pm κ cm) (Pm κ cm n) W1 (ΞA ∪ ΞB) T qc i o q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & CA & _)).
    destruct (CA i o _ HstA) as (S0 & x & fm & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (delete o ΣA) ΣCA ΣB ΣDB) as Hc'.
    { split_and!.
      - change (mproj (hifc qA.1 ΞA') = delete o ΣA ∪ ΣCA). rewrite Hif, EA, delete_union, (delete_id ΣCA o); [done|by apply not_elem_of_dom].
      - exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
        apply elem_of_dom_2 in Hi. clear -HM Hi. set_solver.
      - apply conn_del_iface1, Hc.
      - apply cnt_intro. intros N Hcm. exact (hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub). }
    exists S0, x, fm, (ΞA' ∪ ΞB). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Ec.
      rewrite delete_union, (delete_id ΣB o); [done|by apply not_elem_of_dom].
    - apply cnt_intro. intros N Hcm. apply (frameB N); [done|done|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Select and Q-Branch of the composite. *)
  Local Lemma choice_hconn i e' o ΞA' v : hifc qA.1 ΞA !! o ≠ None → ech o ∉ qc.1 → qA.2 !! i ≠ None →
    mproj (hifc qA.1 ΞA') = <[o := v]> (mproj (hifc qA.1 ΞA)) →
    cnt cm (λ N, hcut N K ΞA' ΞB) →
    hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (<[o := v]> ΣA) ΣCA ΣB ΣDB.
  Proof.
    intros Lo Ho Hi Hif Hk. destruct (hifc qA.1 ΞA !! o) as [[sx fm]|] eqn:L; [|done].
    destruct (not_K _ _ _ L Ho) as [LoA Do]. split_and!.
    - change (mproj (hifc qA.1 ΞA') = <[o := v]> ΣA ∪ ΣCA). rewrite Hif, EA. by rewrite insert_union_l.
    - exact EB.
    - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
      destruct (qA.2 !! i) eqn:Ei; [|done]. apply elem_of_dom_2 in Ei. clear -HM Ei. set_solver.
    - apply conn_retype1; [exact Hc|done].
    - exact Hk.
  Qed.

  Lemma off_select i o b q' : istep qc (EvOffer i (SSel o b)) q' → i ∈ dom qA.2 →
    mq_select κ cm n (Pm κ cm) (Pm κ cm n) W1 (ΞA ∪ ΞB) T qc i o b q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & CA & _)).
    destruct (CA i o b _ HstA) as (S0 & x & fm & S1 & S2 & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    pose proof (choice_hconn i e' o ΞA' (bsel b S1 S2, sel_pt x b) ltac:(by rewrite Lo) Ho ltac:(by rewrite Hi) Hif
      (cnt_intro _ _ (λ N Hcm, hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub))) as Hc'.
    exists S0, x, fm, S1, S2, (ΞA' ∪ ΞB). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Ec. by rewrite insert_union_l.
    - apply cnt_intro. intros N Hcm. apply (frameB N); [done|done|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  Lemma off_branch i o b q' : istep qc (EvOffer i (SBra o b)) q' → i ∈ dom qA.2 →
    mq_branch κ cm n (Pm κ cm) (Pm κ cm n) W1 (ΞA ∪ ΞB) T qc i o b q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & _ & CA & _)).
    destruct (CA i o b _ HstA) as (S0 & x & fm & S1 & S2 & ΞA' & Lo & Uo & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & _).
    pose proof (choice_hconn i e' o ΞA' (bsel b S1 S2, bra_pt x b) ltac:(by rewrite Lo) Ho ltac:(by rewrite Hi) Hif
      (cnt_intro _ _ (λ N Hcm, hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx) Hsub))) as Hc'.
    exists S0, x, fm, S1, S2, (ΞA' ∪ ΞB). split_and!.
    - by apply hifc_lk.
    - done.
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Ec. by rewrite insert_union_l.
    - apply cnt_intro. intros N Hcm. apply (frameB N); [done|done|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Link of the composite. *)
  Lemma off_link i os q' : istep qc (EvOffer i (SLink os)) q' → i ∈ dom qA.2 →
    mq_link κ cm n (Pm κ cm) (Pm κ cm n) W1 (ΞA ∪ ΞB) T qc i os q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    pose proof HA as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & CA)).
    destruct (CA i os _ HstA) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & ΞA' & -> & Ne & L1 & L2 & Hs12 & Hif & Hnx & A).
    cbn [sentc] in Hif, A |- *. rewrite difference_empty_L in Hif, A |- *. cbn [fst] in Hif.
    cbn [subjs] in Hsub. rewrite set_map_union_L, !set_map_singleton_L in Hsub.
    assert (ech o1 ∉ qc.1) as Ho1 by (intros H; apply (Hsub (ech o1)); [apply elem_of_union; left; apply elem_of_singleton; done|exact H]).
    assert (ech o2 ∉ qc.1) as Ho2 by (intros H; apply (Hsub (ech o2)); [apply elem_of_union; right; apply elem_of_singleton; done|exact H]).
    destruct (not_K _ _ _ L1 Ho1) as [L1A D1]. destruct (not_K _ _ _ L2 Ho2) as [L2A D2].
    pose proof (cls_1 _ _ _ _ _ _ Hc o1 D1) as (B1 & B2 & B3 & _).
    pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1' & B2' & B3' & _).
    assert (hconn cm ΞA' (qA.1, <[i := e']> qA.2) ΞB qB (delete o1 (delete o2 ΣA)) ΣCA ΣB ΣDB) as Hc'.
    { split_and!.
      - change (mproj (hifc qA.1 ΞA') = delete o1 (delete o2 ΣA) ∪ ΣCA). rewrite Hif, EA, !delete_union, (delete_id ΣCA o2), (delete_id ΣCA o1);
          [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
      - exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HM. apply map_disjoint_dom in HM.
        apply elem_of_dom_2 in Hi. clear -HM Hi. set_solver.
      - apply conn_del_iface1, conn_del_iface1, Hc.
      - apply cnt_intro. intros N Hcm. apply (hcut_off N i _ ΞA' Hcm (cnt_elim _ _ _ Hcm Hnx)).
        simpl. rewrite set_map_union_L, !set_map_singleton_L. exact Hsub. }
    exists o1, o2, S1, S2, x, fm1, fm2, (ΞA' ∪ ΞB). split_and!; [done|done|by apply hifc_lk|by apply hifc_lk|done| | |].
    - rewrite (qc_ins i e' qA.1 eq_refl), (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Ec.
      rewrite !delete_union, (delete_id ΣB o2), (delete_id ΣB o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
    - apply cnt_intro. intros N Hcm. apply (frameB N); [done|done|exact (cnt_elim _ _ _ Hcm Hnx)].
    - rewrite (qc_ins i e' qA.1 eq_refl). exact (Comp _ _ _ _ _ _ _ A Hc').
  Qed.

  (** Q-Send of the composite. *)
  Lemma off_send i o w q' : istep qc (EvOffer i (SSend o w)) q' → i ∈ dom qA.2 →
    mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (ΞA ∪ ΞB) T qc i o w q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & SA & _)).
    destruct (SA i o w _ HstA) as (S0 & x & fm & m & U & S & Ψv1 & Ψr1 & Θe1 & Σe1 & Ψout & ΞA' & Lo & Uo & Dvr & Edel
      & HΘ1 & Hss & HΨo & Hif & Hcnt & AV & AP).
    cbn [sentc] in Hif, AP |- *. cbn [fst] in Hif.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & B4 & B5 & _).
    assert (fends w = dom (mproj Ψv1) ∪ dom Θe1) as HM.
    { rewrite <-dom_union_L, <-HΨo, dom_mproj. symmetry. exact (mat_cost_V_exact κ cm _ _ _ _ _ _ Hn AV). }
    assert (∀ o', o' ∈ dom Θe1 → ech o' ∈ qA.1) as HΘe by (intros o' Ho'; by apply HΘ1).
    assert (delete o (ΣA ∪ ΣCA) = mproj Ψv1 ∪ mproj Ψr1) as Edel' by (by rewrite <-EA, <-mproj_delete, Edel, mproj_union).
    rewrite EA in Hss.
    pose proof (proj1 (mdisj _ _) Dvr) as Dvr'.
    set (vo := (S, x⁺)).
    pose proof (snd_moved ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo (fends w) HΘ1 HM) as [HΘ HM'].
    pose proof (snd_chans ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hch.
    pose proof (snd_conn ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hcn.
    pose proof (snd_iface ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hifc.
    pose proof (snd_vr ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hvr.
    pose proof (snd_del ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hdel.
    pose proof (snd_payload ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hpay.
    pose proof (snd_split ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo) as Hspl.
    set (Σc := ΣA ∪ ΣB) in *.
    set (ΣDm := filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣDB) in *.
    set (E1 := <[o := vo]> (mproj Ψr1 ∪ Σe1)) in *.
    set (Σ' := <[o := vo]> ((fin Σc (mproj Ψr1) ∪ ΣB) ∪ (Σe1 ∪ ΣDm))) in *.
    set (ΨB := hifc qB.1 ΞB).
    assert (fin Σc (mproj ΨB) = ΣB) as FB.
    { unfold ΨB. rewrite EB. apply map_eq. intros k. apply option_eq. intros v. rewrite fin_lookup. split.
      - intros [L D]. apply lookup_union_Some_raw in L as [L|[_ L]]; [done|]. exfalso.
        pose proof (cls_D _ _ _ _ _ _ k Hc (elem_of_dom_2 _ _ _ L)) as (N1 & N2 & _).
        unfold Σc in D. rewrite dom_union_L in D. clear -D N1 N2. set_solver.
      - intros L. split; [by apply lookup_union_Some_l|]. unfold Σc. rewrite dom_union_L. apply elem_of_union_r. by eapply elem_of_dom_2. }
    set (qA' := (qA.1 ∖ fchans w, <[i := e']> qA.2) : config).
    assert (qA'.1 = qA.1 ∖ set_map ech (dom (mproj Ψv1) ∪ dom Θe1)) as EqA by (unfold qA', fchans; simpl; by rewrite HM).
    assert (chans_of (fout Σ' E1) ⊆ K) as HKs.
    { pose proof Hcn as [_ _ _ _ _ _ _ _ _ HCC' HC1' HC2']. clear -Hch HC1' HC2'.
      apply (sub_K qA.1 qB.1 K (set_map ech (dom (mproj Ψv1) ∪ dom Θe1))); [exact Hch| |]; clear Hch; set_solver. }
    assert (hconn cm ΞA' qA' ΞB qB (fin Σ' E1) (fout Σ' E1) (fin Σ' (ΣB ∪ ΣDB)) (fout Σ' (ΣB ∪ ΣDB))) as Hc'.
    { split_and!.
      - rewrite fin_fout. exact Hif.
      - rewrite fin_fout. exact EB.
      - unfold qA'. simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HMm. apply map_disjoint_dom in HMm.
        apply elem_of_dom_2 in Hi. clear -HMm Hi. set_solver.
      - rewrite EqA. exact Hcn.
      - apply cnt_intro. intros N Hcm. apply (hcut_mono N K); [exact HKs|].
        destruct (cnt_elim _ _ _ Hcm Hcnt) as (_ & Hnx & _). exact (hcut_off N i _ ΞA' Hcm Hnx Hsub). }
    assert ((qc.1 ∖ fchans w, <[i := e']> qc.2) = qconn qA' qB (chans_of (fout Σ' E1))) as Eq'.
    { unfold qconn. simpl. f_equal.
      - unfold fchans. rewrite HM. exact Hch.
      - by rewrite insert_union_l. }
    exists S0, x, fm, m, U, S, (mfin Σc Ψv1), (mfin Σc Ψr1 ∪ mfin Σc ΨB), (fout Σc (mproj Ψv1) ∪ Θe1), (Σe1 ∪ ΣDm), Ψout, (ΞA' ∪ ΞB).
    split_and!.
    - by apply hifc_lk.
    - done.
    - apply mdisj. rewrite mproj_union, !mproj_mfin, FB. exact Hvr.
    - apply (msub_eq _ _ (hview (ΞA ∪ ΞB))).
      + etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
      + apply hsub3; [exact Hdis| | |].
        * etransitivity; [apply map_filter_subseteq|]. etransitivity; [apply map_union_subseteq_l|]. rewrite <-Edel.
          etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
        * etransitivity; [apply map_filter_subseteq|]. etransitivity; [apply map_union_subseteq_r, Dvr|]. rewrite <-Edel.
          etransitivity; [apply delete_subseteq|apply map_filter_subseteq].
        * etransitivity; [apply map_filter_subseteq|apply map_filter_subseteq].
      + rewrite mproj_delete, Ec, !mproj_union, !mproj_mfin, FB. exact Hdel.
    - exact HΘ.
    - rewrite Ec. exact Hspl.
    - rewrite HΨo, mproj_mfin. symmetry. exact Hpay.
    - rewrite Eq', (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Hifc, mproj_union, !mproj_mfin, FB. done.
    - apply cnt_intro. intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hcnt) as (Hso & Hnx & Hssd). split_and!.
      + apply (hsend_out_frame qA.1); [simpl; clear; set_solver| |exact Hso].
        intros e0 he E0 Eh. apply (othB N i Hcm HiA e0 he E0). rewrite Eh. clear. set_solver.
      + apply (frameB N); [done|done|exact Hnx].
      + apply (snd_sub ΣA ΣCA ΣB ΣDB qA.1 qB.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss vo); [exact Hssd|].
        intros e0 S5 y5 S6 y6 L5 L6.
        pose proof (cls_C _ _ _ _ _ _ Hc e0 (elem_of_dom_2 _ _ _ L5)) as P.
        assert (mproj (hifc qA.1 ΞA) !! e0 = Some (S5, y5)) as M1.
        { rewrite EA. apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; tauto|done]. }
        assert (mproj (hifc qB.1 ΞB) !! edual e0 = Some (S6, y6)) as M2.
        { rewrite EB. apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; tauto|done]. }
        apply lookup_mproj_Some in M1 as [fm1 M1]. apply lookup_hifc_Some in M1 as [_ [t1 M1]].
        apply lookup_mproj_Some in M2 as [fm2 M2]. apply lookup_hifc_Some in M2 as [_ [t2 M2]].
        destruct (hcutA N Hcm e0 _ _ ltac:(apply elem_of_chans_of; by eapply elem_of_dom_2) M1 M2) as [_ Hp]. exact Hp.
    - exact AV.
    - rewrite Eq'. exact (Comp _ _ _ _ _ _ _ AP Hc').
  Qed.

  (** Q-Recv of the composite. *)
  Lemma off_recv i o w q' : istep qc (EvOffer i (SRecv o w)) q' → i ∈ dom qA.2 →
    mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 (ΞA ∪ ΞB) T qc i o w q'.
  Proof.
    intros Hst HiA. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & He & Hsub & ->).
    apply side_A in Hi; [|done]. pose proof (sub_off _ _ _ _ Hi He Hsub) as HstA.
    assert (ech o ∉ qc.1) as Ho by (simpl in Hsub; clear -Hsub; set_solver).
    pose proof HA as (_ & _ & _ & (_ & _ & RA & _)).
    destruct (RA i o w _ HstA) as (S0 & x & fm & m & U & S & Lo & Uo & Hpay & AR).
    cbn [sentc] in AR |- *. rewrite difference_empty_L in AR |- *.
    destruct (not_K _ _ _ Lo Ho) as [LoA Do].
    pose proof (cls_1 _ _ _ _ _ _ Hc o Do) as (B1 & B2 & B3 & B4 & B5 & _).
    exists S0, x, fm, m, U, S. split_and!; [by apply hifc_lk|done| |].
    { apply cnt_intro. intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hpay) as [Ξa Hl].
      exists (Ξa ∪ ΞB). apply hlow_frame; [done|]. intros o' he E Eh. apply (othB N i Hcm HiA o' he E). rewrite Eh. clear. set_solver. }
    intros j Ψin Ξ' Hj Hdj Hok Hif' Hcnt HV.
    set (vS := (S, x⁺)) in *.
    rewrite Ec in Hok, Hif' |- *. rewrite insert_union_l in Hok, Hif' |- *.
    pose proof (conn_retype1 _ _ _ _ _ _ o vS Hc Do) as Hc1.
    set (Θ2 := mproj Ψin) in *.
    assert (set_map ech (dom Θ2) ## qA.1 ∪ qB.1 ∪ K) as HΘ by (unfold Θ2; rewrite dom_mproj; exact Hdj).
    pose proof (rcv_ok1 _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hok1.
    pose proof (rcv_conn _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hcn.
    pose proof (rcv_iface _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hifc.
    pose proof (rcv_chans _ ΣCA ΣB ΣDB qA.1 qB.1 Hc1 Θ2 HΘ Hok) as Hch.
    set (E1 := recv_env (<[o := vS]> ΣA ∪ ΣCA) Θ2) in *.
    set (Σ' := recv_env (<[o := vS]> ΣA ∪ ΣB) Θ2) in *.
    set (RB1 := closed (<[o := vS]> ΣA ∪ ΣCA) Θ2).
    assert (<[o := vS]> (mproj (hifc qA.1 ΞA)) = <[o := vS]> ΣA ∪ ΣCA) as EA' by (by rewrite EA, insert_union_l).
    assert (set_map ech (dom Ψin) ## qA.1) as HdjA by (clear -Hdj; simpl in Hdj; set_solver).
    (* Ψin is fresh for the composite *)
    assert (∀ k, k ∈ dom Ψin → k ∉ dom ΞA ∧ k ∉ dom ΞB) as Fr.
    { intros k Hk. assert (ech k ∉ qc.1) as Hk1 by (intros C; apply (Hdj (ech k)); [by apply elem_of_map_2|done]).
      assert (k ∉ dom (<[o := vS]> ΣA ∪ ΣB)) as Hk2 by (apply Hok; unfold Θ2; by rewrite dom_mproj).
      rewrite dom_union_L, dom_insert_L in Hk2. split; intros D.
      - destruct (held_restr_or_ifc qA.1 ΞA k D) as [R|R]; [apply Hk1; simpl; clear -R; set_solver|].
        rewrite EA, dom_union_L in R. apply elem_of_union in R as [R|R]; [clear -R Hk2; set_solver|].
        apply Hk1. simpl. apply elem_of_union_r. by apply elem_of_chans_of.
      - destruct (held_restr_or_ifc qB.1 ΞB k D) as [R|R]; [apply Hk1; simpl; clear -R; set_solver|].
        rewrite EB, dom_union_L in R. apply elem_of_union in R as [R|R]; [clear -R Hk2; set_solver|].
        apply Hk1. simpl. apply elem_of_union_r. rewrite <-(hc_KD _ _ _ _ _ _ _ _ _ Hm). by apply elem_of_chans_of. }
    (* side A's held ends after the receive *)
    assert (∃ ΞA', mproj (hifc (qA.1 ∪ RB1) ΞA') = E1 ∧
       cnt cm (λ N, mwf Ψin ∧ (∀ o' en, Ψin !! o' = Some en → fle en.2.2 N) ∧
                    mrecv_ok N (<[o := ((S, x⁺), (fm.2, fm.2))]> (hview ΞA)) Ψin ∧ hrecv i o Ψin ΞA ΞA') ∧
       (∀ N, cm = Some N → Ξ' = ΞA' ∪ ΞB ∧ hcut N (chans_of (fout Σ' E1)) ΞA' ΞB)) as (ΞA' & HifA & HcntA & HΞ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - exists (hlift E1). split; [|split; [by rewrite Hcm|intros N' E; rewrite Hcm in E; discriminate]].
        apply mproj_hifc_hlift. unfold E1, RB1. apply recv_env_chans; [exact Hok1| |].
        + rewrite chans_of_union, chans_of_insert_dom by done. pose proof Hc as [_ _ _ _ _ _ _ _ _ _ HC1 _]. clear -HC1. set_solver.
        + unfold Θ2. rewrite dom_mproj. clear -HdjA. set_solver.
      - destruct (cnt_elim _ _ _ Hcm Hcnt) as (Hw & Hcap & Hmr & Hrv).
        destruct Hrv as (S0' & x' & a & m' & ξ' & U' & S' & Ξq & L & Uf & HL & EΞq & EΞ').
        destruct (hlow_split i {[o]} ΞA ΞB Ξq HL) as (Ξqa & HLa & ->); [|exact Hdis|].
        { intros o' he E Eh. apply (othB N i Hcm HiA o' he E). rewrite Eh. clear. set_solver. }
        assert (Ξqa = hlmax i {[o]} ΞA) as EΞqa.
        { apply map_eq. intros k. unfold hlmax. rewrite map_lookup_imap.
          destruct (ΞA !! k) as [he|] eqn:LA0.
          - assert (is_Some (Ξqa !! k)) as [hq Hq].
            { apply elem_of_dom. rewrite (hlow_dom _ _ _ _ HLa). by eapply elem_of_dom_2. }
            rewrite Hq. pose proof (lookup_union_Some_l Ξqa ΞB k hq Hq) as U0.
            rewrite EΞq in U0. unfold hlmax in U0. rewrite map_lookup_imap, (lookup_union_Some_l ΞA ΞB k he LA0) in U0.
            simpl in U0 |- *. by rewrite U0.
          - apply not_elem_of_dom. rewrite (hlow_dom _ _ _ _ HLa). by apply not_elem_of_dom. }
        assert (ΞA !! o = Some (i, ((S0', x'), (a, m')))) as LA.
        { apply lookup_union_Some_raw in L as [L|[N0 L]]; [done|]. exfalso.
          unfold hifc in Lo. apply map_lookup_filter_Some in Lo as [Lo0 _]. rewrite lookup_hview, N0 in Lo0. done. }
        assert (hifc qA.1 ΞA !! o = Some ((S0', x'), (a, m'))) as LoA'.
        { unfold hifc. apply map_lookup_filter_Some. split; [by rewrite lookup_hview, LA|]. simpl. intros C. apply Ho. simpl. clear -C. set_solver. }
        rewrite Lo in LoA'. injection LoA' as <- <- Efm. subst fm.
        set (ΞA' := <[o := (i, ((S', x⁺), (m', m')))]> Ξqa ∪ ((λ en : mentry, (i, en)) <$> Ψin)).
        assert (hrecv i o Ψin ΞA ΞA') as HrA by (exists S0, x, a, m', ξ', U', S', Ξqa; split_and!; done).
        exists ΞA'. split_and!.
        + unfold E1, RB1. rewrite <-EA'. eapply (hrecv_env i o Ψin ΞA ΞA' qA.1 S0 x (a, m') m U S); [exact LA|exact Uo| |exact HrA|exact HdjA|change (matches (<[o := vS]> (mproj (hifc qA.1 ΞA))) Θ2); rewrite EA'; exact Hok1].
          intros C. apply Ho. simpl. clear -C. set_solver.
        + rewrite Hcm. split_and!; [done|done| |done].
          intros o' en en' E1' E2'. apply (Hmr o' en en' E1').
          apply lookup_union_Some_raw in E2' as [E2'|[N2 E2']].
          * apply lookup_union_Some_l. destruct (decide (edual o' = o)) as [Eo|Ne]; [rewrite Eo in E2' |- *; by rewrite lookup_insert_eq in E2' |- *|].
            rewrite lookup_insert_ne in E2' |- * by (by apply not_eq_sym). rewrite lookup_hview in E2' |- *.
            rewrite lookup_union. destruct (ΞA !! edual o') eqn:EA0; [|done]. simpl in E2' |- *.
            destruct (ΞB !! edual o') eqn:EB0; [|done]. exfalso. apply (Hdis (edual o')); by eapply elem_of_dom_2.
          * apply lookup_union_Some_raw. right. split; [|done].
            assert (edual o' ∈ dom Ψin) as Dd by (by eapply elem_of_dom_2).
            destruct (Fr _ Dd) as [NA NB].
            assert (edual o' ≠ o) as Ne by (intros Eo; apply NA; rewrite Eo; by eapply elem_of_dom_2).
            rewrite lookup_insert_ne by (by apply not_eq_sym).
            rewrite lookup_hview, lookup_union, (not_elem_of_dom_1 _ _ NA), (not_elem_of_dom_1 _ _ NB). done.
        + intros N' E. rewrite Hcm in E. injection E as <-. split.
          * rewrite EΞ'. unfold ΞA'. rewrite insert_union_l, <-!(assoc_L (∪)). f_equal. apply map_union_comm.
            apply map_disjoint_dom. rewrite dom_fmap_L. intros k D1 D2. by apply (Fr k).
          * intros o' he he' _ F1 F2.
            destruct (decide (o' ∈ dom Ψin)) as [Din|Din].
            -- destruct (Fr _ Din) as [NA NB].
               assert (o' ≠ o) as Ne by (intros ->; apply NA; by eapply elem_of_dom_2).
               apply elem_of_dom in Din as [en Ein].
               unfold ΞA' in F1. rewrite lookup_arrive_r in F1.
               2:{ rewrite lookup_insert_ne by (by apply not_eq_sym). apply not_elem_of_dom.
                   rewrite (proj1 HLa). by apply not_elem_of_dom, not_elem_of_dom_1. }
               rewrite Ein in F1. simpl in F1. injection F1 as <-. simpl.
               apply (Hmr o' en he'.2 Ein). apply lookup_union_Some_l.
               assert (edual o' ≠ o) as Ne'.
               { intros Eo. apply (Hdis o); [|rewrite <-Eo; by eapply elem_of_dom_2]. by eapply elem_of_dom_2. }
               rewrite lookup_insert_ne by (by apply not_eq_sym). rewrite lookup_hview, lookup_union, F2.
               destruct (ΞA !! edual o') eqn:EA0; [|done]. exfalso. apply (Hdis (edual o')); by eapply elem_of_dom_2.
            -- unfold ΞA' in F1. rewrite lookup_arrive_l in F1 by (by apply not_elem_of_dom).
               destruct (decide (o' = o)) as [->|Ne].
               ++ exfalso. apply Ho. simpl. apply elem_of_union_r. apply cut_of; [by eapply elem_of_dom_2|by eapply elem_of_dom_2].
               ++ rewrite lookup_insert_ne in F1 by (by apply not_eq_sym).
                  assert (o' ∈ dom ΞA) as DA by (rewrite <-(proj1 HLa); by eapply elem_of_dom_2).
                  assert (ech o' ∈ K) as Ko' by (apply cut_of; [done|by eapply elem_of_dom_2]).
                  destruct (hshD_hlow id K i {[o]} ΞA Ξqa HLa o' he F1 Ko') as (he0 & E0 & Q1 & Q2).
                  pose proof (hcutA N Hcm o' he0 he' Ko' E0 F2) as [Ht Hs]. split; [by rewrite <-Q2|by rewrite <-Q1]. }
    rewrite <-EA' in Hok1. pose proof (AR j Ψin ΞA' Hj HdjA Hok1) as AR'.
    rewrite EA' in AR'. specialize (AR' HifA HcntA HV).
    assert (hconn cm ΞA' (qA.1 ∪ RB1, <[i := e']> qA.2) ΞB qB (fin Σ' E1) (fout Σ' E1) (fin Σ' (ΣB ∪ ΣDB)) (fout Σ' (ΣB ∪ ΣDB))) as Hc'.
    { split_and!.
      - rewrite fin_fout. exact HifA.
      - rewrite fin_fout. exact EB.
      - simpl. apply map_disjoint_dom. rewrite dom_insert_L. pose proof HMd as HMm. apply map_disjoint_dom in HMm.
        apply elem_of_dom_2 in Hi. clear -HMm Hi. set_solver.
      - exact Hcn.
      - apply cnt_intro. intros N Hcm. exact (proj2 (HΞ' N Hcm)). }
    pose proof (CompL j ΞA' (qA.1 ∪ RB1, <[i := e']> qA.2) _ _ _ _ (c_take_lt κ n j Hj) AR' Hc') as HL.
    assert (qconn (qA.1 ∪ RB1, <[i := e']> qA.2) qB (chans_of (fout Σ' E1)) =
      (qc.1 ∪ closed (<[o := vS]> ΣA ∪ ΣB) Θ2, <[i := e']> qc.2)) as Eq'.
    { unfold qconn. simpl. f_equal; [symmetry; exact Hch|by rewrite insert_union_l]. }
    pose proof (hc_iface _ _ _ _ _ _ _ _ _ Hc') as I1. rewrite Hifc in I1.
    pose proof (eq_rect _ (λ q, Pm κ cm j W1 (ΞA' ∪ ΞB) T q) HL _ Eq') as HL'.
    pose proof (eq_rect _ (λ q : config, mproj (hifc q.1 (ΞA' ∪ ΞB)) = Σ') I1 _ Eq') as I1'.
    destruct (cm_cases cm) as [Hcm|[N Hcm]].
    - rewrite Hcm in HL' |- *. eapply Pm_none_conv; [|exact HL'].
      apply senv_eqv_of_eq. etransitivity; [exact I1'|]. symmetry. exact Hif'.
    - rewrite (proj1 (HΞ' N Hcm)). exact HL'.
  Qed.
End offers.
