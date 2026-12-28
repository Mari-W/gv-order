(** * P-Connect, synchronizations across the cut (on held ends)

    A synchronization of the composite between a thread of q1 and one of
    q2 is an offer of each component on the two ends of a cut channel.
    The composite's update is the two components' updates side by side:
    each decrement acts on its own side, and at a message the receiver
    takes the sender's lowered entries ([hsend_out]). The levels below n
    compose by P-Connect below n ([sync_comp]). *)

From GV Require Export compat.ConnectSteps compat.ConnectMsg.
From GV Require Import compat.Blind.

(** ** Facts on the cut *)

Lemma chans_of_delete_pf (Σ : senv) o : pfree Σ → o ∈ dom Σ → chans_of (delete o Σ) = chans_of Σ ∖ {[ech o]}.
Proof.
  intros Hf Ho. unfold chans_of. rewrite dom_delete_L. apply set_eq. intros c. rewrite elem_of_difference, !elem_of_map.
  split.
  - intros (o' & -> & Ho'). apply elem_of_difference in Ho' as [Ho1 Ho2]. split; [eauto|].
    intros He%elem_of_singleton. apply ech_eq in He as [->| ->]; [set_solver|]. apply (Hf _ Ho). by rewrite edual_edual.
  - intros [(o' & -> & Ho') Hn]. exists o'. split; [done|]. apply elem_of_difference. split; [done|].
    intros ->%elem_of_singleton. by apply Hn, elem_of_singleton.
Qed.

Lemma conn_delete_s Σ1 ΣC C1 Σ2 ΣD C2 o : conn Σ1 ΣC C1 Σ2 ΣD C2 → o ∈ dom ΣC →
  conn Σ1 (delete o ΣC) C1 Σ2 (delete (edual o) ΣD) C2 ∧ chans_of (delete o ΣC) = chans_of ΣC ∖ {[ech o]}.
Proof.
  intros Hc Ho. pose proof Hc as [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (chans_of (delete o ΣC) = chans_of ΣC ∖ {[ech o]}) as HK by (by apply chans_of_delete_pf).
  split; [|done]. constructor.
  - by apply map_disjoint_delete_r.
  - by apply map_disjoint_delete_r.
  - split.
    + intros o'. rewrite !dom_delete_L, !elem_of_difference, Hcd, !elem_of_singleton.
      split; intros [? Hn]; split; try done; intros E; apply Hn; [by rewrite <-E, edual_edual|by rewrite E, edual_edual].
    + intros o' S x Hl. apply lookup_delete_Some in Hl as [Hne Hl]. destruct (Hct _ _ _ Hl) as (S' & ? & ?).
      exists S'. split; [|done]. rewrite lookup_delete_ne; [done|]. intros E. by apply Hne, edual_inj.
  - done.
  - done.
  - intros o' Ho'. rewrite !dom_delete_L in Ho' |- *. set_solver.
  - done.
  - rewrite HK. set_solver.
  - rewrite HK. set_solver.
  - done.
  - rewrite HK. set_solver.
  - rewrite HK. set_solver.
Qed.

Lemma hcut_mono K K' Ξ1 Ξ2 : K' ⊆ K → hcut K Ξ1 Ξ2 → hcut K' Ξ1 Ξ2.
Proof. intros HK H o he he' Ho. apply H. set_solver. Qed.

Lemma hcut_shD_r K Ξ1 Ξ2 Ξ2' : hshD id K Ξ2 Ξ2' → hcut K Ξ1 Ξ2 → hcut K Ξ1 Ξ2'.
Proof. intros Hs H. apply hcut_sym. apply (hcut_shD K Ξ2 Ξ2' Ξ1 Hs). by apply hcut_sym. Qed.

Lemma hlow_frame_l j X (Ξ1 Ξ2 Ξ2' : held) : hlow j X Ξ2 Ξ2' → (∀ o he, Ξ1 !! o = Some he → he.1 ≠ j) →
  dom Ξ1 ## dom Ξ2 → hlow j X (Ξ1 ∪ Ξ2) (Ξ1 ∪ Ξ2').
Proof.
  intros HL H1 Hd. assert (dom Ξ1 ## dom Ξ2') as Hd' by (by rewrite (hlow_dom _ _ _ _ HL)).
  rewrite !(map_union_comm Ξ1) by (by apply map_disjoint_dom). by apply hlow_frame.
Qed.

(** ** Composing the successors of a synchronization *)

Lemma sync_comp κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2
    (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2) c1 c2 Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' :
  c1 ≤ c_give κ + c_take κ → c2 ≤ c_give κ + c_take κ →
  mat_cost_P n c1 (Pm κ cm) X1 W1 Ξ1' T q1' → mat_cost_P n c2 (Pm κ cm) X2 W1 Ξ2' TUnit q2' →
  hconn cm Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
  mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (hforget (chans_of ΣC') (Ξ1' ∪ Ξ2')) T (qconn q1' q2' (chans_of ΣC')).
Proof.
  intros L1 L2 A1 A2 Hc'. split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ lv Hlv.
  assert (∀ c (X : mprel) U Ξ q, (∀ W Ξ T q, X W Ξ T q → Pm κ cm n W Ξ T q) → c ≤ c_give κ + c_take κ →
    mat_cost_P n c (Pm κ cm) X W1 Ξ U q → Pm κ cm lv W1 Ξ U q) as D.
  { intros c X U Ξ q XP Lc [A0 A]. assert (ole (oadd lv c) n) as Hl by (eapply ole_trans; [|exact Hlv]; apply oadd_mono_r; lia).
    destruct (decide (c = 0)) as [->|Hcz]; [|by apply A].
    rewrite oadd_0 in Hl. eapply Pm_down; [exact Hl|]. by apply XP, A0. }
  apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC lv W1 (sync_lt κ lv n Hlv) Ξ1' Ξ2' q1' q2' Σ1' ΣC' Σ2' ΣD').
  - exact (D c1 X1 T Ξ1' q1' (cc_X1P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) L1 A1).
  - exact (D c2 X2 TUnit Ξ2' q2' (cc_X2P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) L2 A2).
  - exact Hc'.
Qed.

Lemma hlow_holder i X (Ξ Ξ' : held) o he : hlow i X Ξ Ξ' → Ξ' !! o = Some he → ∃ he0, Ξ !! o = Some he0 ∧ he0.1 = he.1.
Proof.
  intros HL E. destruct he as [t en]. destruct (decide (t = i)) as [->|Nt].
  - assert (o ∈ dom Ξ) as [he0 E0]%elem_of_dom by (rewrite <-(hlow_dom _ _ _ _ HL); by eapply elem_of_dom_2).
    destruct (decide (he0.1 = i)) as [Ht|Ht]; [by exists he0|].
    destruct HL as (_ & Hk & _). rewrite (Hk o he0 E0 (or_introl Ht)) in E. injection E as E'. rewrite E' in Ht. by simpl in Ht.
  - exists (t, en). split; [|done]. exact (hlow_other i t X Ξ Ξ' o en (not_eq_sym Nt) HL E).
Qed.


Lemma hlow_swap i j X Y (Ξ Ξa Ξb : held) : i ≠ j → hlow j Y Ξ Ξa → hlow i X Ξa Ξb →
  ∃ Ξa', hlow i X Ξ Ξa' ∧ hlow j Y Ξa' Ξb.
Proof.
  intros Nij (Da & Ka & Ha) (Db & Kb & Hb).
  set (Ξa' := map_imap (λ (o : cend) (he : hentry), Some (if decide (he.1 = i) then default he (Ξb !! o) else he)) Ξ).
  assert (∀ o, Ξa' !! o = (λ he : hentry, if decide (he.1 = i) then default he (Ξb !! o) else he) <$> Ξ !! o) as L.
  { intros o. unfold Ξa'. rewrite map_lookup_imap. by destruct (Ξ !! o). }
  assert (dom Ξa' = dom Ξ) as D.
  { apply set_eq. intros o. rewrite !elem_of_dom, L. destruct (Ξ !! o); simpl; split; intros [? ?]; eauto; done. }
  assert (∀ o he, Ξ !! o = Some he → he.1 = i → Ξa !! o = Some he) as Ki.
  { intros o he E Ht. apply (Ka o he E). left. by rewrite Ht. }
  assert (∀ o he, Ξ !! o = Some he → he.1 = i → ∃ he', Ξb !! o = Some he') as Si.
  { intros o he E Ht. apply elem_of_dom. rewrite Db, Da. by eapply elem_of_dom_2. }
  exists Ξa'. split; split_and!.
  - exact D.
  - intros o he E Hc. rewrite L, E. simpl. case_decide as Ht; [|done].
    destruct Hc as [Hc|Hc]; [done|]. rewrite (Kb o he (Ki o he E Ht) (or_intror Hc)). done.
  - intros o en E Ho _. rewrite L, E. simpl. rewrite decide_True by done.
    destruct (Hb o en (Ki o _ E eq_refl) Ho (not_elem_of_empty _)) as [A B]. split.
    + intros Hid. by rewrite (A Hid).
    + intros Hid. destruct (B Hid) as (a' & E' & Ha'). exists a'. by rewrite E'.
  - by rewrite Db, Da, D.
  - intros o he E Hc. rewrite L in E. apply fmap_Some in E as (he0 & E0 & ->). case_decide as Ht.
    + destruct (Si o he0 E0 Ht) as [he' E']. rewrite E'. simpl. done.
    + assert (Ξa !! o = Some he0) as A.
      { destruct (decide (he0.1 = j)) as [Hj|Hj]; [|by apply (Ka o he0 E0); left].
        apply (Ka o he0 E0). right. destruct Hc as [Hc|Hc]; [done|done]. }
      by apply (Kb o he0 A); left.
  - intros o en E Ho _. rewrite L in E. apply fmap_Some in E as (he0 & E0 & Eq). case_decide as Ht.
    + exfalso. destruct (Si o he0 E0 Ht) as [he' E']. rewrite E' in Eq. simpl in Eq. subst he'.
      destruct (hlow_holder i X Ξa Ξb o _ (conj Db (conj Kb Hb)) E') as (he1 & E1 & Q).
      rewrite (Ki o he0 E0 Ht) in E1. injection E1 as <-. simpl in Q. rewrite Ht in Q. by apply Nij.
    + subst he0. destruct (Ha o en E0 Ho (not_elem_of_empty _)) as [A B]. split.
      * intros Hid. apply (Kb o _ (A Hid)). left. simpl. by apply not_eq_sym.
      * intros Hid. destruct (B Hid) as (a' & E' & Ha'). exists a'. split; [|done].
        apply (Kb o _ E'). left. simpl. by apply not_eq_sym.
Qed.

Lemma conn_update_s Σ1 ΣC C1 Σ2 ΣD C2 o S y S' : conn Σ1 ΣC C1 Σ2 ΣD C2 → o ∈ dom ΣC → sdual S S' →
  conn Σ1 (<[o := (S, y)]> ΣC) C1 Σ2 (<[edual o := (S', y‾)]> ΣD) C2 ∧ chans_of (<[o := (S, y)]> ΣC) = chans_of ΣC.
Proof.
  intros Hc Ho Hs. pose proof Hc as [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (edual o ∈ dom ΣD) as Ho' by (apply Hcd; by rewrite edual_edual).
  assert (chans_of (<[o := (S, y)]> ΣC) = chans_of ΣC) as HK.
  { unfold chans_of. rewrite dom_insert_L. set_solver. }
  split; [|done]. constructor.
  - apply map_disjoint_insert_r. split; [|done]. apply not_elem_of_dom. intros A. apply elem_of_dom in Ho as [v Hv].
    apply elem_of_dom in A as [v' Hv']. exact (proj1 (map_disjoint_spec Σ1 ΣC) Hd1 o _ _ Hv' Hv).
  - apply map_disjoint_insert_r. split; [|done]. apply not_elem_of_dom. intros A. apply elem_of_dom in Ho' as [v Hv].
    apply elem_of_dom in A as [v' Hv']. exact (proj1 (map_disjoint_spec Σ2 ΣD) Hd2 _ _ _ Hv' Hv).
  - split.
    + intros o'. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton, Hcd.
      split; intros [E|E]; try (right; done); left; [rewrite E; by rewrite edual_edual|by rewrite <-E, edual_edual].
    + intros o' S0 x0 Hl. destruct (decide (o' = o)) as [->|Hne].
      * rewrite lookup_insert_eq in Hl. injection Hl as <- <-. exists S'. by rewrite lookup_insert_eq.
      * rewrite lookup_insert_ne in Hl by done. destruct (Hct _ _ _ Hl) as (S1 & ? & ?).
        exists S1. rewrite lookup_insert_ne; [done|]. intros E. by apply Hne, edual_inj.
  - done.
  - done.
  - intros o' Ho1. rewrite dom_insert_L in Ho1 |- *. apply elem_of_union in Ho1 as [Ho1%elem_of_singleton|Ho1].
    + subst. intros [E|E]%elem_of_union.
      * apply elem_of_singleton in E. first [exact (edual_ne _ E)|exact (edual_ne _ (eq_sym E))].
      * by apply (HfC _ Ho).
    + intros [E|E]%elem_of_union; [|by apply (HfC _ Ho1)].
      apply elem_of_singleton in E. apply (HfC _ Ho). rewrite <-E, edual_edual. done.
  - done.
  - by rewrite HK.
  - by rewrite HK.
  - done.
  - by rewrite HK.
  - by rewrite HK.
Qed.

Lemma hcut_upd K (Ξ1 Ξ1a Ξ2 Ξ2a : held) o he he' :
  hcut K Ξ1 Ξ2 → hshD id K Ξ1 Ξ1a → hshD id K Ξ2 Ξ2a → mpairi he.2 he'.2 →
  hcut K (<[o := he]> Ξ1a) (<[edual o := he']> Ξ2a).
Proof.
  intros H S1 S2 Hp k h1 h2 Hk E1 E2. destruct (decide (k = o)) as [->|Nk].
  - rewrite lookup_insert_eq in E1. rewrite lookup_insert_eq in E2. injection E1 as <-. injection E2 as <-. done.
  - rewrite lookup_insert_ne in E1 by done. rewrite lookup_insert_ne in E2 by (intros E; by apply Nk, edual_inj).
    apply (hcut_shD_r K Ξ1a Ξ2 Ξ2a S2 (hcut_shD K Ξ1 Ξ1a Ξ2 S1 H) k); done.
Qed.

(** The composite's synchronisation on a cut channel: the event's own
    update on the forgotten held ends; a close removes the channel, a
    choice releases it when its continuation is idle. *)
Lemma hnext_close_forget C K i j o (Y Ya Yb : held) : ech o ∈ K →
  (∀ he, Y !! o = Some he → ¬ idle he.2.1.1) → (∀ he, Y !! edual o = Some he → ¬ idle he.2.1.1) →
  holds Y i o → holds Y j (edual o) → hlow i {[o]} Y Ya → hlow j {[edual o]} Ya Yb →
  hnext C (EvSync i j (SClose o)) (hforget K Y) (hforget (K ∖ {[ech o]}) (delete o (delete (edual o) Yb))).
Proof.
  intros HK L1 L2 Ho Ho' La Lb. exists (hforget (K ∖ {[ech o]}) (delete o (delete (edual o) Yb))). split; [|apply hghost_refl].
  exists (hforget K Ya), (hforget K Yb). split_and!.
  - apply holds_hforget_r; [done|]. destruct Ho as [en E]. apply elem_of_dom. eexists. apply hforget_lookup_Some.
    eexists. split; [exact E|]. right. split_and!; [done|exact (L1 _ E)|done].
  - apply holds_hforget_r; [done|]. destruct Ho' as [en E]. apply elem_of_dom. eexists. apply hforget_lookup_Some.
    eexists. split; [exact E|]. right. split_and!; [by rewrite ech_edual|exact (L2 _ E)|done].
  - by apply hlow_hforget.
  - by apply hlow_hforget.
  - rewrite !hforget_delete. apply hforget_minus_del.
Qed.

Lemma del2_ins2 {Y} (Z : gmap cend Y) o v w :
  delete o (delete (edual o) (<[o := v]> (<[edual o := w]> Z))) = delete o (delete (edual o) Z).
Proof.
  assert (o ≠ edual o) as Ne by (intros E; apply (edual_ne o); by rewrite <-E).
  apply map_eq. intros k. destruct (decide (k = o)) as [->|N1]; [by rewrite !lookup_delete_eq|].
  rewrite !(lookup_delete_ne _ o k) by (by apply not_eq_sym).
  destruct (decide (k = edual o)) as [->|N2]; [by rewrite !lookup_delete_eq|].
  rewrite !(lookup_delete_ne _ (edual o) k) by (by apply not_eq_sym).
  rewrite !lookup_insert_ne by (by apply not_eq_sym). done.
Qed.

Lemma hnext_sel_forget C K i j o b (Y Ya Yb : held) S0 x a m S0' x' a' m' Sa Sb : ech o ∈ K → K ⊆ C →
  Y !! o = Some (i, ((S0, x), (a, m))) → Y !! edual o = Some (j, ((S0', x'), (a', m'))) → ¬ idle S0 → ¬ idle S0' →
  (idle Sa ↔ idle Sb) → hlow i {[o]} Y Ya → hlow j {[edual o]} Ya Yb →
  hnext C (EvSync i j (SSel o b)) (hforget K Y)
    (hforget K (<[o := (i, ((Sa, sel_pt x b), (m.1, m)))]> (<[edual o := (j, ((Sb, bra_pt x' b), (m'.1, m')))]> Yb))).
Proof.
  intros HK HKC E1 E2 N1 N2 Hid La Lb.
  assert (ech (edual o) ∈ K) as HK' by (by rewrite ech_edual).
  set (Ξ0 := <[o := (i, ((sres, sel_pt x b), (m.1, m)))]> (<[edual o := (j, ((sres, bra_pt x' b), (m'.1, m')))]> (hforget K Yb))).
  exists Ξ0. split.
  - exists sres, x, a, m, sres, x', a', m', (hforget K Ya), (hforget K Yb). split_and!.
    + apply hforget_lookup_Some. eexists. split; [exact E1|]. right. by split_and!.
    + apply hforget_lookup_Some. eexists. split; [exact E2|]. right. by split_and!.
    + by apply hlow_hforget.
    + by apply hlow_hforget.
    + done.
  - simpl. destruct (decide (idle Sa)) as [Ia|Ia].
    + assert (idle Sb) as Ib by tauto.
      rewrite (hforget_insert_idle K _ o (i, ((Sa, sel_pt x b), (m.1, m))) HK Ia), (hforget_insert_idle K _ (edual o) (j, ((Sb, bra_pt x' b), (m'.1, m'))) HK' Ib).
      replace (delete o (delete (edual o) (hforget K Yb))) with (filter (λ oe : cend * hentry, ech oe.1 ≠ ech o) Ξ0).
      * apply hghost_release; [set_solver|apply hghost_refl].
      * rewrite filter_ech_delete. unfold Ξ0. apply del2_ins2.
    + assert (¬ idle Sb) as Ib by tauto.
      rewrite (hforget_insert_live K _ o i Sa _ _ HK Ia), (hforget_insert_live K _ (edual o) j Sb _ _ HK' Ib).
      apply hghost_refl.
Qed.

Section cross.
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma KD : chans_of ΣD = K.
  Proof. exact (hc_KD _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hok1 N : cm = Some N → hok T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma thr1 N : cm = Some N → ∀ o he, Ξ1 !! o = Some he → he.1 ∈ dom q1.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok1 N Hcm) o t en E). Qed.
  Local Lemma thr2 N : cm = Some N → ∀ o he, Ξ2 !! o = Some he → he.1 ∈ dom q2.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok2 N Hcm) o t en E). Qed.
  Local Lemma nd12 t : t ∈ dom q1.2 → t ∉ dom q2.2.
  Proof. intros A B. pose proof HMd as H. apply map_disjoint_dom in H. by apply (H t). Qed.

  Local Lemma lk1 o sx fm : hifc q1.1 Ξ1 !! o = Some (sx, fm) → (Σ1 ∪ ΣC) !! o = Some sx.
  Proof. intros H. rewrite <-E1. apply lookup_mproj_Some. eauto. Qed.
  Local Lemma lk2 o sx fm : hifc q2.1 Ξ2 !! o = Some (sx, fm) → (Σ2 ∪ ΣD) !! o = Some sx.
  Proof. intros H. rewrite <-E2. apply lookup_mproj_Some. eauto. Qed.

  (** A close across the cut, q1 closing o and q2 closing o‾. *)
  Lemma tau_close12 i j o e e' f f' :
    q1.2 !! i = Some e → q2.2 !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' →
    ∃ Ξ', htau cm W1 (EvSync i j (SClose o)) qc (qc.1 ∖ {[ech o]}, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1 ∖ {[ech o]}, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & S1c & _)).
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & S2c & _)).
    assert (ech o ∉ q1.1 → istep q1 (EvOffer i (SClose o)) (q1.1 ∖ sentc (SClose o), <[i := e']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hi|exact He|simpl; set_solver]. }
    assert (ech o ∉ q2.1 → istep q2 (EvOffer j (SClose (edual o))) (q2.1 ∖ sentc (SClose (edual o)), <[j := f']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; set_solver]. }
    (* The two ends lie on the two sides, so the channel is restricted in the composite. *)
    assert (ech o ∈ qc.1) as HoC.
    { destruct (decide (ech o ∈ qc.1)) as [|N]; [done|exfalso]. simpl in N.
      destruct (S1c _ _ _ (St1 ltac:(set_solver))) as (S0 & x & fm & Ξ' & Hl & _).
      destruct (S2c _ _ _ (St2 ltac:(set_solver))) as (S0' & x' & fm' & Ξ'' & Hl' & _).
      apply lk1, elem_of_dom_2 in Hl. apply lk2, elem_of_dom_2 in Hl'.
      rewrite dom_union_L, elem_of_union in Hl, Hl'.
      destruct Hl as [Hl|Hl]; [|apply N; apply elem_of_union_r; by apply elem_of_chans_of].
      destruct Hl' as [Hl'|Hl'].
      - apply (H12 (ech o)); [by apply elem_of_chans_of|rewrite <-ech_edual; by apply elem_of_chans_of].
      - apply N. apply elem_of_union_r. rewrite <-HKD, <-ech_edual. by apply elem_of_chans_of. }
    simpl in HoC.
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2c _ _ _ (St2 ltac:(set_solver))) as (S0 & x & fm & Ξ' & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl. set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1c _ _ _ (St1 Hn1)) as (S0 & x & fm & Ξ' & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. set_solver. }
    assert (ech o ∈ K) as HoK by set_solver.
    destruct (S1c _ _ _ (St1 Hn1)) as (S0 & x & fm & Ξ1' & L1 & U1 & EΣ1 & Hn1x & A1).
    destruct (S2c _ _ _ (St2 Hn2)) as (S0' & x' & fm' & Ξ2' & L2 & U2 & EΣ2 & Hn2x & A2).
    simpl in EΣ1, EΣ2, A1, A2. rewrite ?difference_empty_L in EΣ1, EΣ2, A1, A2.
    assert (o ∈ dom ΣC) as HoC'.
    { apply lk1, elem_of_dom_2 in L1. rewrite dom_union_L, elem_of_union in L1. destruct L1 as [L1|L1]; [|done].
      exfalso. apply (H1C (ech o)); [by apply elem_of_chans_of|done]. }
    assert (o ∉ dom Σ1) as HoΣ1 by (intros A; apply (H1C (ech o)); by apply elem_of_chans_of).
    assert (edual o ∈ dom ΣD) as HoD by (destruct Hcut as [Hcd _]; apply Hcd; by rewrite edual_edual).
    assert (edual o ∉ dom Σ2) as HoΣ2.
    { intros A. apply (H2C (ech o)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    destruct (conn_delete_s _ _ _ _ _ _ o Hc HoC') as [Hcn' HK'].
    set (q1' := (q1.1, <[i := e']> q1.2)). set (q2' := (q2.1, <[j := f']> q2.2)).
    assert (i ∈ dom q1.2) as Hi1 by (by eapply elem_of_dom_2). assert (j ∈ dom q2.2) as Hj2 by (by eapply elem_of_dom_2).
    assert (q2.2 !! i = None) as Hi2 by (apply not_elem_of_dom; by apply nd12).
    assert (q1.2 !! j = None) as Hj1 by (apply not_elem_of_dom; intros A; by apply (nd12 j A)).
    assert (q1'.2 ##ₘ q2'.2) as HMd'.
    { simpl. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|exact HMd]. }
    assert (mproj (hifc q1'.1 Ξ1') = Σ1 ∪ delete o ΣC) as EΣ1'.
    { simpl. rewrite EΣ1, E1, delete_union, (delete_id Σ1); [done|by apply not_elem_of_dom]. }
    assert (mproj (hifc q2'.1 Ξ2') = Σ2 ∪ delete (edual o) ΣD) as EΣ2'.
    { simpl. rewrite EΣ2, E2, delete_union, (delete_id Σ2); [done|by apply not_elem_of_dom]. }
    assert (cnt cm (λ _, hcut (chans_of (delete o ΣC)) Ξ1' Ξ2')) as Hcut'.
    { apply cnt_intro. intros N Hcm. pose proof (cnt_elim _ _ _ Hcm Hn1x) as (Ξ1x & (Ξ1a & _ & La & ->) & Hg1).
      apply hghost_empty in Hg1 as ->.
      pose proof (cnt_elim _ _ _ Hcm Hn2x) as (Ξ2x & (Ξ2a & _ & Lb & ->) & Hg2). apply hghost_empty in Hg2 as ->. rewrite HK'.
      apply (hcut_mono K); [set_solver|].
      apply (hcut_shD_r K _ Ξ2); [apply hshD_delete, (hshD_hlow _ _ _ _ _ _ Lb)|].
      apply (hcut_shD K Ξ1); [apply hshD_delete, (hshD_hlow _ _ _ _ _ _ La)|exact (hcut0 N Hcm)]. }
    assert (hconn cm Ξ1' q1' Ξ2' q2' Σ1 (delete o ΣC) Σ2 (delete (edual o) ΣD)) as Hc'.
    { split_and!; [exact EΣ1'|exact EΣ2'|exact HMd'|exact Hcn'|exact Hcut']. }
    assert ((qc.1 ∖ {[ech o]}, <[j := f']> (<[i := e']> qc.2)) = qconn q1' q2' (chans_of (delete o ΣC))) as Eqc.
    { unfold qconn, q1', q2'. simpl. rewrite HK'. f_equal; [set_solver|].
      rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)). done. }
    rewrite Eqc. exists (hforget (chans_of (delete o ΣC)) (Ξ1' ∪ Ξ2')). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (delete o ΣC))).1 (hforget (chans_of (delete o ΣC)) (Ξ1' ∪ Ξ2'))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        by rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm).
      + rewrite Hcm. simpl. eexists; split; [|apply hrepoint_refl]. rewrite Hcm in Hn1x, Hn2x. simpl in Hn1x, Hn2x.
        destruct Hn1x as (Ξ1x & (Ξ1a & Ho1 & La & ->) & Hg1). apply hghost_empty in Hg1 as ->.
        destruct Hn2x as (Ξ2x & (Ξ2a & Ho2 & Lb & ->) & Hg2). apply hghost_empty in Hg2 as ->.
        assert (dom Ξ1a ## dom Ξ2) as Hda by (rewrite (hlow_dom _ _ _ _ La); exact Hdis).
        assert (edual o ∉ dom Ξ1a) as N1. { rewrite (hlow_dom _ _ _ _ La). intros A. apply (Hdis (edual o)); [done|]. destruct Ho2 as [? ?]; by eapply elem_of_dom_2. }
        assert (o ∉ dom Ξ2a) as N2. { rewrite (hlow_dom _ _ _ _ Lb). intros A. apply (Hdis o); [|done]. destruct Ho1 as [? ?]; by eapply elem_of_dom_2. }
        assert (delete o Ξ1a ∪ delete (edual o) Ξ2a = delete o (delete (edual o) (Ξ1a ∪ Ξ2a))) as EU.
        { rewrite !delete_union. rewrite (delete_id Ξ1a (edual o)) by (by apply not_elem_of_dom).
          rewrite (delete_id (delete (edual o) Ξ2a) o); [done|]. rewrite lookup_delete_ne by (apply edual_ne). by apply not_elem_of_dom. }
        rewrite EU, HK'. pose proof (lk1 _ _ _ L1) as L1s.
        pose proof L1 as L1h. apply lookup_hifc_Some in L1h as [_ [t1 L1h]]. pose proof L2 as L2h. apply lookup_hifc_Some in L2h as [_ [t2 L2h]].
        apply (hnext_close_forget _ K i j o (Ξ1 ∪ Ξ2) (Ξ1a ∪ Ξ2) (Ξ1a ∪ Ξ2a) HoK).
        * intros he E. rewrite (lookup_union_Some_l _ _ _ _ L1h) in E. injection E as <-. simpl. by apply (idle_unfold_ne _ _ U1).
        * intros he E. rewrite lookup_union_r_held in E by (intros A; apply (Hdis (edual o)); [done|by eapply elem_of_dom_2]).
          rewrite L2h in E. injection E as <-. simpl. by apply (idle_unfold_ne _ _ U2).
        * by apply holds_frame.
        * destruct Ho2 as [en Eo]. exists en. rewrite lookup_union_r_held; [done|]. intros A. apply (Hdis (edual o)); [done|by eapply elem_of_dom_2].
        * apply hlow_frame; [done|]. intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A. by apply (nd12 i Hi1).
        * apply hlow_frame_l; [done| |done]. intros o' he E' Ht. destruct (hlow_holder _ _ _ _ _ _ La E') as (he0 & E0 & Q).
          pose proof (thr1 N Hcm o' he0 E0) as A. rewrite Q, Ht in A. by apply (nd12 j A).
    - apply (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_give κ) (c_give κ) Ξ1' q1' Ξ2' q2' Σ1 (delete o ΣC) Σ2 (delete (edual o) ΣD)); [lia|lia|exact A1|exact A2|exact Hc'].
  Qed.

  (** A close across the cut, q2 closing o and q1 closing o‾: the same
      step with the two closers swapped, the two decrements commute. *)
  Lemma tau_close21 i j o e e' f f' :
    q2.2 !! i = Some e → q1.2 !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' →
    ∃ Ξ', htau cm W1 (EvSync i j (SClose o)) qc (qc.1 ∖ {[ech o]}, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1 ∖ {[ech o]}, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    assert (i ≠ j) as Nij by (intros ->; by apply (nd12 j); [eapply elem_of_dom_2|eapply elem_of_dom_2]).
    rewrite <-(edual_edual o) in He. rewrite <-(ech_edual o).
    destruct (tau_close12 j i (edual o) f f' e e' Hj Hi Hf He) as (Ξ' & Hτ & A).
    assert (<[i := e']> (<[j := f']> qc.2) = <[j := f']> (<[i := e']> qc.2)) as Ec by (by apply insert_insert_ne).
    rewrite Ec in Hτ, A. exists Ξ'. split; [|exact A].
    destruct cm as [N|]; simpl in Hτ |- *; [|exact Hτ].
    destruct Hτ as (Ξr & (Ξ0 & (Ξa & Ξb & Ho1 & Ho2 & La & Lb & ->) & Hg) & Hrp). exists Ξr. split; [|exact Hrp].
    destruct (hlow_swap i j {[edual (edual o)]} {[edual o]} _ Ξa Ξb Nij La Lb) as (Ξa' & La' & Lb').
    rewrite !edual_edual in *. exists (delete o (delete (edual o) Ξb)). split; [|simpl in Hg |- *; rewrite ech_edual in Hg; by rewrite delete_delete].
    exists Ξa', Ξb. split_and!; [done|done|done|done|done].
  Qed.

  (** A choice across the cut, q1 selecting on o and q2 branching on o‾. *)
  Lemma tau_choice12 i j o b e e' f f' :
    q1.2 !! i = Some e → q2.2 !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    ∃ Ξ', htau cm W1 (EvSync i j (SSel o b)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & S1c & _)).
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & _ & S2c & _)).
    assert (ech o ∉ q1.1 → istep q1 (EvOffer i (SSel o b)) (q1.1 ∖ sentc (SSel o b), <[i := e']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hi|exact He|simpl; set_solver]. }
    assert (ech o ∉ q2.1 → istep q2 (EvOffer j (SBra (edual o) b)) (q2.1 ∖ sentc (SBra (edual o) b), <[j := f']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2c _ _ _ _ (St2 ltac:(set_solver))) as (S0 & x & fm & S1 & S2 & Ξ' & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl. set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1c _ _ _ _ (St1 Hn1)) as (S0 & x & fm & S1 & S2 & Ξ' & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. set_solver. }
    destruct (S1c _ _ _ _ (St1 Hn1)) as (S0 & x & fm & S1 & S2 & Ξ1' & L1 & U1 & EΣ1 & Hn1x & A1).
    destruct (S2c _ _ _ _ (St2 Hn2)) as (S0' & x' & fm' & S1' & S2' & Ξ2' & L2 & U2 & EΣ2 & Hn2x & A2).
    simpl in EΣ1, EΣ2, A1, A2. rewrite ?difference_empty_L in EΣ1, EΣ2, A1, A2.
    pose proof (lk1 _ _ _ L1) as L1s. pose proof (lk2 _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L1s, L2s. rewrite chans_of_union in L1s, L2s.
      rewrite HKD, ech_edual in L2s. set_solver. }
    assert (o ∉ dom Σ1) as HoΣ1 by (intros A; apply (H1C (ech o)); [by apply elem_of_chans_of|done]).
    assert (edual o ∉ dom Σ2) as HoΣ2.
    { intros A. apply (H2C (ech o)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    apply lookup_union_Some_raw in L1s as [L1s|[_ L1s]]; [by apply elem_of_dom_2 in L1s|].
    apply lookup_union_Some_raw in L2s as [L2s|[_ L2s]]; [by apply elem_of_dom_2 in L2s|].
    destruct (proj2 Hcut _ _ _ L1s) as (S0'' & L2' & Hdu). rewrite L2s in L2'. injection L2' as -> ->.
    destruct (sdual_plus _ _ _ _ Hdu U1) as (T1 & T2 & U2' & D1 & D2). rewrite U2 in U2'. injection U2' as <- <-.
    assert (o ∈ dom ΣC) as HoC' by (by eapply elem_of_dom_2).
    destruct (conn_update_s _ _ _ _ _ _ o (bsel b S1 S2) (sel_pt x b) (bsel b S1' S2') Hc HoC' (sdual_bsel b _ _ _ _ D1 D2))
      as [Hcn' HK']. rewrite sel_bra_pt in Hcn'.
    set (q1' := (q1.1, <[i := e']> q1.2)). set (q2' := (q2.1, <[j := f']> q2.2)).
    assert (i ∈ dom q1.2) as Hi1 by (by eapply elem_of_dom_2). assert (j ∈ dom q2.2) as Hj2 by (by eapply elem_of_dom_2).
    assert (q2.2 !! i = None) as Hi2 by (apply not_elem_of_dom; by apply nd12).
    assert (q1.2 !! j = None) as Hj1 by (apply not_elem_of_dom; intros A; by apply (nd12 j A)).
    assert (q1'.2 ##ₘ q2'.2) as HMd'.
    { simpl. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|exact HMd]. }
    assert (mproj (hifc q1'.1 Ξ1') = Σ1 ∪ <[o := (bsel b S1 S2, sel_pt x b)]> ΣC) as EΣ1'.
    { simpl. rewrite EΣ1, E1. rewrite insert_union_r; [done|by apply not_elem_of_dom]. }
    assert (mproj (hifc q2'.1 Ξ2') = Σ2 ∪ <[edual o := (bsel b S1' S2', bra_pt (x‾) b)]> ΣD) as EΣ2'.
    { simpl. rewrite EΣ2, E2. rewrite insert_union_r; [done|by apply not_elem_of_dom]. }
    assert (cnt cm (λ _, hcut (chans_of (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC)) Ξ1' Ξ2')) as Hcut'.
    { apply cnt_intro. intros N Hcm. rewrite HK'.
      pose proof (cnt_elim _ _ _ Hcm Hn1x) as (Ξ1x & (S0a & xa & aa & ma & S1a & S2a & Ξ1a & Ea & Ua & La & ->) & Hg1).
      apply hghost_empty in Hg1 as ->.
      pose proof (cnt_elim _ _ _ Hcm Hn2x) as (Ξ2x & (S0b & xb & ab & mb & S1b & S2b & Ξ2b & Eb & Ub & Lb & ->) & Hg2).
      apply hghost_empty in Hg2 as ->.
      apply (hcut_upd K Ξ1 Ξ1a Ξ2 Ξ2b o); [exact (hcut0 N Hcm)|exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)|].
      left. apply (mpair_choice S0a xa aa ma S1a S2a S0b xb ab mb S1b S2b); [|done|done].
      apply (mpairi_live _ _ (hcut0 N Hcm o _ _ HoK Ea Eb)). simpl. by apply (idle_unfold_ne _ _ Ua). }
    assert (hconn cm Ξ1' q1' Ξ2' q2' Σ1 (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC) Σ2 (<[edual o := (bsel b S1' S2', bra_pt (x‾) b)]> ΣD)) as Hc'.
    { split_and!; [exact EΣ1'|exact EΣ2'|exact HMd'|exact Hcn'|exact Hcut']. }
    assert ((qc.1, <[j := f']> (<[i := e']> qc.2)) = qconn q1' q2' (chans_of (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC))) as Eqc.
    { unfold qconn, q1', q2'. simpl. rewrite HK'. f_equal.
      rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)). done. }
    rewrite Eqc. exists (hforget (chans_of (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC)) (Ξ1' ∪ Ξ2')). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC))).1 (hforget (chans_of (<[o := (bsel b S1 S2, sel_pt x b)]> ΣC)) (Ξ1' ∪ Ξ2'))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        by rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm).
      + rewrite Hcm. simpl. eexists; split; [|apply hrepoint_refl]. rewrite Hcm in Hn1x, Hn2x. simpl in Hn1x, Hn2x.
        destruct Hn1x as (Ξ1x & (S0a & xa & aa & ma & S1a & S2a & Ξ1a & Ea & Ua & La & ->) & Hg1). apply hghost_empty in Hg1 as ->.
        destruct Hn2x as (Ξ2x & (S0b & xb & ab & mb & S1b & S2b & Ξ2b & Eb & Ub & Lb & ->) & Hg2). apply hghost_empty in Hg2 as ->.
        assert (dom Ξ1a ## dom Ξ2) as Hda by (rewrite (hlow_dom _ _ _ _ La); exact Hdis).
        assert (¬ idle S0a) as Ia by (apply (idle_unfold_ne _ _ Ua); done).
        assert (¬ idle S0b) as Ib by (apply (idle_unfold_ne _ _ Ub); done).
        pose proof (mpair_idle _ _ (mpair_choice S0a xa aa ma S1a S2a S0b xb ab mb S1b S2b b (sel_pt xa b) (bra_pt xb b)
          (mpairi_live _ _ (hcut0 N Hcm o _ _ HoK Ea Eb) Ia) Ua Ub)) as Hid.
        assert (edual o ∉ dom Ξ1a) as N1. { rewrite (hlow_dom _ _ _ _ La). intros A. apply (Hdis (edual o)); [done|by eapply elem_of_dom_2]. }
        rewrite HK', <-insert_union_l, <-(insert_union_r Ξ1a Ξ2b) by (by apply not_elem_of_dom).
        apply (hnext_sel_forget _ K i j o b (Ξ1 ∪ Ξ2) (Ξ1a ∪ Ξ2) (Ξ1a ∪ Ξ2b) S0a xa aa ma S0b xb ab mb); [done|simpl; set_solver| | |done|done|exact Hid| |].
        * by apply lookup_union_Some_l.
        * rewrite lookup_union_r_held; [done|]. intros A. apply (Hdis (edual o)); [done|by eapply elem_of_dom_2].
        * apply hlow_frame; [done|]. intros o' he E' Ht. pose proof (thr2 N Hcm o' he E') as A. rewrite Ht in A. by apply (nd12 i Hi1).
        * apply hlow_frame_l; [done| |done]. intros o' he E' Ht. destruct (hlow_holder _ _ _ _ _ _ La E') as (he0 & E0 & Q).
          pose proof (thr1 N Hcm o' he0 E0) as A. rewrite Q, Ht in A. by apply (nd12 j A).
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_give κ) (c_take κ) Ξ1' q1' Ξ2' q2' Σ1 _ Σ2 _ ltac:(lia) ltac:(lia) A1 A2 Hc').
  Qed.

  (** A choice across the cut, q2 selecting on o and q1 branching on o‾. *)
  Lemma tau_choice21 i j o b e e' f f' :
    q2.2 !! i = Some e → q1.2 !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    ∃ Ξ', htau cm W1 (EvSync i j (SSel o b)) qc (qc.1, <[j := f']> (<[i := e']> qc.2)) (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1, <[j := f']> (<[i := e']> qc.2)).
  Proof.
    intros Hi Hj He Hf.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & _ & S1c & _)).
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & S2c & _)).
    assert (ech o ∉ q2.1 → istep q2 (EvOffer i (SSel o b)) (q2.1 ∖ sentc (SSel o b), <[i := e']> q2.2)) as St2.
    { intros N2. rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hi|exact He|simpl; set_solver]. }
    assert (ech o ∉ q1.1 → istep q1 (EvOffer j (SBra (edual o) b)) (q1.1 ∖ sentc (SBra (edual o) b), <[j := f']> q1.2)) as St1.
    { intros N1. rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; set_solver]. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct (S1c _ _ _ _ (St1 ltac:(set_solver))) as (S0 & x & fm & S1 & S2 & Ξ' & Hl & _).
      apply lk1, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, ech_edual in Hl. set_solver. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct (S2c _ _ _ _ (St2 Hn2)) as (S0 & x & fm & S1 & S2 & Ξ' & Hl & _).
      apply lk2, elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD in Hl. set_solver. }
    destruct (S2c _ _ _ _ (St2 Hn2)) as (S0 & x & fm & S1 & S2 & Ξ2' & L2 & U1 & EΣ2 & Hn2x & A2).
    destruct (S1c _ _ _ _ (St1 Hn1)) as (S0' & x' & fm' & S1' & S2' & Ξ1' & L1 & U2 & EΣ1 & Hn1x & A1).
    simpl in EΣ1, EΣ2, A1, A2. rewrite ?difference_empty_L in EΣ1, EΣ2, A1, A2.
    pose proof (lk1 _ _ _ L1) as L1s. pose proof (lk2 _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { apply elem_of_dom_2, elem_of_chans_of in L1s, L2s. rewrite chans_of_union in L1s, L2s.
      rewrite HKD in L2s. rewrite ech_edual in L1s. set_solver. }
    assert (edual o ∉ dom Σ1) as HoΣ1.
    { intros A. apply (H1C (ech o)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    assert (o ∉ dom Σ2) as HoΣ2 by (intros A; apply (H2C (ech o)); [by apply elem_of_chans_of|done]).
    apply lookup_union_Some_raw in L1s as [L1s|[_ L1s]]; [by apply elem_of_dom_2 in L1s|].
    apply lookup_union_Some_raw in L2s as [L2s|[_ L2s]]; [by apply elem_of_dom_2 in L2s|].
    destruct (proj2 Hcut _ _ _ L1s) as (S0'' & L2' & Hdu). rewrite edual_edual, L2s in L2'. injection L2' as <- Ex.
    rewrite Ex in *. clear Ex.
    destruct (sdual_plus _ _ _ _ (sdual_sym _ _ Hdu) U1) as (T1 & T2 & U2' & D1 & D2). rewrite U2 in U2'. injection U2' as <- <-.
    assert (edual o ∈ dom ΣC) as HoC' by (by eapply elem_of_dom_2).
    destruct (conn_update_s _ _ _ _ _ _ (edual o) (bsel b S1' S2') (bra_pt x' b) (bsel b S1 S2) Hc HoC'
      (sdual_sym _ _ (sdual_bsel b _ _ _ _ D1 D2))) as [Hcn' HK']. rewrite bra_sel_pt, edual_edual in Hcn'.
    set (q1' := (q1.1, <[j := f']> q1.2)). set (q2' := (q2.1, <[i := e']> q2.2)).
    assert (j ∈ dom q1.2) as Hj1 by (by eapply elem_of_dom_2). assert (i ∈ dom q2.2) as Hi2 by (by eapply elem_of_dom_2).
    assert (q2.2 !! j = None) as Hj2 by (apply not_elem_of_dom; by apply nd12).
    assert (q1.2 !! i = None) as Hi1 by (apply not_elem_of_dom; intros A; by apply (nd12 i A)).
    assert (q1'.2 ##ₘ q2'.2) as HMd'.
    { simpl. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|exact HMd]. }
    assert (mproj (hifc q1'.1 Ξ1') = Σ1 ∪ <[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC) as EΣ1'.
    { simpl. rewrite EΣ1, E1. rewrite insert_union_r; [done|by apply not_elem_of_dom]. }
    assert (mproj (hifc q2'.1 Ξ2') = Σ2 ∪ <[o := (bsel b S1 S2, sel_pt (x'‾) b)]> ΣD) as EΣ2'.
    { simpl. rewrite EΣ2, E2. rewrite insert_union_r; [done|by apply not_elem_of_dom]. }
    assert (cnt cm (λ _, hcut (chans_of (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC)) Ξ1' Ξ2')) as Hcut'.
    { apply cnt_intro. intros N Hcm. rewrite HK'.
      pose proof (cnt_elim _ _ _ Hcm Hn1x) as (Ξ1x & (S0a & xa & aa & ma & S1a & S2a & Ξ1a & Ea & Ua & La & ->) & Hg1).
      apply hghost_empty in Hg1 as ->.
      pose proof (cnt_elim _ _ _ Hcm Hn2x) as (Ξ2x & (S0b & xb & ab & mb & S1b & S2b & Ξ2b & Eb & Ub & Lb & ->) & Hg2).
      apply hghost_empty in Hg2 as ->.
      rewrite <-(edual_edual o) at 2.
      apply (hcut_upd K Ξ1 Ξ1a Ξ2 Ξ2b (edual o)); [exact (hcut0 N Hcm)|exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)|].
      left. apply mpair_sym. apply (mpair_choice S0b xb ab mb S1b S2b S0a xa aa ma S1a S2a); [|done|done].
      apply mpair_sym. apply (mpairi_live _ _ (hcut0 N Hcm (edual o) _ _ ltac:(by rewrite ech_edual) Ea ltac:(by rewrite edual_edual))).
      simpl. by apply (idle_unfold_ne _ _ Ua). }
    assert (hconn cm Ξ1' q1' Ξ2' q2' Σ1 (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC) Σ2 (<[o := (bsel b S1 S2, sel_pt (x'‾) b)]> ΣD)) as Hc'.
    { split_and!; [exact EΣ1'|exact EΣ2'|exact HMd'|exact Hcn'|exact Hcut']. }
    assert ((qc.1, <[j := f']> (<[i := e']> qc.2)) = qconn q1' q2' (chans_of (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC))) as Eqc.
    { unfold qconn, q1', q2'. simpl. rewrite HK'. f_equal.
      rewrite insert_union_r, insert_union_l by done. done. }
    rewrite Eqc. exists (hforget (chans_of (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC)) (Ξ1' ∪ Ξ2')). split.
    - destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + rewrite Hcm. change (mproj (hifc (qconn q1' q2' (chans_of (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC))).1 (hforget (chans_of (<[edual o := (bsel b S1' S2', bra_pt x' b)]> ΣC)) (Ξ1' ∪ Ξ2'))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        by rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm).
      + rewrite Hcm. simpl. eexists; split; [|apply hrepoint_refl]. rewrite Hcm in Hn1x, Hn2x. simpl in Hn1x, Hn2x.
        destruct Hn1x as (Ξ1x & (S0a & xa & aa & ma & S1a & S2a & Ξ1a & Ea & Ua & La & ->) & Hg1). apply hghost_empty in Hg1 as ->.
        destruct Hn2x as (Ξ2x & (S0b & xb & ab & mb & S1b & S2b & Ξ2b & Eb & Ub & Lb & ->) & Hg2). apply hghost_empty in Hg2 as ->.
        assert (dom Ξ1 ## dom Ξ2b) as Hdb by (rewrite (hlow_dom _ _ _ _ Lb); exact Hdis).
        assert (¬ idle S0a) as Ia by (apply (idle_unfold_ne _ _ Ua); done).
        assert (¬ idle S0b) as Ib by (apply (idle_unfold_ne _ _ Ub); done).
        pose proof (mpair_idle _ _ (mpair_choice S0b xb ab mb S1b S2b S0a xa aa ma S1a S2a b (sel_pt xb b) (bra_pt xa b)
          (mpair_sym _ _ (mpairi_live _ _ (hcut0 N Hcm (edual o) _ _ ltac:(by rewrite ech_edual) Ea ltac:(by rewrite edual_edual)) Ia)) Ub Ua)) as Hid.
        assert (o ∉ dom Ξ1a) as N1. { rewrite (hlow_dom _ _ _ _ La). intros A. apply (Hdis o); [done|by eapply elem_of_dom_2]. }
        rewrite HK', <-insert_union_l, <-(insert_union_r Ξ1a Ξ2b) by (by apply not_elem_of_dom).
        rewrite (insert_insert_ne _ (edual o) o) by (intros E; by apply (edual_ne o)).
        apply (hnext_sel_forget _ K i j o b (Ξ1 ∪ Ξ2) (Ξ1 ∪ Ξ2b) (Ξ1a ∪ Ξ2b) S0b xb ab mb S0a xa aa ma); [done|simpl; set_solver| | |done|done|exact Hid| |].
        * rewrite lookup_union_r_held; [done|]. intros A. apply (Hdis o); [done|by eapply elem_of_dom_2].
        * by apply lookup_union_Some_l.
        * apply hlow_frame_l; [done| |exact Hdis]. intros o' he E' Ht. pose proof (thr1 N Hcm o' he E') as A. rewrite Ht in A. by apply (nd12 i A).
        * apply hlow_frame; [done|]. intros o' he E' Ht. destruct (hlow_holder _ _ _ _ _ _ Lb E') as (he0 & E0 & Q).
          pose proof (thr2 N Hcm o' he0 E0) as A. rewrite Q, Ht in A. by apply (nd12 j Hj1).
    - exact (sync_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC (c_take κ) (c_give κ) Ξ1' q1' Ξ2' q2' Σ1 _ Σ2 _ ltac:(lia) ltac:(lia) A1 A2 Hc').
  Qed.
End cross.
