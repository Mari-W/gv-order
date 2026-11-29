(** * P-Connect runs, P of the composite at a projection (P_LF v2, stage 3, ISSUE P)

    The composite is in P at every position where the sides are: each
    side's interface is renamed into the composite names and its fused
    pairs (both ends with the side) are fused ([Pm_fuse]); the two fused
    sides are connected at their cut pairs ([sem_pm_connect]). The pairs
    of U are dual up to ⊑ ([mpair]), which gives the duality up to ≈ the
    cut asks ([ssub_df]).

    [cut_pm] takes, beyond [cutinv] and [csplit], that the composite's
    restricted channels are the side images and the paired channels of U
    ([kcover]), and that the side interfaces hold no two ends of one
    channel ([pfree]). *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut.
From GV Require Import compat.Fusion compat.ConnectP compat.ConnectCtx.

Local Ltac tss := timeout 20 set_solver.

(** ** Channels with both ends in a map *)

Definition fch (X : menv) : gset chan := set_map ech (filter (λ o, edual o ∈ dom X) (dom X)).

Lemma elem_fch X c : c ∈ fch X ↔ ∃ o, c = ech o ∧ o ∈ dom X ∧ edual o ∈ dom X.
Proof.
  unfold fch. rewrite elem_of_map. split.
  - intros (o & -> & Ho). apply elem_of_filter in Ho as [H1 H2]. eauto.
  - intros (o & -> & H1 & H2). exists o. split; [done|]. by apply elem_of_filter.
Qed.

Lemma fch_ends X o : ech o ∈ fch X → o ∈ dom X ∧ edual o ∈ dom X.
Proof.
  intros (o' & E & H1 & H2)%elem_fch. apply ech_eq in E as [-> | ->]; [done|].
  rewrite edual_edual in H2. tauto.
Qed.

Lemma fch_in X o : o ∈ dom X → edual o ∈ dom X → ech o ∈ fch X.
Proof. intros H1 H2. apply elem_fch. eauto. Qed.

Section split.
  Context (A B : menv) (Hd : A ##ₘ B).

  Definition sU : menv := A ∪ B.
  Definition sΨ1 : menv := filter (λ oe : cend * mentry, edual oe.1 ∉ dom sU) A.
  Definition sΨC : menv := filter (λ oe : cend * mentry, edual oe.1 ∈ dom B) A.
  Definition sΨ2 : menv := filter (λ oe : cend * mentry, edual oe.1 ∉ dom sU) B.
  Definition sΨD : menv := filter (λ oe : cend * mentry, edual oe.1 ∈ dom A) B.

  Lemma dAB o : o ∈ dom A → o ∉ dom B.
  Proof. intros Ha Hb. apply map_disjoint_dom in Hd. tss. Qed.

  Lemma dU o : o ∈ dom sU ↔ o ∈ dom A ∨ o ∈ dom B.
  Proof. unfold sU. rewrite dom_union_L. tss. Qed.

  Lemma lU o en : sU !! o = Some en ↔ A !! o = Some en ∨ B !! o = Some en.
  Proof.
    unfold sU. split.
    - intros H. apply lookup_union_Some_raw in H as [H|[_ H]]; tauto.
    - intros [H|H]; [by apply lookup_union_Some_l|by apply lookup_union_Some_r].
  Qed.

  Lemma l1 o en : sΨ1 !! o = Some en ↔ A !! o = Some en ∧ edual o ∉ dom sU.
  Proof. unfold sΨ1. by rewrite map_lookup_filter_Some. Qed.
  Lemma lC o en : sΨC !! o = Some en ↔ A !! o = Some en ∧ edual o ∈ dom B.
  Proof. unfold sΨC. by rewrite map_lookup_filter_Some. Qed.
  Lemma l2 o en : sΨ2 !! o = Some en ↔ B !! o = Some en ∧ edual o ∉ dom sU.
  Proof. unfold sΨ2. by rewrite map_lookup_filter_Some. Qed.
  Lemma lD o en : sΨD !! o = Some en ↔ B !! o = Some en ∧ edual o ∈ dom A.
  Proof. unfold sΨD. by rewrite map_lookup_filter_Some. Qed.

  Lemma d1C : sΨ1 ##ₘ sΨC.
  Proof.
    apply map_disjoint_spec. intros o e1 e2 (_ & H1)%l1 (_ & H2)%lC. apply H1, dU. tauto.
  Qed.
  Lemma d2D : sΨ2 ##ₘ sΨD.
  Proof.
    apply map_disjoint_spec. intros o e1 e2 (_ & H1)%l2 (_ & H2)%lD. apply H1, dU. tauto.
  Qed.

  Lemma dom_in (X : menv) o en : X !! o = Some en → o ∈ dom X.
  Proof. apply elem_of_dom_2. Qed.

  Lemma L1 : msdrop (fch A) A = sΨ1 ∪ sΨC.
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite msdrop_lookup.
    split.
    - intros [Ha Hn]. destruct (decide (edual o ∈ dom B)) as [Hb|Hb].
      + apply lookup_union_Some_r; [apply d1C|]. by apply lC.
      + apply lookup_union_Some_l. apply l1. split; [done|]. intros [H|H]%dU; [|done].
        apply Hn, fch_in; [by eapply dom_in|done].
    - intros H. apply lookup_union_Some_raw in H as [(Ha & Hn)%l1|[_ (Ha & Hb)%lC]].
      + split; [done|]. intros (_ & H)%fch_ends. apply Hn, dU. tauto.
      + split; [done|]. intros (_ & H)%fch_ends. by apply (dAB _ H).
  Qed.

  Lemma L2 : msdrop (fch B) B = sΨ2 ∪ sΨD.
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite msdrop_lookup.
    split.
    - intros [Hb Hn]. destruct (decide (edual o ∈ dom A)) as [Ha|Ha].
      + apply lookup_union_Some_r; [apply d2D|]. by apply lD.
      + apply lookup_union_Some_l. apply l2. split; [done|]. intros [H|H]%dU; [done|].
        apply Hn, fch_in; [by eapply dom_in|done].
    - intros H. apply lookup_union_Some_raw in H as [(Hb & Hn)%l2|[_ (Hb & Ha)%lD]].
      + split; [done|]. intros (_ & H)%fch_ends. apply Hn, dU. tauto.
      + split; [done|]. intros (_ & H)%fch_ends. by apply (dAB _ Ha).
  Qed.

  Lemma L3 : ifilt sU = sΨ1 ∪ sΨ2.
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite ifilt_lookup, lU.
    split.
    - intros [[H|H] Hn].
      + apply lookup_union_Some_l. by apply l1.
      + apply lookup_union_Some_r; [|by apply l2].
        apply map_disjoint_spec. intros o' e1 e2 (H1 & _)%l1 (H2 & _)%l2.
        by apply (dAB o'); eapply dom_in.
    - intros H. apply lookup_union_Some_raw in H as [(Ha & Hn)%l1|[_ (Hb & Hn)%l2]]; tauto.
  Qed.

  Lemma L4 : fch sU = fch A ∪ fch B ∪ chans_of (mproj sΨC).
  Proof.
    apply set_eq. intros c. split.
    - intros (o & -> & H1 & H2)%elem_fch. apply dU in H1, H2.
      destruct H1 as [H1|H1], H2 as [H2|H2].
      + apply elem_of_union_l, elem_of_union_l, fch_in; done.
      + apply elem_of_union_r. apply elem_of_dom in H1 as [en Hen].
        apply chans_mproj. apply elem_of_dom_2 with en. by apply lC.
      + apply elem_of_union_r. apply elem_of_dom in H2 as [en Hen].
        rewrite <-(ech_edual o). apply chans_mproj. apply elem_of_dom_2 with en. apply lC. by rewrite edual_edual.
      + apply elem_of_union_l, elem_of_union_r, fch_in; done.
    - intros [[H|H]%elem_of_union|H]%elem_of_union.
      + apply elem_fch in H as (o & -> & H1 & H2). apply fch_in; apply dU; tauto.
      + apply elem_fch in H as (o & -> & H1 & H2). apply fch_in; apply dU; tauto.
      + apply chans_mproj_inv in H as (o & -> & Ho). apply elem_of_dom in Ho as [en (Ha & Hb)%lC].
        apply fch_in; apply dU; [left; by eapply dom_in|by right].
  Qed.
End split.

(** ** The two ends of a pair of U are dual up to ≈ *)

Lemma mpair_sdual N en en' : mpair N en en' → sdual en.1.1 en'.1.1.
Proof. intros [_ H]. unfold sdual, seqv. apply sequiv_sym. by apply ssub_df. Qed.

(** ** The composite's restricted channels: the side images and the pairs of U *)

Definition kcover (ha hb : cend → cend) (Ψa Ψb : menv) (qa qb q : config) : Prop :=
  q.1 ⊆ cimg ha qa ∪ cimg hb qb ∪ fch (cU ha hb Ψa Ψb).

(** ** One side, renamed and fused *)

Section side.
  Context (κ : ctable) (N : fuel) (ha hb : cend → cend) (Ψa Ψb Ψs : menv) (qa qb q : config).
  Context (Hc : cutinv N ha hb Ψa Ψb Ψs qa qb q) (Hcs : csplit ha hb qa qb q).

  Lemma ends_free o : o ∈ dom (cU ha hb Ψa Ψb) → ech o ∉ cimg ha qa ∧ ech o ∉ cimg hb qb.
  Proof.
    intros Ho. destruct Hc as [_ _ _ Hi _ _ _ Hcut Hf].
    pose proof Hcs as (_ & _ & _ & _ & _ & _ & HCa & HCb & _).
    destruct (decide (edual o ∈ dom (cU ha hb Ψa Ψb))) as [Hp|Hn].
    - destruct (Hcut o Ho Hp) as (_ & ? & ?). done.
    - assert (o ∈ dom Ψs) as Hs by (rewrite Hi; by apply ifilt_dom).
      pose proof (Hf o Hs) as H. split; intros H'; apply H; [by apply HCa|by apply HCb].
  Qed.

  Lemma A_in_U o : o ∈ dom (mren ha Ψa) → o ∈ dom (cU ha hb Ψa Ψb).
  Proof. intros H. rewrite cU_dom. tss. Qed.
  Lemma B_in_U o : o ∈ dom (mren hb Ψb) → o ∈ dom (cU ha hb Ψa Ψb).
  Proof. intros H. rewrite cU_dom. tss. Qed.

  Lemma ha_dom a : a ∈ dom Ψa → ha a ∈ dom (mren ha Ψa).
  Proof.
    destruct Hc as [Hka _ _ _ _ _ _ _ _]. intros (en & Hen)%elem_of_dom.
    apply elem_of_dom_2 with en. by apply gren_lookup.
  Qed.

  Lemma U_lookup_A o en : mren ha Ψa !! o = Some en → cU ha hb Ψa Ψb !! o = Some en.
  Proof. intros H. destruct Hc as [_ _ Hd _ _ _ _ _ _]. apply cU_lookup; [done|by left]. Qed.

  Lemma fuse_ok_a : fuse_ok ha (fch (mren ha Ψa)) (mproj Ψa) (erase qa).
  Proof.
    pose proof Hcs as (Hha & _ & Hra & _).
    destruct Hc as [Hka _ _ _ Hp _ _ _ _].
    assert (∀ o, pheld (mproj Ψa) (erase qa) o → o ∈ dom Ψa ∨ (ech o ∈ qa.1 ∧ o ∉ dom Ψa)) as Hph.
    { intros o [Ho|Ho]; rewrite ?dom_mproj in Ho; [by left|]. destruct (decide (o ∈ dom Ψa)); [by left|by right]. }
    assert (∀ o1 o2, o1 ∈ dom Ψa → ech o2 ∈ qa.1 → ech (ha o1) ≠ ech (ha o2)) as Hmix.
    { intros o1 o2 H1 H2 E. destruct (ends_free (ha o1)) as [N1 _]; [by apply A_in_U, ha_dom|].
      apply N1. rewrite E, (ech_gch ha o2 Hha). by apply elem_of_map_2. }
    assert (∀ o1 o2, ech o1 ∈ qa.1 → ech o2 ∈ qa.1 → ech (ha o1) = ech (ha o2) → ech o1 = ech o2) as Hres.
    { intros o1 o2 H1 H2 E. rewrite !(ech_gch _ _ Hha) in E. apply (Hra _ _ H1); [by apply live_l|done]. }
    split_and!.
    - done.
    - intros o1 o2 H1 H2 E. apply Hph in H1, H2.
      destruct H1 as [H1|[H1 _]], H2 as [H2|[H2 _]].
      + apply elem_of_dom in H1 as [v1 ?]. apply elem_of_dom in H2 as [v2 ?]. by apply (Hka o1 o2 v1 v2).
      + exfalso. by apply (Hmix o1 o2 H1 H2); rewrite E.
      + exfalso. by apply (Hmix o2 o1 H2 H1); rewrite E.
      + assert (ech o1 = ech o2) as Ec by (apply Hres; [done|done|by rewrite E]).
        apply ech_eq in Ec as [->| ->]; [done|]. exfalso. rewrite (Hha o1) in E. by apply (edual_ne (ha o1)).
    - intros o1 o2 H1 H2 E. apply Hph in H1, H2.
      destruct H1 as [H1|[H1 _]], H2 as [H2|[H2 _]].
      + right. apply fch_in; [by apply ha_dom|]. rewrite <-E. by apply ha_dom.
      + exfalso. apply (Hmix o1 o2 H1 H2). by rewrite E, ech_edual.
      + exfalso. apply (Hmix o2 o1 H2 H1). by rewrite E, ech_edual.
      + left. assert (ech o1 = ech o2) as Ec by (apply Hres; [done|done|by rewrite E, ech_edual]).
        apply ech_eq in Ec as [->| ->]; [|done]. exfalso. symmetry in E. by apply (edual_ne (ha o1)).
    - intros c Hc1 Hc2. apply elem_fch in Hc1 as (o & -> & Ho & _).
      destruct (ends_free o (A_in_U o Ho)) as [N1 _]. by apply N1.
    - rewrite <-(mproj_mren ha Ψa Hka). intros o Ho. apply fch_ends in Ho as [H1 H2].
      apply elem_of_dom in H1 as [en Hen]. apply elem_of_dom in H2 as [en' Hen'].
      destruct (Hp o en en' (U_lookup_A _ _ Hen) (U_lookup_A _ _ Hen')) as [Hm Hpt].
      destruct en as [[S x] f], en' as [[S' x'] f']. simpl in Hpt. subst x'.
      exists S, x, S'. split_and!; [by apply lookup_mproj_Some; eauto|by apply lookup_mproj_Some; eauto|].
      by apply (mpair_sdual N _ _ Hm).
  Qed.

  Lemma mfz_a : mfz (Some N) ha (fch (mren ha Ψa)) Ψa.
  Proof.
    destruct Hc as [Hka _ _ _ Hp _ Hw _ _]. simpl. split.
    - intros o en en' Ho H1 H2. by destruct (Hp o en en' (U_lookup_A _ _ H1) (U_lookup_A _ _ H2)).
    - intros o en Ho. apply (Hw (ha o)). apply U_lookup_A. by apply gren_lookup.
  Qed.

  Lemma side_fused n W T :
    tfree T → pfree (mproj Ψa) → Pm κ (Some N) n W Ψa T (erase qa) →
    Pm κ (Some N) n W (msdrop (fch (mren ha Ψa)) (mren ha Ψa)) T (pfuse ha (fch (mren ha Ψa)) (erase qa)).
  Proof.
    intros HT Hf HP. apply Pm_fuse; [by apply fuse_ok_a| |apply mfz_a|done].
    split_and!; [|done|done]. simpl. pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs). tss.
  Qed.
End side.

(** ** The composite *)

Section cut_pm.
  Context (κ : ctable) (N : fuel) (ha hb : cend → cend) (Ψa Ψb Ψs : menv) (qa qb q : config).
  Context (Hc : cutinv N ha hb Ψa Ψb Ψs qa qb q) (Hcs : csplit ha hb qa qb q)
    (HK : kcover ha hb Ψa Ψb qa qb q).

  Local Notation A := (mren ha Ψa).
  Local Notation B := (mren hb Ψb).
  Local Notation U := (cU ha hb Ψa Ψb).

  Local Lemma Hd : A ##ₘ B.
  Proof. by destruct Hc. Qed.

  Local Lemma eU : U = sU A B.
  Proof. done. Qed.

  Local Lemma fA o : o ∈ dom A → ech o ∉ cimg ha qa ∧ ech o ∉ cimg hb qb.
  Proof. intros H. apply (ends_free N ha hb Ψa Ψb Ψs qa qb q Hc Hcs). rewrite cU_dom. tss. Qed.
  Local Lemma fB o : o ∈ dom B → ech o ∉ cimg ha qa ∧ ech o ∉ cimg hb qb.
  Proof. intros H. apply (ends_free N ha hb Ψa Ψb Ψs qa qb q Hc Hcs). rewrite cU_dom. tss. Qed.


  Local Lemma d1 o : o ∈ dom (sΨ1 A B) → o ∈ dom A ∧ edual o ∉ dom U.
  Proof. intros (en & (Ha & Hn)%l1)%elem_of_dom. split; [by eapply elem_of_dom_2|done]. Qed.
  Local Lemma dC o : o ∈ dom (sΨC A B) → o ∈ dom A ∧ edual o ∈ dom B.
  Proof. intros (en & (Ha & Hn)%lC)%elem_of_dom. split; [by eapply elem_of_dom_2|done]. Qed.
  Local Lemma d2 o : o ∈ dom (sΨ2 A B) → o ∈ dom B ∧ edual o ∉ dom U.
  Proof. intros (en & (Ha & Hn)%l2)%elem_of_dom. split; [by eapply elem_of_dom_2|done]. Qed.
  Local Lemma dD o : o ∈ dom (sΨD A B) → o ∈ dom B ∧ edual o ∈ dom A.
  Proof. intros (en & (Ha & Hn)%lD)%elem_of_dom. split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma AB o : o ∈ dom A → o ∉ dom B.
  Proof. apply dAB, Hd. Qed.

  Local Lemma inU_A o : o ∈ dom A → o ∈ dom U.
  Proof. intros H. rewrite cU_dom. tss. Qed.
  Local Lemma inU_B o : o ∈ dom B → o ∈ dom U.
  Proof. intros H. rewrite cU_dom. tss. Qed.

  Local Lemma chs (X : menv) c : c ∈ chans_of (mproj X) → ∃ o, c = ech o ∧ o ∈ dom X.
  Proof. apply chans_mproj_inv. Qed.

  Local Lemma pairU o en en' : U !! o = Some en → U !! edual o = Some en' → mpair N en en' ∧ en'.1.2 = pt_dual en.1.2.
  Proof. destruct Hc as [_ _ _ _ Hp _ _ _ _]. apply Hp. Qed.

  Local Lemma UA o en : A !! o = Some en → U !! o = Some en.
  Proof. intros H. apply cU_lookup; [apply Hd|by left]. Qed.
  Local Lemma UB o en : B !! o = Some en → U !! o = Some en.
  Proof. intros H. apply cU_lookup; [apply Hd|by right]. Qed.

  Lemma conn_cut : mconn (Some N) (sΨ1 A B) (sΨC A B) (cimg ha qa ∪ fch A) (sΨ2 A B) (sΨD A B) (cimg hb qb ∪ fch B).
  Proof.
    pose proof Hcs as (_ & _ & _ & _ & _ & _ & HCa & HCb & Hab & _).
    destruct Hc as [_ _ _ _ _ _ Hw _ _].
    assert (∀ o1 o2, ech o1 = ech o2 → o2 = o1 ∨ o2 = edual o1) as Ee by (intros; by apply ech_eq).
    split; [split|].
    - apply (proj1 (mdisj _ _)), d1C, Hd.
    - apply (proj1 (mdisj _ _)), d2D, Hd.
    - split.
      + intros o. rewrite !dom_mproj. split.
        * intros (Hb & Ha)%dD. apply elem_of_dom in Ha as [en Hen]. apply elem_of_dom_2 with en. apply lC.
          split; [done|by rewrite edual_edual].
        * intros (Ha & Hb)%dC. rewrite edual_edual in Hb. apply elem_of_dom in Hb as [en Hen]. apply elem_of_dom_2 with en.
          apply lD. split; [done|]. done.
      + intros o S x Ho. apply lookup_mproj_Some in Ho as [f (Ha & Hb)%lC].
        apply elem_of_dom in Hb as [[[S' x'] f'] Hen'].
        destruct (pairU o _ _ (UA _ _ Ha) (UB _ _ Hen')) as [Hm Hpt]. simpl in Hpt. subst x'.
        exists S'. split; [|by apply (mpair_sdual N _ _ Hm)].
        apply lookup_mproj_Some. exists f'. apply lD. split; [done|]. rewrite edual_edual. by eapply elem_of_dom_2.
    - intros o. rewrite !dom_mproj. intros (Ha & Hn)%d1 H2%d1. apply Hn, inU_A. tauto.
    - intros o. rewrite !dom_mproj. intros (Ha & Hn)%d2 H2%d2. apply Hn, inU_B. tauto.
    - intros o. rewrite !dom_mproj. intros (Ha & Hb)%dC (Ha2 & _)%dC. by apply (AB _ Ha2).
    - intros c (o1 & -> & H1)%chs (o2 & E & H2)%chs. apply d1 in H1 as [H1 N1]. apply d2 in H2 as [H2 _].
      destruct (Ee _ _ E) as [->| ->]; [by apply (AB _ H1)|]. by apply N1, inU_B.
    - intros c (o1 & -> & H1)%chs (o2 & E & H2)%chs. apply d1 in H1 as [H1 N1]. apply dC in H2 as [H2 Hb].
      destruct (Ee _ _ E) as [->| ->]; [by apply N1, inU_B|]. by apply N1, inU_A.
    - intros c (o1 & -> & H1)%chs (o2 & E & H2)%chs. apply d2 in H1 as [H1 N1]. apply dC in H2 as [H2 Hb].
      destruct (Ee _ _ E) as [->| ->]; [by apply (AB _ H2)|]. by apply N1, inU_A.
    - intros c [Hc1|Hc1]%elem_of_union [Hc2|Hc2]%elem_of_union.
      + by apply (Hab c).
      + apply elem_fch in Hc2 as (o & -> & Ho & _). by destruct (fB o Ho).
      + apply elem_fch in Hc1 as (o & -> & Ho & _). by destruct (fA o Ho).
      + apply elem_fch in Hc1 as (o & -> & Ho & Ho'). apply elem_fch in Hc2 as (o' & E & Hb & Hb').
        destruct (Ee _ _ E) as [->| ->]; [by apply (AB _ Ho)|]. by apply (AB _ Ho').
    - intros c [Hc1|Hc1]%elem_of_union Hc2.
      + apply elem_of_union in Hc2 as [[Hc2|Hc2]%elem_of_union|Hc2]; apply chs in Hc2 as (o & -> & Ho).
        * apply d1 in Ho as [Ho _]. by destruct (fA o Ho).
        * apply d2 in Ho as [Ho _]. by destruct (fB o Ho).
        * apply dC in Ho as [Ho _]. by destruct (fA o Ho).
      + apply elem_of_union in Hc2 as [[Hc2|Hc2]%elem_of_union|Hc2]; apply chs in Hc2 as (o & -> & Ho);
          apply fch_ends in Hc1 as [Ha Ha'].
        * apply d1 in Ho as [_ Hn]. by apply Hn, inU_A.
        * apply d2 in Ho as [Ho _]. by apply (AB _ Ha).
        * apply dC in Ho as [_ Hb]. by apply (AB _ Ha').
    - intros c [Hc1|Hc1]%elem_of_union Hc2.
      + apply elem_of_union in Hc2 as [[Hc2|Hc2]%elem_of_union|Hc2]; apply chs in Hc2 as (o & -> & Ho).
        * apply d1 in Ho as [Ho _]. by destruct (fA o Ho).
        * apply d2 in Ho as [Ho _]. by destruct (fB o Ho).
        * apply dC in Ho as [Ho _]. by destruct (fA o Ho).
      + apply elem_of_union in Hc2 as [[Hc2|Hc2]%elem_of_union|Hc2]; apply chs in Hc2 as (o & -> & Ho);
          apply fch_ends in Hc1 as [Hb Hb'].
        * apply d1 in Ho as [Ho _]. by apply (AB _ Ho).
        * apply d2 in Ho as [_ Hn]. by apply Hn, inU_B.
        * apply dC in Ho as [Ho _]. by apply (AB _ Ho).
    - simpl. split_and!.
      + intros o en en' (Ha & _)%lC (Hb & _)%lD. by destruct (pairU o en en' (UA _ _ Ha) (UB _ _ Hb)).
      + intros o en (Ha & _)%l1. by apply (Hw o), UA.
      + intros o en (Ha & _)%lC. by apply (Hw o), UA.
      + intros o en (Ha & _)%l2. by apply (Hw o), UB.
      + intros o en (Ha & _)%lD. by apply (Hw o), UB.
  Qed.

  Lemma C_eq : q.1 = cimg ha qa ∪ fch A ∪ (cimg hb qb ∪ fch B) ∪ chans_of (mproj (sΨC A B)).
  Proof.
    pose proof Hcs as (_ & _ & _ & _ & _ & _ & HCa & HCb & _).
    destruct Hc as [_ _ _ _ _ _ _ Hcut _].
    pose proof (L4 A B Hd) as E4.
    assert (fch U ⊆ q.1) as HU.
    { intros c (o & -> & H1 & H2)%elem_fch. by destruct (Hcut o H1 H2). }
    apply set_eq. intros c. split.
    - intros Hq. apply HK in Hq. rewrite eU, E4 in Hq. tss.
    - intros Hq. rewrite eU, E4 in HU. tss.
  Qed.

  Lemma soup_eq : soup q.2 = emapE ha (soup qa.2) ⊎ emapE hb (soup qb.2).
  Proof.
    pose proof Hcs as (_ & _ & _ & _ & EM & Hdom & _).
    rewrite EM, soup_union by (by apply sideM_disj). unfold sideM. by rewrite !soup_fmap.
  Qed.

  Theorem cut_pm n W T :
    tfree T → pfree (mproj Ψa) → pfree (mproj Ψb) →
    Pm κ (Some N) n W Ψa T (erase qa) → Pm κ (Some N) n W Ψb TUnit (erase qb) →
    Pm κ (Some N) n W Ψs T (erase q).
  Proof.
    intros HT Hfa Hfb HPa HPb.
    pose proof (side_fused κ N ha hb Ψa Ψb Ψs qa qb q Hc Hcs n W T HT Hfa HPa) as H1.
    pose proof (side_fused κ N hb ha Ψb Ψa Ψs qb qa q (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs)
      n W TUnit tfree_unit Hfb HPb) as H2.
    rewrite (L1 A B Hd) in H1. rewrite (L2 A B Hd) in H2.
    pose proof (sem_pm_connect κ (Some N) n W _ _ _ _ _ _ T HT H1 H2 conn_cut) as H.
    destruct Hc as [_ _ _ Hi _ _ _ _ _].
    rewrite Hi, eU, (L3 A B Hd).
    assert (erase q = pconn (pfuse ha (fch A) (erase qa)) (pfuse hb (fch B) (erase qb)) (chans_of (mproj (sΨC A B)))) as ->;
      [|exact H].
    unfold pconn, pfuse, erase. f_equal; [exact C_eq|exact soup_eq].
  Qed.
End cut_pm.

(** ** No two ends of one channel in a side interface, along side runs *)

Definition pfreeM (Ψ : menv) : Prop := ∀ o, o ∈ dom Ψ → edual o ∉ dom Ψ.

Lemma pfreeM_iff Ψ : pfree (mproj Ψ) ↔ pfreeM Ψ.
Proof. unfold pfree, pfreeM. by rewrite dom_mproj. Qed.

Lemma pfreeM_insert Ψ o en : o ∈ dom Ψ → pfreeM Ψ → pfreeM (<[o := en]> Ψ).
Proof.
  intros Ho Hf o'. rewrite dom_insert_L. assert ({[o]} ∪ dom Ψ = dom Ψ) as -> by tss. apply Hf.
Qed.

Lemma pfreeM_sub Ψ Ψ' : dom Ψ' ⊆ dom Ψ → pfreeM Ψ → pfreeM Ψ'.
Proof. intros Hs Hf o Ho Hd. apply (Hf o); [by apply Hs|by apply Hs]. Qed.

Lemma pfreeM_mrecv Ψ Ψin : pfreeM Ψ → pfreeM (mrecv_env Ψ Ψin).
Proof.
  intros Hf o (en & Hen)%elem_of_dom (en' & Hen')%elem_of_dom.
  apply mrecv_env_lookup in Hen as [[H1 H2]|[H1 [H2 H3]]];
  apply mrecv_env_lookup in Hen' as [[H1' H2']|[H1' [H2' H3']]]; rewrite ?edual_edual in *.
  - apply (Hf o); by eapply elem_of_dom_2.
  - apply H2'. by eapply elem_of_dom_2.
  - apply H2'. by eapply elem_of_dom_2.
  - apply H3. by eapply elem_of_dom_2.
Qed.

Lemma pfree_ooffer κ N C σ Ψ W Ψ' W' K : pfree (mproj Ψ) → ooffer κ N C σ Ψ W Ψ' W' K → pfree (mproj Ψ').
Proof.
  rewrite !pfreeM_iff. intros Hf Ho. destruct σ as [o v|o v|o|o b|o b|os].
  - destruct Ho as (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Hlo & _ & Hvr & Hdel & _ & Hss & _ & Hpe & _ & _ & ->).
    destruct Hss as (Hs1 & Hs2 & _).
    assert (∀ y, y ∈ dom Ψe → edual y ∈ dom Θe ∧ y ∉ dom Θe) as HE.
    { intros y Hy. rewrite <-dom_mproj, Hpe in Hy. by apply Hs2. }
    assert (∀ y, y ∈ dom Ψe → y ∉ dom Ψ ∧ edual y ∉ dom Ψ) as HEΨ.
    { intros y Hy. destruct (HE y Hy) as [H1 _]. destruct (Hs1 _ H1) as [N1 N2]. rewrite dom_mproj in N1, N2.
      rewrite edual_edual in N2. tauto. }
    assert (∀ y, y ∈ dom Ψr → y ∈ dom Ψ) as HR.
    { intros y Hy. assert (y ∈ dom (delete o Ψ)) as H by (rewrite Hdel, dom_union_L; tss).
      rewrite dom_delete_L in H. tss. }
    assert (o ∈ dom Ψ) as Ho by (by eapply elem_of_dom_2).
    intros y Hy Hy'. rewrite dom_insert_L, dom_union_L in Hy, Hy'.
    apply elem_of_union in Hy as [Hy|[Hy|Hy]%elem_of_union]; apply elem_of_union in Hy' as [Hy'|[Hy'|Hy']%elem_of_union];
      try apply elem_of_singleton in Hy; try apply elem_of_singleton in Hy'; subst.
    + by apply (edual_ne o).
    + apply (Hf o Ho). by apply HR.
    + destruct (HEΨ _ Hy') as [_ X]. rewrite edual_edual in X. done.
    + apply (Hf y); [by apply HR|done].
    + apply (Hf y); by apply HR.
    + destruct (HEΨ _ Hy') as [_ X]. rewrite edual_edual in X. by apply X, HR.
    + destruct (HEΨ _ Hy) as [_ X]. done.
    + destruct (HEΨ _ Hy) as [_ X]. by apply X, HR.
    + destruct (HE _ Hy) as [H1 _]. destruct (HE _ Hy') as [_ H2]. done.
  - destruct Ho as (_ & S0 & x & fm & m & U & S & Ψin & Hlo & _ & _ & _ & _ & _ & -> & _).
    apply pfreeM_mrecv, pfreeM_insert; [by eapply elem_of_dom_2|done].
  - destruct Ho as (_ & _ & S0 & x & fm & _ & _ & ->). apply (pfreeM_sub Ψ); [rewrite dom_delete_L; tss|done].
  - destruct Ho as (_ & _ & S0 & x & fm & S1 & S2 & Hlo & _ & ->). apply pfreeM_insert; [by eapply elem_of_dom_2|done].
  - destruct Ho as (_ & _ & S0 & x & fm & S1 & S2 & Hlo & _ & ->). apply pfreeM_insert; [by eapply elem_of_dom_2|done].
  - destruct Ho as (_ & _ & o1 & o2 & S1 & S2 & x & fm1 & fm2 & _ & _ & _ & _ & ->).
    apply (pfreeM_sub Ψ); [rewrite !dom_delete_L; tss|done].
Qed.

Lemma pfree_ctau N C ev Ψ Ψ' : pfree (mproj Ψ) → ctau (Some N) C ev Ψ Ψ' → pfree (mproj Ψ').
Proof.
  rewrite !pfreeM_iff. intros Hf [[Hm1 Hm2] _]. destruct (mlinked_dec C Ψ ev) as [[o Ho]|Hno].
  - destruct (Hm1 o Ho) as (en & en' & Hen & _ & ->). apply pfreeM_insert; [by eapply elem_of_dom_2|done].
  - by rewrite (Hm2 Hno).
Qed.
