(** * P from a soup (P_LF v2, stage 3)

    A configuration whose threads are each in E at mode [Some N] at their
    part of one environment Θ, with the restricted channels C held as dual
    pairs within Θ and the rest of Θ free of dual pairs, is in P at the
    interface of Θ outside C. The proof composes the threads one at a time
    by P-Connect, each thread by P-Term:

      pm_threads : … → Pm κ (Some N) n W (mfiltC C Θ) T (C, soup M)

    [pm_soup] reads it off a soup state: the threads of a soup are in P at
    the world of the state, at the interface whose views are the real
    counters of K. *)

From GV Require Import compat.PTerm soup.LFCompose.

Section single.
  Context (κ : ctable) (N : fuel) (n : Ix) (W : world).

  (** Θ holds the restricted channels C as dual pairs. *)
  Definition cpairs (C : gset chan) (Θ : menv) : Prop :=
    ∀ o en, ech o ∈ C → Θ !! o = Some en →
      ∃ en', Θ !! edual o = Some en' ∧ en'.1.2 = pt_dual en.1.2 ∧ sdual en.1.1 en'.1.1 ∧ mpair N en en'.

  Definition cfree (C : gset chan) (Θ : menv) : Prop :=
    ∀ o, o ∈ dom Θ → ech o ∉ C → edual o ∉ dom Θ.

  Definition cheld (C : gset chan) (Θ : menv) : Prop := ∀ c, c ∈ C → EPos c ∈ dom Θ.

  Lemma cheld_end C Θ o : cpairs C Θ → cheld C Θ → ech o ∈ C → o ∈ dom Θ.
  Proof.
    intros Hp Hh Hc. pose proof (Hh _ Hc) as Hd. destruct o as [c|c]; simpl in *; [done|].
    apply elem_of_dom in Hd as [en Hen]. destruct (Hp (EPos c) en Hc Hen) as (en' & He & _).
    simpl in He. by eapply elem_of_dom_2.
  Qed.

  Lemma pm_single C (Θ : menv) e T :
    tfree T → cpairs C Θ → cfree C Θ → cheld C Θ → mwf Θ →
    Em κ (Some N) n W Θ T ∅ None e →
    Pm κ (Some N) n W (mfiltC C Θ) T (C, {[+ e +]}).
  Proof.
    intros HT Hp Hf Hh Hw He.
    set (Σ := filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) (mproj Θ)).
    set (ΘB := filter (λ oe : cend * (sty * point), ech oe.1 ∈ C) (mproj Θ)).
    assert (sth (mproj Θ) Σ ΘB C) as Hs.
    { constructor.
      - subst Σ ΘB. rewrite map_union_comm.
        + symmetry. apply map_filter_union_complement.
        + apply map_disjoint_sym, map_disjoint_filter_complement.
      - intros o. subst ΘB. rewrite elem_of_dom. split.
        + intros [v Hv]. apply map_lookup_filter_Some in Hv as [_ Hv]. done.
        + intros Hc. pose proof (cheld_end C Θ o Hp Hh Hc) as Hd. rewrite <-dom_mproj in Hd.
          apply elem_of_dom in Hd as [v Hv]. exists v. by apply map_lookup_filter_Some.
      - intros c Hc1 Hc2. unfold chans_of in Hc1. apply elem_of_map in Hc1 as (o & -> & Ho).
        subst Σ. apply elem_of_dom in Ho as [v Hv]. apply map_lookup_filter_Some in Hv as [_ Hv]. done.
      - intros o Ho Ho'. subst Σ. apply elem_of_dom in Ho as [v Hv], Ho' as [v' Hv'].
        apply map_lookup_filter_Some in Hv as [Hv Hc], Hv' as [Hv' _].
        apply (Hf o); [rewrite <-dom_mproj; by eapply elem_of_dom_2|done|].
        rewrite <-dom_mproj. by eapply elem_of_dom_2.
      - intros o Hc. pose proof (cheld_end C Θ o Hp Hh Hc) as Hd.
        apply elem_of_dom in Hd as [en Hen]. destruct (Hp o en Hc Hen) as (en' & Hen' & Hx & Hsd & _).
        exists en.1.1, en.1.2, en'.1.1. subst ΘB. rewrite !map_lookup_filter_Some, !lookup_mproj, Hen, Hen'.
        simpl. rewrite ech_edual. destruct en as [[S x] fm], en' as [[S' x'] fm']; simpl in *; subst x'. split_and!; done. }
    destruct (msth_canon (Some N) Θ Σ ΘB C Hs) as [Hm _].
    { split; [done|]. intros o en en' Hc H1 H2. destruct (Hp o en Hc H1) as (en'' & H3 & _ & _ & Hpr).
      rewrite H2 in H3. by injection H3 as ->. }
    exact (sem_pm_term κ (Some N) n W Θ _ _ C e T HT Hm He).
  Qed.
End single.

(** ** Splitting off one thread *)

Section split.
  Context (N : fuel) (ow : cend → nat) (t : nat) (Θ : menv) (C : gset chan).
  Context (Hp : cpairs N C Θ) (Hf : cfree C Θ) (Hh : cheld C Θ).

  Definition sp1 : menv := filter (λ oe : cend * mentry, ow oe.1 ≠ t) Θ.
  Definition spt : menv := filter (λ oe : cend * mentry, ow oe.1 = t) Θ.
  Definition both (Θ' : menv) (c : chan) : Prop := EPos c ∈ dom Θ' ∧ ENeg c ∈ dom Θ'.
  Global Instance both_dec Θ' c : Decision (both Θ' c). Proof. unfold both. apply _. Defined.
  Definition sC1 : gset chan := filter (both sp1) C.
  Definition sCt : gset chan := filter (both spt) C.
  Definition sD : gset chan := filter (λ c, ¬ both sp1 c ∧ ¬ both spt c) C.

  Lemma sp1_lookup o en : sp1 !! o = Some en ↔ Θ !! o = Some en ∧ ow o ≠ t.
  Proof. unfold sp1. by rewrite map_lookup_filter_Some. Qed.
  Lemma spt_lookup o en : spt !! o = Some en ↔ Θ !! o = Some en ∧ ow o = t.
  Proof. unfold spt. by rewrite map_lookup_filter_Some. Qed.
  Lemma sp1_dom o : o ∈ dom sp1 ↔ o ∈ dom Θ ∧ ow o ≠ t.
  Proof. rewrite !elem_of_dom. split; [intros [en H]; apply sp1_lookup in H as [H ?]; eauto|].
    intros [[en H] ?]. exists en. by apply sp1_lookup. Qed.
  Lemma spt_dom o : o ∈ dom spt ↔ o ∈ dom Θ ∧ ow o = t.
  Proof. rewrite !elem_of_dom. split; [intros [en H]; apply spt_lookup in H as [H ?]; eauto|].
    intros [[en H] ?]. exists en. by apply spt_lookup. Qed.

  Lemma both_iff Θ' o : both Θ' (ech o) ↔ o ∈ dom Θ' ∧ edual o ∈ dom Θ'.
  Proof. unfold both. apply (both_ends (λ o, o ∈ dom Θ')). Qed.

  Lemma pair_dom o : ech o ∈ C → o ∈ dom Θ ∧ edual o ∈ dom Θ.
  Proof.
    intros Hc. split; [by apply (cheld_end N C Θ o Hp Hh)|].
    apply (cheld_end N C Θ (edual o) Hp Hh). by rewrite ech_edual.
  Qed.

  (** An end of a channel of D on one side has its partner on the other. *)
  Lemma sD_t o : ech o ∈ sD → o ∈ dom spt → edual o ∈ dom sp1.
  Proof.
    intros Hd Ho. apply elem_of_filter in Hd as [[_ Hnt] Hc]. destruct (pair_dom o Hc) as [_ H2].
    apply sp1_dom. split; [done|]. intros He. apply Hnt, both_iff. split; [done|].
    apply spt_dom. split; [done|exact He].
  Qed.
  Lemma sD_1 o : ech o ∈ sD → o ∈ dom sp1 → edual o ∈ dom spt.
  Proof.
    intros Hd Ho. apply elem_of_filter in Hd as [[Hn1 _] Hc]. destruct (pair_dom o Hc) as [_ H2].
    apply spt_dom. split; [done|]. destruct (decide (ow (edual o) = t)) as [|He]; [done|].
    exfalso. apply Hn1, both_iff. split; [done|]. apply sp1_dom. split; [done|exact He].
  Qed.

  Lemma sp_side o : o ∈ dom Θ → o ∈ dom sp1 ∨ o ∈ dom spt.
  Proof. intros Ho. rewrite sp1_dom, spt_dom. destruct (decide (ow o = t)); tauto. Qed.

  Lemma sp_excl o : o ∈ dom sp1 → o ∈ dom spt → False.
  Proof. rewrite sp1_dom, spt_dom. tauto. Qed.

  Lemma split_C : C = sC1 ∪ sCt ∪ sD.
  Proof.
    apply set_eq. intros c. unfold sC1, sCt, sD. rewrite !elem_of_union, !elem_of_filter.
    split; [|tauto]. intros Hc. destruct (decide (both sp1 c)); [tauto|].
    destruct (decide (both spt c)); tauto.
  Qed.

  Lemma cpairs_sub (Θ' : menv) C' : C' ⊆ C → (∀ o en, Θ' !! o = Some en → Θ !! o = Some en) →
    (∀ c, c ∈ C' → both Θ' c) → cpairs N C' Θ'.
  Proof.
    intros HC HΘ Hb o en Hc Ho. destruct (Hp o en (HC _ Hc) (HΘ _ _ Ho)) as (en' & H1 & H2).
    exists en'. split; [|done]. pose proof (proj1 (both_iff Θ' o) (Hb _ Hc)) as [_ Hb'].
    apply elem_of_dom in Hb' as [en'' He]. pose proof (HΘ _ _ He) as He2. rewrite He2 in H1. injection H1 as ->. exact He.
  Qed.

  Lemma cfree_sub (Θ' : menv) C' : C' = filter (both Θ') C → dom Θ' ⊆ dom Θ → cfree C' Θ'.
  Proof.
    intros -> Hd o Ho Hc He. destruct (decide (ech o ∈ C)) as [Hin|Hout].
    - apply Hc, elem_of_filter. split; [|done]. by apply both_iff.
    - apply (Hf o); [set_solver|done|set_solver].
  Qed.

  Lemma cheld_sub (Θ' : menv) : cheld (filter (both Θ') C) Θ'.
  Proof. intros c Hc. apply elem_of_filter in Hc as [[H _] _]. done. Qed.
End split.

Section split_eqs.
  Context (N : fuel) (ow : cend → nat) (t : nat) (Θ : menv) (C : gset chan).
  Context (Hp : cpairs N C Θ) (Hf : cfree C Θ) (Hh : cheld C Θ) (Hw : mwf Θ).
  Local Notation Θ1 := (sp1 ow t Θ).
  Local Notation Θt := (spt ow t Θ).
  Local Notation D := (sD ow t Θ C).
  Definition fD (X : menv) : menv := filter (λ oe : cend * mentry, ech oe.1 ∈ D) X.

  Lemma fD_lookup X o en : fD X !! o = Some en ↔ X !! o = Some en ∧ ech o ∈ D.
  Proof. unfold fD. by rewrite map_lookup_filter_Some. Qed.

  Lemma sD_C c : c ∈ D → c ∈ C.
  Proof. intros Hc. by apply elem_of_filter in Hc as [_ Hc]. Qed.

  Lemma sD_not1 o : o ∈ dom Θ1 → ech o ∈ C → ech o ∉ sC1 ow t Θ C ↔ ech o ∈ D.
  Proof.
    intros Ho Hc. unfold sC1, sD. rewrite !elem_of_filter. split.
    - intros Hn. split; [|done]. split; [intros Hb; by apply Hn|].
      intros Hb. pose proof (proj1 (both_iff (spt ow t Θ) o) Hb) as [Hb' _]. by apply (sp_excl ow t Θ o).
    - intros [[Hn _] _] [Hb _]. by apply Hn.
  Qed.

  Lemma sD_nott o : o ∈ dom Θt → ech o ∈ C → ech o ∉ sCt ow t Θ C ↔ ech o ∈ D.
  Proof.
    intros Ho Hc. unfold sCt, sD. rewrite !elem_of_filter. split.
    - intros Hn. split; [|done]. split; [|intros Hb; by apply Hn].
      intros Hb. pose proof (proj1 (both_iff (sp1 ow t Θ) o) Hb) as [Hb' _]. by apply (sp_excl ow t Θ o).
    - intros [[_ Hn] _] [Hb _]. by apply Hn.
  Qed.

  Lemma eq_side (X : menv) (Cx : gset chan) : (∀ o, o ∈ dom X → ech o ∈ C → ech o ∉ Cx ↔ ech o ∈ D) →
    (∀ c, c ∈ Cx → c ∈ C) → (∀ c, c ∈ D → c ∈ C) →
    mfiltC Cx X = mfiltC C X ∪ fD X.
  Proof.
    intros Hx HCx HD. apply map_eq_some. intros o en. rewrite lookup_union_Some_raw, !mfiltC_lookup, fD_lookup.
    destruct (decide (ech o ∈ C)) as [Hc|Hc].
    - split.
      + intros [Ho Hn]. right. split; [|split; [done|]].
        * apply eq_None_not_Some. intros [en' He]. apply mfiltC_lookup in He as [_ He]. done.
        * apply (Hx o); [by eapply elem_of_dom_2|done|done].
      + intros [[_ Hn]|[_ [Ho Hd]]]; [done|]. split; [done|]. apply (Hx o); [by eapply elem_of_dom_2|done|done].
    - split.
      + intros [Ho Hn]. by left.
      + intros [[Ho _]|[_ [Ho Hd]]]; [split; [done|]; intros Hc'; by apply Hc, HCx|].
        exfalso. by apply Hc, HD.
  Qed.

  Lemma eq_side1 : mfiltC (sC1 ow t Θ C) Θ1 = mfiltC C Θ1 ∪ fD Θ1.
  Proof.
    apply eq_side; [intros o Ho Hc; by apply sD_not1| |exact sD_C].
    intros c Hc. by apply elem_of_filter in Hc as [_ Hc].
  Qed.

  Lemma eq_sidet : mfiltC (sCt ow t Θ C) Θt = mfiltC C Θt ∪ fD Θt.
  Proof.
    apply eq_side; [intros o Ho Hc; by apply sD_nott| |exact sD_C].
    intros c Hc. by apply elem_of_filter in Hc as [_ Hc].
  Qed.

  Lemma eq_iface : mfiltC C Θ1 ∪ mfiltC C Θt = mfiltC C Θ.
  Proof.
    apply map_eq_some. intros o en. rewrite lookup_union_Some_raw, !mfiltC_lookup, sp1_lookup, spt_lookup.
    split.
    - intros [[[Ho _] Hc]|[_ [[Ho _] Hc]]]; done.
    - intros [Ho Hc]. destruct (decide (ow o = t)) as [Et|Et].
      + right. split; [|done]. apply eq_None_not_Some. intros [en' He].
        rewrite mfiltC_lookup, sp1_lookup in He. tauto.
      + left. done.
  Qed.

  Lemma eq_chans : chans_of (mproj (fD Θ1)) = D.
  Proof.
    apply set_eq. intros c. rewrite elem_of_chans_of_iff, dom_mproj. split.
    - intros (o & -> & Ho). apply elem_of_dom in Ho as [en He]. by apply fD_lookup in He as [_ ?].
    - intros Hc. destruct (pair_dom N Θ C Hp Hh (EPos c) (sD_C c Hc)) as [H1 H2].
      destruct (sp_side ow t Θ (EPos c) H1) as [Ho|Ho].
      + exists (EPos c). split; [done|]. apply elem_of_dom in Ho as [en He]. apply elem_of_dom.
        exists en. by apply fD_lookup.
      + exists (ENeg c). split; [done|]. pose proof (sD_t N ow t Θ C Hp Hh (EPos c) Hc Ho) as Ho'.
        simpl in Ho'. apply elem_of_dom in Ho' as [en He]. apply elem_of_dom. exists en. by apply fD_lookup.
  Qed.

  Lemma eq_C : C = sC1 ow t Θ C ∪ sCt ow t Θ C ∪ chans_of (mproj (fD Θ1)).
  Proof. rewrite eq_chans. apply split_C. Qed.

  Lemma split_mconn : mconn (Some N) (mfiltC C Θ1) (fD Θ1) (sC1 ow t Θ C) (mfiltC C Θt) (fD Θt) (sCt ow t Θ C).
  Proof.
    assert (∀ o, ech o ∈ C → ∃ en, Θ !! o = Some en) as Hin.
    { intros o Hc. apply elem_of_dom. by apply (pair_dom N Θ C Hp Hh o Hc). }
    assert (∀ X : menv, X ⊆ Θ → ∀ o, o ∈ dom (mproj (mfiltC C X)) → o ∈ dom X ∧ ech o ∉ C) as HmC.
    { intros X _ o Ho. rewrite dom_mproj in Ho. apply elem_of_dom in Ho as [en He].
      apply mfiltC_lookup in He as [He Hc]. split; [by eapply elem_of_dom_2|done]. }
    assert (∀ X : menv, ∀ o, o ∈ dom (mproj (fD X)) → o ∈ dom X ∧ ech o ∈ D) as HmD.
    { intros X o Ho. rewrite dom_mproj in Ho. apply elem_of_dom in Ho as [en He].
      apply fD_lookup in He as [He Hc]. split; [by eapply elem_of_dom_2|done]. }
    assert (Θ1 ⊆ Θ) as S1 by apply map_filter_subseteq.
    assert (Θt ⊆ Θ) as St by apply map_filter_subseteq.
    assert (∀ X : menv, X ⊆ Θ → pfree (mproj (mfiltC C X))) as Hfr.
    { intros X HX o Ho Ho'. destruct (HmC X HX o Ho) as [H1 Hc]. destruct (HmC X HX _ Ho') as [H2 _].
      apply (Hf o); [eapply elem_of_weaken; [exact H1|by apply subseteq_dom]|done|].
      eapply elem_of_weaken; [exact H2|by apply subseteq_dom]. }
    split; [split|].
    - apply map_disjoint_spec. intros o v1 v2 H1 H2.
      apply lookup_mproj_Some in H1 as [? H1], H2 as [? H2].
      apply mfiltC_lookup in H1 as [_ Hc]. apply fD_lookup in H2 as [_ Hd]. by apply Hc, sD_C.
    - apply map_disjoint_spec. intros o v1 v2 H1 H2.
      apply lookup_mproj_Some in H1 as [? H1], H2 as [? H2].
      apply mfiltC_lookup in H1 as [_ Hc]. apply fD_lookup in H2 as [_ Hd]. by apply Hc, sD_C.
    - split.
      + intros o. rewrite !dom_mproj. split.
        * intros Ho. apply elem_of_dom in Ho as [en He]. apply fD_lookup in He as [He Hd].
          apply spt_lookup in He as [He Ht]. pose proof (sD_t N ow t Θ C Hp Hh o Hd ltac:(apply spt_dom; split; [by eapply elem_of_dom_2|done])) as H1.
          apply elem_of_dom in H1 as [en' He']. apply elem_of_dom. exists en'. apply fD_lookup. by rewrite ech_edual.
        * intros Ho. apply elem_of_dom in Ho as [en He]. apply fD_lookup in He as [He Hd].
          rewrite ech_edual in Hd. pose proof (sD_1 N ow t Θ C Hp Hh (edual o) ltac:(by rewrite ech_edual) ltac:(by eapply elem_of_dom_2)) as H1.
          rewrite edual_edual in H1. apply elem_of_dom in H1 as [en' He']. apply elem_of_dom. exists en'. by apply fD_lookup.
      + intros o S x Ho. apply lookup_mproj_Some in Ho as [fm Ho]. apply fD_lookup in Ho as [Ho Hd].
        pose proof (sD_1 N ow t Θ C Hp Hh o Hd ltac:(by eapply elem_of_dom_2)) as H1.
        apply elem_of_dom in H1 as [en' He']. pose proof He' as He2. apply spt_lookup in He2 as [He2 _].
        apply sp1_lookup in Ho as [Ho _].
        destruct (Hp o _ (sD_C _ Hd) Ho) as (en'' & E & Hx & Hsd & _). rewrite He2 in E. injection E as <-.
        assert (ech (edual o) ∈ D) as Hd' by (rewrite ech_edual; exact Hd).
        exists en'.1.1. rewrite lookup_mproj. rewrite (proj2 (fD_lookup _ (edual o) en') (conj He' Hd')).
        simpl. destruct en' as [[S' x'] fm']. simpl in *. subst x'. by split.
    - by apply Hfr.
    - by apply Hfr.
    - intros o Ho Ho'. destruct (HmD _ o Ho) as [H1 Hd]. destruct (HmD _ _ Ho') as [H2 _].
      pose proof (sD_1 N ow t Θ C Hp Hh o Hd H1). by apply (sp_excl ow t Θ (edual o)).
    - intros c Hc1 Hc2. apply elem_of_chans_of_iff in Hc1 as (o1 & -> & H1), Hc2 as (o2 & E & H2).
      destruct (HmC _ S1 o1 H1) as [D1 Cn]. destruct (HmC _ St o2 H2) as [D2 _].
      destruct (ech_inj_dual o1 o2 E) as [E1|E1]; subst o1; [by apply (sp_excl ow t Θ o2)|].
      apply (Hf (edual o2)); [eapply elem_of_weaken; [exact D1|by apply subseteq_dom]|done|].
      rewrite edual_edual. eapply elem_of_weaken; [exact D2|by apply subseteq_dom].
    - intros c Hc1 Hc2. apply elem_of_chans_of_iff in Hc1 as (o1 & -> & H1), Hc2 as (o2 & E & H2).
      destruct (HmC _ S1 o1 H1) as [_ Cn]. destruct (HmD _ o2 H2) as [_ Hd]. rewrite E in Cn. by apply Cn, sD_C.
    - intros c Hc1 Hc2. apply elem_of_chans_of_iff in Hc1 as (o1 & -> & H1), Hc2 as (o2 & E & H2).
      destruct (HmC _ St o1 H1) as [_ Cn]. destruct (HmD _ o2 H2) as [_ Hd]. rewrite E in Cn. by apply Cn, sD_C.
    - intros c Hc1 Hc2. apply elem_of_filter in Hc1 as [[B1 _] _], Hc2 as [[B2 _] _].
      by apply (sp_excl ow t Θ (EPos c)).
    - intros c Hc1 Hc2. apply elem_of_filter in Hc1 as [Hb Hc]. rewrite !elem_of_union in Hc2.
      destruct Hc2 as [[Hc2|Hc2]|Hc2]; apply elem_of_chans_of_iff in Hc2 as (o & -> & Ho).
      + by destruct (HmC _ S1 o Ho).
      + by destruct (HmC _ St o Ho).
      + destruct (HmD _ o Ho) as [_ Hd]. apply elem_of_filter in Hd as [[Hn _] _]. by apply Hn.
    - intros c Hc1 Hc2. apply elem_of_filter in Hc1 as [Hb Hc]. rewrite !elem_of_union in Hc2.
      destruct Hc2 as [[Hc2|Hc2]|Hc2]; apply elem_of_chans_of_iff in Hc2 as (o & -> & Ho).
      + by destruct (HmC _ S1 o Ho).
      + by destruct (HmC _ St o Ho).
      + destruct (HmD _ o Ho) as [_ Hd]. apply elem_of_filter in Hd as [[_ Hn] _]. by apply Hn.
    - split_and!.
      + intros o en en' Ho Ho'. apply fD_lookup in Ho as [Ho Hd], Ho' as [Ho' _].
        apply sp1_lookup in Ho as [Ho _]. apply spt_lookup in Ho' as [Ho' _].
        destruct (Hp o en (sD_C _ Hd) Ho) as (en'' & E & _ & _ & Hm). rewrite Ho' in E. by injection E as ->.
      + eapply mwf_le; [|exact Hw]. etrans; [apply map_filter_subseteq|exact S1].
      + eapply mwf_le; [|exact Hw]. etrans; [apply map_filter_subseteq|exact S1].
      + eapply mwf_le; [|exact Hw]. etrans; [apply map_filter_subseteq|exact St].
      + eapply mwf_le; [|exact Hw]. etrans; [apply map_filter_subseteq|exact St].
  Qed.
End split_eqs.

(** ** The threads of a configuration, one at a time *)

Definition ownd (ow : cend → nat) (t : nat) (Θ : menv) : menv := filter (λ oe : cend * mentry, ow oe.1 = t) Θ.

Lemma ownd_sp1 ow t t' Θ : t' ≠ t → ownd ow t' (sp1 ow t Θ) = ownd ow t' Θ.
Proof.
  intros Hne. apply map_eq_some. intros o en. unfold ownd. rewrite !map_lookup_filter_Some, sp1_lookup.
  simpl. split; [tauto|]. intros [? <-]. tauto.
Qed.

Section threads.
  Context (κ : ctable) (N : fuel) (n : Ix) (W : world) (T : ty) (HT : tfree T).
  Context (ow : cend → nat) (t0 : nat) (e0 : expr).

  Lemma pm_threads (M' : gmap nat expr) : ∀ Θ C,
    M' !! t0 = None → cpairs N C Θ → cfree C Θ → cheld C Θ → mwf Θ →
    (∀ o, o ∈ dom Θ → ow o = t0 ∨ ow o ∈ dom M') →
    Em κ (Some N) n W (ownd ow t0 Θ) T ∅ None e0 →
    (∀ t e, M' !! t = Some e → Em κ (Some N) n W (ownd ow t Θ) TUnit ∅ None e) →
    Pm κ (Some N) n W (mfiltC C Θ) T (C, soup (<[t0 := e0]> M')).
  Proof.
    induction M' as [|t e M'' Ht IH] using map_ind; intros Θ C H0 Hp Hf Hh Hw Hdom He0 Hth.
    - assert (ownd ow t0 Θ = Θ) as E.
      { apply map_filter_id. intros o en Ho. simpl.
        destruct (Hdom o ltac:(by eapply elem_of_dom_2)) as [|Hin]; [done|]. by rewrite dom_empty_L in Hin. }
      rewrite E in He0. rewrite soup_insert, soup_empty, (left_id_L ∅ (⊎)) by done.
      by apply pm_single.
    - assert (t ≠ t0) as Hne by (intros ->; by rewrite lookup_insert_eq in H0).
      assert (M'' !! t0 = None) as H0'' by (by rewrite lookup_insert_ne in H0).
      set (Θ1 := sp1 ow t Θ). set (Θt := spt ow t Θ).
      assert (Θ1 ⊆ Θ) as S1 by apply map_filter_subseteq.
      assert (Θt ⊆ Θ) as St by apply map_filter_subseteq.
      assert (Pm κ (Some N) n W (mfiltC (sC1 ow t Θ C) Θ1) T (sC1 ow t Θ C, soup (<[t0 := e0]> M''))) as HP1.
      { apply IH.
        - done.
        - apply (cpairs_sub N Θ C Hp); [intros c Hc; apply elem_of_filter in Hc as [_ Hc]; exact Hc| |].
          + intros o en Ho. by eapply lookup_weaken.
          + intros c Hc. by apply elem_of_filter in Hc as [? _].
        - apply (cfree_sub N ow Θ C Hp Hf Hh); [done|by apply subseteq_dom].
        - apply cheld_sub.
        - by eapply mwf_le.
        - intros o Ho. apply sp1_dom in Ho as [Ho Hn]. destruct (Hdom o Ho) as [|Hin]; [by left|right].
          rewrite dom_insert_L in Hin. set_solver.
        - subst Θ1. by rewrite ownd_sp1.
        - intros t' e' He'. assert (t' ≠ t) as Ht' by (intros ->; congruence).
          subst Θ1. rewrite ownd_sp1 by done. apply Hth. by rewrite lookup_insert_ne. }
      assert (Pm κ (Some N) n W (mfiltC (sCt ow t Θ C) Θt) TUnit (sCt ow t Θ C, {[+ e +]})) as HP2.
      { apply pm_single.
        - apply tfree_unit.
        - apply (cpairs_sub N Θ C Hp); [intros c Hc; apply elem_of_filter in Hc as [_ Hc]; exact Hc| |].
          + intros o en Ho. by eapply lookup_weaken.
          + intros c Hc. by apply elem_of_filter in Hc as [? _].
        - apply (cfree_sub N ow Θ C Hp Hf Hh); [done|by apply subseteq_dom].
        - apply cheld_sub.
        - by eapply mwf_le.
        - apply (Hth t e). by rewrite lookup_insert_eq. }
      subst Θ1 Θt. rewrite (eq_side1 ow t Θ C) in HP1. rewrite (eq_sidet ow t Θ C) in HP2.
      pose proof (sem_pm_connect κ (Some N) n W _ _ _ _ _ _ T HT HP1 HP2 (split_mconn N ow t Θ C Hp Hf Hh Hw)) as HP.
      rewrite (eq_iface ow t Θ C) in HP. unfold pconn in HP. simpl in HP.
      rewrite <-(eq_C N ow t Θ C Hp Hh) in HP.
      replace (soup (<[t0:=e0]> (<[t:=e]> M''))) with (soup (<[t0:=e0]> M'') ⊎ {[+ e +]}); [exact HP|].
      rewrite (insert_insert_ne _ t0 t) by done. rewrite (soup_insert (<[t0:=e0]> M'') t e); [done|].
      by rewrite lookup_insert_ne.
  Qed.
End threads.

(** ** P from a soup state *)

(** Every held end at its protocol and point in A and its counter and
    tickets in K, and the holder of an end. *)
Definition kfull (A : senv) (K : own) : menv := map_zip A (hctr <$> K).
Definition kowner (K : own) (o : cend) : nat := default 0 (h_th <$> K !! o).

Lemma kfull_lookup A K o en :
  kfull A K !! o = Some en ↔ A !! o = Some en.1 ∧ ∃ h, K !! o = Some h ∧ hctr h = en.2.
Proof.
  unfold kfull. rewrite map_lookup_zip_Some, lookup_fmap. split.
  - intros [H1 H2]. split; [done|]. destruct (K !! o) as [h|]; [|done]. injection H2 as <-. by exists h.
  - intros [H1 (h & H2 & <-)]. rewrite H2. done.
Qed.

Lemma kfull_dom A K : dom A = dom K → dom (kfull A K) = dom K.
Proof.
  intros Hd. apply set_eq. intros o. rewrite !elem_of_dom. split.
  - intros [en He]. apply kfull_lookup in He as [_ (h & Hh & _)]. by exists h.
  - intros [h Hh]. assert (o ∈ dom A) as Ho by (rewrite Hd; by eapply elem_of_dom_2).
    apply elem_of_dom in Ho as [sx Hsx]. exists (sx, hctr h). apply kfull_lookup. split; [done|by exists h].
Qed.

Lemma ownd_kenv A K t : dom A = dom K → ownd (kowner K) t (kfull A K) = kenv A K t.
Proof.
  intros Hd. apply map_eq_some. intros o [sx f]. unfold ownd. rewrite map_lookup_filter_Some, kfull_lookup, lookup_kenv.
  rewrite lookup_kres, lookup_ctrs. simpl. unfold kowner. split.
  - intros [[H1 (h & H2 & H3)] H4]. rewrite H2 in H4. simpl in H4. split; [split; [done|by exists h]|by exists h].
  - intros [[H1 (h & H2 & H3)] (h' & H2' & H3' & H4')]. rewrite H2 in H2'. injection H2' as <-.
    split; [split; [done|by exists h]|]. by rewrite H2.
Qed.

Section soup_p.
  Context (N : nat) (η : iann) (n : Ix) (W : world) (Σ : senv) (T : ty).
  Context (C : gset chan) (M : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, M) K Ws) A U).
  Local Notation a := (LFState (C, M) K Ws).

  Lemma kfull_cpairs : cpairs (Some N) C (kfull A K).
  Proof.
    pose proof (soup_dom_A _ _ _ _ _ _ _ _ _ Hs) as Hd. simpl in Hd.
    intros o [[S x] fm] Hc Ho. apply kfull_lookup in Ho as [Ho (h & Hh & Hf)]. simpl in *.
    assert (edual o ∈ dom K) as Hd' by (apply (sp_pair _ _ _ _ _ _ _ _ Hs); [by eapply elem_of_dom_2|done]).
    apply elem_of_dom in Hd' as [h' Hh']. assert (edual o ∈ dom A) as HA by (rewrite Hd; by eapply elem_of_dom_2).
    apply elem_of_dom in HA as [[S' x'] HA].
    destruct (sp_sdual _ _ _ _ _ _ _ _ Hs o S x S' x' Ho HA Hc) as [-> Hsq].
    exists ((S', x‾), hctr h'). split; [apply kfull_lookup; split; [done|by exists h']|]. simpl.
    split_and!; [done|done|]. split.
    - simpl. rewrite <-Hf. exact (sp_tsum _ _ _ _ _ _ _ _ Hs o h h' Hh Hh' Hc).
    - simpl. exact (sp_pdual _ _ _ _ _ _ _ _ Hs o S x S' x‾ Ho HA Hc).
  Qed.

  Lemma kfull_cfree : pfree Σ → cfree C (kfull A K).
  Proof.
    pose proof (soup_dom_A _ _ _ _ _ _ _ _ _ Hs) as Hd. simpl in Hd.
    intros Hf o Ho Hc Ho'. rewrite kfull_dom in Ho, Ho' by done.
    destruct (sp_closed _ _ _ _ _ _ _ _ Hs o Ho) as [|H1]; [done|].
    destruct (sp_closed _ _ _ _ _ _ _ _ Hs (edual o) Ho') as [H2|H2]; [simpl in H2; by rewrite ech_edual in H2|].
    exact (Hf o H1 H2).
  Qed.

  Lemma kfull_mwf : mwf (kfull A K).
  Proof.
    intros o en Ho. apply kfull_lookup in Ho as [_ (h & Hh & <-)]. exact (proj1 (sp_cap _ _ _ _ _ _ _ _ Hs o h Hh)).
  Qed.

  (** The soup is in P at its interface, the counters of K as views. *)
  Theorem pm_soup t0 :
    pfree Σ → (∀ c, c ∈ C → EPos c ∈ dom K) →
    is_Some (M !! t0) → U t0 = T → (∀ t e, M !! t = Some e → t ≠ t0 → U t = TUnit) →
    Pm live (Some (Some N)) n W (mfiltC C (kfull A K)) T (C, soup M).
  Proof.
    pose proof (soup_dom_A _ _ _ _ _ _ _ _ _ Hs) as Hd. simpl in Hd.
    intros Hf Hh [e0 He0] HU0 HU.
    rewrite <-(insert_delete_id M t0 e0 He0).
    apply (pm_threads live (Some N) n W T (sp_tfree _ _ _ _ _ _ _ _ Hs) (kowner K) t0 e0 (delete t0 M)).
    - by rewrite lookup_delete_eq.
    - apply kfull_cpairs.
    - by apply kfull_cfree.
    - intros c Hc. rewrite kfull_dom by done. by apply Hh.
    - apply kfull_mwf.
    - intros o Ho. rewrite kfull_dom in Ho by done. apply elem_of_dom in Ho as [h Hh'].
      pose proof (sp_owner _ _ _ _ _ _ _ _ Hs o h Hh') as Hm. simpl in Hm. unfold kowner. rewrite Hh'. simpl.
      destruct (decide (h_th h = t0)) as [|Hne]; [by left|right].
      rewrite dom_delete_L. apply elem_of_difference. split; [by apply elem_of_dom|set_solver].
    - rewrite ownd_kenv by done. rewrite <-HU0. exact (sp_rel _ _ _ _ _ _ _ _ Hs t0 e0 He0).
    - intros t e He. apply lookup_delete_Some in He as [Hne He]. rewrite ownd_kenv by done.
      rewrite <-(HU t e He ltac:(done)). exact (sp_rel _ _ _ _ _ _ _ _ Hs t e He).
  Qed.
End soup_p.
