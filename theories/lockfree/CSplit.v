(** * A composite step at a projection (P_LF v2, stage 3, P-Connect runs)

    A composite configuration q is the image of two component
    configurations qa, qb under renamings ha, hb ([csplit]): the threads
    of q are the renamed threads of qa and of qb, and the restricted
    channels of each component are restricted channels of q, apart from
    the other component. The renamings commute with duality and are
    injective on the restricted channels of their component
    (restricted injectivity, [rinj]); two free channels of a component may
    meet in q (a fused pair, after a link of two cut ends).

    Every renaming of this kind factors as a fusion after an injective
    renaming ([factor]), so the pull-backs of lockfree/CBack.v apply to a
    step of one side ([side_pull]). A composite step projects to at most
    two events of each component and a new projection ([csplit_step]). *)

From GV Require Import compat.ConnectRen.
From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack.

Local Ltac tss := timeout 20 set_solver.

(** ** Small facts on steps *)

Definition evrecv (ev : event) : gset chan :=
  match ev with EvOffer _ (SRecv _ v) => fchans v | _ => ∅ end.

Lemma istep_new_fresh C M i c k q' : istep (C, M) (EvSolo i (LNew c) k) q' → c ∉ C ∧ c ∉ echans (soup M).
Proof. inversion 1; subst; try (match goal with H : beta_lbl _ |- _ => destruct H as [Hb|Hb]; discriminate end); done. Qed.

Lemma istep_C_sub q ev q' : istep q ev q' → q'.1 ⊆ q.1 ∪ evnew ev.
Proof. destruct 1; simpl; tss. Qed.

Lemma smap_compose g h σ : dcomm g → smap g (smap h σ) = smap (g ∘ h) σ.
Proof.
  intros Hg. pose proof (evmap_compose g h (EvOffer 0 σ) Hg) as H. simpl in H. by injection H.
Qed.

Lemma live_l (q : config) c : c ∈ q.1 → c ∈ live q.
Proof. unfold live. tss. Qed.

(** ** Restricted injectivity and the image of the restricted channels *)

(** The map of a side is injective on its restricted channels. Its other
    channels may meet in the composite: two interface channels (a fused
    pair, after a link of two cut ends), and inert channels anywhere. *)
Definition rinj (h : cend → cend) (q : config) : Prop :=
  ∀ c c', c ∈ q.1 → c' ∈ q.1 → gch h c = gch h c' → c = c'.

Definition cimg (h : cend → cend) (q : config) : gset chan := set_map (gch h) q.1.
Definition sideM (h : cend → cend) (q : config) : gmap nat expr := emap h <$> q.2.

Lemma live_side h q : dcomm h → live (cimg h q, sideM h q) = set_map (gch h) (live q).
Proof. intros Hh. apply (live_cmap h q Hh). Qed.

(** The redexes of a side act on restricted channels and channels of its
    interface X, and so do the values it offers to its environment (a
    fact of P, [pm_sact] in lockfree/CJinv.v). The other channels its
    threads hold are inert. *)
Definition sact_at (q : config) (X : gset chan) (I : gset nat) : Prop :=
  ∀ i e σ e', i ∈ I → q.2 !! i = Some e → tstep e (LSess σ) e' →
    subjs σ ⊆ q.1 ∪ X ∧ (subjs σ ## q.1 → sentc σ ⊆ q.1 ∪ X).
Definition sact (q : config) (X : gset chan) : Prop :=
  ∀ i e σ e', q.2 !! i = Some e → tstep e (LSess σ) e' →
    subjs σ ⊆ q.1 ∪ X ∧ (subjs σ ## q.1 → sentc σ ⊆ q.1 ∪ X).

Lemma sact_at_of q X I : sact q X → sact_at q X I.
Proof. intros H i e σ e' _. apply H. Qed.

(** A session step of a renamed thread is a step of the thread with the
    renamed subjects and sent channels. *)
Lemma tstep_emap_sess h e σ e' : dcomm h → tstep (emap h e) (LSess σ) e' →
  ∃ σ1 e1, tstep e (LSess σ1) e1 ∧ subjs σ = set_map (gch h) (subjs σ1) ∧ sentc σ = set_map (gch h) (sentc σ1).
Proof.
  intros Hh Hs. destruct (tstep_emap_act h e _ e' Hs) as (a & Ha & Ho).
  assert (∀ o, ({[ech (h o)]} : gset chan) = set_map (gch h) ({[ech o]} : gset chan)) as Es.
  { intros o. by rewrite set_map_singleton_L, (ech_gch h o Hh). }
  destruct a as [| | | |o|o v|o|o1 o2|o b|o]; destruct σ as [o' w|o' w|o'|o' b'|o' b'|os]; simpl in Ho; try done.
  - destruct Ho as [<- Hw]. destruct (act_offer e (ARecv o) (LSess (SRecv o w)) Ha (conj eq_refl Hw)) as [e1 He1].
    exists (SRecv o w), e1. simpl. split_and!; [done|apply Es|by rewrite set_map_empty].
  - destruct Ho as [<- <-]. destruct (act_offer e (ASend o v) (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [e1 He1].
    exists (SSend o v), e1. simpl. split_and!; [done|apply Es|apply (fchans_emap h Hh)].
  - subst o'. destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e1 He1].
    exists (SClose o), e1. simpl. split_and!; [done|apply Es|by rewrite set_map_empty].
  - subst os. destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e1 He1].
    exists (SLink ({[o1]} ∪ {[o2]})), e1. simpl. split_and!; [done| |by rewrite set_map_empty].
    rewrite !set_map_union_L, !set_map_singleton_L, (ech_gch h o1 Hh), (ech_gch h o2 Hh). done.
  - destruct Ho as [<- <-]. destruct (act_offer e (ASel o b) (LSess (SSel o b)) Ha (conj eq_refl eq_refl)) as [e1 He1].
    exists (SSel o b), e1. simpl. split_and!; [done|apply Es|by rewrite set_map_empty].
  - subst o'. destruct (act_offer e (ABra o) (LSess (SBra o b')) Ha eq_refl) as [e1 He1].
    exists (SBra o b'), e1. simpl. split_and!; [done|apply Es|by rewrite set_map_empty].
Qed.

(** ** Factoring a renaming into a fusion after an injective renaming *)

Section factor.
  (** Cr: the restricted channels; P: the channels of the side interface.
      The other channels of L are inert, and the fusion moves all of them
      (Di). *)
  Context (g : cend → cend) (Hg : dcomm g) (L Cr X P : gset chan)
    (Hr : ∀ c c', c ∈ Cr → c' ∈ Cr ∪ P → gch g c = gch g c' → c = c').

  Local Definition earlier (c : chan) : Prop :=
    set_Exists (λ c', c' ∈ Cr ∪ P ∧ gch g c' = gch g c ∧ (encode c' < encode c)%positive) L.
  Local Instance earlier_dec c : Decision (earlier c).
  Proof. unfold earlier. apply _. Defined.

  Local Definition NR : gset chan := filter (λ c, c ∉ Cr ∪ P ∨ earlier c) L.

  Local Lemma Cr_rep c : c ∈ Cr → c ∉ NR.
  Proof.
    intros Hc Hn. apply elem_of_filter in Hn as [[Hn|(c' & Hc' & HA & E & Hlt)] _]; [set_solver|].
    assert (c = c') as <- by (apply Hr; [done|done|done]). lia.
  Qed.

  Local Lemma rep_uniq c1 c2 : c1 ∈ L → c2 ∈ L → c1 ∉ NR → c2 ∉ NR → gch g c1 = gch g c2 → c1 = c2.
  Proof.
    intros H1 H2 N1 N2 E. destruct (decide (c1 = c2)) as [|Hne]; [done|]. exfalso.
    assert (c1 ∈ Cr ∪ P) as A1 by (destruct (decide (c1 ∈ Cr ∪ P)); [done|]; exfalso; apply N1, elem_of_filter; tauto).
    assert (c2 ∈ Cr ∪ P) as A2 by (destruct (decide (c2 ∈ Cr ∪ P)); [done|]; exfalso; apply N2, elem_of_filter; tauto).
    assert (encode c1 ≠ encode c2) as Hne' by (intros Ee; by apply Hne, (inj encode)).
    destruct (Pos.lt_total (encode c1) (encode c2)) as [Hlt|[Heq|Hlt]]; [|done|].
    - apply N2, elem_of_filter. split; [|done]. right. exists c1. split_and!; done.
    - apply N1, elem_of_filter. split; [|done]. right. exists c2. split_and!; done.
  Qed.

  Lemma factor : ∃ h0 φ D Di, dcomm h0 ∧ cinj h0 L ∧ dcomm φ ∧ (∀ o, ech o ∉ D → φ o = o) ∧
    (∀ o, ech o ∈ D → ech (φ o) ∉ D ∧ ech (φ o) ∈ (set_map (gch g) L : gset chan)) ∧
    (∀ o, ech o ∈ D → ech o ∉ Di → ech (φ o) ∉ (set_map (gch g) Cr : gset chan)) ∧
    Di ⊆ D ∧ D ## set_map (gch g) Cr ∧ D ## X ∧ (∀ o, ech o ∈ L → φ (h0 o) = g o) ∧
    (∀ c, c ∈ Cr → gch h0 c = gch g c) ∧
    (∀ o, ech o ∈ L → ech o ∈ P → (∀ c', c' ∈ L → c' ∈ P → gch g c' = gch g (ech o) → c' = ech o) → h0 o = g o) ∧
    (∀ c, c ∈ L → c ∈ Cr ∪ P → gch h0 c ∉ Di) ∧ (∀ c, c ∈ L → c ∉ Cr ∪ P → gch h0 c ∈ Di).
  Proof.
    set (IL := set_map (gch g) L : gset chan).
    set (ICr := set_map (gch g) Cr : gset chan).
    destruct (fresh_pull id NR (X ∪ IL ∪ ICr ∪ L)) as (kc & h' & Hk1 & Hk2 & Hk3 & _ & Hk5).
    assert (dcomm h') as Hh' by (apply Hk5; intros o; done).
    set (D := set_map kc NR : gset chan).
    set (Di := set_map kc (filter (λ c, c ∉ Cr ∪ P) L) : gset chan).
    assert (∀ c, c ∈ NR → c ∈ L) as HNR by (intros c Hc; by apply elem_of_filter in Hc as [_ Hc]).
    assert (Di ⊆ D) as HDi.
    { intros c (c0 & -> & Hc0)%elem_of_map. apply elem_of_filter in Hc0 as [Hc0 HL].
      apply elem_of_map_2. apply elem_of_filter. split; [by left|done]. }
    assert (∀ c, c ∈ D → c ∉ X ∪ IL ∪ ICr ∪ L) as HD.
    { intros c (c0 & -> & Hc0)%elem_of_map. by apply Hk1. }
    assert (∀ o, ech o ∈ D → ∃ o0, ech o0 ∈ NR ∧ o = lang.Syntax.cmap kc o0) as Hpre.
    { intros o Ho. apply elem_of_map in Ho as (c0 & Ec & Hc0).
      destruct o as [c|c]; simpl in Ec; subst c; [exists (EPos c0)|exists (ENeg c0)]; done. }
    assert (∀ c0, c0 ∈ NR → kc c0 ∈ Di → c0 ∉ Cr ∪ P) as HDi'.
    { intros c0 Hc0 Hd. apply elem_of_map in Hd as (c1 & E & Hc1). apply elem_of_filter in Hc1 as [Hc1 HL1].
      assert (c0 = c1) as -> by (apply Hk2; [done| |done]; apply elem_of_filter; split; [by left|done]). done. }
    set (h0 := λ o, if decide (ech o ∈ NR) then lang.Syntax.cmap kc o else g o).
    set (φ := λ o, if decide (ech o ∈ D) then g (h' o) else o).
    assert (∀ c, c ∈ L → gch g c ∈ IL) as HIL by (intros c Hc; by apply elem_of_map_2).
    assert (∀ c, gch h0 c = if decide (c ∈ NR) then kc c else gch g c) as Eh0.
    { intros c. unfold gch, h0. simpl. by case_decide. }
    exists h0, φ, D, Di. split_and!.
    - intros o. unfold h0. rewrite ech_edual. case_decide; [apply cmap_edual|apply Hg].
    - intros c1 c2 H1 H2. rewrite !Eh0. case_decide as N1; case_decide as N2.
      + by apply Hk2.
      + intros E. exfalso. apply (Hk1 c1 N1). rewrite E. pose proof (HIL c2 H2). tss.
      + intros E. exfalso. apply (Hk1 c2 N2). rewrite <-E. pose proof (HIL c1 H1). tss.
      + by apply rep_uniq.
    - intros o. unfold φ. rewrite ech_edual. case_decide; [by rewrite Hh', Hg|done].
    - intros o Ho. unfold φ. by rewrite decide_False.
    - intros o Ho. destruct (Hpre o Ho) as (o0 & Ho0 & ->). unfold φ. rewrite decide_True by done.
      rewrite Hk3 by done. rewrite (ech_g g Hg). split.
      + intros Hin. apply (HD _ Hin). pose proof (HIL _ (HNR _ Ho0)). tss.
      + by apply HIL, HNR.
    - intros o Ho HoI. destruct (Hpre o Ho) as (o0 & Ho0 & ->). unfold φ. rewrite decide_True by done.
      rewrite Hk3 by done. rewrite (ech_g g Hg).
      assert (ech o0 ∈ Cr ∪ P) as HA.
      { destruct (decide (ech o0 ∈ Cr ∪ P)) as [|Hn]; [done|]. exfalso. apply HoI. rewrite ech_cmap.
        apply elem_of_map_2. apply elem_of_filter. split; [done|by apply HNR]. }
      intros (c & Ec & Hc)%elem_of_map. apply (Cr_rep c Hc).
      rewrite (Hr c (ech o0)); [done|done|done|done].
    - done.
    - intros c Hc Hc'. apply (HD c Hc). tss.
    - intros c Hc Hc'. apply (HD c Hc). tss.
    - intros o Ho. unfold h0. case_decide as N.
      + unfold φ. rewrite decide_True; [by rewrite Hk3|]. rewrite ech_cmap. by apply elem_of_map_2.
      + unfold φ. rewrite decide_False; [done|]. intros Hin. apply (HD _ Hin). rewrite (ech_g g Hg).
        pose proof (HIL _ Ho). tss.
    - intros c Hc. rewrite Eh0. by rewrite decide_False by (by apply Cr_rep).
    - intros o Ho HP Hs. unfold h0. rewrite decide_False; [done|].
      intros Hn. apply elem_of_filter in Hn as [[Hn|(c' & Hc' & HA & E & Hlt)] _]; [tss|].
      apply elem_of_union in HA as [HA|HA].
      + assert (c' = ech o) as -> by (apply (Hr c' (ech o)); [done|tss|done]). lia.
      + assert (c' = ech o) as -> by (apply Hs; [done|done|done]). lia.
    - intros c Hc HA. rewrite Eh0. case_decide as N.
      + intros Hd. by apply (HDi' c N Hd).
      + intros Hd. apply (HD _ (HDi _ Hd)). pose proof (HIL c Hc). tss.
    - intros c Hc HA. rewrite Eh0. rewrite decide_True.
      + apply elem_of_map_2. by apply elem_of_filter.
      + apply elem_of_filter. split; [by left|done].
  Qed.
End factor.

(** ** A step of one side, pulled back *)

Lemma dcomm_compose (g h : cend → cend) : dcomm g → dcomm h → dcomm (g ∘ h).
Proof. intros Hg Hh o. simpl. by rewrite Hh, Hg. Qed.

Lemma gch_fix (φ : cend → cend) (D : gset chan) c :
  (∀ o, ech o ∉ D → φ o = o) → c ∉ D → gch φ c = c.
Proof. intros Hid Hc. unfold gch. by rewrite Hid. Qed.

Lemma offer_C q i σ q' : istep q (EvOffer i σ) q' → q'.1 ⊆ q.1.
Proof. intros H. pose proof (istep_C_sub _ _ _ H) as H'. simpl in H'. tss. Qed.

Lemma ev_nolinkx_evmap g ev : ev_nolinkx ev → ev_nolinkx (evmap g ev).
Proof.
  intros H i os o1 o2 E. destruct ev as [i0 α [| |c o]| |]; simpl in E; try discriminate.
  destruct α as [| | | |σ]; simpl in E; try discriminate. destruct σ; simpl in E; try discriminate.
  exact (H i0 _ c o eq_refl).
Qed.

Section side.
  Context (ha : cend → cend) (Hha : dcomm ha) (qa : config) (Hr : rinj ha qa).
  (** Xa: the channels of the side interface, which keep their names
      and need no thread to hold them. *)
  Context (Xa : gset chan) (HrX : ∀ c c', c ∈ qa.1 → c' ∈ Xa → gch ha c = gch ha c' → c = c').
  Theorem side_pull ev qs :
    sact_at qa Xa (ev_parts ev) →
    istep (cimg ha qa, sideM ha qa) ev qs →
    evnew ev ## set_map (gch ha) Xa →
    (∃ ea qa' ha', istep qa ea qa' ∧ ev = evmap ha' ea ∧ qs = (cimg ha' qa', sideM ha' qa') ∧ dcomm ha' ∧
       rinj ha' qa' ∧ (∀ o, ech o ∈ qa.1 ∪ Xa → ha' o = ha o) ∧
       (ev_nolinkx ea → ∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) ∧
       (∀ i o w, ea = EvOffer i (SRecv o w) → cinj ha' (fchans w) ∧
          ∀ u a, u ∈ fends w → ech a ∈ Xa → (∀ c', c' ∈ Xa → gch ha c' = gch ha (ech a) → c' = ech a) →
            ha' u = edual (ha' a) → u = edual a)) ∨
    (∃ i j σ1 σ2 qm qa' g ha', ev = EvSync i j (smap g σ1) ∧ istep qa (EvOffer i σ1) qm ∧
       istep qm (EvOffer j σ2) qa' ∧ smap ha' σ2 = sdual_lbl (smap g σ1) ∧
       qs = (cimg ha qa, sideM ha' qa') ∧ dcomm g ∧ dcomm ha' ∧ rinj ha' qa' ∧
       (∀ o, ech o ∈ live qa ∪ Xa → g o = ha o) ∧ (∀ o, ech o ∈ live qm ∪ Xa ∪ live qa → ha' o = g o) ∧
       cimg ha' qa' ⊆ cimg ha qa ∧ ((∃ o v, σ1 = SSend o v) ∨ (∃ o b, σ1 = SSel o b)) ∧
       (∀ o1 v1 o2 w, σ1 = SSend o1 v1 → σ2 = SRecv o2 w →
          ((∀ y y', y ∈ fends v1 → y' ∈ fends v1 → g y = g y' → y = y') →
             ∀ u u', u ∈ fends w → u' ∈ fends w → ha' u = ha' u' → u = u') ∧
          (∀ u y, u ∈ fends w → (y ∈ fends w ∨ ech y ∈ qa.1 ∪ Xa) → ech (ha' y) ∈ cimg ha qa →
             ha' u = edual (ha' y) → u = edual y))).
  Proof.
    intros Hact Hst Hnew. destruct qa as [Ca Ma].
    destruct (factor ha Hha (live (Ca, Ma) ∪ Xa) Ca (evchans ev) Xa) as
      (h0 & φ & D & Di & Hh0 & Hinj & Hφ & Hid & HimgD & HimgF & HDi & HDC & HDX & Eφ & Eh0 & Eh0P & HnDi & HsDi).
    { intros c c' Hc Hc' E. apply elem_of_union in Hc' as [Hc'|Hc']; [by apply Hr|by apply HrX]. }
    set (C0 := cimg ha (Ca, Ma)).
    set (IL := set_map (gch ha) (live (Ca, Ma) ∪ Xa) : gset chan).
    assert (C0 ⊆ IL) as HC0IL.
    { intros c (c0 & -> & Hc0)%elem_of_map. apply elem_of_map_2. apply elem_of_union_l. by apply live_l. }
    assert (set_map (gch h0) Ca = C0) as EC0.
    { unfold C0, cimg. apply set_eq. intros c. rewrite !elem_of_map. simpl.
      split; intros (c' & -> & Hc'); exists c'; by rewrite Eh0. }
    assert (sideM ha (Ca, Ma) = emap φ <$> (emap h0 <$> Ma)) as EM.
    { unfold sideM. simpl. rewrite <-map_fmap_compose. apply map_fmap_ext. intros i e Hi. simpl.
      rewrite emap_emap. apply emap_ext_on. intros o Ho. simpl. symmetry. apply Eφ.
      apply elem_of_union_l. unfold live. simpl. apply elem_of_union_r, echans_lookup. exists i, e. split; [done|]. apply elem_of_fchans. eauto. }
    assert (∀ o, ech o ∈ D → ech o ∉ Di → ech (φ o) ∉ C0 ∧ ech (φ o) ∉ D) as Himg'.
    { intros o Ho Hi. split; [by apply HimgF|by apply HimgD]. }
    assert (∀ c, c ∉ D → gch φ c = c) as Hfix by (intros c Hc; by apply (gch_fix φ D)).
    assert (∀ c, c ∈ D → gch φ c ∈ IL) as HDimg.
    { intros c Hc. unfold gch. by destruct (HimgD (EPos c) Hc) as (_ & H3). }
    assert (live (C0, sideM ha (Ca, Ma)) = set_map (gch ha) (live (Ca, Ma))) as HIL by (apply live_side; done).
    assert (∀ c, c ∈ Ca ∪ Xa → c ∈ live (Ca, Ma) ∪ Xa) as HAL.
    { intros c Hc. apply elem_of_union in Hc as [Hc|Hc]; [apply elem_of_union_l, live_l, Hc|tss]. }
    assert (∀ i e σ e', i ∈ ev_parts ev → (emap h0 <$> Ma) !! i = Some e → tstep e (LSess σ) e' →
       subjs σ ## Di ∧ (subjs σ ## C0 → sentc σ ## Di)) as Hact0.
    { intros i e σ e' Hp Hi Hs. apply lookup_fmap_Some in Hi as (e1 & <- & Hi).
      destruct (tstep_emap_sess h0 e1 σ e' Hh0 Hs) as (σ1 & e2 & Hs1 & Esj & Est).
      destruct (Hact i e1 σ1 e2 Hp Hi Hs1) as [Hsj Hsn]. simpl in Hsj, Hsn. split.
      - rewrite Esj. intros c (c1 & -> & Hc1)%elem_of_map Hd. apply (HnDi c1); [apply HAL; tss|apply Hsj, Hc1|done].
      - intros Hd. rewrite Est. assert (subjs σ1 ## Ca) as Hd1.
        { intros c Hc HcA. apply (Hd (gch h0 c)); [rewrite Esj; by apply elem_of_map_2|rewrite <-EC0; by apply elem_of_map_2]. }
        intros c (c1 & -> & Hc1)%elem_of_map Hdi. apply (HnDi c1); [apply HAL; tss|apply Hsn, Hc1; done|done]. }
    rewrite EM in Hst.
    assert ((C0, emap h0 <$> Ma) = cmap h0 (Ca, Ma)) as Ecm by (unfold cmap; simpl; by rewrite EC0).
    destruct (istep_fuse_back φ D C0 Di Hφ Hid Himg' HDC HDi (emap h0 <$> Ma) ev qs ltac:(tss) Hact0 Hst)
      as [(ev0 & q0 & φ' & Hst0 & Eev & Eqs & (Hφ'd & Hφ'a & Hφ'l & Hφ'e) & Hfx)|(i & j & σ & σ' & q1 & q2 & Eev & Hfs & Hs1 & Hs2 & Eqs & HsDi')].
    - (* a step of the defused side *)
      left. rewrite Ecm in Hst0.
      assert (evnew ev0 ## set_map (gch h0) (live (Ca, Ma) ∪ Xa)) as Hnew0.
      { destruct ev0 as [i0 [| |c0| |] k0| |]; simpl; try apply disjoint_empty_l.
        intros c Hc Hc'. apply elem_of_singleton in Hc as ->. apply elem_of_map in Hc' as (c1 & Ec & Hc1).
        subst ev. simpl in Hst. destruct (istep_new_fresh _ _ _ _ _ _ Hst) as [Hn1 Hn2].
        assert (gch φ c0 = gch ha c1) as Ef.
        { rewrite Ec, (gch_compose φ h0 c1 Hφ). unfold gch. simpl. by rewrite Eφ. }
        apply elem_of_union in Hc1 as [Hc1|Hc1].
        - assert (gch φ c0 ∈ live (C0, sideM ha (Ca, Ma))) as Hl by (rewrite HIL, Ef; by apply elem_of_map_2).
          rewrite EM in Hl. unfold live in Hl. simpl in Hl. tss.
        - apply (Hnew (gch φ c0)); [simpl; tss|]. rewrite Ef. by apply elem_of_map_2. }
      destruct (istep_cmap_back_gen h0 Hh0 (live (Ca, Ma) ∪ Xa) Hinj Ca Ma ev0 q0 ltac:(tss) Hnew0 Hst0)
        as (h' & ea & qa' & Hsa & Eev0 & Eq0 & Hh' & Hag & Hinj' & Hlive').
      assert (∀ c, c ∈ qa'.1 → gch h' c ∉ D ∧ ((c ∈ Ca ∧ gch h' c ∈ C0) ∨ gch h' c ∉ IL)) as HK1.
      { intros c Hc. pose proof (istep_C_sub _ _ _ Hsa c Hc) as Hc'. simpl in Hc'.
        apply elem_of_union in Hc' as [Hc'|Hc'].
        - assert (gch h' c = gch h0 c) as E.
          { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l. by apply live_l. }
          rewrite E. assert (gch h0 c ∈ (set_map (gch h0) Ca : gset chan)) as Hin by (by apply elem_of_map_2).
          rewrite EC0 in Hin. split; [tss|]. left. done.
        - destruct ea as [i α k| |]; simpl in Hc'; try (by apply elem_of_empty in Hc').
          destruct α as [| |c0| |]; simpl in Hc'; try (by apply elem_of_empty in Hc').
          apply elem_of_singleton in Hc' as <-. subst ev0 ev. simpl in Hst.
          rewrite (gch_compose φ h' c Hφ) in Hst.
          destruct (istep_new_fresh _ _ _ _ _ _ Hst) as [Hn1 Hn2].
          assert (gch (φ ∘ h') c ∉ IL) as HnIL.
          { unfold IL. rewrite set_map_union_L, <-HIL, EM. unfold live. simpl.
            apply not_elem_of_union. split; [tss|]. intros Hx. apply (Hnew (gch (φ ∘ h') c)); [simpl; rewrite (gch_compose φ h' c Hφ); tss|done]. }
          rewrite <-(gch_compose φ h' c Hφ) in HnIL.
          destruct (decide (gch h' c ∈ D)) as [HD|HD].
          + exfalso. by apply HnIL, HDimg.
          + rewrite Hfix in HnIL by done. split; [done|by right]. }
      assert (∀ c, c ∈ qa'.1 → gch (φ' ∘ h') c = gch h' c) as Ecq.
      { intros c Hc. destruct (HK1 c Hc) as [HcD _].
        rewrite <-(gch_compose φ' h' c Hφ'd). unfold gch at 1. rewrite Hφ'a by (simpl; tss).
        by apply Hfix. }
      assert (∀ o, ech o ∈ Ca ∪ Xa → φ' (h' o) = ha o) as EA.
      { intros o Ho. rewrite Hag by (by apply HAL). rewrite Hφ'a; [by apply Eφ, HAL|].
        rewrite (ech_gch h0 o Hh0). by apply HnDi; [apply HAL|]. }
      exists ea, qa', (φ' ∘ h'). split_and!.
      + done.
      + rewrite Eev, <-(evmap_compose φ' h' ea Hφ'd), <-Eev0. symmetry. apply evmap_ext_on. exact Hφ'e.
      + rewrite Eqs, Eq0. destruct qa' as [Ca' Ma']. unfold cmap, cimg, sideM. simpl. f_equal.
        * apply set_eq. intros c. rewrite !elem_of_map. split; intros (c' & -> & Hc'); exists c'; split; try done;
            by rewrite Ecq.
        * rewrite <-map_fmap_compose. apply map_fmap_ext. intros k e _. simpl. by rewrite emap_emap.
      + by apply dcomm_compose.
      + intros c c' Hc Hc' E. rewrite !Ecq in E by done.
        apply Hinj'; [|tss|done]. apply elem_of_union_l, elem_of_union_r. by apply live_l.
      + intros o Ho. by apply EA.
      + intros Hnl o Ho. simpl. rewrite Hφ'l by (rewrite Eev0; by apply ev_nolinkx_evmap).
        rewrite Hag by done. by apply Eφ.
      + intros i0 o0 w ->. simpl in Eev0.
        assert (∀ u, u ∈ fends w → φ' (h' u) = h' u) as Hfw.
        { intros u Hu. assert (ech (h' u) ∉ D) as HuD.
          { apply (Hfx i0 (h' o0) (emap h' w) Eev0). rewrite fends_emap. by apply elem_of_map_2. }
          rewrite Hφ'a by tss. by apply Hid. }
        assert (∀ c, c ∈ fchans w → c ∈ evchans (EvOffer i0 (SRecv o0 w))) as Hwe.
        { intros c (u & Hu & <-)%elem_of_fchans. unfold evchans. simpl. apply elem_of_map_2. tss. }
        assert (∀ c, c ∈ fchans w → gch φ' (gch h' c) = gch h' c) as Hfc.
        { intros c (u & Hu & <-)%elem_of_fchans. rewrite <-(ech_gch h' u Hh'), <-(ech_gch φ' _ Hφ'd), Hfw by done. done. }
        split.
        * intros c c' Hc Hc' E. rewrite <-!(gch_compose φ' h' _ Hφ'd), !Hfc in E by done.
          apply Hinj'; [apply elem_of_union_r; by apply Hwe|apply elem_of_union_r; by apply Hwe|done].
        * intros u a Hu Ha Hs E. simpl in E. rewrite Hfw in E by done.
          assert (h' a = ha a) as Ea.
          { rewrite Hag by tss. apply Eh0P; [tss|done|]. intros c' _ Hc' Ec'. by apply Hs. }
          rewrite (EA a) in E by tss. rewrite <-Ea, <-Hh' in E.
          assert (ech u = ech (edual a)) as Ec.
          { apply Hinj'; [apply elem_of_union_r; apply Hwe; apply elem_of_fchans; eauto| |].
            - apply elem_of_union_l, elem_of_union_l. rewrite ech_edual. tss.
            - rewrite <-!(ech_gch h' _ Hh'). by rewrite E. }
          destruct (ech_eq u (edual a) Ec) as [E'|E']; [done|]. exfalso.
          apply (f_equal edual) in E'. rewrite !edual_edual in E'. subst u. rewrite Hh' in E. by apply (edual_ne (h' a)).
    - (* a sync on a fused pair: two offers of the defused side *)
      right. rewrite Ecm in Hs1.
      destruct (istep_cmap_back_gen h0 Hh0 (live (Ca, Ma) ∪ Xa) Hinj Ca Ma (EvOffer i σ) q1 ltac:(tss) ltac:(simpl; apply disjoint_empty_l) Hs1)
        as (h' & ea1 & qm & Hsa1 & Eev1 & Eq1 & Hh' & Hag1 & Hinj1 & Hlive1).
      destruct ea1 as [| |i' σ1]; simpl in Eev1; try discriminate. injection Eev1 as <- Eσ.
      rewrite Eq1 in Hs2. destruct qm as [Cm Mm].
      assert (cinj h' (live (Cm, Mm) ∪ Xa ∪ live (Ca, Ma))) as Hinjm.
      { intros c c' Hc Hc'. apply Hinj1; tss. }
      destruct (istep_cmap_back_gen h' Hh' (live (Cm, Mm) ∪ Xa ∪ live (Ca, Ma)) Hinjm Cm Mm (EvOffer j σ') q2 ltac:(tss) ltac:(simpl; apply disjoint_empty_l) Hs2)
        as (h'' & ea2 & qa' & Hsa2 & Eev2 & Eq2 & Hh'' & Hag2 & Hinj2 & Hlive2).
      destruct ea2 as [| |j' σ2]; simpl in Eev2; try discriminate. injection Eev2 as <- Eσ'.
      assert (qa'.1 ⊆ Ca) as HCa.
      { pose proof (offer_C _ _ _ _ Hsa1). pose proof (offer_C _ _ _ _ Hsa2). simpl in *. tss. }
      assert (∀ c, c ∈ qa'.1 → gch h'' c = gch h0 c) as Eh''.
      { intros c Hc. unfold gch. rewrite Hag2.
        - rewrite Hag1; [done|]. simpl. apply elem_of_union_l, live_l. by apply HCa.
        - simpl. apply elem_of_union_l, elem_of_union_l, live_l. simpl. pose proof (offer_C _ _ _ _ Hsa2). simpl in *. tss. }
      assert (∀ c, c ∈ qa'.1 → gch h0 c ∈ C0) as HinC0.
      { intros c Hc. rewrite <-EC0. apply elem_of_map_2. by apply HCa. }
      assert (∀ c, c ∈ qa'.1 → gch (φ ∘ h'') c = gch h0 c) as Ecq.
      { intros c Hc. rewrite <-(gch_compose φ h'' c Hφ), Eh'' by done. pose proof (HinC0 c Hc). apply Hfix. tss. }
      exists i, j, σ1, σ2, (Cm, Mm), qa', (φ ∘ h'), (φ ∘ h''). split_and!.
      + subst ev σ. by rewrite smap_compose.
      + done.
      + done.
      + rewrite <-smap_compose by done. rewrite <-Eσ'. subst σ.
        destruct Hfs as [(o & p & v & E1 & -> & Hne & Ep)|(o & p & b & E1 & -> & Hne & Ep)];
          rewrite <-smap_compose, E1 by done; simpl; by rewrite Ep.
      + rewrite Eqs, Eq2. unfold cmap, sideM. simpl. f_equal.
        rewrite <-map_fmap_compose. apply map_fmap_ext. intros k e _. simpl. by rewrite emap_emap.
      + by apply dcomm_compose.
      + by apply dcomm_compose.
      + intros c c' Hc Hc' E. rewrite !Ecq in E by done.
        apply Hinj; [apply elem_of_union_l, live_l; by apply HCa|apply elem_of_union_l, live_l; by apply HCa|done].
      + intros o Ho. simpl. rewrite Hag1 by done. by apply Eφ.
      + intros o Ho. simpl. by rewrite Hag2.
      + intros c (c' & -> & Hc')%elem_of_map. rewrite Ecq by done. by apply HinC0.
      + destruct Hfs as [(o & p & v & E & _)|(o & p & b & E & _)]; rewrite E in Eσ;
          destruct σ1; simpl in Eσ; try discriminate; injection Eσ as -> ->; eauto.
      + intros o1 v1 o2 w -> ->.
        destruct Hfs as [(o & p & v & E1 & E2 & _ & _)|(o & p & b & E1 & _)]; [|rewrite Eσ in E1; discriminate].
        rewrite Eσ in E1. rewrite Eσ' in E2. simpl in E1, E2. injection E1 as _ Ev1. injection E2 as _ Ev2.
        assert (emap h'' w = emap h' v1) as Ev by congruence.
        assert (∀ e, ech e ∉ Di → ech (φ e) ∈ C0 → φ e = e) as Hfixc.
        { intros e HeI He. destruct (decide (ech e ∈ D)) as [HD|HD]; [|by apply Hid]. exfalso.
          by destruct (Himg' e HD HeI). }
        assert (∀ y, y ∈ fends v1 → ech (h' y) ∉ Di) as HvI.
        { intros y Hy HI. try rewrite Eσ in HsDi'. simpl in HsDi'. apply (HsDi' (ech (h' y))); [|done].
          rewrite (fchans_emap h' Hh'), (ech_gch h' y Hh'). apply elem_of_map_2. apply elem_of_fchans. by exists y. }
        assert (∀ k u, u ∈ fends w → ech u ∈ evchans (EvOffer k (SRecv o2 w))) as Hwe.
        { intros k u Hu. unfold evchans. simpl. apply elem_of_map_2, elem_of_union_r, Hu. }
        assert (∀ u, u ∈ fends w → ∃ y, y ∈ fends v1 ∧ h' y = h'' u) as Hpre.
        { intros u Hu. assert (h'' u ∈ fends (emap h'' w)) as H by (rewrite fends_emap; by apply elem_of_map_2).
          rewrite Ev, fends_emap in H. apply elem_of_map in H as (y & Ey & Hy). eauto. }
        split.
        * intros Hsnd u u' Hu Hu' E. simpl in E.
          destruct (Hpre u Hu) as (y & Hy & Ey). destruct (Hpre u' Hu') as (y' & Hy' & Ey').
          assert (y = y') as <-. { apply Hsnd; [done|done|]. simpl. by rewrite Ey, Ey'. }
          rewrite Ey in Ey'.
          assert (ech u = ech u') as Ec.
          { apply Hinj2; [apply elem_of_union_r; by apply Hwe|apply elem_of_union_r; by apply Hwe|].
            rewrite <-!(ech_gch h'' _ Hh''), Ey'. done. }
          destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hh'' in Ey'. by apply (edual_ne (h'' u)).
        * intros u y Hu Hy Hc E. simpl in E, Hc.
          assert (∀ u, u ∈ fends w → ech (h'' u) ∉ Di) as HwI.
          { intros u0 Hu0. destruct (Hpre u0 Hu0) as (y0 & Hy0 & <-). by apply HvI. }
          assert (ech (h'' y) ∉ Di) as HyI.
          { destruct Hy as [Hy|Hy]; [by apply HwI|].
            assert (h'' y = h0 y) as ->.
            { simpl in Hy. rewrite Hag2; [apply Hag1, HAL, Hy|].
              apply elem_of_union in Hy as [Hy|Hy]; [apply elem_of_union_r, live_l, Hy|apply elem_of_union_l, elem_of_union_r, Hy]. }
            simpl in Hy. rewrite (ech_gch h0 y Hh0). apply HnDi; [apply HAL, Hy|exact Hy]. }
          rewrite (Hfixc (h'' y) HyI Hc) in E.
          assert (φ (h'' u) = h'' u) as Eu.
          { apply Hfixc; [by apply HwI|]. rewrite E, ech_edual. by rewrite (Hfixc (h'' y) HyI Hc) in Hc. }
          rewrite Eu, <-Hh'' in E.
          assert (ech u = ech (edual y)) as Ec.
          { apply Hinj2; [apply elem_of_union_r; by apply Hwe| |rewrite <-!(ech_gch h'' _ Hh''), E; done].
            rewrite ech_edual. destruct Hy as [Hy|Hy]; [apply elem_of_union_r; by apply Hwe|].
            apply elem_of_union_l, elem_of_union_l. simpl in Hy.
            apply elem_of_union in Hy as [Hy|Hy]; [apply elem_of_union_r, live_l, Hy|apply elem_of_union_l, elem_of_union_r, Hy]. }
          destruct (ech_eq u (edual y) Ec) as [E'|E']; [done|]. exfalso.
          apply (f_equal edual) in E'. rewrite !edual_edual in E'. subst y. rewrite Hh'' in E. by apply (edual_ne (h'' u)).
  Qed.
End side.

(** ** The threads and channels after a step *)

Definition evkid (ev : event) : gset nat := match ev with EvSolo _ _ (PickChild j) => {[j]} | _ => ∅ end.

Lemma istep_dom q ev q' : istep q ev q' → dom q'.2 ⊆ dom q.2 ∪ evkid ev ∧ evkid ev ## dom q.2.
Proof.
  destruct 1 as [C M i α e e' HM Hs Hb | C M i e c e' HM Hs Hc1 Hc2 | C M i j e v e' HM Hs Hj
    | C M i j o v e e' f f' Hij HMi HMj Hs Hf | C M i j o e e' f f' Hij HMi HMj Hs Hf Ho
    | C M i j o b e e' f f' Hij HMi HMj Hs Hf | C M i e o1 o2 e' HM Hs Ho | C M i e σ e' HM Hs Ho]; simpl;
    rewrite ?dom_fmap_L, ?dom_insert_L.
  all: repeat match goal with H : ?M !! ?i = Some _ |- _ => apply elem_of_dom_2 in H end.
  all: try (split; [tss|tss]).
  split; [tss|]. apply not_elem_of_dom in Hj. tss.
Qed.

Lemma offer_inv C M i σ q' : istep (C, M) (EvOffer i σ) q' →
  ∃ e e', M !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## C ∧ q' = (C ∖ sentc σ, <[i := e']> M).
Proof. inversion 1; subst. eauto 10. Qed.

Lemma offer_dom q i σ q' : istep q (EvOffer i σ) q' → dom q'.2 = dom q.2.
Proof.
  intros H. destruct q as [C M]. apply offer_inv in H as (e & e' & HM & _ & _ & ->). simpl.
  rewrite dom_insert_L. apply elem_of_dom_2 in HM. tss.
Qed.

Lemma istep_echans q ev q' : istep q ev q' → echans (soup q'.2) ⊆ echans (soup q.2) ∪ evnew ev ∪ evrecv ev.
Proof.
  intros Hst.
  assert (∀ (M : gmap nat expr) i e, M !! i = Some e → fchans e ⊆ echans (soup M)) as HM.
  { intros M i e Hi c Hc. apply echans_lookup. eauto. }
  assert (∀ e α e' (W : gset chan), tstep e α e' → fchans e ⊆ W → set_map ech (lnew α) ⊆ W → fchans e' ⊆ W) as Ht.
  { intros e α e' W Hs H1 H2. pose proof (tstep_fends _ _ _ Hs) as H. apply map_sub in H.
    unfold fchans in *. rewrite set_map_union_L in H. tss. }
  destruct Hst as [C M i α e e' HM' Hs Hb | C M i e c e' HM' Hs Hc1 Hc2 | C M i j e v e' HM' Hs Hj
    | C M i j o v e e' f f' Hij HMi HMj Hs Hf | C M i j o e e' f f' Hij HMi HMj Hs Hf Ho
    | C M i j o b e e' f f' Hij HMi HMj Hs Hf | C M i e o1 o2 e' HM' Hs Ho | C M i e σ e' HM' Hs Ho]; simpl.
  - assert (echans (soup (<[i := e']> M)) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [done|]. apply (Ht _ _ _ _ Hs (HM _ _ _ HM')). destruct Hb as [-> | ->]; simpl; tss.
  - apply ins_sub; [tss | ]. apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss] | ].
    simpl. rewrite set_map_union_L, !set_map_singleton_L. simpl. tss.
  - assert (set_map ech (tlends (LSpawn v)) ⊆ echans (soup M)) as Hv.
    { pose proof (tstep_tlends _ _ _ Hs) as H. apply map_sub in H. pose proof (HM _ _ _ HM').
      unfold fchans in *. simpl in *. rewrite set_map_union_L, set_map_empty in H. tss. }
    assert (echans (soup (<[j := App v EUnit]> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + tss.
    + apply (Ht _ _ _ _ Hs); [exact (HM _ _ _ HM')|simpl; tss].
    + unfold fchans. simpl. rewrite union_empty_r_L. exact Hv.
  - assert (fchans v ⊆ echans (soup M)) as Hv.
    { pose proof (tstep_sent _ _ _ Hs) as H. pose proof (HM _ _ _ HMi). simpl in H. tss. }
    assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + tss.
    + apply (Ht _ _ _ _ Hs); [exact (HM _ _ _ HMi)|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [exact (HM _ _ _ HMj)|exact Hv].
  - assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + done.
    + apply (Ht _ _ _ _ Hs); [apply (HM _ _ _ HMi)|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [apply (HM _ _ _ HMj)|simpl; tss].
  - assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + done.
    + apply (Ht _ _ _ _ Hs); [apply (HM _ _ _ HMi)|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [apply (HM _ _ _ HMj)|simpl; tss].
  - intros c Hc. apply echans_lookup in Hc as (k & x & Hk & Hx). rewrite lookup_fmap in Hk.
    destruct (<[i := e']> M !! k) as [x0|] eqn:E; [|done]. injection Hk as <-.
    apply elem_of_fchans in Hx as (o & Ho' & <-). rewrite fends_emap in Ho'.
    apply elem_of_map in Ho' as (o0 & -> & Ho0).
    assert (ech o0 ∈ echans (soup M) ∪ fchans e) as H0.
    { pose proof (echans_insert M i e' (ech o0)) as Hi. pose proof (tstep_link_fends _ _ _ Hs) as Hs'.
      assert (ech o0 ∈ fchans x0) as Hx0 by (apply elem_of_fchans; eauto).
      assert (ech o0 ∈ echans (soup (<[i := e']> M))) as Hin by (apply echans_lookup; eauto).
      apply Hi in Hin. apply elem_of_union in Hin as [?|Hin]; [tss | ].
      apply elem_of_union_r. revert Hin. apply fchans_mono. done. }
    pose proof (HM _ _ _ HM'). pose proof (tstep_subjs _ _ _ Hs) as Hsj. simpl in Hsj.
    rewrite set_map_union_L, !set_map_singleton_L in Hsj. unfold csub.
    destruct (decide (o0 = edual o1)); [|destruct (decide (o0 = o1))]; simpl; rewrite ?ech_edual; tss.
  - apply ins_sub; [tss | ]. apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss] | ].
    destruct σ; simpl; unfold fchans; tss.
Qed.

(** ** The projection *)

Definition csplit (ha hb : cend → cend) (qa qb q : config) : Prop :=
  dcomm ha ∧ dcomm hb ∧ rinj ha qa ∧ rinj hb qb ∧
  q.2 = sideM ha qa ∪ sideM hb qb ∧ dom qa.2 ## dom qb.2 ∧
  cimg ha qa ⊆ q.1 ∧ cimg hb qb ⊆ q.1 ∧ cimg ha qa ## cimg hb qb.

Lemma sideM_disj ha hb qa qb : dom qa.2 ## dom qb.2 → sideM ha qa ##ₘ sideM hb qb.
Proof. intros H. apply map_disjoint_dom. unfold sideM. by rewrite !dom_fmap_L. Qed.

Lemma csplit_sym ha hb qa qb q : csplit ha hb qa qb q → csplit hb ha qb qa q.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). split_and!; try done.
  rewrite H5. apply map_union_comm. by apply sideM_disj.
Qed.

Lemma gch_csub o1 o2 c : gch (csub o1 o2) c = if decide (c = ech o1) then ech o2 else c.
Proof.
  unfold gch. case_decide as E.
  - destruct (csub_cases o1 o2 (EPos c)) as [(E1 & ->)|[(E1 & ->)|(N1 & N2 & _)]]; [done|by rewrite ech_edual|].
    exfalso. subst c. destruct o1; simpl in *; [done|apply N1; done].
  - rewrite csub_ne; [done|done].
Qed.

Lemma echans_sideM h q c : dcomm h → c ∈ echans (soup (sideM h q)) ↔ ∃ c', c = gch h c' ∧ c' ∈ echans (soup q.2).
Proof. intros Hh. apply (echans_emap h Hh). Qed.

(** The pulled back value of a receive: the map is injective on its
    channels, and an arriving end whose image is dual to the image of an
    end a of the side interface is the dual of a, when no other channel
    of the interface has the image channel of a. *)
Definition recvx (Xa : gset chan) (ha ha' : cend → cend) (ea : event) : Prop :=
  ∀ i o w, ea = EvOffer i (SRecv o w) → cinj ha' (fchans w) ∧
    ∀ u a, u ∈ fends w → ech a ∈ Xa → (∀ c', c' ∈ Xa → gch ha c' = gch ha (ech a) → c' = ech a) →
      ha' u = edual (ha' a) → u = edual a.

Lemma offer_send_live q i o v q' : istep q (EvOffer i (SSend o v)) q' → fchans v ⊆ live q.
Proof.
  destruct q as [C M]. intros (e & e' & HM & Hs & _ & _)%offer_inv c (u & Hu & <-)%elem_of_fchans.
  pose proof (tstep_tlends _ _ _ Hs u ltac:(simpl; tss)) as H. simpl in H.
  apply elem_of_union_r, echans_lookup. exists i, e. split; [done|]. apply elem_of_fchans. exists u. split; [tss|done].
Qed.

(** The kinds of moves of the components under a composite step, the
    side a acting. *)
Inductive cmove (Xa Xb : gset chan) (ha hb ha' hb' : cend → cend) (qa qb qa' qb' : config) (ev : event) : Prop :=
  | MLoc ea :
      istep qa ea qa' → ev = evmap ha' ea → (ev_nolinkx ea → hb' = hb) → qb' = qb →
      (∀ o, ech o ∈ qa.1 ∪ Xa → ha' o = ha o) → (ev_nolinkx ea → ∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) →
      (∀ o, ech o ∈ qb.1 ∪ Xb → hb' o = hb o) →
      recvx Xa ha ha' ea →
      cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev
  | MTwo i j σ1 σ2 qm g :
      ev = EvSync i j (smap g σ1) → istep qa (EvOffer i σ1) qm → istep qm (EvOffer j σ2) qa' →
      smap ha' σ2 = sdual_lbl (smap g σ1) → (∀ o, ech o ∈ live qa ∪ Xa → g o = ha o) →
      (∀ o, ech o ∈ live qm ∪ Xa → ha' o = g o) → (∀ o v, σ1 = SSend o v → ∀ u, ech u ∈ fchans v → ha' u = g u) →
      (∀ o1 v1 o2 w, σ1 = SSend o1 v1 → σ2 = SRecv o2 w →
          ((∀ y y', y ∈ fends v1 → y' ∈ fends v1 → g y = g y' → y = y') →
             ∀ u u', u ∈ fends w → u' ∈ fends w → ha' u = ha' u' → u = u') ∧
          (∀ u y, u ∈ fends w → (y ∈ fends w ∨ ech y ∈ qa.1 ∪ Xa) → ech (ha' y) ∈ cimg ha qa →
             ha' u = edual (ha' y) → u = edual y)) →
      hb' = hb → qb' = qb → dcomm g →
      cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev
  | MCross i j σ σa σb :
      ev = EvSync i j σ → istep qa (EvOffer i σa) qa' → istep qb (EvOffer j σb) qb' →
      smap ha' σa = σ → smap hb' σb = sdual_lbl σ →
      (∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) → (∀ o, ech o ∈ live qb ∪ Xb → hb' o = hb o) →
      recvx Xa ha ha' (EvOffer i σa) → recvx Xb hb hb' (EvOffer j σb) →
      cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev
  | MLinkX i o1 o2 ea g :
      ev = EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2) → istep qa ea qa' →
      (∀ o, ech o ∈ qa.1 ∪ Xa → g o = ha o) → (ev_nolinkx ea → ∀ o, ech o ∈ live qa ∪ Xa → g o = ha o) →
      ha' = csub o1 o2 ∘ g → hb' = csub o1 o2 ∘ hb → qb' = qb →
      ech o1 ∉ cimg ha qa → ech o1 ∉ cimg hb qb →
      (evmap g ea = EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1) ∨
       evmap g ea = EvOffer i (SLink ({[o1]} ∪ {[o2]}))) → dcomm g →
      cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev.

(** The channels Xa keep apart from the restricted channels after a step
    that keeps their names. *)
Definition rinjX (h : cend → cend) (q : config) (X : gset chan) : Prop :=
  ∀ c c', c ∈ q.1 → c' ∈ X → gch h c = gch h c' → c = c'.

Lemma rinjX_mono h h' q q' X : rinjX h q X → q'.1 ⊆ q.1 → (∀ o, ech o ∈ live q ∪ X → h' o = h o) → rinjX h' q' X.
Proof.
  intros H Hs Hag c c' Hc Hc' E. apply H; [by apply Hs|done|]. unfold gch in *.
  rewrite <-!Hag; [done| |]; simpl; [apply elem_of_union_r; done|apply elem_of_union_l, live_l; by apply Hs].
Qed.

(** ** Helpers for the composite step *)

Lemma istep_evnew q ev q' : istep q ev q' → evnew ev ## q.1 ∧ evnew ev ## echans (soup q.2).
Proof.
  intros H. destruct ev as [i [| |c| |] k| |]; simpl; try (split; tss).
  destruct q as [C M]. destruct (istep_new_fresh C M i c k q' H). simpl. split; tss.
Qed.

Lemma evkid_evmap g ev : evkid (evmap g ev) = evkid ev.
Proof. by destruct ev as [i α [| |]| |]. Qed.

Lemma echans_union_M (M1 M2 : gmap nat expr) : M1 ##ₘ M2 → echans (soup (M1 ∪ M2)) = echans (soup M1) ∪ echans (soup M2).
Proof. intros H. by rewrite soup_union, echans_disj_union. Qed.

Lemma sideM_compose f g q : sideM (f ∘ g) q = emap f <$> sideM g q.
Proof. unfold sideM. rewrite <-map_fmap_compose. apply map_fmap_ext. intros k e _. simpl. by rewrite emap_emap. Qed.

Lemma cimg_compose f g q : dcomm f → cimg (f ∘ g) q = set_map (gch f) (cimg g q).
Proof.
  intros Hf. unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. split.
  - intros (c' & -> & Hc'). exists (gch g c'). rewrite gch_compose by done. split; [done|]. by apply elem_of_map_2.
  - intros (c' & -> & Hc'). apply elem_of_map in Hc' as (c0 & -> & Hc0). exists c0. by rewrite gch_compose.
Qed.

Lemma set_map_csub_id o1 o2 (X : gset chan) : ech o1 ∉ X → set_map (gch (csub o1 o2)) X = X.
Proof.
  intros H. apply set_eq. intros c. rewrite elem_of_map. split.
  - intros (c' & -> & Hc'). rewrite gch_csub. rewrite decide_False; [done|]. intros ->. done.
  - intros Hc. exists c. rewrite gch_csub, decide_False; [done|]. intros ->. done.
Qed.

Lemma echans_csub o1 o2 (M : gmap nat expr) c :
  c ∈ echans (soup (emap (csub o1 o2) <$> M)) → (c = ech o2 ∧ ech o1 ∈ echans (soup M)) ∨ (c ≠ ech o1 ∧ c ∈ echans (soup M)).
Proof.
  intros Hc. apply (echans_emap (csub o1 o2) (csub_dcomm_all o1 o2)) in Hc as (c' & -> & Hc').
  rewrite gch_csub. case_decide as E; [left; by subst|right; done].
Qed.

Lemma rinj_csub g q o1 o2 : dcomm g → rinj g q → (∀ c, c ∈ q.1 → gch g c ≠ ech o1 ∧ gch g c ≠ ech o2) →
  rinj (csub o1 o2 ∘ g) q.
Proof.
  intros Hg Hr HX c c' Hc Hc' E. rewrite <-!(gch_compose (csub o1 o2) g _ (csub_dcomm_all o1 o2)) in E.
  rewrite !gch_csub in E. destruct (HX c Hc) as [N1 _]. destruct (HX c' Hc') as [N1' _].
  rewrite !decide_False in E by done. by apply Hr.
Qed.

(** The renaming of a step moves no end outside the restricted channels. *)
Lemma istep_evsub_end C M ev q' o : istep (C, M) ev q' → ech o ∉ C → evsub ev o = o.
Proof.
  intros H Ho. destruct ev as [i α [| |o1 o2]| |]; simpl; try done.
  inversion H; subst. apply csub_ne. intros E. apply Ho. rewrite E. done.
Qed.

Lemma istep_evsub_gch C M ev q' c : istep (C, M) ev q' → c ∉ C → gch (evsub ev) c = c.
Proof. intros H Hc. unfold gch. by rewrite (istep_evsub_end C M ev q' (EPos c) H Hc). Qed.

Lemma evsub_dcomm ev : dcomm (evsub ev).
Proof. destruct ev as [i α [| |o1 o2]| |]; simpl; try (intros o; done). apply csub_dcomm_all. Qed.

Lemma istep_nolinkx_evsub q ev q' : istep q ev q' → ev_nolinkx ev → evsub ev = id.
Proof. intros H Hn. destruct ev as [i α [| |o1 o2]| |]; try done. exfalso. inversion H; subst. exact (Hn _ _ _ _ eq_refl). Qed.

(** The redexes of a side in the composite names avoid the restricted
    channels of the other side. *)
Lemma sact_ract ha hb qa qb Xa : dcomm ha → sact qa Xa → set_map (gch ha) Xa ## cimg hb qb → cimg ha qa ## cimg hb qb →
  ract (sideM ha qa) (cimg ha qa) (cimg hb qb).
Proof.
  intros Hha Hs HX Hab i e σ e' Hi Hst. unfold sideM in Hi. apply lookup_fmap_Some in Hi as (e1 & <- & Hi).
  destruct (tstep_emap_sess ha e1 σ e' Hha Hst) as (σ1 & e2 & Hs1 & Esj & Est).
  destruct (Hs i e1 σ1 e2 Hi Hs1) as [Hsj Hsn].
  assert (∀ c, c ∈ qa.1 ∪ Xa → gch ha c ∉ cimg hb qb) as Hout.
  { intros c Hc. apply elem_of_union in Hc as [Hc|Hc]; intros Hin.
    - apply (Hab (gch ha c)); [by apply elem_of_map_2|done].
    - apply (HX (gch ha c)); [by apply elem_of_map_2|done]. }
  split.
  - rewrite Esj. intros c (c1 & -> & Hc1)%elem_of_map. apply Hout, Hsj, Hc1.
  - intros Hd. rewrite Est. assert (subjs σ1 ## qa.1) as Hd1.
    { intros c Hc HcA. apply (Hd (gch ha c)); [rewrite Esj; by apply elem_of_map_2|by apply elem_of_map_2]. }
    intros c (c1 & -> & Hc1)%elem_of_map. apply Hout, (Hsn Hd1), Hc1.
Qed.

(** The other threads of a side after an offer that sends no channel. *)
Lemma sact_offer_other q i σ q' X j : istep q (EvOffer i σ) q' → sentc σ = ∅ → j ≠ i → sact q X → sact_at q' X {[j]}.
Proof.
  intros Hst Hs Hne HS k e σ' e' Hk Hl Ht. apply elem_of_singleton in Hk as ->. destruct q as [C M].
  destruct (offer_inv C M i σ q' Hst) as (e0 & e0' & HM & _ & _ & ->). simpl in *.
  rewrite lookup_insert_ne in Hl by done. rewrite Hs, difference_empty_L. by apply (HS j e σ' e').
Qed.

Lemma evrecv_cross_l i σ : evrecv (EvOffer i σ) ⊆ sentc (sdual_lbl σ).
Proof. destruct σ; simpl; tss. Qed.

Lemma evrecv_cross_r j σ : evrecv (EvOffer j (sdual_lbl σ)) ⊆ sentc σ.
Proof. destruct σ; simpl; tss. Qed.

(** ** One composite step, the side a acting *)

Theorem csplit_step_a Xa Xb ha hb qa qb q ev q' :
  csplit ha hb qa qb q → rinjX ha qa Xa → rinjX hb qb Xb → sact qa Xa → sact qb Xb →
  set_map (gch ha) Xa ## cimg hb qb → set_map (gch hb) Xb ## cimg ha qa → evnew ev ## set_map (gch ha) Xa →
  istep q ev q' → ev_actor ev ∈ dom qa.2 → evrecv ev ## q.1 →
  ∃ ha' hb' qa' qb', csplit ha' hb' qa' qb' q' ∧ cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev.
Proof.
  intros Hcs HXa HXb HSa HSb HIa HIb Hnew Hst Hact Hrecv.
  pose proof (sact_ract ha hb qa qb Xa) as Hea. pose proof (sact_ract hb ha qb qa Xb) as Heb.
  destruct Hcs as (Hha & Hhb & Hra & Hrb & EM & Hdom & HCa & HCb & Hab).
  specialize (Hea Hha HSa HIa Hab). specialize (Heb Hhb HSb HIb ltac:(by symmetry)).
  set (C1 := cimg ha qa) in *. set (C2 := cimg hb qb) in *.
  set (M1 := sideM ha qa) in *. set (M2 := sideM hb qb) in *.
  set (K := q.1 ∖ (C1 ∪ C2)).
  assert (M1 ##ₘ M2) as Hd by (by apply sideM_disj).
  destruct (istep_evnew _ _ _ Hst) as [Hn1 Hn2].
  destruct (istep_dom _ _ _ Hst) as [_ Hkid].
  rewrite EM, (echans_union_M M1 M2 Hd) in Hn2. rewrite EM in Hkid.
  assert (dom M1 = dom qa.2) as Edom1 by (unfold M1, sideM; by rewrite dom_fmap_L).
  assert (dom M2 = dom qb.2) as Edom2 by (unfold M2, sideM; by rewrite dom_fmap_L).
  rewrite dom_union_L, Edom1, Edom2 in Hkid.
  assert (q = (C1 ∪ C2 ∪ K, M1 ∪ M2)) as Eq.
  { destruct q as [C M]. simpl in *. f_equal; [|done]. apply set_eq. intros c. unfold K. simpl.
    split; [intros Hc; destruct (decide (c ∈ C1 ∪ C2)); tss|tss]. }
  assert (ev_actor ev ∈ dom M1) as Hact' by (by rewrite Edom1).
  rewrite Eq in Hst.
  assert (C1 ## K) as H1K by (unfold K; tss). assert (C2 ## K) as H2K by (unfold K; tss).
  destruct (side_inv C1 C2 K M1 M2 Hd Hea Heb Hab H1K H2K ev q' Hst Hact') as
    [qa'' Hparts Hsa Eq'|i j o qa1 qa2 Eev Hi Hj HoK Hs1 Hs2 Eq'|i j σ qa'' qb'' Eev Hi Hj Hsa Hsb Eq'
    |i e e' o1 o2 Eev He Hs HK Hin Hout Eq'].
  - (* a step of side a alone *)
    pose proof (istep_C_sub _ _ _ Hsa) as F1. pose proof (istep_echans _ _ _ Hsa) as F2. simpl in F1, F2.
    destruct (side_pull ha Hha qa Hra Xa HXa ev qa'' (sact_at_of _ _ _ HSa) Hsa Hnew) as
      [(ea & qa' & ha' & Hsa' & Eev & Eqa & Hha' & Hra' & Hag & Hagl & Hrx)
      |(i & j & σ1 & σ2 & qm & qa' & g & ha' & Eev & Hs1 & Hs2 & Eσ & Eqa & Hg & Hha' & Hra' & Hag1 & Hag2 & Hsub & Hshape & Hrx2)].
    + assert (∀ c, c ∈ C2 → gch (evsub ev) c = c) as Hfx2.
      { intros c Hc. apply (istep_evsub_gch C1 M1 ev qa'' c Hsa). intros Hc'. by apply (Hab c). }
      assert (cimg (evsub ev ∘ hb) qb = C2) as EC2'.
      { rewrite cimg_compose by apply evsub_dcomm. apply set_eq. intros c. rewrite elem_of_map. split.
        - intros (c' & -> & Hc'). by rewrite Hfx2.
        - intros Hc. exists c. by rewrite Hfx2. }
      exists ha', (evsub ev ∘ hb), qa', qb. split.
      2:{ apply (MLoc _ _ _ _ _ _ _ _ _ _ _ ea); try done.
          - intros Hn. rewrite (istep_nolinkx_evsub _ _ _ Hst); [done|]. rewrite Eev. by apply ev_nolinkx_evmap.
          - intros o Ho. simpl. apply (istep_evsub_end C1 M1 ev qa'' _ Hsa). rewrite (ech_gch hb o Hhb).
            apply elem_of_union in Ho as [Ho|Ho].
            + intros Hin. apply (Hab (gch hb (ech o))); [done|by apply elem_of_map_2].
            + intros Hin. apply (HIb (gch hb (ech o))); [by apply elem_of_map_2|done]. }
      rewrite Eqa in F1, F2. simpl in F1, F2. rewrite Eq'. rewrite Eqa. simpl.
      split_and!; try done.
      * by apply dcomm_compose; [apply evsub_dcomm|].
      * intros c c' Hc Hc' E. rewrite <-!(gch_compose _ _ _ (evsub_dcomm ev)) in E.
        rewrite !Hfx2 in E by (by apply elem_of_map_2). by apply Hrb.
      * by rewrite sideM_compose.
      * destruct (istep_dom _ _ _ Hsa') as [Hd' _]. rewrite Eev, evkid_evmap in Hkid. tss.
      * tss.
      * rewrite EC2'. tss.
      * rewrite EC2'. intros c Hc Hc'. apply F1 in Hc. apply elem_of_union in Hc as [Hc|Hc]; [tss|]. apply (Hn1 c Hc), HCb, Hc'.
    + exists ha', hb, qa', qb. split.
      2:{ apply (MTwo _ _ _ _ _ _ _ _ _ _ _ i j σ1 σ2 qm g); try done.
          - intros o Ho. apply Hag2. tss.
          - intros o v -> u Hu. apply Hag2. apply elem_of_union_r. by apply (offer_send_live _ _ _ _ _ Hs1). }
      subst ev. rewrite Eqa in F2. simpl in F2. rewrite Eq', Eqa. simpl. rewrite fmap_emap_id.
      assert (cimg ha' qa' ⊆ C1) as Hsub' by exact Hsub.
      split_and!; try done.
      * rewrite (offer_dom _ _ _ _ Hs2), (offer_dom _ _ _ _ Hs1). done.
      * intros c Hc. apply Hsub' in Hc. tss.
      * intros c Hc. tss.
      * intros c Hc Hc'. apply (Hab c); [by apply Hsub'|done].
  - (* a close of a cut channel whose two ends side a holds *)
    assert (i ≠ j) as Hij by (subst ev; by inversion Hst).
    destruct (side_pull ha Hha qa Hra Xa HXa _ qa1 (sact_at_of _ _ _ HSa) Hs1 ltac:(simpl; apply disjoint_empty_l)) as
      [(ea1 & qm & ha1 & Hsa1 & Eev1 & Eqa1 & Hha1 & Hra1 & _ & Hagl1 & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea1 as [| |i' σ1]; simpl in Eev1; try discriminate. injection Eev1 as <- Eσ1.
    pose proof (Hagl1 ltac:(intros ? ? ? ? [=])) as Hag1.
    pose proof (offer_C _ _ _ _ Hs1) as G1. pose proof (offer_C _ _ _ _ Hs2) as G2.
    pose proof (istep_echans _ _ _ Hs1) as G3. pose proof (istep_echans _ _ _ Hs2) as G4. simpl in G1, G3.
    rewrite Eqa1 in Hs2.
    assert (rinjX ha1 qm Xa) as HXm.
    { apply (rinjX_mono ha ha1 qa qm Xa HXa); [|done]. apply (offer_C _ _ _ _ Hsa1). }
    assert (sact_at qm Xa {[j]}) as HSm.
    { apply (sact_offer_other qa i σ1 qm Xa j Hsa1); [|done|done]. by destruct σ1; simpl in Eσ1; try discriminate. }
    destruct (side_pull ha1 Hha1 qm Hra1 Xa HXm (EvOffer j (SClose (edual o))) qa2 HSm Hs2 ltac:(simpl; apply disjoint_empty_l)) as
      [(ea2 & qa' & ha2 & Hsa2 & Eev2 & Eqa2 & Hha2 & Hra2 & _ & Hagl2 & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea2 as [| |j' σ2]; simpl in Eev2; try discriminate. injection Eev2 as <- Eσ2.
    pose proof (Hagl2 ltac:(intros ? ? ? ? [=])) as Hag2.
    exists ha2, hb, qa', qb. split.
    + rewrite Eq'. rewrite Eqa1 in G1, G2, G3, G4. rewrite Eqa2 in G2, G4 |- *. simpl in *.
      assert (cimg ha2 qa' ⊆ C1) as Hsub' by (intros c Hc; apply G1, G2, Hc).
      split_and!; try done.
      * rewrite (offer_dom _ _ _ _ Hsa2), (offer_dom _ _ _ _ Hsa1). done.
      * intros c Hc. apply Hsub' in Hc. tss.
      * intros c Hc. tss.
      * intros c Hc Hc'. apply (Hab c); [by apply Hsub'|done].
    + apply (MTwo _ _ _ _ _ _ _ _ _ _ _ i j σ1 σ2 qm ha1); try done.
      * by rewrite Eev, <-Eσ1.
      * by rewrite <-Eσ2, <-Eσ1.
      * intros o0 v0 ->. simpl in Eσ1. discriminate.
      * intros o0 v0 ? ? ->. simpl in Eσ1. discriminate.
  - (* a sync across the cut *)
    destruct (side_pull ha Hha qa Hra Xa HXa _ qa'' (sact_at_of _ _ _ HSa) Hsa ltac:(simpl; apply disjoint_empty_l)) as
      [(ea & qa' & ha' & Hsa' & Eeva & Eqa & Hha' & Hra' & _ & Hag0 & Hrxa)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct (side_pull hb Hhb qb Hrb Xb HXb _ qb'' (sact_at_of _ _ _ HSb) Hsb ltac:(simpl; apply disjoint_empty_l)) as
      [(eb & qb' & hb' & Hsb' & Eevb & Eqb & Hhb' & Hrb' & _ & Hagb0 & Hrxb)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea as [| |i' σa]; simpl in Eeva; try discriminate. injection Eeva as <- Eσa.
    destruct eb as [| |j' σb]; simpl in Eevb; try discriminate. injection Eevb as <- Eσb.
    assert (∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) as Hag by (apply Hag0; intros ? ? ? ? [=]).
    assert (∀ o, ech o ∈ live qb ∪ Xb → hb' o = hb o) as Hagb by (apply Hagb0; intros ? ? ? ? [=]).
    destruct (offer_inv _ _ _ _ _ Hsa) as (? & ? & _ & _ & Hsj1 & Eqa'').
    destruct (offer_inv _ _ _ _ _ Hsb) as (? & ? & _ & _ & Hsj2 & Eqb'').
    pose proof (istep_echans _ _ _ Hsa) as G1. pose proof (istep_echans _ _ _ Hsb) as G2. simpl in G1, G2.
    pose proof (evrecv_cross_l i σ) as R1. pose proof (evrecv_cross_r j σ) as R2.
    exists ha', hb', qa', qb'. split.
    + rewrite Eq'. rewrite Eqa in Eqa'', G1. rewrite Eqb in Eqb'', G2. rewrite Eqa, Eqb. simpl in *.
      injection Eqa'' as EC1 _. injection Eqb'' as EC2 _.
      assert (∀ c, c ∈ (match σ with SClose o => {[ech o]} | _ => ∅ end : gset chan) → c ∉ C1 ∧ c ∉ C2) as Hcl.
      { intros c Hc. destruct σ; simpl in Hc; try (by apply elem_of_empty in Hc).
        apply elem_of_singleton in Hc as ->. simpl in Hsj1, Hsj2. rewrite ech_edual in Hsj2.
        split; intros Hin; [apply (Hsj1 (ech o))|apply (Hsj2 (ech o))]; try done; by apply elem_of_singleton. }
      split_and!; try done.
      * rewrite (offer_dom _ _ _ _ Hsa'), (offer_dom _ _ _ _ Hsb'). done.
      * rewrite EC1. intros c Hc. apply elem_of_difference in Hc as [Hc _]. apply elem_of_difference.
        split; [apply elem_of_union_l, elem_of_union_l, Hc|]. intros Hc'. apply Hcl in Hc' as [? _]. done.
      * rewrite EC2. intros c Hc. apply elem_of_difference in Hc as [Hc _]. apply elem_of_difference.
        split; [apply elem_of_union_l, elem_of_union_r, Hc|]. intros Hc'. apply Hcl in Hc' as [_ ?]. done.
      * rewrite EC1, EC2. intros c H1 H2. apply elem_of_difference in H1 as [H1 _].
        apply elem_of_difference in H2 as [H2 _]. by apply (Hab c).
    + by apply (MCross _ _ _ _ _ _ _ _ _ _ _ i j σ σa σb).
  - (* a link of a cut end by side a *)
    clear Hst Hn1 Hn2 Hkid Hact Hact' Hrecv Eq EM.
    unfold K in HK. apply elem_of_difference in HK as [_ HK]. clear H1K H2K.
    pose proof (tstep_subjs _ _ _ Hs) as Hsj. simpl in Hsj. rewrite set_map_union_L, !set_map_singleton_L in Hsj.
    assert (fchans e ⊆ echans (soup M1)) as HeM by (intros c Hc; apply echans_lookup; eauto).
    assert (fchans e' ⊆ fchans e) as He' by (apply fchans_mono, (tstep_link_fends _ _ _ Hs)).
    assert (echans (soup (<[i := e']> M1)) ⊆ echans (soup M1)) as HM1'.
    { pose proof (echans_insert M1 i e') as H. intros c Hc. apply H in Hc.
      apply elem_of_union in Hc as [Hc|Hc]; [done|]. apply HeM, He', Hc. }
    assert (ech o1 ∉ C1 ∧ ech o1 ∉ C2) as [N11 N12] by (split; intros ?; apply HK; tss).
    assert (ech o2 ∉ C2) as N22.
    { pose proof (proj1 (Hea i e _ _ He Hs)) as Hz. simpl in Hz. rewrite set_map_union_L, !set_map_singleton_L in Hz. tss. }
    assert (dcomm (csub o1 o2)) as Hcs by apply csub_dcomm_all.
    assert (dom (<[i := e']> M1) = dom qa.2) as Edi.
    { rewrite dom_insert_L, Edom1. apply elem_of_dom_2 in He. rewrite Edom1 in He. tss. }
    destruct (decide (ech o2 ∈ C1)) as [H2|H2].
    + destruct (side_pull ha Hha qa Hra Xa HXa _ _ (sact_at_of _ _ _ HSa) (Hin H2) ltac:(simpl; apply disjoint_empty_l)) as
        [(ea & qa' & g & Hsa' & Eeva & Eqa & Hg & Hrg & Hag & Hagl & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
        [|discriminate].
      injection Eqa as EC EMa.
      exists (csub o1 o2 ∘ g), (csub o1 o2 ∘ hb), qa', qb. split.
      * assert (cimg g qa' = C1 ∖ {[ech o2]}) as EC' by done.
        assert (sideM (csub o1 o2 ∘ g) qa' = emap (csub o1 o2) <$> <[i := e']> M1) as EMa'.
        { rewrite sideM_compose, <-EMa, <-map_fmap_compose. apply map_fmap_ext. intros k x _. simpl.
          rewrite emap_emap. apply emap_ext. intros o. simpl. apply csub_csub. intros E. apply N11. by rewrite E. }
        assert (cimg (csub o1 o2 ∘ g) qa' = C1 ∖ {[ech o2]}) as EC''.
        { rewrite cimg_compose by done. rewrite EC'. apply set_map_csub_id. tss. }
        assert (cimg (csub o1 o2 ∘ hb) qb = C2) as EC2'.
        { rewrite cimg_compose by done. by apply set_map_csub_id. }
        rewrite Eq'. simpl. split_and!.
        -- by apply dcomm_compose.
        -- by apply dcomm_compose.
        -- apply rinj_csub; [done|done|]. intros c Hc. assert (gch g c ∈ cimg g qa') as Hin' by (by apply elem_of_map_2).
           rewrite EC' in Hin'. split; intros E; rewrite E in Hin'; tss.
        -- apply rinj_csub; [done|done|]. intros c Hc. assert (gch hb c ∈ C2) as Hin' by (by apply elem_of_map_2).
           split; intros E; rewrite E in Hin'; tss.
        -- rewrite EMa', sideM_compose. unfold M1, M2. first [done|by rewrite map_fmap_union|by rewrite <-map_fmap_union].
        -- assert (dom qa'.2 = dom qa.2) as ->; [|done]. rewrite <-Edi, <-(dom_fmap_L (emap (csub o2 o1)) (<[i := e']> M1)), EMa. unfold sideM. by rewrite dom_fmap_L.
        -- rewrite EC''. intros c Hc. apply elem_of_difference in Hc as [Hc _]. apply elem_of_difference.
           split; [by apply elem_of_union_l, elem_of_union_l|]. intros ->%elem_of_singleton. by apply N11.
        -- rewrite EC2'. intros c Hc. apply elem_of_difference.
           split; [by apply elem_of_union_l, elem_of_union_r|]. intros ->%elem_of_singleton. by apply N12.
        -- rewrite EC'', EC2'. intros c Hx1 Hx2. apply elem_of_difference in Hx1 as [Hx1 _]. by apply (Hab c).
      * apply (MLinkX _ _ _ _ _ _ _ _ _ _ _ i o1 o2 ea g); try done. left. done.
    + destruct (side_pull ha Hha qa Hra Xa HXa _ _ (sact_at_of _ _ _ HSa) (Hout H2) ltac:(simpl; apply disjoint_empty_l)) as
        [(ea & qa' & g & Hsa' & Eeva & Eqa & Hg & Hrg & Hag & Hagl & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
        [|discriminate].
      injection Eqa as EC EMa.
      exists (csub o1 o2 ∘ g), (csub o1 o2 ∘ hb), qa', qb. split.
      * assert (cimg g qa' = C1) as EC' by done.
        assert (sideM (csub o1 o2 ∘ g) qa' = emap (csub o1 o2) <$> <[i := e']> M1) as EMa'.
        { by rewrite sideM_compose, <-EMa. }
        assert (cimg (csub o1 o2 ∘ g) qa' = C1) as EC''.
        { rewrite cimg_compose by done. rewrite EC'. by apply set_map_csub_id. }
        assert (cimg (csub o1 o2 ∘ hb) qb = C2) as EC2'.
        { rewrite cimg_compose by done. by apply set_map_csub_id. }
        rewrite Eq'. simpl. split_and!.
        -- by apply dcomm_compose.
        -- by apply dcomm_compose.
        -- apply rinj_csub; [done|done|]. intros c Hc. assert (gch g c ∈ cimg g qa') as Hin' by (by apply elem_of_map_2).
           rewrite EC' in Hin'. split; intros E; rewrite E in Hin'; tss.
        -- apply rinj_csub; [done|done|]. intros c Hc. assert (gch hb c ∈ C2) as Hin' by (by apply elem_of_map_2).
           split; intros E; rewrite E in Hin'; tss.
        -- rewrite EMa', sideM_compose. unfold M1, M2. first [done|by rewrite map_fmap_union|by rewrite <-map_fmap_union].
        -- assert (dom qa'.2 = dom qa.2) as ->; [|done]. rewrite <-Edi, EMa. unfold sideM. by rewrite dom_fmap_L.
        -- rewrite EC''. intros c Hc. apply elem_of_difference.
           split; [by apply elem_of_union_l, elem_of_union_l|]. intros ->%elem_of_singleton. by apply N11.
        -- rewrite EC2'. intros c Hc. apply elem_of_difference.
           split; [by apply elem_of_union_l, elem_of_union_r|]. intros ->%elem_of_singleton. by apply N12.
        -- rewrite EC'', EC2'. intros c Hx1 Hx2. by apply (Hab c).
      * apply (MLinkX _ _ _ _ _ _ _ _ _ _ _ i o1 o2 ea g); try done. right. done.
Qed.

(** ** One composite step, either side acting *)

Theorem csplit_step Xa Xb ha hb qa qb q ev q' :
  csplit ha hb qa qb q → rinjX ha qa Xa → rinjX hb qb Xb → sact qa Xa → sact qb Xb →
  set_map (gch ha) Xa ## cimg hb qb → set_map (gch hb) Xb ## cimg ha qa →
  evnew ev ## set_map (gch ha) Xa ∪ set_map (gch hb) Xb → istep q ev q' → evrecv ev ## q.1 →
  ∃ ha' hb' qa' qb', csplit ha' hb' qa' qb' q' ∧
    (cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev ∨ cmove Xb Xa hb ha hb' ha' qb qa qb' qa' ev).
Proof.
  intros Hcs HXa HXb HSa HSb HIa HIb Hnew Hst Hrecv. pose proof (lockfree.CStep.istep_actor _ _ _ Hst) as Hact.
  pose proof Hcs as (_ & _ & _ & _ & EM & _).
  rewrite EM, dom_union_L, elem_of_union in Hact. unfold sideM in Hact. rewrite !dom_fmap_L in Hact.
  destruct Hact as [Hact|Hact].
  - destruct (csplit_step_a Xa Xb ha hb qa qb q ev q' Hcs HXa HXb HSa HSb HIa HIb ltac:(tss) Hst Hact Hrecv) as (ha' & hb' & qa' & qb' & H1 & H2).
    exists ha', hb', qa', qb'. split; [done|by left].
  - destruct (csplit_step_a Xb Xa hb ha qb qa q ev q' (csplit_sym _ _ _ _ _ Hcs) HXb HXa HSb HSa HIb HIa ltac:(tss) Hst Hact Hrecv)
      as (hb' & ha' & qb' & qa' & H1 & H2).
    exists ha', hb', qa', qb'. split; [by apply csplit_sym|by right].
Qed.

(** ** The projection at the start *)

Lemma rinj_id q : rinj id q.
Proof. intros c c' _ _. unfold gch. simpl. done. Qed.

Lemma gch_id c : gch id c = c.
Proof. done. Qed.

Lemma cimg_id q : cimg id q = q.1.
Proof. unfold cimg. apply set_eq. intros c. rewrite elem_of_map. split; [by intros (? & -> & ?)|intros; by exists c]. Qed.

Lemma sideM_id q : sideM id q = q.2.
Proof. unfold sideM. rewrite <-(map_fmap_id q.2) at 2. apply map_fmap_ext. intros k e _. apply emap_id. Qed.

Lemma csplit_init C1 C2 K (M1 M2 : gmap nat expr) :
  M1 ##ₘ M2 → C1 ## C2 →
  csplit id id (C1, M1) (C2, M2) (C1 ∪ C2 ∪ K, M1 ∪ M2).
Proof.
  intros Hd H12. unfold csplit. rewrite !cimg_id, !sideM_id. simpl.
  split_and!; try done; try apply rinj_id; try (intros o; done).
  - by apply map_disjoint_dom.
  - tss.
  - tss.
Qed.

(** ** Growing the restricted channels (a receive internalizes, D13) *)

(** The composite may gain restricted channels. *)
Lemma csplit_grow_q ha hb qa qb q Z : csplit ha hb qa qb q → csplit ha hb qa qb (q.1 ∪ Z, q.2).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). unfold csplit. simpl.
  split_and!; try done; tss.
Qed.

(** Side a may gain restricted channels Z, when their images are
    restricted in q, apart from side b and met by no other restricted
    channel of side a. *)
Lemma csplit_grow_a ha hb qa qb q (Z : gset chan) :
  csplit ha hb qa qb q →
  (∀ c c', c ∈ Z → c' ∈ qa.1 ∪ Z → gch ha c = gch ha c' → c = c') →
  set_map (gch ha) Z ⊆ q.1 → set_map (gch ha) Z ## cimg hb qb →
  csplit ha hb (qa.1 ∪ Z, qa.2) qb q.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) HZi HZq HZb.
  assert (cimg ha (qa.1 ∪ Z, qa.2) = cimg ha qa ∪ set_map (gch ha) Z) as Ec.
  { unfold cimg. simpl. by rewrite set_map_union_L. }
  unfold csplit. rewrite Ec. split_and!; try done.
  - intros c c' Hc Hc'. simpl in Hc, Hc'. apply elem_of_union in Hc as [Hc|Hc]; [|by apply HZi].
    apply elem_of_union in Hc' as [Hc'|Hc']; [by apply H3|]. intros E. symmetry. apply HZi; [done|tss|done].
  - tss.
  - tss.
Qed.

(** ** A receive of an open run brings no restricted channel *)

Lemma ooffer_recv_fresh κ N C o w Ψ W Ψ' W' K :
  ooffer κ N C (SRecv o w) Ψ W Ψ' W' K → fchans w ## C.
Proof.
  intros (_ & S0 & x & fm & m & U & S & Ψin & _ & _ & HC & _ & _ & HV & _ & _).
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as E.
  unfold fchans. rewrite <-E. done.
Qed.

Lemma evrecv_ooffer κ N C i σ Ψ W Ψ' W' K :
  ooffer κ N C σ Ψ W Ψ' W' K → evrecv (EvOffer i σ) ## C.
Proof. destruct σ; simpl; try (intros; apply disjoint_empty_l). apply ooffer_recv_fresh. Qed.

(** ** One position of a composite open run at a projection *)

Lemma evrecv_tau ev : ev_tau ev → evrecv ev = ∅.
Proof. by destruct ev. Qed.

Theorem csplit_ostep κ N A ρ k Xa Xb ha hb qa qb :
  ostep κ N A ρ k → csplit ha hb qa qb (or_q ρ k) → rinjX ha qa Xa → rinjX hb qb Xb → sact qa Xa → sact qb Xb →
  set_map (gch ha) Xa ## cimg hb qb → set_map (gch hb) Xb ## cimg ha qa →
  (∀ ev, OpenRun.or_l ρ k = Some ev → evnew ev ## set_map (gch ha) Xa ∪ set_map (gch hb) Xb) →
  (OpenRun.or_l ρ k = None ∧ or_q ρ (S k) = or_q ρ k) ∨
  (∃ ev ha' hb' qa' qb', OpenRun.or_l ρ k = Some ev ∧ csplit ha' hb' qa' qb' (or_q ρ (S k)) ∧
     (cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev ∨ cmove Xb Xa hb ha hb' ha' qb qa qb' qa' ev)).
Proof.
  intros [(ev & wW & Hl & [Hst Hτ] & _)|[(i & σ & q' & K & wW & Hl & Hst & Hq & Ho & _)|(_ & Hq & Hl & _)]] Hcs HXa HXb HSa HSb HIa HIb Hnew.
  - right. destruct (csplit_step Xa Xb ha hb qa qb _ ev _ Hcs HXa HXb HSa HSb HIa HIb (Hnew ev Hl) Hst) as (ha' & hb' & qa' & qb' & H1 & H2).
    { rewrite evrecv_tau by done. apply disjoint_empty_l. }
    exists ev, ha', hb', qa', qb'. done.
  - right. destruct (csplit_step Xa Xb ha hb qa qb _ _ _ Hcs HXa HXb HSa HSb HIa HIb (Hnew _ Hl) Hst) as (ha' & hb' & qa' & qb' & H1 & H2).
    { eapply evrecv_ooffer. by eapply ooffer_x_ooffer. }
    exists (EvOffer i σ), ha', hb', qa', qb'. split_and!; [done| |done].
    rewrite Hq. by apply csplit_grow_q.
  - by left.
Qed.
