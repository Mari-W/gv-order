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

Definition rinj (h : cend → cend) (q : config) : Prop :=
  ∀ c c', c ∈ q.1 → c' ∈ live q → gch h c = gch h c' → c = c'.

Definition cimg (h : cend → cend) (q : config) : gset chan := set_map (gch h) q.1.
Definition sideM (h : cend → cend) (q : config) : gmap nat expr := emap h <$> q.2.

Lemma live_side h q : dcomm h → live (cimg h q, sideM h q) = set_map (gch h) (live q).
Proof. intros Hh. apply (live_cmap h q Hh). Qed.

(** ** Factoring a renaming into a fusion after an injective renaming *)

Section factor.
  (** P: preferred representatives (the channels of the side interface). *)
  Context (g : cend → cend) (Hg : dcomm g) (L Cr X P : gset chan)
    (Hr : ∀ c c', c ∈ Cr → c' ∈ L → gch g c = gch g c' → c = c').

  Local Definition before (c' c : chan) : Prop :=
    (c' ∈ P ∧ c ∉ P) ∨ ((c' ∈ P ↔ c ∈ P) ∧ (encode c' < encode c)%positive).
  Local Instance before_dec c' c : Decision (before c' c).
  Proof. unfold before. apply _. Defined.

  Local Definition earlier (c : chan) : Prop :=
    set_Exists (λ c', gch g c' = gch g c ∧ before c' c) L.
  Local Instance earlier_dec c : Decision (earlier c).
  Proof. unfold earlier. apply _. Defined.

  Local Definition NR : gset chan := filter earlier L.

  Local Lemma Cr_rep c : c ∈ Cr → c ∉ NR.
  Proof.
    intros Hc Hn. apply elem_of_filter in Hn as [(c' & Hc' & E & Hlt) _].
    assert (c = c') as <- by (apply Hr; [done|done|done]). destruct Hlt as [[? ?]|[_ ?]]; [done|lia].
  Qed.

  Local Lemma rep_uniq c1 c2 : c1 ∈ L → c2 ∈ L → c1 ∉ NR → c2 ∉ NR → gch g c1 = gch g c2 → c1 = c2.
  Proof.
    intros H1 H2 N1 N2 E. destruct (decide (c1 = c2)) as [|Hne]; [done|]. exfalso.
    assert (encode c1 ≠ encode c2) as Hne' by (intros Ee; by apply Hne, (inj encode)).
    destruct (decide (c1 ∈ P)) as [P1|P1], (decide (c2 ∈ P)) as [P2|P2].
    2:{ apply N2, elem_of_filter. split; [|done]. exists c1. split_and!; [done|done|by left]. }
    2:{ apply N1, elem_of_filter. split; [|done]. exists c2. split_and!; [done|done|by left]. }
    all: destruct (Pos.lt_total (encode c1) (encode c2)) as [Hlt|[Heq|Hlt]]; [|done|].
    all: try (apply N2, elem_of_filter; split; [|done]; exists c1; split_and!; [done|done|right; split; [tauto|done]]).
    all: try (apply N1, elem_of_filter; split; [|done]; exists c2; split_and!; [done|done|right; split; [tauto|done]]).
  Qed.

  Lemma factor : ∃ h0 φ D, dcomm h0 ∧ cinj h0 L ∧ dcomm φ ∧ (∀ o, ech o ∉ D → φ o = o) ∧
    (∀ o, ech o ∈ D → ech (φ o) ∉ (set_map (gch g) Cr : gset chan) ∧ ech (φ o) ∉ D ∧
       ech (φ o) ∈ (set_map (gch g) L : gset chan)) ∧
    D ## set_map (gch g) Cr ∧ D ## X ∧ (∀ o, ech o ∈ L → φ (h0 o) = g o) ∧
    (∀ c, c ∈ Cr → gch h0 c = gch g c) ∧
    (∀ o, ech o ∈ L → ech o ∈ P → (∀ c', c' ∈ L → c' ∈ P → gch g c' = gch g (ech o) → c' = ech o) → h0 o = g o).
  Proof.
    set (IL := set_map (gch g) L : gset chan).
    set (ICr := set_map (gch g) Cr : gset chan).
    destruct (fresh_pull id NR (X ∪ IL ∪ ICr ∪ L)) as (kc & h' & Hk1 & Hk2 & Hk3 & _ & Hk5).
    assert (dcomm h') as Hh' by (apply Hk5; intros o; done).
    set (D := set_map kc NR : gset chan).
    assert (∀ c, c ∈ D → c ∉ X ∪ IL ∪ ICr ∪ L) as HD.
    { intros c (c0 & -> & Hc0)%elem_of_map. by apply Hk1. }
    assert (∀ o, ech o ∈ D → ∃ o0, ech o0 ∈ NR ∧ o = lang.Syntax.cmap kc o0) as Hpre.
    { intros o Ho. apply elem_of_map in Ho as (c0 & Ec & Hc0).
      destruct o as [c|c]; simpl in Ec; subst c; [exists (EPos c0)|exists (ENeg c0)]; done. }
    set (h0 := λ o, if decide (ech o ∈ NR) then lang.Syntax.cmap kc o else g o).
    set (φ := λ o, if decide (ech o ∈ D) then g (h' o) else o).
    assert (∀ c, c ∈ NR → c ∈ L) as HNR by (intros c Hc; by apply elem_of_filter in Hc as [_ Hc]).
    assert (∀ c, c ∈ L → gch g c ∈ IL) as HIL by (intros c Hc; by apply elem_of_map_2).
    assert (∀ c, gch h0 c = if decide (c ∈ NR) then kc c else gch g c) as Eh0.
    { intros c. unfold gch, h0. simpl. by case_decide. }
    exists h0, φ, D. split_and!.
    - intros o. unfold h0. rewrite ech_edual. case_decide; [apply cmap_edual|apply Hg].
    - intros c1 c2 H1 H2. rewrite !Eh0. case_decide as N1; case_decide as N2.
      + by apply Hk2.
      + intros E. exfalso. apply (Hk1 c1 N1). rewrite E. pose proof (HIL c2 H2). tss.
      + intros E. exfalso. apply (Hk1 c2 N2). rewrite <-E. pose proof (HIL c1 H1). tss.
      + by apply rep_uniq.
    - intros o. unfold φ. rewrite ech_edual. case_decide; [by rewrite Hh', Hg|done].
    - intros o Ho. unfold φ. by rewrite decide_False.
    - intros o Ho. destruct (Hpre o Ho) as (o0 & Ho0 & ->). unfold φ. rewrite decide_True by done.
      rewrite Hk3 by done. rewrite (ech_g g Hg). split_and!.
      + intros (c & Ec & Hc)%elem_of_map. apply (Cr_rep c Hc). rewrite (Hr c (ech o0)); [done|done|by apply HNR|done].
      + intros Hin. apply (HD _ Hin). pose proof (HIL _ (HNR _ Ho0)). tss.
      + by apply HIL, HNR.
    - intros c Hc Hc'. apply (HD c Hc). tss.
    - intros c Hc Hc'. apply (HD c Hc). tss.
    - intros o Ho. unfold h0. case_decide as N.
      + unfold φ. rewrite decide_True; [by rewrite Hk3|]. rewrite ech_cmap. by apply elem_of_map_2.
      + unfold φ. rewrite decide_False; [done|]. intros Hin. apply (HD _ Hin). rewrite (ech_g g Hg).
        pose proof (HIL _ Ho). tss.
    - intros c Hc. rewrite Eh0. by rewrite decide_False by (by apply Cr_rep).
    - intros o Ho HP Hs. unfold h0. rewrite decide_False; [done|].
      intros Hn. apply elem_of_filter in Hn as [(c' & Hc' & E & Hb) _].
      destruct Hb as [[_ Hb]|[Hb Hlt]]; [done|].
      assert (c' = ech o) as -> by (apply Hs; [done|tauto|done]). lia.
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

Section side.
  Context (ha : cend → cend) (Hha : dcomm ha) (qa : config) (Hr : rinj ha qa).
  (** Xa: further channels of the side that keep their names, the
      channels of its interface, which no thread need hold. *)
  Context (Xa : gset chan) (HrX : ∀ c c', c ∈ qa.1 → c' ∈ Xa → gch ha c = gch ha c' → c = c').

  Theorem side_pull ev qs :
    istep (cimg ha qa, sideM ha qa) ev qs →
    evnew ev ## set_map (gch ha) Xa →
    (∃ ea qa' ha', istep qa ea qa' ∧ ev = evmap ha' ea ∧ qs = (cimg ha' qa', sideM ha' qa') ∧ dcomm ha' ∧
       rinj ha' qa' ∧ (∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) ∧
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
          (∀ u y, u ∈ fends w → (y ∈ fends w ∨ ech y ∈ live qm ∪ Xa ∪ live qa) → ech (ha' y) ∈ cimg ha qa →
             ha' u = edual (ha' y) → u = edual y))).
  Proof.
    intros Hst Hnew. destruct qa as [Ca Ma].
    destruct (factor ha Hha (live (Ca, Ma) ∪ Xa) Ca (evchans ev) Xa) as (h0 & φ & D & Hh0 & Hinj & Hφ & Hid & Himg & HDC & HDX & Eφ & Eh0 & Eh0P).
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
    assert (∀ o, ech o ∈ D → ech (φ o) ∉ C0 ∧ ech (φ o) ∉ D) as Himg'.
    { intros o Ho. destruct (Himg o Ho) as (H1 & H2 & _). done. }
    assert (∀ c, c ∉ D → gch φ c = c) as Hfix by (intros c Hc; by apply (gch_fix φ D)).
    assert (∀ c, c ∈ D → gch φ c ∈ IL ∧ gch φ c ∉ C0) as HDimg.
    { intros c Hc. unfold gch. destruct (Himg (EPos c) Hc) as (H1 & _ & H3). done. }
    assert (live (C0, sideM ha (Ca, Ma)) = set_map (gch ha) (live (Ca, Ma))) as HIL by (apply live_side; done).
    rewrite EM in Hst.
    assert ((C0, emap h0 <$> Ma) = cmap h0 (Ca, Ma)) as Ecm by (unfold cmap; simpl; by rewrite EC0).
    destruct (istep_fuse_back φ D C0 Hφ Hid Himg' HDC (emap h0 <$> Ma) ev qs ltac:(tss) Hst)
      as [(ev0 & q0 & Hst0 & Eev & Eqs & Hfx)|(i & j & σ & σ' & q1 & q2 & Eev & Hfs & Hs1 & Hs2 & Eqs)].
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
      exists ea, qa', (φ ∘ h'). split_and!.
      + done.
      + subst ev ev0. by rewrite evmap_compose.
      + rewrite Eqs, Eq0. destruct qa' as [Ca' Ma']. unfold cmap, cimg, sideM. simpl. f_equal.
        * apply set_eq. intros c. rewrite !elem_of_map. split; intros (c' & -> & Hc'); exists c'; split; try done;
            rewrite <-(gch_compose φ h' c' Hφ), Hfix; try done; by destruct (HK1 c' Hc').
        * rewrite <-map_fmap_compose. apply map_fmap_ext. intros k e _. simpl. by rewrite emap_emap.
      + by apply dcomm_compose.
      + intros c c' Hc Hc' E. rewrite <-!(gch_compose φ h' _ Hφ) in E.
        destruct (HK1 c Hc) as [HcD Hc2]. rewrite (Hfix _ HcD) in E.
        destruct (decide (gch h' c' ∈ D)) as [HD|HD].
        * exfalso. destruct (HDimg _ HD) as [Hi1 Hi2]. rewrite <-E in Hi1, Hi2. tss.
        * rewrite (Hfix _ HD) in E. apply Hinj'; [|tss|done]. apply elem_of_union_l, elem_of_union_r. by apply live_l.
      + intros o Ho. simpl. rewrite Hag by done. by apply Eφ.
      + intros i0 o0 w ->. simpl in Eev0.
        assert (∀ u, u ∈ fends w → φ (h' u) = h' u) as Hfw.
        { intros u Hu. apply (Hfx i0 (h' o0) (emap h' w) Eev0). rewrite fends_emap. by apply elem_of_map_2. }
        assert (∀ c, c ∈ fchans w → c ∈ evchans (EvOffer i0 (SRecv o0 w))) as Hwe.
        { intros c (u & Hu & <-)%elem_of_fchans. unfold evchans. simpl. apply elem_of_map_2. tss. }
        assert (∀ c, c ∈ fchans w → gch φ (gch h' c) = gch h' c) as Hfc.
        { intros c (u & Hu & <-)%elem_of_fchans. rewrite <-(ech_gch h' u Hh'), <-(ech_gch φ _ Hφ), Hfw by done. done. }
        split.
        * intros c c' Hc Hc' E. rewrite <-!(gch_compose φ h' _ Hφ), !Hfc in E by done.
          apply Hinj'; [apply elem_of_union_r; by apply Hwe|apply elem_of_union_r; by apply Hwe|done].
        * intros u a Hu Ha Hs E. simpl in E. rewrite Hfw in E by done.
          assert (h' a = ha a) as Ea.
          { rewrite Hag by tss. apply Eh0P; [tss|done|]. intros c' _ Hc' Ec'. by apply Hs. }
          rewrite (Hag a), Eφ, <-Ea, <-Hh' in E by tss.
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
      + intros c c' Hc Hc' E. rewrite <-!(gch_compose φ h'' _ Hφ) in E.
        rewrite (Eh'' c Hc) in E. pose proof (HinC0 c Hc) as Hk.
        rewrite (Hfix (gch h0 c)) in E by tss.
        destruct (decide (gch h'' c' ∈ D)) as [HD|HD].
        * exfalso. destruct (HDimg _ HD) as [_ Hi2]. rewrite <-E in Hi2. tss.
        * rewrite (Hfix _ HD), <-(Eh'' c Hc) in E. apply Hinj2; [|tss|done]. apply elem_of_union_l, elem_of_union_r. by apply live_l.
      + intros o Ho. simpl. rewrite Hag1 by done. by apply Eφ.
      + intros o Ho. simpl. by rewrite Hag2.
      + intros c (c' & -> & Hc')%elem_of_map. rewrite <-(gch_compose φ h'' c' Hφ), Eh'' by done.
        pose proof (HinC0 c' Hc'). rewrite Hfix; [by apply HinC0|tss].
      + destruct Hfs as [(o & p & v & E & _)|(o & p & b & E & _)]; rewrite E in Eσ;
          destruct σ1; simpl in Eσ; try discriminate; injection Eσ as -> ->; eauto.
      + intros o1 v1 o2 w -> ->.
        destruct Hfs as [(o & p & v & E1 & E2 & _ & _)|(o & p & b & E1 & _)]; [|rewrite Eσ in E1; discriminate].
        rewrite Eσ in E1. rewrite Eσ' in E2. simpl in E1, E2. injection E1 as _ Ev1. injection E2 as _ Ev2.
        assert (emap h'' w = emap h' v1) as Ev by congruence.
        assert (∀ e, ech (φ e) ∈ C0 → φ e = e) as Hfixc.
        { intros e He. destruct (decide (ech e ∈ D)) as [HD|HD]; [by destruct (Himg' e HD)|by apply Hid]. }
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
          rewrite (Hfixc (h'' y) Hc) in E.
          assert (φ (h'' u) = h'' u) as Eu. { apply Hfixc. rewrite E, ech_edual. by rewrite (Hfixc (h'' y) Hc) in Hc. }
          rewrite Eu, <-Hh'' in E.
          assert (ech u = ech (edual y)) as Ec.
          { apply Hinj2; [apply elem_of_union_r; by apply Hwe| |rewrite <-!(ech_gch h'' _ Hh''), E; done].
            rewrite ech_edual. destruct Hy as [Hy|Hy]; [apply elem_of_union_r; by apply Hwe|].
            by apply elem_of_union_l, elem_of_union_l. }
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
  cimg ha qa ⊆ q.1 ∧ cimg hb qb ⊆ q.1 ∧ cimg ha qa ## cimg hb qb ∧
  echans (soup (sideM ha qa)) ## cimg hb qb ∧ echans (soup (sideM hb qb)) ## cimg ha qa.

Lemma sideM_disj ha hb qa qb : dom qa.2 ## dom qb.2 → sideM ha qa ##ₘ sideM hb qb.
Proof. intros H. apply map_disjoint_dom. unfold sideM. by rewrite !dom_fmap_L. Qed.

Lemma csplit_sym ha hb qa qb q : csplit ha hb qa qb q → csplit hb ha qb qa q.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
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
      istep qa ea qa' → ev = evmap ha' ea → hb' = hb → qb' = qb → (∀ o, ech o ∈ live qa ∪ Xa → ha' o = ha o) →
      recvx Xa ha ha' ea →
      cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev
  | MTwo i j σ1 σ2 qm g :
      ev = EvSync i j (smap g σ1) → istep qa (EvOffer i σ1) qm → istep qm (EvOffer j σ2) qa' →
      smap ha' σ2 = sdual_lbl (smap g σ1) → (∀ o, ech o ∈ live qa ∪ Xa → g o = ha o) →
      (∀ o, ech o ∈ live qm ∪ Xa → ha' o = g o) → (∀ o v, σ1 = SSend o v → ∀ u, ech u ∈ fchans v → ha' u = g u) →
      (∀ o1 v1 o2 w, σ1 = SSend o1 v1 → σ2 = SRecv o2 w →
          ((∀ y y', y ∈ fends v1 → y' ∈ fends v1 → g y = g y' → y = y') →
             ∀ u u', u ∈ fends w → u' ∈ fends w → ha' u = ha' u' → u = u') ∧
          (∀ u y, u ∈ fends w → (y ∈ fends w ∨ ech y ∈ live qm ∪ Xa ∪ live qa) → ech (ha' y) ∈ cimg ha qa →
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
      (∀ o, ech o ∈ live qa ∪ Xa → g o = ha o) → ha' = csub o1 o2 ∘ g → hb' = csub o1 o2 ∘ hb → qb' = qb →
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
  rewrite !gch_csub in E. destruct (HX c Hc) as [N1 N2]. rewrite decide_False in E by done.
  case_decide as E'; [by destruct N2|]. by apply Hr.
Qed.

Lemma evrecv_cross_l i σ : evrecv (EvOffer i σ) ⊆ sentc (sdual_lbl σ).
Proof. destruct σ; simpl; tss. Qed.

Lemma evrecv_cross_r j σ : evrecv (EvOffer j (sdual_lbl σ)) ⊆ sentc σ.
Proof. destruct σ; simpl; tss. Qed.

(** ** One composite step, the side a acting *)

Theorem csplit_step_a Xa Xb ha hb qa qb q ev q' :
  csplit ha hb qa qb q → rinjX ha qa Xa → rinjX hb qb Xb → evnew ev ## set_map (gch ha) Xa →
  istep q ev q' → ev_actor ev ∈ dom qa.2 → evrecv ev ## q.1 →
  ∃ ha' hb' qa' qb', csplit ha' hb' qa' qb' q' ∧ cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev.
Proof.
  intros Hcs HXa HXb Hnew Hst Hact Hrecv.
  destruct Hcs as (Hha & Hhb & Hra & Hrb & EM & Hdom & HCa & HCb & Hab & Hea & Heb).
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
    destruct (side_pull ha Hha qa Hra Xa HXa ev qa'' Hsa Hnew) as
      [(ea & qa' & ha' & Hsa' & Eev & Eqa & Hha' & Hra' & Hag & Hrx)
      |(i & j & σ1 & σ2 & qm & qa' & g & ha' & Eev & Hs1 & Hs2 & Eσ & Eqa & Hg & Hha' & Hra' & Hag1 & Hag2 & Hsub & Hshape & Hrx2)].
    + exists ha', hb, qa', qb. split; [|by apply (MLoc _ _ _ _ _ _ _ _ _ _ _ ea)].
      rewrite Eqa in F1, F2. simpl in F1, F2. rewrite Eq'. rewrite Eqa. simpl.
      split_and!; try done.
      * destruct (istep_dom _ _ _ Hsa') as [Hd' _]. rewrite Eev, evkid_evmap in Hkid. tss.
      * tss.
      * tss.
      * intros c Hc Hc'. apply F1 in Hc. apply elem_of_union in Hc as [Hc|Hc]; [tss|]. apply (Hn1 c Hc), HCb, Hc'.
      * intros c Hc Hc'. apply F2 in Hc. apply elem_of_union in Hc as [[Hc|Hc]%elem_of_union|Hc]; [tss| |].
        -- apply (Hn1 c Hc), HCb, Hc'.
        -- apply (Hrecv c Hc), HCb, Hc'.
      * intros c Hc Hc'. apply F1 in Hc'. apply elem_of_union in Hc' as [Hc'|Hc']; [tss|]. tss.
    + exists ha', hb, qa', qb. split.
      2:{ apply (MTwo _ _ _ _ _ _ _ _ _ _ _ i j σ1 σ2 qm g); try done.
          - intros o Ho. apply Hag2. tss.
          - intros o v -> u Hu. apply Hag2. apply elem_of_union_r. by apply (offer_send_live _ _ _ _ _ Hs1). }
      subst ev. rewrite Eqa in F2. simpl in F2. rewrite Eq', Eqa. simpl.
      assert (cimg ha' qa' ⊆ C1) as Hsub' by exact Hsub.
      split_and!; try done.
      * rewrite (offer_dom _ _ _ _ Hs2), (offer_dom _ _ _ _ Hs1). done.
      * intros c Hc. apply Hsub' in Hc. tss.
      * intros c Hc. tss.
      * intros c Hc Hc'. apply (Hab c); [by apply Hsub'|done].
      * intros c Hc Hc'. apply F2 in Hc. simpl in Hc. rewrite !union_empty_r_L in Hc. by apply (Hea c).
      * intros c Hc Hc'. apply (Heb c); [done|by apply Hsub'].
  - (* a close of a cut channel whose two ends side a holds *)
    destruct (side_pull ha Hha qa Hra Xa HXa _ qa1 Hs1 ltac:(simpl; apply disjoint_empty_l)) as
      [(ea1 & qm & ha1 & Hsa1 & Eev1 & Eqa1 & Hha1 & Hra1 & Hag1 & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea1 as [| |i' σ1]; simpl in Eev1; try discriminate. injection Eev1 as <- Eσ1.
    pose proof (offer_C _ _ _ _ Hs1) as G1. pose proof (offer_C _ _ _ _ Hs2) as G2.
    pose proof (istep_echans _ _ _ Hs1) as G3. pose proof (istep_echans _ _ _ Hs2) as G4. simpl in G1, G3.
    rewrite Eqa1 in Hs2.
    assert (rinjX ha1 qm Xa) as HXm.
    { apply (rinjX_mono ha ha1 qa qm Xa HXa); [|done]. apply (offer_C _ _ _ _ Hsa1). }
    destruct (side_pull ha1 Hha1 qm Hra1 Xa HXm _ qa2 Hs2 ltac:(simpl; apply disjoint_empty_l)) as
      [(ea2 & qa' & ha2 & Hsa2 & Eev2 & Eqa2 & Hha2 & Hra2 & Hag2 & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea2 as [| |j' σ2]; simpl in Eev2; try discriminate. injection Eev2 as <- Eσ2.
    exists ha2, hb, qa', qb. split.
    + rewrite Eq'. rewrite Eqa1 in G1, G2, G3, G4. rewrite Eqa2 in G2, G4 |- *. simpl in *.
      assert (cimg ha2 qa' ⊆ C1) as Hsub' by (intros c Hc; apply G1, G2, Hc).
      split_and!; try done.
      * rewrite (offer_dom _ _ _ _ Hsa2), (offer_dom _ _ _ _ Hsa1). done.
      * intros c Hc. apply Hsub' in Hc. tss.
      * intros c Hc. tss.
      * intros c Hc Hc'. apply (Hab c); [by apply Hsub'|done].
      * intros c Hc Hc'. apply G4 in Hc. rewrite !union_empty_r_L in Hc. apply G3 in Hc.
        rewrite !union_empty_r_L in Hc. by apply (Hea c).
      * intros c Hc Hc'. apply (Heb c); [done|by apply Hsub'].
    + apply (MTwo _ _ _ _ _ _ _ _ _ _ _ i j σ1 σ2 qm ha1); try done.
      * by rewrite Eev, <-Eσ1.
      * by rewrite <-Eσ2, <-Eσ1.
      * intros o0 v0 ->. simpl in Eσ1. discriminate.
      * intros o0 v0 ? ? ->. simpl in Eσ1. discriminate.
  - (* a sync across the cut *)
    destruct (side_pull ha Hha qa Hra Xa HXa _ qa'' Hsa ltac:(simpl; apply disjoint_empty_l)) as
      [(ea & qa' & ha' & Hsa' & Eeva & Eqa & Hha' & Hra' & Hag & Hrxa)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct (side_pull hb Hhb qb Hrb Xb HXb _ qb'' Hsb ltac:(simpl; apply disjoint_empty_l)) as
      [(eb & qb' & hb' & Hsb' & Eevb & Eqb & Hhb' & Hrb' & Hagb & Hrxb)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
      [|discriminate].
    destruct ea as [| |i' σa]; simpl in Eeva; try discriminate. injection Eeva as <- Eσa.
    destruct eb as [| |j' σb]; simpl in Eevb; try discriminate. injection Eevb as <- Eσb.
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
      * rewrite EC2. intros c Hc Hc'. apply elem_of_difference in Hc' as [Hc' N]. apply G1 in Hc.
        rewrite union_empty_r_L in Hc. apply elem_of_union in Hc as [Hc|Hc]; [by apply (Hea c)|]. by apply N, R1.
      * rewrite EC1. intros c Hc Hc'. apply elem_of_difference in Hc' as [Hc' N]. apply G2 in Hc.
        rewrite union_empty_r_L in Hc. apply elem_of_union in Hc as [Hc|Hc]; [by apply (Heb c)|]. by apply N, R2.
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
    assert (ech o2 ∉ C2) as N22 by tss.
    assert (dcomm (csub o1 o2)) as Hcs by apply csub_dcomm_all.
    assert (dom (<[i := e']> M1) = dom qa.2) as Edi.
    { rewrite dom_insert_L, Edom1. apply elem_of_dom_2 in He. rewrite Edom1 in He. tss. }
    destruct (decide (ech o2 ∈ C1)) as [H2|H2].
    + destruct (side_pull ha Hha qa Hra Xa HXa _ _ (Hin H2) ltac:(simpl; apply disjoint_empty_l)) as
        [(ea & qa' & g & Hsa' & Eeva & Eqa & Hg & Hrg & Hag & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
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
        -- rewrite EMa', EC2'. intros c Hc Hc'. apply echans_csub in Hc as [[-> _]|[_ Hc]]; [done|]. apply HM1' in Hc.
           by apply (Hea c).
        -- rewrite EC'', sideM_compose. intros c Hc Hc'. apply echans_csub in Hc as [[-> _]|[_ Hc]].
           ++ apply elem_of_difference in Hc' as [_ N]. by apply N, elem_of_singleton.
           ++ apply elem_of_difference in Hc' as [Hc' _]. by apply (Heb c).
      * apply (MLinkX _ _ _ _ _ _ _ _ _ _ _ i o1 o2 ea g); try done. left. done.
    + destruct (side_pull ha Hha qa Hra Xa HXa _ _ (Hout H2) ltac:(simpl; apply disjoint_empty_l)) as
        [(ea & qa' & g & Hsa' & Eeva & Eqa & Hg & Hrg & Hag & _)|(? & ? & ? & ? & ? & ? & ? & ? & E & _)];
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
        -- rewrite EMa', EC2'. intros c Hc Hc'. apply echans_csub in Hc as [[-> _]|[_ Hc]]; [by apply N22|].
           apply HM1' in Hc. by apply (Hea c).
        -- rewrite EC'', sideM_compose. intros c Hc Hc'. apply echans_csub in Hc as [[-> _]|[_ Hc]]; [by apply H2|].
           by apply (Heb c).
      * apply (MLinkX _ _ _ _ _ _ _ _ _ _ _ i o1 o2 ea g); try done. right. done.
Qed.

(** ** One composite step, either side acting *)

Theorem csplit_step Xa Xb ha hb qa qb q ev q' :
  csplit ha hb qa qb q → rinjX ha qa Xa → rinjX hb qb Xb →
  evnew ev ## set_map (gch ha) Xa ∪ set_map (gch hb) Xb → istep q ev q' → evrecv ev ## q.1 →
  ∃ ha' hb' qa' qb', csplit ha' hb' qa' qb' q' ∧
    (cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev ∨ cmove Xb Xa hb ha hb' ha' qb qa qb' qa' ev).
Proof.
  intros Hcs HXa HXb Hnew Hst Hrecv. pose proof (lockfree.CStep.istep_actor _ _ _ Hst) as Hact.
  pose proof Hcs as (_ & _ & _ & _ & EM & _).
  rewrite EM, dom_union_L, elem_of_union in Hact. unfold sideM in Hact. rewrite !dom_fmap_L in Hact.
  destruct Hact as [Hact|Hact].
  - destruct (csplit_step_a Xa Xb ha hb qa qb q ev q' Hcs HXa HXb ltac:(tss) Hst Hact Hrecv) as (ha' & hb' & qa' & qb' & H1 & H2).
    exists ha', hb', qa', qb'. split; [done|by left].
  - destruct (csplit_step_a Xb Xa hb ha qb qa q ev q' (csplit_sym _ _ _ _ _ Hcs) HXb HXa ltac:(tss) Hst Hact Hrecv)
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
  M1 ##ₘ M2 → echans (soup M1) ## C2 → echans (soup M2) ## C1 → C1 ## C2 →
  csplit id id (C1, M1) (C2, M2) (C1 ∪ C2 ∪ K, M1 ∪ M2).
Proof.
  intros Hd H1 H2 H12. unfold csplit. rewrite !cimg_id, !sideM_id. simpl.
  split_and!; try done; try apply rinj_id; try (intros o; done).
  - by apply map_disjoint_dom.
  - tss.
  - tss.
Qed.

(** ** Growing the restricted channels (a receive internalizes, D13) *)

(** The composite may gain restricted channels. *)
Lemma csplit_grow_q ha hb qa qb q Z : csplit ha hb qa qb q → csplit ha hb qa qb (q.1 ∪ Z, q.2).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). unfold csplit. simpl.
  split_and!; try done; tss.
Qed.

(** Side a may gain restricted channels Z among its live channels, when
    their images are restricted in q, apart from side b and met by no
    other live channel of side a. *)
Lemma csplit_grow_a ha hb qa qb q (Z : gset chan) :
  csplit ha hb qa qb q → Z ⊆ live qa →
  (∀ c c', c ∈ Z → c' ∈ live qa → gch ha c = gch ha c' → c = c') →
  set_map (gch ha) Z ⊆ q.1 → set_map (gch ha) Z ## cimg hb qb ∪ echans (soup (sideM hb qb)) →
  csplit ha hb (qa.1 ∪ Z, qa.2) qb q.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11) HZ HZi HZq HZb.
  assert (live (qa.1 ∪ Z, qa.2) = live qa) as El by (unfold live; simpl; unfold live in HZ; tss).
  assert (cimg ha (qa.1 ∪ Z, qa.2) = cimg ha qa ∪ set_map (gch ha) Z) as Ec.
  { unfold cimg. simpl. by rewrite set_map_union_L. }
  unfold csplit. rewrite Ec. split_and!; try done.
  - intros c c' Hc Hc'. rewrite El in Hc'. simpl in Hc. apply elem_of_union in Hc as [Hc|Hc]; [by apply H3|by apply HZi].
  - tss.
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
  ostep κ N A ρ k → csplit ha hb qa qb (or_q ρ k) → rinjX ha qa Xa → rinjX hb qb Xb →
  (∀ ev, OpenRun.or_l ρ k = Some ev → evnew ev ## set_map (gch ha) Xa ∪ set_map (gch hb) Xb) →
  (OpenRun.or_l ρ k = None ∧ or_q ρ (S k) = or_q ρ k) ∨
  (∃ ev ha' hb' qa' qb', OpenRun.or_l ρ k = Some ev ∧ csplit ha' hb' qa' qb' (or_q ρ (S k)) ∧
     (cmove Xa Xb ha hb ha' hb' qa qb qa' qb' ev ∨ cmove Xb Xa hb ha hb' ha' qb qa qb' qa' ev)).
Proof.
  intros [(ev & wW & Hl & [Hst Hτ] & _)|[(i & σ & q' & K & wW & Hl & Hst & Hq & Ho & _)|(_ & Hq & Hl & _)]] Hcs HXa HXb Hnew.
  - right. destruct (csplit_step Xa Xb ha hb qa qb _ ev _ Hcs HXa HXb (Hnew ev Hl) Hst) as (ha' & hb' & qa' & qb' & H1 & H2).
    { rewrite evrecv_tau by done. apply disjoint_empty_l. }
    exists ev, ha', hb', qa', qb'. done.
  - right. destruct (csplit_step Xa Xb ha hb qa qb _ _ _ Hcs HXa HXb (Hnew _ Hl) Hst) as (ha' & hb' & qa' & qb' & H1 & H2).
    { by eapply evrecv_ooffer. }
    exists (EvOffer i σ), ha', hb', qa', qb'. split_and!; [done| |done].
    rewrite Hq. by apply csplit_grow_q.
  - by left.
Qed.
