(** * P-Connect, the step clause of the composite (stage S4)

    One lemma per kind of step of the composite, over the clauses of the
    two components (compat/Connect.v). *)

From GV Require Export compat.ConnectCtx compat.ConnectRen.

(** ** The step clause of the composite *)

(** A τ step that is no link keeps the interface at every mode. *)
Definition ev_nolink (ev : event) : Prop :=
  ∀ i c o, ev ≠ EvSolo i (LSess (SLink ({[c]} ∪ {[o]}))) (PickLink c o).

Lemma ctau_nolink cm C ev Ψ : ev_nolink ev → ctau cm C ev Ψ Ψ.
Proof.
  intros Hn. destruct cm as [N|]; simpl; [|done]. split; [split|].
  - intros o (i & c & E & _). by destruct (Hn i c o).
  - done.
  - intros i c o E. by destruct (Hn i c o).
Qed.

Section core.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ψ1 ΨC Ψ2 ΨD : menv) (q1 q2 : proc) (CC : cctx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2).
  Local Abbreviation Σ1 := (mproj Ψ1).
  Local Abbreviation ΣC := (mproj ΨC).
  Local Abbreviation Σ2 := (mproj Ψ2).
  Local Abbreviation ΣD := (mproj ΨD).
  Let HT := cc_HT CC. Let Hc := cc_Hc CC. Let Hm := cc_Hm CC.
  Let H1 := cc_H1 CC. Let H2 := cc_H2 CC. Let L := cc_L CC.
  Let X1P := cc_X1P CC. Let X2P := cc_X2P CC. Let HP1 := cc_HP1 CC. Let HP2 := cc_HP2 CC.
  Let G1 := cc_G1 CC. Let G2 := cc_G2 CC.
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation pc := (pconn q1 q2 K).

  Local Lemma Hq1e M1 : soup M1 = q1.2 → erase (q1.1, M1) = q1.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q1. Qed.
  Local Lemma Hq2e M2 : soup M2 = q2.2 → erase (q2.1, M2) = q2.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q2. Qed.

  Local Lemma Hw : cnt cm (λ _, mwf (Ψ1 ∪ ΨC)) ∧ cnt cm (λ _, mwf (Ψ2 ∪ ΨD)).
  Proof. exact (mconn_mwf _ _ _ _ _ _ _ Hm). Qed.

  Local Lemma HP2r g : dcomm g → (∀ o, pheld (Σ2 ∪ ΣD) q2 o → g o = o) →
    ∀ j, ole j n → Pm κ cm j W1 (Ψ2 ∪ ΨD) TUnit (pmap g q2).
  Proof.
    intros Hd Hid j Hj. destruct (ren_held_id g _ _ Hd Hid) as (Hok & Hk & _).
    pose proof (HP2 g ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm g _ (proj2 Hw))) as H.
    rewrite msdrop_empty, mren_held_id, pfuse_empty in H; [by eapply Pm_down|].
    intros o Ho. apply Hid. left. by rewrite <-mproj_union, dom_mproj.
  Qed.

  Local Lemma HP1r g : dcomm g → (∀ o, pheld (Σ1 ∪ ΣC) q1 o → g o = o) →
    ∀ j, ole j n → Pm κ cm j W1 (Ψ1 ∪ ΨC) T (pmap g q1).
  Proof.
    intros Hd Hid j Hj. destruct (ren_held_id g _ _ Hd Hid) as (Hok & Hk & _).
    pose proof (HP1 g ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm g _ (proj1 Hw))) as H.
    rewrite msdrop_empty, mren_held_id, pfuse_empty in H; [by eapply Pm_down|].
    intros o Ho. apply Hid. left. by rewrite <-mproj_union, dom_mproj.
  Qed.

  Local Lemma ev_ren_ok1 ev : (match ev with EvSolo _ _ (PickLink o1 _) => ech o1 ∈ q1.1 | _ => True end) →
    dcomm (ev_ren ev) ∧ ∀ o, pheld (Σ2 ∪ ΣD) q2 o → ev_ren ev o = o.
  Proof.
    destruct ev as [? ? [| |? ?]| |]; simpl; intros Hl; try (split; [done|done]).
    split; [apply csub_dcomm_all|]. apply csub_held_id.
    destruct Hc as [_ _ Hcut _ _ _ _ _ _ HCC HC1 _]. rewrite chans_of_union, (cut_dual_chans _ _ Hcut). cc_set_solver.
  Qed.

  Local Lemma side_facts1 :
    Ψ1 ##ₘ ΨC ∧ (∀ o, o ∈ dom ΨC → o ∉ dom Ψ1 ∧ o ∉ dom Ψ2) ∧
    (∀ o, o ∈ dom ΨC → ech o ∈ q1.1 ∪ q2.1 ∪ K) ∧ (∀ o, o ∈ dom (Ψ1 ∪ Ψ2) → ech o ∉ q1.1 ∪ q2.1 ∪ K).
  Proof.
    destruct Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. split_and!.
    - by apply mdisj.
    - intros o Ho. rewrite <-!dom_mproj in *. split.
      + intros H. apply (H1C (ech o)); by apply elem_of_chans_of.
      + intros H. apply (H2C (ech o)); by apply elem_of_chans_of.
    - intros o Ho. rewrite <-dom_mproj in Ho. apply elem_of_chans_of in Ho. set_solver.
    - intros o Ho. rewrite <-dom_mproj, mproj_union, dom_union_L, elem_of_union in Ho.
      destruct Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; clear -Ho H12 H1C H2C HC1 HC2; set_solver.
  Qed.

  Local Lemma side_facts2 :
    Ψ2 ##ₘ ΨD ∧ (∀ o, o ∈ dom ΨD → o ∉ dom Ψ2 ∧ o ∉ dom Ψ1) ∧
    (∀ o, o ∈ dom ΨD → ech o ∈ q1.1 ∪ q2.1 ∪ K) ∧ (∀ o, o ∈ dom (Ψ2 ∪ Ψ1) → ech o ∉ q1.1 ∪ q2.1 ∪ K).
  Proof.
    destruct Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD. split_and!.
    - by apply mdisj.
    - intros o Ho. rewrite <-!dom_mproj in *. apply elem_of_chans_of in Ho as Ho'. rewrite HKD in Ho'. split.
      + intros H. apply (H2C (ech o)); [by apply elem_of_chans_of|done].
      + intros H. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - intros o Ho. rewrite <-dom_mproj in Ho. apply elem_of_chans_of in Ho. rewrite HKD in Ho. set_solver.
    - intros o Ho. rewrite <-dom_mproj, mproj_union, dom_union_L, elem_of_union in Ho.
      destruct Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; clear -Ho H12 H1C H2C HC1 HC2; set_solver.
  Qed.

  (** A τ step that p1 takes alone. *)
  Lemma tau_l1 M1 M2 ev q' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    istep (q1.1 ∪ q2.1 ∪ K, M1 ∪ M2) ev q' → ev_tau ev → ev_local q1.1 M1 ev →
    q'.1 ## chans_of (mproj (Ψ1 ∪ Ψ2)) →
    ∃ W' Ψ', W1 ⊑ W' ∧ ctau cm (q1.1 ∪ q2.1 ∪ K) ev (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ψ' T (erase q').
  Proof.
    intros Hd HM1 HM2 Hst Hτ Hloc Hfr.
    assert (q1.1 ## q2.1 ∪ K) as HC12 by (destruct Hc; cc_set_solver).
    destruct (istep_local _ _ _ _ _ _ _ Hd HC12 Hst Hloc) as (q1' & Hst1 & -> & Hsub & Hdj & Hd').
    destruct (ev_ren_ok1 ev) as [Hgd Hgid].
    { destruct ev as [? ? [| |? ?]| |]; simpl; try done. by destruct Hloc as [_ ?]. }
    destruct H1 as (_ & _ & Ht1 & _).
    destruct (Ht1 (q1.1, M1) ev q1' (Hq1e M1 HM1) Hst1 Hτ) as (W' & Ψa & HW' & Hct & A0 & A1).
    { rewrite mproj_union, chans_of_union. simpl in Hfr. rewrite mproj_union, chans_of_union in Hfr. unfold erase. simpl. cc_set_solver. }
    assert (erase (q1'.1 ∪ q2.1 ∪ K, q1'.2 ∪ (emap (ev_ren ev) <$> M2)) =
      pconn (erase q1') (pmap (ev_ren ev) q2) K) as He.
    { unfold erase, pconn, pmap. simpl. rewrite soup_union; [|apply map_disjoint_dom; rewrite dom_fmap_L; by apply map_disjoint_dom].
      rewrite soup_fmap, HM2. destruct (ren_held_id _ _ _ Hgd Hgid) as (_ & _ & E). unfold pmap in E. simpl in E.
      by rewrite E. }
    rewrite He.
    destruct side_facts1 as (F1 & F2 & F3 & F4).
    destruct (side_ctau cm Ψ1 ΨC Ψ2 ΨD q1.1 (q1.1 ∪ q2.1 ∪ K) ev Ψa F1 F2 ltac:(set_solver) F3 F4)
      as (Ψ1' & ΨC' & -> & E1 & EC & D1 & DC & Hct' & Hm');
      [intros i c o ->; by destruct Hloc as [_ ?]|exact Hct|
       destruct Hm as [_ Hm0]; destruct cm; [|done]; destruct Hm0 as (? & ? & ? & _); by split_and!|].
    assert (mconn cm Ψ1' ΨC' (erase q1').1 Ψ2 ΨD (pmap (ev_ren ev) q2).1) as Hc'.
    { split.
      - destruct (ren_held_id _ _ _ Hgd Hgid) as (_ & _ & ->). eapply conn_conv; [apply senv_eqv_sym, E1|apply senv_eqv_sym, EC|].
        apply (conn_C1 _ _ q1.1); [done| |].
        + unfold erase. simpl. cc_set_solver.
        + unfold erase. simpl. rewrite mproj_union, chans_of_union in Hfr. simpl in Hfr. cc_set_solver.
      - destruct Hm as [_ Hm0]. destruct cm; [|done]. destruct Hm0 as (_ & _ & _ & ? & ?). destruct Hm' as (? & ? & ?).
        by split_and!. }
    exists W', (Ψ1' ∪ Ψ2). split_and!; [done|done|]. split.
    - intros Hc0. pose proof (A0 Hc0) as HX.
      assert (cnt cm (λ _, mwf (Ψ1' ∪ ΨC'))) as Hwa.
      { destruct cm; [|done]. destruct Hm' as (_ & ? & ?). by apply mwf_union. }
      pose proof (cc_G1W CC W' (erase q1') (Ψ1' ∪ ΨC') id Ψ1' ΨC' Ψ2 ΨD (pmap (ev_ren ev) q2) HW' HX (fuse_ok_id _ _) (mfz_id cm _ Hwa)) as HG.
      rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in HG.
      rewrite (chans_of_conv _ _ EC). apply HG; [done|eapply Pm_mono; [exact HW'|by apply HP2r]|done].
    - intros Hc0 j Hj. rewrite (chans_of_conv _ _ EC).
      apply (cc_LW CC j W' (oadd_lt _ _ _ Hc0 Hj) Ψ1' ΨC' Ψ2 ΨD); [by apply A1|eapply Pm_mono; [exact HW'|apply HP2r; [done|done|exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj))]]|done].
  Qed.

  Local Lemma ev_ren_ok2 ev : (match ev with EvSolo _ _ (PickLink o1 _) => ech o1 ∈ q2.1 | _ => True end) →
    dcomm (ev_ren ev) ∧ ∀ o, pheld (Σ1 ∪ ΣC) q1 o → ev_ren ev o = o.
  Proof.
    destruct ev as [? ? [| |? ?]| |]; simpl; intros Hl; try (split; [done|done]).
    split; [apply csub_dcomm_all|]. apply csub_held_id.
    destruct Hc as [_ _ Hcut _ _ _ _ _ _ HCC _ HC2]. rewrite chans_of_union. cc_set_solver.
  Qed.

  (** A τ step that p2 takes alone. *)
  Lemma tau_l2 M1 M2 ev q' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    istep (q1.1 ∪ q2.1 ∪ K, M1 ∪ M2) ev q' → ev_tau ev → ev_local q2.1 M2 ev →
    q'.1 ## chans_of (mproj (Ψ1 ∪ Ψ2)) →
    ∃ W' Ψ', W1 ⊑ W' ∧ ctau cm (q1.1 ∪ q2.1 ∪ K) ev (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ψ' T (erase q').
  Proof.
    intros Hd HM1 HM2 Hst Hτ Hloc Hfr.
    assert (q2.1 ## q1.1 ∪ K) as HC21 by (destruct Hc; cc_set_solver).
    assert ((q1.1 ∪ q2.1 ∪ K, M1 ∪ M2) = (q2.1 ∪ q1.1 ∪ K, M2 ∪ M1)) as Esw.
    { f_equal; [cc_set_solver|by apply map_union_comm]. }
    rewrite Esw in Hst.
    destruct (istep_local _ _ _ _ _ _ _ (map_disjoint_sym _ _ Hd) HC21 Hst Hloc) as (q2' & Hst2 & -> & Hsub & Hdj & Hd').
    destruct (ev_ren_ok2 ev) as [Hgd Hgid].
    { destruct ev as [? ? [| |? ?]| |]; simpl; try done. by destruct Hloc as [_ ?]. }
    destruct H2 as (_ & _ & Ht2 & _).
    destruct (Ht2 (q2.1, M2) ev q2' (Hq2e M2 HM2) Hst2 Hτ) as (W' & Ψb & HW' & Hct & A0 & A1).
    { rewrite mproj_union, chans_of_union. simpl in Hfr. rewrite mproj_union, chans_of_union in Hfr. unfold erase. simpl.
      rewrite (cut_dual_chans ΣC ΣD) by (by destruct Hc). cc_set_solver. }
    destruct (ren_held_id _ _ _ Hgd Hgid) as (Hok & Hk & E1').
    assert (erase (q2'.1 ∪ q1.1 ∪ K, q2'.2 ∪ (emap (ev_ren ev) <$> M1)) =
      pconn (pmap (ev_ren ev) q1) (erase q2') K) as He.
    { unfold erase, pconn. simpl. unfold pmap in E1'. simpl in E1'. rewrite E1'.
      rewrite soup_union; [|apply map_disjoint_dom; rewrite dom_fmap_L; apply map_disjoint_dom, Hd'].
      rewrite soup_fmap, HM1. f_equal; [cc_set_solver|apply (comm_L (⊎))]. }
    rewrite He.
    assert (q1.1 ∪ q2.1 ∪ K = q2.1 ∪ q1.1 ∪ K) as EC12 by cc_set_solver.
    destruct side_facts2 as (F1 & F2 & F3 & F4).
    destruct (side_ctau cm Ψ2 ΨD Ψ1 ΨC q2.1 (q1.1 ∪ q2.1 ∪ K) ev Ψb F1 F2 ltac:(set_solver) F3 F4)
      as (Ψ2' & ΨD' & -> & E2 & ED & D2 & DD & Hct' & Hm');
      [intros i c o ->; by destruct Hloc as [_ ?]|exact Hct|
       destruct Hm as [[_ _ [Hcd _] _ _ _ _ _ _ _ _ _] Hm0]; destruct cm; [|done]; destruct Hm0 as (? & ? & ? & ? & ?);
       split_and!; [|done|done]; apply mcut_sym; [|done]; intros o0; rewrite <-!dom_mproj; apply Hcd|].
    assert (mconn cm Ψ1 ΨC (pmap (ev_ren ev) q1).1 Ψ2' ΨD' (erase q2').1) as Hc'.
    { split.
      - rewrite E1'. apply conn_sym. eapply conn_conv; [apply senv_eqv_sym, E2|apply senv_eqv_sym, ED|].
        apply conn_sym. apply (conn_C2 _ _ _ _ _ q2.1); [done| |].
        + unfold erase. simpl. cc_set_solver.
        + unfold erase. simpl. rewrite mproj_union, chans_of_union in Hfr. simpl in Hfr. cc_set_solver.
      - destruct Hm as [[_ _ [Hcd _] _ _ _ _ _ _ _ _ _] Hm0]. destruct cm; [|done].
        destruct Hm0 as (_ & ? & ? & _ & _). destruct Hm' as (Hct2 & ? & ?). split_and!; [|done..].
        apply mcut_sym; [|done]. intros o0. rewrite DD, <-!dom_mproj.
        rewrite (Hcd (edual o0)), edual_edual. done. }
    assert (Ψ1 ∪ Ψ2' = Ψ2' ∪ Ψ1) as Ecomm.
    { apply map_union_comm. apply map_disjoint_dom. rewrite D2. apply map_disjoint_dom. apply mdisj.
      apply chans_disj_map. by destruct Hc. }
    exists W', (Ψ1 ∪ Ψ2'). split_and!; [done| |].
    { rewrite Ecomm, (map_union_comm Ψ1 Ψ2); [done|]. apply mdisj, chans_disj_map. by destruct Hc. }
    split.
    - intros Hc0. pose proof (A0 Hc0) as HX.
      assert (cnt cm (λ _, mwf (Ψ2' ∪ ΨD'))) as Hwb.
      { destruct cm; [|done]. destruct Hm' as (_ & ? & ?). by apply mwf_union. }
      pose proof (cc_G2W CC W' (erase q2') (Ψ2' ∪ ΨD') id Ψ1 ΨC Ψ2' ΨD' (ev_ren ev) ∅ HW' HX (fuse_ok_id _ _) (mfz_id cm _ Hwb)) as HG.
      rewrite !msdrop_empty, !pfuse_empty, mren_id_map, pmap_id, mren_held_id in HG.
      + apply HG; [done|rewrite mproj_union; by apply pren_fuse_ok|apply mfz_nil, (proj1 Hw)|done|done].
      + intros o Ho. apply Hgid. left. by rewrite <-mproj_union, dom_mproj.
    - intros Hc0 j Hj. apply (cc_LW CC j W' (oadd_lt _ _ _ Hc0 Hj) Ψ1 ΨC Ψ2' ΨD'); [eapply Pm_mono; [exact HW'|apply HP1r; [done|done|exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj))]]|by apply A1|done].
  Qed.

  Local Lemma at_cost_down c Ψ T' p j : mat_cost_P n c (Pm κ cm) (λ W Ψ T p, X1 W Ψ T p ∨ X2 W Ψ T p) W1 Ψ T' p →
    ole (oadd j c) n → Pm κ cm j W1 Ψ T' p.
  Proof.
    intros [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hcz].
    - destruct (A0 eq_refl) as [?|?]; eapply Pm_down; [exact Hj|by apply X1P|exact Hj|by apply X2P].
    - by apply A1.
  Qed.

  Local Lemma at_cost_or1 c Ψ T' p : mat_cost_P n c (Pm κ cm) X1 W1 Ψ T' p →
    mat_cost_P n c (Pm κ cm) (λ W Ψ T p, X1 W Ψ T p ∨ X2 W Ψ T p) W1 Ψ T' p.
  Proof. intros [A0 A1]. split; [intros; left; by apply A0|done]. Qed.
  Local Lemma at_cost_or2 c Ψ T' p : mat_cost_P n c (Pm κ cm) X2 W1 Ψ T' p →
    mat_cost_P n c (Pm κ cm) (λ W Ψ T p, X1 W Ψ T p ∨ X2 W Ψ T p) W1 Ψ T' p.
  Proof. intros [A0 A1]. split; [intros; right; by apply A0|done]. Qed.

  Local Lemma lookup_cut o S x : (Σ1 ∪ ΣC) !! o = Some (S, x) → ech o ∈ K → ΣC !! o = Some (S, x).
  Proof.
    intros H Ho. destruct (lookup_union_cases _ _ _ _ H) as [H'|[_ H']]; [|done].
    exfalso. destruct Hc as [_ _ _ _ _ _ _ H1C _ _ _ _]. apply (H1C (ech o)); [|done].
    apply elem_of_chans_of. by eapply elem_of_dom_2.
  Qed.

  Local Lemma lookup_cut2 o S x : (Σ2 ∪ ΣD) !! o = Some (S, x) → ech o ∈ K → ΣD !! o = Some (S, x).
  Proof.
    intros H Ho. destruct (lookup_union_cases _ _ _ _ H) as [H'|[_ H']]; [|done].
    exfalso. destruct Hc as [_ _ _ _ _ _ _ _ H2C _ _ _]. apply (H2C (ech o)); [|done].
    apply elem_of_chans_of. by eapply elem_of_dom_2.
  Qed.

  (** The menv lookups of a cut end. *)
  Local Lemma mlookup_cut o S x fm : (Ψ1 ∪ ΨC) !! o = Some ((S, x), fm) → ech o ∈ K → ΨC !! o = Some ((S, x), fm).
  Proof.
    intros H Ho. apply lookup_union_Some_raw in H as [H|[_ H]]; [|done].
    exfalso. destruct Hc as [_ _ _ _ _ _ _ H1C _ _ _ _]. apply (H1C (ech o)); [|done].
    apply elem_of_chans_of. rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma mlookup_cut2 o S x fm : (Ψ2 ∪ ΨD) !! o = Some ((S, x), fm) → ech o ∈ K → ΨD !! o = Some ((S, x), fm).
  Proof.
    intros H Ho. apply lookup_union_Some_raw in H as [H|[_ H]]; [|done].
    exfalso. destruct Hc as [_ _ _ _ _ _ _ _ H2C _ _ _]. apply (H2C (ech o)); [|done].
    apply elem_of_chans_of. rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma mlk1 o sx fm : (Ψ1 ∪ ΨC) !! o = Some (sx, fm) → (Σ1 ∪ ΣC) !! o = Some sx.
  Proof. intros H. rewrite <-mproj_union. apply lookup_mproj_Some. eauto. Qed.
  Local Lemma mlk2 o sx fm : (Ψ2 ∪ ΨD) !! o = Some (sx, fm) → (Σ2 ∪ ΣD) !! o = Some sx.
  Proof. intros H. rewrite <-mproj_union. apply lookup_mproj_Some. eauto. Qed.

  Local Lemma chans_of_delete_pf (Σ : senv) o : pfree Σ → o ∈ dom Σ → chans_of (delete o Σ) = chans_of Σ ∖ {[ech o]}.
  Proof.
    intros Hf Ho. unfold chans_of. rewrite dom_delete_L. apply set_eq. intros c. rewrite elem_of_difference, !elem_of_map.
    split.
    - intros (o' & -> & Ho'). apply elem_of_difference in Ho' as [Ho1 Ho2]. split; [eauto|].
      intros He%elem_of_singleton. apply ech_eq in He as [->| ->]; [cc_set_solver|]. apply (Hf _ Ho). by rewrite edual_edual.
    - intros [(o' & -> & Ho') Hn]. exists o'. split; [done|]. apply elem_of_difference. split; [done|].
      intros ->%elem_of_singleton. by apply Hn, elem_of_singleton.
  Qed.

  Lemma conn_delete o :
    o ∈ dom ΣC → mconn cm Ψ1 (delete o ΨC) q1.1 Ψ2 (delete (edual o) ΨD) q2.1 ∧
      chans_of (mproj (delete o ΨC)) = K ∖ {[ech o]}.
  Proof.
    intros Ho. pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    assert (chans_of (delete o ΣC) = K ∖ {[ech o]}) as HK by (by apply chans_of_delete_pf).
    split; [|by rewrite mproj_delete]. split.
    - unfold mconn. rewrite !mproj_delete. constructor.
      + by apply map_disjoint_delete_r.
      + by apply map_disjoint_delete_r.
      + split.
        * intros o'. rewrite !dom_delete_L, !elem_of_difference, Hcd, !elem_of_singleton.
          split; intros [? Hn]; split; try done; intros E; apply Hn; [by rewrite <-E, edual_edual|by rewrite E, edual_edual].
        * intros o' S x Hl. apply lookup_delete_Some in Hl as [Hne Hl]. destruct (Hct _ _ _ Hl) as (S' & ? & ?).
          exists S'. split; [|done]. rewrite lookup_delete_ne; [done|]. intros E. by apply Hne, edual_inj.
      + done.
      + done.
      + intros o' Ho'. rewrite !dom_delete_L in Ho' |- *. cc_set_solver.
      + done.
      + rewrite HK. clear -H1C H2C HC1 HC2. cc_set_solver.
      + rewrite HK. clear -H1C H2C HC1 HC2. cc_set_solver.
      + done.
      + rewrite HK. clear -H1C H2C HC1 HC2. cc_set_solver.
      + rewrite HK. clear -H1C H2C HC1 HC2. cc_set_solver.
    - destruct Hm as [_ Hm0]. destruct cm; [|done]. destruct Hm0 as (Hcut & W1' & WC & W2' & WD).
      split_and!; [|done|by apply mwf_delete|done|by apply mwf_delete].
      intros o' e1 e2 E1 E2. apply lookup_delete_Some in E1 as [_ E1]. apply lookup_delete_Some in E2 as [_ E2].
      by apply (Hcut o').
  Qed.

  (** A close across the cut. *)
  Lemma tau_close M1 M2 i j o e e' f f' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    M1 !! i = Some e → M2 !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' → ech o ∈ q1.1 ∪ q2.1 ∪ K →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T
      (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o]}, <[j := f']> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi Hj He Hf HoC.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD.
    destruct H1 as (_ & _ & (_ & _ & _ & S1c & _)). destruct H2 as (_ & _ & (_ & _ & _ & S2c & _)).
    assert (istep (q1.1, M1) (EvOffer i (SClose o)) (q1.1 ∖ sentc (SClose o), <[i := e']> M1) → ech o ∉ q1.1 →
      ∃ S0 x fm, (Ψ1 ∪ ΨC) !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd ∧
        mat_cost_P n (c_give κ) (Pm κ cm) X1 W1 (delete o (Ψ1 ∪ ΨC)) T (erase (q1.1 ∖ sentc (SClose o), <[i := e']> M1))) as C1.
    { intros Hs _. exact (S1c _ _ _ _ (Hq1e M1 HM1) Hs). }
    assert (istep (q2.1, M2) (EvOffer j (SClose (edual o))) (q2.1 ∖ sentc (SClose (edual o)), <[j := f']> M2) →
      ∃ S0 x fm, (Ψ2 ∪ ΨD) !! edual o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd ∧
        mat_cost_P n (c_give κ) (Pm κ cm) X2 W1 (delete (edual o) (Ψ2 ∪ ΨD)) TUnit (erase (q2.1 ∖ sentc (SClose (edual o)), <[j := f']> M2))) as C2.
    { intros Hs. exact (S2c _ _ _ _ (Hq2e M2 HM2) Hs). }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct C2 as (S0 & x & fm & Hl & _).
      { eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; cc_set_solver]. }
      apply mlk2 in Hl.
      apply (HC1 (ech o) Ho). apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl. cc_set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct C1 as (S0 & x & fm & Hl & _); [eapply p_act_session; [exact Hi|exact He|simpl; cc_set_solver]|done|].
      apply mlk1 in Hl.
      apply (HC2 (ech o) Ho). apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. cc_set_solver. }
    assert (ech o ∈ K) as HoK by cc_set_solver.
    destruct C1 as (S0 & x & fm & L1 & U1 & A1); [eapply p_act_session; [exact Hi|exact He|simpl; cc_set_solver]|done|].
    destruct C2 as (S0' & x' & fm' & L2 & U2 & A2); [eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; cc_set_solver]|].
    unfold erase in A1, A2. simpl in A1, A2. rewrite difference_empty_L in A1, A2.
    apply mlookup_cut in L1; [|done]. apply mlookup_cut2 in L2; [|by rewrite ech_edual].
    assert (o ∈ dom ΣC) as HoC' by (rewrite dom_mproj; by eapply elem_of_dom_2).
    destruct (conn_delete o HoC') as [Hc' HK'].
    assert (delete o (Ψ1 ∪ ΨC) = Ψ1 ∪ delete o ΨC) as E1.
    { rewrite delete_union, (delete_id Ψ1); [done|]. apply eq_None_not_Some. intros [? ?].
      apply mdisj in Hd1. eapply (map_disjoint_spec Ψ1 ΨC); eassumption. }
    assert (delete (edual o) (Ψ2 ∪ ΨD) = Ψ2 ∪ delete (edual o) ΨD) as E2.
    { rewrite delete_union, (delete_id Ψ2); [done|]. apply eq_None_not_Some. intros [? ?].
      apply mdisj in Hd2. eapply (map_disjoint_spec Ψ2 ΨD); eassumption. }
    rewrite E1 in A1. rewrite E2 in A2.
    assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o]}, <[j := f']> (<[i := e']> (M1 ∪ M2))) =
      pconn (q1.1, soup (<[i := e']> M1)) (q2.1, soup (<[j := f']> M2)) (chans_of (mproj (delete o ΨC)))) as Ee.
    { assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      assert (M1 !! j = None) as Hj1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      unfold erase, pconn. simpl. rewrite HK'. f_equal; [cc_set_solver|].
      rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)).
      rewrite soup_union; [done|]. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|done]. }
    rewrite Ee. split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ lv Hlv.
    destruct (oadd_le_part lv _ _ _ Hlv) as [Hj1 Hj2].
    apply (L lv (sync_lt κ lv n Hlv) Ψ1 (delete o ΨC) Ψ2 (delete (edual o) ΨD)).
    - eapply at_cost_down; [apply at_cost_or1, A1|assumption].
    - eapply at_cost_down; [apply at_cost_or2, A2|assumption].
    - done.
  Qed.

  Lemma conn_update o S y fm S' fm' :
    ΨC !! o = Some fm → ΨD !! edual o = Some fm' → sdual S S' → cnt cm (λ _, ssub (dual S) S') →
    mconn cm Ψ1 (<[o := ((S, y), (fm.2.2, fm.2.2))]> ΨC) q1.1 Ψ2 (<[edual o := ((S', y‾), (fm'.2.2, fm'.2.2))]> ΨD) q2.1 ∧
      chans_of (mproj (<[o := ((S, y), (fm.2.2, fm.2.2))]> ΨC)) = K.
  Proof.
    intros Lo Lo' Hs Hss. assert (o ∈ dom ΣC) as Ho by (rewrite dom_mproj; by eapply elem_of_dom_2).
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    assert (edual o ∈ dom ΣD) as Ho' by (apply Hcd; by rewrite edual_edual).
    assert (chans_of (<[o := (S, y)]> ΣC) = K) as HK.
    { unfold chans_of. rewrite dom_insert_L. clear -Ho. cc_set_solver. }
    split; [|by rewrite mproj_insert]. split.
    - rewrite !mproj_insert. simpl. constructor.
      + apply map_disjoint_insert_r. split; [|done]. apply eq_None_not_Some. intros [? ?].
        apply elem_of_dom in Ho as [? ?]. eapply (disj_lookup Σ1 ΣC); eassumption.
      + apply map_disjoint_insert_r. split; [|done]. apply eq_None_not_Some. intros [? ?].
        apply elem_of_dom in Ho' as [? ?]. eapply (disj_lookup Σ2 ΣD); eassumption.
      + split.
        * intros o'. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton, Hcd.
          split; intros [E|E]; try (right; done); left; [rewrite E; by rewrite edual_edual|by rewrite <-E, edual_edual].
        * intros o' S0 x0 Hl. destruct (decide (o' = o)) as [->|Hne].
          -- rewrite lookup_insert_eq in Hl. injection Hl as <- <-. exists S'. by rewrite lookup_insert_eq.
          -- rewrite lookup_insert_ne in Hl by done. destruct (Hct _ _ _ Hl) as (S1 & ? & ?).
             exists S1. rewrite lookup_insert_ne; [done|]. intros E. by apply Hne, edual_inj.
      + done.
      + done.
      + intros o' Ho1. rewrite dom_insert_L in Ho1 |- *. apply elem_of_union in Ho1 as [Ho1%elem_of_singleton|Ho1].
        * subst. intros [E|E]%elem_of_union.
          -- apply elem_of_singleton in E. by apply (edual_ne o).
          -- by apply (HfC _ Ho).
        * intros [E|E]%elem_of_union; [|by apply (HfC _ Ho1)].
          apply elem_of_singleton in E. apply (HfC _ Ho). rewrite <-E, edual_edual. done.
      + done.
      + by rewrite HK.
      + by rewrite HK.
      + done.
      + by rewrite HK.
      + by rewrite HK.
    - destruct Hm as [_ Hm0]. destruct cm; [|done]. destruct Hm0 as (Hcut & W1' & WC & W2' & WD).
      split_and!; [|done| |done|].
      + intros o' e1 e2 E1 E2. destruct (decide (o' = o)) as [->|Hne].
        * rewrite lookup_insert_eq in E1. rewrite lookup_insert_eq in E2. injection E1 as <-. injection E2 as <-.
          simpl. split; [|done]. by destruct (Hcut o _ _ Lo Lo').
        * rewrite lookup_insert_ne in E1 by done. rewrite lookup_insert_ne in E2 by (intros E; by apply Hne, edual_inj).
          by apply (Hcut o').
      + apply mwf_insert; [done|apply fle_refl].
      + apply mwf_insert; [done|apply fle_refl].
  Qed.

  (** A choice across the cut, p1 selecting. *)
  Lemma tau_choice12 M1 M2 i j o b e e' f f' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    M1 !! i = Some e → M2 !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T
      (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi Hj He Hf.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD.
    destruct H1 as (_ & _ & (_ & _ & _ & _ & S1c & _)). destruct H2 as (_ & _ & (_ & _ & _ & _ & _ & S2c & _)).
    assert (ech o ∉ q1.1 → ∃ S0 x fm S1 S2, (Ψ1 ∪ ΨC) !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2 ∧
        mat_cost_P n (c_give κ) (Pm κ cm) X1 W1 (<[o := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> (Ψ1 ∪ ΨC)) T
          (erase (q1.1 ∖ sentc (SSel o b), <[i := e']> M1))) as C1.
    { intros Hn. eapply (S1c _ _ _ _ _ (Hq1e M1 HM1)). eapply p_act_session; [exact Hi|exact He|simpl; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q2.1 → ∃ S0 x fm S1 S2, (Ψ2 ∪ ΨD) !! edual o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2 ∧
        mat_cost_P n (c_take κ) (Pm κ cm) X2 W1 (<[edual o := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> (Ψ2 ∪ ΨD)) TUnit
          (erase (q2.1 ∖ sentc (SBra (edual o) b), <[j := f']> M2))) as C2.
    { intros Hn. eapply (S2c _ _ _ _ _ (Hq2e M2 HM2)). eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct C2 as (S0 & x & fm & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk2 in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl.
      clear -Ho Hl HC1. cc_set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct C1 as (S0 & x & fm & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk1 in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. clear -Ho Hl HC2. cc_set_solver. }
    destruct C1 as (S0 & x & fm & S1 & S2 & L1 & U1 & A1); [done|].
    destruct C2 as (S0' & x' & fm' & S1' & S2' & L2 & U2 & A2); [done|].
    assert (ech o ∈ K) as HoK.
    { pose proof (mlk1 _ _ _ L1) as L1s. pose proof (mlk2 _ _ _ L2) as L2s.
      destruct (lookup_union_cases _ _ _ _ L1s) as [Lc|[_ Lc]]; [|by apply elem_of_dom_2, elem_of_chans_of in Lc].
      exfalso. apply elem_of_dom_2, elem_of_chans_of in Lc. apply elem_of_dom_2, elem_of_chans_of in L2s.
      rewrite chans_of_union, HKD, ech_edual in L2s. clear -Lc L2s H12 H1C. cc_set_solver. }
    apply mlookup_cut in L1; [|done]. apply mlookup_cut2 in L2; [|by rewrite ech_edual].
    assert (ΣC !! o = Some (S0, x)) as L1s by (apply lookup_mproj_Some; eauto).
    assert (ΣD !! edual o = Some (S0', x')) as L2s by (apply lookup_mproj_Some; eauto).
    destruct (proj2 Hcut _ _ _ L1s) as (S0'' & L2' & Hdu). rewrite L2s in L2'. injection L2' as -> ->.
    destruct (sdual_plus _ _ _ _ Hdu U1) as (T1 & T2 & U2' & D1 & D2). rewrite U2 in U2'. injection U2' as -> ->.
    assert (cnt cm (λ _, ssub (dual (bsel b S1 S2)) (bsel b T1 T2))) as Hss.
    { destruct Hm as [_ Hm0]. destruct cm; [|done]. destruct Hm0 as (Hcut0 & _).
      destruct (Hcut0 o _ _ L1 L2) as [_ Hp]. simpl in Hp.
      destruct (pdual_plus _ _ _ _ _ _ Hp U1 U2) as [P1 P2]. by destruct b. }
    destruct (conn_update o (bsel b S1 S2) (sel_pt x b) _ (bsel b T1 T2) _ L1 L2 (sdual_bsel b _ _ _ _ D1 D2) Hss) as [Hc' HK'].
    rewrite sel_bra_pt in Hc'. simpl in Hc', HK'.
    unfold erase in A1, A2. simpl in A1, A2. rewrite difference_empty_L in A1, A2.
    rewrite insert_union_r in A1 by (apply eq_None_not_Some; intros [? ?]; apply mdisj in Hd1; eapply (map_disjoint_spec Ψ1 ΨC); eassumption).
    rewrite insert_union_r in A2 by (apply eq_None_not_Some; intros [? ?]; apply mdisj in Hd2; eapply (map_disjoint_spec Ψ2 ΨD); eassumption).
    assert (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2))) =
      pconn (q1.1, soup (<[i := e']> M1)) (q2.1, soup (<[j := f']> M2)) (chans_of (mproj (<[o := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> ΨC)))) as Ee.
    { assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      assert (M1 !! j = None) as Hj1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      unfold erase, pconn. simpl. rewrite HK'. f_equal.
      rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)).
      rewrite soup_union; [done|]. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|done]. }
    rewrite Ee. split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ lv Hlv.
    destruct (oadd_le_part lv _ _ _ Hlv) as [Hj1 Hj2].
    apply (L lv (sync_lt κ lv n Hlv) Ψ1 (<[o := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> ΨC) Ψ2
      (<[edual o := ((bsel b T1 T2, bra_pt (x‾) b), (fm'.2, fm'.2))]> ΨD)); [| |exact Hc'].
    - eapply at_cost_down; [apply at_cost_or1, A1|assumption].
    - eapply at_cost_down; [apply at_cost_or2, A2|assumption].
  Qed.

  (** A choice across the cut, p2 selecting. *)
  Lemma tau_choice21 M1 M2 i j o b e e' f f' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    M2 !! i = Some e → M1 !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T
      (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi Hj He Hf.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD.
    destruct H1 as (_ & _ & (_ & _ & _ & _ & _ & S1c & _)). destruct H2 as (_ & _ & (_ & _ & _ & _ & S2c & _)).
    assert (ech o ∉ q2.1 → ∃ S0 x fm S1 S2, (Ψ2 ∪ ΨD) !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2 ∧
        mat_cost_P n (c_give κ) (Pm κ cm) X2 W1 (<[o := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> (Ψ2 ∪ ΨD)) TUnit
          (erase (q2.1 ∖ sentc (SSel o b), <[i := e']> M2))) as C2.
    { intros Hn. eapply (S2c _ _ _ _ _ (Hq2e M2 HM2)). eapply p_act_session; [exact Hi|exact He|simpl; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q1.1 → ∃ S0 x fm S1 S2, (Ψ1 ∪ ΨC) !! edual o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2 ∧
        mat_cost_P n (c_take κ) (Pm κ cm) X1 W1 (<[edual o := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> (Ψ1 ∪ ΨC)) T
          (erase (q1.1 ∖ sentc (SBra (edual o) b), <[j := f']> M1))) as C1.
    { intros Hn. eapply (S1c _ _ _ _ _ (Hq1e M1 HM1)). eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct C2 as (S0 & x & fm & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk2 in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD in Hl.
      clear -Ho Hl HC1. cc_set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct C1 as (S0 & x & fm & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk1 in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, ech_edual in Hl. clear -Ho Hl HC2. cc_set_solver. }
    destruct C2 as (S0 & x & fm & S1 & S2 & L2 & U2 & A2); [done|].
    destruct C1 as (S0' & x' & fm' & S1' & S2' & L1 & U1 & A1); [done|].
    assert (ech o ∈ K) as HoK.
    { pose proof (mlk1 _ _ _ L1) as L1s. pose proof (mlk2 _ _ _ L2) as L2s.
      destruct (lookup_union_cases _ _ _ _ L1s) as [Lc|[_ Lc]]; [|by apply elem_of_dom_2, elem_of_chans_of in Lc; rewrite ech_edual in Lc].
      exfalso. apply elem_of_dom_2, elem_of_chans_of in Lc. apply elem_of_dom_2, elem_of_chans_of in L2s.
      rewrite ech_edual in Lc. rewrite chans_of_union, HKD in L2s. clear -Lc L2s H12 H1C. cc_set_solver. }
    apply mlookup_cut in L1; [|by rewrite ech_edual]. apply mlookup_cut2 in L2; [|done].
    assert (ΣC !! edual o = Some (S0', x')) as L1s by (apply lookup_mproj_Some; eauto).
    assert (ΣD !! o = Some (S0, x)) as L2s by (apply lookup_mproj_Some; eauto).
    destruct (proj2 Hcut _ _ _ L1s) as (S0'' & L2' & Hdu). rewrite edual_edual, L2s in L2'. injection L2' as -> ->.
    destruct (sdual_with _ _ _ _ Hdu U1) as (T1 & T2 & U2' & D1 & D2). rewrite U2 in U2'. injection U2' as <- <-.
    rewrite <-(edual_edual o) in L2.
    assert (cnt cm (λ _, ssub (dual (bsel b S1' S2')) (bsel b S1 S2))) as Hss.
    { destruct Hm as [_ Hm0]. destruct cm; [|done]. destruct Hm0 as (Hcut0 & _).
      destruct (Hcut0 (edual o) _ _ L1 L2) as [_ Hp]. simpl in Hp.
      apply pdual_sym in Hp. rewrite edual_edual in L2.
      destruct (pdual_plus _ _ _ _ _ _ Hp U2 U1) as [P1 P2]. apply pdual_sym in P1, P2. by destruct b. }
    destruct (conn_update (edual o) (bsel b S1' S2') (bra_pt x' b) _ (bsel b S1 S2) _ L1 L2 (sdual_bsel b _ _ _ _ D1 D2) Hss) as [Hc' HK'].
    rewrite bra_sel_pt, edual_edual in Hc'. simpl in Hc', HK'. rewrite edual_edual in L2.
    unfold erase in A1, A2. simpl in A1, A2. rewrite difference_empty_L in A1, A2.
    rewrite insert_union_r in A1 by (apply eq_None_not_Some; intros [? ?]; apply mdisj in Hd1; eapply (map_disjoint_spec Ψ1 ΨC); eassumption).
    rewrite insert_union_r in A2 by (apply eq_None_not_Some; intros [? ?]; apply mdisj in Hd2; eapply (map_disjoint_spec Ψ2 ΨD); eassumption).
    assert (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2))) =
      pconn (q1.1, soup (<[j := f']> M1)) (q2.1, soup (<[i := e']> M2)) (chans_of (mproj (<[edual o := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> ΨC)))) as Ee.
    { assert (M1 !! i = None) as Hi1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      assert (M2 !! j = None) as Hj2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
      unfold erase, pconn. simpl. rewrite HK'. f_equal.
      rewrite insert_union_r, insert_union_l by (by rewrite ?lookup_insert_ne by (intros ->; congruence)).
      rewrite soup_union; [done|]. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
      apply map_disjoint_insert_r. split; [done|done]. }
    rewrite Ee. split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ lv Hlv.
    destruct (oadd_le_part lv _ _ _ Hlv) as [Hj1 Hj2].
    apply (L lv (sync_lt κ lv n Hlv) Ψ1 (<[edual o := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> ΨC) Ψ2
      (<[o := ((bsel b S1 S2, sel_pt (x'‾) b), (fm.2, fm.2))]> ΨD)); [| |exact Hc'].
    - eapply at_cost_down; [apply at_cost_or1, A1|assumption].
    - eapply at_cost_down; [apply at_cost_or2, A2|assumption].
  Qed.
End core.
