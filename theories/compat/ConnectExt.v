(** * P-Connect, external steps of the composite (stage S4)

    An external step of the composite is an external step of the
    component of its thread on an interface end. Close, select, branch
    and link change the interface of that component only. *)

From GV Require Export compat.ConnectTau.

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

Lemma conn_del_iface2 Σ1 ΣC C1 Σ2 ΣD C2 o :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → conn Σ1 ΣC C1 (delete o Σ2) ΣD C2.
Proof. intros Hc. apply conn_sym, conn_del_iface1, conn_sym, Hc. Qed.

Lemma conn_retype2 Σ1 ΣC C1 Σ2 ΣD C2 o v :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → o ∈ dom Σ2 → conn Σ1 ΣC C1 (<[o := v]> Σ2) ΣD C2.
Proof. intros Hc Ho. apply conn_sym, conn_retype1; [by apply conn_sym|done]. Qed.

(** Q-Link reads the entries of the two linked ends only. *)
Lemma lok_eqon N (A B : menv) os : (∀ o, o ∈ os → A !! o = B !! o) → lok N (mctr A) os → lok N (mctr B) os.
Proof.
  intros He Hl o1 o2 p1 p2 Hos Hne H1 H2. apply (Hl o1 o2 p1 p2 Hos Hne).
  - unfold mctr in *. rewrite lookup_fmap in H1 |- *. rewrite He; [done|]. rewrite Hos. set_solver.
  - unfold mctr in *. rewrite lookup_fmap in H2 |- *. rewrite He; [done|]. rewrite Hos. set_solver.
Qed.

Lemma plink_eqon (A B : menv) os : (∀ o, o ∈ os → A !! o = B !! o) → plink (mpen A) os → plink (mpen B) os.
Proof.
  intros He (o1 & o2 & S1 & S2 & Hos & Hne & H1 & H2 & Hs). exists o1, o2, S1, S2. split_and!; [done|done| | |done].
  - unfold mpen in *. rewrite lookup_fmap in H1 |- *. rewrite <-He; [done|]. rewrite Hos. set_solver.
  - unfold mpen in *. rewrite lookup_fmap in H2 |- *. rewrite <-He; [done|]. rewrite Hos. set_solver.
Qed.

Section ext.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ψ1 ΨC Ψ2 ΨD : menv) (q1 q2 : proc) (CC : cctx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2).
  Local Abbreviation Σ1 := (mproj Ψ1).
  Local Abbreviation ΣC := (mproj ΨC).
  Local Abbreviation Σ2 := (mproj Ψ2).
  Local Abbreviation ΣD := (mproj ΨD).
  Let HT := cc_HT CC. Let Hc := cc_Hc CC. Let Hm := cc_Hm CC.
  Let H1 := cc_H1 CC. Let H2 := cc_H2 CC. Let L := cc_L CC.
  Let HP1 := cc_HP1 CC. Let HP2 := cc_HP2 CC.
  Let G1 := cc_G1 CC. Let G2 := cc_G2 CC.
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation pc := (pconn q1 q2 K).

  Local Lemma Hq1e M1 : soup M1 = q1.2 → erase (q1.1, M1) = q1.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q1. Qed.
  Local Lemma Hq2e M2 : soup M2 = q2.2 → erase (q2.1, M2) = q2.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q2. Qed.
  Local Lemma side (M1 M2 : gmap nat expr) i e : (M1 ∪ M2) !! i = Some e → M1 !! i = Some e ∨ M2 !! i = Some e.
  Proof. intros [H|[_ H]]%lookup_union_Some_raw; auto. Qed.

  Local Lemma Hw : cnt cm (λ _, mwf (Ψ1 ∪ ΨC)) ∧ cnt cm (λ _, mwf (Ψ2 ∪ ΨD)).
  Proof. exact (mconn_mwf _ _ _ _ _ _ _ Hm). Qed.

  Local Lemma HP2id : Pm κ cm n W1 (Ψ2 ∪ ΨD) TUnit q2.
  Proof.
    pose proof (HP2 id ∅ (fuse_ok_id _ _) (mfz_id _ _ (proj2 Hw))) as P.
    by rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in P.
  Qed.
  Local Lemma HP1id : Pm κ cm n W1 (Ψ1 ∪ ΨC) T q1.
  Proof.
    pose proof (HP1 id ∅ (fuse_ok_id _ _) (mfz_id _ _ (proj1 Hw))) as P.
    by rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in P.
  Qed.

  (** A step of p1 that changes only its interface. *)
  Lemma ext_comp1 c Ψ1' p1' :
    mat_cost_P n c (Pm κ cm) X1 W1 (Ψ1' ∪ ΨC) T p1' → mconn cm Ψ1' ΨC p1'.1 Ψ2 ΨD q2.1 →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (Ψ1' ∪ Ψ2) T (pconn p1' q2 K).
  Proof.
    intros [A0 A1] Hc'. assert (cnt cm (λ _, mwf (Ψ1' ∪ ΨC))) as Hw1 by apply (mconn_mwf _ _ _ _ _ _ _ Hc'). split.
    - intros Hz. pose proof (G1 p1' _ id Ψ1' ΨC Ψ2 ΨD q2 (A0 Hz) (fuse_ok_id _ _) (mfz_id _ _ Hw1)) as HG.
      rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in HG. apply HG; [done|exact HP2id|done].
    - intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1' ΨC Ψ2 ΨD); [by apply A1| |done].
      eapply Pm_down; [|exact HP2id]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
  Qed.

  (** A step of p2 that changes only its interface. *)
  Lemma ext_comp2 c Ψ2' p2' :
    mat_cost_P n c (Pm κ cm) X2 W1 (Ψ2' ∪ ΨD) TUnit p2' → mconn cm Ψ1 ΨC q1.1 Ψ2' ΨD p2'.1 →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2') T (pconn q1 p2' K).
  Proof.
    intros [A0 A1] Hc'. assert (cnt cm (λ _, mwf (Ψ2' ∪ ΨD))) as Hw2 by apply (mconn_mwf _ _ _ _ _ _ _ Hc'). split.
    - intros Hz. pose proof (G2 p2' _ id Ψ1 ΨC Ψ2' ΨD id ∅ (A0 Hz) (fuse_ok_id _ _) (mfz_id _ _ Hw2)) as HG.
      rewrite !msdrop_empty, !mren_id_map, !pfuse_empty, !pmap_id in HG.
      apply HG; [done|apply fuse_ok_id|apply mfz_id, (proj1 Hw)|done|done].
    - intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1 ΨC Ψ2' ΨD); [|by apply A1|done].
      eapply Pm_down; [|exact HP1id]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
  Qed.

  Local Lemma iface1 o en : (Ψ1 ∪ ΨC) !! o = Some en → ech o ∉ K → Ψ1 !! o = Some en ∧ o ∈ dom Σ1.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]].
    - split; [done|]. rewrite dom_mproj. by eapply elem_of_dom_2.
    - exfalso. apply Hn. apply elem_of_chans_of. rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma iface2 o en : (Ψ2 ∪ ΨD) !! o = Some en → ech o ∉ K → Ψ2 !! o = Some en ∧ o ∈ dom Σ2.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]].
    - split; [done|]. rewrite dom_mproj. by eapply elem_of_dom_2.
    - exfalso. apply Hn. rewrite <-(cut_dual_chans ΣC ΣD) by (by destruct Hc). apply elem_of_chans_of.
      rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma lk12 o en : Ψ1 !! o = Some en → (Ψ1 ∪ Ψ2) !! o = Some en.
  Proof. apply lookup_union_Some_l. Qed.
  Local Lemma lk21 o en : o ∈ dom Σ2 → Ψ2 !! o = Some en → (Ψ1 ∪ Ψ2) !! o = Some en.
  Proof.
    intros D H. apply lookup_union_Some_raw. right. split; [|done]. apply not_elem_of_dom. intros D1.
    destruct (cls_2 _ _ _ _ _ _ o Hc D) as (_ & ? & _). by rewrite dom_mproj in *.
  Qed.

  Local Lemma nC1 o : o ∈ dom Σ1 → o ∉ dom ΨC ∧ o ∉ dom Ψ2.
  Proof. intros D. destruct (cls_1 _ _ _ _ _ _ Hc o D) as (A & B & _). by rewrite !dom_mproj in A, B. Qed.
  Local Lemma nD2 o : o ∈ dom Σ2 → o ∉ dom ΨD ∧ o ∉ dom Ψ1.
  Proof. intros D. destruct (cls_2 _ _ _ _ _ _ o Hc D) as (A & B & _). by rewrite !dom_mproj in A, B. Qed.

  Local Lemma del1 o : o ∈ dom Σ1 → delete o (Ψ1 ∪ ΨC) = delete o Ψ1 ∪ ΨC ∧ delete o (Ψ1 ∪ Ψ2) = delete o Ψ1 ∪ Ψ2.
  Proof.
    intros D. destruct (nC1 o D) as [N1 N2]. rewrite !delete_union.
    rewrite (delete_id ΨC o), (delete_id Ψ2 o); [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
  Qed.
  Local Lemma del2 o : o ∈ dom Σ2 → delete o (Ψ2 ∪ ΨD) = delete o Ψ2 ∪ ΨD ∧ delete o (Ψ1 ∪ Ψ2) = Ψ1 ∪ delete o Ψ2.
  Proof.
    intros D. destruct (nD2 o D) as [N1 N2]. rewrite !delete_union.
    rewrite (delete_id ΨD o), (delete_id Ψ1 o); [done|by apply not_elem_of_dom|by apply not_elem_of_dom].
  Qed.
  Local Lemma ins1 o v : <[o := v]> (Ψ1 ∪ ΨC) = <[o := v]> Ψ1 ∪ ΨC ∧ <[o := v]> (Ψ1 ∪ Ψ2) = <[o := v]> Ψ1 ∪ Ψ2.
  Proof. by rewrite !insert_union_l. Qed.
  Local Lemma ins2 o v : o ∈ dom Σ2 → <[o := v]> (Ψ2 ∪ ΨD) = <[o := v]> Ψ2 ∪ ΨD ∧ <[o := v]> (Ψ1 ∪ Ψ2) = Ψ1 ∪ <[o := v]> Ψ2.
  Proof.
    intros D. destruct (nD2 o D) as [_ N1]. rewrite insert_union_l. split; [done|].
    apply insert_union_r. by apply not_elem_of_dom.
  Qed.

  Local Lemma mconn_del1 o C1' : mconn cm Ψ1 ΨC q1.1 Ψ2 ΨD q2.1 → C1' = q1.1 →
    mconn cm (delete o Ψ1) ΨC C1' Ψ2 ΨD q2.1.
  Proof.
    intros [Hc0 Hm0] ->. split; [rewrite mproj_delete; by apply conn_del_iface1|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D & E).
    split_and!; [done|by apply mwf_delete|done..].
  Qed.
  Local Lemma mconn_del2 o C2' : mconn cm Ψ1 ΨC q1.1 Ψ2 ΨD q2.1 → C2' = q2.1 →
    mconn cm Ψ1 ΨC q1.1 (delete o Ψ2) ΨD C2'.
  Proof.
    intros [Hc0 Hm0] ->. split; [rewrite mproj_delete; by apply conn_del_iface2|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D & E).
    split_and!; [done|done|done|by apply mwf_delete|done].
  Qed.
  Local Lemma mconn_ins1 o sx m C1' : o ∈ dom Σ1 → C1' = q1.1 →
    mconn cm (<[o := (sx, (m, m))]> Ψ1) ΨC C1' Ψ2 ΨD q2.1.
  Proof.
    intros D ->. destruct Hm as [Hc0 Hm0]. split; [rewrite mproj_insert; by apply conn_retype1|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D' & E).
    split_and!; [done|apply mwf_insert; [done|apply fle_refl]|done..].
  Qed.
  Local Lemma mconn_ins2 o sx m C2' : o ∈ dom Σ2 → C2' = q2.1 →
    mconn cm Ψ1 ΨC q1.1 (<[o := (sx, (m, m))]> Ψ2) ΨD C2'.
  Proof.
    intros D ->. destruct Hm as [Hc0 Hm0]. split; [rewrite mproj_insert; by apply conn_retype2|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D' & E).
    split_and!; [done|done|done|apply mwf_insert; [done|apply fle_refl]|done].
  Qed.

  Local Lemma soup1 M1 M2 i e e' : M1 ##ₘ M2 → M1 !! i = Some e →
    soup (<[i := e']> (M1 ∪ M2)) = soup (<[i := e']> M1) ⊎ soup M2.
  Proof.
    intros Hd Hi. assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_l, soup_union; [done|]. apply map_disjoint_insert_l. by split.
  Qed.
  Local Lemma soup2 M1 M2 i e e' : M1 ##ₘ M2 → M2 !! i = Some e →
    soup (<[i := e']> (M1 ∪ M2)) = soup M1 ⊎ soup (<[i := e']> M2).
  Proof.
    intros Hd Hi. assert (M1 !! i = None) as Hi1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_r by done. rewrite soup_union; [done|]. apply map_disjoint_insert_r. by split.
  Qed.

  (** The external step of the composite as a step of a component. *)
  Local Lemma ext_split q i σ q' : erase q = pc → istep q (EvOffer i σ) q' →
    ∃ M1 M2 e e', M1 ##ₘ M2 ∧ soup M1 = q1.2 ∧ soup M2 = q2.2 ∧ tstep e (LSess σ) e' ∧
      subjs σ ## q1.1 ∪ q2.1 ∪ K ∧
      ((M1 !! i = Some e ∧ istep (q1.1, M1) (EvOffer i σ) (q1.1 ∖ sentc σ, <[i := e']> M1) ∧
         erase q' = ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, soup (<[i := e']> M1) ⊎ q2.2)) ∨
       (M2 !! i = Some e ∧ istep (q2.1, M2) (EvOffer i σ) (q2.1 ∖ sentc σ, <[i := e']> M2) ∧
         erase q' = ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, q1.2 ⊎ soup (<[i := e']> M2)))).
  Proof.
    intros Hq Hst. destruct (pconn_lift _ _ _ _ Hq) as (M1 & M2 & -> & Hd & HM1 & HM2).
    inversion Hst; subst. exists M1, M2, e, e'. split_and!; try done.
    match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ _ _ H) as [Hi|Hi] end; [left|right]; split_and!; try done.
    - eapply p_act_session; [exact Hi|done|cc_set_solver].
    - unfold erase. simpl. by rewrite soup1 with (e := e), HM2.
    - eapply p_act_session; [exact Hi|done|cc_set_solver].
    - unfold erase. simpl. by rewrite soup2 with (e := e), HM1.
  Qed.
  Local Lemma pc1 M1 i e' σ : sentc σ = ∅ →
    ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, soup (<[i := e']> M1) ⊎ q2.2) = pconn (erase (q1.1 ∖ sentc σ, <[i := e']> M1)) q2 K.
  Proof. intros E. unfold pconn, erase. simpl. rewrite E, !difference_empty_L. done. Qed.
  Local Lemma pc2 M2 i e' σ : sentc σ = ∅ →
    ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, q1.2 ⊎ soup (<[i := e']> M2)) = pconn q1 (erase (q2.1 ∖ sentc σ, <[i := e']> M2)) K.
  Proof. intros E. unfold pconn, erase. simpl. rewrite E, !difference_empty_L. done. Qed.

  (** Q-Close of the composite. *)
  Lemma ext_close q i o q' : erase q = pc → istep q (EvOffer i (SClose o)) q' →
    mq_close κ n (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T o (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      simpl in Hsub; assert (ech o ∉ K) as HnK by (clear -Hsub; cc_set_solver); rewrite Eq.
    - destruct H1 as (_ & _ & (_ & _ & _ & C1 & _)). destruct (C1 _ _ _ _ (Hq1e M1 HM1) Hs) as (S0 & x & fm & Lo & Uo & A).
      destruct (iface1 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm. split_and!; [by apply lk12|done|].
      destruct (del1 o D) as [E1 E2]. rewrite E1 in A. rewrite E2, pc1 by done.
      apply ext_comp1; [exact A|]. apply mconn_del1; [done|]. simpl. by rewrite difference_empty_L.
    - destruct H2 as (_ & _ & (_ & _ & _ & C2 & _)). destruct (C2 _ _ _ _ (Hq2e M2 HM2) Hs) as (S0 & x & fm & Lo & Uo & A).
      destruct (iface2 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm. split_and!; [by apply lk21|done|].
      destruct (del2 o D) as [E1 E2]. rewrite E1 in A. rewrite E2, pc2 by done.
      apply ext_comp2; [exact A|]. apply mconn_del2; [done|]. simpl. by rewrite difference_empty_L.
  Qed.

  (** Q-Select of the composite. *)
  Lemma ext_select q i o b q' : erase q = pc → istep q (EvOffer i (SSel o b)) q' →
    mq_select κ n (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T o b (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      simpl in Hsub; assert (ech o ∉ K) as HnK by (clear -Hsub; cc_set_solver); rewrite Eq.
    - destruct H1 as (_ & _ & (_ & _ & _ & _ & C1 & _)). destruct (C1 _ _ _ _ _ (Hq1e M1 HM1) Hs) as (S0 & x & fm & S1 & S2 & Lo & Uo & A).
      destruct (iface1 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm, S1, S2. split_and!; [by apply lk12|done|].
      destruct (ins1 o ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))) as [E1 E2]. rewrite E1 in A. rewrite E2, pc1 by done.
      apply ext_comp1; [exact A|]. apply mconn_ins1; [done|]. simpl. by rewrite difference_empty_L.
    - destruct H2 as (_ & _ & (_ & _ & _ & _ & C2 & _)). destruct (C2 _ _ _ _ _ (Hq2e M2 HM2) Hs) as (S0 & x & fm & S1 & S2 & Lo & Uo & A).
      destruct (iface2 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm, S1, S2. split_and!; [by apply lk21|done|].
      destruct (ins2 o ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) D) as [E1 E2]. rewrite E1 in A. rewrite E2, pc2 by done.
      apply ext_comp2; [exact A|]. apply mconn_ins2; [done|]. simpl. by rewrite difference_empty_L.
  Qed.

  (** Q-Branch of the composite. *)
  Lemma ext_branch q i o b q' : erase q = pc → istep q (EvOffer i (SBra o b)) q' →
    mq_branch κ n (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T o b (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      simpl in Hsub; assert (ech o ∉ K) as HnK by (clear -Hsub; cc_set_solver); rewrite Eq.
    - destruct H1 as (_ & _ & (_ & _ & _ & _ & _ & C1 & _)). destruct (C1 _ _ _ _ _ (Hq1e M1 HM1) Hs) as (S0 & x & fm & S1 & S2 & Lo & Uo & A).
      destruct (iface1 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm, S1, S2. split_and!; [by apply lk12|done|].
      destruct (ins1 o ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))) as [E1 E2]. rewrite E1 in A. rewrite E2, pc1 by done.
      apply ext_comp1; [exact A|]. apply mconn_ins1; [done|]. simpl. by rewrite difference_empty_L.
    - destruct H2 as (_ & _ & (_ & _ & _ & _ & _ & C2 & _)). destruct (C2 _ _ _ _ _ (Hq2e M2 HM2) Hs) as (S0 & x & fm & S1 & S2 & Lo & Uo & A).
      destruct (iface2 _ _ Lo HnK) as [Lo' D]. exists S0, x, fm, S1, S2. split_and!; [by apply lk21|done|].
      destruct (ins2 o ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2)) D) as [E1 E2]. rewrite E1 in A. rewrite E2, pc2 by done.
      apply ext_comp2; [exact A|]. apply mconn_ins2; [done|]. simpl. by rewrite difference_empty_L.
  Qed.

  (** Q-Link of the composite. *)
  Lemma ext_link q i os q' : erase q = pc → istep q (EvOffer i (SLink os)) q' →
    mq_link κ cm n (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T os (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      cbn [subjs] in Hsub; rewrite Eq.
    - destruct H1 as (_ & _ & (_ & _ & _ & _ & _ & _ & C1)).
      destruct (C1 _ _ _ _ (Hq1e M1 HM1) Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & Ne & L1 & L2 & Hs12 & Hl & A).
      rewrite set_map_union_L, !set_map_singleton_L in Hsub.
      assert (ech o1 ∉ K ∧ ech o2 ∉ K) as [N1 N2] by (clear -Hsub; split; intros Hk; [apply (Hsub (ech o1))|apply (Hsub (ech o2))]; cc_set_solver).
      destruct (iface1 _ _ L1 N1) as [L1' D1]. destruct (iface1 _ _ L2 N2) as [L2' D2].
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done|done|by apply lk12|by apply lk12|done| |].
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hl) as [Hl1 Hl2].
        assert (∀ o, o ∈ ({[o1]} ∪ {[o2]} : gset cend) → (Ψ1 ∪ ΨC) !! o = (Ψ1 ∪ Ψ2) !! o) as He'.
        { intros o0 Ho0. apply elem_of_union in Ho0 as [->%elem_of_singleton| ->%elem_of_singleton];
            [rewrite L1, (lk12 _ _ L1')|rewrite L2, (lk12 _ _ L2')]; done. }
        split; [by eapply lok_eqon|by eapply plink_eqon].
      + destruct (nC1 o1 D1) as [Co1 _]. destruct (nC1 o2 D2) as [Co2 _].
        destruct (nC1 o1 D1) as [_ Co1']. destruct (nC1 o2 D2) as [_ Co2'].
        assert (delete o1 (delete o2 (Ψ1 ∪ ΨC)) = delete o1 (delete o2 Ψ1) ∪ ΨC) as E1.
        { rewrite !delete_union, (delete_id ΨC o2), (delete_id ΨC o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom]. }
        assert (delete o1 (delete o2 (Ψ1 ∪ Ψ2)) = delete o1 (delete o2 Ψ1) ∪ Ψ2) as E2.
        { rewrite !delete_union, (delete_id Ψ2 o2), (delete_id Ψ2 o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom]. }
        rewrite E1 in A. rewrite E2, pc1 by done.
        apply ext_comp1; [exact A|]. simpl. rewrite difference_empty_L.
        destruct Hm as [Hc0 Hm0]. split; [rewrite !mproj_delete; by apply conn_del_iface1, conn_del_iface1|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A' & B & C & D' & E).
        split_and!; [done|by apply mwf_delete, mwf_delete|done..].
    - destruct H2 as (_ & _ & (_ & _ & _ & _ & _ & _ & C2)).
      destruct (C2 _ _ _ _ (Hq2e M2 HM2) Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & Ne & L1 & L2 & Hs12 & Hl & A).
      rewrite set_map_union_L, !set_map_singleton_L in Hsub.
      assert (ech o1 ∉ K ∧ ech o2 ∉ K) as [N1 N2] by (clear -Hsub; split; intros Hk; [apply (Hsub (ech o1))|apply (Hsub (ech o2))]; cc_set_solver).
      destruct (iface2 _ _ L1 N1) as [L1' D1]. destruct (iface2 _ _ L2 N2) as [L2' D2].
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done|done|by apply lk21|by apply lk21|done| |].
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hl) as [Hl1 Hl2].
        assert (∀ o, o ∈ ({[o1]} ∪ {[o2]} : gset cend) → (Ψ2 ∪ ΨD) !! o = (Ψ1 ∪ Ψ2) !! o) as He'.
        { intros o0 Ho0. apply elem_of_union in Ho0 as [->%elem_of_singleton| ->%elem_of_singleton];
            [rewrite L1, (lk21 _ _ D1 L1')|rewrite L2, (lk21 _ _ D2 L2')]; done. }
        split; [by eapply lok_eqon|by eapply plink_eqon].
      + destruct (nD2 o1 D1) as [Co1 Co1']. destruct (nD2 o2 D2) as [Co2 Co2'].
        assert (delete o1 (delete o2 (Ψ2 ∪ ΨD)) = delete o1 (delete o2 Ψ2) ∪ ΨD) as E1.
        { rewrite !delete_union, (delete_id ΨD o2), (delete_id ΨD o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom]. }
        assert (delete o1 (delete o2 (Ψ1 ∪ Ψ2)) = Ψ1 ∪ delete o1 (delete o2 Ψ2)) as E2.
        { rewrite !delete_union, (delete_id Ψ1 o2), (delete_id Ψ1 o1); [done|by apply not_elem_of_dom|by apply not_elem_of_dom]. }
        rewrite E1 in A. rewrite E2, pc2 by done.
        apply ext_comp2; [exact A|]. simpl. rewrite difference_empty_L.
        destruct Hm as [Hc0 Hm0]. split; [rewrite !mproj_delete; by apply conn_del_iface2, conn_del_iface2|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A' & B & C & D' & E).
        split_and!; [done|done|done|by apply mwf_delete, mwf_delete|done].
  Qed.
End ext.
