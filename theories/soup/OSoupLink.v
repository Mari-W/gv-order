(** * The soup along a link, over an interface (P_LF v2, stage 3)

    P-Act-Link of soup/SoupLink.v at an interface Σ free of dual pairs and
    disjoint from the restricted channels. The end o1 is restricted. The
    end o2 is restricted or an end of Σ. In the second case the link is
    mixed: the holder of o1‾ now holds the interface end o2, at the
    protocol and point of o1‾, and Σ takes that entry at o2. *)

From stdpp Require Import relations.
From GV Require Export soup.OSoupSync soup.SoupLink.

(** ** Links of maps, the clauses on restricted channels *)

Lemma ech_inj_dual' o o' : ech o = ech o' → o = o' ∨ o = edual o'.
Proof. destruct o, o'; simpl; intros ->; auto. Qed.

Lemma csub_e1 o1 o2 : csub o1 o2 (edual o1) = o2.
Proof. unfold csub. by rewrite decide_True. Qed.

Lemma link_pair_C {Y : Type} (R : Y → Y → Prop) (m : gmap cend Y) (C : gset chan) o1 o2 :
  o1 ≠ o2 → o2 ≠ edual o1 →
  (∀ v v', R v v' → R v' v) →
  (∀ a v v', ech a ∈ C → m !! a = Some v → m !! edual a = Some v' → R v v') →
  (∀ r1 r2, m !! edual o1 = Some r1 → m !! edual o2 = Some r2 → R r1 r2) →
  ∀ o' v v', ech o' ∈ C ∖ {[ech o1]} → kmapr (csub o1 o2) (kdel2 o1 o2 m) !! o' = Some v →
    kmapr (csub o1 o2) (kdel2 o1 o2 m) !! edual o' = Some v' → R v v'.
Proof.
  intros H12 Hns Hsym Hold Hlink o' v v' Hc H1 H2.
  apply kmapr_lookup_inv in H1 as (a & -> & Ha). apply kmapr_lookup_inv in H2 as (b & Hb & Hb').
  apply lookup_kdel2 in Ha as (Ha1 & Ha2 & Ha). apply lookup_kdel2 in Hb' as (Hb1 & Hb2 & Hb').
  destruct (decide (a = edual o1)) as [->|Ha3].
  { rewrite csub_e1 in Hb.
    assert (b = edual o2) as ->.
    { destruct (decide (b = edual o1)) as [->|Hb3].
      - rewrite csub_e1 in Hb. exfalso. by apply (edual_ne o2).
      - by rewrite (csub_eq_off o1 o2 b Hb3 Hb1) in Hb. }
    by apply Hlink. }
  destruct (decide (a = edual o2)) as [->|Ha4].
  { rewrite (csub_eq_off o1 o2 (edual o2) Ha3 Ha1) in Hb.
    rewrite edual_edual in Hb. symmetry in Hb.
    pose proof (csub_eq_o2 o1 o2 b Hb1 Hb2 Hb) as ->. apply Hsym. by apply Hlink. }
  rewrite (csub_eq_off o1 o2 a Ha3 Ha1) in Hb, Hc.
  assert (b = edual a) as ->.
  { destruct (decide (b = edual o1)) as [->|Hb3].
    - rewrite csub_e1 in Hb. exfalso. apply Ha4. by rewrite <-Hb, edual_edual.
    - rewrite (csub_eq_off o1 o2 b Hb3 Hb1) in Hb. done. }
  apply elem_of_difference in Hc as [Hc _]. exact (Hold a v v' Hc Ha Hb').
Qed.

Section olink.
  Context (N : nat) (η : iann) (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).
  Context (HpΣ : pfree Σ) (HΣC : chans_of Σ ## C).
  (** The annotations bound no tickets, so a mixed link may bring any end
      to the interface. With tickets and bounds this is the top of
      [tbelow], tickets ∞ and bound 0. *)
  Context (Hηtop : ∀ o t, tbelow t (η o).2).

  Local Lemma owner_of'' t o v : kres K t A !! o = Some v → ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof. intros H. apply lookup_kres in H as [_ H]. done. Qed.

  Local Lemma inA'' t o v : kres K t A !! o = Some v → A !! o = Some v.
  Proof. intros H. apply lookup_kres in H as [H _]. done. Qed.

  Local Lemma notΣ' o : ech o ∈ C → o ∉ dom Σ.
  Proof. intros Hc Ho. apply (HΣC (ech o)); [by apply elem_of_chans_of'|done]. Qed.

  (** The linker's obligations, in the order of the event. *)
  Lemma olink_obl i e o1 o2 e' :
    Mq !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' →
    o1 ≠ o2 ∧
    (∃ h, K !! o1 = Some h ∧ h.(h_th) = i) ∧ (∃ h, K !! o2 = Some h ∧ h.(h_th) = i) ∧
    (∃ Sa Sb xa, A !! o1 = Some (Sa, xa) ∧ A !! o2 = Some (Sb, pt_dual xa) ∧ sdual Sa Sb ∧ ssub Sa (dual Sb)) ∧
    Em live (Some (Some N)) lv W (kdel2 o1 o2 (kenv A K i)) (U i) ∅ None e' ∧
    lok (ctrs K i) ({[o1]} ∪ {[o2]}).
  Proof.
    intros He Hst. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE.
    cbn [MEobl] in HE. unfold mo_link in HE.
    destruct HE as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hp12 & Hp1 & Hp2 & Hsd & [Hpl Htk] & HE').
    rewrite (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs) in Htk.
    apply lookup_kenv in Hp1 as [Hp1 _]. apply lookup_kenv in Hp2 as [Hp2 _].
    destruct Hpl as (q1 & q2 & P1 & P2 & Hqs & Hq12 & Hq1 & Hq2 & Hqd).
    rewrite mpen_proj, (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs) in Hq1, Hq2.
    rewrite lookup_fmap in Hq1, Hq2.
    destruct (owner_of'' _ _ _ Hp1) as (h1 & Kh1 & Eh1). destruct (owner_of'' _ _ _ Hp2) as (h2 & Kh2 & Eh2).
    pose proof (inA'' _ _ _ Hp1) as HA1. pose proof (inA'' _ _ _ Hp2) as HA2.
    assert (Hdel : kdel2 p1 p2 (kenv A K i) = kdel2 o1 o2 (kenv A K i)).
    { destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[-> ->]|[-> ->]]; [done|apply kdel2_comm]. }
    unfold kdel2 in Hdel. rewrite Hdel in HE'.
    assert (HP : ssub S1 (dual S2)).
    { destruct (pair_set_eq _ _ _ _ Hqs Hq12) as [[Eq1 Eq2]|[Eq1 Eq2]];
        destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[Ep1 Ep2]|[Ep1 Ep2]]; subst; simplify_eq.
      - rewrite Hp1 in Hq1. rewrite Hp2 in Hq2. simpl in Hq1, Hq2. simplify_eq. done.
      - rewrite Hp1 in Hq2. rewrite Hp2 in Hq1. simpl in Hq1, Hq2. simplify_eq. by apply plink_sym.
      - rewrite Hp2 in Hq1. rewrite Hp1 in Hq2. simpl in Hq1, Hq2. simplify_eq. by apply plink_sym.
      - rewrite Hp1 in Hq1. rewrite Hp2 in Hq2. simpl in Hq1, Hq2. simplify_eq. done. }
    destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[-> ->]|[-> ->]];
      (split; [done|]); (split; [eauto|]); (split; [eauto|]); split_and!.
    - exists S1, S2, x. done.
    - eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
    - done.
    - exists S2, S1, (pt_dual x). split_and!; [done|by rewrite pt_dual_dual|by apply sdual_sym|by apply plink_sym].
    - eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
    - done.
  Qed.

  (** The interface after a link: unchanged, or at o2 the entry of o1‾ when
      o2 is an end of Σ. *)
  Definition lsig (o1 o2 : cend) : senv :=
    match A !! edual o1 with
    | Some v => if decide (o2 ∈ dom Σ) then <[o2 := v]> Σ else Σ
    | None => Σ
    end.

  (** P-Act-Link. *)
  Lemma ostep_link tc i e o1 o2 e' :
    Mq !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ C →
    ∃ A', soup_invk N η lv W (lsig o1 o2) T
      (lf_next tc (LFState (C, Mq) K Ws) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))
        (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> Mq))) A' U.
  Proof.
    intros He Hst Hc1.
    destruct (olink_obl i e o1 o2 e' He Hst) as (H12 & Ho1 & Ho2 & (Sa & Sb & xa & HA1 & HA2 & Hsab & Hpab) &
      HE & Hlok).
    exists (kmapr (csub o1 o2) (kdel2 o1 o2 A)).
    unfold lf_next. cbn [own_next s_K s_q].
    change (delete o1 (delete o2 K)) with (kdel2 o1 o2 K).
    pose proof (kinj_csub o1 o2 K) as HkK.
    pose proof (os_domA _ _ _ _ _ _ _ _ _ Hs) as HdA. cbn [s_K] in HdA.
    assert (HdA0 : dom (kdel2 o1 o2 A) ⊆ dom (kdel2 o1 o2 K)) by (by rewrite (dom_kdel2_eq A K)).
    assert (HdA' : dom (kmapr (csub o1 o2) (kdel2 o1 o2 A)) = dom (kmapr (csub o1 o2) (kdel2 o1 o2 K))).
    { rewrite !dom_kmapr by apply kinj_csub. f_equal. by apply dom_kdel2_eq. }
    destruct Ho1 as (h1 & Kh1 & Eh1). destruct Ho2 as (h2 & Kh2 & Eh2).
    assert (Hown : ∀ t, t ≠ i → (¬ ∃ h, K !! o1 = Some h ∧ h.(h_th) = t) ∧ (¬ ∃ h, K !! o2 = Some h ∧ h.(h_th) = t)).
    { intros t Hti. split; intros (h & Hh & Ht); simplify_eq; congruence. }
    assert (HK1 : o1 ∈ dom K) by (by eapply elem_of_dom_2).
    assert (HK2 : o2 ∈ dom K) by (by eapply elem_of_dom_2).
    assert (HK1' : edual o1 ∈ dom K) by (by apply (os_pair _ _ _ _ _ _ _ _ _ Hs)).
    (* o2 is restricted or an interface end, never both *)
    assert (Ho2c : ech o2 ∈ C ∨ o2 ∈ dom Σ) by exact (os_closed _ _ _ _ _ _ _ _ _ Hs o2 HK2).
    assert (Hno1 : o1 ∉ dom Σ) by (by apply notΣ').
    assert (Hno1' : edual o1 ∉ dom Σ) by (apply notΣ'; by rewrite ech_edual).
    assert (HA1' : ∃ v, A !! edual o1 = Some v) by (apply elem_of_dom; by rewrite HdA).
    destruct HA1' as [v1 HA1'].
    assert (Hren : ∀ t, kenv (kmapr (csub o1 o2) (kdel2 o1 o2 A)) (kmapr (csub o1 o2) (kdel2 o1 o2 K)) t =
                        mren (csub o1 o2) (kdel2 o1 o2 (kenv A K t))).
    assert (∀ Ψ : menv, mproj (kdel2 o1 o2 Ψ) = kdel2 o1 o2 (mproj Ψ)) as Pk
      by (intros; unfold kdel2; by rewrite !mproj_delete).
    assert (∀ Ψ : menv, mctr (kdel2 o1 o2 Ψ) = kdel2 o1 o2 (mctr Ψ)) as Ck
      by (intros; unfold kdel2; by rewrite !mctr_delete).
    { intros t. apply kenv_of; [exact HdA'| |].
      - rewrite mproj_mren by apply kinj_csub. rewrite Pk.
        rewrite (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs), (kres_kmapr _ _ t), kres_kdel2 by done.
        by rewrite kren_kmapr.
      - rewrite mctr_mren by apply kinj_csub. rewrite Ck.
        rewrite (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs), ctrs_kmapr, ctrs_kdel2 by done. done. }
    (* the lookups of the renamed maps *)
    assert (HLk : ∀ {Y} (m : gmap cend Y) a v, a ≠ o1 → a ≠ o2 → a ≠ edual o1 → m !! a = Some v →
              kmapr (csub o1 o2) (kdel2 o1 o2 m) !! a = Some v).
    { intros Y m a v Ha1 Ha2 Ha3 Ha. rewrite <-(csub_eq_off o1 o2 a Ha3 Ha1) at 1.
      apply kmapr_lookup; [apply kinj_csub|]. apply lookup_kdel2. done. }
    assert (Hdom' : ∀ o', o' ∈ dom (kmapr (csub o1 o2) (kdel2 o1 o2 K)) →
              ∃ a, o' = csub o1 o2 a ∧ a ≠ o1 ∧ a ≠ o2 ∧ a ∈ dom K).
    { intros o' Ho'. rewrite dom_kmapr in Ho' by apply kinj_csub.
      apply elem_of_map in Ho' as (a & -> & Ha). apply elem_of_dom_kdel2 in Ha as (Ha1 & Ha2 & Ha). eauto. }
    assert (Hech : ∀ a, a ≠ o1 → a ≠ edual o1 → ech a ≠ ech o1).
    { intros a Ha1 Ha3 He'. destruct (ech_inj_dual' a o1 He') as [|Hx]; done. }
    assert (Hsig_sub : ∀ o0, o0 ∈ dom Σ → o0 ∈ dom (lsig o1 o2)).
    { intros o0 H0. unfold lsig. rewrite HA1'. case_decide; [rewrite dom_insert_L; set_solver|done]. }
    apply (osoup_build N η Σ n lv W T C Mq K Ws A U Hs (lsig o1 o2)).
    - intros t e1 He1. apply lookup_fmap_Some in He1 as (e0 & <- & He0). rewrite Hren.
      apply lookup_insert_Some in He0 as [[<- <-]|[Hti He0]].
      + split; [|exact (o_ty _ _ _ _ _ _ _ _ _ _ _ _ Hs i e He)].
        apply Em_rename; [apply kinj_csub|exact HE].
      + destruct (Hown t (not_eq_sym Hti)) as [Hn1 Hn2].
        pose proof (o_other _ _ _ _ _ Hlv _ _ _ _ _ _ _ _ Hs t e0 He0) as H1.
        rewrite <-(kdel2_kenv_notown A K t o1 o2 Hn1 Hn2) in H1.
        split; [|exact (o_ty _ _ _ _ _ _ _ _ _ _ _ _ Hs t e0 He0)].
        apply Em_rename; [apply kinj_csub|exact H1].
    - rewrite !fmap_kmapr by apply kinj_csub. f_equal. unfold kdel2. rewrite !fmap_delete. f_equal. f_equal.
      apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o' h Ho'. apply kmapr_lookup_inv in Ho' as (a & -> & Ha). apply lookup_kdel2 in Ha as (_ & _ & Ha).
      pose proof (o_threads _ _ _ _ _ _ _ _ _ _ _ _ Hs a h Ha) as Ht.
      rewrite lookup_fmap, fmap_is_Some, lookup_insert_is_Some'.
      destruct (decide (i = h.(h_th))); [by left|by right].
    - intros o' Ho'. destruct (Hdom' o' Ho') as (a & -> & Ha1 & Ha2 & Ha).
      destruct (decide (a = edual o1)) as [->|Ha3].
      + rewrite csub_e1. destruct Ho2c as [Hc2|Hs2].
        * left. apply elem_of_difference. split; [done|]. rewrite elem_of_singleton.
          intros He'. destruct (ech_inj_dual' o2 o1 He') as [|Hx]; [done|]. apply Ha2. by rewrite Hx.
        * right. by apply Hsig_sub.
      + rewrite (csub_eq_off o1 o2 a Ha3 Ha1).
        destruct (os_closed _ _ _ _ _ _ _ _ _ Hs a Ha) as [Hc|Hc]; [left|right; by apply Hsig_sub].
        apply elem_of_difference. split; [done|]. rewrite elem_of_singleton. by apply Hech.
    - intros o' Ho' Hc'. destruct (Hdom' o' Ho') as (a & -> & Ha1 & Ha2 & Ha).
      apply elem_of_difference in Hc' as [Hc' Hn'']. rewrite elem_of_singleton in Hn''.
      rewrite dom_kmapr by apply kinj_csub. apply elem_of_map.
      destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite csub_self in Hc' |- *. exists (edual a). rewrite csub_self. split; [done|].
        apply elem_of_dom_kdel2. split_and!.
        * intros Hx. apply Ha2. by rewrite <-Hx, edual_edual.
        * intros Hx. apply Ha1. by apply edual_inj.
        * exact (os_pair _ _ _ _ _ _ _ _ _ Hs a Ha Hc').
      + destruct (decide (a = edual o1)) as [->|Ha3].
        * rewrite csub_e1 in Hc' |- *. exists (edual o2).
          assert (edual o2 ≠ o1) as Hd2 by (intros Hx; apply Hns; by rewrite <-Hx, edual_edual).
          assert (edual o2 ≠ edual o1) as Hd2' by (intros Hx; apply H12; by apply edual_inj).
          rewrite (csub_eq_off o1 o2 (edual o2) Hd2' Hd2). split; [done|].
          apply elem_of_dom_kdel2. split_and!; [done|apply edual_ne|].
          by apply (os_pair _ _ _ _ _ _ _ _ _ Hs o2 HK2).
        * rewrite (csub_eq_off o1 o2 a Ha3 Ha1) in Hc' |- *.
          destruct (decide (a = edual o2)) as [->|Ha4].
          { exists (edual o1). rewrite csub_e1, edual_edual. split; [done|].
            apply elem_of_dom_kdel2. split_and!; [apply edual_ne|intros Hx; apply Hns; by rewrite Hx|done]. }
          exists (edual a). rewrite csub_eq_off.
          -- split; [done|]. apply elem_of_dom_kdel2. split_and!.
             ++ intros Hx. apply Ha3. by rewrite <-Hx, edual_edual.
             ++ intros Hx. apply Ha4. by rewrite <-Hx, edual_edual.
             ++ exact (os_pair _ _ _ _ _ _ _ _ _ Hs a Ha Hc').
          -- intros Hx. apply Ha1. by apply edual_inj.
          -- intros Hx. apply Ha3. by rewrite <-Hx, edual_edual.
    - intros o' S1 x1 S2 x2 H3 H4 Hc'. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        apply elem_of_difference in Hc' as [Hc' _].
        exact (os_sdual _ _ _ _ _ _ _ _ _ Hs o' S1 x1 S2 x2 H3 H4 Hc').
      + refine (link_pair_C (λ v v' : sty * point, v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) A C o1 o2 H12 Hns
          _ _ _ o' (S1, x1) (S2, x2) Hc' H3 H4).
        * intros [S5 x5] [S6 x6] [Hx Hd]. simpl in *. split; [by rewrite Hx, pt_dual_dual|by apply sdual_sym].
        * intros a [S5 x5] [S6 x6] Hca H5 H6. exact (os_sdual _ _ _ _ _ _ _ _ _ Hs a S5 x5 S6 x6 H5 H6 Hca).
        * intros [R1 y1] [R2 y2] H5 H6. simpl.
          assert (ech o2 ∈ C) as Hc2.
          { destruct Ho2c as [|Hs2]; [done|]. exfalso. apply (HpΣ o2 Hs2).
            destruct (os_closed _ _ _ _ _ _ _ _ _ Hs (edual o2) ltac:(cbn [s_K]; rewrite <-HdA; by eapply elem_of_dom_2))
              as [Hx|Hx]; [|done]. rewrite ech_edual in Hx. exfalso. by apply (notΣ' o2). }
          destruct (os_sdual _ _ _ _ _ _ _ _ _ Hs o1 Sa xa R1 y1 HA1 H5 Hc1) as [-> Hd1].
          destruct (os_sdual _ _ _ _ _ _ _ _ _ Hs o2 Sb (pt_dual xa) R2 y2 HA2 H6 Hc2) as [-> Hd2].
          split; [done|]. exact (sdual_link Sa Sb R1 R2 Hsab Hd1 Hd2).
    - intros o' Q1 z1 Q2 z2 H3 H4 Hc'. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        apply elem_of_difference in Hc' as [Hc' _].
        exact (os_pdual _ _ _ _ _ _ _ _ _ Hs o' Q1 z1 Q2 z2 H3 H4 Hc').
      + refine (link_pair_C (λ v v' : sty * point, ssub (dual v.1) v'.1) A C o1 o2 H12 Hns _ _ _ o' (Q1, z1) (Q2, z2) Hc' H3 H4).
        * intros [P y] [P' y'] HP. by apply pdual_sym.
        * intros a [P y] [P' y'] Hca H5 H6. exact (os_pdual _ _ _ _ _ _ _ _ _ Hs a P y P' y' H5 H6 Hca).
        * intros [R1 y1] [R2 y2] H5 H6. simpl.
          assert (ech o2 ∈ C) as Hc2.
          { destruct Ho2c as [|Hs2]; [done|]. exfalso. apply (HpΣ o2 Hs2).
            destruct (os_closed _ _ _ _ _ _ _ _ _ Hs (edual o2) ltac:(cbn [s_K]; rewrite <-HdA; by eapply elem_of_dom_2))
              as [Hx|Hx]; [|done]. rewrite ech_edual in Hx. exfalso. by apply (notΣ' o2). }
          pose proof (os_pdual _ _ _ _ _ _ _ _ _ Hs o1 Sa xa R1 y1 HA1 H5 Hc1) as Hd1.
          pose proof (os_pdual _ _ _ _ _ _ _ _ _ Hs o2 Sb (pt_dual xa) R2 y2 HA2 H6 Hc2) as Hd2.
          exact (pdual_link Sa Sb R1 R2 Hpab Hd1 Hd2).
    - intros o0 y0 Hy0. unfold lsig in Hy0. rewrite HA1' in Hy0.
      destruct (decide (o2 ∈ dom Σ)) as [Hs2|Hs2].
      + apply lookup_insert_Some in Hy0 as [[<- <-]|[Hne Hy0]].
        * assert (o2 ≠ edual o1) as Hns by (intros ->; done).
          pose proof (kmapr_lookup (csub o1 o2) (kdel2 o1 o2 A) (edual o1) v1 (kinj_csub o1 o2 A)) as HL.
          rewrite csub_e1 in HL. apply HL. apply lookup_kdel2. split_and!; [|done|done]. intros Hx. by apply (edual_ne o1).
        * pose proof (sp_sig _ _ _ _ _ _ _ _ Hs o0 y0 Hy0) as HA0. apply elem_of_dom_2 in Hy0.
          apply HLk; [intros ->; done|done|intros ->; done|done].
      + pose proof (sp_sig _ _ _ _ _ _ _ _ Hs o0 y0 Hy0) as HA0. apply elem_of_dom_2 in Hy0 as Hd0.
        apply HLk; [intros ->; done|intros ->; done|intros ->; done|done].
    - apply kfin_kmapr. unfold kdel2. apply kfin_delete, kfin_delete. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - intros o' h Ho'. apply kmapr_lookup_inv in Ho' as (a & -> & Ha). apply lookup_kdel2 in Ha as (_ & _ & Ha).
      exact (os_cap _ _ _ _ _ _ _ _ _ Hs a h Ha).
    - intros o' h h' H3 H4 Hc'. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        apply elem_of_difference in Hc' as [Hc' _].
        exact (os_tsum _ _ _ _ _ _ _ _ _ Hs o' h h' H3 H4 Hc').
      + refine (link_pair_C (λ v v' : hold, tpair v.(h_cap) v'.(h_cap)) K C o1 o2 H12 Hns
          _ _ _ o' h h' Hc' H3 H4).
        * intros v v' Hv. by apply tpair_comm.
        * intros a v v' Hca H5 H6. exact (os_tsum _ _ _ _ _ _ _ _ _ Hs a v v' H5 H6 Hca).
        * intros r1 r2 H5 H6.
          assert (ech o2 ∈ C) as Hc2.
          { destruct Ho2c as [|Hs2]; [done|]. exfalso. apply (HpΣ o2 Hs2).
            destruct (os_closed _ _ _ _ _ _ _ _ _ Hs (edual o2) ltac:(cbn [s_K]; by eapply elem_of_dom_2))
              as [Hx|Hx]; [|done]. rewrite ech_edual in Hx. exfalso. by apply (notΣ' o2). }
          assert (ctrs K i !! o1 = Some (hctr h1)) as G1 by (apply lookup_ctrs; by exists h1).
          assert (ctrs K i !! o2 = Some (hctr h2)) as G2 by (apply lookup_ctrs; by exists h2).
          destruct (Hlok o1 o2 _ _ eq_refl H12 G1 G2) as [L1 L2]. simpl in L1, L2.
          exact (tlink_tpair _ _ _ _ _ _ L1 L2 (os_cap _ _ _ _ _ _ _ _ _ Hs o1 h1 Kh1)
                   (os_cap _ _ _ _ _ _ _ _ _ Hs o2 h2 Kh2)
                   (os_tsum _ _ _ _ _ _ _ _ _ Hs o1 h1 r1 Kh1 H5 Hc1)
                   (os_tsum _ _ _ _ _ _ _ _ _ Hs o2 h2 r2 Kh2 H6 Hc2)).
    - intros o' h Hd' Ho'. apply kmapr_lookup_inv in Ho' as (a & -> & Ha). apply lookup_kdel2 in Ha as (Ha1 & Ha2 & Ha).
      unfold lsig in Hd'. rewrite HA1' in Hd'.
      destruct (decide (a = edual o1)) as [->|Ha3].
      + rewrite csub_e1 in Hd'. case_decide as Hs2; [|done].
        apply Hηtop.
      + rewrite (csub_eq_off o1 o2 a Ha3 Ha1) in Hd'.
        assert (a ∈ dom Σ) as HaΣ by (case_decide; [rewrite dom_insert_L in Hd'; set_solver|done]).
        rewrite (csub_eq_off o1 o2 a Ha3 Ha1). exact (os_sigcap _ _ _ _ _ _ _ _ _ Hs a h HaΣ Ha).
  Qed.
End olink.
