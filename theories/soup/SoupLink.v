(** * The soup along a link (stage S8)

    P-Act-Link: thread i links o1 and o2, which it holds at dual points
    and dual session types. The channel of o1 goes, and every thread is
    renamed by [csub o1 o2], so the dual end of o1 now holds o2. The
    linker's obligation removes both ends and gives the tickets of the
    link ([lok]). Every other thread keeps its term, renamed
    ([Em_rename]), and the dual ends of o1 and
    o2 form one channel ([link_pair]), whose tickets meet both bounds
    ([tlink_tpair]). No counter changes. *)

From stdpp Require Import relations.
From GV Require Export soup.SoupSync soup.LinkMaps.

Lemma pair_set_eq (o1 o2 p1 p2 : cend) :
  ({[o1]} ∪ {[o2]} : gset cend) = {[p1]} ∪ {[p2]} → p1 ≠ p2 →
  (p1 = o1 ∧ p2 = o2) ∨ (p1 = o2 ∧ p2 = o1).
Proof.
  intros Heq Hne.
  assert (p1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H1 by (rewrite Heq; set_solver).
  assert (p2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H2 by (rewrite Heq; set_solver).
  assert (o1 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as H3 by (rewrite <-Heq; set_solver).
  assert (o2 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as H4 by (rewrite <-Heq; set_solver).
  set_solver.
Qed.

Lemma kdel2_notown {Y : Type} (K : own) t (m : gmap cend Y) o1 o2 :
  (¬ ∃ h, K !! o1 = Some h ∧ h.(h_th) = t) → (¬ ∃ h, K !! o2 = Some h ∧ h.(h_th) = t) →
  kdel2 o1 o2 (kres K t m) = kres K t m.
Proof.
  intros H1 H2.
  assert (kres K t m !! o1 = None) by (apply lookup_kres_None; by right).
  assert (kres K t m !! o2 = None) by (apply lookup_kres_None; by right).
  unfold kdel2. rewrite (delete_id (kres K t m) o2) by done. by rewrite delete_id.
Qed.

Lemma ctrs_notown (K : own) t o1 o2 :
  (¬ ∃ h, K !! o1 = Some h ∧ h.(h_th) = t) → (¬ ∃ h, K !! o2 = Some h ∧ h.(h_th) = t) →
  kdel2 o1 o2 (ctrs K t) = ctrs K t.
Proof.
  intros H1 H2.
  assert (ctrs K t !! o1 = None) by (by apply lookup_ctrs_None).
  assert (ctrs K t !! o2 = None) by (by apply lookup_ctrs_None).
  unfold kdel2. rewrite (delete_id (ctrs K t) o2) by done. by rewrite delete_id.
Qed.

Lemma kdel2_kenv_notown (A : senv) (K : own) t o1 o2 :
  (¬ ∃ h, K !! o1 = Some h ∧ h.(h_th) = t) → (¬ ∃ h, K !! o2 = Some h ∧ h.(h_th) = t) →
  kdel2 o1 o2 (kenv A K t) = kenv A K t.
Proof.
  intros H1 H2.
  assert (∀ o, (¬ ∃ h, K !! o = Some h ∧ h.(h_th) = t) → kenv A K t !! o = None) as Hn.
  { intros o Ho. unfold kenv. rewrite map_lookup_zip_with.
    assert (ctrs K t !! o = None) as -> by (by apply lookup_ctrs_None).
    by destruct (kres K t A !! o). }
  unfold kdel2. rewrite (delete_id (kenv A K t) o2) by (by apply Hn). by rewrite delete_id by (by apply Hn).
Qed.

Section link.
  Context (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan) (Mq : gmap nat expr) (K : own) (Ws : world)
    (A : senv) (U : nat → ty).
  Context (Hs : soup_inv n W ∅ T (LFState (C, Mq) K Ws) A U).

  Local Lemma owner_of' t o v : kres K t A !! o = Some v → ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof. intros H. apply lookup_kres in H as [_ H]. done. Qed.

  Local Lemma inA' t o v : kres K t A !! o = Some v → A !! o = Some v.
  Proof. intros H. apply lookup_kres in H as [H _]. done. Qed.

  (** The linker's obligations, in the order of the event. *)
  Lemma link_obl i e o1 o2 e' :
    Mq !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' →
    o1 ≠ o2 ∧
    (∃ h, K !! o1 = Some h ∧ h.(h_th) = i) ∧ (∃ h, K !! o2 = Some h ∧ h.(h_th) = i) ∧
    (∃ Sa Sb xa, A !! o1 = Some (Sa, xa) ∧ A !! o2 = Some (Sb, pt_dual xa) ∧ sdual Sa Sb ∧ ssub Sa (dual Sb) ∧
       ¬ idle Sa ∧ ¬ idle Sb) ∧
    Em live (Some (Some tt)) lv W (kdel2 o1 o2 (kenv A K i)) (U i) ∅ None e' ∧
    lok (ctrs K i) ({[o1]} ∪ {[o2]}).
  Proof.
    intros He Hst. pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE.
    cbn [MEobl_r] in HE. unfold mo_link in HE.
    destruct HE as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hp12 & Hp1 & Hp2 & Hsd & [Hpl Htk] & HE').
    destruct Hsd as [Hsd Hni1].
    assert (Hni2 : ¬ idle S2) by (intros Hx; apply Hni1; by apply (idle_sdual S1 S2 Hsd)).
    rewrite (s_ctr _ _ _ _ _ _ _ _ _ Hs) in Htk.
    apply lookup_kenv in Hp1 as [Hp1 _]. apply lookup_kenv in Hp2 as [Hp2 _].
    destruct Hpl as (q1 & q2 & P1 & P2 & Hqs & Hq12 & Hq1 & Hq2 & Hqd).
    rewrite mpen_proj, (s_proj _ _ _ _ _ _ _ _ _ Hs) in Hq1, Hq2.
    rewrite lookup_fmap in Hq1, Hq2.
    destruct (owner_of' _ _ _ Hp1) as (h1 & Kh1 & Eh1). destruct (owner_of' _ _ _ Hp2) as (h2 & Kh2 & Eh2).
    pose proof (inA' _ _ _ Hp1) as HA1. pose proof (inA' _ _ _ Hp2) as HA2.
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
    - exists S2, S1, (pt_dual x).
      split_and!; [done|by rewrite pt_dual_dual|by apply sdual_sym|by apply plink_sym|done|done].
    - eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
    - done.
  Qed.

  Lemma dom_kdel2_eq {Y Z : Type} (m : gmap cend Y) (m' : gmap cend Z) o1 o2 :
    dom m = dom m' → dom (kdel2 o1 o2 m) = dom (kdel2 o1 o2 m').
  Proof. intros H. unfold kdel2. by rewrite !dom_delete_L, H. Qed.

  (** P-Act-Link. *)
  Lemma step_link tc i e o1 o2 e' :
    Mq !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' →
    ∃ A', soup_inv lv W ∅ T
      (lf_next tc (LFState (C, Mq) K Ws) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))
        (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> Mq))) A' U.
  Proof.
    intros He Hst.
    destruct (link_obl i e o1 o2 e' He Hst) as (H12 & Ho1 & Ho2 & (Sa & Sb & xa & HA1 & HA2 & Hsab & Hpab & Hni1 & Hni2) &
      HE & Hlok).
    exists (kmapr (csub o1 o2) (kdel2 o1 o2 A)).
    unfold lf_next. cbn [own_next s_K s_q].
    change (delete o1 (delete o2 K)) with (kdel2 o1 o2 K).
    pose proof (kinj_csub o1 o2 K) as HkK.
    pose proof (s_domA _ _ _ _ _ _ Hs) as HdA. cbn [s_K] in HdA.
    assert (HdA0 : dom (kdel2 o1 o2 A) ⊆ dom (kdel2 o1 o2 K)) by (by rewrite (dom_kdel2_eq A K)).
    assert (HdA' : dom (kmapr (csub o1 o2) (kdel2 o1 o2 A)) = dom (kmapr (csub o1 o2) (kdel2 o1 o2 K))).
    { rewrite !dom_kmapr by apply kinj_csub. f_equal. by apply dom_kdel2_eq. }
    destruct Ho1 as (h1 & Kh1 & Eh1). destruct Ho2 as (h2 & Kh2 & Eh2).
    (* the linked ends are not idle, so their channels are restricted *)
    assert (HC1 : ech o1 ∈ C).
    { destruct (s_closed _ _ _ _ _ _ Hs o1 (elem_of_dom_2 _ _ _ Kh1)) as [?|(_ & y & Hy & Hiy)]; [done|].
      rewrite HA1 in Hy. injection Hy as <-. by destruct Hni1. }
    assert (HC2 : ech o2 ∈ C).
    { destruct (s_closed _ _ _ _ _ _ Hs o2 (elem_of_dom_2 _ _ _ Kh2)) as [?|(_ & y & Hy & Hiy)]; [done|].
      rewrite HA2 in Hy. injection Hy as <-. by destruct Hni2. }
    assert (Hown : ∀ t, t ≠ i → (¬ ∃ h, K !! o1 = Some h ∧ h.(h_th) = t) ∧ (¬ ∃ h, K !! o2 = Some h ∧ h.(h_th) = t)).
    { intros t Hti. split; intros (h & Hh & Ht); simplify_eq; congruence. }
    (* the renamed environment of a thread *)
    assert (Hren : ∀ t, kenv (kmapr (csub o1 o2) (kdel2 o1 o2 A)) (kmapr (csub o1 o2) (kdel2 o1 o2 K)) t =
                        mren (csub o1 o2) (kdel2 o1 o2 (kenv A K t))).
    assert (∀ Ψ : menv, mproj (kdel2 o1 o2 Ψ) = kdel2 o1 o2 (mproj Ψ)) as Pk
      by (intros; unfold kdel2; by rewrite !mproj_delete).
    assert (∀ Ψ : menv, mctr (kdel2 o1 o2 Ψ) = kdel2 o1 o2 (mctr Ψ)) as Ck
      by (intros; unfold kdel2; by rewrite !mctr_delete).
    { intros t. apply kenv_of; [exact HdA'| |].
      - rewrite mproj_mren by apply kinj_csub. rewrite Pk.
        rewrite (s_proj _ _ _ _ _ _ _ _ _ Hs), (kres_kmapr _ _ t), kres_kdel2 by done.
        by rewrite kren_kmapr.
      - rewrite mctr_mren by apply kinj_csub. rewrite Ck.
        rewrite (s_ctr _ _ _ _ _ _ _ _ _ Hs), ctrs_kmapr, ctrs_kdel2 by done. done. }
    apply (soup_build _ _ _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_fmap_Some in He1 as (e0 & <- & He0). rewrite Hren.
      apply lookup_insert_Some in He0 as [[<- <-]|[Hti He0]].
      + split; [|exact (s_ty Hs i e He)].
        apply Em_rename; [apply kinj_csub|exact HE].
      + destruct (Hown t (not_eq_sym Hti)) as [Hn1 Hn2].
        pose proof (s_other _ _ Hlv _ _ _ _ _ _ _ _ Hs t e0 He0) as H1.
        rewrite <-(kdel2_kenv_notown A K t o1 o2 Hn1 Hn2) in H1.
        split; [|exact (s_ty Hs t e0 He0)].
        apply Em_rename; [apply kinj_csub|exact H1].
    - rewrite !fmap_kmapr by apply kinj_csub. f_equal. unfold kdel2. rewrite !fmap_delete. f_equal. f_equal.
      apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o' h Ho'. apply kmapr_lookup_inv in Ho' as (a & -> & Ha). apply lookup_kdel2 in Ha as (_ & _ & Ha).
      pose proof (s_threads _ _ _ _ _ _ _ _ _ Hs a h Ha) as Ht.
      rewrite lookup_fmap, fmap_is_Some, lookup_insert_is_Some'.
      destruct (decide (i = h.(h_th))); [by left|by right].
    - apply (link_dom_closed_rel K A C o1 o2 H12); [by apply elem_of_dom_2 in Kh1|by apply elem_of_dom_2 in Kh2|done|].
      intros a Ha. exact (s_closed _ _ _ _ _ _ Hs a Ha).
    - destruct (decide (o2 = edual o1)) as [->|Hns].
      + intros o' Ho' Hc'. rewrite kmapr_id_ext in Ho' |- * by apply csub_self.
        apply elem_of_dom_kdel2 in Ho' as (Ha1 & Ha2 & Ha). apply elem_of_dom_kdel2. split_and!.
        * intros Hx. apply Ha2. by rewrite <-Hx, edual_edual.
        * intros Hx. apply Ha1. by apply edual_inj.
        * apply (s_pair _ _ _ _ _ _ Hs o' Ha). set_solver.
      + apply (link_dom_pair_rel _ C); [done|done|done|done| |by apply elem_of_dom_2 in Kh1|by apply elem_of_dom_2 in Kh2].
        intros a Ha Hc. exact (s_pair _ _ _ _ _ _ Hs a Ha Hc).
    - intros o' S1 x1 S2 x2 H3 H4. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        exact (s_sdual _ _ _ _ _ _ Hs o' S1 x1 S2 x2 H3 H4).
      + refine (link_pair (λ v v' : sty * point, v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) A o1 o2 H12 Hns
          _ _ _ o' (S1, x1) (S2, x2) H3 H4).
        * intros [S5 x5] [S6 x6] [Hx Hd]. simpl in *. split; [by rewrite Hx, pt_dual_dual|by apply sdual_sym].
        * intros a [S5 x5] [S6 x6] H5 H6. exact (s_sdual _ _ _ _ _ _ Hs a S5 x5 S6 x6 H5 H6).
        * intros [R1 y1] [R2 y2] H5 H6. simpl.
          destruct (s_sdual _ _ _ _ _ _ Hs o1 Sa xa R1 y1 HA1 H5) as [-> Hd1].
          destruct (s_sdual _ _ _ _ _ _ Hs o2 Sb (pt_dual xa) R2 y2 HA2 H6) as [-> Hd2].
          split; [done|]. exact (sdual_link Sa Sb R1 R2 Hsab Hd1 Hd2).
    - intros o' Q1 z1 Q2 z2 H3 H4. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        exact (s_pdual _ _ _ _ _ _ Hs o' Q1 z1 Q2 z2 H3 H4).
      + refine (link_pair (λ v v' : sty * point, ssub (dual v.1) v'.1) A o1 o2 H12 Hns _ _ _ o' (Q1, z1) (Q2, z2) H3 H4).
        * intros [P y] [P' y'] HP. by apply pdual_sym.
        * intros a [P y] [P' y'] H5 H6. exact (s_pdual _ _ _ _ _ _ Hs a P y P' y' H5 H6).
        * intros [R1 y1] [R2 y2] H5 H6. simpl.
          pose proof (s_pdual _ _ _ _ _ _ Hs o1 Sa xa R1 y1 HA1 H5) as Hd1.
          pose proof (s_pdual _ _ _ _ _ _ Hs o2 Sb (pt_dual xa) R2 y2 HA2 H6) as Hd2.
          exact (pdual_link Sa Sb R1 R2 Hpab Hd1 Hd2).
    - apply kfin_kmapr. unfold kdel2. apply kfin_delete, kfin_delete. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - intros o' h Ho'. apply kmapr_lookup_inv in Ho' as (a & -> & Ha). apply lookup_kdel2 in Ha as (_ & _ & Ha).
      exact (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs a h Ha).
    - intros o' h h' H3 H4. destruct (decide (o2 = edual o1)) as [->|Hns].
      + rewrite kmapr_id_ext in H3, H4 by apply csub_self.
        apply lookup_kdel2 in H3 as (_ & _ & H3). apply lookup_kdel2 in H4 as (_ & _ & H4).
        exact (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs o' h h' H3 H4).
      + refine (link_pair (λ v v' : hold, tpair v.(h_cap) v'.(h_cap)) K o1 o2 H12 Hns
          _ _ _ o' h h' H3 H4).
        * intros v v' Hv. by apply tpair_comm.
        * intros a v v' H5 H6. exact (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs a v v' H5 H6).
        * intros r1 r2 H5 H6.
          assert (ctrs K i !! o1 = Some (hctr h1)) as G1 by (apply lookup_ctrs; by exists h1).
          assert (ctrs K i !! o2 = Some (hctr h2)) as G2 by (apply lookup_ctrs; by exists h2).
          destruct (Hlok o1 o2 _ _ eq_refl H12 G1 G2) as [L1 L2]. simpl in L1, L2.
          exact (tlink_tpair _ _ _ _ _ _ L1 L2 (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs o1 h1 Kh1)
                   (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs o2 h2 Kh2)
                   (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs o1 h1 r1 Kh1 H5)
                   (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs o2 h2 r2 Kh2 H6)).
  Qed.
End link.

(** ** Renaming the released ends of a new channel

    A creation of c needs c fresh for C and for the threads, and the soup
    may hold released ends of c, which no thread names. [kmove c d]
    renames them to a channel d fresh for C and for the ownership, and
    every thread keeps its term ([Em_rename], the renaming fixes the
    ends of every thread). *)
Lemma soup_kmove n W T C Mq K Ws A U c d :
  soup_inv n W ∅ T (LFState (C, Mq) K Ws) A U →
  c ∉ C → (∀ t e, Mq !! t = Some e → c ∉ fchans e) → c ≠ d → d ∉ C → EPos d ∉ dom K → ENeg d ∉ dom K →
  soup_inv n W ∅ T (LFState (C, Mq) (kmove c d K) Ws) (kmove c d A) U ∧
    EPos c ∉ dom (kmove c d K) ∧ ENeg c ∉ dom (kmove c d K).
Proof.
  intros Hs Hc Hfc Hcd Hd HpK HnK.
  pose proof (s_domA _ _ _ _ _ _ Hs) as HdA. cbn [s_K] in HdA.
  assert (HpA : EPos d ∉ dom A) by (by rewrite HdA). assert (HnA : ENeg d ∉ dom A) by (by rewrite HdA).
  split; [|exact (kmove_dom_c c d K Hcd HpK HnK)].
  rewrite !kmove_kmapr by done.
  pose proof (kinj_cmv c d K HpK HnK) as HkK. pose proof (kinj_cmv c d A HpA HnA) as HkA.
  assert (Hnd : ∀ o, o ∈ dom K → ech o ≠ d).
  { intros o Ho Hx. destruct o; simpl in Hx; subst; [by apply HpK|by apply HnK]. }
  assert (Gc : ∀ o, ech ((cmv c d) o) ∈ C → (cmv c d) o = o).
  { intros o. destruct (decide (ech o = c)) as [E|E]; [|by rewrite cmv_id].
    intros Hx. exfalso. apply Hd. destruct o; simpl in *; rewrite decide_True in Hx by done; done. }
  assert (Gf : ∀ o, ech o ∈ C → (cmv c d) o = o).
  { intros o Ho. apply cmv_id. intros <-. done. }
  assert (Hk : ∀ t, kinj (cmv c d) (kenv A K t)).
  { intros t. eapply kinj_dom_sub; [|exact HkK]. rewrite dom_kenv by done.
    intros o Ho. apply elem_of_dom_kth in Ho as (h & Hh & _). by eapply elem_of_dom_2. }
  assert (Hren : ∀ t, kenv (kmapr (cmv c d) A) (kmapr (cmv c d) K) t = mren (cmv c d) (kenv A K t)).
  { intros t. apply kenv_of.
    - rewrite !dom_kmapr by done. by rewrite HdA.
    - rewrite mproj_mren by apply Hk. rewrite mproj_kenv by done.
      rewrite kres_kmapr by (done || by rewrite HdA). by rewrite kren_kmapr.
    - rewrite mctr_mren by apply Hk. rewrite mctr_kenv by done. by rewrite ctrs_kmapr. }
  unfold soup_inv. constructor; cbn [s_q s_K fst snd].
  - exact (sp_tfree _ _ _ _ _ _ _ _ Hs).
  - intros t e He. cbn in He. rewrite Hren.
    assert (emap (cmv c d) e = e) as Ee.
    { rewrite <-(emap_id e) at 2. apply emap_ext_fends. intros o Ho. unfold id. apply cmv_id.
      intros Hx. apply (Hfc t e He). apply elem_of_fchans. eauto. }
    rewrite <-Ee. apply Em_rename; [apply Hk|exact (sp_rel _ _ _ _ _ _ _ _ Hs t e He)].
  - exact (sp_ty _ _ _ _ _ _ _ _ Hs).
  - rewrite !fmap_kmapr by done. f_equal. exact (sp_pts _ _ _ _ _ _ _ _ Hs).
  - intros o h Ho. apply kmapr_lookup_inv in Ho as (o0 & -> & Ho). exact (sp_owner _ _ _ _ _ _ _ _ Hs o0 h Ho).
  - intros o Ho. rewrite dom_kmapr in Ho by done. apply elem_of_map in Ho as (o0 & -> & Ho0).
    destruct (s_closed _ _ _ _ _ _ Hs o0 Ho0) as [H|[He (y & Hy & Hi)]].
    + left. by rewrite Gf.
    + right; right. split; [done|]. split.
      * rewrite dom_kmapr by done. intros Hx. apply elem_of_map in Hx as (o1 & Eo1 & Ho1).
        rewrite <-cmv_edual in Eo1. apply He.
        assert (edual o0 = o1) as <-; [|done].
        apply (cmv_inj c d); [rewrite ech_edual; by apply Hnd|by apply Hnd|exact Eo1].
      * exists y. split; [by apply kmapr_lookup|done].
  - intros o Ho Hc'. rewrite dom_kmapr in Ho |- * by done. apply elem_of_map in Ho as (o0 & -> & Ho0).
    pose proof (Gc o0 Hc') as E. rewrite E in Hc' |- *. apply elem_of_map. exists (edual o0).
    split; [rewrite Gf; [done|by rewrite ech_edual]|exact (sp_pair _ _ _ _ _ _ _ _ Hs o0 Ho0 Hc')].
  - intros o S x S' x' H1 H2 Hc'. apply kmapr_lookup_inv in H1 as (o0 & E0 & H1).
    apply kmapr_lookup_inv in H2 as (o1 & E1 & H2).
    assert (o0 = o) as -> by (rewrite E0; symmetry; apply Gc; by rewrite <-E0).
    assert (o1 = edual o) as -> by (rewrite E1; symmetry; apply Gc; by rewrite <-E1, ech_edual).
    exact (sp_sdual _ _ _ _ _ _ _ _ Hs o S x S' x' H1 H2 Hc').
  - intros o P x P' x' H1 H2 Hc'. apply kmapr_lookup_inv in H1 as (o0 & E0 & H1).
    apply kmapr_lookup_inv in H2 as (o1 & E1 & H2).
    assert (o0 = o) as -> by (rewrite E0; symmetry; apply Gc; by rewrite <-E0).
    assert (o1 = edual o) as -> by (rewrite E1; symmetry; apply Gc; by rewrite <-E1, ech_edual).
    exact (sp_pdual _ _ _ _ _ _ _ _ Hs o P x P' x' H1 H2 Hc').
  - intros o y Hy. by rewrite lookup_empty in Hy.
  - intros o h Ho. apply kmapr_lookup_inv in Ho as (o0 & -> & Ho). exact (sp_fin _ _ _ _ _ _ _ _ Hs o0 h Ho).
  - intros o h Ho. apply kmapr_lookup_inv in Ho as (o0 & -> & Ho). exact (sp_cap _ _ _ _ _ _ _ _ Hs o0 h Ho).
  - intros o h h' H1 H2 Hc'. apply kmapr_lookup_inv in H1 as (o0 & E0 & H1).
    apply kmapr_lookup_inv in H2 as (o1 & E1 & H2).
    assert (o0 = o) as -> by (rewrite E0; symmetry; apply Gc; by rewrite <-E0).
    assert (o1 = edual o) as -> by (rewrite E1; symmetry; apply Gc; by rewrite <-E1, ech_edual).
    exact (sp_tsum _ _ _ _ _ _ _ _ Hs o h h' H1 H2 Hc').
  - intros o h Ho. by rewrite dom_empty_L in Ho.
Qed.
