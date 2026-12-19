(** * The soup along a synchronization (stage S8)

    P-Act-Msg, P-Act-Close and P-Act-Choice: two threads act on the two
    ends of one channel. Their obligations in the one relation give the
    continuations, and the soup's pairing gives the duality of the two
    session types (up to annotations) and of the two protocols (up to
    ⊑), so the payload of a message is in V at the receiver's payload type
    ([Vm_payload_crT]), and the continuations are paired again. The
    environment of each actor after the step is read off its obligation
    through its protocols and points and its counters ([kenv_of]). *)

From stdpp Require Import relations.
From GV Require Export soup.SoupStep soup.SyncMaps.

(** ** Counters after an action *)

Lemma delete_mrem {Y : Type} o M (m : gmap cend Y) : delete o (mrem M m) = mrem M (delete o m).
Proof.
  apply map_eq_some. intros o0 v. rewrite lookup_delete_Some, !lookup_mrem_Some, lookup_delete_Some. tauto.
Qed.

Lemma mres_delete_notin {Y : Type} o M (m : gmap cend Y) : o ∉ M → mres M (delete o m) = mres M m.
Proof.
  intros Ho. apply map_eq_some. intros o0 v. rewrite !lookup_mres_Some, lookup_delete_Some.
  split; [tauto|]. intros [H1 H2]. split_and!; [|done|done]. intros ->. done.
Qed.

Lemma insert_tick_delete o v (φ : cenv) : <[o := v]> (ctick <$> delete o φ) = <[o := v]> (ctick <$> φ).
Proof. by rewrite fmap_delete, insert_delete_eq. Qed.

Lemma refill_some o (φ : cenv) f m : φ !! o = Some (f, m) → refill o φ = <[o := (m.1, m)]> (ctick <$> φ).
Proof. intros H. rewrite (refill_lookup _ _ _ _ H). apply insert_tick_delete. Qed.

Lemma ftick_none : ftick None = None.
Proof. done. Qed.

Section sync.
  Context (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan) (Mq : gmap nat expr) (K : own) (Ws : world)
    (A : senv) (U : nat → ty).
  Context (Hs : soup_inv n W ∅ T (LFState (C, Mq) K Ws) A U).

  Local Lemma owner_of t o v : kres K t A !! o = Some v → ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof. intros H. apply lookup_kres in H as [_ H]. done. Qed.

  Local Lemma inA t o v : kres K t A !! o = Some v → A !! o = Some v.
  Proof. intros H. apply lookup_kres in H as [H _]. done. Qed.

  Local Lemma lookup_th t o sx f : kenv A K t !! o = Some (sx, f) → kres K t A !! o = Some sx ∧ ctrs K t !! o = Some f.
  Proof. apply lookup_kenv. Qed.

  Local Lemma dA : dom A = dom K.
  Proof. exact (s_dA _ _ _ _ _ _ _ _ _ Hs). Qed.

  Local Lemma Pj t : mproj (kenv A K t) = kres K t A.
  Proof. exact (s_proj _ _ _ _ _ _ _ _ _ Hs t). Qed.

  Local Lemma Cj t : mctr (kenv A K t) = ctrs K t.
  Proof. exact (s_ctr _ _ _ _ _ _ _ _ _ Hs t). Qed.

  (** P-Act-Msg. *)
  Lemma step_msg tc i j e e' f f' o w :
    i ≠ j → Mq !! i = Some e → Mq !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    ∃ Mv A', soup_inv lv W ∅ T
      (lf_next (tc_mv tc Mv) (LFState (C, Mq) K Ws) (EvSync i j (SSend o w)) (C, <[j := f']> (<[i := e']> Mq))) A' U.
  Proof.
    intros Hij He Hf Hst Hst'.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HEi.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs j f _ f' Hf Hst') as HEj.
    cbn [MEobl_r] in HEi, HEj. unfold mo_send_r in HEi. unfold mo_recv_r in HEj.
    destruct HEi as (S0 & x & [fi mi] & m & U0 & S & ΨM & Ψr & Ho & Hu & Hd & HΨ & _ & HV & HE').
    destruct HEj as (S0' & x' & [fj mj] & m' & U0' & S' & Ho' & Hu' & _ & HR).
    apply lookup_th in Ho as [Ho Hoc]. apply lookup_th in Ho' as [Ho' Hoc'].
    pose proof (mat_cost_V_live (Some (Some tt)) (c_give live) n lv W _ _ _ ltac:(cbn; lia) HV Hlv) as HVp.
    assert (∃ Mw, dom ΨM = Mw) as [Mw HM] by eauto.
    destruct (msplit_parts _ _ _ Hd HΨ) as [[HM1 HM2] [Hr1 Hr2]].
    rewrite mproj_delete, Pj, HM in HM1. rewrite mproj_delete, Pj, HM in Hr1.
    rewrite mctr_delete, Cj, HM in HM2. rewrite mctr_delete, Cj, HM in Hr2.
    destruct (owner_of i o _ Ho) as (hi & Khi & Ehi).
    destruct (owner_of j (edual o) _ Ho') as (hj & Khj & Ehj).
    pose proof (inA _ _ _ Ho) as HA. pose proof (inA _ _ _ Ho') as HA'.
    destruct (s_sdual _ _ _ _ _ _ Hs o S0 x S0' x' HA HA') as [-> Hsd].
    destruct (sdual_snd_both _ _ _ _ _ _ _ _ Hsd Hu Hu') as (-> & _ & HSS').
    pose proof (s_pdual _ _ _ _ _ _ Hs o S0 x S0' (pt_dual x) HA HA') as Hpd.
    destruct (pdual_snd _ _ _ _ _ _ _ _ Hpd Hu Hu') as (_ & HT & HPP').
    pose proof (s_kpt _ _ _ _ _ _ Hs o S0 x HA) as Hkx. cbn [s_K] in Hkx.
    pose proof (s_kpt _ _ _ _ _ _ Hs (edual o) S0' (pt_dual x) HA') as Hkx'. cbn [s_K] in Hkx'.
    assert (HMi : ∀ o1, o1 ∈ Mw → ∃ h, K !! o1 = Some h ∧ h.(h_th) = i ∧ o1 ≠ o).
    { intros o1 Ho1. rewrite <-HM, <-dom_mproj, HM1, dom_mres, dom_delete_L in Ho1.
      apply elem_of_intersection in Ho1 as [Ho1 _]. apply elem_of_difference in Ho1 as [Ho1 Hne].
      apply elem_of_dom in Ho1 as [v1 Hv1]. destruct (owner_of i o1 v1 Hv1) as (h & ? & ?).
      exists h. set_solver. }
    assert (Hoo : o ≠ edual o) by (destruct o; discriminate).
    assert (HoM : o ∉ Mw) by (intros Hin; destruct (HMi _ Hin) as (_ & _ & _ & Hn); done).
    assert (HoM' : edual o ∉ Mw).
    { intros Hin. destruct (HMi _ Hin) as (h & Hh & Ht & _). rewrite Khj in Hh. simplify_eq; congruence. }
    (* the receiver *)
    assert (HVr : Vm live (Some (Some tt)) lv W (mtick ΨM) (payload_at m U0' (pt_dual x)) w).
    { rewrite payload_at_dual. exact (Vm_payload_crT live (Some tt) m U0 U0' x lv W _ w HT HVp). }
    assert (Hdisj : kenv A K j ##ₘ mtick ΨM).
    { apply map_disjoint_dom. rewrite dom_mtick, dom_kenv by exact dA.
      rewrite <-dom_mproj, HM1, dom_mres, dom_delete_L, dom_kres. intros o1 H1 H2.
      apply elem_of_intersection in H2 as [H2 _]. apply elem_of_difference in H2 as [H2 _].
      apply elem_of_intersection in H2 as [_ H2].
      apply elem_of_dom_kth in H1 as (h1 & Hh1 & Ht1). apply elem_of_dom_kth in H2 as (h2 & Hh2 & Ht2).
      simplify_eq; congruence. }
    pose proof (HR lv _ ltac:(cbn; exact Hlv) Hdisj HVr) as HEr.
    exists Mw, (<[o := (S, pt_shift 1 x)]> (<[edual o := (S', pt_shift 1 (pt_dual x))]> A)).
    unfold lf_next. cbn [s_K s_q].
    assert (Hoi : ∃ h, K !! o = Some h ∧ h.(h_th) = i) by eauto.
    assert (Hoj : ∃ h, K !! edual o = Some h ∧ h.(h_th) = j) by eauto.
    pose proof (λ Y, @sync_kres_i K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo Y) as Ki.
    pose proof (λ Y, @sync_kres_j K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo Y) as Kj.
    pose proof (λ Y, @sync_kres_other K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo Y) as Kt.
    pose proof (sync_ctrs_i K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo) as Ci.
    pose proof (sync_ctrs_j K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo) as Cjj.
    pose proof (sync_ctrs_other K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw Hij Hoi Hoj HMi Hoo) as Ct.
    cbn [own_next tc_M tc_mv]. rewrite (kmine_sync K i o Mw HMi). rewrite Hkx, Hkx'.
    pose proof (lookup_ksync K i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw) as HK'.
    assert (HdK : dom (ksync i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw K) = dom K).
    { apply set_eq. intros o0. rewrite !elem_of_dom, HK'.
      destruct (decide (o0 = o)) as [->|]; [split; intros _; [by eexists|done]|].
      destruct (decide (o0 = edual o)) as [->|]; [split; intros _; [by eexists|done]|].
      by rewrite fmap_is_Some. }
    assert (HdA' : dom (<[o := (S, pt_shift 1 x)]> (<[edual o := (S', pt_shift 1 (pt_dual x))]> A)) =
                   dom (ksync i j o (pt_shift 1 x) (pt_shift 1 (pt_dual x)) Mw K)).
    { rewrite HdK, !dom_insert_L, dA. apply elem_of_dom_2 in Khi, Khj. clear - Khi Khj. set_solver. }
    assert (HCh : ∀ o0, o0 ∈ ({[o]} ∪ {[edual o]} : gset cend) ↔ edual o0 ∈ ({[o]} ∪ {[edual o]} : gset cend)).
    { intros o0. rewrite !elem_of_union, !elem_of_singleton. split.
      - intros [-> | ->]; [right|left]; [done|apply edual_edual].
      - intros [H|H]; [right; by rewrite <-H, edual_edual|left; by apply edual_inj]. }
    rewrite ftick_none in HE', HEr.
    apply (soup_build _ _ _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Htj He1]].
      + split; [|exact (s_ty Hs j f Hf)].
        rewrite (kenv_of _ _ j (<[edual o := ((S', pt_shift 1 (pt_dual x)), (mj.1, mj))]> (mtick (kenv A K j)) ∪ mtick ΨM));
          [exact HEr|exact HdA'| |].
        * rewrite Kj, mproj_union, mproj_insert, !mproj_mtick, Pj, HM1. done.
        * rewrite Cjj, mctr_union, mctr_insert, !mctr_mtick, Cj, HM2. unfold fhand.
          rewrite (refill_some _ _ _ _ Hoc'), mres_delete_notin by done. done.
      + apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
        * split; [|exact (s_ty Hs i e He)].
          rewrite (kenv_of _ _ i (<[o := ((S, pt_shift 1 x), (mi.1, mi))]> (mtick Ψr))); [|exact HdA'| |].
          -- eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
          -- by rewrite Ki, mproj_insert, mproj_mtick, Hr1.
          -- assert (mrem Mw (ctrs K i) !! o = Some (fi, mi)) as Hoc2 by (by apply lookup_mrem_Some).
             rewrite Ci, mctr_insert, mctr_mtick, Hr2, (refill_lookup _ _ _ _ Hoc2), delete_mrem. done.
        * rewrite (kenv_same K A); [|by apply Kt|by apply Ct].
          split; [exact (s_other _ _ Hlv _ _ _ _ _ _ _ _ Hs t e1 He1)|exact (s_ty Hs t e1 He1)].
    - apply map_eq. intros o0. rewrite !lookup_fmap, HK'.
      pose proof (s_pts _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp.
      destruct (decide (o0 = o)) as [->|]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done.
      destruct (decide (o0 = edual o)) as [->|]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. rewrite Hp.
      destruct (K !! o0); simpl; [|done]. by own_cases.
    - intros o0 h0 Ho0. rewrite HK' in Ho0. rewrite !lookup_insert_is_Some'.
      destruct (decide (o0 = o)); [simplify_eq; simpl; by right; left|].
      destruct (decide (o0 = edual o)); [simplify_eq; simpl; by left|].
      apply fmap_Some in Ho0 as (h1 & Ho1 & ->). pose proof (s_threads _ _ _ _ _ _ _ _ _ Hs o0 h1 Ho1).
      own_cases; simpl; auto.
    - intros o0 Ho0. rewrite HdK in Ho0 |- *. destruct (s_closed _ _ _ _ _ _ Hs o0 Ho0) as [?|Hr]; [by left|right].
      destruct (krel_ne _ _ _ o Hr (elem_of_dom_2 _ _ _ Khi) (elem_of_dom_2 _ _ _ Khj)) as [N1 N2].
      apply (krel_frame (dom K) _ A); [done|by intros|]. by rewrite !lookup_insert_ne by congruence.
    - intros o0. rewrite HdK. apply (s_pair _ _ _ _ _ _ Hs).
    - intros o0 S1 x1 S2 x2 H3 H4.
      refine (pair_frame (λ _ (v v' : sty * point), v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) _ _
        ({[o]} ∪ {[edual o]}) HCh _ _ _ o0 (S1, x1) (S2, x2) H3 H4).
      + intros o1 Ho1. rewrite !lookup_insert_ne by (clear - Ho1; set_solver). done.
      + intros o1 [S5 x5] [S6 x6] H5 H6. exact (s_sdual _ _ _ _ _ _ Hs o1 S5 x5 S6 x6 H5 H6).
      + intros o1 [S5 x5] [S6 x6] Ho1 H5 H6. simpl.
        apply elem_of_union in Ho1 as [Ho1|Ho1]; apply elem_of_singleton in Ho1 as ->.
        * rewrite lookup_insert_eq in H5. rewrite lookup_insert_ne, lookup_insert_eq in H6 by done.
          simplify_eq. split; [by rewrite pt_dual_shift|done].
        * rewrite edual_edual, lookup_insert_eq in H6. rewrite lookup_insert_ne, lookup_insert_eq in H5 by done.
          simplify_eq. split; [by rewrite pt_dual_shift, pt_dual_dual|by apply sdual_sym].
    - intros o0 P1 y1 P2 y2 H3 H4.
      refine (pair_frame (λ _ (v v' : sty * point), ssub (dual v.1) v'.1) _ _ ({[o]} ∪ {[edual o]}) HCh _ _ _
        o0 (P1, y1) (P2, y2) H3 H4).
      + intros o1 Ho1. rewrite !lookup_insert_ne by (clear - Ho1; set_solver). done.
      + intros o1 [P5 y5] [P6 y6] H5 H6. exact (s_pdual _ _ _ _ _ _ Hs o1 P5 y5 P6 y6 H5 H6).
      + intros o1 [P5 y5] [P6 y6] Ho1 H5 H6. simpl.
        apply elem_of_union in Ho1 as [Ho1|Ho1]; apply elem_of_singleton in Ho1 as ->.
        * rewrite lookup_insert_eq in H5. rewrite lookup_insert_ne, lookup_insert_eq in H6 by done.
          simplify_eq. done.
        * rewrite edual_edual, lookup_insert_eq in H6. rewrite lookup_insert_ne, lookup_insert_eq in H5 by done.
          simplify_eq. by apply pdual_sym.
    - apply kfin_ksync; [exact (sp_fin _ _ _ _ _ _ _ _ Hs)|exact (s_kcfin _ _ _ _ _ _ Hs)].
    - apply kcap_ok_ksync; [exact (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs)|by apply elem_of_dom_2 in Khi|by apply elem_of_dom_2 in Khj].
    - apply ktsum_ok_ksync; [exact (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs)|by apply elem_of_dom_2 in Khi|by apply elem_of_dom_2 in Khj].
  Qed.

  (** P-Act-Close. *)
  Lemma step_close tc i j e e' f f' o :
    i ≠ j → Mq !! i = Some e → Mq !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' →
    ∃ A', soup_inv lv W ∅ T
      (lf_next tc (LFState (C, Mq) K Ws) (EvSync i j (SClose o)) (C ∖ {[ech o]}, <[j := f']> (<[i := e']> Mq))) A' U.
  Proof.
    intros Hij He Hf Hst Hst'.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HEi.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs j f _ f' Hf Hst') as HEj.
    cbn [MEobl_r] in HEi, HEj. unfold mo_close_r in HEi, HEj.
    destruct HEi as (S0 & x & fmi & Ho & _ & _ & HE1). destruct HEj as (S0' & x' & fmj & Ho' & _ & _ & HE2).
    apply lookup_th in Ho as [Ho _]. apply lookup_th in Ho' as [Ho' _].
    destruct (owner_of i o _ Ho) as (hi & Khi & Ehi).
    destruct (owner_of j (edual o) _ Ho') as (hj & Khj & Ehj).
    assert (Hoi : ∃ h, K !! o = Some h ∧ h.(h_th) = i) by eauto.
    assert (Hoj : ∃ h, K !! edual o = Some h ∧ h.(h_th) = j) by eauto.
    assert (Hoo : o ≠ edual o) by (destruct o; discriminate).
    pose proof (λ Y, @close_kres_i K i j o Hij Hoi Hoj Hoo Y) as Ki.
    pose proof (λ Y, @close_kres_j K i j o Hij Hoi Hoj Hoo Y) as Kj.
    pose proof (λ Y, @close_kres_other K i j o Hij Hoi Hoj Hoo Y) as Kt.
    pose proof (close_ctrs_i K i j o Hij Hoi Hoj Hoo) as Ci.
    pose proof (close_ctrs_j K i j o Hij Hoi Hoj Hoo) as Cjj.
    pose proof (close_ctrs_other K i j o Hij Hoi Hoj Hoo) as Ct.
    pose proof (lookup_kclose K i j o Hij Hoi Hoj Hoo) as HK'.
    rewrite ftick_none in HE1, HE2.
    exists (delete o (delete (edual o) A)).
    unfold lf_next. cbn [own_next s_K s_q].
    assert (HdK : ∀ o0, o0 ∈ dom (ktick i j ∅ (delete o (delete (edual o) K))) ↔
                        o0 ∈ dom K ∧ ¬ (o0 = o ∨ o0 = edual o)).
    { apply (dom_kclose K i j o Hij Hoi Hoj Hoo). }
    assert (HdA' : dom (delete o (delete (edual o) A)) = dom (ktick i j ∅ (delete o (delete (edual o) K)))).
    { apply set_eq. intros o0. rewrite HdK, !dom_delete_L, dA.
      rewrite !elem_of_difference, !elem_of_singleton. split.
      + intros [[H0 H5] H6]. split; [done|]. intros [?|?]; contradiction.
      + intros [H0 Hn]. split_and!; [done|intros ->; apply Hn; auto|intros ->; apply Hn; auto]. }
    apply (soup_build _ _ _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Htj He1]].
      + split; [|exact (s_ty Hs j f Hf)].
        rewrite (kenv_of _ _ j (mtick (delete (edual o) (kenv A K j)))); [|exact HdA'| |].
        * eapply mat_cost_E_live; [|exact HE2|exact Hlv]. cbn; lia.
        * by rewrite Kj, mproj_mtick, mproj_delete, Pj.
        * by rewrite Cjj, mctr_mtick, mctr_delete, Cj.
      + apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
        * split; [|exact (s_ty Hs i e He)].
          rewrite (kenv_of _ _ i (mtick (delete o (kenv A K i)))); [|exact HdA'| |].
          -- eapply mat_cost_E_live; [|exact HE1|exact Hlv]. cbn; lia.
          -- by rewrite Ki, mproj_mtick, mproj_delete, Pj.
          -- by rewrite Ci, mctr_mtick, mctr_delete, Cj.
        * rewrite (kenv_same K A); [|by apply Kt|by apply Ct].
          split; [exact (s_other _ _ Hlv _ _ _ _ _ _ _ _ Hs t e1 He1)|exact (s_ty Hs t e1 He1)].
    - apply map_eq. intros o0. rewrite !lookup_fmap, HK'.
      pose proof (s_pts _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp.
      case_decide as Hc.
      + destruct Hc as [-> | ->]; [by rewrite lookup_delete_eq|by rewrite lookup_delete_ne, lookup_delete_eq].
      + rewrite !lookup_delete_ne by (intros ?; subst; apply Hc; auto).
        rewrite Hp. destruct (K !! o0); simpl; [|done]. by own_cases.
    - intros o0 h0 Ho0. rewrite HK' in Ho0. case_decide; [done|].
      apply fmap_Some in Ho0 as (h1 & Ho1 & ->). pose proof (s_threads _ _ _ _ _ _ _ _ _ Hs o0 h1 Ho1).
      rewrite !lookup_insert_is_Some'. own_cases; simpl; auto.
    - intros o0 Ho0. apply HdK in Ho0 as [Ho0 Hne].
      destruct (s_closed _ _ _ _ _ _ Hs o0 Ho0) as [Hc0|Hr]; [left|right].
      + apply elem_of_difference. split; [exact Hc0|]. rewrite elem_of_singleton.
        intros Hc. destruct (ech_eq _ _ Hc) as [Hc'|Hc']; apply Hne; [left; done|right; rewrite Hc'; symmetry; apply edual_edual].
      + apply (krel_frame (dom K) _ A); [done| |].
        * intros Hx. apply HdK in Hx as [Hx _]. done.
        * rewrite !lookup_delete_ne; [done|intros ?; subst; apply Hne; auto|intros ?; subst; apply Hne; auto].
    - intros o0 Ho0 Hc0. apply HdK in Ho0 as [Ho0 Hne]. apply HdK.
      split; [apply (s_pair _ _ _ _ _ _ Hs o0 Ho0); set_solver|].
      intros [Hc|Hc]; apply Hne; [right; by rewrite <-Hc, edual_edual|left; by apply edual_inj].
    - intros o0 S1 x1 S2 x2 H3 H4. apply lookup_delete_Some in H3 as [_ H3]. apply lookup_delete_Some in H3 as [_ H3].
      apply lookup_delete_Some in H4 as [_ H4]. apply lookup_delete_Some in H4 as [_ H4].
      exact (s_sdual _ _ _ _ _ _ Hs o0 S1 x1 S2 x2 H3 H4).
    - intros o0 P1 y1 P2 y2 H3 H4. apply lookup_delete_Some in H3 as [_ H3]. apply lookup_delete_Some in H3 as [_ H3].
      apply lookup_delete_Some in H4 as [_ H4]. apply lookup_delete_Some in H4 as [_ H4].
      exact (s_pdual _ _ _ _ _ _ Hs o0 P1 y1 P2 y2 H3 H4).
    - apply kfin_ktick, kfin_delete, kfin_delete. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_ktick, kcap_ok_delete, kcap_ok_delete. exact (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs).
    - apply ktsum_ok_ktick, ktsum_ok_delete, ktsum_ok_delete. exact (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs).
  Qed.

  (** P-Act-Choice. *)
  Lemma step_choice tc i j e e' f f' o b :
    i ≠ j → Mq !! i = Some e → Mq !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    ∃ A', soup_inv lv W ∅ T
      (lf_next tc (LFState (C, Mq) K Ws) (EvSync i j (SSel o b)) (C, <[j := f']> (<[i := e']> Mq))) A' U.
  Proof.
    intros Hij He Hf Hst Hst'.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HEi.
    pose proof (s_obl _ _ _ _ _ _ _ _ _ Hs j f _ f' Hf Hst') as HEj.
    cbn [MEobl_r] in HEi, HEj. unfold mo_select_r in HEi. unfold mo_branch_r in HEj.
    destruct HEi as (S0 & x & [fi mi] & S1 & S2 & Ho & Hu & _ & HE1).
    destruct HEj as (S0' & x' & [fj mj] & S1' & S2' & Ho' & Hu' & _ & HE2).
    apply lookup_th in Ho as [Ho Hoc]. apply lookup_th in Ho' as [Ho' Hoc'].
    destruct (owner_of i o _ Ho) as (hi & Khi & Ehi).
    destruct (owner_of j (edual o) _ Ho') as (hj & Khj & Ehj).
    pose proof (inA _ _ _ Ho) as HA. pose proof (inA _ _ _ Ho') as HA'.
    destruct (s_sdual _ _ _ _ _ _ Hs o S0 x S0' x' HA HA') as [-> Hsd].
    destruct (sdual_plus_both _ _ _ _ _ _ Hsd Hu Hu') as [Hd1 Hd2].
    pose proof (s_pdual _ _ _ _ _ _ Hs o S0 x S0' (pt_dual x) HA HA') as Hpd.
    destruct (pdual_plus _ _ _ _ _ _ Hpd Hu Hu') as [Hq1 Hq2].
    pose proof (s_kpt _ _ _ _ _ _ Hs o S0 x HA) as Hkx. cbn [s_K] in Hkx.
    pose proof (s_kpt _ _ _ _ _ _ Hs (edual o) S0' (pt_dual x) HA') as Hkx'. cbn [s_K] in Hkx'.
    assert (HMi : ∀ o1, o1 ∈ (∅ : gset cend) → ∃ h, K !! o1 = Some h ∧ h.(h_th) = i ∧ o1 ≠ o)
      by (intros o1 Ho1; by apply elem_of_empty in Ho1).
    assert (Hoo : o ≠ edual o) by (destruct o; discriminate).
    rewrite ftick_none in HE1, HE2.
    set (y := sel_pt x b). set (y' := bra_pt (pt_dual x) b).
    exists (<[o := (bsel b S1 S2, y)]> (<[edual o := (bsel b S1' S2', y')]> A)).
    unfold lf_next. cbn [own_next s_K s_q]. rewrite Hkx, Hkx'. fold y y'.
    assert (Hoi : ∃ h, K !! o = Some h ∧ h.(h_th) = i) by eauto.
    assert (Hoj : ∃ h, K !! edual o = Some h ∧ h.(h_th) = j) by eauto.
    pose proof (λ Y, @sync_kres_i' K i j o y y' ∅ Hij Hoi Hoj HMi Hoo Y) as Ki'.
    pose proof (λ Y, @sync_kres_j' K i j o y y' ∅ Hij Hoi Hoj HMi Hoo Y) as Kj'.
    pose proof (λ Y, @sync_kres_other K i j o y y' ∅ Hij Hoi Hoj HMi Hoo Y) as Kt.
    pose proof (sync_ctrs_i K i j o y y' ∅ Hij Hoi Hoj HMi Hoo) as Ci.
    pose proof (sync_ctrs_j K i j o y y' ∅ Hij Hoi Hoj HMi Hoo) as Cjj.
    pose proof (sync_ctrs_other K i j o y y' ∅ Hij Hoi Hoj HMi Hoo) as Ct.
    rewrite mrem_empty in Ci. rewrite fhand_empty, map_union_empty in Cjj.
    pose proof (lookup_ksync K i j o y y' ∅) as HK'.
    assert (HdK : dom (ksync i j o y y' ∅ K) = dom K).
    { apply set_eq. intros o0. rewrite !elem_of_dom, HK'.
      destruct (decide (o0 = o)) as [->|]; [split; intros _; [by eexists|done]|].
      destruct (decide (o0 = edual o)) as [->|]; [split; intros _; [by eexists|done]|].
      by rewrite fmap_is_Some. }
    assert (HdA' : dom (<[o := (bsel b S1 S2, y)]> (<[edual o := (bsel b S1' S2', y')]> A)) =
                   dom (ksync i j o y y' ∅ K)).
    { rewrite HdK, !dom_insert_L, dA. apply elem_of_dom_2 in Khi, Khj. clear - Khi Khj. set_solver. }
    assert (HCh : ∀ o0, o0 ∈ ({[o]} ∪ {[edual o]} : gset cend) ↔ edual o0 ∈ ({[o]} ∪ {[edual o]} : gset cend)).
    { intros o0. rewrite !elem_of_union, !elem_of_singleton. split.
      - intros [-> | ->]; [right|left]; [done|apply edual_edual].
      - intros [H|H]; [right; by rewrite <-H, edual_edual|left; by apply edual_inj]. }
    apply (soup_build _ _ _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Htj He1]].
      + split; [|exact (s_ty Hs j f Hf)].
        rewrite (kenv_of _ _ j (<[edual o := ((bsel b S1' S2', y'), (mj.1, mj))]> (mtick (kenv A K j)))); [|exact HdA'| |].
        * eapply mat_cost_E_live; [|exact HE2|exact Hlv]. cbn; lia.
        * rewrite Kj', mres_empty, map_union_empty, mproj_insert, mproj_mtick, Pj. done.
        * rewrite Cjj, mctr_insert, mctr_mtick, Cj. by rewrite (refill_some _ _ _ _ Hoc').
      + apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
        * split; [|exact (s_ty Hs i e He)].
          rewrite (kenv_of _ _ i (<[o := ((bsel b S1 S2, y), (mi.1, mi))]> (mtick (kenv A K i)))); [|exact HdA'| |].
          -- eapply mat_cost_E_live; [|exact HE1|exact Hlv]. cbn; lia.
          -- rewrite Ki', mrem_empty, mproj_insert, mproj_mtick, Pj. done.
          -- rewrite Ci, mctr_insert, mctr_mtick, Cj. by rewrite (refill_some _ _ _ _ Hoc).
        * rewrite (kenv_same K A); [|by apply Kt|by apply Ct].
          split; [exact (s_other _ _ Hlv _ _ _ _ _ _ _ _ Hs t e1 He1)|exact (s_ty Hs t e1 He1)].
    - apply map_eq. intros o0. rewrite !lookup_fmap, HK'.
      pose proof (s_pts _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp.
      destruct (decide (o0 = o)) as [->|]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done.
      destruct (decide (o0 = edual o)) as [->|]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. rewrite Hp.
      destruct (K !! o0); simpl; [|done]. by own_cases.
    - intros o0 h0 Ho0. rewrite HK' in Ho0. rewrite !lookup_insert_is_Some'.
      destruct (decide (o0 = o)); [simplify_eq; simpl; by right; left|].
      destruct (decide (o0 = edual o)); [simplify_eq; simpl; by left|].
      apply fmap_Some in Ho0 as (h1 & Ho1 & ->). pose proof (s_threads _ _ _ _ _ _ _ _ _ Hs o0 h1 Ho1).
      own_cases; simpl; auto.
    - intros o0 Ho0. rewrite HdK in Ho0 |- *. destruct (s_closed _ _ _ _ _ _ Hs o0 Ho0) as [?|Hr]; [by left|right].
      destruct (krel_ne _ _ _ o Hr (elem_of_dom_2 _ _ _ Khi) (elem_of_dom_2 _ _ _ Khj)) as [N1 N2].
      apply (krel_frame (dom K) _ A); [done|by intros|]. by rewrite !lookup_insert_ne by congruence.
    - intros o0. rewrite HdK. apply (s_pair _ _ _ _ _ _ Hs).
    - intros o0 S5 x5 S6 x6 H3 H4.
      refine (pair_frame (λ _ (v v' : sty * point), v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) _ _
        ({[o]} ∪ {[edual o]}) HCh _ _ _ o0 (S5, x5) (S6, x6) H3 H4).
      + intros o1 Ho1. rewrite !lookup_insert_ne by (clear - Ho1; set_solver). done.
      + intros o1 [S7 x7] [S8 x8] H5 H6. exact (s_sdual _ _ _ _ _ _ Hs o1 S7 x7 S8 x8 H5 H6).
      + assert (y' = pt_dual y) as Hy.
        { unfold y, y', sel_pt, bra_pt. by rewrite pt_field_dual, pt_dual_dual. }
        intros o1 [S7 x7] [S8 x8] Ho1 H5 H6. simpl.
        apply elem_of_union in Ho1 as [Ho1|Ho1]; apply elem_of_singleton in Ho1 as ->.
        * rewrite lookup_insert_eq in H5. rewrite lookup_insert_ne, lookup_insert_eq in H6 by done.
          simplify_eq. split; [done|by apply sdual_bsel].
        * rewrite edual_edual, lookup_insert_eq in H6. rewrite lookup_insert_ne, lookup_insert_eq in H5 by done.
          simplify_eq. split; [by rewrite Hy, pt_dual_dual|by apply sdual_sym, sdual_bsel].
    - intros o0 Q1 z1 Q2 z2 H3 H4.
      refine (pair_frame (λ _ (v v' : sty * point), ssub (dual v.1) v'.1) _ _ ({[o]} ∪ {[edual o]}) HCh _ _ _
        o0 (Q1, z1) (Q2, z2) H3 H4).
      + intros o1 Ho1. rewrite !lookup_insert_ne by (clear - Ho1; set_solver). done.
      + intros o1 [Q5 z5] [Q6 z6] H5 H6. exact (s_pdual _ _ _ _ _ _ Hs o1 Q5 z5 Q6 z6 H5 H6).
      + intros o1 [Q5 z5] [Q6 z6] Ho1 H5 H6. simpl.
        apply elem_of_union in Ho1 as [Ho1|Ho1]; apply elem_of_singleton in Ho1 as ->.
        * rewrite lookup_insert_eq in H5. rewrite lookup_insert_ne, lookup_insert_eq in H6 by done.
          simplify_eq. by destruct b.
        * rewrite edual_edual, lookup_insert_eq in H6. rewrite lookup_insert_ne, lookup_insert_eq in H5 by done.
          simplify_eq. apply pdual_sym. by destruct b.
    - apply kfin_ksync; [exact (sp_fin _ _ _ _ _ _ _ _ Hs)|exact (s_kcfin _ _ _ _ _ _ Hs)].
    - apply kcap_ok_ksync; [exact (s_kcap_ok _ _ _ _ _ _ _ _ _ Hs)|by apply elem_of_dom_2 in Khi|by apply elem_of_dom_2 in Khj].
    - apply ktsum_ok_ksync; [exact (s_ktsum_ok _ _ _ _ _ _ _ _ _ Hs)|by apply elem_of_dom_2 in Khi|by apply elem_of_dom_2 in Khj].
  Qed.
End sync.
