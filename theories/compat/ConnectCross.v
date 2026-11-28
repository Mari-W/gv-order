(** * P-Connect, messages across the cut (stage S4)

    The step clause of the composite for a message on a cut channel,
    over the clauses of the two components, in the context of
    compat/ConnectSteps.v. The cut is re-split by compat/ConnectMsg.v. *)

From GV Require Export compat.ConnectSteps compat.ConnectMsg compat.ConnectMsgM.
From GV Require Import compat.Blind.

(** A payload moves to the receiver's type: ≈ after erasure at mode
    None, lowered credits at mode [Some N]. *)
Lemma payload_move κ cm jj W Ψ m U U' x w :
  teq (ty_df U') (ty_df U) → (∀ N, cm = Some N → crT U U') →
  Vm κ cm jj W Ψ (payload_at m U x) w → Vm κ cm jj W Ψ (payload_at m U' x) w.
Proof.
  intros Ht Hc Hv. destruct cm as [N|].
  - exact (Vm_payload_crT κ N m U U' x jj W Ψ w (Hc N eq_refl) Hv).
  - apply Vm_none_rel. apply Vm_none_rel in Hv.
    apply (proj2 (Vrel_teq κ _ _ _ _ _ _ (teq_payload m U U' x Ht))). done.
Qed.

Section cross.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ψ1 ΨC Ψ2 ΨD : menv) (q1 q2 : proc) (CC : cctx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2).
  Local Abbreviation Σ1 := (mproj Ψ1).
  Local Abbreviation ΣC := (mproj ΨC).
  Local Abbreviation Σ2 := (mproj Ψ2).
  Local Abbreviation ΣD := (mproj ΨD).
  Let HT := cc_HT CC. Let Hc := cc_Hc CC. Let Hm := cc_Hm CC.
  Let H1 := cc_H1 CC. Let H2 := cc_H2 CC. Let L := cc_L CC.
  Let X1P := cc_X1P CC. Let X2P := cc_X2P CC.
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation pc := (pconn q1 q2 K).

  Local Lemma Hq1e' M1 : soup M1 = q1.2 → erase (q1.1, M1) = q1.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q1. Qed.
  Local Lemma Hq2e' M2 : soup M2 = q2.2 → erase (q2.1, M2) = q2.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q2. Qed.

  Local Lemma at_cost_lvl {X : mprel} (XP : ∀ W Ψ T p, X W Ψ T p → Pm κ cm n W Ψ T p) c Ψ T' p j :
    mat_cost_P n c (Pm κ cm) X W1 Ψ T' p → ole (oadd j c) n → Pm κ cm j W1 Ψ T' p.
  Proof.
    intros [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hcz].
    - eapply Pm_down; [exact Hj|by apply XP, A0].
    - by apply A1.
  Qed.

  Local Lemma at_cost_V_lvl c Ψ U v j :
    mat_cost_V n c (Vm κ cm) (Vm κ cm n) W1 Ψ U v → ole (oadd j c) n → Vm κ cm j W1 Ψ U v.
  Proof.
    intros [A0 A1] Hj. destruct (decide (c = 0)) as [->|Hcz].
    - eapply Vm_down; [exact Hj|by apply A0].
    - apply A1; [done|exact (oadd_lt _ _ _ Hcz Hj)|by left].
  Qed.

  Local Lemma soup_two M1 M2 i j e' f' :
    M1 ##ₘ M2 → is_Some (M1 !! i) → is_Some (M2 !! j) →
    soup (<[j := f']> (<[i := e']> (M1 ∪ M2))) = soup (<[i := e']> M1) ⊎ soup (<[j := f']> M2).
  Proof.
    intros Hd [e Hi] [f Hj].
    assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    assert (M1 !! j = None) as Hj1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_l, insert_union_r by (by rewrite lookup_insert_ne by (intros ->; congruence)).
    rewrite soup_union; [done|]. apply map_disjoint_insert_l. split; [by rewrite lookup_insert_ne by (intros ->; congruence)|].
    apply map_disjoint_insert_r. split; [done|done].
  Qed.

  Local Lemma mlk (A B : menv) o sx fm : (A ∪ B) !! o = Some (sx, fm) → (mproj A ∪ mproj B) !! o = Some sx.
  Proof. intros H. rewrite <-mproj_union. apply lookup_mproj_Some. eauto. Qed.

  Local Lemma mlk_side (A B : menv) o en : (A ∪ B) !! o = Some en → ech o ∉ chans_of (mproj A) → B !! o = Some en.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]]; [|done]. exfalso. apply Hn.
    apply elem_of_chans_of. rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma cut_mpair o enC enD : ΨC !! o = Some enC → ΨD !! edual o = Some enD →
    ∀ N, cm = Some N → mpair N enC enD.
  Proof. intros HC HD N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & _). exact (Hcut o enC enD HC HD). Qed.

  (** A message across the cut, p1 sending. *)
  Lemma tau_msg12 M1 M2 i j o w e e' f f' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    M1 !! i = Some e → M2 !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T
      (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi Hj He Hf.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD.
    destruct H1 as (_ & _ & (_ & S1s & _)). destruct H2 as (_ & _ & (_ & _ & S2r & _)).
    assert (ech o ∉ q1.1 → mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 (Ψ1 ∪ ΨC) T q1 o w
      (erase (q1.1 ∖ sentc (SSend o w), <[i := e']> M1))) as C1.
    { intros Hn. eapply (S1s _ _ _ _ _ (Hq1e' M1 HM1)). eapply p_act_session; [exact Hi|exact He|simpl; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q2.1 → mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 (Ψ2 ∪ ΨD) TUnit q2 (edual o) w
      (erase (q2.1 ∖ sentc (SRecv (edual o) w), <[j := f']> M2))) as C2.
    { intros Hn. eapply (S2r _ _ _ _ _ (Hq2e' M2 HM2)). eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct C2 as (S0 & x & fm & ? & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD, ech_edual in Hl.
      clear -Ho Hl HC1. cc_set_solver. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct C1 as (S0 & x & fm & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union in Hl. clear -Ho Hl HC2. cc_set_solver. }
    destruct C1 as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ψe & L1 & U1 & Dvr & Edel & HΘe & Hss & HΨo & HΨe & Hcnt & AV & AP); [done|].
    destruct C2 as (S0' & x' & fm' & m' & U' & Sc' & L2 & U2 & AR); [done|].
    pose proof (mlk _ _ _ _ _ L1) as L1s. pose proof (mlk _ _ _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { destruct (lookup_union_cases _ _ _ _ L1s) as [Lc|[_ Lc]]; [|by apply elem_of_dom_2, elem_of_chans_of in Lc].
      exfalso. apply elem_of_dom_2, elem_of_chans_of in Lc. apply elem_of_dom_2, elem_of_chans_of in L2s.
      rewrite chans_of_union, HKD, ech_edual in L2s. clear -Lc L2s H12 H1C. cc_set_solver. }
    assert (ΨC !! o = Some ((S0, x), fm)) as Lc.
    { apply (mlk_side Ψ1). done. intros Hin. clear -Hin HoK H1C. cc_set_solver. }
    assert (ΨD !! edual o = Some ((S0', x'), fm')) as Ld.
    { apply (mlk_side Ψ2). done. rewrite ech_edual. intros Hin. clear -Hin HoK H2C. cc_set_solver. }
    assert (ΣC !! o = Some (S0, x)) as Lcs by (apply lookup_mproj_Some; eauto).
    assert (ΣD !! edual o = Some (S0', x')) as Lds by (apply lookup_mproj_Some; eauto).
    destruct (proj2 Hcut _ _ _ Lcs) as (S0'' & Ld' & Hdu). rewrite Lds in Ld'. injection Ld' as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hdu U1) as (U'' & S'' & U2' & Hteq & HdS).
    rewrite U2 in U2'. injection U2' as -> <- <-.
    assert (∀ N, cm = Some N → crT U U' ∧ ssub (dual Sc) Sc') as Hpd.
    { intros N Ecm. destruct (cut_mpair o _ _ Lc Ld N Ecm) as [_ Hp]. simpl in Hp.
      destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U1 U2) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    assert (Ψv ##ₘ Ψr) as Dvr' by done.
    assert (delete o (Σ1 ∪ ΣC) = mproj Ψv ∪ mproj Ψr) as Edel' by (by rewrite <-mproj_union, <-mproj_union, <-Edel, mproj_delete).
    pose proof Hss as HssM. rewrite mproj_union in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q1.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ jj Hjj.
    destruct (oadd_le_part jj _ _ _ Hjj) as [Hjg Hjt].
    assert (Vm κ cm jj W1 Ψout (payload_at m U' x‾) w) as HV.
    { rewrite payload_at_dual. eapply payload_move; [exact Hteq|intros N Ecm; by destruct (Hpd N Ecm)|].
      eapply at_cost_V_lvl; [exact AV|exact Hjg]. }
    pose proof (msg_recv_ok Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
    pose proof (msg_recv_disj Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hdj.
    assert (cnt cm (λ _, ssub (dual Sc) Sc')) as Hdu'.
    { apply cnt_intro. intros N Ecm. by destruct (Hpd N Ecm). }
    assert (mconn cm Ψ1 ΨC q1.1 Ψ2 ΨD q2.1) as Hm' by exact Hm.
    pose proof (msgm_recv_ok cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm' o ((S0, x), fm) ((S0', x‾), fm') Lc Ld Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hrok.
    assert (cnt cm (λ N, mwf Ψout ∧ mrecv_ok N (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ2 ∪ ΨD)) Ψout)) as Hrw.
    { apply cnt_intro. intros N Ecm. split; [by destruct (cnt_elim _ _ _ Ecm Hcnt) as (_ & _ & ? & _)|].
      exact (cnt_elim _ _ _ Ecm Hrok). }
    assert (mproj (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ2 ∪ ΨD)) = <[edual o := (Sc', (x⁺)‾)]> (Σ2 ∪ ΣD)) as EE2
      by (by rewrite mproj_insert, mproj_union).
    pose proof (AR jj Ψout Hjt) as P2.
    rewrite EE2, HΨo in P2. specialize (P2 ltac:(by rewrite <-dom_mproj, HΨo) Hok Hrw HV).
    unfold erase in P2. simpl in P2. rewrite difference_empty_L in P2.
    assert (Pm κ cm jj W1 (<[o := ((Sc, x⁺), (fm.2, fm.2))]> (Ψr ∪ Ψe)) T (erase (q1.1 ∖ set_map ech (dom (mproj Ψv) ∪ dom Θe), <[i := e']> M1))) as P1.
    { assert (fends w = dom (mproj Ψv) ∪ dom Θe) as HMv by (by rewrite <-(Vm_exact κ _ _ _ _ _ _ HV), <-dom_mproj, HΨo, dom_union_L).
      simpl in AP. unfold fchans in AP. rewrite HMv in AP. eapply (at_cost_lvl X1P); [exact AP|exact Hjg]. }
    pose proof (msg_conn Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hc'.
    pose proof (msg_iface Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hif.
    pose proof (msg_chans Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o S0 x Lcs (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hch.
    pose proof (msgm_cut cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm' o ((S0, x), fm) ((S0', x‾), fm') Lc Ld Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hcut'.
    pose proof (msgm_iface cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm' o ((S0, x), fm) ((S0', x‾), fm') Lc Ld Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hifm.
    simpl in Hcut', Hifm.
    set (E1m := <[o := ((Sc, x⁺), (fm.2, fm.2))]> (Ψr ∪ Ψe)) in *.
    set (E2m := mrecv_env (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ2 ∪ ΨD)) Ψout) in *.
    assert (mproj E1m = <[o := (Sc, x⁺)]> (mproj Ψr ∪ Σe)) as EE1m by (by unfold E1m; rewrite mproj_insert, mproj_union, HΨe).
    assert (mproj E2m = recv_env (<[edual o := (Sc', (x⁺)‾)]> (Σ2 ∪ ΣD)) (mproj Ψv ∪ Θe)) as EE2m
      by (by unfold E2m; rewrite mproj_mrecv_env, EE2, HΨo).
    rewrite <-(mfin_fout (Σ1 ∪ Σ2) E1m) in P1. rewrite <-(mfin_fout (Σ1 ∪ Σ2) E2m) in P2.
    assert (mconn cm (mfin (Σ1 ∪ Σ2) E1m) (mfout (Σ1 ∪ Σ2) E1m) (q1.1 ∖ set_map ech (dom (mproj Ψv) ∪ dom Θe))
      (mfin (Σ1 ∪ Σ2) E2m) (mfout (Σ1 ∪ Σ2) E2m) (q2.1 ∪ recv_back (<[edual o := (Sc', (x⁺)‾)]> (Σ2 ∪ ΣD)) (mproj Ψv ∪ Θe))) as Hcm.
    { split; [by rewrite !mproj_mfin, !mproj_mfout, EE1m, EE2m|done]. }
    pose proof (L jj (sync_lt κ jj n Hjj) _ _ _ _ _ _ P1 P2 Hcm) as HL.
    apply (Pm_crel κ cm jj W1 _ (Ψ1 ∪ Ψ2) T _ HT) in HL; [|apply Hifm; by rewrite mproj_union, !mproj_mfin, EE1m, EE2m].
    refine (eq_rect _ (λ p, Pm κ cm jj W1 (Ψ1 ∪ Ψ2) T p) HL _ _).
    unfold pconn, erase. simpl. f_equal; [|symmetry; apply soup_two; eauto].
    rewrite mproj_mfout, EE1m, Hch. clear. cc_set_solver.
  Qed.
  (** A message across the cut, p2 sending. *)
  Lemma tau_msg21 M1 M2 i j o w e e' f f' :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 →
    M2 !! i = Some e → M1 !! j = Some f →
    tstep e (LSess (SSend o w)) e' → tstep f (LSess (SRecv (edual o) w)) f' →
    mat_cost_P n (c_give κ + c_take κ) (Pm κ cm) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T
      (erase (q1.1 ∪ q2.1 ∪ K, <[j := f']> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi Hj He Hf.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD. pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs.
    pose proof (mconn_sym _ _ _ _ _ _ _ Hm) as Hms.
    destruct H1 as (_ & _ & (_ & _ & S1r & _)). destruct H2 as (_ & _ & (_ & S2s & _)).
    assert (ech o ∉ q2.1 → mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 (Ψ2 ∪ ΨD) TUnit q2 o w
      (erase (q2.1 ∖ sentc (SSend o w), <[i := e']> M2))) as C2.
    { intros Hn. eapply (S2s _ _ _ _ _ (Hq2e' M2 HM2)). eapply p_act_session; [exact Hi|exact He|simpl; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q1.1 → mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 (Ψ1 ∪ ΨC) T q1 (edual o) w
      (erase (q1.1 ∖ sentc (SRecv (edual o) w), <[j := f']> M1))) as C1.
    { intros Hn. eapply (S1r _ _ _ _ _ (Hq1e' M1 HM1)). eapply p_act_session; [exact Hj|exact Hf|simpl; rewrite ech_edual; clear -Hn; cc_set_solver]. }
    assert (ech o ∉ q2.1) as Hn2.
    { intros Ho. destruct C1 as (S0 & x & fm & ? & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, ech_edual in Hl.
      clear -Ho Hl HC2. cc_set_solver. }
    assert (ech o ∉ q1.1) as Hn1.
    { intros Ho. destruct C2 as (S0 & x & fm & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hl & _); [clear -Ho HCC; cc_set_solver|].
      apply mlk in Hl. apply elem_of_dom_2, elem_of_chans_of in Hl. rewrite chans_of_union, HKD in Hl. clear -Ho Hl HC1. cc_set_solver. }
    destruct C2 as (S0 & x & fm & m & U & Sc & Ψv & Ψr & Θe & Σe & Ψout & Ψe & L2 & U2 & Dvr & Edel & HΘe & Hss & HΨo & HΨe & Hcnt & AV & AP); [done|].
    destruct C1 as (S0' & x' & fm' & m' & U' & Sc' & L1 & U1 & AR); [done|].
    pose proof (mlk _ _ _ _ _ L1) as L1s. pose proof (mlk _ _ _ _ _ L2) as L2s.
    assert (ech o ∈ K) as HoK.
    { destruct (lookup_union_cases _ _ _ _ L2s) as [Lc|[_ Lc]]; [|by apply elem_of_dom_2, elem_of_chans_of in Lc; rewrite HKD in Lc].
      exfalso. apply elem_of_dom_2, elem_of_chans_of in Lc. apply elem_of_dom_2, elem_of_chans_of in L1s.
      rewrite chans_of_union, ech_edual in L1s. clear -Lc L1s H12 H2C. cc_set_solver. }
    assert (ΨD !! o = Some ((S0, x), fm)) as Ld.
    { apply (mlk_side Ψ2). done. intros Hin. clear -Hin HoK H2C. cc_set_solver. }
    assert (ΨC !! edual o = Some ((S0', x'), fm')) as Lc.
    { apply (mlk_side Ψ1). done. rewrite ech_edual. intros Hin. clear -Hin HoK H1C. cc_set_solver. }
    assert (ΣD !! o = Some (S0, x)) as Lds by (apply lookup_mproj_Some; eauto).
    assert (ΣC !! edual o = Some (S0', x')) as Lcs by (apply lookup_mproj_Some; eauto).
    destruct (proj2 (cut_dual_sym _ _ HfC Hcut) _ _ _ Lds) as (S0'' & Lc' & Hdu). rewrite Lcs in Lc'. injection Lc' as <- ->.
    destruct (sdual_snd _ _ _ _ _ Hdu U2) as (U'' & S'' & U1' & Hteq & HdS).
    rewrite U1 in U1'. injection U1' as -> <- <-.
    assert (∀ N, cm = Some N → crT U U' ∧ ssub (dual Sc) Sc') as Hpd.
    { intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hms)) as (Hcut2 & _).
      destruct (Hcut2 o _ _ Ld Lc) as [_ Hp]. simpl in Hp.
      destruct (pdual_snd _ _ _ _ _ _ _ _ Hp U2 U1) as (_ & ? & ?). done. }
    rewrite (pt_dual_shift 1 x) in AR.
    assert (delete o (Σ2 ∪ ΣD) = mproj Ψv ∪ mproj Ψr) as Edel' by (by rewrite <-mproj_union, <-mproj_union, <-Edel, mproj_delete).
    pose proof Hss as HssM. rewrite mproj_union in Hss.
    assert (∀ o', o' ∈ dom Θe → ech o' ∈ q2.1) as HΘe' by (intros o' Ho'; by apply HΘe).
    split; [intros Hz; pose proof (c_take_pos κ) as Ht; lia|]. intros _ jj Hjj.
    destruct (oadd_le_part jj _ _ _ Hjj) as [Hjg Hjt].
    assert (Vm κ cm jj W1 Ψout (payload_at m U' x‾) w) as HV.
    { rewrite payload_at_dual. eapply payload_move; [exact Hteq|intros N Ecm; by destruct (Hpd N Ecm)|].
      eapply at_cost_V_lvl; [exact AV|exact Hjg]. }
    pose proof (msg_recv_ok Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hok.
    pose proof (msg_recv_disj Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hdj.
    assert (cnt cm (λ _, ssub (dual Sc) Sc')) as Hdu'.
    { apply cnt_intro. intros N Ecm. by destruct (Hpd N Ecm). }
    pose proof (msgm_recv_ok cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o ((S0, x), fm) ((S0', x‾), fm') Ld Lc Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hrok.
    assert (cnt cm (λ N, mwf Ψout ∧ mrecv_ok N (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ1 ∪ ΨC)) Ψout)) as Hrw.
    { apply cnt_intro. intros N Ecm. split; [by destruct (cnt_elim _ _ _ Ecm Hcnt) as (_ & _ & ? & _)|].
      exact (cnt_elim _ _ _ Ecm Hrok). }
    assert (mproj (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ1 ∪ ΨC)) = <[edual o := (Sc', (x⁺)‾)]> (Σ1 ∪ ΣC)) as EE2
      by (by rewrite mproj_insert, mproj_union).
    pose proof (AR jj Ψout Hjt) as P1.
    rewrite EE2, HΨo in P1. specialize (P1 ltac:(by rewrite <-dom_mproj, HΨo) Hok Hrw HV).
    unfold erase in P1. simpl in P1. rewrite difference_empty_L in P1.
    assert (Pm κ cm jj W1 (<[o := ((Sc, x⁺), (fm.2, fm.2))]> (Ψr ∪ Ψe)) TUnit (erase (q2.1 ∖ set_map ech (dom (mproj Ψv) ∪ dom Θe), <[i := e']> M2))) as P2.
    { assert (fends w = dom (mproj Ψv) ∪ dom Θe) as HMv by (by rewrite <-(Vm_exact κ _ _ _ _ _ _ HV), <-dom_mproj, HΨo, dom_union_L).
      simpl in AP. unfold fchans in AP. rewrite HMv in AP. eapply (at_cost_lvl X2P); [exact AP|exact Hjg]. }
    pose proof (msg_conn Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hc'.
    pose proof (msg_iface Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hif.
    pose proof (msg_chans Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o S0 x Lds (mproj Ψv) (mproj Ψr) Θe Σe (proj1 (mdisj _ _) Dvr) Edel' HΘe' Hss Sc Sc' (x⁺) HdS) as Hch.
    pose proof (msgm_cut cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o ((S0, x), fm) ((S0', x‾), fm') Ld Lc Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hcut'.
    pose proof (msgm_iface cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o ((S0, x), fm) ((S0', x‾), fm') Ld Lc Ψv Ψr Dvr Edel Θe Σe HΘe' HssM Ψout Ψe HΨo HΨe Hcnt Sc Sc' (x⁺) Hdu') as Hifm.
    simpl in Hcut', Hifm.
    set (E1m := <[o := ((Sc, x⁺), (fm.2, fm.2))]> (Ψr ∪ Ψe)) in *.
    set (E2m := mrecv_env (<[edual o := ((Sc', (x⁺)‾), (fm'.2, fm'.2))]> (Ψ1 ∪ ΨC)) Ψout) in *.
    assert (mproj E1m = <[o := (Sc, x⁺)]> (mproj Ψr ∪ Σe)) as EE1m by (by unfold E1m; rewrite mproj_insert, mproj_union, HΨe).
    assert (mproj E2m = recv_env (<[edual o := (Sc', (x⁺)‾)]> (Σ1 ∪ ΣC)) (mproj Ψv ∪ Θe)) as EE2m
      by (by unfold E2m; rewrite mproj_mrecv_env, EE2, HΨo).
    rewrite <-(mfin_fout (Σ2 ∪ Σ1) E1m) in P2. rewrite <-(mfin_fout (Σ2 ∪ Σ1) E2m) in P1.
    assert (mconn cm (mfin (Σ2 ∪ Σ1) E2m) (mfout (Σ2 ∪ Σ1) E2m) (q1.1 ∪ recv_back (<[edual o := (Sc', (x⁺)‾)]> (Σ1 ∪ ΣC)) (mproj Ψv ∪ Θe))
      (mfin (Σ2 ∪ Σ1) E1m) (mfout (Σ2 ∪ Σ1) E1m) (q2.1 ∖ set_map ech (dom (mproj Ψv) ∪ dom Θe))) as Hcm.
    { apply mconn_sym. split; [by rewrite !mproj_mfin, !mproj_mfout, EE1m, EE2m|done]. }
    pose proof (L jj (sync_lt κ jj n Hjj) _ _ _ _ _ _ P1 P2 Hcm) as HL.
    assert (Ψ1 ∪ Ψ2 = Ψ2 ∪ Ψ1) as E12 by (apply map_union_comm, mdisj, chans_disj_map; clear -H12; cc_set_solver).
    assert (mfin (Σ2 ∪ Σ1) E2m ##ₘ mfin (Σ2 ∪ Σ1) E1m) as Dfin.
    { apply mdisj. rewrite !mproj_mfin, EE1m, EE2m. apply chans_disj_map. destruct Hc'.
      symmetry. exact cn_12. }
    rewrite map_union_comm in HL by done.
    apply (Pm_crel κ cm jj W1 _ (Ψ2 ∪ Ψ1) T _ HT) in HL; [|apply Hifm; by rewrite mproj_union, !mproj_mfin, EE1m, EE2m].
    rewrite <-E12 in HL.
    refine (eq_rect _ (λ p, Pm κ cm jj W1 (Ψ1 ∪ Ψ2) T p) HL _ _).
    assert (i ≠ j) as Hij by (intros ->; eapply (disj_lookup_n M1 M2); eassumption).
    pose proof Hc' as Hc3. destruct Hc3 as [_ _ Hcut3 _ _ _ _ _ _ _ _ _]. pose proof (cut_dual_chans _ _ Hcut3) as Hch'.
    unfold pconn, erase. simpl. f_equal.
    - rewrite mproj_mfout, EE2m, Hch', <-HKD.
      assert (q1.1 ∪ q2.1 ∪ chans_of ΣD = q2.1 ∪ q1.1 ∪ chans_of ΣD) as E by (clear; set_solver).
      rewrite E, Hch. clear. set_solver.
    - rewrite (insert_insert_ne _ j i) by done. rewrite (soup_two M1 M2 j i f' e'); [done|done|eauto|eauto].
  Qed.
End cross.
