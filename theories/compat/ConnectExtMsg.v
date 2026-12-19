(** * P-Connect, the clauses of the composite (on held ends)

    [pc_clauses]: the clauses of P for the composite q1 ∥ q2 over the cut,
    at one level, from the clauses of the two sides ([cctx]). P-Stop and
    P-Ready read the interface (compat/Connect.v), P-Held and [hready]
    are [hok_comp] and [hready_comp] (compat/ConnectTau.v), Q-Tau is
    [tau_all] (compat/ConnectLink.v), and the offers are those of the
    side of the offering thread (compat/ConnectExt.v, with the acting side
    q1 or q2). *)

From GV Require Export compat.ConnectExt.
From GV Require Import compat.Blind.

Section pc.
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma HT : tfree T.
  Proof. exact (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hn : olt ozero n.
  Proof. exact (cc_Hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma H1 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 Ξ1 T q1.
  Proof. exact (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma H2 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 Ξ2 TUnit q2.
  Proof. exact (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma KD : chans_of ΣD = K.
  Proof. exact (hc_KD _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Ec : mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2))) = Σ1 ∪ Σ2.
  Proof. exact (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hok1 N : cm = Some N → hok T q1 Ξ1.
  Proof. intros Hcm. pose proof H1 as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof H2 as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma fs2 : fside ∅ (mproj (hifc q2.1 Ξ2)) TUnit (erase q2).
  Proof. rewrite E2. exact (conn_fside2 _ _ _ _ _ _ (erase q2) ∅ TUnit tfree_unit eq_refl Hc). Qed.
  Local Lemma fs1 : fside ∅ (mproj (hifc q1.1 Ξ1)) T (erase q1).
  Proof. rewrite E1. exact (conn_fside1 _ _ _ _ _ _ (erase q1) ∅ T HT eq_refl Hc). Qed.

  Local Lemma P2n : Pm κ cm n W1 Ξ2 TUnit q2.
  Proof. exact (cc_HP2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC id ∅ q2 Ξ2 (fz_id _ _ _ _ fs2)). Qed.
  Local Lemma P1n : Pm κ cm n W1 Ξ1 T q1.
  Proof. exact (cc_HP1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC id ∅ q1 Ξ1 (fz_id _ _ _ _ fs1)). Qed.

  (** Composition with q1 acting. *)
  Local Lemma Comp1 c ΞA' qA' ΣA' ΣCA' ΣB' ΣDB' : mat_cost_P n c (Pm κ cm) X1 W1 ΞA' T qA' →
    hconn cm ΞA' qA' Ξ2 q2 ΣA' ΣCA' ΣB' ΣDB' →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (hforget (chans_of ΣCA') (ΞA' ∪ Ξ2)) T (qconn qA' q2 (chans_of ΣCA')).
  Proof.
    intros A Hc'.
    assert (fz cm ΞA' T qA' id ∅ qA' ΞA') as Hz1.
    { apply fz_id. rewrite (hc_E1 _ _ _ _ _ _ _ _ _ Hc').
      exact (conn_fside1 _ _ _ _ _ _ (erase qA') ∅ T HT eq_refl (hc_conn _ _ _ _ _ _ _ _ _ Hc')). }
    exact (comp1 κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 CC W1 c ΞA' qA' id qA' ΞA' id ∅ q2 Ξ2 ΣA' ΣCA' ΣB' ΣDB'
      (wext_refl _) A Hz1 (fz_id _ _ _ _ fs2) Hc').
  Qed.

  Local Lemma CompL1 j ΞA' qA' ΣA' ΣCA' ΣB' ΣDB' : olt j n → Pm κ cm j W1 ΞA' T qA' →
    hconn cm ΞA' qA' Ξ2 q2 ΣA' ΣCA' ΣB' ΣDB' → Pm κ cm j W1 (hforget (chans_of ΣCA') (ΞA' ∪ Ξ2)) T (qconn qA' q2 (chans_of ΣCA')).
  Proof.
    intros Hj P Hc'. apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W1 Hj ΞA' Ξ2 qA' q2 ΣA' ΣCA' ΣB' ΣDB'); [done| |done].
    eapply Pm_down; [exact (olt_ole _ _ Hj)|exact P2n].
  Qed.

  (** Composition with q2 acting: the composite read the other way round. *)
  Local Lemma swap_back ΞA' qA' ΣA' ΣCA' ΣB' ΣDB' : hconn cm Ξ1 q1 ΞA' qA' ΣB' ΣDB' ΣA' ΣCA' →
    Ξ1 ∪ ΞA' = ΞA' ∪ Ξ1 ∧ qconn q1 qA' (chans_of ΣDB') = qconn qA' q1 (chans_of ΣCA') ∧ chans_of ΣDB' = chans_of ΣCA'.
  Proof.
    intros Hc'. split_and!; [| |symmetry; exact (hc_KD _ _ _ _ _ _ _ _ _ Hc')].
    - apply map_union_comm. apply map_disjoint_dom. exact (hc_disj _ _ _ _ _ _ _ _ _ Hc').
    - rewrite (hc_KD _ _ _ _ _ _ _ _ _ Hc'). apply qconn_comm. exact (hc_M _ _ _ _ _ _ _ _ _ Hc').
  Qed.

  Local Lemma Comp2 c ΞA' qA' ΣA' ΣCA' ΣB' ΣDB' : mat_cost_P n c (Pm κ cm) X2 W1 ΞA' TUnit qA' →
    hconn cm ΞA' qA' Ξ1 q1 ΣA' ΣCA' ΣB' ΣDB' →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (hforget (chans_of ΣCA') (ΞA' ∪ Ξ1)) T (qconn qA' q1 (chans_of ΣCA')).
  Proof.
    intros A Hc'. pose proof (hconn_sym _ _ _ _ _ _ _ _ _ Hc') as Hs.
    assert (hforget ∅ (gren id Ξ1) = Ξ1) as Eid by (rewrite hforget_empty; apply gren_id; by intros).
    assert (fz cm ΞA' TUnit qA' id ∅ qA' ΞA') as Hz2.
    { apply fz_id. rewrite (hc_E1 _ _ _ _ _ _ _ _ _ Hc').
      exact (conn_fside1 _ _ _ _ _ _ (erase qA') ∅ TUnit tfree_unit eq_refl (hc_conn _ _ _ _ _ _ _ _ _ Hc')). }
    assert (fz cm Ξ1 T q1 id ∅ q1 (hforget ∅ (gren id Ξ1))) as Hz1 by (rewrite Eid; exact (fz_id _ _ _ _ fs1)).
    rewrite <-Eid in Hs.
    pose proof (comp2 κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 CC W1 c ΞA' qA' id qA' ΞA' id ∅ q1 ΣB' ΣDB' ΣA' ΣCA'
      (wext_refl _) A Hz2 Hz1 Hs) as R.
    rewrite Eid in R, Hs. destruct (swap_back _ _ _ _ _ _ Hs) as (E & E' & EK). rewrite E, E', EK in R. exact R.
  Qed.

  Local Lemma CompL2 j ΞA' qA' ΣA' ΣCA' ΣB' ΣDB' : olt j n → Pm κ cm j W1 ΞA' TUnit qA' →
    hconn cm ΞA' qA' Ξ1 q1 ΣA' ΣCA' ΣB' ΣDB' → Pm κ cm j W1 (hforget (chans_of ΣCA') (ΞA' ∪ Ξ1)) T (qconn qA' q1 (chans_of ΣCA')).
  Proof.
    intros Hj P Hc'. pose proof (hconn_sym _ _ _ _ _ _ _ _ _ Hc') as Hs.
    destruct (swap_back _ _ _ _ _ _ Hs) as (E & E' & EK). rewrite <-E, <-E', <-EK.
    apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W1 Hj Ξ1 ΞA' q1 qA' ΣB' ΣDB' ΣA' ΣCA'); [|done|done].
    eapply Pm_down; [exact (olt_ole _ _ Hj)|exact P1n].
  Qed.

  Local Lemma Hm2 : hconn cm Ξ2 q2 Ξ1 q1 Σ2 ΣD Σ1 ΣC.
  Proof. exact (hconn_sym _ _ _ _ _ _ _ _ _ Hm). Qed.

  Local Lemma swap_c : hforget K (Ξ1 ∪ Ξ2) = hforget (chans_of ΣD) (Ξ2 ∪ Ξ1) ∧ qc = qconn q2 q1 (chans_of ΣD).
  Proof.
    rewrite KD. split; [f_equal; apply map_union_comm, map_disjoint_dom, Hdis|]. apply qconn_comm, HMd.
  Qed.

  (** The side of an offering thread. *)
  Local Lemma off_side i σ q' : istep qc (EvOffer i σ) q' → i ∈ dom q1.2 ∨ i ∈ dom q2.2.
  Proof.
    intros Hst. destruct (off_inv _ _ _ _ Hst) as (e & e' & Hi & _).
    apply lookup_union_Some_raw in Hi as [Hi|[_ Hi]]; [left|right]; by eapply elem_of_dom_2.
  Qed.


  (** The side of a discarding thread. *)
  Local Lemma dis_side i o q' : istep qc (EvSolo i (LDiscard o) PickNone) q' → i ∈ dom q1.2 ∨ i ∈ dom q2.2.
  Proof.
    intros Hst. destruct (dis_inv _ _ _ _ _ Hst) as (e & e' & Hi & _).
    apply lookup_union_Some_raw in Hi as [Hi|[_ Hi]]; [left|right]; by eapply elem_of_dom_2.
  Qed.

  (** The clauses of P for the composite. *)
  Lemma pc_clauses : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (hforget K (Ξ1 ∪ Ξ2)) T qc.
  Proof.
    pose proof (MPclauses_shape _ _ _ _ _ _ _ _ _ _ H1) as S1. pose proof (MPclauses_shape _ _ _ _ _ _ _ _ _ _ H2) as S2.
    rewrite E1 in S1. rewrite E2 in S2.
    pose proof swap_c as [EΞ Eq].
    split_and!.
    - intros Hi. rewrite (hc_erase _ _ _ _ _ _ _ _ _ Hm) in Hi |- *.
      destruct (pc_stop (VNm κ cm n) (VNm κ cm n) (VNm_ok κ cm n) (VNm_ok κ cm n) W1 T TUnit Σ1 ΣC Σ2 ΣD (erase q1) (erase q2)
        Hc S1 S2 HT tfree_unit eq_refl Hi) as (v & E & Ep & (Ψv & EΨ & Hv) & HE).
      exists v, E. split_and!; [done| |done].
      pose proof (Vm_tfree_nil _ _ _ _ _ _ _ HT Hv) as ->. rewrite mproj_empty in EΨ.
      assert (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)) = ∅) as -> by (apply mproj_empty_iff; by rewrite Ec, <-EΨ). done.
    - intros Hi. split.
      + rewrite Ec, (hc_erase _ _ _ _ _ _ _ _ _ Hm). rewrite (hc_erase _ _ _ _ _ _ _ _ _ Hm) in Hi.
        exact (pc_ready (VNm κ cm n) (VNm κ cm n) (VNm_ok κ cm n) (VNm_ok κ cm n) W1 T TUnit Σ1 ΣC Σ2 ΣD (erase q1) (erase q2)
          Hc S1 S2 HT tfree_unit eq_refl Hi).
      + apply cnt_intro. intros N Hcm. exact (hready_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC N Hcm).
    - apply cnt_intro. intros N Hcm. exact (hok_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC N Hcm).
    - split_and!.
      + intros ev q' Hst Hτ Hnd Hfr. exact (tau_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC ev q' Hst Hτ Hnd Hfr).
      + intros i o w q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_send κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o w q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_send κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o w q' Hst Hi).
      + intros i o w q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_recv κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o w q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_recv κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o w q' Hst Hi).
      + intros i o q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_close κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_close κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o q' Hst Hi).
      + intros i o b q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_select κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o b q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_select κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o b q' Hst Hi).
      + intros i o b q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_branch κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o b q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_branch κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o b q' Hst Hi).
      + intros i os q' Hst. destruct (off_side _ _ _ Hst) as [Hi|Hi]; [exact (off_link κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i os q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_link κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i os q' Hst Hi).
      + intros i o q' Hst. destruct (dis_side _ _ _ Hst) as [Hi|Hi]; [exact (off_discard κ cm n W1 T T TUnit X1 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT H1 Hm hok2 Comp1 CompL1 i o q' Hst Hi)|].
        rewrite Eq in Hst. rewrite EΞ, Eq. exact (off_discard κ cm n W1 T TUnit T X2 Ξ2 Ξ1 Σ2 ΣD Σ1 ΣC q2 q1 Hn tfree_unit H2 Hm2 hok1 Comp2 CompL2 i o q' Hst Hi).
  Qed.
End pc.
