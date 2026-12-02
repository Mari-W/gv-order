(** * P-Connect (stage S4, on held ends)

    Well-founded induction on the level. At a level n above 0, an
    induction over the steps of q1, and inside it one over the steps of
    q2, establish the clauses of the composite ([pc_clauses],
    compat/ConnectExtMsg.v). Both inductions are closed under fusion
    ([Pm_ind_fuse], compat/Fusion.v), because a link of one component
    renames, or joins, cut ends of the other (compat/ConnectLink.v).

    The composite of q1 = (C1, M1) and q2 = (C2, M2) over the cut K is
    (C1 ∪ C2 ∪ K, M1 ∪ M2) with the held ends Ξ1 ∪ Ξ2 ([qconn],
    [hconn], compat/ConnectCtx.v). The theorem holds at every mode;
    [sem_p_connect] is its reading at mode None. *)

From GV Require Export compat.ConnectExtMsg.

Section wrapper.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (T : ty) (HT : tfree T).
  Context (Hn : olt ozero n) (IH : ∀ j W, olt j n → MConnL κ cm j W T).

  (** The predicate of the induction on q1. *)
  Local Definition Φ1 : mprel := λ W Ξa U qa,
    U = T → ∀ Ξ2 q2 Σ1 ΣC Σ2 ΣD, Pm κ cm n W Ξ2 TUnit q2 →
      hconn cm Ξa qa Ξ2 q2 Σ1 ΣC Σ2 ΣD → Pm κ cm n W (Ξa ∪ Ξ2) T (qconn qa q2 (chans_of ΣC)).

  Local Abbreviation X1 := (λ W Ξ U q, Pm κ cm n W Ξ U q ∧ Φfuse cm Φ1 W Ξ U q).

  Local Abbreviation PB1 W Ξ q := (MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W Ξ T q).

  (** The predicate of the induction on q2. *)
  Local Definition Φ2 : mprel := λ W Ξb U qb,
    U = TUnit → ∀ Ξ1 q1 Σ1 ΣC Σ2 ΣD, PB1 W Ξ1 q1 →
      hconn cm Ξ1 q1 Ξb qb Σ1 ΣC Σ2 ΣD → Pm κ cm n W (Ξ1 ∪ Ξb) T (qconn q1 qb (chans_of ΣC)).

  Local Abbreviation X2 := (λ W Ξ U q, Pm κ cm n W Ξ U q ∧ Φfuse cm Φ2 W Ξ U q).

  Local Lemma MPbody_P (Φ : mprel) W Ξ U q :
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (λ W Ξ U q, Pm κ cm n W Ξ U q ∧ Φ W Ξ U q) W Ξ U q →
    Pm κ cm n W Ξ U q.
  Proof.
    intros H. apply Pm_iff. intros _. revert H.
    apply MPbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H|intros ? ? ? ? H; exact H|].
    intros ? ? ? [H _]; exact H.
  Qed.

  Local Lemma MPbody_later X W W' Ξ U q : W ⊑ W' →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W Ξ U q →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W' Ξ U q.
  Proof. intros HW H W1 HW1. apply H. by eapply wext_trans. Qed.

  (** Φ1 and Φ2 pass along [hcrel]: at mode None the composite reads the
      interfaces only up to ≈. *)
  Local Lemma Φ1_conv W Ξ Ξ' U q : hcrel cm q.1 Ξ Ξ' → Φ1 W Ξ U q → Φ1 W Ξ' U q.
  Proof.
    intros HΞ H -> Ξ2 q2 Σ1 ΣC Σ2 ΣD HP Hc.
    destruct (cm_cases cm) as [Hcm|[N Hcm]].
    2:{ rewrite Hcm in HΞ. simpl in HΞ.
        assert (hconn cm Ξ q Ξ2 q2 Σ1 ΣC Σ2 ΣD) as Hc'.
        { destruct Hc as (E1 & E2 & HM & Hcn & Hk). split_and!; [by rewrite (hifc_hreq _ _ _ HΞ)|done|done|done|].
          rewrite Hcm in Hk |- *. simpl in Hk |- *. intros o he he' Ho F1 F2.
          destruct (hreq_lookup _ _ _ _ _ HΞ F1) as (S & F1' & _ & HS).
          assert (ech o ∉ q.1) as Nq.
          { apply chans_of_elem in Ho as (u & Hu & Eu). pose proof (cls_C _ _ _ _ _ _ Hcn u Hu). rewrite <-Eu. tauto. }
          rewrite (HS Nq) in F1'. pose proof (Hk o _ he' Ho F1' F2) as P. by destruct he as [? [[? ?] ?]]. }
        pose proof (H eq_refl Ξ2 q2 Σ1 ΣC Σ2 ΣD HP Hc') as HP'.
        eapply Pm_reproto; [|exact HP']. simpl. apply hreq_union_r, (hreq_sub q.1); [clear; set_solver|exact HΞ]. }
    rewrite Hcm in HΞ. simpl in HΞ. pose proof Hc as (E1 & E2 & HM & Hcn & _). rewrite E1 in HΞ.
    destruct (senv_eqv_split Σ1 ΣC (mproj (hifc q.1 Ξ)) (senv_eqv_sym _ _ HΞ) ltac:(by destruct Hcn))
      as (Σ1o & ΣCo & Eo & _ & Q1 & QC).
    assert (hconn cm Ξ q Ξ2 q2 Σ1o ΣCo Σ2 ΣD) as Hc'.
    { split_and!; [done|done|done| |by rewrite Hcm].
      eapply conn_conv; [exact (senv_eqv_sym _ _ Q1)|exact (senv_eqv_sym _ _ QC)|exact Hcn]. }
    pose proof (H eq_refl Ξ2 q2 Σ1o ΣCo Σ2 ΣD HP Hc') as HP'.
    assert (chans_of ΣCo = chans_of ΣC) as EK by (symmetry; by apply chans_of_conv).
    pose proof (hc_iface _ _ _ _ _ _ _ _ _ Hc') as I1. pose proof (hc_iface _ _ _ _ _ _ _ _ _ Hc) as I2.
    rewrite EK in HP', I1. rewrite Hcm in HP' |- *. eapply Pm_none_conv; [|exact HP'].
    rewrite I1, I2. apply senv_eqv_union; [exact (senv_eqv_sym _ _ Q1)|apply senv_eqv_refl].
  Qed.

  Local Lemma Φ2_conv W Ξ Ξ' U q : hcrel cm q.1 Ξ Ξ' → Φ2 W Ξ U q → Φ2 W Ξ' U q.
  Proof.
    intros HΞ H -> Ξ1 q1 Σ1 ΣC Σ2 ΣD B1 Hc.
    destruct (cm_cases cm) as [Hcm|[N Hcm]].
    2:{ rewrite Hcm in HΞ. simpl in HΞ.
        assert (hconn cm Ξ1 q1 Ξ q Σ1 ΣC Σ2 ΣD) as Hc'.
        { destruct Hc as (E1 & E2 & HM & Hcn & Hk). split_and!; [done|by rewrite (hifc_hreq _ _ _ HΞ)|done|done|].
          rewrite Hcm in Hk |- *. simpl in Hk |- *. intros o he he' Ho F1 F2.
          destruct (hreq_lookup _ _ _ _ _ HΞ F2) as (S & F2' & _ & HS).
          assert (ech (edual o) ∉ q.1) as Nq.
          { rewrite ech_edual. apply chans_of_elem in Ho as (u & Hu & Eu). pose proof (cls_C _ _ _ _ _ _ Hcn u Hu). rewrite <-Eu. tauto. }
          rewrite (HS Nq) in F2'. pose proof (Hk o he _ Ho F1 F2') as P. by destruct he' as [? [[? ?] ?]]. }
        pose proof (H eq_refl Ξ1 q1 Σ1 ΣC Σ2 ΣD B1 Hc') as HP'.
        eapply Pm_reproto; [|exact HP']. simpl.
        rewrite !(map_union_comm Ξ1) by (apply map_disjoint_dom; first [exact (hc_disj _ _ _ _ _ _ _ _ _ Hc')|exact (hc_disj _ _ _ _ _ _ _ _ _ Hc)]).
        apply hreq_union_r, (hreq_sub q.1); [clear; set_solver|exact HΞ]. }
    rewrite Hcm in HΞ. simpl in HΞ. pose proof Hc as (E1 & E2 & HM & Hcn & _). rewrite E2 in HΞ.
    destruct (senv_eqv_split Σ2 ΣD (mproj (hifc q.1 Ξ)) (senv_eqv_sym _ _ HΞ) ltac:(by destruct Hcn))
      as (Σ2o & ΣDo & Eo & _ & Q2 & QD).
    assert (hconn cm Ξ1 q1 Ξ q Σ1 ΣC Σ2o ΣDo) as Hc'.
    { split_and!; [done|done|done| |by rewrite Hcm].
      apply conn_sym. eapply conn_conv; [exact (senv_eqv_sym _ _ Q2)|exact (senv_eqv_sym _ _ QD)|by apply conn_sym]. }
    pose proof (H eq_refl Ξ1 q1 Σ1 ΣC Σ2o ΣDo B1 Hc') as HP'.
    pose proof (hc_iface _ _ _ _ _ _ _ _ _ Hc') as I1. pose proof (hc_iface _ _ _ _ _ _ _ _ _ Hc) as I2.
    rewrite Hcm in HP' |- *. eapply Pm_none_conv; [|exact HP'].
    rewrite I1, I2. apply senv_eqv_union; [apply senv_eqv_refl|exact (senv_eqv_sym _ _ Q2)].
  Qed.

  (** The clauses of the composite. *)
  Local Lemma step W Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD :
    PB1 W Ξ1 q1 →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W Ξ2 TUnit q2 →
    hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD → Pm κ cm n W (Ξ1 ∪ Ξ2) T (qconn q1 q2 (chans_of ΣC)).
  Proof.
    intros B1 B2 Hm. apply Pm_iff. intros _ W1 HW1.
    pose proof (hc_conn _ _ _ _ _ _ _ _ _ Hm) as Hc.
    pose proof (MPbody_P _ _ _ _ _ B1) as P1. pose proof (MPbody_P _ _ _ _ _ B2) as P2.
    assert (∀ W Ξ U q, X1 W Ξ U q → Pm κ cm n W Ξ U q) as X1P by (by intros ? ? ? ? [? _]).
    assert (∀ W Ξ U q, X2 W Ξ U q → Pm κ cm n W Ξ U q) as X2P by (by intros ? ? ? ? [? _]).
    assert (∀ j W', olt j n → MConnL κ cm j W' T) as L by (intros j W' Hj; by apply IH).
    assert (∀ h D q' Ξ', fz cm Ξ1 T q1 h D q' Ξ' → Pm κ cm n W1 Ξ' T q') as HP1.
    { intros h D q' Ξ' (Hs & Hf & Hz & Hcr). apply (Pm_gfuse_lvl κ cm n W1 Ξ1 T q1 q' h D Ξ'); [by eapply Pm_mono|done..]. }
    assert (∀ h D q' Ξ', fz cm Ξ2 TUnit q2 h D q' Ξ' → Pm κ cm n W1 Ξ' TUnit q') as HP2.
    { intros h D q' Ξ' (Hs & Hf & Hz & Hcr). apply (Pm_gfuse_lvl κ cm n W1 Ξ2 TUnit q2 q' h D Ξ'); [by eapply Pm_mono|done..]. }
    assert (∀ W' Ξa qa h q1' Ξ1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X1 W' Ξa T qa →
      fz cm Ξa T qa h ∅ q1' Ξ1' → Pm κ cm n W' Ξ2' TUnit q2' →
      hconn cm Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
      Pm κ cm n W' (Ξ1' ∪ Ξ2') T (qconn q1' q2' (chans_of ΣC'))) as G1.
    { intros W' Ξa qa h q1' Ξ1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' _ [_ HΦ] (Hs & Hf & Hz & Hcr) HP Hc'.
      exact (HΦ h ∅ q1' Ξ1' Hs Hf Hz Hcr eq_refl Ξ2' q2' Σ1' ΣC' Σ2' ΣD' HP Hc'). }
    assert (∀ W' Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X2 W' Ξb TUnit qb →
      fz cm Ξb TUnit qb h ∅ q2' Ξ2' → fz cm Ξ1 T q1 h1 D1 q1' (gren h1 Ξ1) →
      hconn cm (gren h1 Ξ1) q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
      Pm κ cm n W' (gren h1 Ξ1 ∪ Ξ2') T (qconn q1' q2' (chans_of ΣC'))) as G2.
    { intros W' Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD' HW' [_ HΦ] (Hs & Hf & Hz & Hcr) (Hs1 & Hf1 & Hz1 & _) Hc'.
      apply (HΦ h ∅ q2' Ξ2' Hs Hf Hz Hcr eq_refl (gren h1 Ξ1) q1' Σ1' ΣC' Σ2' ΣD'); [|exact Hc'].
      apply (MPbody_gfuse κ cm n _ W' Ξ1 T q1 q1' h1 D1 Hn (Φfuse_closed κ cm n Φ1) X1P Hs1 Hf1 Hz1).
      eapply MPbody_later; [|exact B1]. by eapply wext_trans. }
    exact (pc_clauses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (CCtx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 Hn HT Hm (B1 W1 HW1) (B2 W1 HW1) L X1P X2P HP1 HP2 G1 G2)).
  Qed.

  Local Lemma ind2 W Ξb U q2 : Pm κ cm n W Ξb U q2 → Φfuse cm Φ2 W Ξb U q2.
  Proof.
    apply Pm_ind_fuse; [done|exact Φ2_conv|]. intros W' Ξb' U' q2' B2 -> Ξ1 q1 Σ1 ΣC Σ2 ΣD B1 Hm.
    by apply (step W' Ξ1 q1 Ξb' q2' Σ1 ΣC Σ2 ΣD).
  Qed.

  Local Lemma ind1 W Ξa U q1 : Pm κ cm n W Ξa U q1 → Φfuse cm Φ1 W Ξa U q1.
  Proof.
    apply Pm_ind_fuse; [done|exact Φ1_conv|]. intros W' Ξa' U' q1' B1 -> Ξ2 q2 Σ1 ΣC Σ2 ΣD HP2 Hm.
    pose proof (hc_conn _ _ _ _ _ _ _ _ _ Hm) as Hc.
    refine (Φfuse_id _ _ _ _ _ _ _ (ind2 _ _ _ _ HP2) eq_refl Ξa' q1' Σ1 ΣC Σ2 ΣD B1 Hm).
    rewrite (hc_E2 _ _ _ _ _ _ _ _ _ Hm). exact (conn_fside2 _ _ _ _ _ _ (erase q2) ∅ TUnit tfree_unit eq_refl Hc).
  Qed.

  Lemma mconn_level W : MConnL κ cm n W T.
  Proof.
    intros Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD HP1 HP2 Hm.
    pose proof (hc_conn _ _ _ _ _ _ _ _ _ Hm) as Hc.
    refine (Φfuse_id _ _ _ _ _ _ _ (ind1 _ _ _ _ HP1) eq_refl Ξ2 q2 Σ1 ΣC Σ2 ΣD HP2 Hm).
    rewrite (hc_E1 _ _ _ _ _ _ _ _ _ Hm). exact (conn_fside1 _ _ _ _ _ _ (erase q1) ∅ T HT eq_refl Hc).
  Qed.
End wrapper.

Lemma mconn_all κ cm T : tfree T → ∀ j W, MConnL κ cm j W T.
Proof.
  intros HT j. induction j as [j IH] using oind. intros W Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD HP1 HP2 Hm.
  apply Pm_iff. intros Hj0.
  pose proof (mconn_level κ cm j T HT Hj0 (λ j' W' Hj', IH j' Hj' W') W Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD HP1 HP2 Hm) as H.
  by apply Pm_iff in H.
Qed.

(** P-Connect at a mode: two components in P over a cut compose, at one
    ranked world. *)
Theorem sem_pm_connect κ cm n W Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD T :
  tfree T →
  Pm κ cm n W Ξ1 T q1 → Pm κ cm n W Ξ2 TUnit q2 →
  hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD →
  Pm κ cm n W (Ξ1 ∪ Ξ2) T (qconn q1 q2 (chans_of ΣC)).
Proof. intros HT HP1 HP2 Hm. exact (mconn_all κ cm T HT n W Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD HP1 HP2 Hm). Qed.

(** A soup has a thread map avoiding any finite set of thread names. *)
Lemma soup_surj_avoid (E : gmultiset expr) (A : gset nat) : ∃ M, soup M = E ∧ dom M ## A.
Proof.
  induction E as [|e E (M & HM & HA)] using gmultiset_ind.
  - exists ∅. split; [apply soup_empty|]. rewrite dom_empty_L. set_solver.
  - set (i := fresh (dom M ∪ A)). assert (i ∉ dom M ∪ A) as Hi by apply is_fresh.
    assert (M !! i = None) as Hi' by (apply not_elem_of_dom; set_solver).
    exists (<[i := e]> M). rewrite soup_insert by done. rewrite HM. split; [multiset_solver|].
    rewrite dom_insert_L. set_solver.
Qed.

(** P-Connect at level j and mode None. *)
Definition ConnL (κ : ctable) (j : Ix) (W : world) (T : ty) : Prop :=
  ∀ Σ1 ΣC Σ2 ΣD p1 p2, Prel κ j W (Σ1 ∪ ΣC) T p1 → Prel κ j W (Σ2 ∪ ΣD) TUnit p2 →
    conn Σ1 ΣC p1.1 Σ2 ΣD p2.1 → Prel κ j W (Σ1 ∪ Σ2) T (pconn p1 p2 (chans_of ΣC)).

Lemma conn_all κ T : tfree T → ∀ j W, ConnL κ j W T.
Proof.
  intros HT j W Σ1 ΣC Σ2 ΣD p1 p2 HP1 HP2 Hc.
  destruct (soup_surj p1.2) as [M1 HM1]. destruct (soup_surj_avoid p2.2 (dom M1)) as (M2 & HM2 & HD).
  set (q1 := (p1.1, M1)). set (q2 := (p2.1, M2)).
  assert (erase q1 = p1) as E1 by (unfold erase, q1; simpl; rewrite HM1; by destruct p1).
  assert (erase q2 = p2) as E2 by (unfold erase, q2; simpl; rewrite HM2; by destruct p2).
  pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  assert (q1.1 ## chans_of (Σ1 ∪ ΣC)) as D1 by (simpl; rewrite chans_of_union; set_solver).
  assert (q2.1 ## chans_of (Σ2 ∪ ΣD)) as D2.
  { simpl. rewrite chans_of_union, (cut_dual_chans _ _ Hcut). set_solver. }
  rewrite <-E1 in HP1. rewrite <-E2 in HP2.
  apply (Pm_none_lift κ j W _ T q1 D1) in HP1. apply (Pm_none_lift κ j W _ TUnit q2 D2) in HP2.
  assert (hconn None (hlift (Σ1 ∪ ΣC)) q1 (hlift (Σ2 ∪ ΣD)) q2 Σ1 ΣC Σ2 ΣD) as Hm.
  { split_and!; [by apply mproj_hifc_hlift|by apply mproj_hifc_hlift| |exact Hc|done].
    apply map_disjoint_dom. set_solver. }
  pose proof (mconn_all κ None T HT j W _ _ q1 q2 Σ1 ΣC Σ2 ΣD HP1 HP2 Hm) as H.
  apply Pm_none_rel in H. rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hm), (hc_erase _ _ _ _ _ _ _ _ _ Hm), E1, E2 in H.
  exact H.
Qed.

(** P-Connect: two components in P over a cut compose, at one ranked
    world. The static worlds of the two components meet in a ranked
    world that models their join (static/FundamentalProc.v). *)
Theorem sem_p_connect κ n W Σ1 ΣC Σ2 ΣD p1 p2 T :
  tfree T →
  p1 ∈ P[κ]^W _ n⟦Σ1 ∪ ΣC ⊢ T⟧ → p2 ∈ P[κ]^W _ n⟦Σ2 ∪ ΣD ⊢ TUnit⟧ →
  conn Σ1 ΣC p1.1 Σ2 ΣD p2.1 →
  pconn p1 p2 (chans_of ΣC) ∈ P[κ]^W _ n⟦Σ1 ∪ Σ2 ⊢ T⟧.
Proof. intros HT HP1 HP2 Hc. exact (conn_all κ T HT n W Σ1 ΣC Σ2 ΣD p1 p2 HP1 HP2 Hc). Qed.
