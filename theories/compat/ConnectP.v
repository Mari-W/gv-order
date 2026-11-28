(** * P-Connect (stage S4)

    Well-founded induction on the level. At a level n above 0, an
    induction over the steps of p1, and inside it one over the steps of
    p2, establish the clauses of the composite ([pc_clauses],
    compat/ConnectExtMsg.v). Both inductions are closed under fusion
    ([Pm_ind_fuse], compat/Fusion.v), because a link of one component
    joins two cut ends of the other (compat/ConnectLink.v). *)

From GV Require Export compat.ConnectExtMsg.

(** ** Splitting along [cmrel] *)

Lemma filter_dom_union_l (A B : menv) : A ##ₘ B → filter (λ kv : cend * mentry, kv.1 ∈ dom A) (A ∪ B) = A.
Proof.
  intros Hd. apply map_eq. intros o. rewrite map_lookup_filter, lookup_union.
  destruct (A !! o) as [a|] eqn:Ea.
  - rewrite (map_disjoint_Some_l _ _ _ _ Hd Ea). simpl. rewrite option_guard_True; [done|]. by eapply elem_of_dom_2.
  - destruct (B !! o); simpl; [|done]. rewrite option_guard_False; [done|]. by apply not_elem_of_dom.
Qed.

Lemma filter_dom_union_r (A B : menv) : A ##ₘ B → filter (λ kv : cend * mentry, kv.1 ∉ dom A) (A ∪ B) = B.
Proof.
  intros Hd. apply map_eq. intros o. rewrite map_lookup_filter, lookup_union.
  destruct (A !! o) as [a|] eqn:Ea.
  - rewrite (map_disjoint_Some_l _ _ _ _ Hd Ea). simpl. rewrite option_guard_False; [done|].
    intros Hn. apply Hn. by eapply elem_of_dom_2.
  - destruct (B !! o); simpl; [|done]. rewrite option_guard_True; [done|]. by apply not_elem_of_dom.
Qed.

Lemma cmrel_filter cm (P : cend → Prop) `{∀ o, Decision (P o)} (A B : menv) : cmrel cm A B →
  cmrel cm (filter (λ kv : cend * mentry, P kv.1) A) (filter (λ kv : cend * mentry, P kv.1) B).
Proof.
  destruct cm as [N|]; simpl; intros HAB.
  - apply mle_filter; [done|exact HAB].
  - rewrite !(mproj_filter _ (λ kv : cend * (sty * point), P kv.1)) by done.
    apply senv_eqv_filter; [done|exact HAB].
Qed.

Lemma cmrel_dom cm (A B : menv) : cmrel cm A B → dom A = dom B.
Proof.
  destruct cm; simpl; intros H; [by apply mle_dom|].
  rewrite <-!dom_mproj. by apply senv_eqv_dom.
Qed.

Lemma cmrel_chans cm (A B : menv) : cmrel cm A B → chans_of (mproj A) = chans_of (mproj B).
Proof. intros H. unfold chans_of. by rewrite !dom_mproj, (cmrel_dom _ _ _ H). Qed.

Lemma cmrel_trans cm (A B C : menv) : cmrel cm A B → cmrel cm B C → cmrel cm A C.
Proof. destruct cm; simpl; [apply mle_trans|apply senv_eqv_trans]. Qed.

Lemma cmrel_union cm (A A' B B' : menv) : cmrel cm A A' → cmrel cm B B' → cmrel cm (A ∪ B) (A' ∪ B').
Proof.
  destruct cm; simpl; intros HA HB; [by apply mle_union|].
  rewrite !mproj_union. by apply senv_eqv_union.
Qed.

(** An environment below a union splits into two parts below the two sides. *)
Lemma cmrel_split cm (Ψ A B : menv) : cmrel cm Ψ (A ∪ B) → A ##ₘ B →
  ∃ A' B', Ψ = A' ∪ B' ∧ A' ⊆ Ψ ∧ B' ⊆ Ψ ∧ cmrel cm A' A ∧ cmrel cm B' B.
Proof.
  intros H Hd.
  exists (filter (λ kv : cend * mentry, kv.1 ∈ dom A) Ψ), (filter (λ kv : cend * mentry, kv.1 ∉ dom A) Ψ).
  split_and!.
  - symmetry. apply map_filter_union_complement.
  - apply map_filter_subseteq.
  - apply map_filter_subseteq.
  - pose proof (cmrel_filter cm (λ o, o ∈ dom A) _ _ H) as Hf. simpl in Hf. by rewrite filter_dom_union_l in Hf.
  - pose proof (cmrel_filter cm (λ o, o ∉ dom A) _ _ H) as Hf. simpl in Hf. by rewrite filter_dom_union_r in Hf.
Qed.

(** [mconn] passes to well formed views below the views of one side. *)
Lemma mconn_below cm Ψ1 ΨC C1 Ψ2 ΨD C2 Ψ1o ΨCo :
  cmrel cm Ψ1o Ψ1 → cmrel cm ΨCo ΨC → cnt cm (λ _, mwf Ψ1o ∧ mwf ΨCo) →
  mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2 → mconn cm Ψ1o ΨCo C1 Ψ2 ΨD C2.
Proof.
  destruct cm as [N|]; simpl; intros E1 EC Hw [Hc Hm].
  - rewrite <-(mle_mproj _ _ E1), <-(mle_mproj _ _ EC) in Hc. split; [done|].
    destruct Hm as (Hcut & _ & _ & W2 & WD). destruct Hw as [W1 WC]. split_and!; [|done..].
    intros o en en' Ho Ho'. destruct (mle_lookup _ _ _ _ EC Ho) as (en1 & Ho1 & Q).
    destruct Q as (Q1 & _ & Q3). destruct (Hcut o en1 en' Ho1 Ho') as [P1 P2]. split.
    + eapply tsum_ok_mono; [exact Q3|apply fle_refl|exact P1].
    + by rewrite Q1.
  - split; [|done]. eapply conn_conv; [exact E1|exact EC|exact Hc].
Qed.

(** [Pm_ind_fuse] where the environment of each step is well formed. *)
Lemma Pm_ind_fuse_wf κ cm n (Φ : mprel) : olt ozero n →
  (∀ W Ψ Ψ' T p, cnt cm (λ _, mwf Ψ) → cmrel cm Ψ Ψ' → Φ W Ψ T p → Φ W Ψ' T p) →
  (∀ W Ψ T p, MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n)
      (λ W Ψ T p, Pm κ cm n W Ψ T p ∧ Φfuse cm Φ W Ψ T p) W Ψ T p →
    Φ W Ψ T p) →
  ∀ W Ψ T p, Pm κ cm n W Ψ T p → Φfuse cm Φ W Ψ T p.
Proof.
  intros Hn HΦc Hind. refine (Pm_ind κ cm n _ Hn _). intros W Ψ T p B h D q Ψ' Hs Hf Hz HΨ'.
  apply (HΦc _ (msdrop D (mren h Ψ)) Ψ' _ _); [|done|].
  - apply cnt_intro. intros N E. destruct (cnt_elim _ _ _ E Hz) as [_ Hw].
    intros o en Ho. apply msdrop_lookup in Ho as [Ho _]. destruct (gren_lookup_inv _ _ _ _ Ho) as (u & _ & Hu).
    exact (Hw u en Hu).
  - apply Hind. apply (MPbody_gfuse κ cm n _ W Ψ T p q h D Hn (Φfuse_closed κ cm n Φ)); [by intros ? ? ? ? [? _]|done|done|done|done].
Qed.

Section wrapper.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (T : ty) (HT : tfree T).
  Context (Hn : olt ozero n) (IH : ∀ j W, olt j n → MConnL κ cm j W T).

  (** The predicate of the induction on p1. *)
  Local Definition Φ1 : mprel := λ W Ψa U p1,
    U = T → ∀ Ψ1 ΨC Ψ2 ΨD p2, Ψa = Ψ1 ∪ ΨC → Pm κ cm n W (Ψ2 ∪ ΨD) TUnit p2 →
      mconn cm Ψ1 ΨC p1.1 Ψ2 ΨD p2.1 → Pm κ cm n W (Ψ1 ∪ Ψ2) T (pconn p1 p2 (chans_of (mproj ΨC))).

  Local Abbreviation X1 := (λ W Ψ U p, Pm κ cm n W Ψ U p ∧ Φfuse cm Φ1 W Ψ U p).

  Local Abbreviation PB1 W Ψ p := (MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W Ψ T p).

  (** The predicate of the induction on p2. *)
  Local Definition Φ2 : mprel := λ W Ψb U p2,
    U = TUnit → ∀ Ψ1 ΨC Ψ2 ΨD p1, Ψb = Ψ2 ∪ ΨD → PB1 W (Ψ1 ∪ ΨC) p1 →
      mconn cm Ψ1 ΨC p1.1 Ψ2 ΨD p2.1 → Pm κ cm n W (Ψ1 ∪ Ψ2) T (pconn p1 p2 (chans_of (mproj ΨC))).

  Local Abbreviation X2 := (λ W Ψ U p, Pm κ cm n W Ψ U p ∧ Φfuse cm Φ2 W Ψ U p).

  Local Lemma MPbody_P (Φ : mprel) W Ψ U p :
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (λ W Ψ U p, Pm κ cm n W Ψ U p ∧ Φ W Ψ U p) W Ψ U p →
    Pm κ cm n W Ψ U p.
  Proof.
    intros H. apply Pm_iff. intros _. revert H.
    apply MPbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H|intros ? ? ? ? H; exact H|].
    intros ? ? ? [H _]; exact H.
  Qed.

  Local Lemma MPbody_later X W W' Ψ U p : W ⊑ W' →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W Ψ U p →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X W' Ψ U p.
  Proof. intros HW H W1 HW1. apply H. by eapply wext_trans. Qed.

  (** Φ1 and Φ2 pass up along [cmrel] from a well formed interface. *)
  Local Lemma Φ1_conv W Ψ Ψ' U p : cnt cm (λ _, mwf Ψ) → cmrel cm Ψ Ψ' → Φ1 W Ψ U p → Φ1 W Ψ' U p.
  Proof.
    intros Hw HΨ H -> Ψ1 ΨC Ψ2 ΨD p2 -> HP Hm.
    destruct (cmrel_split cm Ψ Ψ1 ΨC HΨ) as (Ψ1o & ΨCo & -> & S1 & SC & E1 & EC).
    { pose proof (mconn_conn _ _ _ _ _ _ _ Hm) as [Hd _ _ _ _ _ _ _ _ _ _ _]. by apply mdisj. }
    rewrite <-(cmrel_chans _ _ _ EC).
    eapply Pm_crel; [done|apply cmrel_union; [exact E1|apply cmrel_refl]|].
    apply (H eq_refl Ψ1o ΨCo Ψ2 ΨD p2 eq_refl HP).
    eapply mconn_below; [exact E1|exact EC| |exact Hm].
    apply cnt_intro. intros N E. pose proof (cnt_elim _ _ _ E Hw) as Hw'.
    split; by eapply mwf_sub.
  Qed.

  Local Lemma Φ2_conv W Ψ Ψ' U p : cnt cm (λ _, mwf Ψ) → cmrel cm Ψ Ψ' → Φ2 W Ψ U p → Φ2 W Ψ' U p.
  Proof.
    intros Hw HΨ H -> Ψ1 ΨC Ψ2 ΨD p1 -> B1 Hm.
    destruct (cmrel_split cm Ψ Ψ2 ΨD HΨ) as (Ψ2o & ΨDo & -> & S2 & SD & E2 & ED).
    { pose proof (mconn_conn _ _ _ _ _ _ _ Hm) as [_ Hd _ _ _ _ _ _ _ _ _ _]. by apply mdisj. }
    eapply Pm_crel; [done|apply cmrel_union; [apply cmrel_refl|exact E2]|].
    apply (H eq_refl Ψ1 ΨC Ψ2o ΨDo p1 eq_refl B1).
    apply mconn_sym. eapply mconn_below; [exact E2|exact ED| |by apply mconn_sym].
    apply cnt_intro. intros N E. pose proof (cnt_elim _ _ _ E Hw) as Hw'.
    split; by eapply mwf_sub.
  Qed.

  (** The clauses of the composite. *)
  Local Lemma step W Ψ1 ΨC Ψ2 ΨD p1 p2 :
    PB1 W (Ψ1 ∪ ΨC) p1 →
    MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W (Ψ2 ∪ ΨD) TUnit p2 →
    mconn cm Ψ1 ΨC p1.1 Ψ2 ΨD p2.1 → Pm κ cm n W (Ψ1 ∪ Ψ2) T (pconn p1 p2 (chans_of (mproj ΨC))).
  Proof.
    intros B1 B2 Hm. apply Pm_iff. intros _ W1 HW1.
    pose proof (mconn_conn _ _ _ _ _ _ _ Hm) as Hc.
    pose proof (MPbody_P _ _ _ _ _ B1) as P1. pose proof (MPbody_P _ _ _ _ _ B2) as P2.
    assert (∀ W Ψ U p, X1 W Ψ U p → Pm κ cm n W Ψ U p) as X1P by (by intros ? ? ? ? [? _]).
    assert (∀ W Ψ U p, X2 W Ψ U p → Pm κ cm n W Ψ U p) as X2P by (by intros ? ? ? ? [? _]).
    assert (∀ j W', olt j n → MConnL κ cm j W' T) as L by (intros j W' Hj; by apply IH).
    assert (∀ D, fside D (mproj (Ψ1 ∪ ΨC)) T p1) as Hs1
      by (intros D; rewrite mproj_union; exact (conn_fside1 _ _ _ _ _ _ p1 D T HT eq_refl Hc)).
    assert (∀ h D, fuse_ok h D (mproj (Ψ1 ∪ ΨC)) p1 → mfz cm h D (Ψ1 ∪ ΨC) →
      Pm κ cm n W1 (msdrop D (mren h (Ψ1 ∪ ΨC))) T (pfuse h D p1)) as HP1.
    { intros h D Hh Hz. apply Pm_fuse; [done|apply Hs1|done|]. by eapply Pm_mono. }
    assert (∀ h D, fuse_ok h D (mproj (Ψ2 ∪ ΨD)) p2 → mfz cm h D (Ψ2 ∪ ΨD) →
      Pm κ cm n W1 (msdrop D (mren h (Ψ2 ∪ ΨD))) TUnit (pfuse h D p2)) as HP2.
    { intros h D Hh Hz. apply Pm_fuse; [done| |done|by eapply Pm_mono].
      rewrite mproj_union. exact (conn_fside2 _ _ _ _ _ _ p2 D TUnit tfree_unit eq_refl Hc). }
    assert (∀ h p (Ψa Ψa1 Ψa2 : menv), fuse_ok h ∅ (mproj Ψa) p → msdrop ∅ (mren h Ψa) = Ψa1 ∪ Ψa2 →
      kren h (mproj Ψa) = mproj Ψa1 ∪ mproj Ψa2) as Ekren.
    { intros h p Ψa Ψa1 Ψa2 Hh E. rewrite <-mproj_union, <-E, mproj_fused, sdrop_empty; [done|].
      exact (fuse_ok_kinj _ _ _ _ Hh). }
    assert (∀ W' p1' Ψa h Ψ1' ΨC' Ψ2' ΨD' p2', W1 ⊑ W' → X1 W' Ψa T p1' →
      fuse_ok h ∅ (mproj Ψa) p1' → mfz cm h ∅ Ψa →
      msdrop ∅ (mren h Ψa) = Ψ1' ∪ ΨC' → Pm κ cm n W' (Ψ2' ∪ ΨD') TUnit p2' →
      mconn cm Ψ1' ΨC' (pfuse h ∅ p1').1 Ψ2' ΨD' p2'.1 →
      Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h ∅ p1') p2' (chans_of (mproj ΨC')))) as G1.
    { intros W' p1' Ψa h Ψ1' ΨC' Ψ2' ΨD' p2' _ [_ HΦ] Hh Hz EΨ HP Hcc.
      assert (fside ∅ (mproj Ψa) T p1') as Hs.
      { pose proof (mconn_conn _ _ _ _ _ _ _ Hcc) as Hcc'. rewrite pfuse_empty in Hcc'.
        exact (ren_fside1 h (mproj Ψa) T p1' _ _ _ _ _ HT Hh (Ekren _ _ _ _ _ Hh EΨ) Hcc'). }
      refine (HΦ h ∅ (pfuse h ∅ p1') (Ψ1' ∪ ΨC') Hs (gfuse_pfuse h ∅ (mproj Ψa) p1' Hh) Hz _ eq_refl Ψ1' ΨC' Ψ2' ΨD' p2' eq_refl HP Hcc).
      rewrite EΨ. apply cmrel_refl. }
    assert (∀ W' p2' Ψb h Ψ1' ΨC' Ψ2' ΨD' h1 D1, W1 ⊑ W' → X2 W' Ψb TUnit p2' →
      fuse_ok h ∅ (mproj Ψb) p2' → mfz cm h ∅ Ψb →
      msdrop ∅ (mren h Ψb) = Ψ2' ∪ ΨD' → fuse_ok h1 D1 (mproj (Ψ1 ∪ ΨC)) p1 → mfz cm h1 D1 (Ψ1 ∪ ΨC) →
      msdrop D1 (mren h1 (Ψ1 ∪ ΨC)) = Ψ1' ∪ ΨC' →
      mconn cm Ψ1' ΨC' (pfuse h1 D1 p1).1 Ψ2' ΨD' (pfuse h ∅ p2').1 →
      Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h1 D1 p1) (pfuse h ∅ p2') (chans_of (mproj ΨC')))) as G2.
    { intros W' p2' Ψb h Ψ1' ΨC' Ψ2' ΨD' h1 D1 HW' [_ HΦ] Hh Hz EΨ Hh1 Hz1 EΨ1 Hcc.
      assert (fside ∅ (mproj Ψb) TUnit p2') as Hs.
      { pose proof (mconn_conn _ _ _ _ _ _ _ Hcc) as Hcc'. rewrite pfuse_empty in Hcc'.
        exact (ren_fside2 h (mproj Ψb) TUnit p2' _ _ _ _ _ tfree_unit Hh (Ekren _ _ _ _ _ Hh EΨ) Hcc'). }
      refine (HΦ h ∅ (pfuse h ∅ p2') (Ψ2' ∪ ΨD') Hs (gfuse_pfuse h ∅ (mproj Ψb) p2' Hh) Hz _ eq_refl Ψ1' ΨC' Ψ2' ΨD' _ eq_refl _ Hcc).
      - rewrite EΨ. apply cmrel_refl.
      - rewrite <-EΨ1. apply (MPbody_gfuse κ cm n _ W' (Ψ1 ∪ ΨC) T p1 _ h1 D1); [done|apply Φfuse_closed|exact X1P|apply Hs1|by apply gfuse_pfuse|done|].
        eapply MPbody_later; [|exact B1]. by eapply wext_trans. }
    exact (pc_clauses _ _ _ _ _ _ _ _ _ _ _ _ _
      (CCtx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD p1 p2 Hn HT Hm (B1 W1 HW1) (B2 W1 HW1) L X1P X2P HP1 HP2 G1 G2)).
  Qed.

  Local Lemma ind2 W Ψb U p2 : Pm κ cm n W Ψb U p2 → Φfuse cm Φ2 W Ψb U p2.
  Proof.
    apply Pm_ind_fuse_wf; [done|exact Φ2_conv|]. intros W' Ψb' U' p2' B2 -> Ψ1 ΨC Ψ2 ΨD p1 -> B1 Hm.
    by apply (step W' Ψ1 ΨC Ψ2 ΨD).
  Qed.

  Local Lemma ind1 W Ψa U p1 : Pm κ cm n W Ψa U p1 → Φfuse cm Φ1 W Ψa U p1.
  Proof.
    apply Pm_ind_fuse_wf; [done|exact Φ1_conv|]. intros W' Ψa' U' p1' B1 -> Ψ1 ΨC Ψ2 ΨD p2 -> HP2 Hm.
    pose proof (mconn_conn _ _ _ _ _ _ _ Hm) as Hc.
    refine (Φfuse_id _ _ _ _ _ _ _ _ (ind2 _ _ _ _ HP2) eq_refl Ψ1 ΨC Ψ2 ΨD p1' eq_refl B1 Hm).
    - rewrite mproj_union. exact (conn_fside2 _ _ _ _ _ _ p2 ∅ TUnit tfree_unit eq_refl Hc).
    - exact (proj2 (mconn_mwf _ _ _ _ _ _ _ Hm)).
  Qed.

  Lemma mconn_level W : MConnL κ cm n W T.
  Proof.
    intros Ψ1 ΨC Ψ2 ΨD p1 p2 HP1 HP2 Hm.
    pose proof (mconn_conn _ _ _ _ _ _ _ Hm) as Hc.
    refine (Φfuse_id _ _ _ _ _ _ _ _ (ind1 _ _ _ _ HP1) eq_refl Ψ1 ΨC Ψ2 ΨD p2 eq_refl HP2 Hm).
    - rewrite mproj_union. exact (conn_fside1 _ _ _ _ _ _ p1 ∅ T HT eq_refl Hc).
    - exact (proj1 (mconn_mwf _ _ _ _ _ _ _ Hm)).
  Qed.
End wrapper.

Lemma mconn_all κ cm T : tfree T → ∀ j W, MConnL κ cm j W T.
Proof.
  intros HT j. induction j as [j IH] using oind. intros W Ψ1 ΨC Ψ2 ΨD p1 p2 HP1 HP2 Hm.
  apply Pm_iff. intros Hj0.
  pose proof (mconn_level κ cm j T HT Hj0 (λ j' W' Hj', IH j' Hj' W') W Ψ1 ΨC Ψ2 ΨD p1 p2 HP1 HP2 Hm) as H.
  by apply Pm_iff in H.
Qed.

(** P-Connect at a mode: two components in P over a cut compose, at one
    ranked world. *)
Theorem sem_pm_connect κ cm n W Ψ1 ΨC Ψ2 ΨD p1 p2 T :
  tfree T →
  Pm κ cm n W (Ψ1 ∪ ΨC) T p1 → Pm κ cm n W (Ψ2 ∪ ΨD) TUnit p2 →
  mconn cm Ψ1 ΨC p1.1 Ψ2 ΨD p2.1 →
  Pm κ cm n W (Ψ1 ∪ Ψ2) T (pconn p1 p2 (chans_of (mproj ΨC))).
Proof. intros HT HP1 HP2 Hm. exact (mconn_all κ cm T HT n W Ψ1 ΨC Ψ2 ΨD p1 p2 HP1 HP2 Hm). Qed.

(** P-Connect at level j and mode None. *)
Definition ConnL (κ : ctable) (j : Ix) (W : world) (T : ty) : Prop :=
  ∀ Σ1 ΣC Σ2 ΣD p1 p2, Prel κ j W (Σ1 ∪ ΣC) T p1 → Prel κ j W (Σ2 ∪ ΣD) TUnit p2 →
    conn Σ1 ΣC p1.1 Σ2 ΣD p2.1 → Prel κ j W (Σ1 ∪ Σ2) T (pconn p1 p2 (chans_of ΣC)).

Lemma conn_all κ T : tfree T → ∀ j W, ConnL κ j W T.
Proof.
  intros HT j W Σ1 ΣC Σ2 ΣD p1 p2 HP1 HP2 Hc.
  pose proof (mconn_all κ None T HT j W (mlift Σ1) (mlift ΣC) (mlift Σ2) (mlift ΣD) p1 p2) as H.
  rewrite !Pm_none_rel, !mproj_union, !mproj_mlift in H.
  apply H; [done|done|]. apply mconn_none. by rewrite !mproj_mlift.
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
