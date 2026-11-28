(** * P-Connect, the context of the step clause (stage S4)

    [ConnL κ j W T] is P-Connect at level j. [cctx] packs what the step
    clause of the composite knows at a level n above 0: T is primitive, the two components q1 and q2 are connected
    over the cut ([conn]), their clauses at n over X1 and X2, P-Connect
    below n ([L]), X1 and X2 inside P, every fusion of a component in P
    ([HP1], [HP2]), and the composite of a fused step of one component
    with the other in P ([G1], [G2]), in W1 and in every world a τ step
    grows W1 to ([G1W], [G2W]). The sections of
    compat/ConnectSteps.v, ConnectCross.v, ConnectLink.v, ConnectTau.v,
    ConnectExt.v and ConnectExtMsg.v take one [cctx] and name its fields
    by [Let]. *)

From GV Require Export compat.Fusion compat.ConnectSplit.

(** ** Side conditions of a fusion of a component *)

(** A component of a cut meets the side conditions of [Prel_gfuse]. *)
Lemma conn_fside1 Σ1 ΣC Σ2 ΣD (C1 C2 : gset chan) (p1 : proc) D U : tfree U → p1.1 = C1 →
  conn Σ1 ΣC C1 Σ2 ΣD C2 → fside D (Σ1 ∪ ΣC) U p1.
Proof.
  intros HU <- Hc. destruct Hc as [_ _ _ Hf1 _ HfC _ H1C _ _ HC1 _]. split_and!; [|done|].
  - rewrite chans_of_union. set_solver.
  - by apply pfree_union.
Qed.

Lemma conn_fside2 Σ1 ΣC Σ2 ΣD (C1 C2 : gset chan) (p2 : proc) D U : tfree U → p2.1 = C2 →
  conn Σ1 ΣC C1 Σ2 ΣD C2 → fside D (Σ2 ∪ ΣD) U p2.
Proof. intros HU E Hc. apply (conn_fside1 Σ2 ΣD Σ1 ΣC C2 C1 p2 D U HU E). by apply conn_sym. Qed.

(** The side conditions pass to a smaller interface. *)
Lemma fside_sub D D' (Σ Σ' : senv) T (p p' : proc) : fside D Σ T p → dom Σ' ⊆ dom Σ → p'.1 = p.1 → fside D' Σ' T p'.
Proof.
  intros (Hd & HT & Hf) Hs E. split_and!; [|done|].
  - rewrite E. intros c H1 H2. apply chans_of_elem in H2 as (u & Hu & <-). apply (Hd (ech u) H1).
    apply chans_of_elem. exists u. split; [set_solver|done].
  - intros o Ho Hdo. apply (Hf o); set_solver.
Qed.

(** A renaming reflects freedom of dual pairs. *)
Lemma pfree_kren h D (Σ : senv) p : fuse_ok h D Σ p → pfree (kren h Σ) → pfree Σ.
Proof.
  intros Hh Hf o Ho Hd. pose proof (fuse_ok_kinj _ _ _ _ Hh) as Hk. destruct Hh as (Hdc & _).
  apply (Hf (h o)); rewrite (kren_dom _ _ Hk); [by apply elem_of_map_2|].
  rewrite <-Hdc. by apply elem_of_map_2.
Qed.

(** A renamed component whose composite satisfies [conn] meets the side
    conditions of [Prel_gfuse]. *)
Lemma ren_fside1 h (Σa : senv) U (p : proc) Σ1' ΣC' Σ2' ΣD' C2 : tfree U →
  fuse_ok h ∅ Σa p → kren h Σa = Σ1' ∪ ΣC' → conn Σ1' ΣC' (pmap h p).1 Σ2' ΣD' C2 →
  fside ∅ Σa U p.
Proof.
  intros HU Hh EΣ Hc. pose proof (fuse_ok_kinj _ _ _ _ Hh) as Hk.
  pose proof (conn_fside1 _ _ _ _ _ _ (pmap h p) ∅ U HU eq_refl Hc) as (Hd' & _ & Hf').
  rewrite <-EΣ in Hd', Hf'. split_and!; [|done|by eapply pfree_kren].
  intros c Hc1 Hc2. apply chans_of_elem in Hc2 as (u & Hu & <-).
  apply (Hd' (gch h (ech u))); [simpl; by apply elem_of_map_2|].
  rewrite <-(ech_gch h u (proj1 Hh)). apply chans_of_elem. exists (h u). split; [|done].
  rewrite (kren_dom _ _ Hk). by apply elem_of_map_2.
Qed.

Lemma ren_fside2 h (Σb : senv) U (p : proc) Σ1' ΣC' Σ2' ΣD' C1 : tfree U →
  fuse_ok h ∅ Σb p → kren h Σb = Σ2' ∪ ΣD' → conn Σ1' ΣC' C1 Σ2' ΣD' (pmap h p).1 →
  fside ∅ Σb U p.
Proof. intros HU Hh EΣ Hc. apply (ren_fside1 h Σb U p Σ2' ΣD' Σ1' ΣC' C1); [done|done|done|by apply conn_sym]. Qed.

(** [conn] reads the interface only up to ≈. *)
Lemma conn_conv Σ1 ΣC Σ2 ΣD C1 C2 Σ1' ΣC' :
  senv_eqv Σ1 Σ1' → senv_eqv ΣC ΣC' → conn Σ1' ΣC' C1 Σ2 ΣD C2 → conn Σ1 ΣC C1 Σ2 ΣD C2.
Proof.
  intros E1 EC [Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
  rewrite <-!(chans_of_conv _ _ E1), <-!(chans_of_conv _ _ EC) in *.
  constructor; try done.
  - apply map_disjoint_dom. rewrite (senv_eqv_dom _ _ E1), (senv_eqv_dom _ _ EC). by apply map_disjoint_dom.
  - split.
    + intros o. rewrite Hcd. by rewrite (senv_eqv_dom _ _ EC).
    + intros o S x Ho. destruct (senv_eqv_lookup _ _ _ _ _ EC Ho) as (S0 & Ho' & HS).
      destruct (Hct o S0 x Ho') as (S' & L & Hsd). exists S'. split; [done|].
      eapply sdual_conv; [exact Hsd|by apply seqv_sym|apply seqv_refl].
  - intros o. rewrite (senv_eqv_dom _ _ E1). apply Hf1.
  - intros o. rewrite (senv_eqv_dom _ _ EC). apply HfC.
Qed.

(** A synchronization of cost κ(give) + κ(take) at level n reads both
    sides at every level j with j + κ(give) + κ(take) ≤ n. *)
Lemma oadd_le_part j a b n : ole (oadd j (a + b)) n → ole (oadd j a) n ∧ ole (oadd j b) n.
Proof. intros H. split; (eapply ole_trans; [|exact H]); apply oadd_mono_r; lia. Qed.

Lemma sync_lt κ j n : ole (oadd j (c_give κ + c_take κ)) n → olt j n.
Proof. apply oadd_lt. pose proof (c_take_pos κ). lia. Qed.

(** ** The cut at a mode

    At mode [Some N] the two views of every cut channel keep the bound N
    ([mcut]) and every view has its counter at most its tickets. *)
Definition mcut (N : fuel) (ΨC ΨD : menv) : Prop :=
  ∀ o en en', ΨC !! o = Some en → ΨD !! edual o = Some en' → mpair N en en'.

Definition mconn (cm : option fuel) (Ψ1 ΨC : menv) (C1 : gset chan) (Ψ2 ΨD : menv) (C2 : gset chan) : Prop :=
  conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2 ∧
  cnt cm (λ N, mcut N ΨC ΨD ∧ mwf Ψ1 ∧ mwf ΨC ∧ mwf Ψ2 ∧ mwf ΨD).

Lemma mcut_sym N ΨC ΨD : (∀ o, o ∈ dom ΨD ↔ edual o ∈ dom ΨC) → mcut N ΨC ΨD → mcut N ΨD ΨC.
Proof.
  intros Hd H o en en' Ho Ho'. apply mpair_sym.
  apply (H (edual o) en' en); [done|by rewrite edual_edual].
Qed.

Lemma mconn_sym cm Ψ1 ΨC C1 Ψ2 ΨD C2 : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2 → mconn cm Ψ2 ΨD C2 Ψ1 ΨC C1.
Proof.
  intros [Hc Hm]. split; [by apply conn_sym|]. destruct cm as [N|]; [|done].
  destruct Hm as (Hcut & W1 & WC & W2 & WD). split_and!; [|done..].
  apply mcut_sym; [|done]. intros o. destruct Hc as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _].
  rewrite <-!dom_mproj. apply Hcd.
Qed.

Lemma mconn_conn cm Ψ1 ΨC C1 Ψ2 ΨD C2 : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2 →
  conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2.
Proof. by intros [? _]. Qed.

(** At mode None the cut reads the protocols and points alone. *)
Lemma mconn_none Ψ1 ΨC C1 Ψ2 ΨD C2 :
  mconn None Ψ1 ΨC C1 Ψ2 ΨD C2 ↔ conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2.
Proof. split; [by intros [? _]|by intros ?]. Qed.

Definition MConnL (κ : ctable) (cm : option fuel) (j : Ix) (W : world) (T : ty) : Prop :=
  ∀ Ψ1 ΨC Ψ2 ΨD p1 p2, Pm κ cm j W (Ψ1 ∪ ΨC) T p1 → Pm κ cm j W (Ψ2 ∪ ΨD) TUnit p2 →
    mconn cm Ψ1 ΨC p1.1 Ψ2 ΨD p2.1 → Pm κ cm j W (Ψ1 ∪ Ψ2) T (pconn p1 p2 (chans_of (mproj ΨC))).

(** One constructor with named premises, as [sth] (compat/PTerm.v). A
    [Record] does not parse here, because the typing notation
    Θ ; Γ ; Δ ⊢ … makes ';' a term token. *)
Inductive cctx (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel)
    (Ψ1 ΨC Ψ2 ΨD : menv) (q1 q2 : proc) : Prop :=
  | CCtx
      (cc_Hn : olt ozero n)
      (cc_HT : tfree T)
      (cc_Hc : mconn cm Ψ1 ΨC q1.1 Ψ2 ΨD q2.1)
      (cc_H1 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 (Ψ1 ∪ ΨC) T q1)
      (cc_H2 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 (Ψ2 ∪ ΨD) TUnit q2)
      (cc_LW : ∀ j W', olt j n → MConnL κ cm j W' T)
      (cc_X1P : ∀ W Ψ T p, X1 W Ψ T p → Pm κ cm n W Ψ T p)
      (cc_X2P : ∀ W Ψ T p, X2 W Ψ T p → Pm κ cm n W Ψ T p)
      (cc_HP1 : ∀ h D, fuse_ok h D (mproj (Ψ1 ∪ ΨC)) q1 → mfz cm h D (Ψ1 ∪ ΨC) →
        Pm κ cm n W1 (msdrop D (mren h (Ψ1 ∪ ΨC))) T (pfuse h D q1))
      (cc_HP2 : ∀ h D, fuse_ok h D (mproj (Ψ2 ∪ ΨD)) q2 → mfz cm h D (Ψ2 ∪ ΨD) →
        Pm κ cm n W1 (msdrop D (mren h (Ψ2 ∪ ΨD))) TUnit (pfuse h D q2))
      (cc_G1W0 : ∀ W' p1' Ψa h Ψ1' ΨC' Ψ2' ΨD' p2', W1 ⊑ W' → X1 W' Ψa T p1' →
        fuse_ok h ∅ (mproj Ψa) p1' → mfz cm h ∅ Ψa →
        msdrop ∅ (mren h Ψa) = Ψ1' ∪ ΨC' → Pm κ cm n W' (Ψ2' ∪ ΨD') TUnit p2' →
        mconn cm Ψ1' ΨC' (pfuse h ∅ p1').1 Ψ2' ΨD' p2'.1 →
        Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h ∅ p1') p2' (chans_of (mproj ΨC'))))
      (cc_G2W0 : ∀ W' p2' Ψb h Ψ1' ΨC' Ψ2' ΨD' h1 D1, W1 ⊑ W' → X2 W' Ψb TUnit p2' →
        fuse_ok h ∅ (mproj Ψb) p2' → mfz cm h ∅ Ψb →
        msdrop ∅ (mren h Ψb) = Ψ2' ∪ ΨD' → fuse_ok h1 D1 (mproj (Ψ1 ∪ ΨC)) q1 → mfz cm h1 D1 (Ψ1 ∪ ΨC) →
        msdrop D1 (mren h1 (Ψ1 ∪ ΨC)) = Ψ1' ∪ ΨC' →
        mconn cm Ψ1' ΨC' (pfuse h1 D1 q1).1 Ψ2' ΨD' (pfuse h ∅ p2').1 →
        Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h1 D1 q1) (pfuse h ∅ p2') (chans_of (mproj ΨC')))).

Section cctx_proj.
  Context κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2 (H : cctx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2).
  Lemma cc_Hn : olt ozero n.
  Proof. by destruct H. Qed.
  Lemma cc_HT : tfree T.
  Proof. by destruct H. Qed.
  Lemma cc_Hm : mconn cm Ψ1 ΨC q1.1 Ψ2 ΨD q2.1.
  Proof. by destruct H. Qed.
  Lemma cc_Hc : conn (mproj Ψ1) (mproj ΨC) q1.1 (mproj Ψ2) (mproj ΨD) q2.1.
  Proof. by destruct H as [? ? [? _]]. Qed.
  Lemma cc_H1 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 (Ψ1 ∪ ΨC) T q1.
  Proof. by destruct H. Qed.
  Lemma cc_H2 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 (Ψ2 ∪ ΨD) TUnit q2.
  Proof. by destruct H. Qed.
  Lemma cc_LW : ∀ j W', olt j n → MConnL κ cm j W' T.
  Proof. by destruct H. Qed.
  Lemma cc_L : ∀ j, olt j n → MConnL κ cm j W1 T.
  Proof. intros j Hj. by apply cc_LW. Qed.
  Lemma cc_X1P : ∀ W Ψ T p, X1 W Ψ T p → Pm κ cm n W Ψ T p.
  Proof. by destruct H. Qed.
  Lemma cc_X2P : ∀ W Ψ T p, X2 W Ψ T p → Pm κ cm n W Ψ T p.
  Proof. by destruct H. Qed.
  Lemma cc_HP1 : ∀ h D, fuse_ok h D (mproj (Ψ1 ∪ ΨC)) q1 → mfz cm h D (Ψ1 ∪ ΨC) →
    Pm κ cm n W1 (msdrop D (mren h (Ψ1 ∪ ΨC))) T (pfuse h D q1).
  Proof. by destruct H. Qed.
  Lemma cc_HP2 : ∀ h D, fuse_ok h D (mproj (Ψ2 ∪ ΨD)) q2 → mfz cm h D (Ψ2 ∪ ΨD) →
    Pm κ cm n W1 (msdrop D (mren h (Ψ2 ∪ ΨD))) TUnit (pfuse h D q2).
  Proof. by destruct H. Qed.
  Lemma cc_G1W : ∀ W' p1' Ψa h Ψ1' ΨC' Ψ2' ΨD' p2', W1 ⊑ W' → X1 W' Ψa T p1' →
    fuse_ok h ∅ (mproj Ψa) p1' → mfz cm h ∅ Ψa →
    msdrop ∅ (mren h Ψa) = Ψ1' ∪ ΨC' → Pm κ cm n W' (Ψ2' ∪ ΨD') TUnit p2' →
    mconn cm Ψ1' ΨC' (pfuse h ∅ p1').1 Ψ2' ΨD' p2'.1 →
    Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h ∅ p1') p2' (chans_of (mproj ΨC'))).
  Proof. by destruct H. Qed.
  Lemma cc_G1 : ∀ p1' Ψa h Ψ1' ΨC' Ψ2' ΨD' p2', X1 W1 Ψa T p1' →
    fuse_ok h ∅ (mproj Ψa) p1' → mfz cm h ∅ Ψa →
    msdrop ∅ (mren h Ψa) = Ψ1' ∪ ΨC' → Pm κ cm n W1 (Ψ2' ∪ ΨD') TUnit p2' →
    mconn cm Ψ1' ΨC' (pfuse h ∅ p1').1 Ψ2' ΨD' p2'.1 →
    Pm κ cm n W1 (Ψ1' ∪ Ψ2') T (pconn (pfuse h ∅ p1') p2' (chans_of (mproj ΨC'))).
  Proof. intros. eapply cc_G1W; [apply wext_refl|done..]. Qed.
  Lemma cc_G2W : ∀ W' p2' Ψb h Ψ1' ΨC' Ψ2' ΨD' h1 D1, W1 ⊑ W' → X2 W' Ψb TUnit p2' →
    fuse_ok h ∅ (mproj Ψb) p2' → mfz cm h ∅ Ψb →
    msdrop ∅ (mren h Ψb) = Ψ2' ∪ ΨD' → fuse_ok h1 D1 (mproj (Ψ1 ∪ ΨC)) q1 → mfz cm h1 D1 (Ψ1 ∪ ΨC) →
    msdrop D1 (mren h1 (Ψ1 ∪ ΨC)) = Ψ1' ∪ ΨC' →
    mconn cm Ψ1' ΨC' (pfuse h1 D1 q1).1 Ψ2' ΨD' (pfuse h ∅ p2').1 →
    Pm κ cm n W' (Ψ1' ∪ Ψ2') T (pconn (pfuse h1 D1 q1) (pfuse h ∅ p2') (chans_of (mproj ΨC'))).
  Proof. by destruct H. Qed.
  Lemma cc_G2 : ∀ p2' Ψb h Ψ1' ΨC' Ψ2' ΨD' h1 D1, X2 W1 Ψb TUnit p2' →
    fuse_ok h ∅ (mproj Ψb) p2' → mfz cm h ∅ Ψb →
    msdrop ∅ (mren h Ψb) = Ψ2' ∪ ΨD' → fuse_ok h1 D1 (mproj (Ψ1 ∪ ΨC)) q1 → mfz cm h1 D1 (Ψ1 ∪ ΨC) →
    msdrop D1 (mren h1 (Ψ1 ∪ ΨC)) = Ψ1' ∪ ΨC' →
    mconn cm Ψ1' ΨC' (pfuse h1 D1 q1).1 Ψ2' ΨD' (pfuse h ∅ p2').1 →
    Pm κ cm n W1 (Ψ1' ∪ Ψ2') T (pconn (pfuse h1 D1 q1) (pfuse h ∅ p2') (chans_of (mproj ΨC'))).
  Proof. intros. eapply cc_G2W; [apply wext_refl|done..]. Qed.
End cctx_proj.
Arguments cc_Hn {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_HT {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_Hm {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_Hc {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_H1 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_H2 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_L {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_X1P {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_X2P {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_HP1 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_HP2 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_G1 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_G2 {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_G1W {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_G2W {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cc_LW {_ _ _ _ _ _ _ _ _ _ _ _ _} _.

(** The views of the components are well formed. *)
Lemma mconn_mwf cm Ψ1 ΨC C1 Ψ2 ΨD C2 : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2 →
  cnt cm (λ _, mwf (Ψ1 ∪ ΨC)) ∧ cnt cm (λ _, mwf (Ψ2 ∪ ΨD)).
Proof.
  intros [_ Hm]. destruct cm as [N|]; [|done]. destruct Hm as (_ & W1 & WC & W2 & WD).
  split; intros o en Ho; apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]]; eauto.
Qed.

(** [set_solver] with the premises of [cctx] that are no facts about sets
    cleared first. Their unfolding is most of the time [set_solver]
    spends in the sections that name them. *)
Ltac cc_set_solver :=
  repeat match goal with
  | H := cc_G1 _ |- _ => clear H | H := cc_G2 _ |- _ => clear H
  | H := cc_HP1 _ |- _ => clear H | H := cc_HP2 _ |- _ => clear H
  | H := cc_H1 _ |- _ => clear H | H := cc_H2 _ |- _ => clear H
  | H := cc_L _ |- _ => clear H | H := cc_Hn _ |- _ => clear H | H := cc_X1P _ |- _ => clear H | H := cc_X2P _ |- _ => clear H
  | H := cc_Hm _ |- _ => clear H
  end; set_solver.

(** ** Facts on views the composite reads *)

Lemma mren_held_id (g : cend → cend) (Ψ : menv) : (∀ o, o ∈ dom Ψ → g o = o) → mren g Ψ = Ψ.
Proof. apply gren_id. Qed.

(** A mixed link lowers the tickets of the entry below its counter, so
    the bound N with any partner of the old entry carries over. *)
Lemma mixfit_tsum N en en' m'' : mixfit N en en' → fle en.2.1 en.2.2 → tsum_ok N en.2.2 m'' →
  tsum_ok N en'.2.2 m''.
Proof.
  intros (_ & _ & _ & mc & fc & H1 & _ & H3 & _) Hw H. unfold tsum_ok, lgt in *.
  destruct N as [k|]; [|apply fle_inf].
  destruct en as [sx [f m]], en' as [sx' [f' m']]; simpl in *.
  destruct f, m, m', m'', mc; simpl in *; lia.
Qed.

Lemma mixfit_mwf N en en' : mixfit N en en' → fle en'.2.1 en'.2.2.
Proof. by intros (_ & _ & ? & _). Qed.

Lemma mwf_insert Ψ o en : mwf Ψ → fle en.2.1 en.2.2 → mwf (<[o := en]> Ψ).
Proof.
  intros H He o' en' Ho. destruct (decide (o = o')) as [->|Hne].
  - rewrite lookup_insert_eq in Ho. by injection Ho as <-.
  - rewrite lookup_insert_ne in Ho by done. by apply (H o').
Qed.

Lemma mwf_sub Ψ Ψ' : Ψ' ⊆ Ψ → mwf Ψ → mwf Ψ'.
Proof. intros Hs H o en Ho. apply (H o). by eapply lookup_weaken. Qed.

Lemma mwf_union Ψ1 Ψ2 : mwf Ψ1 → mwf Ψ2 → mwf (Ψ1 ∪ Ψ2).
Proof. intros H1 H2 o en Ho. apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]]; eauto. Qed.

Lemma mwf_delete Ψ o : mwf Ψ → mwf (delete o Ψ).
Proof. intros H o' en Ho. apply lookup_delete_Some in Ho as [_ Ho]. eauto. Qed.

Lemma mwf_union_inv Ψ1 Ψ2 : Ψ1 ##ₘ Ψ2 → mwf (Ψ1 ∪ Ψ2) → mwf Ψ1 ∧ mwf Ψ2.
Proof.
  intros Hd H. split; intros o en Ho; apply (H o).
  - by apply lookup_union_Some_l.
  - by apply lookup_union_Some_r.
Qed.

(** Two environments that sit inside a third and hold the same ends are
    equal. *)
Lemma submap_dom_eq (X Y S : menv) : X ⊆ S → Y ⊆ S → dom X = dom Y → X = Y.
Proof.
  intros HX HY Hd. apply map_eq. intros o. destruct (X !! o) as [v|] eqn:E.
  - assert (o ∈ dom Y) as [w Hw]%elem_of_dom by (rewrite <-Hd; by eapply elem_of_dom_2).
    rewrite Hw. pose proof (lookup_weaken _ _ _ _ E HX) as A. pose proof (lookup_weaken _ _ _ _ Hw HY) as B. congruence.
  - symmetry. apply not_elem_of_dom. rewrite <-Hd. by apply not_elem_of_dom.
Qed.

(** A split of the projection of a split environment. *)
Lemma msplit_union (Ψ Ψ1 ΨC : menv) : mproj Ψ = mproj Ψ1 ∪ mproj ΨC → mproj Ψ1 ##ₘ mproj ΨC →
  ∃ Ψ1' ΨC', Ψ = Ψ1' ∪ ΨC' ∧ mproj Ψ1' = mproj Ψ1 ∧ mproj ΨC' = mproj ΨC.
Proof.
  intros HΨ Hd. destruct (msplit Ψ (mproj Ψ1) (mproj ΨC) Hd HΨ) as (A & B & -> & _ & HA & HB).
  by exists A, B.
Qed.

Lemma mfz_nil cm g Ψ : cnt cm (λ _, mwf Ψ) → mfz cm g ∅ Ψ.
Proof.
  destruct cm as [N|]; simpl; [|done]. intros Hw. split; [|done].
  intros o en en' Ho. set_solver.
Qed.

(** A cut end may change its protocol up to ≈ at its point. *)
Lemma conn_retypeC Σ1 ΣC C1 Σ2 ΣD C2 o S S' x :
  conn Σ1 ΣC C1 Σ2 ΣD C2 → ΣC !! o = Some (S, x) → seqv S' S →
  conn Σ1 (<[o := (S', x)]> ΣC) C1 Σ2 ΣD C2.
Proof.
  intros Hc Ho Hs. eapply conn_conv; [apply senv_eqv_refl| |exact Hc].
  rewrite <-(insert_id ΣC o (S, x)) at 2 by done. apply senv_eqv_insert; [apply senv_eqv_refl|done].
Qed.

Lemma lookup_mproj_union_l (Ψ1 Ψ2 : menv) o sx : mproj Ψ1 !! o = Some sx → mproj (Ψ1 ∪ Ψ2) !! o = Some sx.
Proof. intros H. rewrite mproj_union. by apply lookup_union_Some_l. Qed.

(** ** A τ step of one component, seen by the composite

    One component holds the interface ends ΨA and the cut ends ΨX, the
    other holds ΨB and ΨY. A τ step of the component whose solo links
    remove its own restricted channels changes at most one entry, at a
    mixed link. An interface end is then also mixed for the composite,
    and a cut end changes its view within the bound of its cut channel. *)

Lemma senv_eqv_mixfit N (Ψ : menv) o en en' : Ψ !! o = Some en → mixfit N en en' →
  senv_eqv (mproj Ψ) (mproj (<[o := en']> Ψ)).
Proof.
  intros Ho (Hx & Hs & _). rewrite mproj_insert.
  assert (mproj Ψ !! o = Some en.1) as Hp by (by rewrite lookup_mproj, Ho).
  destruct en as [[S x] fm], en' as [[S' x'] fm']; simpl in *. subst x'.
  rewrite <-(insert_id (mproj Ψ) o (S, x)) at 1 by done.
  apply senv_eqv_insert; [apply senv_eqv_refl|by apply ssub_df].
Qed.

Lemma side_ctau cm (ΨA ΨX ΨB ΨY : menv) (Cown Ccomp : gset chan) ev Ψa :
  ΨA ##ₘ ΨX → (∀ o, o ∈ dom ΨX → o ∉ dom ΨA ∧ o ∉ dom ΨB) →
  Cown ⊆ Ccomp → (∀ o, o ∈ dom ΨX → ech o ∈ Ccomp) → (∀ o, o ∈ dom (ΨA ∪ ΨB) → ech o ∉ Ccomp) →
  (∀ i c o, ev = EvSolo i (LSess (SLink ({[c]} ∪ {[o]}))) (PickLink c o) → ech c ∈ Cown) →
  ctau cm Cown ev (ΨA ∪ ΨX) Ψa →
  cnt cm (λ N, mcut N ΨX ΨY ∧ mwf ΨA ∧ mwf ΨX) →
  ∃ ΨA' ΨX', Ψa = ΨA' ∪ ΨX' ∧ senv_eqv (mproj ΨA) (mproj ΨA') ∧ senv_eqv (mproj ΨX) (mproj ΨX') ∧
    dom ΨA' = dom ΨA ∧ dom ΨX' = dom ΨX ∧
    ctau cm Ccomp ev (ΨA ∪ ΨB) (ΨA' ∪ ΨB) ∧ cnt cm (λ N, mcut N ΨX' ΨY ∧ mwf ΨA' ∧ mwf ΨX').
Proof.
  intros HAX HX HC HXC HAB Hloc Hct Hm. destruct cm as [N|].
  - destruct Hct as [[Hm1 Hm2] Hh]. destruct Hm as (Hcut & WA & WX).
    assert (∀ o, mlinked Ccomp (ΨA ∪ ΨB) ev o → mlinked Cown (ΨA ∪ ΨX) ev o ∨ o ∈ dom ΨB) as Hback.
    { intros o (i & c & Hev & Hc & Ho). rewrite dom_union_L, elem_of_union in Ho.
      destruct Ho as [Ho|Ho]; [left|by right]. exists i, c. split_and!; [done|by eapply Hloc|].
      rewrite dom_union_L. set_solver. }
    assert (mheld Ccomp (ΨA ∪ ΨB) ev) as Hh'.
    { intros i c o Hev Hc. destruct (Hh i c o Hev (Hloc _ _ _ Hev)) as [Ho|Ho]; [|right; set_solver].
      rewrite dom_union_L, elem_of_union in Ho. destruct Ho as [Ho|Ho]; [left; rewrite dom_union_L; set_solver|].
      right. by apply HXC. }
    destruct (mlinked_dec Cown (ΨA ∪ ΨX) ev) as [[o Ho]|Hno].
    + destruct (Hm1 o Ho) as (en & en' & E & Hfit & ->).
      destruct Ho as (i & c & Hev & Hc & _).
      apply lookup_union_Some_raw in E as [EA|[NA EX]].
      * exists (<[o := en']> ΨA), ΨX. split_and!.
        -- by rewrite insert_union_l.
        -- by eapply senv_eqv_mixfit.
        -- apply senv_eqv_refl.
        -- rewrite dom_insert_L. apply elem_of_dom_2 in EA. set_solver.
        -- done.
        -- split; [split|done].
           ++ intros o' (i' & c' & Hev' & _ & _). rewrite Hev in Hev'. injection Hev'. intros; subst.
              exists en, en'. split_and!; [by apply lookup_union_Some_l|done|by rewrite insert_union_l].
           ++ intros Hn. exfalso. apply (Hn o). exists i, c. split_and!; [done|by apply HC|].
              rewrite dom_union_L. apply elem_of_dom_2 in EA. set_solver.
        -- split_and!; [done|apply mwf_insert; [done|by eapply mixfit_mwf]|done].
      * exists ΨA, (<[o := en']> ΨX). split_and!.
        -- by rewrite insert_union_r.
        -- apply senv_eqv_refl.
        -- by eapply senv_eqv_mixfit.
        -- done.
        -- rewrite dom_insert_L. apply elem_of_dom_2 in EX. set_solver.
        -- split; [split|done].
           ++ intros o' (i' & c' & Hev' & _ & Ho'). rewrite Hev in Hev'. injection Hev'. intros; subst.
              exfalso. apply elem_of_dom_2 in EX. destruct (HX _ EX) as [N1 N2].
              rewrite dom_union_L in Ho'. set_solver.
           ++ intros _. done.
        -- split_and!; [|done|apply mwf_insert; [done|by eapply mixfit_mwf]].
           intros o' e1 e2 H1 H2. destruct (decide (o = o')) as [->|Hne].
           ++ rewrite lookup_insert_eq in H1. injection H1 as <-.
              eapply mpair_mixfit; [by apply (WX o')|exact Hfit|by apply (Hcut o')].
           ++ rewrite lookup_insert_ne in H1 by done. by apply (Hcut o').
    + assert (Ψa = ΨA ∪ ΨX) as -> by (by apply Hm2).
      exists ΨA, ΨX. split_and!; [done|apply senv_eqv_refl|apply senv_eqv_refl|done|done| |by split_and!].
      split; [split|done].
      * intros o Ho. exfalso. destruct (Hback o Ho) as [Ho'|Ho']; [by apply (Hno o)|].
        destruct Ho as (i & c & Hev & Hc & _). destruct (Hh i c o Hev (Hloc _ _ _ Hev)) as [Hd|Hd].
        -- rewrite dom_union_L, elem_of_union in Hd. destruct Hd as [Hd|Hd].
           ++ apply (Hno o). exists i, c. split_and!; [done|by eapply Hloc|rewrite dom_union_L; set_solver].
           ++ destruct (HX _ Hd) as [_ N2]. done.
        -- apply (HAB o); [rewrite dom_union_L; set_solver|]. by apply HC.
      * done.
  - simpl in Hct. rewrite mproj_union in Hct.
    destruct (msplit_union Ψa ΨA ΨX Hct) as (ΨA' & ΨX' & -> & EA & EX); [by apply mdisj|].
    exists ΨA', ΨX'. split_and!; [done|rewrite EA; apply senv_eqv_refl|rewrite EX; apply senv_eqv_refl
      |by rewrite <-dom_mproj, EA, dom_mproj|by rewrite <-dom_mproj, EX, dom_mproj| |done].
    simpl. by rewrite !mproj_union, EA.
Qed.

(** ** Re-splitting an [menv] by the composite's interface *)

Definition mfin (Σ : senv) (E : menv) : menv := filter (λ kv : cend * mentry, kv.1 ∈ dom Σ) E.
Definition mfout (Σ : senv) (E : menv) : menv := filter (λ kv : cend * mentry, kv.1 ∉ dom Σ) E.

Lemma mfin_fout Σ E : mfin Σ E ∪ mfout Σ E = E.
Proof. apply map_filter_union_complement. Qed.

Lemma mproj_mfin Σ E : mproj (mfin Σ E) = fin Σ (mproj E).
Proof. unfold mfin, fin. apply mproj_filter. by intros. Qed.

Lemma mproj_mfout Σ E : mproj (mfout Σ E) = fout Σ (mproj E).
Proof. unfold mfout, fout. apply mproj_filter. by intros. Qed.

Lemma mfin_lookup Σ E o en : mfin Σ E !! o = Some en ↔ E !! o = Some en ∧ o ∈ dom Σ.
Proof. unfold mfin. by rewrite map_lookup_filter_Some. Qed.

Lemma mfout_lookup Σ E o en : mfout Σ E !! o = Some en ↔ E !! o = Some en ∧ o ∉ dom Σ.
Proof. unfold mfout. by rewrite map_lookup_filter_Some. Qed.

Lemma mwf_mfin Σ E : mwf E → mwf (mfin Σ E).
Proof. intros H o en [Ho _]%mfin_lookup. by apply (H o). Qed.

Lemma mwf_mfout Σ E : mwf E → mwf (mfout Σ E).
Proof. intros H o en [Ho _]%mfout_lookup. by apply (H o). Qed.

Lemma mrecv_env_lookup Ψ Ψin o en : mrecv_env Ψ Ψin !! o = Some en →
  (Ψ !! o = Some en ∧ edual o ∉ dom Ψin) ∨ (Ψin !! o = Some en ∧ edual o ∉ dom Ψ ∧ edual o ∉ dom Ψin).
Proof.
  unfold mrecv_env. intros H. apply lookup_union_Some_raw in H as [H|[_ H]].
  - apply map_lookup_filter_Some in H as [H1 H2]. by left.
  - apply map_lookup_filter_Some in H as [H1 [H2 H3]]. by right.
Qed.

Lemma mwf_mrecv_env Ψ Ψin : mwf Ψ → mwf Ψin → mwf (mrecv_env Ψ Ψin).
Proof.
  intros H1 H2 o en Ho. destruct (mrecv_env_lookup _ _ _ _ Ho) as [[Ho' _]|[Ho' _]]; eauto.
Qed.

(** Views from entries: an environment whose every entry has a view in Y,
    on the same ends, is below Y. *)
Lemma mle_of_entries (X Y : menv) : dom X = dom Y →
  (∀ o en, X !! o = Some en → ∃ en', Y !! o = Some en' ∧ eleq en en') → mle X Y.
Proof.
  intros Hd H o. destruct (X !! o) as [en|] eqn:E.
  - destruct (H o en E) as (en' & -> & He). by constructor.
  - assert (Y !! o = None) as -> by (apply not_elem_of_dom; rewrite <-Hd; by apply not_elem_of_dom).
    constructor.
Qed.

(** At mode None, the same protocols and points. *)
Lemma cmrel_none_eq (X Y : menv) : mproj X = mproj Y → cmrel None X Y.
Proof. intros H. simpl. rewrite H. apply senv_eqv_refl. Qed.

Lemma cmrel_of cm (X Y : menv) : mproj X = mproj Y →
  (∀ N, cm = Some N → ∀ o en, X !! o = Some en → ∃ en', Y !! o = Some en' ∧ eleq en en') → cmrel cm X Y.
Proof.
  intros Hp H. destruct cm as [N|].
  - apply mle_of_entries; [by rewrite <-!dom_mproj, Hp|]. exact (H N eq_refl).
  - by apply cmrel_none_eq.
Qed.

(** A moved entry sits below its view (Q-Send). *)
Lemma mhop_eleq Ψv Ψout o en en' : mhop Ψv Ψout → Ψv !! o = Some en → Ψout !! o = Some en' →
  en'.1 = en.1 → eleq en' en.
Proof.
  intros [_ H] Hv Ho Hp. destruct (H o en en' Hv Ho) as [H1 H2]. split_and!; [done| |done].
  eapply fle_trans; [exact H1|]. destruct en as [? [[f|] ?]]; simpl; [lia|done].
Qed.

(** The protocol of a moved end in the payload environment. *)
Lemma payload_proj (Ψv Ψout : menv) (Θe : senv) o en en' :
  mproj Ψout = mproj Ψv ∪ Θe → Ψv !! o = Some en → Ψout !! o = Some en' → en'.1 = en.1.
Proof.
  intros Hp Hv Ho. assert (mproj Ψout !! o = Some en'.1) as A by (by rewrite lookup_mproj, Ho).
  rewrite Hp, lookup_union in A. rewrite lookup_mproj, Hv in A. simpl in A.
  destruct (Θe !! o); simpl in A; by injection A.
Qed.

(** A condition at every mode, read without a case on the mode. *)
Lemma cnt_intro (cm : option fuel) (P : fuel → Prop) : (∀ N, cm = Some N → P N) → cnt cm P.
Proof. destruct cm; simpl; [|done]. eauto. Qed.

Lemma cnt_elim (cm : option fuel) (P : fuel → Prop) N : cm = Some N → cnt cm P → P N.
Proof. by intros ->. Qed.
