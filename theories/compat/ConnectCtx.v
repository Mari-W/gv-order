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


(** ** The cut over held ends

    The composite of q1 = (C1, M1) and q2 = (C2, M2) over the cut K is
    [qconn q1 q2 K] = (C1 ∪ C2 ∪ K, M1 ∪ M2), the thread maps disjoint,
    and its held ends are hforget K (Ξ1 ∪ Ξ2): the cut channels become
    restricted, an idle cut pair leaves, a live one forgets its protocol.
    [hconn] splits the interface of each side into its own part and the
    cut part (as [conn]), and at mode [Some N] the two entries of every
    cut channel make a pair up to idleness ([hcut], [mpairi]). *)

Definition hcut (N : fuel) (K : gset chan) (Ξ1 Ξ2 : held) : Prop :=
  ∀ o he he', ech o ∈ K → Ξ1 !! o = Some he → Ξ2 !! edual o = Some he' → mpairi N he.2 he'.2.

Definition qconn (q1 q2 : config) (K : gset chan) : config := (q1.1 ∪ q2.1 ∪ K, q1.2 ∪ q2.2).

Definition hconn (cm : option fuel) (Ξ1 : held) (q1 : config) (Ξ2 : held) (q2 : config)
    (Σ1 ΣC Σ2 ΣD : senv) : Prop :=
  mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC ∧ mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD ∧ q1.2 ##ₘ q2.2 ∧
  conn Σ1 ΣC q1.1 Σ2 ΣD q2.1 ∧ cnt cm (λ N, hcut N (chans_of ΣC) Ξ1 Ξ2).

Section hconn_facts.
  Context (cm : option fuel) (Ξ1 Ξ2 : held) (q1 q2 : config) (Σ1 ΣC Σ2 ΣD : senv).
  Context (H : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD).

  Lemma hc_E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. by destruct H. Qed.
  Lemma hc_E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. by destruct H as (_ & ? & _). Qed.
  Lemma hc_M : q1.2 ##ₘ q2.2.
  Proof. by destruct H as (_ & _ & ? & _). Qed.
  Lemma hc_conn : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. by destruct H as (_ & _ & _ & ? & _). Qed.
  Lemma hc_cut : cnt cm (λ N, hcut N (chans_of ΣC) Ξ1 Ξ2).
  Proof. by destruct H as (_ & _ & _ & _ & ?). Qed.

  Lemma hc_look1 o : (Σ1 ∪ ΣC) !! o = if decide (ech o ∈ q1.1) then None else hfst Ξ1 !! o.
  Proof. by rewrite <-hc_E1, lookup_mproj_hifc. Qed.
  Lemma hc_look2 o : (Σ2 ∪ ΣD) !! o = if decide (ech o ∈ q2.1) then None else hfst Ξ2 !! o.
  Proof. by rewrite <-hc_E2, lookup_mproj_hifc. Qed.

  (** Every held end of a side is on a restricted channel of that side or
      in its interface. *)
  Lemma hc_dom1 o : o ∈ dom Ξ1 → ech o ∈ q1.1 ∨ o ∈ dom (Σ1 ∪ ΣC).
  Proof.
    intros Ho. destruct (decide (ech o ∈ q1.1)) as [|Nc]; [by left|right].
    rewrite <-hc_E1, dom_mproj. apply dom_hifc. by split.
  Qed.
  Lemma hc_dom2 o : o ∈ dom Ξ2 → ech o ∈ q2.1 ∨ o ∈ dom (Σ2 ∪ ΣD).
  Proof.
    intros Ho. destruct (decide (ech o ∈ q2.1)) as [|Nc]; [by left|right].
    rewrite <-hc_E2, dom_mproj. apply dom_hifc. by split.
  Qed.
  Lemma hc_sub1 o : o ∈ dom (Σ1 ∪ ΣC) → o ∈ dom Ξ1 ∧ ech o ∉ q1.1.
  Proof. rewrite <-hc_E1, dom_mproj, dom_hifc. tauto. Qed.
  Lemma hc_sub2 o : o ∈ dom (Σ2 ∪ ΣD) → o ∈ dom Ξ2 ∧ ech o ∉ q2.1.
  Proof. rewrite <-hc_E2, dom_mproj, dom_hifc. tauto. Qed.

  Lemma hc_KD : chans_of ΣD = chans_of ΣC.
  Proof. destruct hc_conn. by apply cut_dual_chans. Qed.

  (** The channels of each side. *)
  Lemma hc_ch1 o : o ∈ dom Ξ1 → ech o ∈ q1.1 ∨ ech o ∈ chans_of Σ1 ∨ ech o ∈ chans_of ΣC.
  Proof.
    intros Ho. destruct (hc_dom1 o Ho) as [|Hd]; [by left|right].
    rewrite dom_union_L, elem_of_union in Hd. destruct Hd as [A|A]; [left|right]; by apply elem_of_chans_of.
  Qed.
  Lemma hc_ch2 o : o ∈ dom Ξ2 → ech o ∈ q2.1 ∨ ech o ∈ chans_of Σ2 ∨ ech o ∈ chans_of ΣC.
  Proof.
    intros Ho. destruct (hc_dom2 o Ho) as [|Hd]; [by left|right].
    rewrite dom_union_L, elem_of_union in Hd. destruct Hd as [A|A]; [left|right]; [|rewrite <-hc_KD]; by apply elem_of_chans_of.
  Qed.

  Lemma hc_disj : dom Ξ1 ## dom Ξ2.
  Proof.
    intros o Ho1 Ho2. pose proof hc_conn as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_ch1 o Ho1) as [A|[A|A]], (hc_ch2 o Ho2) as [B|[B|B]].
    - by apply (HCC (ech o)).
    - apply (HC1 (ech o) A). set_solver.
    - apply (HC1 (ech o) A). set_solver.
    - apply (HC2 (ech o) B). set_solver.
    - by apply (H12 (ech o)).
    - by apply (H1C (ech o)).
    - apply (HC2 (ech o) B). set_solver.
    - by apply (H2C (ech o)).
    - destruct (hc_dom1 o Ho1) as [Hc|Hd]; [apply (HC1 (ech o) Hc); set_solver|].
      destruct (hc_dom2 o Ho2) as [Hc|Hd']; [apply (HC2 (ech o) Hc); set_solver|].
      rewrite dom_union_L, elem_of_union in Hd, Hd'.
      destruct Hd as [Hd|Hd], Hd' as [Hd'|Hd'].
      + apply (H12 (ech o)); by apply elem_of_chans_of.
      + apply (H1C (ech o)); [by apply elem_of_chans_of|]. rewrite <-hc_KD. by apply elem_of_chans_of.
      + apply (H2C (ech o)); [by apply elem_of_chans_of|by apply elem_of_chans_of].
      + apply (HfC o); [done|]. by apply Hcd.
  Qed.

  (** The interface of the composite. *)
  Lemma hc_iface : mproj (hifc (qconn q1 q2 (chans_of ΣC)).1 (Ξ1 ∪ Ξ2)) = Σ1 ∪ Σ2.
  Proof.
    pose proof hc_conn as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof hc_KD as HKD.
    apply map_eq. intros o. rewrite lookup_mproj_hifc. simpl.
    assert (∀ o, o ∈ dom Σ1 → ech o ∉ q1.1 ∪ q2.1 ∪ chans_of ΣC ∧ o ∉ dom Σ2) as F1.
    { intros u Hu. apply elem_of_chans_of in Hu as Hc. split; [set_solver|]. intros Hu2.
      apply (H12 (ech u)); [done|by apply elem_of_chans_of]. }
    assert (∀ o, o ∈ dom Σ2 → ech o ∉ q1.1 ∪ q2.1 ∪ chans_of ΣC ∧ o ∉ dom Σ1) as F2.
    { intros u Hu. apply elem_of_chans_of in Hu as Hc. split; [set_solver|]. intros Hu1.
      apply (H12 (ech u)); [by apply elem_of_chans_of|done]. }
    rewrite lookup_hfst, lookup_union.
    destruct (Ξ1 !! o) as [he1|] eqn:E1, (Ξ2 !! o) as [he2|] eqn:E2.
    - exfalso. apply (hc_disj o); by eapply elem_of_dom_2.
    - simpl. pose proof (hc_look1 o) as L. rewrite lookup_hfst, E1 in L. simpl in L.
      destruct (decide (ech o ∈ q1.1 ∪ q2.1 ∪ chans_of ΣC)) as [Hc|Hc].
      + symmetry. apply lookup_union_None. split.
        * apply not_elem_of_dom. intros A. by apply (proj1 (F1 o A)).
        * apply not_elem_of_dom. intros A. by apply (proj1 (F2 o A)).
      + destruct (decide (ech o ∈ q1.1)) as [Hc1|Hc1]; [exfalso; apply Hc; set_solver|].
        apply lookup_union_Some_raw in L as [L|[L0 L]].
        * symmetry. by apply lookup_union_Some_l.
        * exfalso. apply Hc. apply elem_of_union_r. apply elem_of_chans_of. by eapply elem_of_dom_2.
    - simpl. pose proof (hc_look2 o) as L. rewrite lookup_hfst, E2 in L. simpl in L.
      destruct (decide (ech o ∈ q1.1 ∪ q2.1 ∪ chans_of ΣC)) as [Hc|Hc].
      + symmetry. apply lookup_union_None. split.
        * apply not_elem_of_dom. intros A. by apply (proj1 (F1 o A)).
        * apply not_elem_of_dom. intros A. by apply (proj1 (F2 o A)).
      + destruct (decide (ech o ∈ q2.1)) as [Hc2|Hc2]; [exfalso; apply Hc; set_solver|].
        apply lookup_union_Some_raw in L as [L|[L0 L]].
        * symmetry. apply lookup_union_Some_raw. right. split; [|done].
          apply not_elem_of_dom. intros A. by apply (proj2 (F2 o (elem_of_dom_2 _ _ _ L))).
        * exfalso. apply Hc. apply elem_of_union_r. rewrite <-HKD. apply elem_of_chans_of. by eapply elem_of_dom_2.
    - simpl. destruct (decide (ech o ∈ q1.1 ∪ q2.1 ∪ chans_of ΣC)); symmetry; apply lookup_union_None; split; apply not_elem_of_dom; intros A.
      + apply not_elem_of_dom in E1. apply E1, (proj1 (hc_sub1 o ltac:(rewrite dom_union_L; set_solver))).
      + apply not_elem_of_dom in E2. apply E2, (proj1 (hc_sub2 o ltac:(rewrite dom_union_L; set_solver))).
      + apply not_elem_of_dom in E1. apply E1, (proj1 (hc_sub1 o ltac:(rewrite dom_union_L; set_solver))).
      + apply not_elem_of_dom in E2. apply E2, (proj1 (hc_sub2 o ltac:(rewrite dom_union_L; set_solver))).
  Qed.

  Lemma hc_iface_f : mproj (hifc (qconn q1 q2 (chans_of ΣC)).1 (hforget (chans_of ΣC) (Ξ1 ∪ Ξ2))) = Σ1 ∪ Σ2.
  Proof. rewrite hifc_hforget; [exact hc_iface|simpl; set_solver]. Qed.

  Lemma hc_erase : erase (qconn q1 q2 (chans_of ΣC)) = pconn (erase q1) (erase q2) (chans_of ΣC).
  Proof. unfold erase, pconn, qconn. simpl. by rewrite soup_union by exact hc_M. Qed.
End hconn_facts.

Lemma hcut_sym N K Ξ1 Ξ2 : hcut N K Ξ1 Ξ2 → hcut N K Ξ2 Ξ1.
Proof.
  intros H o he he' Ho E1 E2. apply mpairi_sym. apply (H (edual o) he' he); [by rewrite ech_edual|done|by rewrite edual_edual].
Qed.

Lemma hconn_sym cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD →
  hconn cm Ξ2 q2 Ξ1 q1 Σ2 ΣD Σ1 ΣC.
Proof.
  intros H. pose proof (hc_KD _ _ _ _ _ _ _ _ _ H) as HKD. destruct H as (E1 & E2 & HM & Hc & Hk).
  split_and!; [done|done|by apply map_disjoint_sym|by apply conn_sym|]. rewrite HKD.
  destruct cm; [|done]. by apply hcut_sym.
Qed.

(** P-Connect at level j. *)
Definition MConnL (κ : ctable) (cm : option fuel) (j : Ix) (W : world) (T : ty) : Prop :=
  ∀ Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD, Pm κ cm j W Ξ1 T q1 → Pm κ cm j W Ξ2 TUnit q2 →
    hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD → Pm κ cm j W (hforget (chans_of ΣC) (Ξ1 ∪ Ξ2)) T (qconn q1 q2 (chans_of ΣC)).

(** A component fused and its held ends, at a mode. *)
Definition fz (cm : option fuel) (Ξ : held) (T : ty) (q : config) (h : cend → cend) (D : gset chan)
    (q' : config) (Ξ' : held) : Prop :=
  fside D (mproj (hifc q.1 Ξ)) T (erase q) ∧ qfuse h D (mproj (hifc q.1 Ξ)) q q' ∧ hfz cm h D Ξ ∧
  hcrel cm q'.1 (hforget D (gren h Ξ)) Ξ'.

(** One constructor with named premises, as [sth] (compat/PTerm.v). A
    [Record] does not parse here, because the typing notation
    Θ ; Γ ; Δ ⊢ … makes ';' a term token. *)
Inductive cctx (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel)
    (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config) : Prop :=
  | CCtx
      (cc_Hn : olt ozero n)
      (cc_HT : tfree T)
      (cc_Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD)
      (cc_H1 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 Ξ1 T q1)
      (cc_H2 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 Ξ2 TUnit q2)
      (cc_LW : ∀ j W', olt j n → MConnL κ cm j W' T)
      (cc_X1P : ∀ W Ξ T q, X1 W Ξ T q → Pm κ cm n W Ξ T q)
      (cc_X2P : ∀ W Ξ T q, X2 W Ξ T q → Pm κ cm n W Ξ T q)
      (cc_HP1 : ∀ h D q' Ξ', fz cm Ξ1 T q1 h D q' Ξ' → Pm κ cm n W1 Ξ' T q')
      (cc_HP2 : ∀ h D q' Ξ', fz cm Ξ2 TUnit q2 h D q' Ξ' → Pm κ cm n W1 Ξ' TUnit q')
      (cc_G1W : ∀ W' Ξa qa h q1' Ξ1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X1 W' Ξa T qa →
        fz cm Ξa T qa h ∅ q1' Ξ1' → Pm κ cm n W' Ξ2' TUnit q2' →
        hconn cm Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
        Pm κ cm n W' (hforget (chans_of ΣC') (Ξ1' ∪ Ξ2')) T (qconn q1' q2' (chans_of ΣC')))
      (cc_G2W : ∀ W' Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X2 W' Ξb TUnit qb →
        fz cm Ξb TUnit qb h ∅ q2' Ξ2' → fz cm Ξ1 T q1 h1 D1 q1' (hforget D1 (gren h1 Ξ1)) →
        hconn cm (hforget D1 (gren h1 Ξ1)) q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
        Pm κ cm n W' (hforget (chans_of ΣC') (hforget D1 (gren h1 Ξ1) ∪ Ξ2')) T (qconn q1' q2' (chans_of ΣC'))).

Section cctx_proj.
  Context κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2 (H : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Lemma cc_Hn : olt ozero n.
  Proof. by destruct H. Qed.
  Lemma cc_HT : tfree T.
  Proof. by destruct H. Qed.
  Lemma cc_Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. by destruct H. Qed.
  Lemma cc_Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. apply (hc_conn cm Ξ1 Ξ2 q1 q2 Σ1 ΣC Σ2 ΣD), cc_Hm. Qed.
  Lemma cc_H1 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X1 W1 Ξ1 T q1.
  Proof. by destruct H. Qed.
  Lemma cc_H2 : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) X2 W1 Ξ2 TUnit q2.
  Proof. by destruct H. Qed.
  Lemma cc_LW : ∀ j W', olt j n → MConnL κ cm j W' T.
  Proof. by destruct H. Qed.
  Lemma cc_L : ∀ j, olt j n → MConnL κ cm j W1 T.
  Proof. intros j Hj. by apply cc_LW. Qed.
  Lemma cc_X1P : ∀ W Ξ T q, X1 W Ξ T q → Pm κ cm n W Ξ T q.
  Proof. by destruct H. Qed.
  Lemma cc_X2P : ∀ W Ξ T q, X2 W Ξ T q → Pm κ cm n W Ξ T q.
  Proof. by destruct H. Qed.
  Lemma cc_HP1 : ∀ h D q' Ξ', fz cm Ξ1 T q1 h D q' Ξ' → Pm κ cm n W1 Ξ' T q'.
  Proof. by destruct H. Qed.
  Lemma cc_HP2 : ∀ h D q' Ξ', fz cm Ξ2 TUnit q2 h D q' Ξ' → Pm κ cm n W1 Ξ' TUnit q'.
  Proof. by destruct H. Qed.
  Lemma cc_G1W : ∀ W' Ξa qa h q1' Ξ1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X1 W' Ξa T qa →
    fz cm Ξa T qa h ∅ q1' Ξ1' → Pm κ cm n W' Ξ2' TUnit q2' →
    hconn cm Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
    Pm κ cm n W' (hforget (chans_of ΣC') (Ξ1' ∪ Ξ2')) T (qconn q1' q2' (chans_of ΣC')).
  Proof. by destruct H. Qed.
  Lemma cc_G2W : ∀ W' Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD', W1 ⊑ W' → X2 W' Ξb TUnit qb →
    fz cm Ξb TUnit qb h ∅ q2' Ξ2' → fz cm Ξ1 T q1 h1 D1 q1' (hforget D1 (gren h1 Ξ1)) →
    hconn cm (hforget D1 (gren h1 Ξ1)) q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
    Pm κ cm n W' (hforget (chans_of ΣC') (hforget D1 (gren h1 Ξ1) ∪ Ξ2')) T (qconn q1' q2' (chans_of ΣC')).
  Proof. by destruct H. Qed.
End cctx_proj.

(** The identity is a fusion. *)
Lemma fz_id cm Ξ T q : fside ∅ (mproj (hifc q.1 Ξ)) T (erase q) → fz cm Ξ T q id ∅ q Ξ.
Proof.
  intros Hs. split_and!; [done| |apply hfz_id|rewrite gren_id, hforget_empty; [apply hcrel_refl|done]].
  split_and!; [apply fuse_ok_id| |].
  - simpl. symmetry. rewrite (right_id_L ∅ (∪)). apply set_eq. intros c. rewrite elem_of_map. unfold gch. simpl.
    split; [by intros (? & -> & ?)|eauto].
  - intros i. destruct (q.2 !! i); [apply crel_refl; by intros|done].
Qed.

Ltac cc_set_solver :=
  repeat match goal with
  | H := cc_G1W _ |- _ => clear H | H := cc_G2W _ |- _ => clear H
  | H := cc_HP1 _ |- _ => clear H | H := cc_HP2 _ |- _ => clear H
  | H := cc_H1 _ |- _ => clear H | H := cc_H2 _ |- _ => clear H
  | H := cc_L _ |- _ => clear H | H := cc_Hn _ |- _ => clear H | H := cc_X1P _ |- _ => clear H | H := cc_X2P _ |- _ => clear H
  | H := cc_Hm _ |- _ => clear H
  end; set_solver.

Lemma cnt_intro (cm : option fuel) (P : fuel → Prop) : (∀ N, cm = Some N → P N) → cnt cm P.
Proof. destruct cm; simpl; [|done]. intros H. by apply H. Qed.

Lemma cnt_elim (cm : option fuel) (P : fuel → Prop) N : cm = Some N → cnt cm P → P N.
Proof. by intros ->. Qed.
