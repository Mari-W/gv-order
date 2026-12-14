(** * A box cannot descend in its own schema (fx-descent, 2026-11-23)

    Proposition 7 of .claude/notes/redesign/check-general-new.md and the
    rejection of rx-chain (docs/explorer, example rx-chain).

    - [descent]: a property of points in ranked worlds that always
      reappears at a lower point of an extension holds nowhere. The
      proof is well-founded induction on the rank of a ranked point and
      on the offset of an unranked one, without excluded middle.
    - [prop7]: Proposition 7 in its general form. A box body typed
      under Γb = [hc_open m H Γ0] reaches a context Γc that every model
      of Γb extends to, and there forces the box at an instance xs′
      with H at xs′ and f(xs′) ≺ f(ιs). Then W, Γ0 and H have no common
      ranked model. [prop7_new] discharges the extension for a creation
      at a fresh base under (gen-new), with excluded middle
      ([gen_new_ext]), and [prop7_fld] for a field creation.
    - [rx_chain_rejected]: rx-chain has no typing at any finite N, in
      any context that has a ranked model. [rx_chain_proc_rejected]:
      the process of its one thread is not in the lock-free judgment.
    - [fjr_lf_rejected], [fjr_lf_proc_rejected]: the same for the
      recursive fork-join worker of examples/ForkJoin.v, which
      [fjr_dftyped] types at N = ∞.

    The four rejections take excluded middle, as the lock-free
    fundamental theorem does, because a creation under (gen-new) takes
    it ([gen_new_ext]). They read every derivation. A value of a
    variable is read through its points only ([pval], [PV]): the point
    of an end, the witnesses of an existential, the lower bound and the
    constraint of a conjunction,
    and for a box the type T it was read at. Every instance of T whose
    constraints hold and that turns T into a box □U gives a result of
    the box ([reach]), and a parameter of T is a parameter of such a U
    ([PVpar]). E-Sub, E-Pack, E-Conj and E-Open keep [PV] ([PV_tsub],
    [PV_pack], [PV_conj], [spo_sem]), so the argument holds whatever existentials the
    derivation packs or opens, at a fresh base or at a field. The box
    of the program is typed by E-Rec at a type T1, whose self the body
    names. Called at a parameter of T1, it reaches its body through the
    rules between E-Rec and E-Box ([box_walk]) with the self at the box
    read at T1. One round of the body creates c at a point q, closes c
    while it holds w at s, which asks q ≺ s̄ ([close_PV]), and spawns a
    child that forces the self with the end c′ at q̄, which T1 then has
    as a parameter ([child_step]). So the dual of the point of the
    parameter falls in every round ([rc_round], [fj_round]), and
    [descent] applies ([box_Pr_never]). [rc_grow_no_model] and
    [wkr_no_model] state the same for a body typed under the bundled
    box of the earlier E-Box ([box_P_never]). *)

From GV Require Export static.Inversion examples.Tools static.FundamentalProc.
From GV Require Import static.Skeleton examples.ForkJoin.

(** ** Values read through their points *)

Inductive pval :=
  | PU
  | PF
  | PE (p : point)
  | PP (a b : pval)
  | PI (i : bool) (a : pval)
  | PBox (σ : nat → point) (T : ty).

(** The heads of a value, the duals of the points of its ends. *)
Fixpoint vheads (v : pval) : gset point :=
  match v with
  | PE p => {[p‾]}
  | PP a b => vheads a ∪ vheads b
  | PI _ a => vheads a
  | _ => ∅
  end.

Definition lb_ok (R : world) (lb : lbound) (v : pval) : Prop :=
  match lb with
  | LBot => True
  | LNone => vheads v = ∅
  | LPt l => ∀ y, y ∈ vheads v → w_le R l y
  end.

(** A type with every session type, cost, credit and ticket erased. *)
Fixpoint erase (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb _ T1 U _ => TLolli ub lb None (erase T1) (erase U) None
  | TProd T1 U => TProd (erase T1) (erase U)
  | TSum T1 U => TSum (erase T1) (erase U)
  | TBox ub _ U => TBox ub None (erase U)
  | TSess _ x _ _ => TSess SEnd x None tinf
  | TExP n T1 => TExP n (erase T1)
  | TAnd lb C T1 => TAnd lb C (erase T1)
  | TAllP n T1 => TAllP n (erase T1)
  | TAllS k T1 => TAllS k (erase T1)
  | TImp lb C T1 _ => TImp lb C (erase T1) None
  | TFresh T1 => TFresh (erase T1)
  end.

(** A box of type T read at σ reaches the result E in R when some
    instance of its point variables, at which its constraints hold in R,
    gives a box whose result erases to E. *)
Fixpoint reach (R : world) (σ : nat → point) (T : ty) (E : ty) : Prop :=
  match T with
  | TBox _ _ U => erase (pinst_ty σ U) = E
  | TAllP n T1 => ∃ xs, length xs = n ∧ reach R (pclose xs n σ) T1 E
  | TAllS _ T1 => reach R σ T1 E
  | TImp _ C T1 _ => wholds R (bcs_inst σ C) [] ∧ reach R σ T1 E
  | _ => False
  end.

Fixpoint PV (R : world) (σ : nat → point) (T : ty) (v : pval) : Prop :=
  match T with
  | TUnit => v = PU
  | TLolli _ _ _ _ _ _ => v = PF
  | TProd T1 U => ∃ a b, v = PP a b ∧ PV R σ T1 a ∧ PV R σ U b
  | TSum T1 U => ∃ (i : bool) a, v = PI i a ∧ ((i = false ∧ PV R σ T1 a) ∨ (i = true ∧ PV R σ U a))
  | TBox _ _ U => ∃ σ' T', v = PBox σ' T' ∧ reach R σ' T' (erase (pinst_ty σ U))
  | TSess _ x _ _ => v = PE (pt_inst σ x)
  | TExP n T1 => ∃ xs, length xs = n ∧ PV R (pclose xs n σ) T1 v
  | TAnd lb C T1 => wholds R (bcs_inst σ C) [] ∧ lb_ok R (lb_map (pt_inst σ) lb) v ∧ PV R σ T1 v
  | TAllP n T1 => ∀ R' xs, R ⊑ R' → length xs = n → PV R' (pclose xs n σ) T1 v
  | TAllS _ T1 => PV R σ T1 v
  | TImp lb C T1 _ => lb_ok R (lb_map (pt_inst σ) lb) v ∧
      ∀ R', R ⊑ R' → wholds R' (bcs_inst σ C) [] → PV R' σ T1 v
  | TFresh _ => False
  end.

(** The parameter of an arrow, of the result of a box, and of an
    instance of a ∀. *)
Fixpoint PVpar (R : world) (σ : nat → point) (T : ty) (v : pval) : Prop :=
  match T with
  | TLolli _ _ _ T1 _ _ => PV R σ T1 v
  | TBox _ _ U => PVpar R σ U v
  | TAllP n T1 => ∃ xs, length xs = n ∧ PVpar R (pclose xs n σ) T1 v
  | TAllS _ T1 => PVpar R σ T1 v
  | TImp _ C T1 _ => wholds R (bcs_inst σ C) [] ∧ PVpar R σ T1 v
  | TFresh T1 => ∃ xs, length xs = 1 ∧ PVpar R (pclose xs 1 σ) T1 v
  | _ => False
  end.

Definition PΔ (R : world) (σ : nat → point) (Δ : lenv) (γ : nat → pval) : Prop :=
  ∀ i T, Δ !! i = Some (Some T) → PV R σ T (γ i).

(** The value of a box variable: its type read at σ. *)
Definition bden (σ : nat → point) (T : ty) : pval := PBox σ T.

Definition lden (σ : nat → point) (Δ : lenv) : nat → pval :=
  λ j, match Δ !! j with Some (Some T) => bden σ T | _ => PU end.

Lemma pbox_inj σ T σ' T' : PBox σ T = PBox σ' T' → σ = σ' ∧ T = T'.
Proof. intros H. by injection H. Qed.

(** ** Erasure *)

Lemma erase_pinst T : ∀ σ, erase (pinst_ty σ T) = pinst_ty σ (erase T).
Proof. induction T; intros σ; simpl; by rewrite ?IHT1, ?IHT2, ?IHT. Qed.

Lemma erase_sinst T : ∀ s, erase (sinst_ty s T) = erase T.
Proof. induction T; intros s; simpl; by rewrite ?IHT1, ?IHT2, ?IHT. Qed.

Lemma erase_idem T : erase (erase T) = erase T.
Proof. induction T; simpl; by rewrite ?IHT1, ?IHT2, ?IHT. Qed.

Lemma eqT_erase ρ T : ∀ U, eqT ρ T U → erase T = erase U.
Proof.
  induction T; intros [] H; simpl in *; try done.
  - destruct H as (-> & -> & -> & -> & H1 & H2). by rewrite (IHT1 _ H1), (IHT2 _ H2).
  - destruct H as [H1 H2]. by rewrite (IHT1 _ H1), (IHT2 _ H2).
  - destruct H as [H1 H2]. by rewrite (IHT1 _ H1), (IHT2 _ H2).
  - destruct H as (-> & _ & H). by rewrite (IHT _ H).
  - by destruct H as (-> & _).
  - destruct H as (-> & H). by rewrite (IHT _ H).
  - destruct H as (-> & H). by rewrite (IHT _ H).
  - destruct H as (-> & H).
    match type of H with match ?k with _ => _ end => destruct k end; [by rewrite (IHT _ H)|by subst].
  - destruct H as (-> & -> & -> & H). by rewrite (IHT _ H).
  - destruct H as (-> & -> & H). by rewrite (IHT _ H).
  - by rewrite (IHT _ H).
Qed.

Lemma tage_erase c T T' : tage c T T' → erase T = erase T'.
Proof. induction 1; simpl; congruence. Qed.

(** ** The point reading of values *)

Lemma PV_ext_all T : ∀ R σ τ v, (∀ a, σ a = τ a) → PV R σ T v ↔ PV R τ T v.
Proof.
  induction T; intros R σ τ v H; simpl; try done; try (by apply IHT).
  - setoid_rewrite (IHT1 R σ τ _ H). by setoid_rewrite (IHT2 R σ τ _ H).
  - setoid_rewrite (IHT1 R σ τ _ H). by setoid_rewrite (IHT2 R σ τ _ H).
  - by rewrite (pinst_ty_ext _ σ τ H).
  - by rewrite (pt_inst_ext σ τ).
  - split; intros (xs & Hl & Hv); exists xs; split; try done;
      (eapply IHT; [|exact Hv]); intros a; unfold pclose; f_equal; apply pup_ext; done.
  - split; intros Hall R' xs HR Hl;
      (eapply IHT; [|exact (Hall R' xs HR Hl)]); intros a; unfold pclose; f_equal; apply pup_ext; done.
  - rewrite (bcs_inst_ext σ τ C H), (lb_map_ext (pt_inst σ) (pt_inst τ)) by (intros; by apply pt_inst_ext).
    split; intros [Hb Hall]; split; try done; intros R' HR Hw; apply (IHT R' σ τ v H); by apply Hall.
  - rewrite (bcs_inst_ext σ τ C H), (lb_map_ext (pt_inst σ) (pt_inst τ)) by (intros; by apply pt_inst_ext).
    by rewrite (IHT R σ τ v H).
Qed.

Lemma PV_pinst_all T : ∀ R σ τ v, PV R σ (pinst_ty τ T) v ↔ PV R (λ a, pt_inst σ (τ a)) T v.
Proof.
  induction T; intros R σ τ v; simpl; try done.
  - setoid_rewrite IHT1. by setoid_rewrite IHT2.
  - setoid_rewrite IHT1. by setoid_rewrite IHT2.
  - by rewrite pinst_ty_comp.
  - by rewrite pt_inst_comp.
  - split; intros (xs & Hl & Hv); exists xs; split; try done.
    + apply IHT in Hv. refine (proj1 (PV_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
    + apply IHT. refine (proj1 (PV_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
  - split; intros Hall R' xs HR Hl; pose proof (Hall R' xs HR Hl) as Hv.
    + apply IHT in Hv. refine (proj1 (PV_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
    + apply IHT. refine (proj1 (PV_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
  - rewrite bcs_inst_comp, lb_map_comp.
    rewrite (lb_map_ext (pt_inst σ ∘ pt_inst τ) (pt_inst (λ a, pt_inst σ (τ a))))
      by (intros x; unfold compose; by rewrite pt_inst_comp).
    split; intros [Hb Hall]; split; try done; intros R' HR Hw; apply IHT; by apply Hall.
  - rewrite bcs_inst_comp, lb_map_comp.
    rewrite (lb_map_ext (pt_inst σ ∘ pt_inst τ) (pt_inst (λ a, pt_inst σ (τ a))))
      by (intros x; unfold compose; by rewrite pt_inst_comp).
    by rewrite IHT.
Qed.

Lemma PV_erase_all T : ∀ U R σ v, erase T = erase U → PV R σ T v ↔ PV R σ U v.
Proof.
  induction T; intros [|? ? ? ? ? ?|? ?|? ?|? ? ?|? ? ? ?|n0 T0'|n' T'|k' T'|lb' C' T' a'|lb0 C0 T0'|T0''] R σ v H;
    simpl in *; try done; try discriminate.
  - injection H as H1 H2. setoid_rewrite (IHT1 _ R σ _ H1). by setoid_rewrite (IHT2 _ R σ _ H2).
  - injection H as H1 H2. setoid_rewrite (IHT1 _ R σ _ H1). by setoid_rewrite (IHT2 _ R σ _ H2).
  - injection H as -> HU. by rewrite !erase_pinst, HU.
  - by injection H as ->.
  - injection H as -> HT.
    split; intros (xs & ? & Hv); exists xs; split; try done; by apply (IHT _ _ _ v HT).
  - injection H as -> HT. split; intros Hall R' xs HR Hl; apply (IHT _ R' _ v HT); by apply Hall.
  - injection H as -> HT. by apply IHT.
  - injection H as -> -> HT.
    split; intros [Hb Hall]; split; try done; intros R' HR Hw; apply (IHT _ R' _ v HT); by apply Hall.
  - injection H as -> -> HT.
    split; intros (? & ? & Hv); split_and!; try done; by apply (IHT _ _ _ v HT).
Qed.

Lemma PVpar_ext_all T : ∀ R σ τ v, (∀ a, σ a = τ a) → PVpar R σ T v ↔ PVpar R τ T v.
Proof.
  induction T; intros R σ τ v H; simpl; try done; try (by apply PV_ext_all); try (by apply IHT).
  - split; intros (xs & Hl & Hv); exists xs; split; try done;
      (eapply IHT; [|exact Hv]); intros a; unfold pclose; f_equal; apply pup_ext; done.
  - rewrite (bcs_inst_ext σ τ C H). by rewrite (IHT R σ τ v H).
  - split; intros (xs & Hl & Hv); exists xs; split; try done;
      (eapply IHT; [|exact Hv]); intros a; unfold pclose; f_equal; apply pup_ext; done.
Qed.

Lemma PVpar_pinst_all T : ∀ R σ τ v, PVpar R σ (pinst_ty τ T) v ↔ PVpar R (λ a, pt_inst σ (τ a)) T v.
Proof.
  induction T; intros R σ τ v; simpl; try done; try (by apply PV_pinst_all); try (by apply IHT).
  - split; intros (xs & Hl & Hv); exists xs; split; try done.
    + apply IHT in Hv. refine (proj1 (PVpar_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
    + apply IHT. refine (proj1 (PVpar_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
  - rewrite bcs_inst_comp. by rewrite IHT.
  - split; intros (xs & Hl & Hv); exists xs; split; try done.
    + apply IHT in Hv. refine (proj1 (PVpar_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
    + apply IHT. refine (proj1 (PVpar_ext_all T _ _ _ v _) Hv). intros a. cbn beta.
      rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
Qed.

Lemma PVpar_erase_all T : ∀ U R σ v, erase T = erase U → PVpar R σ T v ↔ PVpar R σ U v.
Proof.
  induction T; intros [] R σ v H; simpl in *; try done; try discriminate.
  all: first
    [ injection H as _ _ H1 _; by apply PV_erase_all
    | injection H as _ HU; by apply IHT
    | injection H as -> HT; split; intros (xs & Hl & Hv); exists xs; split; try done; by apply (IHT _ _ _ v HT)
    | injection H as HT; split; intros (xs & Hl & Hv); exists xs; split; try done; by apply (IHT _ _ _ v HT)
    | injection H as _ -> HT; by rewrite (IHT _ R σ v HT) ].
Qed.

(** Two readings of a parameter that agree up to erasure. *)
Lemma PVpar_erase_pinst R σ τ U U' v :
  erase (pinst_ty σ U) = erase (pinst_ty τ U') → PVpar R σ U v → PVpar R τ U' v.
Proof.
  intros He Hp.
  assert (PVpar R pvar (pinst_ty σ U) v) as H1.
  { apply PVpar_pinst_all. refine (proj1 (PVpar_ext_all U R σ _ v _) Hp). intros a. by rewrite pt_inst_pvar. }
  apply (PVpar_erase_all _ (pinst_ty τ U') R pvar v He), PVpar_pinst_all in H1.
  refine (proj1 (PVpar_ext_all U' R _ τ v _) H1). intros a. by rewrite pt_inst_pvar.
Qed.

(** A box read at T that reaches the result of a box □U, whose
    parameter holds v, has v as a parameter of T. *)
Lemma reach_PVpar R T : ∀ σ τ U v, reach R σ T (erase (pinst_ty τ U)) → PVpar R τ U v → PVpar R σ T v.
Proof.
  induction T; intros σ τ U0 v Hr Hp; simpl in Hr |- *; try contradiction.
  - eapply PVpar_erase_pinst; [symmetry; exact Hr|exact Hp].
  - destruct Hr as (xs & Hl & Hr). exists xs. split; [done|]. by eapply IHT.
  - by eapply IHT.
  - destruct Hr as [Hw Hr]. split; [done|]. by eapply IHT.
Qed.

Section pv.
  Context (R : world).

  Lemma PV_ext T σ τ v : (∀ a, σ a = τ a) → PV R σ T v ↔ PV R τ T v.
  Proof. apply PV_ext_all. Qed.

  Lemma pclose_pup xs m σ τ a :
    pt_inst (pclose xs m σ) (pup m τ a) = pclose xs m (λ b, pt_inst σ (τ b)) a.
  Proof.
    rewrite pclose_pt. unfold pclose. f_equal. rewrite pup_comp. apply pup_ext. done.
  Qed.

  Lemma PV_pinst T σ τ v : PV R σ (pinst_ty τ T) v ↔ PV R (λ a, pt_inst σ (τ a)) T v.
  Proof. apply PV_pinst_all. Qed.

  Lemma PV_erase T U σ v : erase T = erase U → PV R σ T v ↔ PV R σ U v.
  Proof. apply PV_erase_all. Qed.

  Lemma PV_sinst T s σ v : PV R σ (sinst_ty s T) v ↔ PV R σ T v.
  Proof. apply PV_erase, erase_sinst. Qed.

  Lemma PV_tage c T T' σ v : tage c T T' → PV R σ T v ↔ PV R σ T' v.
  Proof. intros H. apply PV_erase. by eapply tage_erase. Qed.

  Lemma PVpar_erase T U σ v : erase T = erase U → PVpar R σ T v ↔ PVpar R σ U v.
  Proof. apply PVpar_erase_all. Qed.

  Lemma PVpar_pinst T σ τ v : PVpar R σ (pinst_ty τ T) v ↔ PVpar R (λ a, pt_inst σ (τ a)) T v.
  Proof. apply PVpar_pinst_all. Qed.

  Lemma PVpar_ext T σ τ v : (∀ a, σ a = τ a) → PVpar R σ T v ↔ PVpar R τ T v.
  Proof. apply PVpar_ext_all. Qed.


  (** The heads of a value lie at or above the heads of its type. *)
  Lemma heads_PV T : ∀ σ v, PV R σ T v → hbot T = false →
    ∀ y, y ∈ vheads v → ∃ h, h ∈ heads T ∧ w_le R (pt_inst σ h) y.
  Proof.
    induction T; intros σ v Hv Hb y Hy; simpl in *.
    - subst. set_solver.
    - subst. set_solver.
    - destruct Hv as (a0 & b & -> & Ha & Hb'). apply orb_false_iff in Hb as [H1 H2].
      simpl in Hy. apply elem_of_union in Hy as [Hy|Hy].
      + destruct (IHT1 _ _ Ha H1 y Hy) as (h & Hh & Hle). exists h. set_solver.
      + destruct (IHT2 _ _ Hb' H2 y Hy) as (h & Hh & Hle). exists h. set_solver.
    - destruct Hv as (i & a0 & -> & [[-> Ha]|[-> Ha]]); apply orb_false_iff in Hb as [H1 H2]; simpl in Hy.
      + destruct (IHT1 _ _ Ha H1 y Hy) as (h & Hh & Hle). exists h. set_solver.
      + destruct (IHT2 _ _ Ha H2 y Hy) as (h & Hh & Hle). exists h. set_solver.
    - destruct Hv as (? & ? & -> & _). simpl in Hy. set_solver.
    - subst. simpl in Hy. apply elem_of_singleton in Hy as ->. exists x‾. split; [set_solver|].
      left. by rewrite pt_inst_dual.
    - apply orb_false_iff in Hb as [Hb1 Hb2].
      destruct Hv as (xs & Hl & Hv').
      destruct (IHT _ _ Hv' Hb1 y Hy) as (h & Hh & Hle).
      assert (pt_bnd n h = false) as Hbh.
      { destruct (pt_bnd n h) eqn:E; [|done]. unfold hbnd in Hb2. apply bool_decide_eq_false in Hb2.
        exfalso. apply Hb2. exists h. by split. }
      exists (pt_inst (pdown n) h). split.
      + unfold heads_down. apply elem_of_map. exists h. split; [done|]. apply elem_of_filter. split; done.
      + rewrite pclose_pt, (plist_pdown _ n) in Hle; [|exact Hl|by rewrite pt_bnd_pup].
        by rewrite pdown_pup in Hle by done.
    - apply orb_false_iff in Hb as [Hb1 Hb2].
      pose proof (Hv R (repeat (pvar 0) n) (wext_refl R) (repeat_length _ _)) as Hv'.
      destruct (IHT _ _ Hv' Hb1 y Hy) as (h & Hh & Hle).
      assert (pt_bnd n h = false) as Hbh.
      { destruct (pt_bnd n h) eqn:E; [|done]. unfold hbnd in Hb2. apply bool_decide_eq_false in Hb2.
        exfalso. apply Hb2. exists h. by split. }
      exists (pt_inst (pdown n) h). split.
      + unfold heads_down. apply elem_of_map. exists h. split; [done|]. apply elem_of_filter. split; done.
      + rewrite pclose_pt, (plist_pdown _ n) in Hle; [|apply repeat_length|by rewrite pt_bnd_pup].
        by rewrite pdown_pup in Hle by done.
    - exact (IHT _ _ Hv Hb y Hy).
    - destruct Hv as [Hlb _]. destruct lb as [| |l]; simpl in Hlb, Hb |- *.
      + rewrite Hlb in Hy. set_solver.
      + done.
      + exists l. split; [set_solver|]. by apply Hlb.
    - destruct Hv as (_ & Hlb & _). destruct lb as [| |l]; simpl in Hlb, Hb |- *.
      + rewrite Hlb in Hy. set_solver.
      + done.
      + exists l. split; [set_solver|]. by apply Hlb.
    - destruct Hv.
  Qed.

  Lemma vheads_empty T σ v : PV R σ T v → hbot T = false → heads T = ∅ → vheads v = ∅.
  Proof.
    intros Hv Hb Hh. apply set_eq. intros y. split; [|set_solver]. intros Hy.
    destruct (heads_PV T σ v Hv Hb y Hy) as (h & Hh' & _). set_solver.
  Qed.
End pv.

Lemma lb_ok_mono R R' lb v : R ⊑ R' → lb_ok R lb v → lb_ok R' lb v.
Proof. intros HR. destruct lb; simpl; try done. intros H y Hy. eapply w_le_mono; [exact HR|]. by apply H. Qed.

Lemma wholds_mono R R' C xs : R ⊑ R' → wholds R C xs → wholds R' C xs.
Proof. intros HR H x y Hf. eapply w_lt_mono; [exact HR|]. by apply H. Qed.

Lemma reach_mono R R' T : R ⊑ R' → ∀ σ E, reach R σ T E → reach R' σ T E.
Proof.
  intros HR. induction T; intros σ E; simpl; try done; try (by apply IHT).
  - intros (xs & Hl & H). exists xs. split; [done|]. by apply IHT.
  - intros [Hw H]. split; [by eapply wholds_mono|]. by apply IHT.
Qed.

Lemma PV_mono R R' T : R ⊑ R' → ∀ σ v, PV R σ T v → PV R' σ T v.
Proof.
  intros HR. induction T; intros σ v; simpl; try done; try (by apply IHT).
  - intros (a & b & -> & H1 & H2). eauto 10.
  - intros (i & a & -> & [[-> H]|[-> H]]); eauto 10.
  - intros (σ' & T' & -> & Hr). exists σ', T'. split; [done|]. by eapply reach_mono.
  - intros (xs & Hl & Hv). exists xs. split; [done|eauto].
  - intros Hall R'' xs HR' Hl. apply Hall; [by eapply wext_trans|done].
  - intros [Hb Hall]. split; [by eapply lb_ok_mono|].
    intros R'' HR' Hw. apply Hall; [by eapply wext_trans|done].
  - intros (Hw & Hb & Hv). split_and!; [by eapply wholds_mono|by eapply lb_ok_mono|eauto].
Qed.

(** A box value at an unlimited type: every result that the type
    reaches, the value reaches. *)
Lemma PV_box_gen T : ∀ R σ σ0 T0, unlimited T →
  (∀ R' E, R ⊑ R' → reach R' σ T E → reach R' σ0 T0 E) → PV R σ T (PBox σ0 T0).
Proof.
  induction T; intros R σ σ0 T0 Hu Hr; simpl in Hu |- *; try done.
  - exists σ0, T0. split; [done|]. apply Hr; [apply wext_refl|done].
  - intros R' xs HR Hl. apply IHT; [done|]. intros R'' E HR' He.
    apply Hr; [by eapply wext_trans|]. by exists xs.
  - apply IHT; [done|]. intros R' E HR He. by apply Hr.
  - destruct lb; simpl in Hu; [|contradiction|contradiction]. split; [simpl; done|]. intros R' HR Hw.
    apply IHT; [done|]. intros R'' E HR' He. apply Hr; [by eapply wext_trans|].
    split; [by eapply wholds_mono|done].
Qed.

Lemma PV_bden R σ T : unlimited T → PV R σ T (bden σ T).
Proof. intros Hu. unfold bden. apply PV_box_gen; [done|]. by intros R' E _ He. Qed.

Lemma PΔ_mono R R' σ Δ γ : R ⊑ R' → PΔ R σ Δ γ → PΔ R' σ Δ γ.
Proof. intros HR H i T Hi. eapply PV_mono; [exact HR|]. by apply H. Qed.

Lemma PΔ_ext R σ τ Δ γ : (∀ a, σ a = τ a) → PΔ R σ Δ γ → PΔ R τ Δ γ.
Proof. intros Hs H i T Hi. apply (PV_ext R T σ τ); [done|]. by apply H. Qed.

Lemma PΔ_pinst R σ τ Δ γ : PΔ R σ (lenv_pinst τ Δ) γ ↔ PΔ R (λ a, pt_inst σ (τ a)) Δ γ.
Proof.
  split; intros H i T Hi.
  - apply PV_pinst, H. rewrite lenv_pinst_lookup, Hi. done.
  - rewrite lenv_pinst_lookup in Hi. destruct (Δ !! i) as [[T0|]|] eqn:E; simplify_eq/=.
    apply PV_pinst. by apply H.
Qed.

Lemma PΔ_split_l R σ Δ Δ1 Δ2 γ : lenv_split Δ Δ1 Δ2 → PΔ R σ Δ γ → PΔ R σ Δ1 γ.
Proof. intros Hs H i T Hi. apply H. by eapply lenv_split_sub_l. Qed.

Lemma PΔ_split_r R σ Δ Δ1 Δ2 γ : lenv_split Δ Δ1 Δ2 → PΔ R σ Δ γ → PΔ R σ Δ2 γ.
Proof. intros Hs H i T Hi. apply H. by eapply lenv_split_sub_r. Qed.

Lemma lage_lookup c Δ Δ' : lage c Δ Δ' → ∀ i T', Δ' !! i = Some (Some T') →
  ∃ T, Δ !! i = Some (Some T) ∧ tage c T T'.
Proof.
  induction 1 as [|Δ Δ' _ IH|T0 T0' Δ Δ' Ht _ IH]; intros [|i] T' Hi; simpl in *; try done; eauto.
  injection Hi as ->. eauto.
Qed.

Lemma PΔ_lage R σ c Δ Δ' γ : lage c Δ Δ' → PΔ R σ Δ γ → PΔ R σ Δ' γ.
Proof.
  intros Hl H i T' Hi. destruct (lage_lookup _ _ _ Hl i T' Hi) as (T & HT & Ha).
  apply (PV_tage R c T T'); [done|]. by apply H.
Qed.

Lemma PΔ_cons R σ T Δ v γ : PV R σ T v → PΔ R σ Δ γ → PΔ R σ (Some T :: Δ) (v .: γ).
Proof. intros Hv H [|i] T' Hi; simpl in *; [by injection Hi as <-|by apply H]. Qed.

Lemma PΔ_lden R σ Δ : lenv_unl Δ → PΔ R σ Δ (lden σ Δ).
Proof.
  intros Hu i T Hi. unfold lden. rewrite Hi. apply PV_bden.
  destruct (Hu (Some T)) as [?|(U & [= <-] & HU)]; [by eapply list_elem_of_lookup_2|done|done].
Qed.

Lemma PΔ_nil R σ γ : PΔ R σ [] γ.
Proof. intros i T Hi. by rewrite lookup_nil in Hi. Qed.

(** An opening reads the opened variable at the witnesses its value
    carries. *)
Lemma PΔ_open R σ Δ γ i m T xs : length xs = m → PV R (pclose xs m σ) T (γ i) → PΔ R σ Δ γ →
  PΔ R (pclose xs m σ) (<[i := Some T]> (lenv_pinst (pshift m) Δ)) γ.
Proof.
  intros Hl Hv HΔ j T' Hj. apply list_lookup_insert_Some in Hj as [(<- & [= <-] & _)|(Hne & Hj)]; [done|].
  rewrite lenv_pinst_lookup in Hj. destruct (Δ !! j) as [[T0|]|] eqn:E; simplify_eq/=.
  apply PV_pinst. apply (PV_ext R T0 σ); [intros a; symmetry; by apply pclose_shift|by apply HΔ].
Qed.

Lemma rename_add0 e : rename (Nat.add 0) e = e.
Proof. transitivity (rename id e); [apply rename_ext; by intros x|apply rename_id]. Qed.

(** ** Instances *)

Lemma pclose_lt xs m σ a : a < m → length xs = m → pclose xs m σ a = plist xs a.
Proof. intros Ha Hl. unfold pclose, pup. rewrite decide_True by done. by rewrite pt_inst_pvar_at. Qed.

Lemma pclose_ge xs m σ a : m ≤ a → length xs = m → pclose xs m σ a = σ (a - m).
Proof.
  intros Ha Hl. unfold pclose, pup. rewrite decide_False by lia. rewrite pt_inst_comp.
  rewrite (pt_inst_ext _ pvar); [apply pt_inst_pvar|]. intros b. unfold compose.
  rewrite pt_inst_pvar_at. by apply plist_shift.
Qed.

Lemma pclose_add xs m σ a : length xs = m → pclose xs m σ (a + m) = σ a.
Proof. intros Hl. rewrite pclose_ge by lia. f_equal. lia. Qed.

Lemma plist_fmap_lt σ xs a : a < length xs → pt_inst σ (plist xs a) = plist (pt_inst σ <$> xs) a.
Proof.
  intros Ha. unfold plist. rewrite list_lookup_fmap.
  destruct (xs !! a) eqn:E; [done|]. apply lookup_ge_None in E. lia.
Qed.

Lemma pclose_plist σ xs m a : length xs = m →
  pt_inst σ (plist xs a) = pclose (pt_inst σ <$> xs) m σ a.
Proof.
  intros Hl. destruct (decide (a < m)) as [Ha|Ha].
  - rewrite pclose_lt by (try done; by rewrite length_fmap). apply plist_fmap_lt. lia.
  - rewrite pclose_ge by (try lia; by rewrite length_fmap). unfold plist.
    destruct (xs !! a) eqn:E; [apply lookup_lt_Some in E; lia|]. rewrite pt_inst_pvar_at. by subst.
Qed.

Lemma PV_ty_inst R σ xs T v : PV R σ (ty_inst xs T) v ↔ PV R (pclose (pt_inst σ <$> xs) (length xs) σ) T v.
Proof. unfold ty_inst. rewrite PV_pinst. apply PV_ext. intros a. by apply pclose_plist. Qed.

Lemma PVpar_ty_inst R σ xs T v : PVpar R σ (ty_inst xs T) v ↔ PVpar R (pclose (pt_inst σ <$> xs) (length xs) σ) T v.
Proof. unfold ty_inst. rewrite PVpar_pinst. apply PVpar_ext. intros a. by apply pclose_plist. Qed.

(** The constraint of a box under its binder, at an instance xs. *)
Lemma wholds_pclose_bind R xs m σ C : length xs = m →
  wholds R (bcs_inst (pclose xs m σ) (bcs_bind m C)) [] ↔ wholds R (bcs_inst σ C) xs.
Proof.
  intros Hl.
  assert (bcs_inst (pclose xs m σ) (bcs_bind m C) = bcs_inst (plist xs) (bcs_bind m (bcs_inst σ C))) as ->.
  { rewrite <-bcs_inst_bind, bcs_inst_comp. by apply bcs_inst_ext. }
  unfold wholds. by setoid_rewrite (bcs_at_bind m xs (bcs_inst σ C) _ Hl).
Qed.

(** The value of an entry that E-Open opens carries witnesses at which
    the constraint holds and the body reads the value. *)
Lemma PV_ex_open R σ T0 m C T v : ex_open T0 m C T → PV R σ T0 v →
  ∃ xs, length xs = m ∧ wholds R (bcs_inst σ C) xs ∧ PV R (pclose xs m σ) T v.
Proof.
  intros Hex Hv0. destruct Hex; simpl in Hv0.
  - destruct Hv0 as (xs & Hl & Hv). exists xs. split_and!; [done|apply wholds_true|done].
  - destruct Hv0 as (Hw & _ & Hv). exists []. split_and!; [done|exact Hw|].
    apply (PV_ext_all _ R (pclose [] 0 σ) σ v (pclose_nil σ)). exact Hv.
  - destruct Hv0 as (xs & Hl & Hw & _ & Hv). exists xs. split_and!; [done| |done].
    by apply (wholds_pclose_bind R xs _ σ _ Hl).
Qed.

(** ** Facts of contexts read at a model *)

Section sem.
  Context (W : sworld).

  Lemma w_lt_le R x y z : R ⊢ x ≺ y → w_le R y z → R ⊢ x ≺ z.
  Proof. intros H [<-|H']; [done|by eapply w_lt_trans]. Qed.

  Lemma PV_pack R σ m T xs v : length xs = m → PV R σ (ty_inst xs T) v → PV R σ (TExP m T) v.
  Proof.
    intros Hl Hv. simpl. exists (pt_inst σ <$> xs). split; [by rewrite length_fmap|].
    apply PV_ty_inst in Hv. by rewrite Hl in Hv.
  Qed.

  (** A lower bound under the facts of Γ holds of the value. *)
  Lemma lb_ok_sem R σ Γ lb T v : wmodels R W → hsat R σ Γ →
    lbx_below_h W Γ lb (heads T) (hbot T) → PV R σ T v → lb_ok R (lb_map (pt_inst σ) lb) v.
  Proof.
    intros HW Hs Hlb Hv. destruct lb as [| |l]; simpl in Hlb |- *; [|done|].
    - destruct Hlb as [Hh Hb]. by eapply vheads_empty.
    - destruct Hlb as [Hh Hb]. intros y Hy.
      destruct (heads_PV R _ _ v Hv Hb y Hy) as (h & Hh' & Hle).
      eapply w_le_trans; [|exact Hle]. exact (sle_sem W R HW _ _ _ _ Hs (Hh h Hh')).
  Qed.

  Lemma PV_conj R σ Γ lb C T v : wmodels R W → hsat R σ Γ → hold_at W Γ C [] →
    lbx_below_h W Γ lb (heads T) (hbot T) → PV R σ T v → PV R σ (TAnd lb C T) v.
  Proof.
    intros HW Hs HC Hlb Hv. split_and!; [exact (hold_sem W R HW _ _ _ _ Hs HC)| |exact Hv].
    by eapply lb_ok_sem.
  Qed.

  Lemma PV_tsub Γ T T' : tsub W Γ T T' → ∀ R σ v, wmodels R W → hsat R σ Γ →
    PV R σ T v → PV R σ T' v.
  Proof.
    induction 1 as [Γ|Γ ub lb c T1 U a c' T1' U' a' _ _ _ _ _ _|Γ T1 U T1' U' _ IH1 _ IH2
      |Γ T1 U T1' U' _ IH1 _ IH2|Γ ub c U U' c' _ HU|Γ s s' x a a' mt _ _
      |Γ n T T' _ IH|Γ n T T' _ IH|Γ k T T' _ IH _|Γ lb C T T' a a' _ IH _
      |Γ lb lb' C C' T T' HC Hlb _ IH|Γ T T' _ _];
      intros R σ v HW Hs; simpl; try done.
    - intros (a0 & b & -> & H1 & H2). eauto 10.
    - intros (i & a0 & -> & [[-> H]|[-> H]]); eauto 10.
    - intros (σ' & T'' & -> & Hr). exists σ', T''. split; [done|].
      rewrite !erase_pinst in *. unfold teq in HU. by rewrite <-(eqT_erase _ _ _ HU).
    - intros (xs & Hl & Hv). exists xs. split; [done|].
      eapply IH; [done|apply hsat_open; [done|done|apply wholds_true]|exact Hv].
    - intros Hall R' xs HR Hl.
      eapply IH; [by eapply wmodels_mono|apply hsat_open; [done|by eapply hsat_mono|apply wholds_true]|].
      by apply Hall.
    - by apply IH.
    - intros [Hb Hall]. split; [done|]. intros R' HR Hw.
      apply (PV_ext_all T' R' (pclose [] 0 σ) σ v (pclose_nil σ)).
      eapply IH; [by eapply wmodels_mono|apply hsat_open; [done|by eapply hsat_mono|done]|].
      apply (PV_ext_all T R' (pclose [] 0 σ) σ v (pclose_nil σ)). by apply Hall.
    - intros (Hw & Hb & Hv0).
      assert (hsat R (pclose [] 0 σ) (hc_open 0 C Γ)) as Hs' by (by apply hsat_open).
      assert (PV R (pclose [] 0 σ) T v) as Hv by (by apply (PV_ext_all T R (pclose [] 0 σ) σ v (pclose_nil σ))).
      split_and!.
      + pose proof (hold_sem W R HW _ _ _ _ Hs' HC) as H.
        rewrite bcs_inst_comp, pclose_ids in H by done.
        erewrite bcs_inst_ext; [exact H|]. intros a. unfold compose. symmetry. by apply pclose_shift.
      + destruct Hlb as [->|Hlb]; [done|]. destruct lb' as [| |l]; simpl in Hlb |- *; [|done|].
        * destruct Hlb as [Hh Hb']. by eapply vheads_empty.
        * destruct Hlb as [Hh Hb']. intros y Hy.
          destruct (heads_PV R _ _ v Hv Hb' y Hy) as (h & Hh' & Hle).
          eapply w_le_trans; [|exact Hle].
          pose proof (sle_sem W R HW _ _ _ _ Hs' (Hh h Hh')) as H.
          by rewrite (pt_unshift _ σ 0 (pclose_shift [] 0 σ eq_refl)) in H.
      + apply (PV_ext_all T' R (pclose [] 0 σ) σ v (pclose_nil σ)). by eapply IH.
  Qed.

  Lemma PVpar_tsub_gen Γ T T' : tsub W Γ T T' → ∀ R σ v, wmodels R W → hsat R σ Γ →
    PVpar R σ T' v → PVpar R σ T v.
  Proof.
    induction 1 as [Γ|Γ ub lb c T1 U a c' T1' U' a' _ _ H1 _ _ _|Γ T1 U T1' U' _ _ _ _
      |Γ T1 U T1' U' _ _ _ _|Γ ub c U U' c' _ HU|Γ s s' x a a' mt _ _
      |Γ n T T' _ _|Γ n T T' _ IH|Γ k T T' _ IH _|Γ lb C T T' a a' _ IH _
      |Γ lb lb' C C' T T' _ _ _ _|Γ T T' _ IHf];
      intros R σ v HW Hs; simpl; try done.
    - intros Hv. eapply PV_tsub; [exact H1|done|done|done].
    - unfold teq in HU. apply PVpar_erase_all. first [by eapply eqT_erase|symmetry; by eapply eqT_erase].
    - intros (xs & Hl & Hv). exists xs. split; [done|].
      eapply IH; [done|apply hsat_open; [done|done|apply wholds_true]|exact Hv].
    - by apply IH.
    - intros [Hw Hv]. split; [done|].
      apply (PVpar_ext_all T R (pclose [] 0 σ) σ v (pclose_nil σ)).
      eapply IH; [done|apply hsat_open; [done|done|done]|].
      apply (PVpar_ext_all T' R (pclose [] 0 σ) σ v (pclose_nil σ)). exact Hv.
    - intros (xs & Hl & Hv). exists xs. split; [done|].
      eapply IHf; [done|apply hsat_open; [done|done|apply wholds_true]|exact Hv].
  Qed.

  Lemma PVpar_tsub Γ T T' R σ v : tsub W Γ T T' → wmodels R W → hsat R σ Γ →
    PVpar R σ T' v → PVpar R σ T v.
  Proof. intros Hsub. by apply PVpar_tsub_gen. Qed.

  (** An instance of a ∀ι or of a constraint reads its value at the
      instance. A ∀α is read through its body. *)
  Lemma PV_instp R σ m T xs v : length xs = m → PV R σ (TAllP m T) v → PV R σ (ty_inst xs T) v.
  Proof.
    intros Hl Hv. apply PV_ty_inst. rewrite Hl. apply Hv; [apply wext_refl|by rewrite length_fmap].
  Qed.

  Lemma PV_instc R σ Γ lb C T a v : wmodels R W → hsat R σ Γ → hold_at W Γ C [] →
    PV R σ (TImp lb C T a) v → PV R σ T v.
  Proof.
    intros HW Hs HC [_ Hall]. apply Hall; [apply wext_refl|]. exact (hold_sem W R HW _ _ _ _ Hs HC).
  Qed.

  Lemma PVpar_instp R σ m T xs v : length xs = m → PVpar R σ (ty_inst xs T) v → PVpar R σ (TAllP m T) v.
  Proof.
    intros Hl Hv. exists (pt_inst σ <$> xs). split; [by rewrite length_fmap|].
    apply PVpar_ty_inst in Hv. by rewrite Hl in Hv.
  Qed.

  Lemma PVpar_instc R σ Γ lb C T a v : wmodels R W → hsat R σ Γ → hold_at W Γ C [] →
    PVpar R σ T v → PVpar R σ (TImp lb C T a) v.
  Proof. intros HW Hs HC Hv. split; [exact (hold_sem W R HW _ _ _ _ Hs HC)|exact Hv]. Qed.

  Lemma PVpar_sinst R σ k T ss v : PVpar R σ (sinst_ty (slist ss) T) v ↔ PVpar R σ (TAllS k T) v.
  Proof. simpl. apply PVpar_erase, erase_sinst. Qed.
End sem.

(** ** Derivations up to the rules that apply to every term

    [spo W Q] closes a property Q of a context and a type under E-Sub,
    E-Pack, E-Conj, E-Open and the instances and generalizations. A derivation of a term of a
    given form is the rule of that form under such a stack
    ([spo_close], …, [spo_box]). [spo_sem] reads the stack at a model:
    each opening takes the witnesses that the value of the opened
    variable carries, so a model of the given context gives a model of
    the context of the rule, the value of the conclusion reads back at
    the given type, and the parameter of an arrow reads forward. *)

Inductive spo (W : sworld) (Q : tenv → hctx → lenv → sfuture → ty → Prop) :
    bool → tenv → hctx → lenv → sfuture → ty → Prop :=
  | spo_base g Θ Γ Δ F T : Q Θ Γ Δ F T → spo W Q g Θ Γ Δ F T
  | spo_sub g Θ Γ Δ F T T' : spo W Q g Θ Γ Δ F T → tsub W Γ T T' → spo W Q g Θ Γ Δ F T'
  | spo_pack g Θ Γ Δ F m T xs :
      length xs = m → spo W Q g Θ Γ Δ F (ty_inst xs T) → spo W Q g Θ Γ Δ F (TExP m T)
  | spo_conj g Θ Γ Δ F lb C T :
      hold_at W Γ C [] → lbx_below_h W Γ lb (heads T) (hbot T) →
      spo W Q g Θ Γ Δ F T → spo W Q g Θ Γ Δ F (TAnd lb C T)
  | spo_open g Θ Γ Δ F i T0 m C T U :
      Δ !! i = Some (Some T0) → ex_open T0 m C T →
      spo W Q g (tenv_pinst (pshift m) Θ) (hc_open m C Γ) (<[i := Some T]> (lenv_pinst (pshift m) Δ))
        (sf_pinst (pshift m) F) (pinst_ty (pshift m) U) →
      spo W Q g Θ Γ Δ F U
  | spo_instp g Θ Γ Δ F m T xs :
      length xs = m → spo W Q g Θ Γ Δ F (TAllP m T) → spo W Q g Θ Γ Δ F (ty_inst xs T)
  | spo_insts g Θ Γ Δ F k T ss :
      spo W Q g Θ Γ Δ F (TAllS k T) → spo W Q g Θ Γ Δ F (sinst_ty (slist ss) T)
  | spo_instc g Θ Γ Δ F lb C T a :
      hold_at W Γ C [] → spo W Q g Θ Γ Δ F (TImp lb C T a) → spo W Q g Θ Γ Δ F T
  | spo_at g Θ Γ Δ F T p :
      spo W Q g Θ Γ Δ F (TFresh T) → spo W Q g Θ Γ Δ F (ty_inst [p] T)
  | spo_fresh g Θ Γ Δ F T C :
      spo W Q g Θ Γ Δ F (TFresh T) → spo W Q g Θ Γ Δ F (TEx LBot 1 C T)
  | spo_genp Θ Γ Δ F m T :
      spo W Q true (tenv_pinst (pshift m) Θ) (hc_open m bcs_true Γ) (lenv_pinst (pshift m) Δ)
        (sf_pinst (pshift m) F) T →
      spo W Q true Θ Γ Δ F (TAllP m T)
  | spo_gens Θ Γ Δ F k T ss :
      spo W Q true Θ Γ Δ F (sinst_ty (slist ss) T) → spo W Q true Θ Γ Δ F (TAllS k T)
  | spo_genc Θ Θh Γ Δ Δh F lb C T a :
      lage a Δ Δh →
      spo W Q true (tenv_pinst (pshift 0) Θh) (hc_open 0 C Γ) (lenv_pinst (pshift 0) Δh)
        (sf_pinst (pshift 0) F) T →
      spo W Q true Θ Γ Δ F (TImp lb C T a).

Local Ltac spo_tac IH :=
  first
    [ eapply spo_sub; [by apply IH|eassumption]
    | eapply spo_pack; [eassumption|by apply IH]
    | eapply spo_conj; [eassumption|eassumption|by apply IH]
    | eapply spo_open; [eassumption|eassumption|by apply IH]
    | eapply spo_instp; [eassumption|by apply IH]
    | eapply spo_insts; by apply IH
    | eapply spo_instc; [eassumption|by apply IH]
    | eapply spo_at; by apply IH
    | eapply spo_fresh; by apply IH
    | match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; simpl in H; contradiction end
    | eapply spo_genp; by apply IH
    | eapply spo_genc; [eassumption|by apply IH]
    | eapply spo_gens;
      match goal with IH' : context [spo] |- _ =>
        eapply (IH' (repeat SEnd _)); [apply repeat_length|apply sinsts_repeat_end|done] end ].

(** ** The descent through a И type

    A derivation of new at Иι. T0 is E-New under E-Sub (Sub-Fresh) and
    E-Open. [fspo] follows it down to the pair of E-New; [fspo_sem]
    reads the pair at any point q put for ι. A derivation of new at a
    plain type places that И type by E-At or E-Fresh and goes on with
    the rules of [spo] ([typed_new_desc], [spo_new]). *)
Inductive fspo (W : sworld) : tenv → hctx → lenv → sfuture → ty → Prop :=
  | fspo_base Γ Δ F S m1 m2 :
      fspo W ∅ Γ Δ F (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))
  | fspo_sub Θ Γ Δ F T T' :
      fspo W Θ Γ Δ F T → tsub W (hc_open 1 bcs_true Γ) T T' → fspo W Θ Γ Δ F T'
  | fspo_open Θ Γ Δ F i T0 m C T U :
      Δ !! i = Some (Some T0) → ex_open T0 m C T →
      fspo W (tenv_pinst (pshift m) Θ) (hc_open m C Γ) (<[i := Some T]> (lenv_pinst (pshift m) Δ))
        (sf_pinst (pshift m) F) (pinst_ty (pup 1 (pshift m)) U) →
      fspo W Θ Γ Δ F U.

Lemma tsub_plain_l W Γ T T' : tsub W Γ T T' → plain T' → plain T.
Proof. by destruct 1. Qed.

Lemma tsub_fresh_inv W Γ T T0' : tsub W Γ T (TFresh T0') →
  ∃ T0, T = TFresh T0 ∧ tsub W (hc_open 1 bcs_true Γ) T0 T0'.
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma fspo_plain W Θ Γ Δ F T : fspo W Θ Γ Δ F T → plain T.
Proof.
  induction 1 as [|Θ Γ Δ F T T' _ IH Hsub|Θ Γ Δ F i T0 m C T U _ _ _ IH]; [done| |].
  - by destruct Hsub.
  - exact (proj1 (plain_pinst _ _) IH).
Qed.

(** The type of new is never a ∀ or a ⇒, under И or not. *)
Fixpoint nshape (T : ty) : Prop :=
  match T with
  | TAllP _ _ | TAllS _ _ | TImp _ _ _ _ => False
  | TFresh T1 => nshape T1
  | _ => True
  end.

Lemma nshape_pinst σ T : nshape (pinst_ty σ T) ↔ nshape T.
Proof. induction T in σ |- *; simpl; try reflexivity. apply IHT. Qed.

Lemma tsub_nshape W Γ T T' : tsub W Γ T T' → nshape T → nshape T'.
Proof. induction 1; simpl; done. Qed.

Lemma typed_new_shape W N Θ Γ Δ F T c : typed W N Θ Γ Δ F ENew T c → nshape T.
Proof.
  remember ENew as e0 eqn:He. induction 1; try discriminate;
    try (match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact (False_ind _ H) end);
    simpl; try done.
  all: specialize (IHtyped He); simpl in IHtyped;
    first [ exfalso; exact IHtyped
          | by eapply tsub_nshape; [eassumption|exact IHtyped]
          | by eapply (proj1 (nshape_pinst _ _)), IHtyped
          | by eapply (proj2 (nshape_pinst _ _)), IHtyped
          | by (unfold ty_inst; eapply (proj2 (nshape_pinst _ _)), IHtyped) ].
Qed.

Definition Qnew (W : sworld) (N : mode) (Θ : tenv) (Γ : hctx) (Δ : lenv) (F : sfuture) (T : ty) : Prop :=
  ∃ T0, fspo W Θ Γ Δ F T0 ∧
    ((∃ p, T = ty_inst [p] T0) ∨ (∃ C, new_ok N W Γ C ∧ T = TEx LBot 1 C T0)).

Lemma typed_new_desc W N Θ Γ Δ F T c : typed W N Θ Γ Δ F ENew T c →
  (plain T → spo W (Qnew W N) false Θ Γ Δ F T) ∧ (∀ T0, T = TFresh T0 → fspo W Θ Γ Δ F T0).
Proof.
  remember ENew as e0 eqn:He. induction 1; try discriminate;
    try (match goal with H : Is_true (is_abs ?x), E : ?x = _ |- _ => rewrite E in H; exact (False_ind _ H) end);
    try (exfalso; match goal with Ht : typed _ _ _ _ _ _ ?x _ _, E : ?x = ENew |- _ =>
           rewrite E in Ht; let Hn := fresh in pose proof (typed_new_shape _ _ _ _ _ _ _ _ Ht) as Hn; simpl in Hn; exact Hn end).
  - (* E-New *)
    split; [intros []|intros T0 [= <-]; apply fspo_base].
  - (* E-Sub *)
    specialize (IHtyped He). split.
    + intros Hp. eapply spo_sub; [apply IHtyped; by eapply tsub_plain_l|eassumption].
    + intros T0' ->. destruct (tsub_fresh_inv _ _ _ _ H0) as (T0 & -> & Hsub).
      eapply fspo_sub; [by apply IHtyped|exact Hsub].
  - (* E-Pack *)
    specialize (IHtyped He). split; [intros _|intros ? [=]].
    eapply spo_pack; [eassumption|apply IHtyped; unfold ty_inst; by apply plain_pinst].
  - (* E-Open *)
    specialize (IHtyped He). split.
    + intros Hp. eapply spo_open; [eassumption|eassumption|apply IHtyped; by apply plain_pinst].
    + intros U0 ->. eapply fspo_open; [eassumption|eassumption|]. by apply IHtyped.
  - (* E-Conj *)
    specialize (IHtyped He). split; [intros _|intros ? [=]].
    eapply spo_conj; [eassumption|eassumption|by apply IHtyped].
  - (* E-At *)
    specialize (IHtyped He). split.
    + intros _. apply spo_base. exists T. split; [by apply IHtyped|left; by exists p].
    + intros T0' Heq. exfalso. destruct (plain_or_fresh T) as [HpT|(T00 & ->)].
      * pose proof (proj2 (plain_pinst (plist [p]) T) HpT) as Hpi. unfold ty_inst in Heq. by rewrite Heq in Hpi.
      * exact (fspo_plain _ _ _ _ _ _ (proj2 IHtyped _ eq_refl)).
  - (* E-Fresh *)
    specialize (IHtyped He). split; [intros _|intros ? [=]].
    apply spo_base. exists T. split; [by apply IHtyped|right; by exists C].
Qed.

Section spo_forms.
  Context (W : sworld) (N : mode).

  Lemma spo_var Θ Γ Δ F i T c : typed W N Θ Γ Δ F (Var i) T c →
    spo W (λ Θ Γ Δ F T, lenv_only Δ i T) false Θ Γ Δ F T.
  Proof.
    remember (Var i) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <-. by apply spo_base.
  Qed.

  Lemma spo_unit Θ Γ Δ F T c : typed W N Θ Γ Δ F EUnit T c →
    spo W (λ _ _ _ _ T, T = TUnit) false Θ Γ Δ F T.
  Proof.
    remember EUnit as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    by apply spo_base.
  Qed.

  Lemma spo_new Θ Γ Δ F T c : typed W N Θ Γ Δ F ENew T c → plain T →
    spo W (Qnew W N) false Θ Γ Δ F T.
  Proof. intros H Hp. exact (proj1 (typed_new_desc W N _ _ _ _ _ _ H) Hp). Qed.

  Lemma spo_pair Θ Γ Δ F e1 e2 T c : typed W N Θ Γ Δ F (Pair e1 e2) T c →
    spo W (λ Θ Γ Δ F T, ∃ Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T1' T2 c1 c2,
      lenv_split Δ Δ1 Δ2 ∧
      typed W N Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 T1 c1 ∧ plain T1 ∧
      lage c1 Δ2 Δ2' ∧ typed W N Θ2' Γ Δ2' (sf_unionb F (heads T1) (hbot T1)) e2 T2 c2 ∧
      tage c2 T1 T1' ∧ T = TProd T1' T2) false Θ Γ Δ F T.
  Proof.
    remember (Pair e1 e2) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <- <-. apply spo_base. do 11 eexists. split_and!; eauto.
  Qed.

  Lemma spo_letu Θ Γ Δ F e1 e2 T c : typed W N Θ Γ Δ F (LetU e1 e2) T c →
    spo W (λ Θ Γ Δ F T, ∃ Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' c1 c2,
      lenv_split Δ Δ1 Δ2 ∧
      typed W N Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 TUnit c1 ∧
      lage c1 Δ2 Δ2' ∧ typed W N Θ2' Γ Δ2' F e2 T c2) false Θ Γ Δ F T.
  Proof.
    remember (LetU e1 e2) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <- <-. apply spo_base. do 8 eexists. split_and!; eauto.
  Qed.

  Lemma spo_letp Θ Γ Δ F e1 e2 T c : typed W N Θ Γ Δ F (LetP e1 e2) T c →
    spo W (λ Θ Γ Δ F T, ∃ Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T1 T2 c1 c2,
      lenv_split Δ Δ1 Δ2 ∧
      typed W N Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 (TProd T1 T2) c1 ∧
      lage c1 Δ2 Δ2' ∧ typed W N Θ2' Γ (Some T2 :: Some T1 :: Δ2') F e2 T c2) false Θ Γ Δ F T.
  Proof.
    remember (LetP e1 e2) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <- <-. apply spo_base. do 10 eexists. split_and!; eauto.
  Qed.

  Lemma spo_abs Θ Γ Δ F e T c : typed W N Θ Γ Δ F (Lam e) T c →
    spo W (λ Θ Γ Δ F T, ∃ Θh Δh T1 U ub lb c a,
      lage a Δ Δh ∧ T = TLolli ub lb c T1 U a ∧
      typed W N Θh Γ (Some T1 :: Δh) (abs_fut ub) e U c) true Θ Γ Δ F T.
  Proof.
    remember (Lam e) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <-. apply spo_base. do 8 eexists. split_and!; eauto.
  Qed.

  Lemma spo_app Θ Γ Δ F e1 e2 T c : typed W N Θ Γ Δ F (App e1 e2) T c →
    spo W (λ Θ Γ Δ F T, ∃ Θ1 Θ2' Δ1 Δ2 Δ2' F1 F2 ub lb c0 T1 a1 c1 c2,
      lenv_split Δ Δ1 Δ2 ∧ lage c1 Δ2 Δ2' ∧
      typed W N Θ1 Γ Δ1 F1 e1 (TLolli ub lb c0 T1 T a1) c1 ∧
      typed W N Θ2' Γ Δ2' F2 e2 T1 c2) false Θ Γ Δ F T.
  Proof.
    remember (App e1 e2) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <- <-. apply spo_base. do 14 eexists. split_and!; eauto.
  Qed.

  Lemma spo_spawn Θ Γ Δ F e T c : typed W N Θ Γ Δ F (ESpawn e) T c →
    spo W (λ Θ Γ Δ F T, ∃ ub lb c' a c0,
      typed W N Θ Γ Δ F e (TLolli ub lb c' TUnit TUnit a) c0) false Θ Γ Δ F T.
  Proof.
    remember (ESpawn e) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <-. apply spo_base. do 5 eexists. eauto.
  Qed.

  Lemma spo_force Θ Γ Δ F e T c : typed W N Θ Γ Δ F (EForce e) T c →
    spo W (λ Θ Γ Δ F T, ∃ ub cb U c0,
      typed W N Θ Γ Δ F e (TBox ub cb U) c0 ∧ T = U) false Θ Γ Δ F T.
  Proof.
    remember (EForce e) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <-. apply spo_base. do 4 eexists. split; eauto.
  Qed.

  (** A box is E-Box, whose body sees no self, or E-Rec, which binds
      the self at the type of the box. *)
  Lemma spo_box Θ Γ Δ F e T c : typed W N Θ Γ Δ F (EBox e) T c →
    spo W (λ Θ Γ Δ F T, Θ = ∅ ∧ lenv_unl Δ ∧
      ((∃ ub cb U, T = TBox ub cb U ∧ typed W N ∅ Γ (None :: Δ) (∅, Some (rest_of ub)) e U cb) ∨
       (∃ c1, typed W N ∅ Γ (Some T :: Δ) F (EBox (rename S e)) T c1))) true Θ Γ Δ F T.
  Proof.
    remember (EBox e) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    - injection He as <-. apply spo_base. split_and!; [done|done|]. left. do 3 eexists. split; [reflexivity|eassumption].
    - injection He as <-. apply spo_base. split_and!; [done|done|]. right. eexists. eassumption.
  Qed.

  Lemma spo_close Θ Γ Δ F e T c : typed W N Θ Γ Δ F (EClose e) T c →
    spo W (λ Θ Γ Δ F T, ∃ S0 x a mS c0, T = TUnit ∧ ub_below_s W Γ (Some x) F ∧
      typed W N Θ Γ Δ F e (TSess S0 x a mS) c0) false Θ Γ Δ F T.
  Proof.
    remember (EClose e) as e0 eqn:He. induction 1; try discriminate; try spo_tac IHtyped.
    injection He as <-. apply spo_base. do 5 eexists. split_and!; eauto.
  Qed.
End spo_forms.

Section spo_sem.
  Context (W : sworld).

  Lemma spo_sem_gen Q g Θ Γ Δ F T : spo W Q g Θ Γ Δ F T → g = false →
    ∀ R σ γ, wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ Θ' Γ' Δ' F' T0 σ' τ, Q Θ' Γ' Δ' F' T0 ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ' γ ∧
      (∀ y, y ∈ F.1 → pt_inst τ y ∈ F'.1) ∧ (F.2 = Some RAll → F'.2 = Some RAll) ∧
      (∀ y, pt_inst σ' (pt_inst τ y) = pt_inst σ y) ∧
      (∀ R' v, R ⊑ R' → PV R' σ' T0 v → PV R' σ T v) ∧
      (∀ R' v, R ⊑ R' → PVpar R' σ T v → PVpar R' σ' T0 v).
  Proof.
    induction 1 as [g Θ Γ Δ F T HQ|g Θ Γ Δ F T T' _ IH Hsub|g Θ Γ Δ F m T xs Hl _ IH
      |g Θ Γ Δ F lb C T HC Hlb _ IH|g Θ Γ Δ F i Te m C T U Hi Hex _ IH|g Θ Γ Δ F m T xs Hl _ IH
      |g Θ Γ Δ F k T ss _ IH|g Θ Γ Δ F lb C T a HC _ IH|g Θ Γ Δ F T p _ IH|g Θ Γ Δ F T C _ IH
      |Θ Γ Δ F m T _ IH|Θ Γ Δ F k T ss _ IH
      |Θ Θh Γ Δ Δh F lb C T a Hla _ IH]; intros Hg R σ γ HW Hs HΔ; [| | | | | | | | | |discriminate..].
    - exists Θ, Γ, Δ, F, T, σ, pvar. split_and!; try done.
      + intros y Hy. by rewrite pt_inst_pvar.
      + intros y. by rewrite pt_inst_pvar.
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv. eapply PV_tsub; [exact Hsub|by eapply wmodels_mono|by eapply hsat_mono|by apply Hc].
      + intros R' v HR Hv. apply Hp; [done|].
        eapply PVpar_tsub; [exact Hsub|by eapply wmodels_mono|by eapply hsat_mono|done].
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv. eapply PV_pack; [done|by apply Hc].
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv.
        eapply (PV_conj W R' σ Γ); [by eapply wmodels_mono|by eapply hsat_mono|exact HC|exact Hlb|by apply Hc].
    - destruct (PV_ex_open R σ _ _ _ _ _ Hex (HΔ i _ Hi)) as (xs & Hl & Hw & Hv).
      assert (hsat R (pclose xs m σ) (hc_open m C Γ)) as Hs1 by (by apply hsat_open).
      assert (PΔ R (pclose xs m σ) (<[i := Some T]> (lenv_pinst (pshift m) Δ)) γ) as HΔ1.
      { intros j T' Hj. apply list_lookup_insert_Some in Hj as [(<- & [= <-] & _)|(Hne & Hj)]; [done|].
        rewrite lenv_pinst_lookup in Hj. destruct (Δ !! j) as [[T0|]|] eqn:E; simplify_eq/=.
        apply PV_pinst. apply (PV_ext R T0 σ); [intros a; symmetry; by apply pclose_shift|by apply HΔ]. }
      destruct (IH Hg R _ γ HW Hs1 HΔ1) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', (pt_inst τ ∘ pshift m). split_and!; try done.
      + intros y Hy. rewrite <-pt_inst_comp. apply HF1. unfold sf_pinst. simpl. by apply elem_of_map_2.
      + intros H2. apply HF2. unfold sf_pinst. simpl. by rewrite H2.
      + intros y. rewrite <-pt_inst_comp, Hag. by apply (pt_unshift _ σ m (pclose_shift xs m σ Hl)).
      + intros R' v HR Hv'. apply Hc in Hv'; [|done].
        apply (proj1 (PV_pinst R' U (pclose xs m σ) (pshift m) v)) in Hv'.
        refine (proj1 (PV_ext R' U _ _ v _) Hv'). intros a. cbn beta. by apply pclose_shift.
      + intros R' v HR Hv'. apply Hp; [done|]. apply (proj2 (PVpar_pinst R' U (pclose xs m σ) (pshift m) v)).
        refine (proj1 (PVpar_ext R' U _ _ v _) Hv'). intros a. cbn beta. symmetry. by apply pclose_shift.
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv. eapply PV_instp; [exact Hl|by apply Hc].
      + intros R' v HR Hv. apply Hp; [done|]. by eapply PVpar_instp.
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv. apply PV_sinst. exact (Hc R' v HR Hv).
      + intros R' v HR Hv. apply Hp; [done|]. by apply (PVpar_sinst R' σ k T ss v).
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv.
        eapply (PV_instc W R' σ Γ); [by eapply wmodels_mono|by eapply hsat_mono|exact HC|by apply Hc].
      + intros R' v HR Hv. apply Hp; [done|].
        eapply (PVpar_instc W R' σ Γ); [by eapply wmodels_mono|by eapply hsat_mono|exact HC|exact Hv].
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      + intros R' v HR Hv. destruct (Hc R' v HR Hv).
      + intros R' v HR Hv. apply Hp; [done|]. apply PVpar_ty_inst in Hv. simpl in Hv.
        exists [pt_inst σ p]. by split.
    - destruct (IH Hg R σ γ HW Hs HΔ) as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & HQ & Hs' & HΔ' & HF1 & HF2 & Hag & Hc & Hp).
      exists Θ', Γ', Δ', F', T0, σ', τ. split_and!; try done.
      intros R' v HR Hv. destruct (Hc R' v HR Hv).
  Qed.

  Lemma spo_sem Q Θ Γ Δ F T : spo W Q false Θ Γ Δ F T →
    ∀ R σ γ, wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ Θ' Γ' Δ' F' T0 σ' τ, Q Θ' Γ' Δ' F' T0 ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ' γ ∧
      (∀ y, y ∈ F.1 → pt_inst τ y ∈ F'.1) ∧ (F.2 = Some RAll → F'.2 = Some RAll) ∧
      (∀ y, pt_inst σ' (pt_inst τ y) = pt_inst σ y) ∧
      (∀ R' v, R ⊑ R' → PV R' σ' T0 v → PV R' σ T v) ∧
      (∀ R' v, R ⊑ R' → PVpar R' σ T v → PVpar R' σ' T0 v).
  Proof. intros H. exact (spo_sem_gen Q false Θ Γ Δ F T H eq_refl). Qed.

  (** The И descent of new, read at a point q put for ι. *)
  Lemma pclose1_pup q ρ τ a : pt_inst (pclose [q] 1 ρ) (pup 1 τ a) = pclose [q] 1 (pt_inst ρ ∘ τ) a.
  Proof. unfold pclose. rewrite <-pup_comp, pt_inst_comp. reflexivity. Qed.

  Lemma fspo_sem Θ Γ Δ F T0 : fspo W Θ Γ Δ F T0 →
    ∀ R σ γ, wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ Γ' σ' S m1 m2, hsat R σ' Γ' ∧
      ∀ R' q v, R ⊑ R' →
        PV R' (pclose [q] 1 σ') (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2)) v →
        PV R' (pclose [q] 1 σ) T0 v.
  Proof.
    induction 1 as [Γ Δ F S m1 m2|Θ Γ Δ F T T' _ IH Hsub|Θ Γ Δ F i Te m C T U Hi Hex _ IH];
      intros R σ γ HW Hs HΔ.
    - exists Γ, σ, S, m1, m2. split; [done|]. intros R' q v _ Hv. exact Hv.
    - destruct (IH R σ γ HW Hs HΔ) as (Γ' & σ' & S & m1 & m2 & Hs' & Hc).
      exists Γ', σ', S, m1, m2. split; [done|]. intros R' q v HR Hv.
      eapply PV_tsub; [exact Hsub|by eapply wmodels_mono| |by apply Hc].
      apply (hsat_open R' σ Γ 1 bcs_true [q]); [done|by eapply hsat_mono|apply wholds_true].
    - destruct (PV_ex_open R σ _ _ _ _ _ Hex (HΔ i _ Hi)) as (xs & Hl & Hw & Hv).
      assert (hsat R (pclose xs m σ) (hc_open m C Γ)) as Hs1 by (by apply hsat_open).
      assert (PΔ R (pclose xs m σ) (<[i := Some T]> (lenv_pinst (pshift m) Δ)) γ) as HΔ1.
      { intros j T' Hj. apply list_lookup_insert_Some in Hj as [(<- & [= <-] & _)|(Hne & Hj)]; [done|].
        rewrite lenv_pinst_lookup in Hj. destruct (Δ !! j) as [[T1|]|] eqn:E; simplify_eq/=.
        apply PV_pinst. apply (PV_ext R T1 σ); [intros a; symmetry; by apply pclose_shift|by apply HΔ]. }
      destruct (IH R _ γ HW Hs1 HΔ1) as (Γ' & σ' & S & m1 & m2 & Hs' & Hc).
      exists Γ', σ', S, m1, m2. split; [done|]. intros R' q v HR Hv'.
      apply Hc in Hv'; [|done].
      apply (proj1 (PV_pinst R' U _ _ v)) in Hv'.
      refine (proj1 (PV_ext R' U _ _ v _) Hv'). intros a. cbn beta.
      rewrite pclose1_pup. unfold pclose. f_equal. apply pup_ext. intros b.
      unfold compose. by apply pclose_shift.
  Qed.

  (** With generalizations in the stack, a parameter that the given type
      reads gives an instance of every generalization on the way, and
      the base reads it too. *)
  Lemma spo_sem_g Q g Θ Γ Δ F T : spo W Q g Θ Γ Δ F T →
    ∀ R σ γ v, wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PVpar R σ T v →
    ∃ Θ' Γ' Δ' F' T0 σ', Q Θ' Γ' Δ' F' T0 ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ' γ ∧ PVpar R σ' T0 v.
  Proof.
    induction 1 as [g Θ Γ Δ F T HQ|g Θ Γ Δ F T T' _ IH Hsub|g Θ Γ Δ F m T xs Hl _ IH
      |g Θ Γ Δ F lb C T HC Hlb _ IH|g Θ Γ Δ F i Te m C T U Hi Hex _ IH|g Θ Γ Δ F m T xs Hl _ IH
      |g Θ Γ Δ F k T ss _ IH|g Θ Γ Δ F lb C T a HC _ IH|g Θ Γ Δ F T p _ IH|g Θ Γ Δ F T C _ IH
      |Θ Γ Δ F m T _ IH|Θ Γ Δ F k T ss _ IH
      |Θ Θh Γ Δ Δh F lb C T a Hla _ IH]; intros R σ γ v HW Hs HΔ Hp.
    - by exists Θ, Γ, Δ, F, T, σ.
    - apply (IH R σ γ v HW Hs HΔ). eapply PVpar_tsub; [exact Hsub|done|done|done].
    - simpl in Hp. destruct Hp.
    - simpl in Hp. destruct Hp.
    - destruct (PV_ex_open R σ _ _ _ _ _ Hex (HΔ i _ Hi)) as (xs & Hl & Hw & Hv).
      assert (hsat R (pclose xs m σ) (hc_open m C Γ)) as Hs1 by (by apply hsat_open).
      assert (PΔ R (pclose xs m σ) (<[i := Some T]> (lenv_pinst (pshift m) Δ)) γ) as HΔ1.
      { intros j T' Hj. apply list_lookup_insert_Some in Hj as [(<- & [= <-] & _)|(Hne & Hj)]; [done|].
        rewrite lenv_pinst_lookup in Hj. destruct (Δ !! j) as [[T0|]|] eqn:E; simplify_eq/=.
        apply PV_pinst. apply (PV_ext R T0 σ); [intros a; symmetry; by apply pclose_shift|by apply HΔ]. }
      apply (IH R _ γ v HW Hs1 HΔ1). apply (proj2 (PVpar_pinst R U (pclose xs m σ) (pshift m) v)).
      refine (proj1 (PVpar_ext R U _ _ v _) Hp). intros a. cbn beta. symmetry. by apply pclose_shift.
    - apply (IH R σ γ v HW Hs HΔ). by eapply PVpar_instp.
    - apply (IH R σ γ v HW Hs HΔ). by apply (PVpar_sinst R σ k T ss v).
    - apply (IH R σ γ v HW Hs HΔ). eapply (PVpar_instc W R σ Γ); [done|done|exact HC|exact Hp].
    - apply (IH R σ γ v HW Hs HΔ). apply PVpar_ty_inst in Hp. simpl in Hp. exists [pt_inst σ p]. by split.
    - destruct Hp.
    - destruct Hp as (xs & Hl & Hp).
      assert (hsat R (pclose xs m σ) (hc_open m bcs_true Γ)) as Hs1
        by (apply hsat_open; [done|done|apply wholds_true]).
      assert (PΔ R (pclose xs m σ) (lenv_pinst (pshift m) Δ) γ) as HΔ1.
      { apply PΔ_pinst. apply (PΔ_ext R σ); [intros b; symmetry; by apply pclose_shift|done]. }
      exact (IH R _ γ v HW Hs1 HΔ1 Hp).
    - apply (IH R σ γ v HW Hs HΔ). by apply (PVpar_sinst R σ k T ss v).
    - destruct Hp as (Hw & Hp).
      assert (hsat R (pclose [] 0 σ) (hc_open 0 C Γ)) as Hs1 by (by apply hsat_open).
      assert (PΔ R (pclose [] 0 σ) (lenv_pinst (pshift 0) Δh) γ) as HΔ1.
      { apply PΔ_pinst. apply (PΔ_ext R σ); [intros b; symmetry; by apply pclose_shift|].
        by eapply PΔ_lage. }
      apply (IH R _ γ v HW Hs1 HΔ1). apply (PVpar_ext R T σ); [intros b; symmetry; apply pclose_nil|exact Hp].
  Qed.

  (** A box at a type T that has v as a parameter reaches its body.
      Each E-Rec on the way binds its self to the box read at its type,
      so the body sees the given context behind n selves, and the
      parameter of its box holds v. *)
  Lemma box_walk N Θ Γ Δ F b T c : typed W N Θ Γ Δ F (EBox b) T c →
    ∀ R σ γ v, wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PVpar R σ T v →
    ∃ Γ' Δb ub cb U σ' γb n,
      typed W N ∅ Γ' Δb (∅, Some (rest_of ub)) (rename (Nat.add n) b) U cb ∧
      hsat R σ' Γ' ∧ PΔ R σ' Δb γb ∧ PVpar R σ' U v ∧ ∀ x, γb (n + S x) = γ x.
  Proof.
    intros Ht. remember (EBox b) as e0 eqn:He. revert b He.
    induction Ht; intros b0 He R σ γ v HW Hs HΔ Hp; try discriminate.
    - (* E-Box *)
      injection He as <-.
      match goal with
      | Hb : typed _ _ _ ?Γ0 (None :: ?Δ0) _ _ _ _, Hp : PVpar _ _ (TBox ?ub ?cb ?U0) _ |- _ =>
          exists Γ0, (None :: Δ0), ub, cb, U0, σ, (PU .: γ), 0; rewrite rename_add0;
          split_and!; [exact Hb|exact Hs| |exact Hp|intros x; reflexivity]
      end.
      intros [|i] T' Hi; [simpl in Hi; discriminate|by apply HΔ].
    - (* E-Sub *)
      match goal with IH : ∀ b, _ = EBox b → _, Hsub : tsub _ _ _ _ |- _ =>
        apply (IH b0 He R σ γ v HW Hs HΔ); eapply PVpar_tsub; [exact Hsub|exact HW|exact Hs|exact Hp] end.
    - (* E-Pack *)
      simpl in Hp. destruct Hp.
    - (* E-Open *)
      match goal with
      | Hi : _ !! ?i = Some (Some _), Hex : ex_open _ ?m ?C _, IH : ∀ b, _ = EBox b → _,
        Hs : hsat _ _ ?Γ0, Hp : PVpar _ _ ?U0 _ |- _ =>
          destruct (PV_ex_open R σ _ _ _ _ _ Hex (HΔ i _ Hi)) as (xs & Hl & Hw & Hv);
          apply (IH b0 He R (pclose xs m σ) γ v HW);
          [by apply hsat_open
          |by apply PΔ_open
          |apply (proj2 (PVpar_pinst R U0 (pclose xs m σ) (pshift m) v));
           refine (proj1 (PVpar_ext R U0 _ _ v _) Hp); intros a; cbn beta; symmetry; by apply pclose_shift]
      end.
    - (* E-Inst-Pt *)
      match goal with IH : ∀ b, _ = EBox b → _ |- _ =>
        apply (IH b0 He R σ γ v HW Hs HΔ); eapply PVpar_instp; [eassumption|exact Hp] end.
    - (* E-Inst-Sess *)
      match goal with IH : ∀ b, _ = EBox b → _ |- _ =>
        apply (IH b0 He R σ γ v HW Hs HΔ); exact (proj1 (PVpar_sinst R σ _ _ _ v) Hp) end.
    - (* E-Inst-Imp *)
      match goal with IH : ∀ b, _ = EBox b → _, HC : hold_at _ _ _ [] |- _ =>
        apply (IH b0 He R σ γ v HW Hs HΔ); eapply (PVpar_instc W R σ); [exact HW|exact Hs|exact HC|exact Hp] end.
    - (* E-Gen-Pt *)
      match goal with Hp : PVpar _ _ (TAllP ?m _) _, IH : ∀ b, _ = EBox b → _ |- _ =>
        destruct Hp as (xs & Hl & Hp);
        apply (IH b0 He R (pclose xs m σ) γ v HW);
        [apply hsat_open; [done|done|apply wholds_true]
        |apply PΔ_pinst; apply (PΔ_ext R σ); [intros a; symmetry; by apply pclose_shift|done]
        |exact Hp]
      end.
    - (* E-Gen-Sess *)
      match goal with IH : ∀ ss, length ss = ?k → _ → ∀ b, _ = EBox b → _ |- _ =>
        apply (IH (repeat SEnd k) (repeat_length _ _) (sinsts_repeat_end _ _) b0 He R σ γ v HW Hs HΔ);
        apply (proj2 (PVpar_sinst R σ k _ _ v)); exact Hp end.
    - (* E-Gen-Imp *)
      destruct Hp as (Hw & Hp).
      match goal with IH : ∀ b, _ = EBox b → _ |- _ => apply (IH b0 He R (pclose [] 0 σ) γ v HW) end.
      + by apply hsat_open.
      + apply PΔ_pinst. apply (PΔ_ext R σ); [intros y; symmetry; by apply pclose_shift|by eapply PΔ_lage].
      + match goal with |- PVpar _ _ ?T0 _ =>
          apply (PVpar_ext R T0 σ); [intros y; symmetry; apply pclose_nil|exact Hp] end.
    - (* E-Rec *)
      injection He as <-.
      match goal with
      | Ht : typed _ _ _ _ (Some ?T1 :: _) _ (EBox _) _ _, IH : ∀ b, EBox _ = EBox b → _ |- _ =>
          assert (unlimited T1) as Hu
            by (destruct (typed_box_unl _ _ _ _ _ _ _ _ _ Ht (Some T1) (list_elem_of_here _ _))
                  as [?|(U0 & [= <-] & HU0)]; done);
          destruct (IH _ eq_refl R σ (PBox σ T1 .: γ) v HW Hs (PΔ_cons _ _ _ _ _ _ (PV_bden R σ T1 Hu) HΔ) Hp)
            as (Γ' & Δb & ub & cb & U & σ' & γb & n & Hb & Hs' & HΔ' & Hp' & Hγ)
      end.
      exists Γ', Δb, ub, cb, U, σ', γb, (S n). split_and!; [|done|done|done|].
      + rewrite rename_rename in Hb. erewrite rename_ext; [exact Hb|]. intros x. simpl. lia.
      + intros x. transitivity (γb (n + S (S x))); [f_equal; lia|exact (Hγ (S x))].
    - (* E-Conj *)
      simpl in Hp. destruct Hp.
    - (* E-At *)
      match goal with IH : ∀ b, _ = EBox b → _ |- _ =>
        apply (IH b0 He R σ γ v HW Hs HΔ); apply PVpar_ty_inst in Hp; simpl in Hp;
        exists [pt_inst σ p]; by split end.
    - (* E-Fresh *)
      simpl in Hp. destruct Hp.
  Qed.
End spo_sem.

(** ** A creation at a fresh base under (gen-new)

    The world construction of [Erel_new] (compat/Redex.v): every ranked
    world W1 with the semantic (gen-new) of C grows to a world that
    holds C at a fresh point. It takes excluded middle for the largest
    rank of a finite set ([list_max_rank]). *)
Lemma gen_new_ext (EM : excluded_middle) W1 C :
  wranked W1 → gen_new_sem W1 C → ∃ π W', W1 ⊑ W' ∧ wholds W' C [π].
Proof.
  intros HR1 (Hwf & Hcc & Sr & HnT & Hex & Hstp & Hen).
  destruct (fresh_const W1 (bc_env C)) as (a & Ha1 & Ha2).
  set (π := MkPt (NConst a) true 0).
  set (σ := plist (π :: bc_env C)).
  assert (σ 0 = MkPt (NConst a) true 0) as Hσ by done.
  set (rk0 := wgrow_rank W1 (λ y, onat (pt_off y))).
  assert (∀ x y, W1 ⊢ x ≺ y → olt (rk0 x) (rk0 y)) as Hrk0.
  { intros x y. unfold rk0, wgrow_rank. intros [Hp|(Hx & Hy & Hlt)].
    - pose proof (rin_po W1 x y Hp) as Hr. destruct (po_root x y Hp) as [_ Ho].
      destruct (decide (rin W1 x)) as [Hx|Hx].
      + rewrite decide_True by tauto. by apply rank_po.
      + rewrite decide_False by tauto. by apply onat_lt.
    - rewrite !decide_True by done. by apply w_ord_rank. }
  set (b0 := λ u0 : point, olim (λ s : {y : point | pt_root y ≠ NConst a ∧ bcs_at C [π] (FLt y (pt_inst σ u0))},
               osucc (rk0 (proj1_sig s)))).
  set (ρ := λ x, if decide (pt_root x = NConst a) then rank_base (new_step C) b0 Hwf (pt_unroot a x)
                 else onat (pt_off x)).
  set (B := {[NConst a]} ∪ (list_to_set (pt_root <$> bc_env C) : gset pname)).
  assert (ranks_po B ρ) as Hρ.
  { intros x _. unfold ρ. change (pt_root x⁺) with (pt_root x). change (pt_root x‾⁺) with (pt_root x).
    destruct (decide (pt_root x = NConst a)) as [Hx|Hx].
    - pose proof (pt_root_unroot a x Hx) as H0.
      split; apply rank_base_lt; (split; [done|split; [done|right]]);
        [left|right]; done.
    - split; apply onat_lt; simpl; lia. }
  set (W' := wgrow W1 HR1 B ρ Hρ).
  assert (∀ x y, rin W' x → rin W' y → olt (w_rank W' x) (w_rank W' y) → W' ⊢ x ≺ y) as HltW.
  { intros x y Hx Hy H. right. split_and!; [done|done|]. apply w_ord_rank; [apply wgrow_ranked|done|done|done]. }
  assert (∀ x, pt_root x = NConst a → w_rank W' x = rank_base (new_step C) b0 Hwf (pt_unroot a x)) as Hra.
  { intros x Hx. unfold W'. rewrite wgrow_rank_new; [unfold ρ; by rewrite decide_True|]. unfold rin. rewrite Hx. done. }
  assert (∀ x, pt_root x ≠ NConst a → w_rank W' x = rk0 x) as Hro.
  { intros x Hx. unfold W'. change (w_rank (wgrow W1 HR1 B ρ Hρ) x) with (wgrow_rank W1 ρ x).
    unfold rk0, wgrow_rank. case_decide; [done|].
    unfold ρ. by rewrite decide_False. }
  (* the instance of a point of the tree of 0, and of a context point *)
  assert (∀ p, in_tree0 p → pt_root (pt_inst σ p) = NConst a ∧ rin W' (pt_inst σ p) ∧
            w_rank W' (pt_inst σ p) = rank_base (new_step C) b0 Hwf p) as Htr.
  { intros p Hp. assert (pt_root (pt_inst σ p) = NConst a) as Hr by (rewrite pt_root_inst_var, Hp; done).
    split_and!; [done|apply wgrow_rin; rewrite Hr; set_solver|].
    by rewrite (Hra _ Hr), (pt_unroot_inst a σ Hσ p Hp). }
  assert (∀ p, pn_vb (1 + length (bc_env C)) (pt_name p) → ¬ in_tree0 p →
            pt_inst σ p = ctx_pt C p ∧ pt_root (pt_inst σ p) ≠ NConst a ∧ rin W' (pt_inst σ p)) as Hout.
  { intros p Hsp Hp. apply pn_vb_root in Hsp as ([|j] & Hj & Hjl); [by destruct Hp|].
    simpl in Hjl. destruct (lookup_lt_is_Some_2 (bc_env C) j ltac:(lia)) as [yj Hyj].
    assert (pt_root (pt_inst σ p) = pt_root yj) as Hr.
    { rewrite pt_root_inst_var. change (pt_root p) with (pn_root (pt_name p)). rewrite Hj.
      simpl. unfold σ, plist. simpl. by rewrite Hyj. }
    split_and!.
    - unfold ctx_pt. apply pt_inst_ext_root. intros b Hb. change (pt_root p) with (pn_root (pt_name p)) in Hb.
      rewrite Hj in Hb. injection Hb as <-. done.
    - rewrite Hr. apply Ha2. by eapply list_elem_of_lookup_2.
    - apply wgrow_rin. rewrite Hr. apply elem_of_union_r, elem_of_list_to_set.
      apply list_elem_of_fmap. exists yj. split; [done|]. by eapply list_elem_of_lookup_2. }
  (* a point paired with T lies at or below the rank of some t ∈ T *)
  assert (∀ s, in_tree0 s → ∀ T, Sr s T → ∃ t, t ∈ T ∧ ole (rank_base (new_step C) b0 Hwf s) (rk0 t)) as Hinv.
  { intros s. induction (Hwf s) as [s _ IH]. intros Hsin T HT.
    destruct (list_max_rank EM rk0 T (HnT s T HT)) as (tm & Htm & Hmax).
    exists tm. split; [done|]. apply rank_base_le.
    - unfold b0. apply ole_lim_l. intros [y [Hyr Hy]]. cbn [proj1_sig].
      apply bcs_at_iff in Hy as ([z0 s0] & Hf & Hsc & Heq). simpl in Heq. injection Heq as Ey Es.
      try change (plist ([π] ++ bc_env C)) with σ in Ey, Es. try change (plist (π :: bc_env C)) with σ in Ey, Es.
      assert (in_tree0 s0) as Hs0.
      { destruct (decide (in_tree0 s0)) as [?|Hn]; [done|]. exfalso.
        destruct Hsc as [_ Hsc]. destruct (Hout s0 Hsc Hn) as (_ & Hne & _).
        apply Hne. rewrite <-Es. by apply Htr. }
      assert (s0 = s) as ->.
      { rewrite <-(pt_unroot_inst a σ Hσ s0 Hs0), <-(pt_unroot_inst a σ Hσ s Hsin). by rewrite Es. }
      assert (¬ in_tree0 z0) as Hz0.
      { intros Hz. apply Hyr. rewrite Ey. by apply Htr. }
      destruct Hsc as [Hsz Hss]. destruct (Hout z0 Hsz Hz0) as (Ez & _ & _). rewrite Ey, Ez.
      destruct (Hen s T z0 HT) as (t & Ht & Hlt); [split; [done|split; done]|done|].
      eapply olt_trans_le; [apply Hrk0, Hlt|apply Hmax, Ht].
    - intros s' Hs'. destruct (Hstp s T s' HT Hs') as (T' & HT' & Hlt).
      destruct (IH s' Hs' (proj1 Hs') T' HT') as (t' & Ht' & Hle).
      destruct (Hlt t' Ht') as (t & Ht & Hlt').
      eapply ole_trans_lt; [exact Hle|]. eapply olt_trans_le; [apply Hrk0, Hlt'|apply Hmax, Ht]. }
  exists π, W'. split; [apply wgrow_ext|].
  intros x y Hf. pose proof Hf as Hf0.
    apply bcs_at_iff in Hf as ([x0 y0] & Hf & Hsc & Heq). simpl in Heq. injection Heq as -> ->.
    try change (plist ([π] ++ bc_env C)) with σ in Hf0 |- *. try change (plist (π :: bc_env C)) with σ in Hf0 |- *.
    assert (cfact C x0 y0) as Hcf by (split; [done|exact Hsc]).
    destruct Hsc as [Hsx Hsy].
    destruct (decide (in_tree0 y0)) as [Hy0|Hy0], (decide (in_tree0 x0)) as [Hx0|Hx0].
    * destruct (Htr y0 Hy0) as (_ & Hry & Ey). destruct (Htr x0 Hx0) as (_ & Hrx & Ex).
      apply HltW; [done|done|]. rewrite Ex, Ey. apply rank_base_lt.
      split; [done|split; [done|left; exact Hcf]].
    * destruct (Htr y0 Hy0) as (_ & Hry & Ey). destruct (Hout x0 Hsx Hx0) as (_ & Hx & Hrx).
      apply HltW; [done|done|]. rewrite (Hro _ Hx), Ey.
      eapply olt_trans_le; [|apply rank_base_ge].
      unfold b0, olt. apply (ole_lim_r _ _ (exist _ (pt_inst σ x0) (conj Hx Hf0))). apply ole_refl.
    * destruct (Htr x0 Hx0) as (_ & Hrx & Ex). destruct (Hout y0 Hsy Hy0) as (Ey & Hy & Hry).
      destruct (Hex x0 y0 Hcf Hx0 Hy0) as (T & HT & Hlt).
      destruct (Hinv x0 Hx0 T HT) as (t & Ht & Hle).
      apply HltW; [done|done|]. rewrite Ex, (Hro _ Hy), Ey.
      eapply ole_trans_lt; [exact Hle|]. by apply Hrk0, Hlt.
    * destruct (Hout x0 Hsx Hx0) as (Ex & _ & _). destruct (Hout y0 Hsy Hy0) as (Ey & _ & _).
      rewrite Ex, Ey. eapply w_lt_mono; [apply wgrow_ext|]. by apply Hcc.
Qed.

(** ** Values and contexts along a derivation *)

Lemma lenv_heads_lookup Δ j T : Δ !! j = Some (Some T) → heads T ⊆ lenv_heads Δ.
Proof.
  revert j. induction Δ as [|[T'|] Δ IH]; intros [|j] Hj; simpl in *; try done.
  - injection Hj as ->. set_solver.
  - specialize (IH j Hj). set_solver.
  - by apply (IH j).
Qed.

Lemma lenv_bot_lookup Δ j T : Δ !! j = Some (Some T) → hbot T = true → lenv_bot Δ = true.
Proof.
  revert j. induction Δ as [|[T'|] Δ IH]; intros [|j] Hj Hb; simpl in *; try done.
  - injection Hj as ->. by rewrite Hb.
  - rewrite (IH j Hj Hb). apply orb_true_r.
  - by apply (IH j).
Qed.

Lemma sf_unionb_fst' F X b : (sf_unionb F X b).1 = F.1 ∪ X.
Proof. by destruct b. Qed.

Section values.
  Context (W : sworld).

  Lemma var_PV N Θ Γ Δ F i T c R σ γ : typed W N Θ Γ Δ F (Var i) T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PV R σ T (γ i).
  Proof.
    intros Ht HW Hs HΔ. apply spo_var in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & [Hi _] & Hs' & HΔ' & _ & _ & _ & Hc & _).
    apply (Hc R); [apply wext_refl|]. by apply HΔ'.
  Qed.

  Lemma unit_PV N Θ Γ Δ F T c R σ γ : typed W N Θ Γ Δ F EUnit T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PV R σ T PU.
  Proof.
    intros Ht HW Hs HΔ. apply spo_unit in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & -> & Hs' & HΔ' & _ & _ & _ & Hc & _).
    by apply (Hc R); [apply wext_refl|].
  Qed.

  (** A creation, at a fresh base or at a field, yields the two ends of
      a channel at q and q̄, in a world that may grow. *)
  Lemma new_PV (EM : excluded_middle) Θ Γ Δ F T c R σ γ : typed W (Some tt) Θ Γ Δ F ENew T c → plain T →
    wranked R → wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ R' q, R ⊑ R' ∧ PV R' σ T (PP (PE q) (PE q‾)).
  Proof.
    intros Ht Hp HR HW Hs HΔ. apply spo_new in Ht; [|done].
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & (T00 & Hfs & HQ) & Hs' & HΔ' & _ & _ & _ & Hc & _).
    destruct (fspo_sem W _ _ _ _ _ Hfs R σ' γ HW Hs' HΔ') as (Γ'' & σ'' & S & m1 & m2 & Hs'' & Htr).
    destruct HQ as [(p & ->)|(C & Hok & ->)].
    - exists R, (pt_inst σ' p). split; [apply wext_refl|]. apply (Hc R _ (wext_refl R)).
      apply PV_ty_inst. cbn [fmap list_fmap length]. apply (Htr R _ _ (wext_refl R)). simpl.
      exists (PE (pt_inst σ' p)), (PE (pt_inst σ' p)‾). split_and!; [done| |].
      + rewrite pt_inst_pvar_at, (pclose_lt [pt_inst σ' p] 1 σ'' 0) by (simpl; lia). done.
      + rewrite pt_inst_dual, pt_inst_pvar_at, (pclose_lt [pt_inst σ' p] 1 σ'' 0) by (simpl; lia). done.
    - pose proof (gen_new_sem_of W R Γ' σ' C HW Hs' (new_ok_gen (Some tt) W Γ' C ltac:(done) Hok)) as HG.
      destruct (gen_new_ext EM R _ HR HG) as (π & R' & HRR & Hw).
      exists R', π. split; [done|]. apply (Hc R' _ HRR). simpl.
      exists [π]. split_and!; [done|by apply (wholds_pclose_bind R' [π] 1 σ' C)|done|].
      apply (Htr R' π _ HRR). simpl.
      exists (PE π), (PE π‾). split_and!; [done| |].
      + rewrite pt_inst_pvar_at, (pclose_lt [π] 1 σ'' 0) by (simpl; lia). done.
      + rewrite pt_inst_dual, pt_inst_pvar_at, (pclose_lt [π] 1 σ'' 0) by (simpl; lia). done.
  Qed.

  Lemma pair_new_PV (EM : excluded_middle) Θ Γ Δ F T c R σ γ :
    typed W (Some tt) Θ Γ Δ F (Pair ENew EUnit) T c →
    wranked R → wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ R' q, R ⊑ R' ∧ PV R' σ T (PP (PP (PE q) (PE q‾)) PU).
  Proof.
    intros Ht HR HW Hs HΔ. apply spo_pair in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ' & Γ' & Δ' & F' & T0 & σ' & τ & (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T1' & T2 & c1 & c2
        & Hls & H1 & Hp1 & Hla & H2 & Hag & ->) & Hs' & HΔ' & _ & _ & _ & Hc & _).
    destruct (new_PV EM _ _ _ _ _ _ _ _ _ H1 Hp1 HR HW Hs' (PΔ_split_l _ _ _ _ _ _ Hls HΔ'))
      as (R' & q & HRR & Hv1).
    assert (PV R' σ' T2 PU) as Hv2.
    { eapply unit_PV; [exact H2|by eapply wmodels_mono|by eapply hsat_mono|].
      eapply PΔ_lage; [exact Hla|]. eapply PΔ_mono; [exact HRR|]. by eapply PΔ_split_r. }
    exists R', q. split; [done|]. apply (Hc R' _ HRR). simpl. do 2 eexists.
    split_and!; [done| |done]. by apply (PV_tage R' c2 T1 T1').
  Qed.

  (** let ⟨c, c′⟩ = new in e: e is typed at a model of a context that
      holds the two ends at q and q̄. *)
  Lemma letnew_step (EM : excluded_middle) Θ Γ Δ F e T c R σ γ :
    typed W (Some tt) Θ Γ Δ F (LetP (Pair ENew EUnit) (LetU (Var 0) (LetP (Var 1) e))) T c →
    wranked R → wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ R' q Θ' Γ' Δ' F' T' c' σ', R ⊑ R' ∧ typed W (Some tt) Θ' Γ' Δ' F' e T' c' ∧ hsat R' σ' Γ' ∧
      PΔ R' σ' Δ' (PE q‾ .: PE q .: PU .: PP (PE q) (PE q‾) .: γ).
  Proof.
    intros Ht HR HW Hs HΔ. apply spo_letp in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & τ0 & (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & c1 & c2
        & Hls & H1 & Hla & H2) & Hs0 & HΔ0 & _).
    destruct (pair_new_PV EM _ _ _ _ _ _ _ _ _ H1 HR HW Hs0 (PΔ_split_l _ _ _ _ _ _ Hls HΔ0))
      as (R1 & q & HR1 & Hv).
    destruct Hv as (a & b & [= <- <-] & Ha & Hb).
    assert (wmodels R1 W) as HW1 by (by eapply wmodels_mono).
    assert (PΔ R1 σ0 (Some T2 :: Some T1 :: Δ2') (PU .: PP (PE q) (PE q‾) .: γ)) as HΔ1.
    { apply PΔ_cons; [done|]. apply PΔ_cons; [done|].
      eapply PΔ_lage; [exact Hla|]. eapply PΔ_mono; [exact HR1|]. by eapply PΔ_split_r. }
    apply spo_letu in H2.
    destruct (spo_sem W _ _ _ _ _ _ H2 R1 σ0 _ HW1 (hsat_mono _ _ _ _ HR1 Hs0) HΔ1)
      as (Θ3 & Γ3 & Δ3 & F3 & T3 & σ3 & τ3 & (Θ4 & Θ5 & Θ5' & Δ4 & Δ5 & Δ5' & c4 & c5
        & Hls2 & _ & Hla2 & H3) & Hs3 & HΔ3 & _).
    apply spo_letp in H3.
    destruct (spo_sem W _ _ _ _ _ _ H3 R1 σ3 _ HW1 Hs3 (PΔ_lage _ _ _ _ _ _ Hla2 (PΔ_split_r _ _ _ _ _ _ Hls2 HΔ3)))
      as (Θ6 & Γ6 & Δ6 & F6 & T6 & σ6 & τ6 & (Θ7 & Θ8 & Θ8' & Δ7 & Δ8 & Δ8' & A & B & c7 & c8
        & Hls3 & Hv1 & Hla3 & He) & Hs6 & HΔ6 & _).
    pose proof (var_PV _ _ _ _ _ _ _ _ _ _ _ Hv1 HW1 Hs6 (PΔ_split_l _ _ _ _ _ _ Hls3 HΔ6)) as Hx.
    simpl in Hx. destruct Hx as (a' & b' & [= <- <-] & Ha' & Hb').
    exists R1, q, Θ8', Γ6, (Some B :: Some A :: Δ8'), F6, T6, c8, σ6. split_and!; [done|exact He|done|].
    apply PΔ_cons; [done|]. apply PΔ_cons; [done|]. eapply PΔ_lage; [exact Hla3|]. by eapply PΔ_split_r.
  Qed.

  Lemma letu_split N Θ Γ Δ F e1 e2 T c R σ γ : typed W N Θ Γ Δ F (LetU e1 e2) T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ Θ1 Γ' Δ1 F1 c1 Θ2' Δ2' F' T' c2 σ', typed W N Θ1 Γ' Δ1 F1 e1 TUnit c1 ∧
      typed W N Θ2' Γ' Δ2' F' e2 T' c2 ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ1 γ ∧ PΔ R σ' Δ2' γ.
  Proof.
    intros Ht HW Hs HΔ. apply spo_letu in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & τ0 & (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & c1 & c2
        & Hls & H1 & Hla & H2) & Hs0 & HΔ0 & _).
    do 11 eexists. split_and!; [exact H1|exact H2|exact Hs0|by eapply PΔ_split_l|].
    eapply PΔ_lage; [exact Hla|]. by eapply PΔ_split_r.
  Qed.

  Lemma spawn_lam_step N Θ Γ Δ F e T c R σ γ : typed W N Θ Γ Δ F (ESpawn (Lam e)) T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ Θ' Γ' Δ' F' U' c' σ', typed W N Θ' Γ' Δ' F' e U' c' ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ' (PU .: γ).
  Proof.
    intros Ht HW Hs HΔ. apply spo_spawn in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & τ0 & (ub & lb & c' & a & c0 & Hl) & Hs0 & HΔ0 & _).
    apply spo_abs in Hl.
    destruct (spo_sem_g W _ _ _ _ _ _ _ Hl R σ0 γ PU HW Hs0 HΔ0 eq_refl)
      as (Θ1 & Γ1 & Δ1 & F1 & T1 & σ1 & (Θh & Δh & A & U & ub' & lb' & c'' & a' & Hla & -> & He)
        & Hs1 & HΔ1 & HA). simpl in HA.
    do 7 eexists. split_and!; [exact He|exact Hs1|]. apply PΔ_cons; [done|]. by eapply PΔ_lage.
  Qed.

  (** force e at an arrow whose parameter holds v: e is a box whose
      result reads v as its parameter. *)
  Lemma force_step N Θ Γ Δ F e ub lb c0 T1 U a c R σ γ v :
    typed W N Θ Γ Δ F (EForce e) (TLolli ub lb c0 T1 U a) c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PV R σ T1 v →
    ∃ Θ' Γ' Δ' F' ub' cb U' c' σ', typed W N Θ' Γ' Δ' F' e (TBox ub' cb U') c' ∧
      hsat R σ' Γ' ∧ PΔ R σ' Δ' γ ∧ PVpar R σ' U' v.
  Proof.
    intros Ht HW Hs HΔ Hv. apply spo_force in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & τ0 & (ub' & cb & U' & c0' & He & ->)
        & Hs0 & HΔ0 & _ & _ & _ & _ & Hp).
    pose proof (Hp R v (wext_refl R) Hv) as Hpv.
    by exists Θ0, Γ0, Δ0, F0, ub', cb, U', c0', σ0.
  Qed.

  (** close c in e2, where e2 uses the end w at s: the point of c lies
      below s̄, through any openings. *)
  Lemma close_PV N Θ Γ Δ F i j e2 T c R σ γ s :
    typed W N Θ Γ Δ F (LetU (EClose (Var i)) e2) T c → freevar j e2 → γ j = PE s →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ q, γ i = PE q ∧ R ⊢ q ≺ s‾.
  Proof.
    intros Ht Hfj Hj HW Hs HΔ. apply spo_letu in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ1 & Δ0 & F0 & T0 & σ1 & τ1 & (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & c1 & c2
        & Hls & H1 & Hla & H2) & Hs1 & HΔ1 & _).
    apply spo_close in H1.
    destruct (spo_sem W _ _ _ _ _ _ H1 R σ1 γ HW Hs1 (PΔ_split_l _ _ _ _ _ _ Hls HΔ1))
      as (Θ4 & Γ2 & Δ4 & F2 & T2 & σ2 & τ2 & (S2 & x2 & a2 & m2 & c2' & _ & Hub & Hv2)
        & Hs2 & HΔ2 & HF1 & HF2 & Hag & _).
    pose proof (var_PV _ _ _ _ _ _ _ _ _ _ _ Hv2 HW Hs2 HΔ2) as Hi. simpl in Hi.
    exists (pt_inst σ2 x2). split; [done|].
    destruct (typed_tfacts _ _ _ _ _ _ _ _ _ H2) as [_ [Hfv _]].
    destruct (Hfv j Hfj) as [Tw' Hw'].
    destruct (lage_lookup _ _ _ Hla j Tw' Hw') as (Tw & HTw & _).
    pose proof (PΔ_split_r _ _ _ _ _ _ Hls HΔ1 j Tw HTw) as HPw. rewrite Hj in HPw.
    destruct (hbot Tw) eqn:Hb.
    - exfalso. destruct Hub as [_ Hub].
      apply (Hub RAll). apply HF2. simpl. by rewrite (lenv_bot_lookup _ _ _ HTw Hb).
    - destruct (heads_PV R Tw σ1 _ HPw Hb s‾ ltac:(simpl; set_solver)) as (h & Hh & Hle).
      assert (pt_inst τ2 h ∈ F2.1) as HhF.
      { apply HF1. rewrite sf_unionb_fst'. apply elem_of_union_r, elem_of_union_r.
        by apply (lenv_heads_lookup _ _ _ HTw). }
      destruct Hub as [Hub _]. pose proof (slt_sem W R HW σ2 Γ2 _ _ Hs2 (Hub _ HhF)) as Hlt.
      rewrite Hag in Hlt. eapply w_lt_le; [exact Hlt|exact Hle].
  Qed.

  (** let ⟨c, c′⟩ = new in e, with the pair bound directly: the
      creation is at a field. *)
  Lemma letp_new_step (EM : excluded_middle) Θ Γ Δ F e T c R σ γ :
    typed W (Some tt) Θ Γ Δ F (LetP ENew e) T c →
    wranked R → wmodels R W → hsat R σ Γ → PΔ R σ Δ γ →
    ∃ R' q Θ' Γ' Δ' F' T' c' σ', R ⊑ R' ∧ typed W (Some tt) Θ' Γ' Δ' F' e T' c' ∧ hsat R' σ' Γ' ∧
      PΔ R' σ' Δ' (PE q‾ .: PE q .: γ).
  Proof.
    intros Ht HR HW Hs HΔ. apply spo_letp in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & τ0 & (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T1 & T2 & c1 & c2
        & Hls & H1 & Hla & H2) & Hs0 & HΔ0 & _).
    destruct (new_PV EM _ _ _ _ _ _ _ _ _ H1 I HR HW Hs0 (PΔ_split_l _ _ _ _ _ _ Hls HΔ0))
      as (R1 & q & HR1 & Hv).
    destruct Hv as (a & b & [= <- <-] & Ha & Hb).
    exists R1, q, Θ2', Γ0, (Some T2 :: Some T1 :: Δ2'), F0, T0, c2, σ0.
    split_and!; [done|exact H2|by eapply hsat_mono|].
    apply PΔ_cons; [done|]. apply PΔ_cons; [done|].
    eapply PΔ_lage; [exact Hla|]. eapply PΔ_mono; [exact HR1|]. by eapply PΔ_split_r.
  Qed.

  (** spawn (λ_. (force f) c): f is a box read at T0, and T0 has the
      value of c as a parameter. *)
  Lemma child_step N Θ Γ Δ F f i T c R σ γ :
    typed W N Θ Γ Δ F (ESpawn (Lam (LetU (Var 0) (App (EForce (Var (S f))) (Var (S i)))))) T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → ∀ σ0 T0, γ f = PBox σ0 T0 → PVpar R σ0 T0 (γ i).
  Proof.
    intros Ht HW Hs HΔ σ0 T0 Hf.
    destruct (spawn_lam_step _ _ _ _ _ _ _ _ _ _ _ Ht HW Hs HΔ)
      as (Θ8 & Γ8 & Δ8 & F8 & U8 & c8 & σ8 & Hc8 & Hs8 & HΔ8).
    destruct (letu_split _ _ _ _ _ _ _ _ _ _ _ _ Hc8 HW Hs8 HΔ8)
      as (_ & Γ9 & _ & _ & _ & Θ9 & Δ9 & F9 & T9 & c9 & σ9 & _ & Hap & Hs9 & _ & HΔ9).
    apply spo_app in Hap.
    destruct (spo_sem W _ _ _ _ _ _ Hap R σ9 _ HW Hs9 HΔ9)
      as (Θa & Γa & Δa & Fa & Ta & σa & τa & (Θa1 & Θa2' & Δa1 & Δa2 & Δa2' & Fa1 & Fa2 & uba & lba & ca0
        & Targ & aa1 & ca1 & ca2 & Hlsa & Hlaa & Hfa & Hv) & Hsa & HΔa & _).
    pose proof (var_PV _ _ _ _ _ _ _ _ _ _ _ Hv HW Hsa
      (PΔ_lage _ _ _ _ _ _ Hlaa (PΔ_split_r _ _ _ _ _ _ Hlsa HΔa))) as Hcv. simpl in Hcv.
    destruct (force_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfa HW Hsa (PΔ_split_l _ _ _ _ _ _ Hlsa HΔa) Hcv)
      as (Θb & Γb & Δb & Fb & ub' & cb' & U' & cb'' & σb & Hfv & Hsb & HΔb & Hp).
    pose proof (var_PV _ _ _ _ _ _ _ _ _ _ _ Hfv HW Hsb HΔb) as Hbox. simpl in Hbox.
    rewrite Hf in Hbox. destruct Hbox as (σ' & T' & Heq & Hr).
    apply pbox_inj in Heq as (<- & <-).
    eapply reach_PVpar; [exact Hr|exact Hp].
  Qed.

  (** (force !b) w, where the body b names its self: the box !b is
      typed by E-Rec at a type T1 in a context with a model, and T1 has
      the value of w as a parameter. *)
  Lemma main_force_step N Θ Γ Δ F b j T c R σ γ :
    typed W N Θ Γ Δ F (App (EForce (EBox b)) (Var j)) T c →
    wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → freevar 0 b →
    ∃ Γr Δr Fr T1 c1 σr, typed W N ∅ Γr (Some T1 :: Δr) Fr (EBox (rename S b)) T1 c1 ∧
      hsat R σr Γr ∧ PΔ R σr Δr γ ∧ PVpar R σr T1 (γ j).
  Proof.
    intros Ht HW Hs HΔ Hfree. apply spo_app in Ht.
    destruct (spo_sem W _ _ _ _ _ _ Ht R σ γ HW Hs HΔ)
      as (Θa & Γa & Δa & Fa & Ta & σa & τa & (Θa1 & Θa2' & Δa1 & Δa2 & Δa2' & Fa1 & Fa2 & uba & lba & ca0
        & Targ & aa1 & ca1 & ca2 & Hlsa & Hlaa & Hf & Hv) & Hsa & HΔa & _).
    pose proof (var_PV _ _ _ _ _ _ _ _ _ _ _ Hv HW Hsa
      (PΔ_lage _ _ _ _ _ _ Hlaa (PΔ_split_r _ _ _ _ _ _ Hlsa HΔa))) as Hwv.
    destruct (force_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf HW Hsa (PΔ_split_l _ _ _ _ _ _ Hlsa HΔa) Hwv)
      as (Θb & Γb & Δb & Fb & ub' & cb' & U' & cb'' & σb & Hg & Hsb & HΔb & Hp).
    apply spo_box in Hg.
    destruct (spo_sem_g W _ _ _ _ _ _ _ Hg R σb _ (γ j) HW Hsb HΔb Hp)
      as (Θ0 & Γ0 & Δ0 & F0 & T0 & σ0 & (_ & _ & [(ub & cb & U & _ & Hbody)|(c1 & Hrec)])
        & Hs0 & HΔ0 & Hp0).
    - exfalso. destruct (typed_tfacts _ _ _ _ _ _ _ _ _ Hbody) as [_ [Hfv _]].
      destruct (Hfv 0 Hfree) as [T' HT']. simpl in HT'. discriminate.
    - exists Γ0, Δ0, F0, T0, c1, σ0. split_and!; done.
  Qed.
End values.

(** ** Descent

    A property of points in ranked worlds that reappears at a lower
    point of an extension holds nowhere. A ranked point keeps its rank
    in every extension ([wext_rank]), so the rank falls. A point that
    is not ranked lies above the next one by program order, so its
    offset falls, until the next point is ranked. *)
Lemma descent (P : world → point → Prop) :
  (∀ R t, P R t → wranked R ∧ ∃ R' t', R ⊑ R' ∧ P R' t' ∧ R' ⊢ t' ≺ t) → ∀ R t, ¬ P R t.
Proof.
  intros Hs.
  assert (∀ α R t, w_rank R t = α → rin R t → ¬ P R t) as Hr.
  { intros α. induction α as [α IH] using oind. intros R t <- Hin HP.
    destruct (Hs R t HP) as (HR & R' & t' & HRR & HP' & Hlt).
    pose proof (wext_rank R R' t HRR HR Hin) as Er.
    assert (rin R' t) as Hin' by (by eapply rin_mono).
    assert (wranked R') as HR' by (by apply (wext_ranked R R')).
    destruct Hlt as [Hpo|(Ht' & _ & Hord)].
    - assert (rin R' t') as Ht' by (by apply (rin_po R' t' t Hpo)).
      refine (IH (w_rank R' t') _ R' t' eq_refl Ht' HP'). rewrite <-Er. by apply rank_po.
    - refine (IH (w_rank R' t') _ R' t' eq_refl Ht' HP'). rewrite <-Er. by apply w_ord_rank. }
  assert (∀ k R t, pt_off t = k → ¬ rin R t → ¬ P R t) as Hu.
  { intros k. induction k as [k IH] using lt_wf_ind. intros R t <- Hn HP.
    destruct (Hs R t HP) as (HR & R' & t' & HRR & HP' & Hlt).
    destruct (decide (rin R' t')) as [Ht'|Ht']; [exact (Hr _ R' t' eq_refl Ht' HP')|].
    destruct Hlt as [Hpo|(Hin' & _ & _)]; [|done].
    destruct (po_root t' t Hpo) as [_ Ho].
    exact (IH (pt_off t') Ho R' t' eq_refl Ht' HP'). }
  intros R t HP. destruct (decide (rin R t)) as [Hin|Hn];
    [exact (Hr _ R t eq_refl Hin HP)|exact (Hu _ R t eq_refl Hn HP)].
Qed.

(** ** Proposition 7

    A box □∀ιs. H. U has its body typed under Γb = [hc_open m H Γ0]. A
    branch of the body reaches the context Γc, and the points of Γb
    stand in Γc for their instances by τ. Every ranked model of W and
    Γb extends to a model of Γc that agrees with it through τ: this is
    the soundness of the creations of the branch, whatever their
    premise. In Γc the branch forces the box at xs′ with H at xs′
    ([hold_at]) and f(xs′) ≺ f(ιs) for a point f of Γb, where f(xs′)
    reads the box variables at xs′. Then W, Γ0 and H have no common
    ranked model. The model with the least rank at f(xs) has no model
    below it, which [descent] states without excluded middle. *)
Section prop7.
  Context (W : sworld).

  Theorem prop7 Γ0 m H Γc (τ : nat → point) xs' f :
    (∀ R σ, wranked R → wmodels R W → hsat R σ (hc_open m H Γ0) →
       ∃ R' σ', R ⊑ R' ∧ hsat R' σ' Γc ∧ ∀ a, pt_inst σ' (τ a) = σ a) →
    length xs' = m →
    hold_at W Γc (bcs_inst (λ a, τ (a + m)) H) xs' →
    slt W Γc (pt_inst (λ a, if decide (a < m) then plist xs' a else τ a) f) (pt_inst τ f) →
    ∀ R σ0 xs, wranked R → wmodels R W → hsat R σ0 Γ0 → length xs = m →
      wholds R (bcs_inst σ0 H) xs → False.
  Proof.
    intros Hext Hl' HC Hd R σ0 xs HR HW Hs Hl Hw.
    set (P := λ R t, ∃ σ0 xs, wranked R ∧ wmodels R W ∧ hsat R σ0 Γ0 ∧ length xs = m ∧
                wholds R (bcs_inst σ0 H) xs ∧ t = pt_inst (pclose xs m σ0) f).
    refine (descent P _ R (pt_inst (pclose xs m σ0) f) _); [|by exists σ0, xs].
    intros R1 t (σ1 & xs1 & HR1 & HW1 & Hs1 & Hl1 & Hw1 & ->). split; [done|].
    destruct (Hext R1 (pclose xs1 m σ1) HR1 HW1 (hsat_open _ _ _ _ _ _ Hl1 Hs1 Hw1))
      as (R2 & σ2 & HR12 & Hs2 & Hag).
    assert (wmodels R2 W) as HW2 by (by eapply wmodels_mono).
    exists R2, (pt_inst (pclose (pt_inst σ2 <$> xs') m σ1) f). split_and!; [done| |].
    - exists σ1, (pt_inst σ2 <$> xs'). split_and!; [by apply (wext_ranked R1 R2)|done|by eapply hsat_mono
        |by rewrite length_fmap| |done].
      pose proof (hold_sem W R2 HW2 _ _ _ _ Hs2 HC) as Hw2.
      rewrite bcs_inst_comp in Hw2. erewrite bcs_inst_ext; [exact Hw2|].
      intros a. unfold compose. rewrite Hag. symmetry. by apply pclose_add.
    - pose proof (slt_sem W R2 HW2 σ2 Γc _ _ Hs2 Hd) as Hlt.
      assert (pt_inst σ2 (pt_inst τ f) = pt_inst (pclose xs1 m σ1) f) as E1.
      { rewrite pt_inst_comp. apply pt_inst_ext. intros a. exact (Hag a). }
      assert (pt_inst σ2 (pt_inst (λ a, if decide (a < m) then plist xs' a else τ a) f) =
              pt_inst (pclose (pt_inst σ2 <$> xs') m σ1) f) as E2.
      { rewrite pt_inst_comp. apply pt_inst_ext. intros a. unfold compose.
        destruct (decide (a < m)) as [Ha|Ha].
        - rewrite (pclose_lt _ m σ1 a Ha) by (by rewrite length_fmap). apply plist_fmap_lt. lia.
        - rewrite Hag, !pclose_ge by (try lia; try done; by rewrite length_fmap). done. }
      by rewrite E1, E2 in Hlt.
  Qed.

  (** The branch creates at a fresh base under (gen-new). E-Open adds
      the constraint C of the creation, and every model extends by
      [gen_new_ext]. *)
  Corollary prop7_new (EM : excluded_middle) Γ0 m H C xs' f :
    gen_new W (hc_open m H Γ0) C → length xs' = m →
    hold_at W (hc_open 1 C (hc_open m H Γ0)) (bcs_inst (λ a, pvar (a + m + 1)) H) xs' →
    slt W (hc_open 1 C (hc_open m H Γ0))
      (pt_inst (λ a, if decide (a < m) then plist xs' a else pvar (a + 1)) f) (pt_inst (pshift 1) f) →
    ∀ R σ0 xs, wranked R → wmodels R W → hsat R σ0 Γ0 → length xs = m →
      wholds R (bcs_inst σ0 H) xs → False.
  Proof.
    intros HG. apply (prop7 Γ0 m H _ (pshift 1)).
    intros R σ HR HW Hs.
    destruct (gen_new_ext EM R _ HR (gen_new_sem_of W R _ σ C HW Hs HG)) as (π & R' & HRR & Hw).
    exists R', (pclose [π] 1 σ). split_and!; [done| |].
    - apply hsat_open; [done|by eapply hsat_mono|done].
    - intros a. by apply pclose_shift.
  Qed.

  (** The branch creates at a field: the context stays. *)
  Corollary prop7_fld Γ0 m H xs' f :
    length xs' = m →
    hold_at W (hc_open m H Γ0) (bcs_inst (λ a, pvar (a + m)) H) xs' →
    slt W (hc_open m H Γ0) (pt_inst (λ a, if decide (a < m) then plist xs' a else pvar a) f) f →
    ∀ R σ0 xs, wranked R → wmodels R W → hsat R σ0 Γ0 → length xs = m →
      wholds R (bcs_inst σ0 H) xs → False.
  Proof.
    intros Hl HC Hd. apply (prop7 Γ0 m H (hc_open m H Γ0) pvar xs' f); [|done|done|by rewrite pt_inst_pvar].
    intros R σ HR HW Hs. exists R, σ. split_and!; [apply wext_refl|done|]. intros a. by rewrite pt_inst_pvar_at.
  Qed.
End prop7.

(** ** rx-chain

      grow = !(f = λw. let ⟨c, c′⟩ = new in
                       let ⟨d, d′⟩ = new in let ∗ = spawn (λ_. recvclose d′) in
                       let ∗ = close (send ⟨∗, d⟩) in
                       let ∗ = spawn (λ_. (force f) c′) in
                       let ∗ = close c in close w)
      main = let ⟨w, w′⟩ = new in let ∗ = spawn (λ_. close w′) in (force grow) w

    Each new is plain, so a derivation may create at a fresh base or at
    a field. *)

Definition rc_body : expr :=
  let_new (let_new
    (LetU (ESpawn (Lam (LetU (Var 0) (LetP (ERecv (Var 1)) (LetU (Var 1) (EClose (Var 0)))))))
    (LetU (EClose (ESend (Pair EUnit (Var 1))))
    (LetU (ESpawn (Lam (LetU (Var 0) (App (EForce (Var 8)) (Var 4)))))
    (LetU (EClose (Var 4)) (EClose (Var 6))))))).

Definition rc_grow : expr := EBox (Lam rc_body).

Definition rc_main : expr :=
  let_new (LetU (ESpawn (Lam (LetU (Var 0) (EClose (Var 1))))) (App (EForce rc_grow) (Var 1))).

(** ** A box called at a model

    A box typed under Γb0 with the constraint C and the parameter of U
    can be called at R when R models W and Γb0, C holds at an instance
    xs, and the parameter at xs holds an end at s ([box_P]). If every
    such call leads to a call at an extension whose end has its dual
    below s̄, no call exists ([box_P_never]). *)
Definition box_P (W : sworld) (Γb0 : hctx) (m : nat) (C : bcs) (U : ty) (R : world) (s : point) : Prop :=
  ∃ σ0 xs, wranked R ∧ wmodels R W ∧ hsat R σ0 Γb0 ∧ length xs = m ∧
    wholds R (bcs_inst σ0 C) xs ∧ PVpar R (pclose xs m σ0) U (PE s).

Lemma box_P_never W Γb0 m C U :
  (∀ R s, box_P W Γb0 m C U R s → ∃ R' s', R ⊑ R' ∧ box_P W Γb0 m C U R' s' ∧ R' ⊢ s'‾ ≺ s‾) →
  ∀ R s, ¬ box_P W Γb0 m C U R s.
Proof.
  intros Hstep R s HP. refine (descent (λ R t, box_P W Γb0 m C U R t‾) _ R s‾ _); [|by rewrite pt_dual_dual].
  intros R1 t HP1. split; [by destruct HP1 as (? & ? & ? & _)|].
  destruct (Hstep R1 t‾ HP1) as (R2 & s2 & H12 & HP2 & Hlt).
  exists R2, s2‾. rewrite !pt_dual_dual in Hlt |- *. split_and!; done.
Qed.

(** A body λw. b read at a model of its context with the parameter at
    s gives b typed at a model of a context that holds s at w. *)
Lemma body_enter W N Θ Γ Δ F b U c R σ γ s :
  typed W N Θ Γ Δ F (Lam b) U c → wmodels R W → hsat R σ Γ → PΔ R σ Δ γ → PVpar R σ U (PE s) →
  ∃ Θ' Γ' Δ' F' T' c' σ', typed W N Θ' Γ' Δ' F' b T' c' ∧ hsat R σ' Γ' ∧ PΔ R σ' Δ' (PE s .: γ).
Proof.
  intros Hb HW Hs HΔ Hp. apply spo_abs in Hb.
  destruct (spo_sem_g W _ _ _ _ _ _ _ Hb R σ γ (PE s) HW Hs HΔ Hp)
    as (Θ1 & Γ1 & Δ1 & F1 & T1 & σ1 & (Θh & Δh & Tw & U1 & ub1 & lb1 & c1 & a1 & Hla & -> & He)
      & Hs1 & HΔ1 & Hw1). simpl in Hw1.
  do 7 eexists. split_and!; [exact He|exact Hs1|]. apply PΔ_cons; [done|by eapply PΔ_lage].
Qed.

(** The body of a box called at a model is typed at a model of its
    context, with the parameter at s and the box variable at the value
    of the box. *)
Lemma box_enter W N Γb0 Δ0 m k C ub cb U b R σ0 xs s : lenv_unl Δ0 →
  (∀ ss, length ss = k → sinsts N ss →
     typed W N ∅ (hc_open m C Γb0) (lenv_pinst (pshift m) (Some (tbox m k C ub cb U) :: Δ0))
       (∅, Some (rest_of ub)) (Lam b) (sinst_ty (slist ss) U) cb) →
  wmodels R W → hsat R σ0 Γb0 → length xs = m → wholds R (bcs_inst σ0 C) xs →
  PVpar R (pclose xs m σ0) U (PE s) →
  ∃ Θ' Γ' Δ' F' T' c' σ', typed W N Θ' Γ' Δ' F' b T' c' ∧ hsat R σ' Γ' ∧
    PΔ R σ' Δ' (PE s .: bden σ0 (tbox m k C ub cb U) .: lden σ0 Δ0).
Proof.
  intros Hunl Hbody HW Hs Hl Hw Hp.
  pose proof (Hbody (repeat SEnd k) (repeat_length _ _) (sinsts_repeat_end _ _)) as Hb.
  assert (hsat R (pclose xs m σ0) (hc_open m C Γb0)) as Hsb by (by apply hsat_open).
  assert (PΔ R (pclose xs m σ0) (lenv_pinst (pshift m) (Some (tbox m k C ub cb U) :: Δ0))
    (bden σ0 (tbox m k C ub cb U) .: lden σ0 Δ0)) as HΔb.
  { apply PΔ_pinst. apply (PΔ_ext R σ0); [intros a; symmetry; apply (pclose_shift xs m σ0 Hl)|].
    apply PΔ_cons; [apply PV_bden; simpl; done|]. by apply PΔ_lden. }
  assert (PVpar R (pclose xs m σ0) (sinst_ty (slist (repeat SEnd k)) U) (PE s)) as Hpar.
  { apply (PVpar_erase R _ U _ _ (erase_sinst _ _)). exact Hp. }
  exact (body_enter W N _ _ _ _ _ _ _ R _ _ s Hb HW Hsb HΔb Hpar).
Qed.

(** A closed term has only unlimited entries in its context. *)
Lemma closed_unl W N Θ Γ Δ F e T c : (∀ x, ¬ freevar x e) → typed W N Θ Γ Δ F e T c → lenv_unl Δ.
Proof.
  intros Hcl Ht. destruct (typed_tfacts _ _ _ _ _ _ _ _ _ Ht) as [_ [_ Hfv]].
  intros o Ho. apply list_elem_of_lookup in Ho as [j Hj].
  destruct o as [U|]; [|by left]. right. exists U. split; [done|].
  destruct (decide (unlimited U)) as [?|Hu]; [done|]. exfalso. exact (Hcl j (Hfv j U Hj Hu)).
Qed.

(** ** One round of a body

    [round_ok W b] states that one round of the body λw. b gives a call
    of its self at a lower end. The body reads w at s. Under a renaming
    r its self is the variable r 0, which holds a box read at T0. The
    round extends the world, closes an end at q below
    s̄, and passes the end at q̄ to its self, so T0 has q̄ as a
    parameter. A box at the old shape gives the round at the identity
    ([box_step_old]), a box by E-Rec at the renaming that [box_walk]
    finds ([box_step_rec]). *)
Definition round_ok (W : sworld) (b : expr) : Prop :=
  ∀ r Θ Γ Δ F T c R σ γ s σ0 T0,
    typed W (Some tt) Θ Γ Δ F (rename (upren r) b) T c →
    wranked R → wmodels R W → hsat R σ Γ → PΔ R σ Δ (PE s .: γ) → γ (r 0) = PBox σ0 T0 →
    ∃ R' q, R ⊑ R' ∧ PVpar R' σ0 T0 (PE q‾) ∧ R' ⊢ q ≺ s‾.

Lemma box_step_old W b (Hr : round_ok W b) Γb0 Δ0 m k C ub cb U :
  lenv_unl Δ0 →
  (∀ ss, length ss = k → sinsts (Some tt) ss →
     typed W (Some tt) ∅ (hc_open m C Γb0) (lenv_pinst (pshift m) (Some (tbox m k C ub cb U) :: Δ0))
       (∅, Some (rest_of ub)) (Lam b) (sinst_ty (slist ss) U) cb) →
  ∀ R s, box_P W Γb0 m C U R s → ∃ R' s', R ⊑ R' ∧ box_P W Γb0 m C U R' s' ∧ R' ⊢ s'‾ ≺ s‾.
Proof.
  intros Hunl Hbody R s (σ0 & xs & HR & HW & Hs & Hl & Hw & Hp).
  destruct (box_enter W (Some tt) Γb0 Δ0 m k C ub cb U b R σ0 xs s Hunl Hbody HW Hs Hl Hw Hp)
    as (Θ1 & Γ1 & Δ1 & F1 & T1 & c1 & σ1 & He & Hs1 & HΔ1).
  assert (rename (upren id) b = b) as Eb.
  { transitivity (rename id b); [apply rename_ext; by intros [|x]|apply rename_id]. }
  rewrite <-Eb in He.
  destruct (Hr id _ _ _ _ _ _ R σ1 _ s σ0 (tbox m k C ub cb U) He HR HW Hs1 HΔ1 eq_refl)
    as (R' & q & HRR & Hc & Hqs).
  destruct Hc as (xs' & Hl' & Hw' & Hp').
  exists R', q‾. split_and!; [done| |by rewrite pt_dual_dual].
  exists σ0, xs'. split_and!; [by apply (wext_ranked R R' HRR)|by eapply wmodels_mono|by eapply hsat_mono
    |done|exact (proj1 (wholds_pclose_bind R' xs' m σ0 C Hl') Hw')|exact Hp'].
Qed.

(** A box typed by E-Rec at T1 under Γr and Δr can be called at R when
    R models W, Γr and Δr, and T1 has an end at s as a parameter. *)
Definition box_Pr (W : sworld) (Γr : hctx) (Δr : lenv) (T1 : ty) (R : world) (s : point) : Prop :=
  ∃ σr γr, wranked R ∧ wmodels R W ∧ hsat R σr Γr ∧ PΔ R σr Δr γr ∧ PVpar R σr T1 (PE s).

Lemma box_Pr_never W Γr Δr T1 :
  (∀ R s, box_Pr W Γr Δr T1 R s → ∃ R' s', R ⊑ R' ∧ box_Pr W Γr Δr T1 R' s' ∧ R' ⊢ s'‾ ≺ s‾) →
  ∀ R s, ¬ box_Pr W Γr Δr T1 R s.
Proof.
  intros Hstep R s HP. refine (descent (λ R t, box_Pr W Γr Δr T1 R t‾) _ R s‾ _); [|by rewrite pt_dual_dual].
  intros R1 t HP1. split; [by destruct HP1 as (? & ? & ? & _)|].
  destruct (Hstep R1 t‾ HP1) as (R2 & s2 & H12 & HP2 & Hlt).
  exists R2, s2‾. rewrite !pt_dual_dual in Hlt |- *. split_and!; done.
Qed.

(** The self of E-Rec holds the box read at T1, so a round of the body
    calls T1 again. *)
Lemma box_step_rec W b (Hr : round_ok W b) Γr Δr Fr T1 c1 :
  typed W (Some tt) ∅ Γr (Some T1 :: Δr) Fr (EBox (rename S (Lam b))) T1 c1 →
  ∀ R s, box_Pr W Γr Δr T1 R s → ∃ R' s', R ⊑ R' ∧ box_Pr W Γr Δr T1 R' s' ∧ R' ⊢ s'‾ ≺ s‾.
Proof.
  intros Hrec R s (σr & γr & HR & HW & Hs & HΔ & Hp).
  assert (unlimited T1) as Hu.
  { destruct (typed_box_unl _ _ _ _ _ _ _ _ _ Hrec (Some T1) (list_elem_of_here _ _))
      as [?|(U0 & [= <-] & HU0)]; done. }
  destruct (box_walk W _ _ _ _ _ _ _ _ Hrec R σr (PBox σr T1 .: γr) (PE s) HW Hs
    (PΔ_cons _ _ _ _ _ _ (PV_bden R σr T1 Hu) HΔ) Hp)
    as (Γ' & Δb & ub & cb & U & σ' & γb & n & Hb & Hs' & HΔ' & Hp' & Hγ).
  rewrite rename_rename in Hb. cbn [rename] in Hb.
  destruct (body_enter W _ _ _ _ _ _ _ _ R σ' γb s Hb HW Hs' HΔ' Hp')
    as (Θ1 & Γ1 & Δ1 & F1 & T2 & c2 & σ1 & He & Hs1 & HΔ1).
  destruct (Hr (λ x, n + S x) _ _ _ _ _ _ R σ1 γb s σr T1 He HR HW Hs1 HΔ1 (Hγ 0))
    as (R' & q & HRR & Hc & Hqs).
  exists R', q‾. split_and!; [done| |by rewrite pt_dual_dual].
  exists σr, γr. split_and!; [by apply (wext_ranked R R' HRR)|by eapply wmodels_mono|by eapply hsat_mono
    |by eapply PΔ_mono|exact Hc].
Qed.

(** One round of grow. The body creates c at q and closes c while it
    holds w, which asks q ≺ s̄ ([close_PV]). Its child calls the box with
    c′ at q̄ ([child_step]). *)
Lemma rc_round W (EM : excluded_middle) : round_ok W rc_body.
Proof.
  intros r Θ Γ Δ F T c R σ γ s σ0 T0 He HR HW Hs1 HΔ1 Hf.
  unfold rc_body, let_new, ELet in He. simpl in He.
  destruct (letnew_step W EM _ _ _ _ _ _ _ _ _ _ He HR HW Hs1 HΔ1)
    as (R1 & q & Θ2 & Γ2 & Δ2 & F2 & T2 & c2 & σ2 & HR1 & He2 & Hs2 & HΔ2).
  assert (wranked R1) as HR1' by (by apply (wext_ranked R R1)).
  assert (wmodels R1 W) as HW1 by (by eapply wmodels_mono).
  destruct (letnew_step W EM _ _ _ _ _ _ _ _ _ _ He2 HR1' HW1 Hs2 HΔ2)
    as (R2 & q2 & Θ3 & Γ3 & Δ3 & F3 & T3 & c3 & σ3 & HR2 & He3 & Hs3 & HΔ3).
  assert (wmodels R2 W) as HW2 by (by eapply wmodels_mono).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He3 HW2 Hs3 HΔ3)
    as (_ & Γ4 & _ & _ & _ & Θ4 & Δ4 & F4 & T4 & c4 & σ4 & _ & He4 & Hs4 & _ & HΔ4).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He4 HW2 Hs4 HΔ4)
    as (_ & Γ5 & _ & _ & _ & Θ5 & Δ5 & F5 & T5 & c5 & σ5 & _ & He5 & Hs5 & _ & HΔ5).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He5 HW2 Hs5 HΔ5)
    as (Θ6 & Γ6 & Δ6 & F6 & c6 & Θ7 & Δ7 & F7 & T7 & c7 & σ6 & Hch & Hrd & Hs6 & HΔ6 & HΔ7).
  destruct (close_PV W _ _ _ _ _ 5 8 _ _ _ _ _ _ s Hrd ltac:(simpl; done) eq_refl HW2 Hs6 HΔ7)
    as (q' & Eq & Hqs). simpl in Eq. injection Eq as <-.
  pose proof (child_step W _ _ _ _ _ _ _ _ _ _ _ _ Hch HW2 Hs6 HΔ6 σ0 T0) as Hc.
  exists R2, q. split_and!; [by eapply wext_trans|exact (Hc Hf)|exact Hqs].
Qed.

Section rc.
  Context (W : sworld) (EM : excluded_middle).
  Context (Γb0 : hctx) (Δ0 : lenv) (m k : nat) (C : bcs) (ub : option point) (cb : fuel) (U : ty).
  Context (Hunl : lenv_unl Δ0).
  Context (Hbody : ∀ ss, length ss = k → sinsts (Some tt) ss →
    typed W (Some tt) ∅ (hc_open m C Γb0) (lenv_pinst (pshift m) (Some (tbox m k C ub cb U) :: Δ0))
      (∅, Some (rest_of ub)) (Lam rc_body) (sinst_ty (slist ss) U) cb).

  Lemma rc_step R s : box_P W Γb0 m C U R s →
    ∃ R' s', R ⊑ R' ∧ box_P W Γb0 m C U R' s' ∧ R' ⊢ s'‾ ≺ s‾.
  Proof. exact (box_step_old W rc_body (rc_round W EM) Γb0 Δ0 m k C ub cb U Hunl Hbody R s). Qed.

  (** The box can be called nowhere. *)
  Theorem rc_grow_no_model R s : ¬ box_P W Γb0 m C U R s.
  Proof. apply box_P_never, rc_step. Qed.
End rc.

Lemma rc_main_closed x : ¬ freevar x rc_main.
Proof. unfold rc_main, rc_grow, rc_body, let_new, ELet. simpl. lia. Qed.

(** rx-chain has no typing at any finite N, in any context that has a
    ranked model. Its main forces the box at the end w of a creation.
    The box is E-Rec at a type T1 that has w as a parameter, which
    gives [box_Pr] at the point of w, and [rc_round] refutes it. *)
Theorem rx_chain_rejected (EM : excluded_middle) W Θ Γ Δ F T c :
  (∃ R σ, wranked R ∧ wmodels R W ∧ hsat R σ Γ) →
  ¬ typed W (Some tt) Θ Γ Δ F rc_main T c.
Proof.
  intros (R & σ & HR & HW & Hs) Ht.
  pose proof (closed_unl _ _ _ _ _ _ _ _ _ rc_main_closed Ht) as Hunl.
  unfold rc_main, let_new, ELet in Ht. simpl in Ht.
  destruct (letnew_step W EM _ _ _ _ _ _ _ _ _ _ Ht HR HW Hs (PΔ_lden R σ Δ Hunl))
    as (R1 & q & Θ1 & Γ1 & Δ1 & F1 & T1 & c1 & σ1 & HR1 & He1 & Hs1 & HΔ1).
  assert (wranked R1) as HR1' by (by apply (wext_ranked R R1)).
  assert (wmodels R1 W) as HW1 by (by eapply wmodels_mono).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He1 HW1 Hs1 HΔ1)
    as (_ & Γ2 & _ & _ & _ & Θ2 & Δ2 & F2 & T2 & c2 & σ2 & _ & Hap & Hs2 & _ & HΔ2).
  destruct (main_force_step W _ _ _ _ _ _ _ _ _ _ _ _ Hap HW1 Hs2 HΔ2 ltac:(simpl; lia))
    as (Γr & Δr & Fr & T1' & c1' & σr & Hrec & Hsr & HΔr & Hp).
  apply (box_Pr_never W Γr Δr T1' (box_step_rec W rc_body (rc_round W EM) Γr Δr Fr T1' c1' Hrec) R1 q).
  exists σr. eexists. split_and!; [exact HR1'|exact HW1|exact Hsr|exact HΔr|exact Hp].
Qed.

(** The process of the one thread of rx-chain is not in the lock-free
    judgment. *)
Corollary rx_chain_proc_rejected (EM : excluded_middle) η W Σ C0 T :
  ¬ ptyped (Some tt) η W Σ (C0, {[+ rc_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & Ht & Hwk).
  destruct (wmodels_exists W Hwk) as (R & HR & HW).
  refine (rx_chain_rejected EM W _ _ _ _ _ _ _ Ht).
  exists R, pvar. split_and!; [done|done|apply hsat_empty].
Qed.

(** ** Recursive fork-join

    The worker of examples/ForkJoin.v creates its two child channels at
    fields, spawns itself on their dual ends and closes c₁, c₂ and w.
    The close of c₁ asks the point q of c₁ below s̄, and the first child
    calls the box with the end at q̄. So the same descent rejects the
    program at every finite N, whereas [fjr_dftyped] types it at
    N = ∞. *)
Lemma fj_round W (EM : excluded_middle) : round_ok W wkr_body.
Proof.
  intros r Θ Γ Δ F T c R σ γ s σ0 T0 He HR HW Hs1 HΔ1 Hf.
  unfold wkr_body in He. simpl in He.
  destruct (letp_new_step W EM _ _ _ _ _ _ _ _ _ _ He HR HW Hs1 HΔ1)
    as (R1 & q & Θ2 & Γ2 & Δ2 & F2 & T2 & c2 & σ2 & HR1 & He2 & Hs2 & HΔ2).
  assert (wranked R1) as HR1' by (by apply (wext_ranked R R1)).
  assert (wmodels R1 W) as HW1 by (by eapply wmodels_mono).
  destruct (letp_new_step W EM _ _ _ _ _ _ _ _ _ _ He2 HR1' HW1 Hs2 HΔ2)
    as (R2 & q2 & Θ3 & Γ3 & Δ3 & F3 & T3 & c3 & σ3 & HR2 & He3 & Hs3 & HΔ3).
  assert (wmodels R2 W) as HW2 by (by eapply wmodels_mono).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He3 HW2 Hs3 HΔ3)
    as (Θ4 & Γ4 & Δ4 & F4 & c4 & Θ5 & Δ5 & F5 & T5 & c5 & σ4 & Hch & He4 & Hs4 & HΔ4 & HΔ5).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He4 HW2 Hs4 HΔ5)
    as (_ & Γ6 & _ & _ & _ & Θ6 & Δ6 & F6 & T6 & c6 & σ6 & _ & Hrd & Hs6 & _ & HΔ6).
  destruct (close_PV W _ _ _ _ _ 3 4 _ _ _ _ _ _ s Hrd ltac:(simpl; auto) eq_refl HW2 Hs6 HΔ6)
    as (q' & Eq & Hqs). simpl in Eq. injection Eq as <-.
  pose proof (child_step W _ _ _ _ _ _ _ _ _ _ _ _ Hch HW2 Hs4 HΔ4 σ0 T0) as Hc.
  exists R2, q. split_and!; [by eapply wext_trans|exact (Hc Hf)|exact Hqs].
Qed.

Section fj.
  Context (W : sworld) (EM : excluded_middle).
  Context (Γb0 : hctx) (Δ0 : lenv) (m k : nat) (C : bcs) (ub : option point) (cb : fuel) (U : ty).
  Context (Hunl : lenv_unl Δ0).
  Context (Hbody : ∀ ss, length ss = k → sinsts (Some tt) ss →
    typed W (Some tt) ∅ (hc_open m C Γb0) (lenv_pinst (pshift m) (Some (tbox m k C ub cb U) :: Δ0))
      (∅, Some (rest_of ub)) (Lam wkr_body) (sinst_ty (slist ss) U) cb).

  Lemma fj_step R s : box_P W Γb0 m C U R s →
    ∃ R' s', R ⊑ R' ∧ box_P W Γb0 m C U R' s' ∧ R' ⊢ s'‾ ≺ s‾.
  Proof. exact (box_step_old W wkr_body (fj_round W EM) Γb0 Δ0 m k C ub cb U Hunl Hbody R s). Qed.

  Theorem wkr_no_model R s : ¬ box_P W Γb0 m C U R s.
  Proof. apply box_P_never, fj_step. Qed.
End fj.

Lemma fjr_main_closed x : ¬ freevar x fjr_main.
Proof. unfold fjr_main, wkr, wkr_body, let_new, ELet. simpl. lia. Qed.

(** The recursive fork-join worker has no typing at any finite N, in
    any context that has a ranked model. *)
Theorem fjr_lf_rejected (EM : excluded_middle) W Θ Γ Δ F T c :
  (∃ R σ, wranked R ∧ wmodels R W ∧ hsat R σ Γ) →
  ¬ typed W (Some tt) Θ Γ Δ F fjr_main T c.
Proof.
  intros (R & σ & HR & HW & Hs) Ht.
  pose proof (closed_unl _ _ _ _ _ _ _ _ _ fjr_main_closed Ht) as Hunl.
  unfold fjr_main, let_new, ELet in Ht. simpl in Ht.
  destruct (letnew_step W EM _ _ _ _ _ _ _ _ _ _ Ht HR HW Hs (PΔ_lden R σ Δ Hunl))
    as (R1 & q & Θ1 & Γ1 & Δ1 & F1 & T1 & c1 & σ1 & HR1 & He1 & Hs1 & HΔ1).
  assert (wmodels R1 W) as HW1 by (by eapply wmodels_mono).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ He1 HW1 Hs1 HΔ1)
    as (Θ2 & Γ2 & Δ2 & F2 & c2 & _ & _ & _ & _ & _ & σ2 & Hch & _ & Hs2 & HΔ2 & _).
  destruct (spawn_lam_step W _ _ _ _ _ _ _ _ _ _ _ Hch HW1 Hs2 HΔ2)
    as (Θ3 & Γ3 & Δ3 & F3 & U3 & c3 & σ3 & Hc3 & Hs3 & HΔ3).
  destruct (letu_split W _ _ _ _ _ _ _ _ _ _ _ _ Hc3 HW1 Hs3 HΔ3)
    as (_ & Γ4 & _ & _ & _ & Θ4 & Δ4 & F4 & T4 & c4 & σ4 & _ & Hap & Hs4 & _ & HΔ4).
  destruct (main_force_step W _ _ _ _ _ _ _ _ _ _ _ _ Hap HW1 Hs4 HΔ4 ltac:(simpl; lia))
    as (Γr & Δr & Fr & T1' & c1' & σr & Hrec & Hsr & HΔr & Hp).
  apply (box_Pr_never W Γr Δr T1' (box_step_rec W wkr_body (fj_round W EM) Γr Δr Fr T1' c1' Hrec) R1 q‾).
  exists σr. eexists. split_and!; [by apply (wext_ranked R R1)|exact HW1|exact Hsr|exact HΔr|exact Hp].
Qed.

Corollary fjr_lf_proc_rejected (EM : excluded_middle) η W Σ C0 T :
  ¬ ptyped (Some tt) η W Σ (C0, {[+ fjr_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & Ht & Hwk).
  destruct (wmodels_exists W Hwk) as (R & HR & HW).
  refine (fjr_lf_rejected EM W _ _ _ _ _ _ _ Ht).
  exists R, pvar. split_and!; [done|done|apply hsat_empty].
Qed.
