(** * The semantic rules, for every cost table (stage S5)

    The semantic judgment with marks L, [sem_later κ W Θ Δ L F t T],
    reads a grounding that holds a marked variable of Δ only below the
    current level ([GrelL]): at level n a marked value is in V at every
    level olt j n, with no ends. Marks are the selves of boxes. At L = ∅
    it is [sem_typed_at] ([sem_later_empty]).

    Every typing rule holds with marks ([later_*]), for every cost
    table, stated at the set form with the facts of the rule read in W.
    The fundamental theorems (static/Fundamental.v) reach these forms
    by instantiating the point variables of Γ and the rest of the future.

    - A rule that splits its context binds the first premise in a frame
      that holds the other part ([later_bind]). The hole runs with the
      heads of that part in its future ([GrelL_heads], [Erel_cover]).
    - E-Abs and E-Box build values. A typing derivation gives an entry
      for every free variable ([tfacts]). The ends a value mentions are
      not read (clean scope).
    - A marked variable is not a term of the judgment ([later_var] asks
      the mark off).
    - E-Box reads its body below the level, where every marked value is
      in V ([later_box]). E-Rec marks the self of its premise
      ([later_rec]). The self is in V below every level by induction on
      the level (2026-12-13, split-box).
    - A hole that acts before it returns clears the marks of its frame
      ([later_bind_acts]). The frame then meets the value strictly below
      n ([Erel_bind_acts], compat/BindActs.v), where every marked value
      is in V ([GrelL_clear]). It needs send, select and close to cost
      one or more, true of κ_L and of κ_DF.
    - O-Spawn reads its thunk as a value at ∗ ⊸^⊤_⊥ ∗, whose body runs
      at the empty future, so spawn (λe) needs no rule of its own
      (entry 12). *)

From GV Require Export compat.SemTyped compat.Redex compat.EFacts static.Exact compat.BindActs.

(** ** Environments *)

Lemma senv_heads_erase Θ : senv_heads (tenv_erase Θ) = tenv_heads Θ.
Proof.
  apply set_eq. intros y. rewrite elem_of_senv_heads, elem_of_tenv_heads. unfold tenv_erase.
  setoid_rewrite lookup_fmap. split.
  - intros (o & S & x & Ho & ->). destruct (Θ !! o) as [e|] eqn:E; simplify_eq/=. eauto.
  - intros (o & e & Ho & ->). exists o, (te_sty e), (te_pt e). by rewrite Ho.
Qed.

Lemma dom_tenv_erase Θ : dom (tenv_erase Θ) = dom Θ.
Proof. unfold tenv_erase. apply dom_fmap_L. Qed.

Lemma tenv_erase_empty : tenv_erase ∅ = ∅.
Proof. apply fmap_empty. Qed.

Lemma tenv_erase_singleton o S x a mt : tenv_erase {[o := TE S x a mt]} = {[o := (S, x)]}.
Proof. unfold tenv_erase. by rewrite map_fmap_singleton. Qed.

Lemma senv_heads_union Θ1 Θ2 y :
  y ∈ senv_heads (Θ1 ∪ Θ2) → y ∈ senv_heads Θ1 ∨ y ∈ senv_heads Θ2.
Proof.
  rewrite !elem_of_senv_heads. intros (o & S & x & Ho & ->).
  apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]]; [left|right]; eauto.
Qed.

Lemma senv_heads_empty_iff Θ : senv_heads Θ = ∅ ↔ Θ = ∅.
Proof.
  split; [|intros ->; apply senv_heads_empty].
  intros H. apply map_empty. intros o. destruct (Θ !! o) as [[S x]|] eqn:E; [|done].
  exfalso. assert (x‾ ∈ senv_heads Θ) as Hy by (apply elem_of_senv_heads; eauto). set_solver.
Qed.

(** The two parts of a split typing environment beside the two parts
    of a split grounding environment. *)
Lemma env_split Θ Θ1 Θ2 (Θ' Θ1' Θ2' : senv) :
  tsplit Θ Θ1 Θ2 → Θ1' ##ₘ Θ2' → Θ' = Θ1' ∪ Θ2' → tenv_erase Θ ##ₘ Θ' →
  tenv_erase Θ1 ##ₘ Θ1' ∧ tenv_erase Θ2 ##ₘ Θ2' ∧
  (tenv_erase Θ1 ∪ Θ1') ##ₘ (tenv_erase Θ2 ∪ Θ2') ∧
  tenv_erase Θ ∪ Θ' = (tenv_erase Θ1 ∪ Θ1') ∪ (tenv_erase Θ2 ∪ Θ2').
Proof.
  intros [Hd ->] Hd' -> HdΘ. unfold tenv_erase in *. rewrite map_fmap_union in HdΘ |- *.
  apply map_disjoint_union_l in HdΘ as [Ha Hb].
  apply map_disjoint_union_r in Ha as [Ha1 Ha2]. apply map_disjoint_union_r in Hb as [Hb1 Hb2].
  assert ((λ e, (te_sty e, te_pt e)) <$> Θ1 ##ₘ (λ e, (te_sty e, te_pt e)) <$> Θ2) as Hd2
    by by apply map_disjoint_fmap.
  split_and!; [done|done| |].
  - apply map_disjoint_union_l. split; apply map_disjoint_union_r; split; try done; by symmetry.
  - rewrite !map_union_assoc. f_equal. rewrite <-!map_union_assoc. f_equal.
    by apply map_union_comm.
Qed.

Section rules0.
  Context (κ : ctable).

  (** A spawn of a thunk, in every later world. *)
  Lemma Erel_spawn_thunk n W Θ F v :
    is_val v →
    (∀ W1, W ⊑ W1 → Varr κ n (Vrel κ) (Erel κ) (λ _ _ Θ' w, Θ' = ∅ ∧ w = EUnit)
                      (λ _ W' Θ' F e, Erel κ n W' Θ' TUnit F e) TUnit TUnit UTop LBot W1 Θ v) →
    Erel κ n W Θ TUnit F (ESpawn v).
  Proof.
    intros Hv HT.    assert (tstep (ESpawn v) (LSpawn v) EUnit) as Hst by (by apply tstep_head, t_act_spawn).
    assert (∀ α e', tstep (ESpawn v) α e' → α = LSpawn v ∧ e' = EUnit) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst. }
    apply Erel_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      pose proof (HT W1 HW1) as HT1.
      exists Θ, ∅. split_and!.
      + apply map_disjoint_empty_r.
      + by rewrite map_union_empty.
      + exact HT1.
      + apply at_cost_val. by apply Vrel_unit_iff.
  Qed.

  (** The lower bound of an existential, read in W. *)
  Definition lbx_ok (W : world) (lb : lbound) (X : ty) : Prop :=
    match lb with
    | LBot => True
    | LNone => heads X = ∅ ∧ hbot X = false
    | LPt x => (∀ y, y ∈ heads X → w_le W x y) ∧ hbot X = false
    end.

  Lemma lbx_ok_mono W W' lb X : W ⊑ W' → lbx_ok W lb X → lbx_ok W' lb X.
  Proof.
    intros HW. destruct lb; simpl; try done. intros [H ->]. split; [|done].
    intros y Hy. eapply w_le_mono; [exact HW|]. by apply H.
  Qed.

  Lemma beta_det e e' :
    (∀ α e'', tstep e α e'' → α = LBeta ∧ e'' = e') → tstep e LBeta e' →
    ∀ n W Θ T F, (∀ j, ole (oadd j (c_beta κ)) n → Erel κ j W Θ T F e') → Erel κ n W Θ T F e.
  Proof. intros Hd Hs n W Θ T F H. by eapply Erel_beta. Qed.

End rules0.


(** ** Groundings with marks *)

Global Instance marks_empty : Empty (nat → bool) := λ _, false.

Fixpoint GrelL (κ : ctable) (n : Ix) (W : world) (Θ : senv) (Δ : lenv) (L : nat → bool)
    (γ : nat → expr) : Prop :=
  match Δ with
  | [] => Θ = ∅
  | None :: Δ' => GrelL κ n W Θ Δ' (λ x, L (S x)) (λ x, γ (S x))
  | Some T :: Δ' =>
      if L 0 then
        (unlimited T ∧ ∀ j, olt j n → Vrel κ j W ∅ T (γ 0)) ∧
        GrelL κ n W Θ Δ' (λ x, L (S x)) (λ x, γ (S x))
      else
        ∃ Θ1 Θ2, Θ1 ##ₘ Θ2 ∧ Θ = Θ1 ∪ Θ2 ∧
          Vrel κ n W Θ1 T (γ 0) ∧ GrelL κ n W Θ2 Δ' (λ x, L (S x)) (λ x, γ (S x))
  end.

Definition sem_later (κ : ctable) (W : world) (Θ : tenv) (Δ : lenv) (L : nat → bool)
    (F : gset point) (t : expr) (T : ty) : Prop :=
  ∀ n W' Θ' γ, W ⊑ W' → tenv_erase Θ ##ₘ Θ' → GrelL κ n W' Θ' Δ L γ →
    subst γ t ∈ E[κ]^W' _ n⟦tenv_erase Θ ∪ Θ' ⊢ T⟧^F.

Section groundL.
  Context (κ : ctable).

  Lemma GrelL_ext n W Θ Δ : ∀ L L' γ γ', (∀ x, L x = L' x) → (∀ x, γ x = γ' x) →
    GrelL κ n W Θ Δ L γ → GrelL κ n W Θ Δ L' γ'.
  Proof.
    revert Θ. induction Δ as [|[T|] Δ IH]; intros Θ L L' γ γ' HL Hγ; simpl; [done| |].
    - rewrite <-HL, <-Hγ. destruct (L 0).
      + intros [HV HG]. split; [done|]. eapply IH; [| |exact HG]; intros; simpl; auto.
      + intros (Θ1 & Θ2 & Hd & -> & HV & HG). exists Θ1, Θ2. split_and!; [done|done|done|].
        eapply IH; [| |exact HG]; intros; simpl; auto.
    - apply IH; intros; simpl; auto.
  Qed.

  Lemma GrelL_unmarked n W Θ Δ γ : GrelL κ n W Θ Δ ∅ γ ↔ Grel κ n W Θ Δ γ.
  Proof.
    revert Θ γ. induction Δ as [|[T|] Δ IH]; intros Θ γ; simpl; [done| |apply IH].
    split; intros (Θ1 & Θ2 & Hd & -> & HV & HG); exists Θ1, Θ2; split_and!; try done; by apply IH.
  Qed.

  Lemma GrelL_mono n W W' Θ Δ L γ : W ⊑ W' → GrelL κ n W Θ Δ L γ → GrelL κ n W' Θ Δ L γ.
  Proof.
    intros HW. revert Θ L γ. induction Δ as [|[T|] Δ IH]; intros Θ L γ; simpl; [done| |auto].
    destruct (L 0).
    - intros [(Hu & HV) HG]. split; [|auto]. split_and!; [done|]. intros j Hj. eapply Vrel_mono; [done|auto].
    - intros (Θ1 & Θ2 & Hd & -> & HV & HG). exists Θ1, Θ2. split_and!; try done; [|auto].
      by eapply Vrel_mono.
  Qed.

  Lemma GrelL_down n m W Θ Δ L γ : ole m n → GrelL κ n W Θ Δ L γ → GrelL κ m W Θ Δ L γ.
  Proof.
    intros Hm. revert Θ L γ. induction Δ as [|[T|] Δ IH]; intros Θ L γ; simpl; [done| |auto].
    destruct (L 0).
    - intros [(Hu & HV) HG]. split; [|auto]. split_and!; [done|]. intros j Hj. apply HV.
      exact (olt_trans_le _ _ _ Hj Hm).
    - intros (Θ1 & Θ2 & Hd & -> & HV & HG). exists Θ1, Θ2. split_and!; try done; [|auto].
      by eapply Vrel_down.
  Qed.

  (** Below the level, a marked value is in V. *)
  Lemma GrelL_clear n j W Θ Δ L γ : olt j n → GrelL κ n W Θ Δ L γ → GrelL κ j W Θ Δ ∅ γ.
  Proof.
    intros Hj. revert Θ L γ. induction Δ as [|[T|] Δ IH]; intros Θ L γ; simpl; [done| |].
    - destruct (L 0).
      + intros [(Hu & HV) HG]. exists ∅, Θ. split_and!; [apply map_disjoint_empty_l
          |by rewrite map_empty_union|by apply HV|]. eapply IH, HG.
      + intros (Θ1 & Θ2 & Hd & -> & HV & HG). exists Θ1, Θ2. split_and!; try done.
        * eapply Vrel_down; [|exact HV]. by apply olt_ole.
        * eapply IH, HG.
    - intros HG. eapply IH, HG.
  Qed.

  Lemma GrelL_unl n W Θ Δ L γ : lenv_unl Δ → GrelL κ n W Θ Δ L γ → Θ = ∅.
  Proof.
    revert Θ L γ. induction Δ as [|o Δ IH]; intros Θ L γ HΔ; simpl; [done|].
    assert (lenv_unl Δ) as HΔ' by (intros o' Ho'; apply HΔ; by right).
    destruct (HΔ o ltac:(left)) as [->|(U & -> & HU)]; simpl.
    - apply IH, HΔ'.
    - destruct (L 0).
      + intros [_ HG]. exact (IH _ _ _ HΔ' HG).
      + intros (Θ1 & Θ2 & _ & -> & HV & HG).
        rewrite (Vrel_unl_empty κ _ _ _ _ _ HU HV), (IH _ _ _ HΔ' HG). apply map_empty_union.
  Qed.

  Lemma GrelL_split n W Θ Δ Δ1 Δ2 L γ :
    lenv_split Δ Δ1 Δ2 → GrelL κ n W Θ Δ L γ →
    ∃ Θ1 Θ2, Θ1 ##ₘ Θ2 ∧ Θ = Θ1 ∪ Θ2 ∧ GrelL κ n W Θ1 Δ1 L γ ∧ GrelL κ n W Θ2 Δ2 L γ.
  Proof.
    intros Hs. revert Θ L γ. induction Hs as [|Δ Δ1 Δ2 Hs IH|T Δ Δ1 Δ2 Hs IH|T Δ Δ1 Δ2 Hs IH
      |U Δ Δ1 Δ2 Hu Hs IH]; intros Θ L γ; simpl.
    - intros ->. exists ∅, ∅. split_and!; try done; apply map_disjoint_empty_l.
    - apply IH.
    - destruct (L 0).
      + intros [(Hu' & HV) HG]. destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd & -> & H1 & H2).
        exists Θ1, Θ2. split_and!; done.
      + intros (Θa & Θb & Hd & -> & HV & HG).
        destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd' & -> & H1 & H2).
        apply map_disjoint_union_r in Hd as [Hd1 Hd2].
        exists (Θa ∪ Θ1), Θ2. split_and!.
        * apply map_disjoint_union_l. split; done.
        * by rewrite map_union_assoc.
        * exists Θa, Θ1. split_and!; done.
        * done.
    - destruct (L 0).
      + intros [(Hu' & HV) HG]. destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd & -> & H1 & H2).
        exists Θ1, Θ2. split_and!; done.
      + intros (Θa & Θb & Hd & -> & HV & HG).
        destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd' & -> & H1 & H2).
        apply map_disjoint_union_r in Hd as [Hd1 Hd2].
        exists Θ1, (Θa ∪ Θ2). split_and!.
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * rewrite map_union_assoc, (map_union_comm Θa Θ1) by done. by rewrite map_union_assoc.
        * done.
        * exists Θa, Θ2. split_and!; done.
    - destruct (L 0).
      + intros [(Hu' & HV) HG]. destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd & -> & H1 & H2).
        exists Θ1, Θ2. split_and!; done.
      + intros (Θa & Θb & Hd & -> & HV & HG).
        pose proof (Vrel_unl_empty κ _ _ _ _ _ Hu HV) as ->.
        destruct (IH _ _ _ HG) as (Θ1 & Θ2 & Hd' & -> & H1 & H2).
        exists Θ1, Θ2. split_and!; [done|by rewrite map_empty_union| |].
        * exists ∅, Θ1. split_and!; [apply map_disjoint_empty_l|by rewrite map_empty_union|done|done].
        * exists ∅, Θ2. split_and!; [apply map_disjoint_empty_l|by rewrite map_empty_union|done|done].
  Qed.

  Lemma GrelL_heads n W Θ Δ L γ :
    GrelL κ n W Θ Δ L γ → lenv_bot Δ = false →
    ∀ o S x, Θ !! o = Some (S, x) → ∃ h, h ∈ lenv_heads Δ ∧ w_le W h x‾.
  Proof.
    revert Θ L γ. induction Δ as [|[T|] Δ IH]; intros Θ L γ; simpl.
    - intros -> _ o S x Hx. by rewrite lookup_empty in Hx.
    - intros HG Hb o S x Hx. apply orb_false_iff in Hb as [Hb1 Hb2]. destruct (L 0).
      + destruct HG as [_ HG]. destruct (IH _ _ _ HG Hb2 o S x Hx) as (h & ? & ?). exists h. set_solver.
      + destruct HG as (Θ1 & Θ2 & _ & -> & HV & HG).
        apply lookup_union_Some_raw in Hx as [Hx|[_ Hx]].
        * destruct (Vrel_heads κ _ _ _ _ _ HV Hb1 o S x Hx) as (h & ? & ?). exists h. set_solver.
        * destruct (IH _ _ _ HG Hb2 o S x Hx) as (h & ? & ?). exists h. set_solver.
    - intros HG Hb. by apply (IH _ _ _ HG Hb).
  Qed.

  Lemma GrelL_only n W Θ Δ L γ x T :
    lenv_only Δ x T → L x = false → GrelL κ n W Θ Δ L γ → Vrel κ n W Θ T (γ x).
  Proof.
    revert Θ L γ x. induction Δ as [|o Δ IH]; intros Θ L γ x [Hx Hy] HL; [done|].
    destruct x as [|x]; simpl in Hx.
    - injection Hx as ->. simpl. rewrite HL. intros (Θ1 & Θ2 & _ & -> & HV & HG).
      assert (lenv_unl Δ) as He.
      { intros o Ho. destruct o as [U|]; [|by left]. apply list_elem_of_lookup in Ho as [i Hi].
        right. exists U. split; [done|]. exact (Hy (S i) U ltac:(done) Hi). }
      rewrite (GrelL_unl _ _ _ _ _ _ He HG), map_union_empty. done.
    - assert (∀ y σ', y ≠ x → Δ !! y = Some (Some σ') → unlimited σ') as Hy'.
      { intros y σ' Hne Hσ. apply (Hy (S y) σ'); [lia|done]. }
      destruct o as [T'|]; simpl.
      + pose proof (Hy 0 T' ltac:(done) eq_refl) as Hu. simpl in Hu. destruct (L 0).
        * intros [_ HG]. exact (IH Θ (λ y, L (S y)) (λ y, γ (S y)) x (conj Hx Hy') HL HG).
        * intros (Θ1 & Θ2 & _ & -> & HV & HG).
          rewrite (Vrel_unl_empty κ _ _ _ _ _ Hu HV), map_empty_union.
          exact (IH Θ2 (λ y, L (S y)) (λ y, γ (S y)) x (conj Hx Hy') HL HG).
      + intros HG. exact (IH Θ (λ y, L (S y)) (λ y, γ (S y)) x (conj Hx Hy') HL HG).
  Qed.

  Lemma GrelL_pick n W Θ Δ L γ i T1 :
    Δ !! i = Some (Some T1) → ¬ unlimited T1 → GrelL κ n W Θ Δ L γ →
    ∃ Θi, Vrel κ n W Θi T1 (γ i) ∧
      ∀ T2, Vrel κ n W Θi T2 (γ i) → GrelL κ n W Θ (<[i := Some T2]> Δ) L γ.
  Proof.
    revert Θ L γ i. induction Δ as [|o Δ IH]; intros Θ L γ i Hi Hnu; [done|].
    destruct i as [|i]; simpl in Hi |- *.
    - injection Hi as ->. destruct (L 0).
      + by intros [[Hu _] _].
      + intros (Θ1 & Θ2 & Hd & -> & HV & HG).
        exists Θ1. split; [done|]. intros T2 HV2. exists Θ1, Θ2. split_and!; done.
    - destruct o as [U|]; simpl.
      + destruct (L 0).
        * intros [HV HG]. destruct (IH _ _ _ i Hi Hnu HG) as (Θi & HVi & Hk). exists Θi.
          split; [done|]. intros T2 HV2. split; [done|]. by apply Hk.
        * intros (Θ1 & Θ2 & Hd & -> & HV & HG).
          destruct (IH _ _ _ i Hi Hnu HG) as (Θi & HVi & Hk). exists Θi. split; [done|].
          intros T2 HV2. exists Θ1, Θ2. split_and!; auto.
      + intros HG. destruct (IH _ _ _ i Hi Hnu HG) as (Θi & HVi & Hk). exists Θi. split; [done|].
        intros T2 HV2. by apply Hk.
  Qed.
End groundL.

Lemma sem_later_empty κ W Θ Δ F t T : sem_later κ W Θ Δ ∅ F t T ↔ sem_typed_at κ W Θ Δ F t T.
Proof.
  split; intros H n W' Θ' γ HW Hd HG; apply H; try done; by apply GrelL_unmarked.
Qed.

(** E-Box at any marks. A force costs κ(force) ≥ 1, so the box reads its
    body below the level, where every marked value is in V (F3 of
    .claude/notes/redesign/fable-findings.md). The body sees no self
    (2026-12-13, split-box). *)
Lemma later_box κ W Δ L F e ub c U :
  lenv_unl Δ →
  (∀ W1 F', W ⊑ W1 → ub_lt W1 ub F' → sem_typed_at κ W1 ∅ (None :: Δ) F' e U) →
  sem_later κ W ∅ Δ L F (EBox e) (TBox ub c U).
Proof.
  intros Hu Hbody n W' Θ' γ HW Hd HG.
  pose proof (GrelL_unl κ _ _ _ _ _ _ Hu HG) as ->.
  rewrite tenv_erase_empty, map_union_empty.
  apply Vrel_Erel, Vrel_box_iff. split; [done|].
  exists (subst (up γ) e). split; [done|]. intros W2 j F' HW2 Hj Hub.
  assert (olt j n) as Hjn.
  { pose proof (c_force_pos κ) as Hcf. apply (oadd_lt _ (c_force κ)); [lia|exact Hj]. }
  assert (Grel κ j W2 ∅ (None :: Δ) (EBox (subst (up γ) e) .: γ)) as HG'.
  { cbn [Grel]. apply (GrelL_unmarked κ). eapply GrelL_mono; [exact HW2|].
    exact (GrelL_clear κ _ _ _ _ _ _ _ Hjn HG). }
  pose proof (Hbody W2 F' (wext_trans _ _ _ HW HW2) (proj1 (ub_ltu_of _ _ _) Hub)
                j W2 ∅ (EBox (subst (up γ) e) .: γ) (wext_refl _)
                ltac:(rewrite tenv_erase_empty; apply map_disjoint_empty_l) HG') as Hb.
  rewrite tenv_erase_empty, map_union_empty in Hb.
  rewrite subst1_subst. exact Hb.
Qed.

(** E-Rec. The premise types the box with its self marked, so it reads
    the self below the level only. The box of the premise binds the self
    outside and unrolls to the same term as the box itself
    ([Vrel_box_eq]), so the self is the box, in V below every level by
    induction on the level (2026-12-13, split-box). *)
Lemma later_rec κ W Δ L F e T :
  lenv_unl Δ → unlimited T →
  (∀ W1, W ⊑ W1 → sem_later κ W1 ∅ (Some T :: Δ) (true .: L) F (EBox (rename S e)) T) →
  sem_later κ W ∅ Δ L F (EBox e) T.
Proof.
  intros Hu HT Hp n W' Θ' γ HW Hd HG.
  pose proof (GrelL_unl κ _ _ _ _ _ _ Hu HG) as ->.
  rewrite tenv_erase_empty, map_union_empty.
  assert (∀ j W2, ole j n → W' ⊑ W2 → Vrel κ j W2 ∅ T (EBox (subst (up γ) e))) as Hlob.
  { induction j as [j IH] using oind. intros W2 Hj HW2.
    set (v := EBox (subst (up γ) e)).
    assert (GrelL κ j W2 ∅ (Some T :: Δ) (true .: L) (v .: γ)) as HG'.
    { simpl. split; [split; [done|]|].
      - intros j' Hj'. apply IH; [exact Hj'|exact (ole_trans _ _ _ (olt_ole _ _ Hj') Hj)|done].
      - eapply GrelL_down; [exact Hj|]. eapply GrelL_mono; [exact HW2|exact HG]. }
    pose proof (Hp W2 (wext_trans _ _ _ HW HW2) j W2 ∅ (v .: γ) (wext_refl _)
                  ltac:(rewrite tenv_erase_empty; apply map_disjoint_empty_l) HG') as He.
    rewrite tenv_erase_empty, map_union_empty in He. cbn [subst] in He.
    pose proof (Erel_stop κ _ _ _ _ _ _ (unlimited_plain _ HT) He ltac:(by apply val_irred)) as HV.
    eapply (Vrel_box_eq κ); [|exact HV].
    unfold v. rewrite !subst1_subst, subst_rename. apply subst_ext. intros x. reflexivity. }
  apply Vrel_Erel. cbn [subst]. apply Hlob; [apply ole_refl|apply wext_refl].
Qed.


(** ** The rules *)

Section later.
  Context (κ : ctable).

  Lemma sem_later_future W Θ Δ L F F' t T :
    F' ⊆ F → sem_later κ W Θ Δ L F t T → sem_later κ W Θ Δ L F' t T.
  Proof. intros HF H n W' Θ' γ HW Hd HG. eapply Erel_future; [exact HF|]. by apply H. Qed.

  Lemma sem_later_blind W Θ Δ L F t T T' :
    ty_df T = ty_df T' → sem_later κ W Θ Δ L F t T → sem_later κ W Θ Δ L F t T'.
  Proof. intros H He n W' Θ' γ HW Hd HG. eapply (Erel_blind κ); [|by apply He]. done. Qed.

  Lemma later_bind (mk : (nat → expr) → frame) W Θ Θ1 Θ2 Δ Δ1 Δ2 L F e t T U :
    plain T → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ γ, subst γ t = fill_frame (mk γ) (subst γ e)) → (∀ γ, frame_val (mk γ)) →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e T) →
    (∀ W' j Θv v Θ2' γ, W ⊑ W' → tenv_erase Θ2 ##ₘ Θ2' → GrelL κ j W' Θ2' Δ2 L γ →
       Θv ##ₘ tenv_erase Θ2 ∪ Θ2' → Vrel κ j W' Θv T v →
       fill_frame (mk γ) v ∈ E[κ]^W' _ j⟦Θv ∪ (tenv_erase Θ2 ∪ Θ2') ⊢ U⟧^F) →
    sem_later κ W Θ Δ L F t U.
  Proof.
    intros HpT Hs Hl Ht Hf He Hk n W' Θ' γ HW Hd HG.
    destruct (GrelL_split κ _ _ _ _ _ _ _ _ Hl HG) as (Θ1' & Θ2' & Hd' & -> & HG1 & HG2).
    destruct (env_split _ _ _ _ _ _ Hs Hd' eq_refl Hd) as (Hd1 & Hd2 & Hd12 & ->).
    rewrite Ht. apply (Erel_bind κ n (mk γ) W' _ _ T); [exact HpT|done|done| |].
    - eapply Erel_cover; [|exact (He (senv_heads (tenv_erase Θ2 ∪ Θ2')) n W' Θ1' γ HW Hd1 HG1)].
      intros y [Hy|Hy]%elem_of_union.
      { exists y. split; [set_solver|by left]. }
      destruct (lenv_bot Δ2) eqn:Hb.
      { exists y. split; [set_solver|by left]. }
      apply senv_heads_union in Hy as [Hy|Hy].
      + exists y. split; [|by left]. rewrite senv_heads_erase in Hy. set_solver.
      + apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
        destruct (GrelL_heads κ _ _ _ _ _ _ HG2 Hb o S x Ho) as (h & Hh & Hle).
        exists h. split; [set_solver|done].
    - intros W'' j Θv v HW' Hj Hdv HV. apply (Hk W'' j Θv v Θ2' γ); [by eapply wext_trans|done| |done|done].
      eapply GrelL_down; [exact Hj|]. by eapply GrelL_mono.
  Qed.

  Lemma later_frame0 (f : frame) W Θ Δ L F e t Targ Tres :
    plain Targ → frame_val f → (∀ γ, subst γ t = fill_frame f (subst γ e)) →
    (∀ W' j Θv v, W ⊑ W' → Vrel κ j W' Θv Targ v → Erel κ j W' Θv Tres F (fill_frame f v)) →
    sem_later κ W Θ Δ L F e Targ → sem_later κ W Θ Δ L F t Tres.
  Proof.
    intros Hp Hf Ht Hred He n W' Θ' γ HW Hd HG. rewrite Ht.
    rewrite <-(map_union_empty (tenv_erase Θ ∪ Θ')).
    apply (Erel_bind κ n f W' _ ∅ Targ Tres F (subst γ e)); [done|done|apply map_disjoint_empty_r| |].
    - rewrite senv_heads_empty, union_empty_r_L. by apply He.
    - intros W'' j Θv v HW' _ _ Hv. rewrite map_union_empty. apply Hred; [by eapply wext_trans|done].
  Qed.

  (** *** Values *)

  Lemma later_unit W Δ L F : lenv_unl Δ → sem_later κ W ∅ Δ L F EUnit TUnit.
  Proof.
    intros HΔ n W' Θ' γ HW Hd HG. rewrite (GrelL_unl κ _ _ _ _ _ _ HΔ HG), tenv_erase_empty, map_union_empty.
    apply Vrel_Erel. by apply Vrel_unit_iff.
  Qed.

  Lemma later_var W Δ L F x T :
    lenv_only Δ x T → L x = false → sem_later κ W ∅ Δ L F (Var x) T.
  Proof.
    intros HΔ HL n W' Θ' γ HW Hd HG. rewrite tenv_erase_empty, map_empty_union.
    apply Vrel_Erel. by eapply GrelL_only.
  Qed.

  Lemma later_chan aq1 W Δ L F o S x a mt mt' :
    lenv_unl Δ → sem_later κ W {[o := TE S x a mt]} Δ L F (Chan o) (TSess S x aq1 mt').
  Proof.
    intros HΔ n W' Θ' γ HW Hd HG. rewrite (GrelL_unl κ _ _ _ _ _ _ HΔ HG), map_union_empty, tenv_erase_singleton.
    apply Vrel_Erel. apply Vrel_sess_iff. exists o, S. split_and!; [done|done|apply seqv_refl].
  Qed.

  (** E-New in a world of either kind. Excluded middle enters only at a
      ranked world ([Erel_new_any]). *)
  Lemma later_new W Δ L F C S a1 a2 mt mt2 :
    (wranked W → excluded_middle) → lenv_unl Δ → new_sem W C →
    sem_later κ W ∅ Δ L F ENew
      (TEx LBot 1 C (TProd (TSess S (pvar 0) a1 mt) (TSess (dual S) (pvar 0)‾ a2 mt2))).
  Proof.
    intros HEM HΔ HC n W' Θ' γ HW Hd HG. simpl.
    rewrite (GrelL_unl κ _ _ _ _ _ _ HΔ HG), tenv_erase_empty, map_union_empty.
    apply Erel_new_any; [|by eapply new_sem_mono].
    intros Hr. apply HEM. by apply (wext_ranked W W').
  Qed.

  Lemma later_new_fld W Δ L F y S a1 a2 mt mt2 :
    lenv_unl Δ →
    sem_later κ W ∅ Δ L F ENew (TProd (TSess S y a1 mt) (TSess (dual S) y‾ a2 mt2)).
  Proof.
    intros HΔ n W' Θ' γ HW Hd HG. simpl.
    rewrite (GrelL_unl κ _ _ _ _ _ _ HΔ HG), tenv_erase_empty, map_union_empty.
    apply Erel_new_fld.
  Qed.

  (** E-New at Иι. S_ι × S̄_ι̅, and its two placements E-At and E-Fresh
      (2026-12-14, split-fresh). *)
  Lemma later_new_fresh W Δ L F S a1 a2 mt mt2 :
    (∀ W', W ⊑ W' → wranked W' → excluded_middle) → lenv_unl Δ →
    sem_later κ W ∅ Δ L F ENew (TFresh (TProd (TSess S (pvar 0) a1 mt) (TSess (dual S) (pvar 0)‾ a2 mt2))).
  Proof.
    intros HEM HΔ n W' Θ' γ HW Hd HG. simpl.
    rewrite (GrelL_unl κ _ _ _ _ _ _ HΔ HG), tenv_erase_empty, map_union_empty.
    apply Erel_fresh_iff. intros W1 [p|C] HW1 Hρ; simpl in Hρ; unfold placed.
    - unfold ty_inst. simpl. rewrite pt_inst_dual, !pt_inst_pvar_at. apply Erel_new_fld.
    - apply Erel_new_any; [|done]. intros Hr. apply (HEM W1); [by eapply wext_trans|done].
  Qed.

  Lemma later_at W Θ Δ L F e T p :
    sem_later κ W Θ Δ L F e (TFresh T) → sem_later κ W Θ Δ L F e (ty_inst [p] T).
  Proof.
    intros He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    rewrite Erel_fresh_iff in He. exact (He W' (PAt p) (wext_refl W') I).
  Qed.

  Lemma later_fresh W Θ Δ L F e T C :
    new_sem W C → sem_later κ W Θ Δ L F e (TFresh T) → sem_later κ W Θ Δ L F e (TEx LBot 1 C T).
  Proof.
    intros HC He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    rewrite Erel_fresh_iff in He. exact (He W' (PFresh C) (wext_refl W') (new_sem_mono _ _ _ HW HC)).
  Qed.

  Lemma later_abs W Θ Δ L F e T U aU ub lb c :
    tfacts Θ Δ (Lam e) →
    (lb = LBot ∨ (lenv_bot Δ = false ∧ lbx_le W lb (tenv_heads Θ ∪ lenv_heads Δ))) →
    (∀ W1 F', W ⊑ W1 → ub_ltu W1 ub F' → sem_later κ W1 Θ (Some T :: Δ) (false .: L) F' e U) →
    sem_later κ W Θ Δ L F (Lam e) (TLolli ub lb c T U aU).
  Proof.
    intros Htf Hlb0 Hbody n W' Θ' γ HW Hd HG. apply Vrel_Erel, Vrel_lolli_iff.
    exists (subst (up γ) e). split_and!.
    - done.
    - destruct Hlb0 as [->|[Hb Hlb]]; [done|].
      destruct lb as [| |l]; simpl in Hlb |- *; [| done |].
      + apply senv_heads_empty_iff.
        assert (tenv_heads Θ = ∅ ∧ lenv_heads Δ = ∅) as [H1 H2] by set_solver.
        assert (Θ' = ∅) as ->.
        { apply map_empty. intros o. destruct (Θ' !! o) as [[S x]|] eqn:E; [|done].
          destruct (GrelL_heads κ _ _ _ _ _ _ HG Hb o S x E) as (h0 & Hh & _). set_solver. }
        rewrite map_union_empty. apply senv_heads_empty_iff. by rewrite senv_heads_erase.
      + intros y Hy. apply senv_heads_union in Hy as [Hy|Hy].
        * rewrite senv_heads_erase in Hy. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
        * apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
          destruct (GrelL_heads κ _ _ _ _ _ _ HG Hb o S x Ho) as (h0 & Hh & Hle).
          eapply w_le_trans; [|exact Hle]. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
    - intros W'' j Θ'' w F' HW' Hj Hd'' Hub Hw. rewrite subst1_subst.
      apply map_disjoint_union_l in Hd'' as [Hd1 Hd2].
      rewrite <-map_union_assoc, (map_union_comm Θ' Θ'') by done.
      apply (Hbody W'' F' (wext_trans _ _ _ HW HW') Hub j W'' (Θ'' ∪ Θ') (w .: γ) (wext_refl _)).
      + apply map_disjoint_union_r. split; [done|done].
      + exists Θ'', Θ'. split_and!; [by symmetry|done|done|].
        eapply GrelL_down; [|by eapply GrelL_mono]. exact (oadd_le_l _ _ _ Hj).
  Qed.

  (** *** Frames, with or without clearing the marks *)

  (** The marks of the frame: L itself. *)
  Definition cmarks (L L' : nat → bool) (e : expr) : Prop := L' = L.

  Lemma later_bind_gen (mk : (nat → expr) → frame) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e t T U :
    plain T → cmarks L L' e →
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ γ, subst γ t = fill_frame (mk γ) (subst γ e)) → (∀ γ, frame_val (mk γ)) →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e T) →
    (∀ W' j Θv v Θ2' γ, W ⊑ W' → tenv_erase Θ2 ##ₘ Θ2' → GrelL κ j W' Θ2' Δ2 L' γ →
       Θv ##ₘ tenv_erase Θ2 ∪ Θ2' → Vrel κ j W' Θv T v →
       fill_frame (mk γ) v ∈ E[κ]^W' _ j⟦Θv ∪ (tenv_erase Θ2 ∪ Θ2') ⊢ U⟧^F) →
    sem_later κ W Θ Δ L F t U.
  Proof. intros HpT ->. apply later_bind. exact HpT. Qed.

  Lemma later_app W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 e2 ub lb c T U aU :
    plain T → cmarks L L' e1 → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → ub_ltu W ub F →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1
            (TLolli ub lb c T U aU)) →
    (∀ B, sem_later κ W Θ2 Δ2 L' (F ∪ lb_heads lb ∪ (if lb_bot lb then B else ∅)) e2 T) →
    sem_later κ W Θ Δ L F (App e1 e2) U.
  Proof.
    intros HpT Hk Hs Hl Hub He1 He2.
    eapply (later_bind_gen (λ γ, FAppL (subst γ e2)) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 _
              (TLolli ub lb c T U aU) U I Hk Hs Hl); [done|done|exact He1|].
    intros W' j Θv v Θ2' γ HW Hd2 HG2 Hdv HV. simpl.
    pose proof (Vrel_val κ _ _ _ _ _ HV) as Hvv.
    pose proof HV as (eb & -> & Hlbv & _)%Vrel_lolli_iff.
    rewrite (map_union_comm Θv) by done.
    change (App (Lam eb) (subst γ e2)) with (fill_frame (FAppR (Lam eb)) (subst γ e2)).
    apply (Erel_bind κ j _ W' _ _ T); [exact HpT|done|by symmetry| |].
    - eapply Erel_cover; [|exact (He2 (senv_heads Θv) j W' Θ2' γ HW Hd2 HG2)].
      intros y [Hy|Hy]%elem_of_union; [exists y; split; [set_solver|by left]|].
      destruct lb as [| |l]; simpl in Hlbv.
      + rewrite Hlbv in Hy. set_solver.
      + exists y. split; [set_solver|by left].
      + exists l. split; [set_solver|by apply Hlbv].
    - intros W'' j' Θw w HW' Hj' Hdw Hw. simpl. rewrite map_union_comm by done.
      apply (Erel_app κ j' W'' Θv Θw ub lb c T U aU); [by symmetry| | |done].
      + eapply ub_ltu_mono; [eapply wext_trans; [exact HW|exact HW']|exact Hub].
      + eapply Vrel_down; [exact Hj'|]. by eapply Vrel_mono.
  Qed.

  Lemma later_pair W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 e2 T1 T2 :
    plain T1 → plain T2 → cmarks L L' e1 → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1 T1) →
    (∀ B, sem_later κ W Θ2 Δ2 L' (F ∪ heads T1 ∪ (if hbot T1 then B else ∅)) e2 T2) →
    sem_later κ W Θ Δ L F (Pair e1 e2) (TProd T1 T2).
  Proof.
    intros Hp1 Hp2 Hk Hs Hl He1 He2.
    eapply (later_bind_gen (λ γ, FPairL (subst γ e2)) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 _ T1 _ Hp1 Hk Hs Hl);
      [done|done|exact He1|].
    intros W' j Θv v Θ2' γ HW Hd2 HG2 Hdv HV. simpl.
    pose proof (Vrel_val κ _ _ _ _ _ HV) as Hvv.
    rewrite (map_union_comm Θv) by done.
    change (Pair v (subst γ e2)) with (fill_frame (FPairR v) (subst γ e2)).
    apply (Erel_bind κ j _ W' _ _ T2); [exact Hp2|done|by symmetry| |].
    - eapply Erel_cover; [|exact (He2 (senv_heads Θv) j W' Θ2' γ HW Hd2 HG2)].
      intros y [Hy|Hy]%elem_of_union; [exists y; split; [set_solver|by left]|].
      destruct (hbot T1) eqn:Hb; [exists y; split; [set_solver|by left]|].
      apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
      destruct (Vrel_heads κ _ _ _ _ _ HV Hb o S x Ho) as (h0 & ? & ?).
      exists h0. split; [set_solver|done].
    - intros W'' j' Θw w HW' Hj' Hdw Hw. simpl. rewrite map_union_comm by done.
      apply Vrel_Erel, Vrel_prod_iff. exists v, w, Θv, Θw. split_and!; [done|by symmetry|done| |done].
      eapply Vrel_down; [exact Hj'|]. by eapply Vrel_mono.
  Qed.

  Lemma later_letu W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 e2 T :
    cmarks L L' e1 → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1 TUnit) →
    sem_later κ W Θ2 Δ2 L' F e2 T →
    sem_later κ W Θ Δ L F (LetU e1 e2) T.
  Proof.
    intros Hk Hs Hl He1 He2.
    eapply (later_bind_gen (λ γ, FLetU (subst γ e2)) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 _ TUnit _ I Hk Hs Hl);
      [done|done|exact He1|].
    intros W' j Θv v Θ2' γ HW Hd2 HG2 Hdv HV. simpl.
    apply Vrel_unit_iff in HV as [-> ->]. rewrite map_empty_union.
    apply (beta_det κ _ (subst γ e2)).
    - intros α e'' Hst. assert (head_step (LetU EUnit (subst γ e2)) α e'') as Hh by head_only.
      inversion Hh; by subst.
    - apply tstep_head, t_act_let_unit.
    - intros jb Hjb. apply He2; [done|done|]. eapply GrelL_down; [|exact HG2].
      exact (oadd_le_l _ _ _ Hjb).
  Qed.

  Lemma later_letp W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 e2 T1 T2 T :
    cmarks L L' e1 → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1
            (TProd T1 T2)) →
    sem_later κ W Θ2 (Some T2 :: Some T1 :: Δ2) (false .: false .: L') F e2 T →
    sem_later κ W Θ Δ L F (LetP e1 e2) T.
  Proof.
    intros Hk Hs Hl He1 He2.
    eapply (later_bind_gen (λ γ, FLetP (subst (up (up γ)) e2)) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e1 _
              (TProd T1 T2) _ I Hk Hs Hl); [done|done|exact He1|].
    intros W' j Θv v Θ2' γ HW Hd2 HG2 Hdv HV. simpl.
    apply Vrel_prod_iff in HV as (v1 & v2 & Θa & Θb & -> & Hdab & -> & H1 & H2).
    pose proof (Vrel_val κ _ _ _ _ _ H1) as Hv1. pose proof (Vrel_val κ _ _ _ _ _ H2) as Hv2.
    apply (beta_det κ _ (subst (v2 .: v1 .: γ) e2)).
    - intros α e'' Hst. assert (head_step (LetP (Pair v1 v2) (subst (up (up γ)) e2)) α e'') as Hh
        by head_only.
      inversion Hh; subst. split; [done|]. by rewrite subst2_subst.
    - rewrite <-(subst2_subst v1 v2 γ e2). by apply tstep_head, t_act_let_pair.
    - intros jb Hjb. assert (ole jb j) as Hjbj by exact (oadd_le_l _ _ _ Hjb).
      apply map_disjoint_union_l in Hdv as [Hda Hdb].
      apply map_disjoint_union_r in Hda as [Hda1 Hda2]. apply map_disjoint_union_r in Hdb as [Hdb1 Hdb2].
      assert ((Θa ∪ Θb) ∪ (tenv_erase Θ2 ∪ Θ2') = tenv_erase Θ2 ∪ (Θb ∪ (Θa ∪ Θ2'))) as ->.
      { rewrite (map_union_comm Θa Θb) by done.
        rewrite <-(map_union_assoc Θb Θa), (map_union_assoc Θa (tenv_erase Θ2) Θ2').
        rewrite (map_union_comm Θa (tenv_erase Θ2)) by done.
        rewrite <-(map_union_assoc (tenv_erase Θ2) Θa Θ2'), (map_union_assoc Θb (tenv_erase Θ2)).
        rewrite (map_union_comm Θb (tenv_erase Θ2)) by done.
        by rewrite <-(map_union_assoc (tenv_erase Θ2) Θb). }
      apply He2; [done| |].
      + apply map_disjoint_union_r. split; [by symmetry|].
        apply map_disjoint_union_r. split; [by symmetry|done].
      + simpl. exists Θb, (Θa ∪ Θ2'). split_and!.
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * done.
        * eapply Vrel_down; [|exact H2]. exact (oadd_le_l _ _ _ Hjb).
        * exists Θa, Θ2'. split_and!; [done|done| |].
          { eapply Vrel_down; [|exact H1]. exact (oadd_le_l _ _ _ Hjb). }
          { eapply GrelL_down; [|exact HG2]. exact Hjbj. }
  Qed.

  Lemma later_case W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e e1 e2 T1 T2 T :
    cmarks L L' e → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
    (∀ B, sem_later κ W Θ1 Δ1 L (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e
            (TSum T1 T2)) →
    sem_later κ W Θ2 (Some T1 :: Δ2) (false .: L') F e1 T →
    sem_later κ W Θ2 (Some T2 :: Δ2) (false .: L') F e2 T →
    sem_later κ W Θ Δ L F (Case e e1 e2) T.
  Proof.
    intros Hk Hs Hl He He1 He2.
    eapply (later_bind_gen (λ γ, FCase (subst (up γ) e1) (subst (up γ) e2)) W Θ Θ1 Θ2 Δ Δ1 Δ2 L L' F e _
              (TSum T1 T2) _ I Hk Hs Hl); [done|done|exact He|].
    intros W' j Θv v Θ2' γ HW Hd2 HG2 Hdv HV. simpl.
    apply map_disjoint_union_r in Hdv as [Hdv1 Hdv2].
    rewrite map_union_assoc, (map_union_comm Θv (tenv_erase Θ2)), <-map_union_assoc by done.
    apply Vrel_sum_iff in HV as [(v' & -> & HV)|(v' & -> & HV)];
      pose proof (Vrel_val κ _ _ _ _ _ HV) as Hv.
    - apply (beta_det κ _ (subst (v' .: γ) e1)).
      + intros α e'' Hst. assert (head_step (Case (Inj false v') (subst (up γ) e1) (subst (up γ) e2)) α e'')
          as Hh by head_only.
        inversion Hh; subst. split; [done|]. by rewrite subst1_subst.
      + rewrite <-(subst1_subst v' γ e1). by apply tstep_head, t_act_case_inl.
      + intros jb Hjb. apply He1; [done| |].
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * simpl. exists Θv, Θ2'. split_and!; [done|done| |].
          { eapply Vrel_down; [|exact HV]. exact (oadd_le_l _ _ _ Hjb). }
          { eapply GrelL_down; [|exact HG2]. exact (oadd_le_l _ _ _ Hjb). }
    - apply (beta_det κ _ (subst (v' .: γ) e2)).
      + intros α e'' Hst. assert (head_step (Case (Inj true v') (subst (up γ) e1) (subst (up γ) e2)) α e'')
          as Hh by head_only.
        inversion Hh; subst. split; [done|]. by rewrite subst1_subst.
      + rewrite <-(subst1_subst v' γ e2). by apply tstep_head, t_act_case_inr.
      + intros jb Hjb. apply He2; [done| |].
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * simpl. exists Θv, Θ2'. split_and!; [done|done| |].
          { eapply Vrel_down; [|exact HV]. exact (oadd_le_l _ _ _ Hjb). }
          { eapply GrelL_down; [|exact HG2]. exact (oadd_le_l _ _ _ Hjb). }
  Qed.

  Lemma later_inj (i : bool) W Θ Δ L F e T U :
    plain T → plain U →
    sem_later κ W Θ Δ L F e (if i then U else T) → sem_later κ W Θ Δ L F (Inj i e) (TSum T U).
  Proof.
    intros Hp1 Hp2. apply (later_frame0 (FInj i)); [by destruct i|done|done|]. intros W' j Θv v _ HV.
    apply Vrel_Erel, Vrel_sum_iff. destruct i; [right|left]; eauto.
  Qed.

  (** *** Structure *)

  (** A conversion of values in the worlds above W. Subtyping gives one
      under the facts of the context ([Vrel_tsub] in static/Fundamental.v). *)
  Lemma later_conv W Θ Δ L F e T T' :
    plain T →
    (∀ m W2 Θ2 v, W ⊑ W2 → Vrel κ m W2 Θ2 (ty_df T) v → Vrel κ m W2 Θ2 (ty_df T') v) →
    sem_later κ W Θ Δ L F e T → sem_later κ W Θ Δ L F e T'.
  Proof.
    intros Hp Hsub He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    rewrite (Erel_blind κ _ _ _ T' (ty_df T')) by (by rewrite ty_df_idem).
    rewrite (Erel_blind κ _ _ _ T (ty_df T)) in He by (by rewrite ty_df_idem).
    eapply Erel_ty_mono; [by apply plain_df| |exact He]. intros m W2 Θ2 v HW2 _. apply Hsub. by eapply wext_trans.
  Qed.

  Lemma later_pack W Θ Δ L F e m T xs :
    length xs = m → plain T →
    sem_later κ W Θ Δ L F e (ty_inst xs T) → sem_later κ W Θ Δ L F e (TExP m T).
  Proof.
    intros Hxs Hp He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    eapply Erel_ty_mono; [by apply plain_pinst| |exact He]. intros m' W2 Θ2 v HW2 _ HV.
    apply Vrel_exp_iff. by exists xs.
  Qed.

  Lemma later_conj W Θ Δ L F e lb C T :
    plain T → wholds W C [] → lbx_ok W lb T →
    sem_later κ W Θ Δ L F e T → sem_later κ W Θ Δ L F e (TAnd lb C T).
  Proof.
    intros Hp HC Hlb He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    eapply Erel_ty_mono; [| |exact He]; [done|]. intros m' W2 Θ2 v HW2 _ HV.
    assert (W ⊑ W2) as HW02 by by eapply wext_trans.
    apply Vrel_and_iff. split_and!; [|by eapply wholds_mono|done].
    pose proof (lbx_ok_mono _ _ _ _ HW02 Hlb) as Hlb2.
    destruct lb as [| |l]; simpl in Hlb2 |- *; [|done|].
    - destruct Hlb2 as [Hh Hb]. apply senv_heads_empty_iff. apply map_empty. intros o.
      destruct (Θ2 !! o) as [[S x]|] eqn:E; [|done].
      destruct (Vrel_heads κ _ _ _ _ _ HV Hb o S x E) as (h0 & Hh0 & _). set_solver.
    - destruct Hlb2 as [Hh Hb]. intros y Hy. apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
      destruct (Vrel_heads κ _ _ _ _ _ HV Hb o S x Ho) as (h0 & Hh0 & Hle).
      eapply w_le_trans; [by apply Hh|exact Hle].
  Qed.

  (** *** Operators *)

  Lemma later_op k W Θ Δ L F e Targ Tres :
    plain Targ →
    (∀ W' j Θv v, W ⊑ W' → Vrel κ j W' Θv Targ v → Erel κ j W' Θv Tres F (Op k v)) →
    sem_later κ W Θ Δ L F e Targ → sem_later κ W Θ Δ L F (Op k e) Tres.
  Proof. intros Hp H. by apply (later_frame0 (FOp k)). Qed.

  Local Ltac lt_mono := intros; eapply w_lt_mono; [eassumption|]; auto.

  Lemma later_send aq1 W Θ Δ L F e S0 x m U S aS mt mt' :
    unfoldS S0 = SSeq (SSnd m U) S → hbot (payload_at m U x) = false →
    (∀ y, y ∈ heads (payload_at m U x) → W ⊢ x ≺ y) → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    sem_later κ W Θ Δ L F e (TProd (payload_at m U x) (TSess S0 x aS mt)) →
    sem_later κ W Θ Δ L F (ESend e) (TSess S x⁺ aq1 mt').
  Proof.
    intros Hu Hb Hh HF. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    eapply Erel_send; [done|done| | |exact Hv]; lt_mono.
  Qed.

  Lemma later_recv aq1 W Θ Δ L F e S0 x m U S a' mt mt' :
    unfoldS S0 = SSeq (SRcv m U) S → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    sem_later κ W Θ Δ L F e (TSess S0 x aq1 mt) →
    sem_later κ W Θ Δ L F (ERecv e) (TProd (payload_at m U x) (TSess S x⁺ a' mt')).
  Proof.
    intros Hu HF. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    eapply Erel_recv; [done| |exact Hv]; lt_mono.
  Qed.

  Lemma later_close aq1 W Θ Δ L F e S0 x mt :
    close_ok None S0 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    sem_later κ W Θ Δ L F e (TSess S0 x aq1 mt) → sem_later κ W Θ Δ L F (EClose e) TUnit.
  Proof.
    intros Hu HF. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    eapply Erel_close; [done| |exact Hv]; lt_mono.
  Qed.

  Lemma later_select aq1 aq2 (i : bool) W Θ Δ L F e S0 x S1 S2 mt mt' :
    unfoldS S0 = SPlus S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    sem_later κ W Θ Δ L F e (TSess S0 x aq1 mt) →
    sem_later κ W Θ Δ L F (ESel i e) (TSess (if i then S2 else S1) (sel_pt x i) aq2 mt').
  Proof.
    intros Hu HF. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    eapply Erel_select; [done| |exact Hv]; lt_mono.
  Qed.

  Lemma later_branch aq1 W Θ Δ L F e S0 x S1 S2 a1 a2 mt m1 m2 :
    unfoldS S0 = SWith S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    sem_later κ W Θ Δ L F e (TSess S0 x aq1 mt) →
    sem_later κ W Θ Δ L F (EBra e) (TSum (TSess S1 (bra_pt x false) a1 m1) (TSess S2 (bra_pt x true) a2 m2)).
  Proof.
    intros Hu HF. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    eapply Erel_branch; [done| |exact Hv]; lt_mono.
  Qed.

  Lemma later_link W Θ Δ L F e S x a1 a2 mt mt2 :
    sem_later κ W Θ Δ L F e (TProd (TSess S x a1 mt) (TSess (dual S) x‾ a2 mt2)) →
    sem_later κ W Θ Δ L F (ELink e) TUnit.
  Proof. apply later_op; [exact I|]. intros W' j Θv v HW Hv. by eapply Erel_link. Qed.

  Lemma later_spawn W Θ Δ L F e ub lb c aU :
    sem_later κ W Θ Δ L F e (TLolli ub lb c TUnit TUnit aU) →
    sem_later κ W Θ Δ L F (ESpawn e) TUnit.
  Proof. apply later_op; [exact I|]. intros W' j Θv v HW Hv. by eapply Erel_spawn. Qed.


  Lemma later_force W Θ Δ L F e ub c U :
    ub_lt W ub F →
    sem_later κ W Θ Δ L F e (TBox ub c U) →
    sem_later κ W Θ Δ L F (EForce e) U.
  Proof.
    intros Hub. apply later_op; [exact I|]. intros W' j Θv v HW Hv.
    pose proof Hv as Hv'. apply Vrel_box_iff in Hv' as [-> _].
    eapply Erel_force; [|exact Hv]. by eapply ub_lt_mono.
  Qed.

  (** E-Inst-Pt, E-Inst-Sess, E-Inst-Imp: ℰ follows V, and V at a ∀ is
      V at every instance, V at C ⇒ T is V at T where C holds. *)
  Lemma later_instp W Θ Δ L F e m T xs :
    length xs = m → sem_later κ W Θ Δ L F e (TAllP m T) → sem_later κ W Θ Δ L F e (ty_inst xs T).
  Proof.
    intros Hxs He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    eapply Erel_ty_mono; [| |exact He]; [done|]. intros m0 W2 Θ2 v HW2 _ Hv.
    rewrite Vrel_allp_iff in Hv. by apply Hv.
  Qed.

  Lemma later_insts W Θ Δ L F e k T ss :
    length ss = k → Forall contractive ss ∧ Forall sscoped ss →
    sem_later κ W Θ Δ L F e (TAllS k T) → sem_later κ W Θ Δ L F e (sinst_ty (slist ss) T).
  Proof.
    intros Hss Hsc He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    eapply Erel_ty_mono; [| |exact He]; [done|]. intros m0 W2 Θ2 v HW2 _ Hv.
    rewrite Vrel_alls_iff in Hv. by apply Hv.
  Qed.

  Lemma later_instc W Θ Δ L F e lb C T a :
    wholds W C [] → sem_later κ W Θ Δ L F e (TImp lb C T a) → sem_later κ W Θ Δ L F e T.
  Proof.
    intros HC He n W' Θ' γ HW Hd HG. specialize (He n W' Θ' γ HW Hd HG).
    eapply Erel_ty_mono; [| |exact He]; [done|]. intros m0 W2 Θ2 v HW2 _ Hv.
    apply Vrel_imp_iff in Hv as (_ & _ & H). apply H; [apply wext_refl|].
    eapply wholds_mono; [|exact HC]. by eapply wext_trans.
  Qed.

  (** E-Gen-Pt, E-Gen-Sess: an abstraction is a value, and its typings
      at the instances give V at every instance. *)
  Lemma later_genp W Θ Δ L F e m T :
    is_abs e → plain T →
    (∀ xs, length xs = m → sem_later κ W Θ Δ L F e (ty_inst xs T)) →
    sem_later κ W Θ Δ L F e (TAllP m T).
  Proof.
    intros Hab Hp Hbody n W' Θ' γ HW Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vrel_Erel. rewrite Vrel_allp_iff. intros xs Hxs.
    pose proof (Hbody xs Hxs n W' Θ' γ HW Hd HG) as HE.
    apply (Erel_stop κ _ _ _ _ _ _ (proj2 (plain_pinst _ _) Hp) HE). by apply val_irred.
  Qed.

  Lemma later_gens W Θ Δ L F e k T :
    is_abs e → plain T →
    (∀ ss, length ss = k → Forall contractive ss ∧ Forall sscoped ss →
       sem_later κ W Θ Δ L F e (sinst_ty (slist ss) T)) →
    sem_later κ W Θ Δ L F e (TAllS k T).
  Proof.
    intros Hab Hp Hbody n W' Θ' γ HW Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vrel_Erel. rewrite Vrel_alls_iff. intros ss Hss Hsc.
    pose proof (Hbody ss Hss Hsc n W' Θ' γ HW Hd HG) as HE.
    apply (Erel_stop κ _ _ _ _ _ _ (proj2 (plain_sinst _ _) Hp) HE). by apply val_irred.
  Qed.

  (** E-Gen-Imp: the abstraction captures its context, and its typing
      under C gives V at T in every extension where C holds. *)
  Lemma later_genc W Θ Δ L F e lb C T a :
    is_abs e → plain T →
    (lb = LBot ∨ (lenv_bot Δ = false ∧ lbx_le W lb (tenv_heads Θ ∪ lenv_heads Δ))) →
    (∀ W1, W ⊑ W1 → wholds W1 C [] → sem_later κ W1 Θ Δ L F e T) →
    sem_later κ W Θ Δ L F e (TImp lb C T a).
  Proof.
    intros Hab Hp Hlb0 Hbody n W' Θ' γ HW Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vrel_Erel, Vrel_imp_iff. split_and!.
    - done.
    - destruct Hlb0 as [->|[Hb Hlb]]; [done|].
      destruct lb as [| |l]; simpl in Hlb |- *; [| done |].
      + apply senv_heads_empty_iff.
        assert (tenv_heads Θ = ∅ ∧ lenv_heads Δ = ∅) as [H1 H2] by set_solver.
        assert (Θ' = ∅) as ->.
        { apply map_empty. intros o. destruct (Θ' !! o) as [[S x]|] eqn:E; [|done].
          destruct (GrelL_heads κ _ _ _ _ _ _ HG Hb o S x E) as (h0 & Hh & _). set_solver. }
        rewrite map_union_empty. apply senv_heads_empty_iff. by rewrite senv_heads_erase.
      + intros y Hy. apply senv_heads_union in Hy as [Hy|Hy].
        * rewrite senv_heads_erase in Hy. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
        * apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
          destruct (GrelL_heads κ _ _ _ _ _ _ HG Hb o S x Ho) as (h0 & Hh & Hle).
          eapply w_le_trans; [|exact Hle]. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
    - intros W'' HW' HC.
      pose proof (Hbody W'' (wext_trans _ _ _ HW HW') HC n W'' Θ' γ (wext_refl _) Hd
                    (GrelL_mono _ _ _ _ _ _ _ _ HW' HG)) as HE.
      apply (Erel_stop κ _ _ _ _ _ _ Hp HE). by apply val_irred.
  Qed.

End later.

