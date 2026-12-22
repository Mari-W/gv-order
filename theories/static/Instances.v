(** * Threads as closing instances of source terms (experiment no-theta,
      2026-12-20)

      typed_chabs  : Θ ; Γ ; Δ ⊢ t  ⟹  ∅ ; Γ ; Δ ++ L:Θ ⊢ chabs L |Δ| t
      subst_chabs  : (chabs L n t)[L] = t
      typed_ityped : a thread typed over Θ is a closing instance
      p_term       : the P-Term of a thread typed over Θ

    [chabs L n t] replaces every end o of L in t by the variable
    n + i + (binder depth), where i is the place of o in L. A
    derivation over ends Θ becomes one over variables: the ends take the
    places after Δ, each at its type in Θ ([lenv_at]). A split of Θ is
    a split of these places, aging of Θ is aging of them, the heads of Θ
    are their heads, and E-Chan is E-Var. So every thread that P-Term
    accepted over Θ is a closing instance of a source term typed with no
    end of its own ([typed_ityped]), and every derivation of [ptyped] is
    one of [iptyped], the process judgment whose P-Term asks a closing
    instance ([ptyped_iptyped]). Its soundness is [isoundness]
    (static/FundamentalProc.v). *)

From GV Require Export static.Exact.

(** ** Closing instances

    [te_ty te] is the type of an end. [lenv_at os Θ] is the context
    x⃗ : T⃗ that gives the variable i the type that Θ gives the end
    os[i], and [ends_subst os] the closing substitution x_i ↦ os[i].
    [ityped W μ Θ t T c]: t is e[os/x⃗] for a source term e typed over
    lenv_at os Θ with no end of its own, where os lists the ends of Θ
    once each and every credit of Θ lies at most at its tickets. *)
Definition te_ty (te : tentry) : ty := TSess (te_sty te) (te_pt te) (te_cr te) (te_tk te).
Definition lenv_at (os : list cend) (Θ : tenv) : lenv := (λ o, te_ty <$> Θ !! o) <$> os.
Definition ends_subst (os : list cend) (i : nat) : expr :=
  match os !! i with Some o => Chan o | None => EUnit end.
Definition ityped (W : sworld) (μ : mode) (Θ : tenv) (t : expr) (T : ty) (c : fuel) : Prop :=
  ∃ os e, NoDup os ∧ (∀ o, o ∈ os ↔ o ∈ dom Θ) ∧ cr_tk Θ ∧
    typed W μ ∅ hc_empty (lenv_at os Θ) (∅, None) e T c ∧ t = subst (ends_subst os) e.

(** ** Abstracting ends *)

Fixpoint lidx (L : list cend) (o : cend) : option nat :=
  match L with
  | [] => None
  | o' :: L' => if decide (o = o') then Some 0 else S <$> lidx L' o
  end.

Lemma lidx_lookup L : ∀ o i, lidx L o = Some i → L !! i = Some o.
Proof.
  induction L as [|o' L IH]; intros o i H; simpl in H; [done|].
  case_decide; [injection H as <-; by subst|].
  destruct (lidx L o) as [j|] eqn:E; simpl in H; [|done]. injection H as <-. simpl. by apply IH.
Qed.

Lemma lidx_elem L o : o ∈ L → ∃ i, lidx L o = Some i.
Proof.
  induction L as [|o' L IH]; intros Ho; [by apply elem_of_nil in Ho|]. simpl.
  case_decide; [by eexists|]. apply elem_of_cons in Ho as [->|Ho]; [done|].
  destruct (IH Ho) as [i ->]. by eexists.
Qed.

Fixpoint chabs (L : list cend) (n : nat) (e : expr) : expr :=
  match e with
  | Chan o => match lidx L o with Some i => Var (n + i) | None => e end
  | Var _ | EUnit | ENew => e
  | Lam e => Lam (chabs L (S n) e)
  | App e1 e2 => App (chabs L n e1) (chabs L n e2)
  | Pair e1 e2 => Pair (chabs L n e1) (chabs L n e2)
  | LetU e1 e2 => LetU (chabs L n e1) (chabs L n e2)
  | LetP e1 e2 => LetP (chabs L n e1) (chabs L (S (S n)) e2)
  | Inj b e => Inj b (chabs L n e)
  | Case e e1 e2 => Case (chabs L n e) (chabs L (S n) e1) (chabs L (S n) e2)
  | EBox e => EBox (chabs L (S n) e)
  | Op k e => Op k (chabs L n e)
  end.

Lemma chabs_nochan L e : ∀ n, fends e = ∅ → chabs L n e = e.
Proof.
  induction e; intros n H; simpl in *; try done;
    repeat match goal with H : _ ∪ _ = ∅ |- _ => apply empty_union_L in H as [? ?] end;
    try (by rewrite IHe); try (by rewrite IHe1, IHe2); try (by rewrite IHe1, IHe2, IHe3);
    try (exfalso; by apply (non_empty_singleton_L o)).
Qed.

Lemma emap_nochan g e : fends e = ∅ → emap g e = e.
Proof.
  induction e; intros H; simpl in *; try done;
    repeat match goal with H : _ ∪ _ = ∅ |- _ => apply empty_union_L in H as [? ?] end;
    try (by rewrite IHe); try (by rewrite IHe1, IHe2); try (by rewrite IHe1, IHe2, IHe3);
    try (exfalso; by apply (non_empty_singleton_L o)).
Qed.

Lemma is_abs_chabs L n e : is_abs (chabs L n e) = is_abs e.
Proof. destruct e; simpl; try done. by destruct (lidx L o). Qed.

(** The closing substitution undoes the abstraction. *)
Lemma subst_chabs L e : ∀ n σ,
  (∀ x, x < n → σ x = Var x) → (∀ i o, L !! i = Some o → σ (n + i) = Chan o) →
  (∀ x, freevar x e → x < n) → subst σ (chabs L n e) = e.
Proof.
  assert (∀ n σ, (∀ x, x < n → σ x = Var x) → ∀ x, x < S n → up σ x = Var x) as Hup1.
  { intros n σ H [|x] Hx; [done|]. unfold up, scons; simpl. rewrite H; [done|lia]. }
  assert (∀ n σ, (∀ i o, L !! i = Some o → σ (n + i) = Chan o) →
            ∀ i o, L !! i = Some o → up σ (S n + i) = Chan o) as Hup2.
  { intros n σ H i o Hi. unfold up, scons; simpl. by rewrite (H i o Hi). }
  assert (∀ (n : nat) (P : nat → Prop), (∀ x, P (S x) → x < n) → ∀ x, P x → x < S n) as Hfv.
  { intros n P H [|x] Hx; [lia|]. specialize (H x Hx). lia. }
  induction e; intros n σ H1 H2 H3; simpl in *.
  - by apply H1, H3.
  - done.
  - destruct (lidx L o) as [i|] eqn:E; [|done]. simpl. by apply H2, lidx_lookup.
  - f_equal. apply IHe; [by apply Hup1|by apply Hup2|]. apply (Hfv n (λ y, freevar y e)). eauto.
  - f_equal; [apply IHe1|apply IHe2]; eauto.
  - f_equal; [apply IHe1|apply IHe2]; eauto.
  - f_equal; [apply IHe1|apply IHe2]; eauto.
  - f_equal; [apply IHe1; eauto|]. apply IHe2.
    + apply (Hup1 (S n)). by apply Hup1.
    + apply (Hup2 (S n)). by apply Hup2.
    + apply (Hfv (S n) (λ y, freevar y e2)). apply (Hfv n (λ y, freevar (S y) e2)). eauto.
  - f_equal. eauto.
  - f_equal; [apply IHe1; eauto|apply IHe2|apply IHe3];
      try (by apply Hup1); try (by apply Hup2).
    + apply (Hfv n (λ y, freevar y e2)). eauto.
    + apply (Hfv n (λ y, freevar y e3)). eauto.
  - f_equal. apply IHe; [by apply Hup1|by apply Hup2|]. apply (Hfv n (λ y, freevar y e)). eauto.
  - done.
  - f_equal. eauto.
Qed.

(** ** The context of the abstracted ends *)

Section ends_at.
  Implicit Types (L : list cend) (Θ : tenv) (Δ : lenv).

  Lemma lenv_at_cons o L Θ : lenv_at (o :: L) Θ = (te_ty <$> Θ !! o) :: lenv_at L Θ.
  Proof. done. Qed.

  Lemma lenv_at_unl L Δ : lenv_unl Δ → lenv_unl (Δ ++ lenv_at L ∅).
  Proof.
    intros H o Ho. apply elem_of_app in Ho as [Ho|Ho]; [by apply H|left].
    unfold lenv_at in Ho. apply list_elem_of_fmap in Ho as (o' & -> & _). by rewrite lookup_empty.
  Qed.

  Lemma lenv_at_lookup L Θ i o : L !! i = Some o → lenv_at L Θ !! i = Some (te_ty <$> Θ !! o).
  Proof. intros H. unfold lenv_at. by rewrite list_lookup_fmap, H. Qed.

  Lemma lenv_at_empty_lookup L i x : lenv_at L ∅ !! i = Some x → x = None.
  Proof.
    unfold lenv_at. rewrite list_lookup_fmap. destruct (L !! i); simpl; [|done].
    intros [= <-]. by rewrite lookup_empty.
  Qed.

  Lemma lenv_at_only L Δ x T : lenv_only Δ x T → lenv_only (Δ ++ lenv_at L ∅) x T.
  Proof.
    intros [Hx Hy]. assert (x < length Δ) by (by eapply lookup_lt_Some).
    split; [by rewrite lookup_app_l|]. intros y σ Hne Hy'.
    apply lookup_app_Some in Hy' as [Hy'|[_ Hy']]; [by eapply Hy|].
    by apply lenv_at_empty_lookup in Hy'.
  Qed.

  Lemma lenv_at_chan L Δ o te i : NoDup L → lenv_unl Δ → L !! i = Some o →
    lenv_only (Δ ++ lenv_at L {[o := te]}) (length Δ + i) (te_ty te).
  Proof.
    intros Hnd HΔ Hi. split.
    - rewrite lookup_app_r by lia. replace (length Δ + i - length Δ) with i by lia.
      rewrite (lenv_at_lookup _ _ _ _ Hi). by rewrite lookup_singleton_eq.
    - intros y σ Hne Hy. apply lookup_app_Some in Hy as [Hy|[Hl Hy]].
      + assert (Some σ ∈ Δ) as Hin by (by eapply list_elem_of_lookup_2).
        destruct (HΔ _ Hin) as [?|(U & [= <-] & HU)]; done.
      + unfold lenv_at in Hy. rewrite list_lookup_fmap in Hy.
        destruct (L !! (y - length Δ)) as [o'|] eqn:E; simpl in Hy; [|done]. injection Hy as Hy.
        destruct (decide (o' = o)) as [->|Hne'].
        * exfalso. apply Hne. pose proof (NoDup_lookup L _ _ o Hnd E Hi). lia.
        * rewrite lookup_singleton_ne in Hy by congruence. by simpl in Hy.
  Qed.

  Lemma lenv_split_app Δ Δ1 Δ2 Δ' Δ1' Δ2' :
    lenv_split Δ Δ1 Δ2 → lenv_split Δ' Δ1' Δ2' → lenv_split (Δ ++ Δ') (Δ1 ++ Δ1') (Δ2 ++ Δ2').
  Proof. induction 1; intros Hs'; simpl; try constructor; auto. Qed.

  Lemma lenv_split_at L Θ Θ1 Θ2 : tsplit Θ Θ1 Θ2 → lenv_split (lenv_at L Θ) (lenv_at L Θ1) (lenv_at L Θ2).
  Proof.
    intros [Hd ->]. induction L as [|o L IH]; [constructor|]. rewrite !lenv_at_cons.
    destruct (Θ1 !! o) as [e1|] eqn:E1.
    - assert (Θ2 !! o = None) as E2 by (by eapply map_disjoint_Some_l).
      rewrite (lookup_union_Some_l _ _ _ _ E1), E2. by constructor.
    - rewrite lookup_union_r by done. destruct (Θ2 !! o); by constructor.
  Qed.

  Lemma lenv_split_length Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → length Δ1 = length Δ ∧ length Δ2 = length Δ.
  Proof. induction 1; simpl; lia. Qed.

  Lemma lage_length c Δ Δ' : lage c Δ Δ' → length Δ' = length Δ.
  Proof. induction 1; simpl; lia. Qed.

  Lemma lage_app c Δ1 Δ1' Δ2 Δ2' : lage c Δ1 Δ1' → lage c Δ2 Δ2' → lage c (Δ1 ++ Δ2) (Δ1' ++ Δ2').
  Proof. induction 1; intros Hs'; simpl; try constructor; auto. Qed.

  Lemma lage_at L c Θ Θ' : thage c Θ Θ' → lage c (lenv_at L Θ) (lenv_at L Θ').
  Proof.
    intros H. induction L as [|o L IH]; [constructor|]. rewrite !lenv_at_cons. specialize (H o).
    destruct (Θ !! o) as [[S x a m]|], (Θ' !! o) as [[S' x' a' m']|]; simpl in H; try done.
    - destruct H as (-> & -> & -> & [Hc|Hi] & -> & _); constructor; try done.
      + by apply age_sess.
      + by apply age_idle.
    - by constructor.
  Qed.

  Lemma thage_empty c : thage c ∅ ∅.
  Proof. intros o. by rewrite lookup_empty. Qed.

  Lemma lenv_heads_app Δ Δ' : lenv_heads (Δ ++ Δ') = lenv_heads Δ ∪ lenv_heads Δ'.
  Proof. induction Δ as [|[T|] Δ IH]; simpl; rewrite ?IH; set_solver. Qed.

  Lemma lenv_bot_app Δ Δ' : lenv_bot (Δ ++ Δ') = lenv_bot Δ || lenv_bot Δ'.
  Proof. induction Δ as [|[T|] Δ IH]; simpl; rewrite ?IH; [done|by rewrite orb_assoc|done]. Qed.

  Lemma lenv_bot_at L Θ : lenv_bot (lenv_at L Θ) = false.
  Proof. induction L as [|o L IH]; [done|]. rewrite lenv_at_cons. by destruct (Θ !! o). Qed.

  Lemma elem_of_lenv_heads_at L Θ y :
    y ∈ lenv_heads (lenv_at L Θ) ↔ ∃ o e, o ∈ L ∧ Θ !! o = Some e ∧ y = (te_pt e)‾.
  Proof.
    induction L as [|o L IH].
    - simpl. split; [set_solver|]. intros (? & ? & Hn & _). by apply elem_of_nil in Hn.
    - rewrite lenv_at_cons. destruct (Θ !! o) as [e|] eqn:E; simpl.
      + rewrite elem_of_union, elem_of_singleton, IH. split.
        * intros [->|(o' & e' & ? & ? & ->)]; [exists o, e; split_and!; [apply elem_of_cons; by left|done|done]|exists o', e'; split_and!; [apply elem_of_cons; by right|done|done]].
        * intros (o' & e' & Ho & He & ->). apply elem_of_cons in Ho as [->|Ho]; [left; congruence|right; eauto].
      + rewrite IH. split.
        * intros (o' & e' & ? & ? & ->). exists o', e'. split_and!; [apply elem_of_cons; by right|done|done].
        * intros (o' & e' & Ho & He & ->). apply elem_of_cons in Ho as [->|Ho]; [congruence|eauto].
  Qed.

  Lemma heads_at L Θ Δ : (∀ o, o ∈ dom Θ → o ∈ L) →
    tenv_heads ∅ ∪ lenv_heads (Δ ++ lenv_at L Θ) = tenv_heads Θ ∪ lenv_heads Δ.
  Proof.
    intros HL. apply set_eq. intros y. rewrite lenv_heads_app, !elem_of_union, elem_of_lenv_heads_at, !elem_of_tenv_heads.
    split.
    - intros [(o & e & He & _)|[Hy|(o & e & _ & He & ->)]]; [by rewrite lookup_empty in He|by right|left; eauto].
    - intros [(o & e & He & ->)|Hy]; [|by right; left]. right; right. exists o, e.
      split_and!; [|done|done]. apply HL. by eapply elem_of_dom_2.
  Qed.

  Lemma bot_at L Θ Δ : lenv_bot (Δ ++ lenv_at L Θ) = lenv_bot Δ.
  Proof. by rewrite lenv_bot_app, lenv_bot_at, orb_false_r. Qed.

  Lemma lenv_at_pinst σ L Θ : lenv_pinst σ (lenv_at L Θ) = lenv_at L (tenv_pinst σ Θ).
  Proof.
    unfold lenv_pinst, lenv_at, tenv_pinst. rewrite <-list_fmap_compose. apply list_fmap_ext.
    intros _ o _. simpl. rewrite lookup_fmap. by destruct (Θ !! o).
  Qed.

  Lemma lenv_pinst_app σ Δ Δ' : lenv_pinst σ (Δ ++ Δ') = lenv_pinst σ Δ ++ lenv_pinst σ Δ'.
  Proof. unfold lenv_pinst. by rewrite fmap_app. Qed.

  Lemma tenv_pinst_empty σ : tenv_pinst σ ∅ = ∅.
  Proof. apply fmap_empty. Qed.

  Lemma dom_tenv_pinst σ Θ : dom (tenv_pinst σ Θ) = dom Θ.
  Proof. unfold tenv_pinst. by rewrite dom_fmap_L. Qed.

  Lemma length_lenv_pinst σ Δ : length (lenv_pinst σ Δ) = length Δ.
  Proof. unfold lenv_pinst. by rewrite length_fmap. Qed.

  Lemma pinst_at σ L Θ Δ :
    lenv_pinst σ (Δ ++ lenv_at L Θ) = lenv_pinst σ Δ ++ lenv_at L (tenv_pinst σ Θ).
  Proof. by rewrite lenv_pinst_app, lenv_at_pinst. Qed.

  Lemma insert_at i T σ L Θ Δ : i < length Δ →
    <[i := T]> (lenv_pinst σ (Δ ++ lenv_at L Θ)) = <[i := T]> (lenv_pinst σ Δ) ++ lenv_at L (tenv_pinst σ Θ).
  Proof. intros Hi. rewrite pinst_at. apply insert_app_l. by rewrite length_lenv_pinst. Qed.
End ends_at.

(** ** Abstracting a derivation *)

Local Ltac dom_sub :=
  let o := fresh "o" in let Ho := fresh "Ho" in
  intros o Ho; match goal with H : ∀ o, o ∈ dom _ → o ∈ _ |- _ => apply H end;
  repeat match goal with
    | Hs : tsplit _ _ _ |- _ => let Hd := fresh in pose proof (proj2 Hs) as Hd; clear Hs; subst
    | Ha : thage _ _ _ |- _ => let Hd := fresh in pose proof (thage_dom _ _ _ Ha) as Hd; clear Ha
    end;
  rewrite ?dom_tenv_pinst, ?dom_union_L in *; set_solver.

Theorem typed_chabs W μ Θ Γ Δ F e T c :
  typed W μ Θ Γ Δ F e T c → ∀ L, NoDup L → (∀ o, o ∈ dom Θ → o ∈ L) →
  typed W μ ∅ Γ (Δ ++ lenv_at L Θ) F (chabs L (length Δ) e) T c.
Proof.
  induction 1 as
    [Γ Δ F HΔ
    |Γ Δ F x T HΔ
    |Γ Δ F o S x a m HΔ Ha
    |Θ Θh Γ Δ Δh F e T U ub lb c a c' Hlb Hth Hlg HT He IH Hc
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 T2 Hs Hls Hub He1 IH1 Hth Hlg He2 IH2 HcrT Hc
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 Hs Hls He1 IH1 Hth Hlg He2 IH2 Hta
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 Hs Hls He1 IH1 Hth Hlg He2 IH2
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 Hs Hls He1 IH1 Hth Hlg He2 IH2
    |i Θ Γ Δ F e T U c HT He IH
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 Hs Hls He IH Hth Hlg He1 IH1 He2 IH2
    |Γ Δ F e ub c U c' HΔ HU He IH Hc
    |Θ Γ Δ F e ub c U c0 Hub He IH
    |Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 Hu Hp Hb Hub He IH Hta HcrT
    |Θ Γ Δ F e S0 x m T S a mS c0 Hu Hp Hub He IH
    |Θ Γ Δ F e S0 x a mS c0 Hu Hub He IH
    |i Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub He IH
    |Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub He IH
    |Θ Γ Δ F e S x a1 m1 a2 m2 c0 He IH Hl1 Hl2 Hlh
    |Θ Γ Δ F e S0 x a mS c0 Hid He IH
    |Θ Γ Δ F e ub lb c' a c0 He IH
    |Γ Δ F C S m1 m2 HΔ Hok Hp Hf1 Hf2 HS
    |Γ Δ F y S m1 m2 HΔ Hp Hf1 Hf2 HS
    |Θ Γ Δ F e T T' c He IH Hq Hct
    |Θ Γ Δ F e m T xs c Hm He IH
    |Θ Γ Δ F e i T0 m C T U c Hi Hex Hu He IH
    |Θ Γ Δ F e m T xs c Hm He IH
    |Θ Γ Δ F e k T ss c Hk Hss He IH
    |Θ Γ Δ F e lb C T a c HC He IH
    |Θ Γ Δ F e m T c Hab He IH
    |Θ Γ Δ F e k T c Hab HT He IH
    |Θ Θh Γ Δ Δh F e lb C T a c Hab Hlb Hth Hlg He IH
    |Γ Δ F e T c HΔ HT He IH
    |Θ Γ Δ F e lb C T c HC Hlb He IH];
    intros L Hnd HL; cbn [chabs].
  - (* E-Unit *) apply e_unit. by apply lenv_at_unl.
  - (* E-Var *) apply e_var. by apply lenv_at_only.
  - (* E-Chan *)
    assert (o ∈ L) as HoL by (apply HL; rewrite dom_singleton_L; set_solver).
    destruct (lidx_elem L o HoL) as [i Hi]. rewrite Hi.
    apply (e_var W μ Γ _ F _ (te_ty (TE S x a m))). apply lenv_at_chan; [done|done|by apply lidx_lookup].
  - (* E-Abs *)
    pose proof (lage_length _ _ _ Hlg) as Hlen.
    eapply (e_abs W μ ∅ ∅ Γ _ (Δh ++ lenv_at L Θh)); [| |by apply lage_app; [|apply lage_at]|done| |exact Hc].
    + rewrite heads_at, bot_at by done. exact Hlb.
    + apply thage_empty.
    + rewrite <-Hlen. exact (IH L Hnd ltac:(dom_sub)).
  - (* E-App *)
    destruct (lenv_split_length _ _ _ Hls) as [Hl1 Hl2]. pose proof (lage_length _ _ _ Hlg) as Hl2'.
    eapply (e_app W μ ∅ ∅ ∅ ∅ Γ _ (Δ1 ++ lenv_at L Θ1) (Δ2 ++ lenv_at L Θ2) (Δ2' ++ lenv_at L Θ2'));
      [split; [apply map_disjoint_empty_l|by rewrite map_union_empty]
      |by apply lenv_split_app; [|apply lenv_split_at]|done| |by apply thage_empty|by apply lage_app; [|apply lage_at]| |done|done].
    + rewrite heads_at, bot_at by dom_sub. rewrite <-Hl1. exact (IH1 L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH2 L Hnd ltac:(dom_sub)).
  - (* E-Pair *)
    destruct (lenv_split_length _ _ _ Hls) as [Hl1 Hl2]. pose proof (lage_length _ _ _ Hlg) as Hl2'.
    eapply (e_pair W μ ∅ ∅ ∅ ∅ Γ _ (Δ1 ++ lenv_at L Θ1) (Δ2 ++ lenv_at L Θ2) (Δ2' ++ lenv_at L Θ2'));
      [split; [apply map_disjoint_empty_l|by rewrite map_union_empty]
      |by apply lenv_split_app; [|apply lenv_split_at]| |by apply thage_empty|by apply lage_app; [|apply lage_at]| |done].
    + rewrite heads_at, bot_at by dom_sub. rewrite <-Hl1. exact (IH1 L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH2 L Hnd ltac:(dom_sub)).
  - (* E-LetU *)
    destruct (lenv_split_length _ _ _ Hls) as [Hl1 Hl2]. pose proof (lage_length _ _ _ Hlg) as Hl2'.
    eapply (e_letu W μ ∅ ∅ ∅ ∅ Γ _ (Δ1 ++ lenv_at L Θ1) (Δ2 ++ lenv_at L Θ2) (Δ2' ++ lenv_at L Θ2'));
      [split; [apply map_disjoint_empty_l|by rewrite map_union_empty]
      |by apply lenv_split_app; [|apply lenv_split_at]| |by apply thage_empty|by apply lage_app; [|apply lage_at]|].
    + rewrite heads_at, bot_at by dom_sub. rewrite <-Hl1. exact (IH1 L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH2 L Hnd ltac:(dom_sub)).
  - (* E-LetP *)
    destruct (lenv_split_length _ _ _ Hls) as [Hl1 Hl2]. pose proof (lage_length _ _ _ Hlg) as Hl2'.
    eapply (e_letp W μ ∅ ∅ ∅ ∅ Γ _ (Δ1 ++ lenv_at L Θ1) (Δ2 ++ lenv_at L Θ2) (Δ2' ++ lenv_at L Θ2'));
      [split; [apply map_disjoint_empty_l|by rewrite map_union_empty]
      |by apply lenv_split_app; [|apply lenv_split_at]| |by apply thage_empty|by apply lage_app; [|apply lage_at]|].
    + rewrite heads_at, bot_at by dom_sub. rewrite <-Hl1. exact (IH1 L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH2 L Hnd ltac:(dom_sub)).
  - (* E-Inj *) apply e_inj; [done|]. exact (IH L Hnd HL).
  - (* E-Case *)
    destruct (lenv_split_length _ _ _ Hls) as [Hl1 Hl2]. pose proof (lage_length _ _ _ Hlg) as Hl2'.
    eapply (e_case W μ ∅ ∅ ∅ ∅ Γ _ (Δ1 ++ lenv_at L Θ1) (Δ2 ++ lenv_at L Θ2) (Δ2' ++ lenv_at L Θ2'));
      [split; [apply map_disjoint_empty_l|by rewrite map_union_empty]
      |by apply lenv_split_app; [|apply lenv_split_at]| |by apply thage_empty|by apply lage_app; [|apply lage_at]| |].
    + rewrite heads_at, bot_at by dom_sub. rewrite <-Hl1. exact (IH L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH1 L Hnd ltac:(dom_sub)).
    + rewrite <-Hl2, <-Hl2'. exact (IH2 L Hnd ltac:(dom_sub)).
  - (* E-Box *)
    eapply e_box; [by apply lenv_at_unl|done| |exact Hc]. exact (IH L Hnd HL).
  - (* E-Force *) eapply e_force; [exact Hub|]. exact (IH L Hnd HL).
  - (* E-Send *) eapply e_send; [exact Hu|exact Hp|exact Hb|exact Hub|exact (IH L Hnd HL)|exact Hta|exact HcrT].
  - (* E-Recv *) eapply e_recv; [exact Hu|exact Hp|exact Hub|exact (IH L Hnd HL)].
  - (* E-Close *) eapply e_close; [exact Hu|exact Hub|exact (IH L Hnd HL)].
  - (* E-Select *) eapply e_select; [exact Hu|exact Hub|exact (IH L Hnd HL)].
  - (* E-Branch *) eapply e_branch; [exact Hu|exact Hub|exact (IH L Hnd HL)].
  - (* E-Link *) eapply e_link; [exact (IH L Hnd HL)|exact Hl1|exact Hl2|exact Hlh].
  - (* E-Discard *) eapply e_discard; [exact Hid|exact (IH L Hnd HL)].
  - (* E-Spawn *) eapply e_spawn. exact (IH L Hnd HL).
  - (* E-New *) apply e_new; try done. by apply lenv_at_unl.
  - (* E-New-At *) apply e_new_at; try done. by apply lenv_at_unl.
  - (* E-Eqv *) eapply e_eqv; [exact (IH L Hnd HL)|exact Hq|exact Hct].
  - (* E-Pack *) eapply e_pack; [exact Hm|exact (IH L Hnd HL)].
  - (* E-Open *)
    assert (i < length Δ) as Hil by (by eapply lookup_lt_Some).
    eapply (e_open W μ ∅ Γ _ F _ i T0 m C T U c); [by rewrite lookup_app_l|exact Hex|exact Hu|].
    rewrite tenv_pinst_empty, insert_at by done.
    pose proof (IH L Hnd ltac:(dom_sub)) as IH'.
    rewrite length_insert, length_lenv_pinst in IH'. exact IH'.
  - (* E-Inst-Pt *) eapply e_instp; [exact Hm|exact (IH L Hnd HL)].
  - (* E-Inst-Sess *) eapply e_insts; [exact Hk|exact Hss|exact (IH L Hnd HL)].
  - (* E-Inst-Imp *) eapply e_instc; [exact HC|exact (IH L Hnd HL)].
  - (* E-Gen-Pt *)
    apply e_genp; [by rewrite is_abs_chabs|]. rewrite tenv_pinst_empty, pinst_at.
    pose proof (IH L Hnd ltac:(dom_sub)) as IH'. rewrite length_lenv_pinst in IH'. exact IH'.
  - (* E-Gen-Sess *)
    apply e_gens; [by rewrite is_abs_chabs|done|]. intros ss Hss Hsi. exact (IH ss Hss Hsi L Hnd HL).
  - (* E-Gen-Imp *)
    pose proof (lage_length _ _ _ Hlg) as Hlen.
    eapply (e_genc W μ ∅ ∅ Γ _ (Δh ++ lenv_at L Θh)); [by rewrite is_abs_chabs| |apply thage_empty
      |by apply lage_app; [|apply lage_at]|].
    + rewrite heads_at, bot_at by done. exact Hlb.
    + rewrite tenv_pinst_empty, pinst_at.
      pose proof (IH L Hnd ltac:(dom_sub)) as IH'. rewrite length_lenv_pinst, Hlen in IH'. exact IH'.
  - (* E-Rec *)
    destruct (typed_tfacts _ _ _ _ _ _ _ _ _ He) as [Hf _]. rewrite dom_empty_L in Hf. simpl in Hf.
    rewrite fends_rename in Hf. rewrite !chabs_nochan by (by rewrite ?fends_rename).
    apply e_rec; [by apply lenv_at_unl|done|].
    pose proof (IH L Hnd HL) as IH'. cbn [chabs] in IH'. rewrite chabs_nochan in IH' by (by rewrite fends_rename).
    exact IH'.
  - (* E-Conj *) eapply e_conj; [exact HC|exact Hlb|exact (IH L Hnd HL)].
Qed.

(** ** The earlier P-Term gives a closing instance *)
Lemma typed_ityped W μ Θ t T c :
  typed W μ Θ hc_empty [] (∅, None) t T c → ityped W μ Θ t T c.
Proof.
  intros H. exists (elements (dom Θ)), (chabs (elements (dom Θ)) 0 t). split_and!.
  - apply NoDup_elements.
  - intros o. apply elem_of_elements.
  - exact (typed_cr_tk _ _ _ _ _ _ _ _ _ H).
  - exact (typed_chabs _ _ _ _ _ _ _ _ _ H _ (NoDup_elements _) (λ o Ho, proj2 (elem_of_elements _ _) Ho)).
  - symmetry. apply subst_chabs.
    + intros x Hx. lia.
    + intros i o Hi. unfold ends_subst. simpl. by rewrite Hi.
    + intros x Hx. destruct (typed_tfacts _ _ _ _ _ _ _ _ _ H) as [_ [Hv _]].
      destruct (Hv x Hx) as [σ Hσ]. by rewrite lookup_nil in Hσ.
Qed.

(** ** Process typing with instance P-Term

    [iptyped] is [ptyped] with the premise of P-Term a closing instance
    ([ityped]) in place of a typing over the ends Θ. *)
Inductive iptyped (μ : mode) (η : iann) : sworld → senv → proc → ty → Prop :=
  | ip_term W Σ ΘB C0 t T c :
      tfree T →
      (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
      (∀ o e, Σ !! o = Some e → scontr e.1) →
      (∀ c, c ∈ C0 → ∃ S x m m', tpair m m' ∧ tfin μ m ∧ tfin μ m' ∧ scontr S ∧
         ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) →
      (∀ o, o ∈ dom Σ → tfin μ (η o).2) →
      ityped W μ (tenv_ofk η Σ ∪ ΘB) t T c →
      wok μ W →
      iptyped μ η W Σ (C0, {[+ t +]}) T
  | ip_connect W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T :
      iptyped μ η W1 (Σ1 ∪ ΣC) (C1, E1) T →
      iptyped μ η W2 (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit →
      chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
      C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
      (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
      wok_overlap μ W1 W2 →
      iptyped μ η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.

Theorem ptyped_iptyped N η W Σ p T : ptyped N η W Σ p T → iptyped N η W Σ p T.
Proof.
  induction 1 as [W Σ ΘB C0 t T c HT HB HC Hp Hc HC0 Hle Ht HW|]; [|eapply ip_connect; eauto].
  eapply ip_term; try done. by apply typed_ityped.
Qed.

Lemma iptyped_wf N η W Σ p T : iptyped N η W Σ p T → wok N W.
Proof. induction 1; [done|by apply wok_join_overlap]. Qed.

Lemma iptyped_tfree N η W Σ p T : iptyped N η W Σ p T → tfree T.
Proof. induction 1; auto. Qed.

Lemma iptyped_pfree N η W Σ p T : iptyped N η W Σ p T → pfree Σ.
Proof. induction 1; [done|eauto using pfree_join]. Qed.

Lemma iptyped_chans N η W Σ p T : iptyped N η W Σ p T → p.1 ## chans_of Σ.
Proof.
  induction 1 as [|? ? ? ? ? ? ? ? ? ? _ IH1 _ IH2 ? ? ? ? ? ? ?];
    simpl in *; [done|..]; rewrite !chans_of_union in *; set_solver.
Qed.
