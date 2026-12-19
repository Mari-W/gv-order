(** * e versus let x = e in x (fx-open, 2026-11-22)

    [let_intro]: e : T gives let x = e in x : T, at the same bound N,
    world W, contexts and cost.

    The converse fails. [let_var_counter]: a forced box whose result is
    the existential ∃ι. Unit types let x = force f in x at Unit, because
    the let opens x and reads the body. The term force f itself types
    only at existentials ([force_types_ex]). E-Open opens an entry of Δ,
    the let puts the value of e there, and no rule opens the result of a
    term that is no variable.

    [let_elim] is what holds, over a Δ with no existential entry and a
    world with facts at constant bases. A derivation of the let gives
    e : T1 at the same contexts and at most the same cost, together
    with the use of x : T1 and ∗ : T2 that builds T. When T1 is no
    existential, e : T itself follows, at most at the cost of the let.
    The proof inverts the derivation through E-Eqv and E-Pack. Over such
    a Δ no E-Open applies outside, the pair ⟨e, ∗⟩ ends with E-Pair
    under E-Eqv, and the use of x is E-Var followed by E-Eqv and E-Pack,
    whose steps apply to e ([inv_var_transfer], static/Inversion.v). The
    continuation may open ∗ : ∃ιs. C. U and use x under C. The unit
    packs at witnesses of C, and the point substitution lemma
    ([typed_open_inst], static/PointSubstTyped.v) brings the use of x
    back to Γ ([inv_cont_ex]). The remaining hypothesis on T1 is the
    counterexample: there T1 is ∃ι. Unit and the continuation opens x. *)

From GV Require Export static.Inversion static.Sinst static.PointSubstTyped.

(** ** Helpers *)

Local Abbreviation lnone Δ := ((λ _ : option ty, None) <$> Δ).

Lemma lsplit_all' Δ : lenv_split Δ Δ (lnone Δ).
Proof. induction Δ as [|[σ|] Δ IH]; simpl; constructor; done. Qed.

Lemma lnone_lookup' (Δ : lenv) (y : nat) (σ : ty) : lnone Δ !! y = Some (Some σ) → False.
Proof. revert y. induction Δ as [|o Δ IH]; intros [|y]; simpl; [done|done|congruence|apply IH]. Qed.

Lemma lheads_lnone' Δ : lenv_heads (lnone Δ) = ∅.
Proof. by induction Δ. Qed.

Lemma lbot_lnone' Δ : lenv_bot (lnone Δ) = false.
Proof. by induction Δ. Qed.

Lemma lage_lnone' c Δ : lage c (lnone Δ) (lnone Δ).
Proof. induction Δ; simpl; constructor; done. Qed.

Lemma tsplit_l' Θ : tsplit Θ Θ ∅.
Proof. split; [apply map_disjoint_empty_r|by rewrite map_union_empty]. Qed.

Lemma thage_nil' c : thage c ∅ ∅.
Proof. intros o. by rewrite lookup_empty. Qed.

Lemma sf_unionb_nil F : sf_unionb F ∅ false = F.
Proof. destruct F as [X o]. unfold sf_unionb. simpl. f_equal. set_solver. Qed.

Lemma tenv_heads_empty' : tenv_heads ∅ = ∅.
Proof. apply set_eq. intros y. rewrite elem_of_tenv_heads. setoid_rewrite lookup_empty. set_solver. Qed.

Lemma fle_fadd_l a b : fle a (fadd a b) ∨ b = None.
Proof. destruct a, b; simpl; auto with lia. Qed.

Lemma fle_fadd_l' a b : fle a (fadd a b).
Proof. destruct a, b; simpl; lia. Qed.

Lemma fle_fadd_r' a b : fle b (fadd a b).
Proof. destruct a, b; simpl; lia. Qed.

(** ** let x = e in x from e *)

Theorem let_intro W N Θ Γ Δ F e T c :
  typed W N Θ Γ Δ F e T c → typed W N Θ Γ Δ F (ELet e (Var 0)) T c.
Proof.
  intros H. rewrite <-(fadd_0_r' c).
  eapply (e_let W N Θ Θ ∅ ∅ Γ Δ Δ (lnone Δ) (lnone Δ)); [apply tsplit_l'|apply lsplit_all'| |apply thage_nil'
    |apply lage_lnone'|].
  - by rewrite tenv_heads_empty', lheads_lnone', lbot_lnone', (left_id_L ∅ (∪)), sf_unionb_nil.
  - apply e_var. split; [done|]. intros [|y] σ' Hne Hy; [done|]. by destruct (lnone_lookup' _ _ _ Hy).
Qed.

(** ** Facts about contexts *)

Lemma lenv_split_inv Δ Δ1 Δ2 j σ :
  lenv_split Δ Δ1 Δ2 → Δ !! j = Some (Some σ) →
  Δ1 !! j = Some (Some σ) ∨ Δ2 !! j = Some (Some σ).
Proof.
  intros H. revert j. induction H as [|Δ Δ1 Δ2 _ IH|σ' Δ Δ1 Δ2 _ IH|σ' Δ Δ1 Δ2 _ IH|U Δ Δ1 Δ2 _ _ IH];
    intros [|j]; simpl; try done; try (by apply IH); intros [= ->]; auto.
Qed.

Lemma lenv_split_noex_l Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → lenv_noex Δ → lenv_noex Δ1.
Proof. intros Hs Hn i T Hi. apply (Hn i). by eapply lenv_split_sub_l. Qed.

Lemma lenv_split_contr_l Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → lenv_contr Δ → lenv_contr Δ1.
Proof. intros Hs Hn i T Hi. apply (Hn i). by eapply lenv_split_sub_l. Qed.

Lemma tsplit_contr_l Θ Θ1 Θ2 : tsplit Θ Θ1 Θ2 → tenv_contr Θ → tenv_contr Θ1.
Proof. intros [Hd ->] H o e Ho. apply (H o). by apply lookup_union_Some_l. Qed.

Definition lenv_unl' (Δ : lenv) : Prop := ∀ j σ, Δ !! j = Some (Some σ) → unlimited σ.

Lemma lenv_heads_unl Δ : lenv_unl' Δ → lenv_heads Δ = ∅.
Proof.
  induction Δ as [|[σ|] Δ IH]; intros H; simpl; [done| |by apply IH; intros j; apply (H (S j))].
  rewrite unlimited_heads by (by apply (H 0)). rewrite IH; [set_solver|]. intros j. apply (H (S j)).
Qed.

Lemma lenv_bot_unl Δ : lenv_unl' Δ → lenv_bot Δ = false.
Proof.
  induction Δ as [|[σ|] Δ IH]; intros H; simpl; [done| |by apply IH; intros j; apply (H (S j))].
  rewrite unlimited_hbot by (by apply (H 0)). apply IH. intros j. apply (H (S j)).
Qed.

Lemma lenv_wk_split Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → lenv_unl' Δ2 → lenv_wk Δ1 Δ.
Proof.
  induction 1 as [|Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|U Δ Δ1 Δ2 _ _ IH]; intros H.
  - constructor.
  - constructor. apply IH. intros j. apply (H (S j)).
  - constructor. apply IH. intros j. apply (H (S j)).
  - apply lwk_drop; [by apply (H 0)|]. apply IH. intros j. apply (H (S j)).
  - constructor. apply IH. intros j. apply (H (S j)).
Qed.

Lemma thage_empty_r c Θ Θ' : thage c Θ Θ' → Θ' = ∅ → Θ = ∅.
Proof.
  intros H ->. apply map_eq. intros o. specialize (H o). rewrite lookup_empty in H |- *.
  by destruct (Θ !! o).
Qed.

Lemma lage_unl_back c Δ Δ' : lage c Δ Δ' → lenv_unl' Δ' → lenv_unl' Δ.
Proof.
  intros Ha%lage_Forall2 H j σ Hj. destruct (Forall2_orel_l _ _ _ _ _ Ha Hj) as (σ' & Hj' & Hag).
  eapply tage_unl_r; [exact Hag|]. by apply (H j).
Qed.

Lemma tage_is_ex c T T' : tage c T T' → is_ex T' ↔ is_ex T.
Proof. destruct 1; done. Qed.

Lemma lage_noex c Δ Δ' : lage c Δ Δ' → lenv_noex Δ → lenv_noex Δ'.
Proof.
  intros Ha%lage_Forall2 H j σ' Hj. destruct (Forall2_orel_r _ _ _ _ _ Ha Hj) as (σ & Hj0 & Hag).
  rewrite (tage_is_ex _ _ _ Hag). exact (H j σ Hj0).
Qed.

Lemma lenv_noex_unl Δ : lenv_unl' Δ → lenv_noex Δ.
Proof. intros H j σ Hj. specialize (H j σ Hj). destruct σ; simpl in *; tauto. Qed.

(** ** The use of x and ∗

    The continuation of the let is let ∗ = u in x over Δ = u : T2,
    x : T1, Δc. It holds no end, and every entry of Δc is unlimited,
    whatever E-Open does to T1 and T2. *)

Section cont.
  Context (W : sworld) (N : mode).

  Lemma inv_cont Θ Γ T2 T1 Δc F T c :
    typed W N Θ Γ (Some T2 :: Some T1 :: Δc) F (LetU (Var 0) (Var 1)) T c →
    Θ = ∅ ∧ lenv_unl' Δc.
  Proof.
    intros H. apply inv_letu in H as (Θ' & Γ' & Δ' & F' & Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & T' & c1 & c2
      & Ho & Hs & Hl & H1 & Ha & Hla & H2).
    destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H1) as (HΘ1 & _ & Hu1).
    destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H2) as (HΘ2 & _ & Hu2).
    split.
    - apply (opened_tenv_empty _ _ _ _ _ _ _ _ _ Ho). destruct Hs as [_ ->].
      rewrite HΘ1, (thage_empty_r _ _ _ Ha HΘ2). by rewrite map_union_empty.
    - intros j σ Hj. apply (opened_unl_back _ _ _ _ _ _ _ _ _ Ho (S (S j))); [|done].
      intros σ' Hj'. destruct (lenv_split_inv _ _ _ _ _ Hl Hj') as [Hj1|Hj2].
      + by apply (Hu1 (S (S j))).
      + apply lage_Forall2 in Hla. destruct (Forall2_orel_l _ _ _ _ _ Hla Hj2) as (σ'' & Hj'' & Hag).
        eapply tage_unl_r; [exact Hag|]. by apply (Hu2 (S (S j))).
  Qed.

  (** Over a Δ with no existential entry the use of x is a derivation of
      x at T over the aged context of the second premise of E-LetU. *)
  Lemma inv_cont_noex Θ Γ T2 T1 Δc F T c :
    typed W N Θ Γ (Some T2 :: Some T1 :: Δc) F (LetU (Var 0) (Var 1)) T c →
    lenv_noex (Some T2 :: Some T1 :: Δc) →
    ∃ Δb' T1' cv, Δb' !! 1 = Some (Some T1') ∧ tage (Some 0) T1 T1' ∧ lenv_noex Δb' ∧
      typed W N ∅ Γ Δb' F (Var 1) T cv ∧ fle cv c.
  Proof.
    remember (LetU (Var 0) (Var 1)) as e0 eqn:He. remember (Some T2 :: Some T1 :: Δc) as Δ0 eqn:HΔ.
    induction 1; try discriminate; try (match goal with Hg : Is_true (is_abs ?x), He0 : ?x = _ |- _ => rewrite He0 in Hg; exact (False_ind _ Hg) end); intros Hn.
    - injection He as -> ->. subst Δ.
      destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H1) as (_ & _ & _).
      destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H4) as (HΘ2 & (T0 & H0b) & _).
      apply lage_Forall2 in H3 as Hla. destruct (Forall2_orel_r _ _ _ _ _ Hla H0b) as (A & HA & Hag).
      assert (A = T1) as ->.
      { pose proof (lenv_split_sub_r _ _ _ _ _ H0 HA) as E. simpl in E. congruence. }
      assert (c1 = Some 0) as -> by (eapply typed_leaf_cost; [exact H1|done]).
      subst Θ2'. exists Δ2', T0, c2. split_and!; [done|done| |exact H4|apply fle_fadd_r'].
      apply (lage_noex _ _ _ H3). intros j σ Hj. apply (Hn j). by eapply lenv_split_sub_r.
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_eqv; [exact Hv|exact H0|exact H1].
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_pack; [exact H|exact Hv].
    - exfalso. subst Δ. exact (Hn _ _ H (ex_open_is_ex _ _ _ _ H0)).
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_instp; [exact H|exact Hv].
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_insts; [exact H|exact H0|exact Hv].
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_instc; [exact H|exact Hv].
    - destruct (IHtyped He HΔ Hn) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
      exists Δb', T1', cv. split_and!; [done|done|done| |done].
      eapply e_conj; [exact H|exact H0|exact Hv].
  Qed.
End cont.

(** ** The pair ⟨e1, e2⟩ at a product

    Over a Δ with no existential entry, a derivation of a pair at
    T1 × T2 is E-Pair under E-Eqv. When e2 is a value form, which costs
    0 ([typed_leaf_cost]), E-Pair ages T1 by 0, so e1 types at T1. *)

Lemma inv_pair_prod W N Θ Γ Δ F e1 e2 U c :
  typed W N Θ Γ Δ F (Pair e1 e2) U c → leaf_val e2 → lenv_noex Δ → tenv_contr Θ → lenv_contr Δ →
  ∀ A B, U = TProd A B →
  ∃ Θ1 Θ2 Θ2' Δ1 Δ2 Δ2' T2 c1 c2,
    tsplit Θ Θ1 Θ2 ∧ lenv_split Δ Δ1 Δ2 ∧
    typed W N Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 A c1 ∧
    thage c1 Θ2 Θ2' ∧ lage c1 Δ2 Δ2' ∧
    typed W N Θ2' Γ Δ2' (sf_unionb F (heads T2) (hbot T2)) e2 B c2 ∧ fle c1 c.
Proof.
  intros H. remember (Pair e1 e2) as e0 eqn:He. induction H; try discriminate; try (match goal with Hg : Is_true (is_abs ?x), He0 : ?x = _ |- _ => rewrite He0 in Hg; exact (False_ind _ Hg) end); intros Hv Hn HcΘ HcΔ A B HU.
  - injection He as -> ->. injection HU as <- <-.
    assert (c2 = Some 0) as -> by (eapply typed_leaf_cost; [exact H4|done]).
    match goal with Hg : tage (Some 0) _ _ |- _ => apply tage_0_eq in Hg as -> end.
    exists Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', T1, c1, (Some 0). split_and!; try done.
    apply fle_fadd_l'.
  - subst T'. destruct T; unfold teq in H0; simpl in H0; try contradiction.
    destruct H0 as [HA HB].
    destruct (IHtyped He Hv Hn HcΘ HcΔ _ _ eq_refl)
      as (Θ1 & Θ2 & Θ2' & Δ1 & Δ2 & Δ2' & Tb & c1 & c2 & Hs & Hl & Hy1 & Ha & Hla & Hy2 & Hc).
    assert (tcontr (TProd A B)) as Hct.
    { eapply typed_scontr; [|done|done]. eapply e_eqv; [eassumption|split; eassumption|eassumption]. }
    cbn [tcontr] in Hct. apply Is_true_andb in Hct as [HcA HcB].
    exists Θ1, Θ2, Θ2', Δ1, Δ2, Δ2', Tb, c1, c2. split_and!; try done.
    + eapply e_eqv; [exact Hy1|exact HA|by intros _].
    + eapply e_eqv; [exact Hy2|exact HB|by intros _].
  - exfalso. exact (Hn _ _ H (ex_open_is_ex _ _ _ _ H0)).
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
Qed.

(** ** The unit at an existential, and an opened ∗

    A unit at ∃ιs. C. U packs at witnesses xs at which C holds
    ([unit_ex_wit]). E-Eqv keeps the witnesses. So when the
    continuation opens ∗ : ∃ιs. C. U, the opened derivation instantiates
    back at xs ([typed_open_inst], static/PointSubstTyped.v), and the
    use of x comes back to Γ, by induction on the existential layers
    of the type of ∗ ([inv_cont_ex]). *)

Fixpoint ex_depth (T : ty) : nat := match T with TExP _ U | TAnd _ _ U => S (ex_depth U) | _ => 0 end.

Lemma ex_depth_open T0 m C T : ex_open T0 m C T → ex_depth T < ex_depth T0.
Proof. destruct 1; simpl; lia. Qed.

Lemma ty_inst_nil T : ty_inst [] T = T.
Proof.
  unfold ty_inst. rewrite <-(pinst_ty_pvar T) at 2. apply pinst_ty_ext. intros a.
  unfold plist. simpl. f_equal. lia.
Qed.

Lemma ex_depth_pinst σ T : ex_depth (pinst_ty σ T) = ex_depth T.
Proof. revert σ. induction T; intros σ; simpl; auto. Qed.

Lemma teq_exp_inv T n T' : teq T (TExP n T') → ∃ T0, T = TExP n T0 ∧ teq T0 T'.
Proof. destruct T; unfold teq; simpl; try done. intros (-> & H). eauto. Qed.

Lemma teq_and_inv T lb C T' : teq T (TAnd lb C T') → ∃ T0, T = TAnd lb C T0 ∧ teq T0 T'.
Proof. destruct T; unfold teq; simpl; try done. intros (-> & -> & H). eauto. Qed.

Lemma hold_true W Γ xs : hold_at W Γ bcs_true xs.
Proof. intros x y Hf. by apply bcs_at_iff in Hf as (? & [] & _). Qed.

(** A unit at ∃ιs. T packs at some witnesses, and a unit at C ∧ T
    comes with C. *)
Lemma unit_open_wit W N Θ Γ Δ F T0 c : typed W N Θ Γ Δ F EUnit T0 c → lenv_noex Δ →
  (∀ m T, T0 = TExP m T → ∃ xs, length xs = m ∧ typed W N Θ Γ Δ F EUnit (ty_inst xs T) c) ∧
  (∀ lb C T, T0 = TAnd lb C T → hold_at W Γ C [] ∧ typed W N Θ Γ Δ F EUnit T c).
Proof.
  pose proof (facts_const_all W) as Hfc. intros H. remember EUnit as e0 eqn:He. induction H; try discriminate; try (match goal with Hg : Is_true (is_abs ?x), He0 : ?x = _ |- _ => rewrite He0 in Hg; exact (False_ind _ Hg) end); intros Hn.
  - split; intros; discriminate.
  - (* E-Eqv *)
    destruct (IHtyped He Hn) as [IH1 IH2]. split.
    + intros m T0 ->. apply teq_exp_inv in H0 as (T1 & -> & Hs).
      destruct (IH1 m T1 eq_refl) as (xs & Hl & Hu). exists xs. split; [done|].
      eapply e_eqv; [exact Hu|by apply teq_pinst|].
      rewrite !tcontr_ty_inst. exact H1.
    + intros lb C T0 ->. apply teq_and_inv in H0 as (T1 & -> & Hs).
      destruct (IH2 lb C T1 eq_refl) as [HC Hu]. split; [done|].
      eapply e_eqv; [exact Hu|exact Hs|exact H1].
  - (* E-Pack *) split; [intros m' T' [= -> ->]; by exists xs|intros; discriminate].
  - exfalso. exact (Hn _ _ H (ex_open_is_ex _ _ _ _ H0)).
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
  - exfalso. match goal with Ht : typed _ _ _ _ _ _ _ _ _ |- _ => eapply typed_nall; [exact Ht|by rewrite He|done] end.
  - (* E-Conj *) split; [intros; discriminate|]. intros lb' C' T' [= -> -> ->]. by split.
Qed.

Lemma unit_ex_wit W N Θ Γ Δ F T0 c m C T : typed W N Θ Γ Δ F EUnit T0 c → lenv_noex Δ →
  ex_open T0 m C T →
  ∃ xs, length xs = m ∧ hold_at W Γ C xs ∧ typed W N Θ Γ Δ F EUnit (ty_inst xs T) c.
Proof.
  intros H Hn Ho. destruct Ho as [m T|lb C T|m lb C T].
  - destruct (proj1 (unit_open_wit _ _ _ _ _ _ _ _ H Hn) m T eq_refl) as (xs & Hl & Hu).
    exists xs. split_and!; [done|apply hold_true|done].
  - destruct (proj2 (unit_open_wit _ _ _ _ _ _ _ _ H Hn) lb C T eq_refl) as [HC Hu].
    exists []. split_and!; [done|done|by rewrite ty_inst_nil].
  - destruct (proj1 (unit_open_wit _ _ _ _ _ _ _ _ H Hn) m _ eq_refl) as (xs & Hl & Hu).
    unfold ty_inst in Hu. cbn [pinst_ty] in Hu.
    destruct (proj2 (unit_open_wit _ _ _ _ _ _ _ _ Hu Hn) _ _ _ eq_refl) as [HC Hu'].
    exists xs. split_and!; [done| |exact Hu'].
    intros x y Hf. apply HC. apply (bcs_at_bind m xs C (FLt x y) Hl). exact Hf.
Qed.

Definition unit_ok W N Γ T2 : Prop :=
  ∃ Θu Δu Fu cu, typed W N Θu Γ Δu Fu EUnit T2 cu ∧ lenv_noex Δu.

Lemma lenv_split_both Δ Δ1 Δ2 j σ1 σ2 : lenv_split Δ Δ1 Δ2 →
  Δ1 !! j = Some (Some σ1) → Δ2 !! j = Some (Some σ2) → unlimited σ2.
Proof.
  intros H. revert j. induction H as [|Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|U Δ Δ1 Δ2 HU _ IH];
    intros [|j] H1 H2; simpl in *; try discriminate; eauto.
  injection H2 as <-. done.
Qed.

(** The use of x when ∗ may be an existential and x is none. *)
Lemma inv_cont_ex W N n : ∀ Θ Γ T2 T1 Δc F T c, ex_depth T2 < n →
  typed W N Θ Γ (Some T2 :: Some T1 :: Δc) F (LetU (Var 0) (Var 1)) T c →
  ¬ is_ex T1 → lenv_noex Δc → unit_ok W N Γ T2 →
  ∃ Δb' T1' cv, Δb' !! 1 = Some (Some T1') ∧ tage (Some 0) T1 T1' ∧ lenv_noex Δb' ∧
    typed W N ∅ Γ Δb' F (Var 1) T cv ∧ fle cv c.
Proof.
  pose proof (facts_const_all W) as Hfc. induction n as [|n IHn]; intros Θ Γ T2 T1 Δc F T c Hd H; [lia|].
  remember (LetU (Var 0) (Var 1)) as e0 eqn:He in H. remember (Some T2 :: Some T1 :: Δc) as Δ0 eqn:HΔ in H.
  revert Hd. induction H; try discriminate; try (match goal with Hg : Is_true (is_abs ?x), He0 : ?x = _ |- _ => rewrite He0 in Hg; exact (False_ind _ Hg) end); intros Hd HT1 Hnc Hu.
  - (* E-LetU *)
    injection He as -> ->. subst Δ.
    destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H1) as (_ & (T00 & H0a) & _).
    destruct (inv_var_ctx _ _ _ _ _ _ _ _ _ H4) as (HΘ2 & (T0 & H0b) & _).
    apply lage_Forall2 in H3 as Hla. destruct (Forall2_orel_r _ _ _ _ _ Hla H0b) as (A & HA & Hag).
    assert (A = T1) as ->.
    { pose proof (lenv_split_sub_r _ _ _ _ _ H0 HA) as E. simpl in E. congruence. }
    assert (c1 = Some 0) as -> by (eapply typed_leaf_cost; [exact H1|done]).
    subst Θ2'. exists Δ2', T0, c2. split_and!; [done|done| |exact H4|apply fle_fadd_r'].
    apply (lage_noex _ _ _ H3). intros j σ Hj. pose proof (lenv_split_sub_r _ _ _ _ _ H0 Hj) as E.
    destruct j as [|[|j]]; simpl in E.
    + injection E as <-. pose proof (lenv_split_both _ _ _ _ _ _ H0 H0a Hj) as Hun.
      destruct T2; simpl in *; tauto.
    + by injection E as <-.
    + exact (Hnc j σ E).
  - (* E-Eqv *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_eqv; [exact Hv|exact H0|exact H1].
  - (* E-Pack *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_pack; [exact H|exact Hv].
  - (* E-Open *)
    subst Δ e. destruct i as [|[|i]]; simpl in H.
    + injection H as ->. destruct Hu as (Θu & Δu & Fu & cu & Hy & Hnu).
      destruct (unit_ex_wit _ _ _ _ _ _ _ _ _ _ _ Hy Hnu H0) as (xs & Hl & HC & Hy').
      pose proof (typed_open_inst _ _ _ _ _ _ _ _ _ m C xs Hl HC H3) as K.
      rewrite lenv_pinst_insert, pshift_back_lenv in K by done. cbn in K.
      apply (IHn Θ Γ (ty_inst xs T) T1 Δc F U c); [|exact K|done|done|].
      * unfold ty_inst. rewrite ex_depth_pinst. pose proof (ex_depth_open _ _ _ _ H0). lia.
      * exists Θu, Δu, Fu, cu. by split.
    + injection H as ->. exfalso. apply HT1. by eapply ex_open_is_ex.
    + exfalso. exact (Hnc i _ H (ex_open_is_ex _ _ _ _ H0)).
  - (* E-Inst *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_instp; [exact H|exact Hv].
  - (* E-Inst *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_insts; [exact H|exact H0|exact Hv].
  - (* E-Inst *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_instc; [exact H|exact Hv].
  - (* E-Conj *)
    destruct (IHtyped He HΔ Hd HT1 Hnc Hu) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hc).
    exists Δb', T1', cv. split_and!; [done|done|done| |done].
    eapply e_conj; [exact H|exact H0|exact Hv].
Qed.

(** ** The converse, over a Δ with no existential entry *)

Theorem let_elim W N Θ Γ Δ F e T c :
  tenv_contr Θ → lenv_contr Δ → lenv_noex Δ →
  typed W N Θ Γ Δ F (ELet e (Var 0)) T c →
  ∃ T1 T2 Δc c1 c2,
    typed W N Θ Γ Δ F e T1 c1 ∧ fle c1 c ∧ lenv_unl' Δc ∧
    typed W N ∅ Γ (Some T2 :: Some T1 :: Δc) F (LetU (Var 0) (Var 1)) T c2 ∧
    (¬ is_ex T1 → ∃ c', typed W N Θ Γ Δ F e T c' ∧ fle c' c).
Proof.
  intros HcΘ' HcΔ' Hn' H. remember (ELet e (Var 0)) as e0 eqn:He.
  revert HcΘ' HcΔ' Hn'. induction H; try discriminate; try (match goal with Hg : Is_true (is_abs ?x), He0 : ?x = _ |- _ => rewrite He0 in Hg; exact (False_ind _ Hg) end); intros HcΘ HcΔ Hn.
  - (* E-LetP *)
    unfold ELet in He. injection He as -> ->. cbn [rename] in H4.
    destruct (inv_cont _ _ _ _ _ _ _ _ _ _ H4) as (HΘ2' & Hu2).
    assert (Θ2 = ∅) as -> by exact (thage_empty_r _ _ _ H2 HΘ2').
    assert (lenv_unl' Δ2) as Hu2' by exact (lage_unl_back _ _ _ H3 Hu2).
    destruct H as [_ HΘ]. rewrite map_union_empty in HΘ. subst Θ1.
    rewrite tenv_heads_empty', lenv_heads_unl, lenv_bot_unl, (left_id_L ∅ (∪)), sf_unionb_nil in H1 by done.
    destruct (inv_pair_prod _ _ _ _ _ _ _ _ _ _ H1 I (lenv_split_noex_l _ _ _ H0 Hn) HcΘ
      (lenv_split_contr_l _ _ _ H0 HcΔ) T1 T2 eq_refl)
      as (Θ3 & Θ4 & Θ4' & Δ3 & Δ4 & Δ4' & T4 & c3 & c4 & Hs3 & Hl3 & He3 & Ha3 & Hla3 & Hu & Hc3).
    destruct (inv_unit_ctx _ _ _ _ _ _ _ _ Hu) as [HΘ4' Hu4].
    assert (Θ4 = ∅) as -> by exact (thage_empty_r _ _ _ Ha3 HΘ4').
    assert (lenv_unl' Δ4) as Hu4' by exact (lage_unl_back _ _ _ Hla3 Hu4).
    destruct Hs3 as [_ HΘ3]. rewrite map_union_empty in HΘ3. subst Θ3.
    rewrite tenv_heads_empty', lenv_heads_unl, lenv_bot_unl, (left_id_L ∅ (∪)), sf_unionb_nil in He3 by done.
    assert (typed W N Θ Γ Δ F e T1 c3) as HeT.
    { eapply e_weak; [exact (lenv_wk_split _ _ _ H0 Hu2')|].
      eapply e_weak; [exact (lenv_wk_split _ _ _ Hl3 Hu4')|exact He3]. }
    assert (fle c3 (fadd c1 c2)) as Hc3' by (eapply fle_trans; [exact Hc3|apply fle_fadd_l']).
    exists T1, T2, Δ2', c3, c2. split_and!; [done|done|done|by rewrite <-HΘ2'|].
    intros HT1.
    assert (unit_ok W N Γ T2) as Hok.
    { eexists Θ4', Δ4', _, c4. split; [exact Hu|]. by apply lenv_noex_unl. }
    destruct (inv_cont_ex W N (S (ex_depth T2)) _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) H4 HT1
      (lenv_noex_unl Δ2' Hu2) Hok) as (Δb' & T1' & cv & Hb & Hag & Hnb & Hv & Hcv).
    apply tage_0_eq in Hag as ->.
    pose proof (inv_var_transfer _ _ _ _ _ _ _ _ _ _ Hv Hnb Hb) as Htr.
    exists (fadd c3 cv). split.
    + exact (Htr Θ Δ F e c3 HeT).
    + by apply fle_fadd_mono.
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_eqv; [exact Hk|exact H0|exact H1].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_eqv; [exact He'|exact H0|exact H1].
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_pack; [exact H|exact Hk].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_pack; [exact H|exact He'].
  - exfalso. exact (Hn _ _ H (ex_open_is_ex _ _ _ _ H0)).
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_instp; [exact H|exact Hk].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_instp; [exact H|exact He'].
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_insts; [exact H|exact H0|exact Hk].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_insts; [exact H|exact H0|exact He'].
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_instc; [exact H|exact Hk].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_instc; [exact H|exact He'].
  - destruct (IHtyped He HcΘ HcΔ Hn) as (T1 & T2 & Δc & c1 & c2 & Hy1 & Hc1 & Hu & Hk & Hx).
    exists T1, T2, Δc, c1, c2. split_and!; [done|done|done| |].
    + eapply e_conj; [exact H|exact H0|exact Hk].
    + intros HT1. destruct (Hx HT1) as (c'' & He' & Hc''). exists c''. split; [|done].
      eapply e_conj; [exact H|exact H0|exact He'].
Qed.
