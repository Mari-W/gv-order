(** * Point substitution (stage S2)

    The lemmas on points, constraints, types and contexts that
    [typed_pinst] (static/PointSubstTyped.v) uses: a derivation over Γ
    instantiates along σ to a derivation over any Γ' that proves the
    instantiated hypotheses of Γ ([hinst]). Terms mention no point and
    stay. Session types carry no
    free point variable, so σ leaves them alone and commutes with
    unfolding and session substitution. A payload read at E-Send and
    E-Recv is point-closed below its binder ([pscoped]), so σ moves only
    its carrier ([pinst_payload_at]). The binders E-Box and E-Open lift σ
    to [pup m σ] over the context [hc_open m C Γ]. *)

From GV Require Export static.Weakening.

(** ** Points and constraints *)

(** Instantiating below m binders, then closing them with σ(xs), is
    closing them with xs, then instantiating. *)
Lemma plist_pup σ xs a :
  pt_inst (plist (pt_inst σ <$> xs)) (pup (length xs) σ a) = pt_inst σ (plist xs a).
Proof.
  unfold pup. case_decide.
  - rewrite pt_inst_pvar_at. unfold plist. rewrite list_lookup_fmap, length_fmap.
    destruct (xs !! a) eqn:E; [done|]. apply lookup_ge_None in E. lia.
  - rewrite pt_inst_comp. unfold plist at 2. rewrite lookup_ge_None_2 by lia.
    rewrite pt_inst_pvar_at. rewrite (pt_inst_ext _ pvar), pt_inst_pvar; [done|].
    intros b. unfold compose. rewrite pt_inst_pvar_at. apply plist_shift. by rewrite length_fmap.
Qed.

Lemma pinst_ty_inst σ xs T :
  pinst_ty σ (ty_inst xs T) = ty_inst (pt_inst σ <$> xs) (pinst_ty (pup (length xs) σ) T).
Proof.
  unfold ty_inst. rewrite !pinst_ty_comp. apply pinst_ty_ext. intros a. unfold compose.
  by rewrite plist_pup.
Qed.

Lemma pt_inst_plist_inst σ xs u :
  pt_inst σ (pt_inst (plist xs) u) = pt_inst (plist (pt_inst σ <$> xs)) (pt_inst (pup (length xs) σ) u).
Proof.
  rewrite !pt_inst_comp. apply pt_inst_ext. intros a. unfold compose. by rewrite plist_pup.
Qed.

Lemma pt_inst_sel σ x i : pt_inst σ (sel_pt x i) = sel_pt (pt_inst σ x) i.
Proof. unfold sel_pt. by rewrite pt_inst_dual, pt_inst_field. Qed.

Lemma pt_inst_bra σ x i : pt_inst σ (bra_pt x i) = bra_pt (pt_inst σ x) i.
Proof. unfold bra_pt. by rewrite pt_inst_field. Qed.

Lemma fact_map_ext_scoped k σ τ g :
  fact_scoped k g → (∀ a, a < k → σ a = τ a) → fact_map (pt_inst σ) g = fact_map (pt_inst τ) g.
Proof.
  destruct g as [x y]. intros [Hx Hy] H. simpl. f_equal; apply pt_inst_ext_root; intros a Ha.
  - apply H. apply pn_vb_root in Hx as (b & Hb & ?). unfold pt_root in Ha. congruence.
  - apply H. apply pn_vb_root in Hy as (b & Hb & ?). unfold pt_root in Ha. congruence.
Qed.

Lemma plist_open xs env a :
  a < length xs + length env →
  pt_inst (plist xs) (pup (length xs) (plist env) a) = plist (xs ++ env) a.
Proof.
  intros Ha. unfold pup. case_decide.
  - rewrite pt_inst_pvar_at. unfold plist. rewrite lookup_app_l by lia.
    destruct (xs !! a) eqn:E; [done|]. apply lookup_ge_None in E. lia.
  - rewrite pt_inst_comp. rewrite (pt_inst_ext _ pvar), pt_inst_pvar.
    + unfold plist. rewrite lookup_app_r by lia.
      destruct (env !! (a - length xs)) eqn:E; [done|]. apply lookup_ge_None in E. lia.
    + intros b. unfold compose. rewrite pt_inst_pvar_at. by apply plist_shift.
Qed.

Lemma bcs_at_iff C xs g :
  bcs_at C xs g ↔ ∃ f0, bc_facts C f0 ∧ fact_scoped (length xs + length (bc_env C)) f0 ∧
    g = fact_map (pt_inst (plist (xs ++ bc_env C))) f0.
Proof.
  split.
  - intros (g0 & (f0 & Hf & Hs & ->) & ->). exists f0. split_and!; [done|done|].
    rewrite fact_map_comp, (fact_map_ext _ (pt_inst (pt_inst (plist xs) ∘ pup (length xs) (plist (bc_env C)))))
      by (intros; apply pt_inst_comp).
    apply fact_map_ext_scoped with (k := length xs + length (bc_env C)); [done|].
    intros a Ha. unfold compose. by apply plist_open.
  - intros (f0 & Hf & Hs & ->). eexists. split; [exists f0; split_and!; [done|done|done]|].
    symmetry. rewrite fact_map_comp, (fact_map_ext _ (pt_inst (pt_inst (plist xs) ∘ pup (length xs) (plist (bc_env C)))))
      by (intros; apply pt_inst_comp).
    apply fact_map_ext_scoped with (k := length xs + length (bc_env C)); [done|].
    intros a Ha. unfold compose. by apply plist_open.
Qed.

Lemma plist_inst_lookup σ l a :
  a < length l → plist (pt_inst σ <$> l) a = pt_inst σ (plist l a).
Proof.
  intros Ha. unfold plist. rewrite list_lookup_fmap.
  destruct (l !! a) eqn:E; [done|]. apply lookup_ge_None in E. lia.
Qed.

Lemma bcs_at_inst τ C xs g :
  bcs_at (bcs_inst τ C) (pt_inst τ <$> xs) g ↔ ∃ g0, bcs_at C xs g0 ∧ g = fact_map (pt_inst τ) g0.
Proof.
  destruct C as [env P]. rewrite bcs_at_iff. setoid_rewrite bcs_at_iff. simpl.
  rewrite !length_fmap, <-fmap_app.
  assert (∀ f0, fact_scoped (length xs + length env) f0 →
            fact_map (pt_inst (plist (pt_inst τ <$> xs ++ env))) f0 =
            fact_map (pt_inst τ) (fact_map (pt_inst (plist (xs ++ env))) f0)) as Heq.
  { intros f0 Hs. symmetry. rewrite fact_map_comp, (fact_map_ext _ (pt_inst (pt_inst τ ∘ plist (xs ++ env))))
      by (intros; apply pt_inst_comp).
    apply fact_map_ext_scoped with (k := length xs + length env); [done|].
    intros a Ha. unfold compose. symmetry. apply plist_inst_lookup. rewrite length_app. lia. }
  split.
  - intros (f0 & Hf & Hs & ->). eexists. split; [exists f0; split_and!; [done|done|done]|].
    by apply Heq.
  - intros (g0 & (f0 & Hf & Hs & ->) & ->). exists f0. split_and!; [done|done|]. by rewrite Heq.
Qed.

(** ** Types *)

Lemma pscoped_ext T : ∀ k σ τ, pscoped k T → (∀ a, a < k → σ a = τ a) → pinst_ty σ T = pinst_ty τ T.
Proof.
  assert (∀ k σ τ x, pt_pscoped k x → (∀ a, a < k → σ a = τ a) → pt_inst σ x = pt_inst τ x) as Hpt.
  { intros k σ τ x Hx H. apply pt_inst_ext_root. intros a Ha. by apply H, Hx. }
  assert (∀ k σ τ, (∀ a, a < k → σ a = τ a) → ∀ n a, a < n + k → pup n σ a = pup n τ a) as Hup.
  { intros k σ τ H n a Ha. unfold pup. case_decide; [done|]. rewrite H by lia. done. }
  induction T; intros k0 σ τ HT H; simpl in *; destruct_and?; try done.
  - f_equal; try by eauto.
    + destruct ub; simpl; try done. f_equal. eauto.
    + destruct lb; simpl; try done. f_equal. eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal.
    + destruct ub; simpl; [|done]. f_equal. eauto.
    + eauto.
  - f_equal. eauto.
  - f_equal.
    + destruct lb; simpl; try done. f_equal. eauto.
    + destruct C as [env P]. unfold bcs_inst. simpl in *. f_equal.
      apply list_fmap_ext. intros i x Hi. eapply Hpt; [|done].
      by eapply Forall_lookup_1.
    + eapply IHT; [done|]. by apply Hup.
  - f_equal.
    + destruct lb; simpl; try done. f_equal. eauto.
    + destruct C as [env P]. unfold bcs_inst. simpl in *. f_equal.
      apply list_fmap_ext. intros i x Hi. eapply Hpt; [|done].
      by eapply Forall_lookup_1.
    + eapply IHT; [done|]. by apply Hup.
Qed.

Lemma pinst_payload_at σ m T x :
  pscoped m T → pinst_ty σ (payload_at m T x) = payload_at m T (pt_inst σ x).
Proof.
  intros HT. unfold payload_at, ty_inst. rewrite pinst_ty_comp.
  apply (pscoped_ext T m); [done|]. intros a Ha. unfold compose.
  assert (∀ y, payload_pts y m !! a = Some (y·a)) as Hl.
  { intros y. unfold payload_pts. rewrite list_lookup_fmap, lookup_seq_lt by done. done. }
  rewrite (plist_lookup _ _ _ (Hl x)), (plist_lookup _ _ _ (Hl (pt_inst σ x))). apply pt_inst_field.
Qed.

Lemma pinst_sinst T : ∀ σ τ, pinst_ty σ (sinst_ty τ T) = sinst_ty τ (pinst_ty σ T).
Proof. induction T; intros σ τ; simpl; congruence. Qed.

Lemma eqT_pinst ρ T : ∀ U σ, eqT ρ T U → eqT ρ (pinst_ty σ T) (pinst_ty σ U).
Proof.
  induction T; intros [] σ H; simpl in *; try done.
  all: destruct_and?; subst; split_and?; eauto.
  all: repeat case_match; subst; eauto.
Qed.

Lemma teq_pinst σ T U : teq T U → teq (pinst_ty σ T) (pinst_ty σ U).
Proof. apply eqT_pinst. Qed.

(** ** Contexts *)

Lemma tenv_pinst_empty σ : tenv_pinst σ ∅ = ∅.
Proof. apply fmap_empty. Qed.

Lemma tenv_pinst_singleton σ o S x a mt :
  tenv_pinst σ {[o := TE S x a mt]} = {[o := TE S (pt_inst σ x) a mt]}.
Proof. unfold tenv_pinst. by rewrite map_fmap_singleton. Qed.

Lemma tsplit_pinst σ Θ Θ1 Θ2 :
  tsplit Θ Θ1 Θ2 → tsplit (tenv_pinst σ Θ) (tenv_pinst σ Θ1) (tenv_pinst σ Θ2).
Proof.
  intros [Hd ->]. split; [by apply map_disjoint_fmap|]. unfold tenv_pinst. by rewrite map_fmap_union.
Qed.

Lemma tenv_heads_pinst σ Θ : tenv_heads (tenv_pinst σ Θ) = set_map (pt_inst σ) (tenv_heads Θ).
Proof.
  apply set_eq. intros y. rewrite elem_of_map, elem_of_tenv_heads. unfold tenv_pinst.
  setoid_rewrite elem_of_tenv_heads. setoid_rewrite lookup_fmap. split.
  - intros (o & e & He & ->). destruct (Θ !! o) as [e0|] eqn:E; simplify_eq/=.
    exists (te_pt e0)‾. split; [symmetry; apply pt_inst_dual|]. eauto.
  - intros (y0 & -> & o & e & He & ->). exists o, (tentry_pinst σ e). rewrite He.
    split; [done|]. apply pt_inst_dual.
Qed.

Lemma lenv_only_pinst σ Δ x T :
  lenv_only Δ x T → lenv_only (lenv_pinst σ Δ) x (pinst_ty σ T).
Proof.
  intros [Hx Hy]. split; [by rewrite lenv_pinst_lookup, Hx|].
  intros y σ' Hne Hσ. rewrite lenv_pinst_lookup in Hσ.
  destruct (Δ !! y) as [[T0|]|] eqn:E; simplify_eq/=.
  apply unlimited_pinst, (Hy y _ Hne E).
Qed.

Lemma lenv_split_pinst σ Δ Δ1 Δ2 :
  lenv_split Δ Δ1 Δ2 → lenv_split (lenv_pinst σ Δ) (lenv_pinst σ Δ1) (lenv_pinst σ Δ2).
Proof.
  induction 1; simpl; constructor; try done. by apply unlimited_pinst.
Qed.

Lemma lenv_unl_pinst σ Δ : lenv_unl Δ → lenv_unl (lenv_pinst σ Δ).
Proof.
  intros H o Ho. unfold lenv_pinst in Ho. apply list_elem_of_fmap in Ho as (o' & -> & Ho').
  destruct (H o' Ho') as [->|(U & -> & HU)]; [by left|right].
  eexists _. split; [done|]. by apply unlimited_pinst.
Qed.

Lemma lenv_heads_pinst σ Δ : lenv_heads (lenv_pinst σ Δ) = set_map (pt_inst σ) (lenv_heads Δ).
Proof.
  induction Δ as [|[T|] Δ IH]; simpl; [by rewrite set_map_empty|..|done].
  by rewrite set_map_union_L, heads_pinst, IH.
Qed.

Lemma lenv_bot_pinst σ Δ : lenv_bot (lenv_pinst σ Δ) = lenv_bot Δ.
Proof. induction Δ as [|[T|] Δ IH]; simpl; rewrite ?hbot_pinst; congruence. Qed.

Lemma lenv_pinst_insert σ Δ i T :
  lenv_pinst σ (<[i := Some T]> Δ) = <[i := Some (pinst_ty σ T)]> (lenv_pinst σ Δ).
Proof. unfold lenv_pinst. by rewrite list_fmap_insert. Qed.

Lemma sf_pinst_unionb σ F X b :
  sf_pinst σ (sf_unionb F X b) = sf_unionb (sf_pinst σ F) (set_map (pt_inst σ) X) b.
Proof. destruct b; unfold sf_pinst, sf_unionb; simpl; by rewrite set_map_union_L. Qed.

Lemma sf_pinst_nil σ o : sf_pinst σ (∅, o) = (∅, frest_pinst σ <$> o).
Proof. unfold sf_pinst. simpl. by rewrite set_map_empty. Qed.

(** ** Facts *)

(** The facts of W sit at constant bases. *)
Definition facts_const (W : sworld) : Prop :=
  ∀ x y, sw_facts W (FLt x y) → croot_in (sw_consts W) x ∧ croot_in (sw_consts W) y.

Lemma facts_const_all W : facts_const W.
Proof. exact (wf_facts W). Qed.

Lemma sw_lt_pinst_fc W σ x y : W ⊢ₛ x ≺ y → W ⊢ₛ pt_inst σ x ≺ pt_inst σ y.
Proof.
  pose proof (facts_const_all W) as Hwf. apply tc_congruence. intros a b Hs.
  destruct Hs as [a b Hf|a|a].
  - destruct (Hwf a b Hf) as [[c [Hc _]] [d [Hd _]]].
    rewrite !pt_inst_novar by (intros ?; congruence). by apply ws_fact.
  - rewrite pt_inst_shift. apply ws_po.
  - rewrite pt_inst_shift, pt_inst_dual. apply ws_dpo.
Qed.

Lemma sw_lt_pinst W σ x y : W ⊢ₛ x ≺ y → W ⊢ₛ pt_inst σ x ≺ pt_inst σ y.
Proof. apply sw_lt_pinst_fc. Qed.

(** ** Instances and the bridge condition

    [cons_of_hold]: an opening whose constraint holds at some instance
    derives no new fact between outer points. [cons_new]: the existential
    of E-New meets the bridge condition under (wf-new), because every
    fact of its constraint ends in the tree of the new base. *)

Lemma pshift_back xs m x : length xs = m → pt_inst (plist xs) (pt_inst (pshift m) x) = x.
Proof.
  intros Hl. rewrite pt_inst_comp, (pt_inst_ext _ pvar); [apply pt_inst_pvar|].
  intros a. unfold compose, pshift. rewrite pt_inst_pvar_at. by apply plist_shift.
Qed.

Lemma slt_inst W Γ Γ' τ x y : slt W Γ' x y →
  (∀ u v, hyp_fact (hc_hyps Γ') (FLt u v) → slt W Γ (pt_inst τ u) (pt_inst τ v)) →
  slt W Γ (pt_inst τ x) (pt_inst τ y).
Proof.
  pose proof (facts_const_all W) as Hwf. intros H Hh. unfold slt in H. induction H as [x y Hw|x y Hf|x y z _ IH1 _ IH2].
  - apply sl_w. by apply sw_lt_pinst_fc.
  - by apply Hh.
  - eapply sl_trans; [apply IH1|apply IH2].
Qed.

Lemma length_ids m : length (ids m) = m.
Proof. unfold ids. by rewrite length_fmap, length_seq. Qed.

Lemma ids_lookup m a : a < m → ids m !! a = Some (pvar a).
Proof. intros Ha. unfold ids. rewrite list_lookup_fmap, lookup_seq_lt by done. done. Qed.

Lemma cons_of_hold W Γ m C xs : length xs = m → hold_at W Γ C xs →
  ∀ x y, slt W (hc_open m C Γ) (pt_inst (pshift m) x) (pt_inst (pshift m) y) → slt W Γ x y.
Proof.
  pose proof (facts_const_all W) as Hwf. intros Hl HC x y H.
  rewrite <-(pshift_back xs m x), <-(pshift_back xs m y) by done.
  apply (slt_inst W Γ (hc_open m C Γ)); [done|].
  intros u v (C' & ys & Hin & Hat). simpl in Hin. apply elem_of_app in Hin as [Hin|Hin].
  - unfold hyps_inst in Hin. apply list_elem_of_fmap in Hin as ([C0 ys0] & Heq & Hin).
    injection Heq as -> ->.
    apply bcs_at_inst in Hat as ([u0 v0] & Hat & Heq). injection Heq as -> ->.
    rewrite !pshift_back by done. apply fl_h. by exists C0, ys0.
  - apply list_elem_of_singleton in Hin. injection Hin as -> ->.
    apply HC. destruct C as [env P]. apply bcs_at_iff in Hat as (f0 & Hf & Hs & Heq).
    apply bcs_at_iff. simpl in *. rewrite length_ids, length_fmap in Hs.
    exists f0. split_and!; [done|by rewrite Hl|].
    change (FLt (pt_inst (plist xs) u) (pt_inst (plist xs) v)) with (fact_map (pt_inst (plist xs)) (FLt u v)).
    rewrite Heq, fact_map_comp, (fact_map_ext _ (pt_inst (pt_inst (plist xs) ∘ plist (ids m ++ (pt_inst (pshift m) <$> env)))))
      by (intros; apply pt_inst_comp).
    apply fact_map_ext_scoped with (k := m + length env); [done|].
    intros a Ha. unfold compose. unfold plist at 2 3.
    destruct (decide (a < m)) as [Hm|Hm].
    + rewrite lookup_app_l by (by rewrite length_ids). rewrite ids_lookup by done.
      rewrite lookup_app_l by lia. rewrite pt_inst_pvar_at. unfold plist.
      destruct (xs !! a) eqn:E; [done|]. apply lookup_ge_None in E. lia.
    + rewrite lookup_app_r by (rewrite length_ids; lia). rewrite lookup_app_r by lia.
      rewrite length_ids, list_lookup_fmap, Hl.
      destruct (env !! (a - m)) eqn:E; simpl.
      * by apply pshift_back.
      * apply lookup_ge_None in E. lia.
Qed.

(** A chain of the world never leaves the tree of the variable 0. *)
Lemma sw_lt_tree0 W x y : W ⊢ₛ x ≺ y → in_tree0 x → in_tree0 y.
Proof.
  pose proof (facts_const_all W) as Hwf. induction 1 as [x y Hs|x y z Hs _ IH]; intros Hx.
  - destruct Hs as [x y Hf|x|x]; [|done|done].
    destruct (Hwf x y Hf) as [[c [Hc _]] _]. unfold in_tree0 in Hx. congruence.
  - apply IH. destruct Hs as [x y Hf|x|x]; [|done|done].
    destruct (Hwf x y Hf) as [[c [Hc _]] _]. unfold in_tree0 in Hx. congruence.
Qed.

Lemma pshift_not_tree0 x : ¬ in_tree0 (pt_inst (pshift 1) x).
Proof.
  unfold in_tree0. rewrite pt_root_inst_var. unfold pt_root at 2.
  induction (pt_name x) as [a|a|p IH b κ]; simpl; try done.
  unfold pshift. simpl. intros [=]. lia.
Qed.

(** Every fact of C ends in the tree of the new base. (wf-new) asks it,
    and so do constraints that satisfy (acyc-new) with no exit and no
    entry. *)
Definition tree_ends (C : bcs) : Prop :=
  ∀ x y, bc_facts C (FLt x y) → fact_scoped (1 + length (bc_env C)) (FLt x y) → in_tree0 y.

(** Every fact of an opened constraint whose facts end in the tree of 0
    ends there. *)
Lemma tree_ends_open C x y :
  tree_ends C → bcs_at (bcs_inst (pshift 1) C) (ids 1) (FLt x y) → in_tree0 y.
Proof.
  intros HC Hat. destruct C as [env P].
  apply bcs_at_iff in Hat as ([x0 y0] & Hf & Hs & Heq). cbn [bcs_inst bc_env bc_facts] in *.
  rewrite length_fmap in Hs. injection Heq as -> ->.
  pose proof (HC x0 y0 Hf Hs) as Hy0.
  unfold in_tree0 in *. rewrite pt_root_inst_var, Hy0. done.
Qed.

Lemma wf_new_tree0 C x y :
  wf_new C → bcs_at (bcs_inst (pshift 1) C) (ids 1) (FLt x y) → in_tree0 y.
Proof. intros [HC _]. by apply tree_ends_open. Qed.

Lemma slt_open_out_te W Γ C x y : tree_ends C →
  slt W (hc_open 1 C Γ) x y → ¬ in_tree0 y →
  ¬ in_tree0 x ∧ ∀ z, slt W Γ (pt_inst (plist [z]) x) (pt_inst (plist [z]) y).
Proof.
  pose proof (facts_const_all W) as Hwf. intros HC H. unfold slt in H. induction H as [x y Hw|x y Hf|x y w _ IH1 _ IH2]; intros Hy.
  - split; [intros Hx; by apply Hy, (sw_lt_tree0 W x y)|].
    intros z. apply sl_w. by apply sw_lt_pinst_fc.
  - destruct Hf as (C' & ys & Hin & Hat). simpl in Hin. apply elem_of_app in Hin as [Hin|Hin].
    + unfold hyps_inst in Hin. apply list_elem_of_fmap in Hin as ([C0 ys0] & Heq & Hin).
      injection Heq as -> ->.
      apply bcs_at_inst in Hat as ([u0 v0] & Hat & Heq). injection Heq as -> ->.
      split; [apply pshift_not_tree0|]. intros z.
      rewrite !pshift_back by done. apply fl_h. by exists C0, ys0.
    + apply list_elem_of_singleton in Hin. injection Hin as -> ->.
      exfalso. apply Hy. by apply (tree_ends_open C x y).
  - destruct (IH2 Hy) as [Hw IH2']. destruct (IH1 Hw) as [Hx IH1'].
    split; [done|]. intros z. eapply sl_trans; [apply IH1'|apply IH2'].
Qed.

Lemma slt_open_out W Γ C x y : wf_new C →
  slt W (hc_open 1 C Γ) x y → ¬ in_tree0 y →
  ¬ in_tree0 x ∧ ∀ z, slt W Γ (pt_inst (plist [z]) x) (pt_inst (plist [z]) y).
Proof. pose proof (facts_const_all W) as Hwf. intros [HC _]. by apply slt_open_out_te. Qed.

(** Conservativity when every fact ends in the tree of the new base:
    no fact leaves the tree, so C has no bridge. *)
Lemma cons_tree W Γ C : tree_ends C → cons_open W Γ 1 C.
Proof.
  intros HC z y (_ & Hy & Hb). exfalso. apply Hy, in_tree_1.
  destruct Hb as [[Hf Hs]|(v & u & _ & _ & _ & [Hf Hs])]; by apply (HC _ _ Hf Hs).
Qed.

(** Conservativity under (wf-new). *)
Lemma cons_new W Γ C : wf_new C → cons_open W Γ 1 C.
Proof. intros [HC _]. by apply cons_tree. Qed.

(** Conservativity under (gen-new), the bridge half of Lemma C. *)
Lemma cons_gen W Γ C : gen_new W Γ C → cons_open W Γ 1 C.
Proof. intros H. apply (gen_new_acyc _ _ _ H). Qed.

(** ** Conservativity of an opening

    A derivation in [hc_open m C Γ] may enter the tree of the m bound
    variables through an entry and leave it through an exit. [binv]
    follows such a derivation. Each stretch through the tree is a bridge,
    so between two outer points it gives the fact in Γ
    ([cons_open_conservative]). *)

Lemma in_tree_root m x : in_tree m x ↔ ∃ a, pt_root x = NVar a ∧ a < m.
Proof. unfold in_tree, pt_root. apply pn_vb_root. Qed.

Lemma in_tree_dec m x : Decision (in_tree m x).
Proof. unfold in_tree. induction (pt_name x); simpl; apply _. Defined.

Lemma pshift_not_tree m x : ¬ in_tree m (pt_inst (pshift m) x).
Proof.
  rewrite in_tree_root, pt_root_inst_var. intros (a & Ha & Hlt). revert Ha.
  unfold pt_root at 2. induction (pt_name x) as [b|b|p IH b κ]; simpl; try done.
  unfold pshift. simpl. intros [= Hb]. lia.
Qed.

Section cons_bridge.
  Context (W : sworld) (Γ : hctx) (m : nat) (C : bcs).
  Local Notation Hfc := (facts_const_all W).
  Context (Hbr : cons_open W Γ m C).

  Local Notation tin := (in_tree m).
  Local Notation tstep := (tree_step m C).
  Local Notation op := (outer_pt m C).

  Definition unb (x : point) : point := pt_inst (plist (ids m)) x.

  Definition binv (x y : point) : Prop :=
    (¬ tin x → ¬ tin y → slt W Γ (unb x) (unb y)) ∧
    (¬ tin x → tin y → ∃ z v, ¬ tin z ∧ sle W Γ (unb x) (op z) ∧ cfact_at m C z v ∧ tin v ∧ rtc tstep v y) ∧
    (tin x → ¬ tin y → ∃ u y', rtc tstep x u ∧ cfact_at m C u y' ∧ ¬ tin y' ∧ sle W Γ (op y') (unb y)) ∧
    (tin x → tin y → rtc tstep x y ∨
       ∃ u y' z v, rtc tstep x u ∧ cfact_at m C u y' ∧ ¬ tin y' ∧ sle W Γ (op y') (op z) ∧
         ¬ tin z ∧ cfact_at m C z v ∧ tin v ∧ rtc tstep v y).

  Lemma sle_slt a b c : sle W Γ a b → slt W Γ b c → slt W Γ a c.
  Proof. intros [<-|H1] H2; [done|by eapply sl_trans]. Qed.
  Lemma slt_sle a b c : slt W Γ a b → sle W Γ b c → slt W Γ a c.
  Proof. intros H1 [<-|H2]; [done|by eapply sl_trans]. Qed.
  Lemma sle_sle a b c : sle W Γ a b → sle W Γ b c → sle W Γ a c.
  Proof. intros [<-|H1] H2; [done|right; by eapply slt_sle]. Qed.

  Lemma bridge_slt z v u y : ¬ tin z → cfact_at m C z v → tin v → rtc tstep v u → cfact_at m C u y → ¬ tin y →
    slt W Γ (op z) (op y).
  Proof.
    intros Hz Hzv Hv Hvu Huy Hy. apply Hbr. split; [done|split; [done|right]].
    exists v, u. exact (conj Hzv (conj Hv (conj Hvu Huy))).
  Qed.

  Lemma binv_trans a b c : binv a b → binv b c → binv a c.
  Proof.
    intros (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4).
    destruct (in_tree_dec m b) as [Hb|Hb]; split_and!.
    - intros Ha Hc. destruct (A2 Ha Hb) as (z & v & Hz & H1 & Hzv & Hv & Hvb).
      destruct (B3 Hb Hc) as (u & y & Hbu & Huy & Hy & H2).
      eapply slt_sle; [eapply sle_slt; [exact H1|]|exact H2].
      apply (bridge_slt z v u y); try done. etrans; [exact Hvb|exact Hbu].
    - intros Ha Hc. destruct (A2 Ha Hb) as (z & v & Hz & H1 & Hzv & Hv & Hvb).
      destruct (B4 Hb Hc) as [Hbc|(u & y & z' & v' & Hbu & Huy & Hy & H2 & Hz' & Hzv' & Hv' & Hvc)].
      + exists z, v. refine (conj Hz (conj H1 (conj Hzv (conj Hv _)))). etrans; [exact Hvb|exact Hbc].
      + exists z', v'. refine (conj Hz' (conj _ (conj Hzv' (conj Hv' Hvc)))).
        right. eapply sle_slt; [exact H1|]. eapply slt_sle; [|exact H2].
        apply (bridge_slt z v u y); try done. etrans; [exact Hvb|exact Hbu].
    - intros Ha Hc. destruct (B3 Hb Hc) as (u2 & y2 & Hbu2 & Huy2 & Hy2 & H2).
      destruct (A4 Ha Hb) as [Hab|(u & y & z & v & Hau & Huy & Hy & H1 & Hz & Hzv & Hv & Hvb)].
      + exists u2, y2. refine (conj _ (conj Huy2 (conj Hy2 H2))). etrans; [exact Hab|exact Hbu2].
      + exists u, y. refine (conj Hau (conj Huy (conj Hy _))). right.
        eapply sle_slt; [exact H1|]. eapply slt_sle; [|exact H2].
        apply (bridge_slt z v u2 y2); try done. etrans; [exact Hvb|exact Hbu2].
    - intros Ha Hc.
      destruct (A4 Ha Hb) as [Hab|(u & y & z & v & Hau & Huy & Hy & H1 & Hz & Hzv & Hv & Hvb)];
        destruct (B4 Hb Hc) as [Hbc|(u2 & y2 & z2 & v2 & Hbu2 & Huy2 & Hy2 & H2 & Hz2 & Hzv2 & Hv2 & Hvc)].
      + left. etrans; [exact Hab|exact Hbc].
      + right. exists u2, y2, z2, v2.
        refine (conj _ (conj Huy2 (conj Hy2 (conj H2 (conj Hz2 (conj Hzv2 (conj Hv2 Hvc))))))).
        etrans; [exact Hab|exact Hbu2].
      + right. exists u, y, z, v.
        refine (conj Hau (conj Huy (conj Hy (conj H1 (conj Hz (conj Hzv (conj Hv _))))))).
        etrans; [exact Hvb|exact Hbc].
      + right. exists u, y, z2, v2.
        refine (conj Hau (conj Huy (conj Hy (conj _ (conj Hz2 (conj Hzv2 (conj Hv2 Hvc))))))).
        right. eapply sle_slt; [exact H1|]. eapply slt_sle; [|exact H2].
        apply (bridge_slt z v u2 y2); try done. etrans; [exact Hvb|exact Hbu2].
    - intros Ha Hc. eapply sl_trans; [exact (A1 Ha Hb)|exact (B1 Hb Hc)].
    - intros Ha Hc. destruct (B2 Hb Hc) as (z & v & Hz & H2 & Hrest). exists z, v.
      refine (conj Hz (conj _ Hrest)). right. eapply slt_sle; [exact (A1 Ha Hb)|exact H2].
    - intros Ha Hc. destruct (A3 Ha Hb) as (u & y & Hau & Huy & Hy & H1). exists u, y.
      refine (conj Hau (conj Huy (conj Hy _))). right. eapply sle_slt; [exact H1|exact (B1 Hb Hc)].
    - intros Ha Hc. right. destruct (A3 Ha Hb) as (u & y & Hau & Huy & Hy & H1).
      destruct (B2 Hb Hc) as (z & v & Hz & H2 & Hzv & Hv & Hvc).
      exists u, y, z, v. refine (conj Hau (conj Huy (conj Hy (conj _ (conj Hz (conj Hzv (conj Hv Hvc))))))).
      eapply sle_sle; [exact H1|exact H2].
  Qed.

  Lemma binv_tstep s s' : tstep s s' → binv s s'.
  Proof.
    intros Hst. pose proof Hst as (H1 & H2 & _). split_and!; try tauto.
    intros _ _. left. by apply rtc_once.
  Qed.

  Lemma binv_swstep x y : swstep W x y → binv x y.
  Proof.
    destruct 1 as [a b Hf|a|a].
    - destruct (Hfc a b Hf) as [[c1 [Hc1 _]] [c2 [Hc2 _]]].
      assert (¬ tin a) as Ha by (rewrite in_tree_root; intros (? & ? & _); congruence).
      assert (¬ tin b) as Hb by (rewrite in_tree_root; intros (? & ? & _); congruence).
      split_and!; try tauto.
      intros _ _. unfold unb. rewrite !pt_inst_novar by (intros ?; congruence). by apply sl_w, tc_once, ws_fact.
    - destruct (in_tree_dec m a) as [Ha|Ha].
      + apply binv_tstep. split; [done|split; [done|by right; left]].
      + split_and!; try (unfold in_tree in *; simpl; tauto).
        intros _ _. unfold unb. rewrite pt_inst_shift. apply sl_po.
    - destruct (in_tree_dec m a) as [Ha|Ha].
      + apply binv_tstep. split; [done|split; [done|by right; right]].
      + split_and!; try (unfold in_tree in *; simpl; tauto).
        intros _ _. unfold unb. rewrite pt_inst_shift, pt_inst_dual. apply sl_w, sw_lt_dpo.
  Qed.

  Lemma binv_sw x y : W ⊢ₛ x ≺ y → binv x y.
  Proof.
    induction 1 as [x y Hs|x y z Hs _ IH]; [by apply binv_swstep|].
    eapply binv_trans; [by apply binv_swstep|exact IH].
  Qed.

  (** The instance of a scoped point of C in [hc_open m C Γ]. *)
  Definition cinst (p : point) : point :=
    pt_inst (plist (ids m ++ (pt_inst (pshift m) <$> bc_env C))) p.

  Lemma cinst_tree p : tin p → cinst p = p.
  Proof.
    intros Hp. unfold cinst. rewrite (pt_inst_ext_root _ pvar); [apply pt_inst_pvar|].
    intros a Ha. apply in_tree_root in Hp as (b & Hb & Hbm). rewrite Hb in Ha. injection Ha as <-.
    unfold plist. rewrite lookup_app_l by (rewrite length_ids; lia). by rewrite ids_lookup.
  Qed.

  Lemma cinst_out p : pn_vb (m + length (bc_env C)) (pt_name p) → ¬ tin p →
    ¬ tin (cinst p) ∧ unb (cinst p) = op p.
  Proof.
    intros Hs Hp. apply pn_vb_root in Hs as (a & Ha & Hal).
    assert (m ≤ a) as Hm.
    { destruct (decide (a < m)) as [Hlt|]; [|lia]. exfalso. apply Hp, in_tree_root.
      exists a. split; [exact Ha|exact Hlt]. }
    assert (∃ e, bc_env C !! (a - m) = Some e) as [e He] by (apply lookup_lt_is_Some_2; lia).
    assert (cinst p = pt_inst (λ _, pt_inst (pshift m) e) p) as Ec.
    { unfold cinst. apply pt_inst_ext_root. intros b Hb. change (pt_root p) with (pn_root (pt_name p)) in Hb.
      rewrite Ha in Hb. injection Hb as <-. unfold plist. rewrite lookup_app_r by (rewrite length_ids; lia).
      rewrite length_ids, list_lookup_fmap, He. done. }
    split.
    - rewrite Ec. intros H. apply (pshift_not_tree m e). apply in_tree_root in H as (b & Hb & Hbm).
      apply in_tree_root. exists b. split; [|done].
      rewrite <-Hb, (pt_root_inst_var _ p). change (pt_root p) with (pn_root (pt_name p)). by rewrite Ha.
    - unfold unb, outer_pt. rewrite Ec, pt_inst_comp. apply pt_inst_ext_root. intros b Hb.
      change (pt_root p) with (pn_root (pt_name p)) in Hb. rewrite Ha in Hb. injection Hb as <-.
      unfold compose. rewrite pshift_back by (apply length_ids). unfold plist.
      rewrite lookup_app_r by (rewrite length_ids; lia). rewrite length_ids, He. done.
  Qed.

  Lemma binv_hyp x y : hyp_fact (hc_hyps (hc_open m C Γ)) (FLt x y) → binv x y.
  Proof.
    intros (C' & ys & Hin & Hat). simpl in Hin. apply elem_of_app in Hin as [Hin|Hin].
    - unfold hyps_inst in Hin. apply list_elem_of_fmap in Hin as ([C0 ys0] & Heq & Hin).
      injection Heq as -> ->.
      apply bcs_at_inst in Hat as ([u0 v0] & Hat & Heq). injection Heq as -> ->.
      pose proof (pshift_not_tree m u0). pose proof (pshift_not_tree m v0).
      split_and!; try tauto. intros _ _. unfold unb. rewrite !pshift_back by (apply length_ids).
      apply fl_h. by exists C0, ys0.
    - apply list_elem_of_singleton in Hin. injection Hin as -> ->.
      apply bcs_at_iff in Hat as ([x0 y0] & Hf & Hsc & Heq). cbn [bcs_inst bc_env bc_facts] in *.
      rewrite length_fmap, length_ids in Hsc. injection Heq as -> ->.
      change (binv (cinst x0) (cinst y0)).
      assert (cfact_at m C x0 y0) as Hcf by (split; [done|exact Hsc]).
      destruct Hsc as [Hsx Hsy].
      destruct (in_tree_dec m x0) as [Hx|Hx], (in_tree_dec m y0) as [Hy|Hy].
      + rewrite !cinst_tree by done. apply binv_tstep. split; [done|split; [done|left; exact Hcf]].
      + rewrite (cinst_tree x0) by done. destruct (cinst_out y0 Hsy Hy) as [Hy' Ey].
        split_and!; try tauto. intros _ _. exists x0, y0. rewrite Ey.
        refine (conj (rtc_refl _ _) (conj Hcf (conj Hy _))). by left.
      + rewrite (cinst_tree y0) by done. destruct (cinst_out x0 Hsx Hx) as [Hx' Ex].
        split_and!; try tauto. intros _ _. exists x0, y0. rewrite Ex.
        refine (conj Hx (conj _ (conj Hcf (conj Hy (rtc_refl _ _))))). by left.
      + destruct (cinst_out x0 Hsx Hx) as [Hx' Ex], (cinst_out y0 Hsy Hy) as [Hy' Ey].
        split_and!; try tauto. intros _ _. rewrite Ex, Ey. apply Hbr.
        split; [done|split; [done|left; exact Hcf]].
  Qed.

  Lemma binv_slt x y : slt W (hc_open m C Γ) x y → binv x y.
  Proof.
    unfold slt. induction 1 as [x y Hw|x y Hf|x y z _ IH1 _ IH2].
    - by apply binv_sw.
    - by apply binv_hyp.
    - by eapply binv_trans.
  Qed.
End cons_bridge.

(** The bridge condition makes an opening conservative: a fact between
    two shifted outer points in [hc_open m C Γ] holds in Γ already. *)
Lemma cons_open_conservative W Γ m C : cons_open W Γ m C →
  ∀ x y, slt W (hc_open m C Γ) (pt_inst (pshift m) x) (pt_inst (pshift m) y) → slt W Γ x y.
Proof.
  pose proof (facts_const_all W) as Hfc. intros Hbr x y H.
  destruct (binv_slt W Γ m C Hbr _ _ H) as [H1 _].
  specialize (H1 (pshift_not_tree m x) (pshift_not_tree m y)). unfold unb in H1.
  by rewrite !pshift_back in H1 by (apply length_ids).
Qed.

(** The converse. Each bridge of C is a derivation in [hc_open m C Γ]
    between two points outside the tree: its facts are hypotheses of the
    opening and its steps in the tree are facts of C or program order. *)
Lemma unb_shift m q : ¬ in_tree m q → pt_inst (pshift m) (unb m q) = q.
Proof.
  intros Hq. unfold unb. rewrite pt_inst_comp, (pt_inst_ext_root _ pvar); [apply pt_inst_pvar|].
  intros a Ha. destruct (decide (a < m)) as [Hlt|Hge].
  { exfalso. apply Hq, in_tree_root. by exists a. }
  unfold compose, plist. rewrite lookup_ge_None_2 by (rewrite length_ids; lia).
  rewrite pt_inst_pvar_at, length_ids. unfold pshift. f_equal. lia.
Qed.

Lemma cinst_shift m C p : pn_vb (m + length (bc_env C)) (pt_name p) → ¬ in_tree m p →
  cinst m C p = pt_inst (pshift m) (outer_pt m C p).
Proof.
  intros Hs Hp. destruct (cinst_out m C p Hs Hp) as [Hq Eq].
  by rewrite <-Eq, unb_shift.
Qed.

Lemma cfact_open W Γ m C x y : cfact_at m C x y → slt W (hc_open m C Γ) (cinst m C x) (cinst m C y).
Proof.
  intros [Hf Hs]. apply fl_h. exists (bcs_inst (pshift m) C), (ids m). split.
  - simpl. apply elem_of_app. right. by apply list_elem_of_singleton.
  - apply bcs_at_iff. exists (FLt x y). cbn [bcs_inst bc_env bc_facts].
    rewrite length_fmap, length_ids. split_and!; [done|done|done].
Qed.

Lemma tree_steps_open W Γ m C v u : rtc (tree_step m C) v u → sle W (hc_open m C Γ) v u.
Proof.
  induction 1 as [v|v w u (Hv & Hw & Hst) _ IH]; [by left|right].
  assert (slt W (hc_open m C Γ) v w) as Hvw.
  { destruct Hst as [Hf|[->| ->]].
    - rewrite <-(cinst_tree m C v Hv), <-(cinst_tree m C w Hw). by apply cfact_open.
    - apply sl_po.
    - apply sl_w, sw_lt_dpo. }
  destruct IH as [<-|IH]; [done|by eapply sl_trans].
Qed.

Lemma conserv_cons_open W Γ m C : conserv W Γ m C → cons_open W Γ m C.
Proof.
  intros Hc z y (Hz & Hy & Hb). apply Hc.
  assert (∀ p q, cfact_at m C p q → ¬ in_tree m p → cinst m C p = pt_inst (pshift m) (outer_pt m C p)) as Ep.
  { intros p q [_ [Hp _]] Hn. by apply cinst_shift. }
  assert (∀ p q, cfact_at m C p q → ¬ in_tree m q → cinst m C q = pt_inst (pshift m) (outer_pt m C q)) as Eq.
  { intros p q [_ [_ Hq]] Hn. by apply cinst_shift. }
  destruct Hb as [Hf|(v & u & Hzv & Hv & Hvu & Huy)].
  - rewrite <-(Ep z y Hf Hz), <-(Eq z y Hf Hy). by apply cfact_open.
  - rewrite <-(Ep z v Hzv Hz), <-(Eq u y Huy Hy).
    assert (in_tree m u) as Hu.
    { clear -Hv Hvu. induction Hvu as [|a b c (_ & Hb & _) _ IH]; [done|by apply IH]. }
    pose proof (cfact_open W Γ m C z v Hzv) as H1. rewrite (cinst_tree m C v Hv) in H1.
    pose proof (cfact_open W Γ m C u y Huy) as H2. rewrite (cinst_tree m C u Hu) in H2.
    eapply sl_trans; [exact H1|]. destruct (tree_steps_open W Γ m C v u Hvu) as [<-|H]; [done|].
    by eapply sl_trans.
Qed.

(** Conservativity equals the bridge condition, at m bound variables. *)
Lemma cons_open_iff W Γ m C : cons_open W Γ m C ↔ conserv W Γ m C.
Proof.
  pose proof (facts_const_all W) as Hfc. split; [intros H; exact (cons_open_conservative W Γ m C H)|apply conserv_cons_open].
Qed.

(** (wf-new) reads the facts and the number of outer points of C, which
    an instantiation keeps. *)
Lemma wf_new_inst σ C : wf_new C → wf_new (bcs_inst σ C).
Proof. destruct C as [env P]. unfold wf_new, new_step, bcs_inst. simpl. by rewrite length_fmap. Qed.

(** ** The substitution lemma *)

Lemma pt_inst_pup1_0 σ : pt_inst (pup 1 σ) (pvar 0) = pvar 0.
Proof. rewrite pt_inst_pvar_at. unfold pup. by rewrite decide_True by lia. Qed.

Local Ltac heads_p :=
  rewrite ?tenv_heads_pinst, ?lenv_heads_pinst, ?lenv_bot_pinst, ?heads_pinst, ?hbot_pinst,
    ?opt_heads_pinst, <-?set_map_union_L, <-?sf_pinst_unionb.

