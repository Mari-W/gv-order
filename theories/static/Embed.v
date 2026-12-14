(** * Typing at one bound N embeds into typing with bounds (co-tickets §3.3)

    [ntyped N] is the typing judgment of main 9cd6d958 at the mode
    [Some N], read over the syntax with tickets and bounds. Its rules
    read the tickets t.1 of a pair t and never its bound t.2, which is
    junk. E-New asks m1 + m2 ≤ N ([tsum_ok]) and E-Link asks
    a1 + m2 > N and a2 + m1 > N ([lgt]). [nptyped N] is process typing
    over it. P-Term asks the restricted pairs within N and the interface
    tickets at most N, P-Connect the cut pairs within N.

    The translation ⌜·⌝_u ([ty_bd u]) overwrites every bound with u, in
    types, in the payloads of session types, in contexts and in the
    interface annotations. At u = N the cost premises read the same
    numbers ([tpair_at], [tlink_at]), and every rule maps to its rule.

    - [ntyped_typed]: a derivation of [ntyped N] over contractive
      contexts translates to a derivation of [typed] at the lock-free
      mode [Some tt].
    - [nptyped_ptyped]: a derivation of [nptyped N] translates to a
      derivation of [ptyped] at the lock-free mode [Some tt].

    E-Box is the one rule that is not a direct translation. The target
    asks the body at every instance, whose payloads carry any bound, and
    the source gives the body only at instances that the translation
    reaches. The proof types the body at an instance of fresh session
    variables ([svars]), translates it, and instantiates the variables
    by [typed_sinst]. [typed_sinst] asks the contexts contractive
    (examples/SinstStuck.v shows why), so [ntyped_typed] asks it too.
    P-Term gives contractive contexts, and [nptyped_ptyped] asks
    nothing more. *)

From GV Require Export static.Sinst static.Conservativity static.PointSubstTyped.

(** ** The translation *)

Section bd.
  Context (u : fuel).

  Fixpoint ty_bd (T : ty) : ty :=
    match T with
    | TUnit => TUnit
    | TLolli ub lb c T1 U a => TLolli ub lb c (ty_bd T1) (ty_bd U) a
    | TProd T1 U => TProd (ty_bd T1) (ty_bd U)
    | TSum T1 U => TSum (ty_bd T1) (ty_bd U)
    | TBox ub c U => TBox ub c (ty_bd U)
    | TSess s x a t => TSess (sty_bd s) x a (t.1, u)
    | TExP n T1 => TExP n (ty_bd T1)
    | TAllP n T1 => TAllP n (ty_bd T1)
    | TAllS k T1 => TAllS k (ty_bd T1)
    | TImp lb C T1 a => TImp lb C (ty_bd T1) a
    | TFresh T1 => TFresh (ty_bd T1)
    | TAnd lb C T1 => TAnd lb C (ty_bd T1)
    end
  with sty_bd (s : sty) : sty :=
    match s with
    | SRcv m T => SRcv m (ty_bd T)
    | SSnd m T => SSnd m (ty_bd T)
    | SMu s' => SMu (sty_bd s')
    | SSeq s1 s2 => SSeq (sty_bd s1) (sty_bd s2)
    | SPlus s1 s2 => SPlus (sty_bd s1) (sty_bd s2)
    | SWith s1 s2 => SWith (sty_bd s1) (sty_bd s2)
    | s => s
    end.

  Lemma heads_bd T : heads (ty_bd T) = heads T.
  Proof. induction T; simpl; congruence. Qed.

  Lemma hbot_bd T : hbot (ty_bd T) = hbot T.
  Proof. induction T; simpl; rewrite ?heads_bd; try congruence; by destruct lb. Qed.

  Lemma unlimited_bd T : unlimited (ty_bd T) ↔ unlimited T.
  Proof. induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a| |]; simpl; tauto. Qed.

  Lemma plain_bd T : plain (ty_bd T) ↔ plain T.
  Proof. by destruct T. Qed.

  Lemma tfree_bd T : tfree T → tfree (ty_bd T).
  Proof. induction 1; simpl; by constructor. Qed.

  (** *** Point instantiation *)

  Lemma bd_pinst_mut :
    (∀ T σ, ty_bd (pinst_ty σ T) = pinst_ty σ (ty_bd T)) ∧
    (∀ s σ, sty_bd (pinst_sty σ s) = pinst_sty σ (sty_bd s)).
  Proof. split; [|done]. intros T. induction T; intros σ; simpl; congruence. Qed.

  Lemma ty_bd_pinst σ T : ty_bd (pinst_ty σ T) = pinst_ty σ (ty_bd T).
  Proof. apply bd_pinst_mut. Qed.

  Lemma bd_pscoped_mut :
    (∀ T k, pscoped k (ty_bd T) ↔ pscoped k T) ∧ (∀ s, sscoped (sty_bd s) ↔ sscoped s).
  Proof. apply ty_sty_mut_ind; intros; simpl; try done; naive_solver. Qed.

  Lemma pscoped_bd k T : pscoped k (ty_bd T) ↔ pscoped k T.
  Proof. apply bd_pscoped_mut. Qed.

  Lemma sscoped_bd s : sscoped (sty_bd s) ↔ sscoped s.
  Proof. apply bd_pscoped_mut. Qed.

  Lemma payload_at_bd m T x : payload_at m (ty_bd T) x = ty_bd (payload_at m T x).
  Proof. unfold payload_at, ty_inst. by rewrite ty_bd_pinst. Qed.

  Lemma ty_inst_bd xs T : ty_inst xs (ty_bd T) = ty_bd (ty_inst xs T).
  Proof. unfold ty_inst. by rewrite ty_bd_pinst. Qed.

  (** *** Session operations *)

  Lemma bd_sren_mut :
    (∀ T r, ty_bd (sren_ty r T) = sren_ty r (ty_bd T)) ∧
    (∀ s r, sty_bd (sren r s) = sren r (sty_bd s)).
  Proof. apply ty_sty_mut_ind; intros; simpl; congruence. Qed.

  Lemma sty_bd_sren r s : sty_bd (sren r s) = sren r (sty_bd s).
  Proof. apply bd_sren_mut. Qed.

  Lemma bd_sflip_mut :
    (∀ T k, ty_bd (sflip_ty k T) = sflip_ty k (ty_bd T)) ∧
    (∀ s k, sty_bd (sflip k s) = sflip k (sty_bd s)).
  Proof. apply ty_sty_mut_ind; intros; simpl; try congruence. all: by case_decide. Qed.

  Lemma sty_bd_sflip k s : sty_bd (sflip k s) = sflip k (sty_bd s).
  Proof. apply bd_sflip_mut. Qed.

  Lemma sty_bd_dual s : sty_bd (dual s) = dual (sty_bd s).
  Proof. induction s; simpl; try congruence. by rewrite sty_bd_sflip, IHs. Qed.

  Lemma sty_up_bd σ a : sty_bd (sty_up σ a) = sty_up (sty_bd ∘ σ) a.
  Proof. destruct a; simpl; [done|]. unfold compose. apply sty_bd_sren. Qed.

  Lemma iter_sty_up_bd k σ a :
    sty_bd (Nat.iter k sty_up σ a) = Nat.iter k sty_up (sty_bd ∘ σ) a.
  Proof.
    revert σ a. induction k as [|k IH]; intros σ a; simpl; [done|].
    rewrite sty_up_bd. apply sty_up_ext. intros b. apply IH.
  Qed.

  Lemma bd_sinst_mut :
    (∀ T σ, ty_bd (sinst_ty σ T) = sinst_ty (sty_bd ∘ σ) (ty_bd T)) ∧
    (∀ s σ, sty_bd (sinst σ s) = sinst (sty_bd ∘ σ) (sty_bd s)).
  Proof.
    apply ty_sty_mut_ind; intros; simpl; try congruence.
    all: try apply sty_bd_dual.
    all: try (rewrite H; f_equal; apply sinst_ty_ext; intros a; apply iter_sty_up_bd).
    all: try (rewrite H; f_equal; apply sinst_ext; intros a; apply sty_up_bd).
  Qed.

  Lemma ty_bd_sinst σ T : ty_bd (sinst_ty σ T) = sinst_ty (sty_bd ∘ σ) (ty_bd T).
  Proof. apply bd_sinst_mut. Qed.
  Lemma sty_bd_sinst σ s : sty_bd (sinst σ s) = sinst (sty_bd ∘ σ) (sty_bd s).
  Proof. apply bd_sinst_mut. Qed.

  Lemma ty_bd_sinst_map ss T :
    ty_bd (sinst_ty (slist ss) T) = sinst_ty (slist (sty_bd <$> ss)) (ty_bd T).
  Proof.
    rewrite ty_bd_sinst. apply sinst_ty_ext. intros a. unfold compose, slist.
    rewrite list_lookup_fmap, length_fmap. by destruct (ss !! a).
  Qed.

  Lemma sty_bd_unroll b : sty_bd (unroll b) = unroll (sty_bd b).
  Proof. unfold unroll. rewrite sty_bd_sinst. apply sinst_ext. by intros [|a]. Qed.

  Lemma sty_bd_hseq h s2 : sty_bd (hseq h s2) = hseq (sty_bd h) (sty_bd s2).
  Proof. destruct h as [| | | | | | |o r| |]; try done. destruct r; done. Qed.

  Lemma sfuel_bd s : sfuel (sty_bd s) = sfuel s.
  Proof. induction s; simpl; auto. Qed.

  Lemma unrN_bd k : ∀ s, unrN k (sty_bd s) = sty_bd <$> unrN k s.
  Proof.
    induction k as [|k IH]; intros s; [done|].
    destruct s; cbn [sty_bd unrN]; try done.
    - by rewrite <-sty_bd_unroll, IH.
    - rewrite IH. destruct (unrN k s1) as [h|]; cbn [fmap option_fmap option_map]; [|done].
      destruct h; cbn [sty_bd]; [| |..]; try apply IH.
      all: match goal with |- _ = _ <$> Some (hseq ?h ?s) => exact (f_equal Some (eq_sym (sty_bd_hseq h s))) end.
  Qed.

  Lemma unfoldS_bd s : unfoldS (sty_bd s) = sty_bd (unfoldS s).
  Proof. unfold unfoldS. rewrite sfuel_bd, unrN_bd. by destruct (unrN (sfuel s) s). Qed.

  Lemma idle_bd s : idle (sty_bd s) ↔ idle s.
  Proof.
    unfold idle. rewrite unfoldS_bd.
    destruct (unfoldS s); simpl; split; intros H; first [discriminate|done].
  Qed.

  Definition hview_bd (h : hview) : hview :=
    match h with
    | HRcv m T s => HRcv m (ty_bd T) (sty_bd s)
    | HSnd m T s => HSnd m (ty_bd T) (sty_bd s)
    | HVar a s => HVar a (sty_bd s)
    | HVarD a s => HVarD a (sty_bd s)
    | HPlus a b => HPlus (sty_bd a) (sty_bd b)
    | HWith a b => HWith (sty_bd a) (sty_bd b)
    | HStuck v => HStuck (sty_bd v)
    | h => h
    end.

  Lemma view_bd s : view (sty_bd s) = hview_bd (view s).
  Proof. destruct s as [| | | | | | |o r| |]; try done. by destruct o. Qed.

  Lemma hd_bd s : hd (sty_bd s) = hview_bd (hd s).
  Proof. unfold hd. by rewrite unfoldS_bd, view_bd. Qed.

  (** *** Equivalence and subtyping *)

  Lemma eqT_bd (ρ ρ' : sty → sty → Prop) T : ∀ U,
    (∀ s r, ρ s r → ρ' (sty_bd s) (sty_bd r)) → eqT ρ T U → eqT ρ' (ty_bd T) (ty_bd U).
  Proof.
    induction T; intros [] Hρ H; simpl in *; try done.
    all: destruct_and?; subst; split_and?; eauto.
    all: repeat case_match; subst; eauto.
  Qed.

  Lemma sequiv_bd s r : sequiv s r → sequiv (sty_bd s) (sty_bd r).
  Proof.
    intros H. apply (sequiv_coind (λ s r, ∃ s0 r0, s = sty_bd s0 ∧ r = sty_bd r0 ∧ sequiv s0 r0));
      [|eauto].
    clear. intros s r (s0 & r0 & -> & -> & H). apply sequiv_step in H.
    unfold eq_step in *. rewrite !hd_bd.
    hd_cases s0; hd_cases r0; simpl; try done.
    all: destruct_and?; subst; split_and?; eauto.
    all: try (eapply eqT_bd; [|done]; intros a b Hab; eauto).
  Qed.

  Lemma teq_bd T U : teq T U → teq (ty_bd T) (ty_bd U).
  Proof. apply eqT_bd. apply sequiv_bd. Qed.

  Lemma crT_bd T : ∀ U, crT T U → crT (ty_bd T) (ty_bd U).
  Proof.
    induction T; intros [] H; try done.
    all: try (by apply (teq_bd (TBox _ _ _) (TBox _ _ _))).
    all: try (by apply (teq_bd (TAllP _ _) (TAllP _ _))).
    all: try (by apply (teq_bd (TAllS _ _) (TAllS _ _))).
    all: try (by apply (teq_bd (TImp _ _ _ _) (TImp _ _ _ _))).
    all: simpl in *; destruct_and?; subst; split_and?; auto using teq_bd, sequiv_bd.
  Qed.

  Lemma ssub_bd s r : ssub s r → ssub (sty_bd s) (sty_bd r).
  Proof.
    intros H. apply (ssub_coind (λ x y, ∃ s r, x = sty_bd s ∧ y = sty_bd r ∧ ssub s r)); [|eauto].
    clear. intros x y (s & r & -> & -> & H). apply ssub_hd in H.
    unfold sub_step in *. rewrite !hd_bd.
    hd_cases s; hd_cases r; simpl in *; try done.
    all: destruct_and?; subst; split_and?; eauto 10 using crT_bd.
  Qed.

  (** *** Contractivity and free variables *)

  Lemma sk_bd s : sk (sty_bd s) = sk s.
  Proof. induction s; simpl; try done; congruence. Qed.

  Lemma ugv_bd s : ∀ a, ugv a (sty_bd s) = ugv a s.
  Proof. induction s; intros a'; simpl; try done; try (by rewrite IHs); by rewrite IHs1, IHs2, ?sk_bd. Qed.

  Lemma contr_bd_mut :
    (∀ T, tcontr (ty_bd T) = tcontr T) ∧ (∀ s, scontr (sty_bd s) = scontr s).
  Proof. apply ty_sty_mut_ind; intros; simpl in *; try done; try congruence. by rewrite ugv_bd, H. Qed.

  Lemma tcontr_bd T : tcontr (ty_bd T) = tcontr T.
  Proof. apply contr_bd_mut. Qed.
  Lemma scontr_bd s : scontr (sty_bd s) = scontr s.
  Proof. apply contr_bd_mut. Qed.

  Lemma fv_bd_mut : (∀ T, tfv (ty_bd T) = tfv T) ∧ (∀ s, sfv (sty_bd s) = sfv s).
  Proof. apply ty_sty_mut_ind; intros; simpl; congruence. Qed.

  Lemma tfv_bd T : tfv (ty_bd T) = tfv T.
  Proof. apply fv_bd_mut. Qed.

  Lemma sinsts_bd ss : sinsts (Some tt) ss → sinsts (Some tt) (sty_bd <$> ss).
  Proof.
    intros [[Hc Hs] _]. split; [split|]; [| |intros [=]].
    - apply Forall_fmap, Forall_forall. intros s Hin. change (contractive (sty_bd s)).
      unfold contractive. rewrite scontr_bd. by eapply Forall_forall in Hc.
    - apply Forall_fmap, Forall_forall. intros s Hin. change (sscoped (sty_bd s)).
      apply sscoped_bd. by eapply Forall_forall in Hs.
  Qed.

  (** *** Contexts and interfaces *)

  Definition tentry_bd (e : tentry) : tentry :=
    TE (sty_bd (te_sty e)) (te_pt e) (te_cr e) ((te_tk e).1, u).
  Definition tenv_bd (Θ : tenv) : tenv := tentry_bd <$> Θ.
  Definition lenv_bd (Δ : lenv) : lenv := fmap (M:=option) ty_bd <$> Δ.
  Definition senv_bd (Σ : senv) : senv := (λ e : sty * point, (sty_bd e.1, e.2)) <$> Σ.
  Definition iann_bd (η : iann) : iann := λ o, ((η o).1, ((η o).2.1, u)).

  Lemma tenv_bd_empty : tenv_bd ∅ = ∅.
  Proof. apply fmap_empty. Qed.

  Lemma tenv_bd_singleton o S x a m :
    tenv_bd {[o := TE S x a m]} = {[o := TE (sty_bd S) x a (m.1, u)]}.
  Proof. unfold tenv_bd. by rewrite map_fmap_singleton. Qed.

  Lemma tenv_bd_union Θ1 Θ2 : tenv_bd (Θ1 ∪ Θ2) = tenv_bd Θ1 ∪ tenv_bd Θ2.
  Proof. unfold tenv_bd. by rewrite map_fmap_union. Qed.

  Lemma tsplit_bd Θ Θ1 Θ2 : tsplit Θ Θ1 Θ2 → tsplit (tenv_bd Θ) (tenv_bd Θ1) (tenv_bd Θ2).
  Proof. intros [Hd ->]. split; [by apply map_disjoint_fmap|]. apply tenv_bd_union. Qed.

  Lemma tenv_heads_bd Θ : tenv_heads (tenv_bd Θ) = tenv_heads Θ.
  Proof.
    apply set_eq. intros y. rewrite !elem_of_tenv_heads. unfold tenv_bd.
    setoid_rewrite lookup_fmap. split.
    - intros (o & e & He & ->). destruct (Θ !! o) as [e0|] eqn:E; simplify_eq/=. eauto.
    - intros (o & e & He & ->). exists o, (tentry_bd e). by rewrite He.
  Qed.

  Lemma tenv_bd_pinst σ Θ : tenv_bd (tenv_pinst σ Θ) = tenv_pinst σ (tenv_bd Θ).
  Proof.
    unfold tenv_bd, tenv_pinst. rewrite <-!map_fmap_compose. apply map_fmap_ext.
    intros _ [S x a m] _. done.
  Qed.

  Lemma tenv_contr_bd Θ : tenv_contr Θ → tenv_contr (tenv_bd Θ).
  Proof.
    intros H o e He. unfold tenv_bd in He. rewrite lookup_fmap in He.
    destruct (Θ !! o) as [e0|] eqn:E; simplify_eq/=. rewrite scontr_bd. exact (H o e0 E).
  Qed.

  Lemma lenv_bd_lookup Δ i : lenv_bd Δ !! i = fmap (M:=option) ty_bd <$> Δ !! i.
  Proof. unfold lenv_bd. by rewrite list_lookup_fmap. Qed.

  Lemma lenv_only_bd Δ x T : lenv_only Δ x T → lenv_only (lenv_bd Δ) x (ty_bd T).
  Proof.
    intros [Hx Hy]. split; [by rewrite lenv_bd_lookup, Hx|].
    intros y σ' Hne Hσ. rewrite lenv_bd_lookup in Hσ.
    destruct (Δ !! y) as [[U|]|] eqn:E; simplify_eq/=. apply unlimited_bd. exact (Hy y U Hne E).
  Qed.

  Lemma lenv_split_bd Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → lenv_split (lenv_bd Δ) (lenv_bd Δ1) (lenv_bd Δ2).
  Proof.
    induction 1 as [|? ? ? _ IH|T ? ? ? _ IH|T ? ? ? _ IH|U ? ? ? HU _ IH];
      simpl; constructor; try done. by apply unlimited_bd.
  Qed.

  Lemma lenv_unl_bd Δ : lenv_unl Δ → lenv_unl (lenv_bd Δ).
  Proof.
    intros H o Ho. unfold lenv_bd in Ho. apply list_elem_of_fmap in Ho as (o' & -> & Ho').
    destruct (H o' Ho') as [->|(U & -> & HU)]; [by left|right].
    eexists _. split; [done|]. by apply unlimited_bd.
  Qed.

  Lemma lenv_heads_bd Δ : lenv_heads (lenv_bd Δ) = lenv_heads Δ.
  Proof. induction Δ as [|[T|] Δ IH]; simpl; rewrite ?heads_bd; congruence. Qed.

  Lemma lenv_bot_bd Δ : lenv_bot (lenv_bd Δ) = lenv_bot Δ.
  Proof. induction Δ as [|[T|] Δ IH]; simpl; rewrite ?hbot_bd; congruence. Qed.

  Lemma lenv_bd_pinst σ Δ : lenv_bd (lenv_pinst σ Δ) = lenv_pinst σ (lenv_bd Δ).
  Proof. induction Δ as [|[T|] Δ IH]; simpl; [done| |by f_equal]. rewrite ty_bd_pinst. by f_equal. Qed.

  Lemma lenv_bd_insert Δ i o : lenv_bd (<[i := o]> Δ) = <[i := fmap (M:=option) ty_bd o]> (lenv_bd Δ).
  Proof. unfold lenv_bd. by rewrite list_fmap_insert. Qed.

  Lemma lenv_contr_bd Δ : lenv_contr Δ → lenv_contr (lenv_bd Δ).
  Proof.
    intros H i T Hi. rewrite lenv_bd_lookup in Hi.
    destruct (Δ !! i) as [[T0|]|] eqn:E; simplify_eq/=. rewrite tcontr_bd. exact (H i T0 E).
  Qed.

  Lemma lfv_bd Δ : lfv (lenv_bd Δ) = lfv Δ.
  Proof. induction Δ as [|[T|] Δ IH]; simpl; [done| |done]. by rewrite tfv_bd, IH. Qed.

  Lemma allsub_ok_bd k T T' : allsub_ok k T T' → allsub_ok k (ty_bd T) (ty_bd T').
  Proof.
    apply (allsub_ok_map ty_bd id id);
      [intros; by apply teq_bd|intros; by rewrite tcontr_bd|intros; reflexivity].
  Qed.

  Lemma tage_bd c T T' : tage c T T' → tage c (ty_bd T) (ty_bd T').
  Proof.
    induction 1; cbn [ty_bd].
    - apply age_free. by apply tfree_bd.
    - by apply age_sess.
    - apply age_idle. by apply idle_bd.
    - by apply age_arr.
    - by apply age_prod.
    - by apply age_sum.
    - by apply age_exp.
    - by apply age_allp.
    - apply age_alls; [done|]. match goal with Hk : _ = 0 ∨ _ |- _ => destruct Hk as [-> | ->]; [by left|by right] end.
    - by apply age_imp.
    - by apply age_and.
      - by apply age_fresh.
  Qed.

  Lemma lage_bd c Δ Δ' : lage c Δ Δ' → lage c (lenv_bd Δ) (lenv_bd Δ').
  Proof. induction 1; simpl; constructor; auto using tage_bd. Qed.

  Lemma thage_bd c Θ Θ' : thage c Θ Θ' → thage c (tenv_bd Θ) (tenv_bd Θ').
  Proof.
    intros H o. specialize (H o). unfold tenv_bd. rewrite !lookup_fmap.
    destruct (Θ !! o) as [[S x a m]|], (Θ' !! o) as [[S' x' a' m']|]; simpl in *; try done.
    destruct H as (-> & -> & -> & Hc & -> & Hle). split_and!; try done.
    destruct Hc as [Hc|Hc]; [by left|right; by apply idle_bd].
  Qed.

  Lemma tsub_bd W Γ T T' : tsub W Γ T T' → tsub W Γ (ty_bd T) (ty_bd T').
  Proof.
    induction 1; cbn [ty_bd].
    - apply sub_unit.
    - by apply sub_arr.
    - by apply sub_prod.
    - by apply sub_sum.
    - apply sub_box; [done|by apply teq_bd].
    - apply sub_sess; [by apply ssub_bd|done].
    - by apply sub_exp.
    - by apply sub_allp.
    - apply sub_alls; [done|by apply allsub_ok_bd].
    - by apply sub_imp.
    - apply sub_and; [done| |done]. destruct H0 as [->|H0]; [by left|right].
      by rewrite heads_bd, hbot_bd.
    - by apply sub_fresh.
  Qed.

  Lemma tenv_ofk_bd η Σ : tenv_ofk (iann_bd η) (senv_bd Σ) = tenv_bd (tenv_ofk η Σ).
  Proof.
    apply map_eq. intros o. rewrite lookup_tenv_ofk. unfold tenv_bd, senv_bd.
    rewrite !lookup_fmap, lookup_tenv_ofk. by destruct (Σ !! o).
  Qed.

  Lemma senv_bd_union Σ1 Σ2 : senv_bd (Σ1 ∪ Σ2) = senv_bd Σ1 ∪ senv_bd Σ2.
  Proof. unfold senv_bd. by rewrite map_fmap_union. Qed.

  Lemma dom_senv_bd Σ : dom (senv_bd Σ) = dom Σ.
  Proof. unfold senv_bd. by rewrite dom_fmap_L. Qed.

  Lemma chans_of_bd Σ : chans_of (senv_bd Σ) = chans_of Σ.
  Proof. unfold chans_of. by rewrite dom_senv_bd. Qed.

  Lemma pfree_bd Σ : pfree Σ → pfree (senv_bd Σ).
  Proof. unfold pfree. by rewrite dom_senv_bd. Qed.

  Lemma senv_bd_dual Σ : senv_bd (senv_dual Σ) = senv_dual (senv_bd Σ).
  Proof.
    unfold senv_bd, senv_dual. rewrite !(kmap_fmap edual). rewrite <-!map_fmap_compose.
    apply map_fmap_ext. intros _ [s x] _. simpl. by rewrite sty_bd_dual.
  Qed.
End bd.

(** ** Fresh session variables *)

Lemma lenv_sinst_ids Δ : lenv_sinst SVar Δ = Δ.
Proof.
  induction Δ as [|[T|] Δ IH]; simpl; [done| |by rewrite IH].
  rewrite IH. do 2 f_equal. by apply sinst_id_mut.
Qed.

(** The instance α_M, …, α_{M+k−1}. *)
Definition svars (M k : nat) : list sty := (λ i, SVar (M + i)) <$> seq 0 k.

Lemma length_svars M k : length (svars M k) = k.
Proof. unfold svars. by rewrite length_fmap, length_seq. Qed.

Lemma slist_svars_lt M k a : a < k → slist (svars M k) a = SVar (M + a).
Proof. intros Ha. unfold slist, svars. by rewrite list_lookup_fmap, lookup_seq_lt. Qed.

Lemma slist_svars_ge M k a : k ≤ a → slist (svars M k) a = SVar (a - k).
Proof. intros Ha. unfold slist. rewrite lookup_ge_None_2 by (rewrite length_svars; lia). by rewrite length_svars. Qed.

Lemma sinsts_svars N M k : sinsts N (svars M k).
Proof.
  split; [split|].
  - apply Forall_fmap, Forall_forall. intros i _. by compute.
  - apply Forall_fmap, Forall_forall. intros i _. by compute.
  - intros _. apply Forall_fmap, Forall_forall. intros i _. by compute.
Qed.

(** The identity below M, the instance ss from M on. *)
Definition sfresh_inst (M : nat) (ss : list sty) : nat → sty :=
  λ b, if decide (b < M) then SVar b else slist ss (b - M).

Lemma sinst_ok_fresh N M ss : sinsts N ss → sinst_ok N (sfresh_inst M ss).
Proof.
  intros Hss. destruct (sinst_ok_slist N ss Hss) as (Hc & Hs & Hd).
  unfold sfresh_inst. split_and!.
  - intros a. case_decide; [done|apply Hc].
  - intros a. case_decide; [done|apply Hs].
  - intros HN a. case_decide; [done|by apply Hd].
Qed.

Lemma tsum_ok_fin_l N a b : tsum_ok (Some N) a b → is_Some a.
Proof. unfold tsum_ok. destruct a, b; simpl; try done; by eexists. Qed.

Lemma tsum_ok_fin_r N a b : tsum_ok (Some N) a b → is_Some b.
Proof. unfold tsum_ok. destruct a, b; simpl; try done; by eexists. Qed.

Lemma fle_some_fin N a : fle a (Some N) → is_Some a.
Proof. destruct a; simpl; [by eexists|done]. Qed.

(** ** The judgment at one bound N

    The rules of [typed] of main 9cd6d958 at the mode [Some N]. Only
    E-New, E-New-Field and E-Link differ from [typed], and they read the
    tickets t.1 against N. *)

Inductive ntyped (N : nat) (W : sworld) :
    tenv → hctx → lenv → sfuture → expr → ty → fuel → Prop :=
  | n_unit Γ Δ F :
      lenv_unl Δ →
      ntyped N W ∅ Γ Δ F EUnit TUnit (Some 0)
  | n_var Γ Δ F x T :
      lenv_only Δ x T →
      ntyped N W ∅ Γ Δ F (Var x) T (Some 0)
  | n_chan Γ Δ F o S x a m :
      lenv_unl Δ → fle a m.1 →
      ntyped N W {[o := TE S x a m]} Γ Δ F (Chan o) (TSess S x a m) (Some 0)
  | n_abs Θ Θh Γ Δ Δh F e T U ub lb c a :
      lbx_below_h W Γ lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
      thage a Θ Θh → lage a Δ Δh → tcontr T → plain T →
      ntyped N W Θh Γ (Some T :: Δh) (abs_fut ub) e U c →
      ntyped N W Θ Γ Δ F (Lam e) (TLolli ub lb c T U a) (Some 0)
  | n_app Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 :
      tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → ub_below_u W Γ ub F → plain T →
      ntyped N W Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1
        (TLolli ub lb c T U a1) c1 →
      thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
      ntyped N W Θ2' Γ Δ2' (sf_unionb F (lb_heads lb) (lb_bot lb)) e2 T c2 →
      fle c2 a1 →
      ntyped N W Θ Γ Δ F (App e1 e2) U (fadd c1 (fadd c2 c))
  | n_pair Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 :
      tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → plain T1 → plain T2 →
      ntyped N W Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 T1 c1 →
      thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
      ntyped N W Θ2' Γ Δ2' (sf_unionb F (heads T1) (hbot T1)) e2 T2 c2 →
      tage c2 T1 T1' →
      ntyped N W Θ Γ Δ F (Pair e1 e2) (TProd T1' T2) (fadd c1 c2)
  | n_letu Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 :
      tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
      ntyped N W Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1 TUnit c1 →
      thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
      ntyped N W Θ2' Γ Δ2' F e2 T c2 →
      ntyped N W Θ Γ Δ F (LetU e1 e2) T (fadd c1 c2)
  | n_letp Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 :
      tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
      ntyped N W Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e1
        (TProd T1 T2) c1 →
      thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
      ntyped N W Θ2' Γ (Some T2 :: Some T1 :: Δ2') F e2 T c2 →
      ntyped N W Θ Γ Δ F (LetP e1 e2) T (fadd c1 c2)
  | n_inj (i : bool) Θ Γ Δ F e T U c :
      tcontr (TSum T U) → plain T → plain U →
      ntyped N W Θ Γ Δ F e (if i then U else T) c →
      ntyped N W Θ Γ Δ F (Inj i e) (TSum T U) c
  | n_case Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 :
      tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 →
      ntyped N W Θ1 Γ Δ1 (sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2)) e
        (TSum T1 T2) c0 →
      thage c0 Θ2 Θ2' → lage c0 Δ2 Δ2' →
      ntyped N W Θ2' Γ (Some T1 :: Δ2') F e1 T c1 →
      ntyped N W Θ2' Γ (Some T2 :: Δ2') F e2 T c2 →
      ntyped N W Θ Γ Δ F (Case e e1 e2) T (fadd c0 (fmax c1 c2))
  | n_box Γ Δ F e m k C ub c U :
      lenv_unl Δ → tcontr U →
      (∀ ss, length ss = k → sinsts (Some tt) ss →
         ntyped N W ∅ (hc_open m C Γ)
           (lenv_pinst (pshift m) (Some (tbox m k C ub c U) :: Δ))
           (∅, Some (rest_of ub)) e (sinst_ty (slist ss) U) c) →
      ntyped N W ∅ Γ Δ F (EBox e) (tbox m k C ub c U) (Some 0)
  | n_force Θ Γ Δ F e m k C ub c U xs ss c0 :
      length xs = m → hold_at W Γ C xs → length ss = k → sinsts (Some tt) ss →
      ub_below_s W Γ (pt_inst (plist xs) <$> ub) F →
      ntyped N W Θ Γ Δ F e (tbox m k C ub c U) c0 →
      ntyped N W Θ Γ Δ F (EForce e) (sinst_ty (slist ss) (ty_inst xs U)) (fadd c0 (fadd (Some 1) c))
  | n_send Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 :
      unfoldS S0 = SSeq (SSnd m T) S → pscoped m T → below_ty W Γ x (payload_at m T x) →
      ub_below_s W Γ (Some x) F →
      ntyped N W Θ Γ Δ F e (TProd Tp (TSess S0 x aS mS)) c0 →
      tage (Some 1) Tp Tp' → tsub W Γ Tp' (payload_at m T x) →
      ntyped N W Θ Γ Δ F (ESend e) (TSess S x⁺ mS.1 mS) (fadd c0 (Some 1))
  | n_recv Θ Γ Δ F e S0 x m T S a mS c0 :
      unfoldS S0 = SSeq (SRcv m T) S → pscoped m T →
      ub_below_s W Γ (Some x) F →
      ntyped N W Θ Γ Δ F e (TSess S0 x a mS) c0 →
      ntyped N W Θ Γ Δ F (ERecv e) (TProd (payload_at m T x) (TSess S x⁺ mS.1 mS)) (fadd c0 (Some 1))
  | n_close Θ Γ Δ F e S0 x a mS c0 :
      unfoldS S0 = SEnd →
      ub_below_s W Γ (Some x) F →
      ntyped N W Θ Γ Δ F e (TSess S0 x a mS) c0 →
      ntyped N W Θ Γ Δ F (EClose e) TUnit (fadd c0 (Some 1))
  | n_select (i : bool) Θ Γ Δ F e S0 x S1 S2 a mS c0 :
      unfoldS S0 = SPlus S1 S2 →
      ub_below_s W Γ (Some x) F →
      ntyped N W Θ Γ Δ F e (TSess S0 x a mS) c0 →
      ntyped N W Θ Γ Δ F (ESel i e) (TSess (if i then S2 else S1) (sel_pt x i) mS.1 mS) (fadd c0 (Some 1))
  | n_branch Θ Γ Δ F e S0 x S1 S2 a mS c0 :
      unfoldS S0 = SWith S1 S2 →
      ub_below_s W Γ (Some x) F →
      ntyped N W Θ Γ Δ F e (TSess S0 x a mS) c0 →
      ntyped N W Θ Γ Δ F (EBra e)
        (TSum (TSess S1 (bra_pt x false) mS.1 mS) (TSess S2 (bra_pt x true) mS.1 mS)) (fadd c0 (Some 1))
  | n_link Θ Γ Δ F e S x a1 m1 a2 m2 c0 :
      ntyped N W Θ Γ Δ F e (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) c0 →
      lgt (Some N) a1 m2.1 → lgt (Some N) a2 m1.1 →
      ntyped N W Θ Γ Δ F (ELink e) TUnit c0
  | n_spawn Θ Γ Δ F e ub lb c' a c0 :
      ntyped N W Θ Γ Δ F e (TLolli ub lb c' TUnit TUnit a) c0 →
      ntyped N W Θ Γ Δ F (ESpawn e) TUnit c0
  | n_new Γ Δ F C S m1 m2 :
      lenv_unl Δ → new_ok (Some tt) W Γ C → tsum_ok (Some N) m1.1 m2.1 → scontr S →
      ntyped N W ∅ Γ Δ F ENew
        (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2)))
        (Some 0)
  | n_new_fld Γ Δ F x κ S m1 m2 :
      lenv_unl Δ → tsum_ok (Some N) m1.1 m2.1 → scontr S →
      ntyped N W ∅ Γ Δ F ENew
        (TProd (TSess S (x·κ) m1.1 m1) (TSess (dual S) (x·κ)‾ m2.1 m2)) (Some 0)
  | n_sub Θ Γ Δ F e T T' c c' :
      ntyped N W Θ Γ Δ F e T c → tsub W Γ T T' → fle c c' → (tcontr T → tcontr T') →
      ntyped N W Θ Γ Δ F e T' c'
  | n_pack Θ Γ Δ F e lb m C T xs c :
      length xs = m → hold_at W Γ C xs → ex_wf W Γ lb m C T → plain T →
      ntyped N W Θ Γ Δ F e (ty_inst xs T) c →
      ntyped N W Θ Γ Δ F e (TEx lb m C T) c
  | n_open Θ Γ Δ F e i lb m C T U c :
      Δ !! i = Some (Some (TEx lb m C T)) → ¬ unlimited T → cons_open W Γ m C →
      ntyped N W (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
        (<[i := Some T]> (lenv_pinst (pshift m) Δ))
        (sf_pinst (pshift m) F) e (pinst_ty (pshift m) U) c →
      ntyped N W Θ Γ Δ F e U c.

(** Process typing at one bound N, P-Term and P-Connect of main
    9cd6d958 at the mode [Some N]. *)
Inductive nptyped (N : nat) (η : iann) : sworld → senv → proc → ty → Prop :=
  | np_term W Σ ΘB C0 t T c :
      tfree T →
      (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
      (∀ o e, Σ !! o = Some e → scontr e.1) →
      (∀ c, c ∈ C0 → ∃ S x m m', tsum_ok (Some N) m.1 m'.1 ∧ scontr S ∧
         ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) →
      (∀ o, o ∈ dom Σ → fle (η o).2.1 (Some N)) →
      ntyped N W (tenv_ofk η Σ ∪ ΘB) hc_empty [] (∅, None) t T c →
      wok (Some tt) W →
      nptyped N η W Σ (C0, {[+ t +]}) T
  | np_connect W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T :
      nptyped N η W1 (Σ1 ∪ ΣC) (C1, E1) T →
      nptyped N η W2 (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit →
      chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
      C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
      (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2.1 (η (edual o)).2.1) →
      wok_overlap (Some tt) W1 W2 →
      nptyped N η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.

(** ** The embedding *)

Theorem ntyped_typed N W Θ Γ Δ F e T c :
  ntyped N W Θ Γ Δ F e T c → tenv_contr Θ → lenv_contr Δ →
  typed W (Some tt) (tenv_bd (Some N) Θ) Γ (lenv_bd (Some N) Δ) F e (ty_bd (Some N) T) c.
Proof.
  induction 1 as
    [Γ Δ F HΔ
    |Γ Δ F x T HΔ
    |Γ Δ F o S x a mt HΔ Hmt
    |Θ Θh Γ Δ Δh F e T U ub lb c a Hlb Hth Hlc HTc Hpl Hb IH
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 Hsp Hl Hub Hpl H1 IH1 Hta Hla H2 IH2 Hc
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 Hsp Hl Hp1 Hp2 H1 IH1 Hta Hla H2 IH2 Hag
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
    |i Θ Γ Δ F e T U c HTc Hp1 Hp2 H IH
    |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 Hsp Hl H0 IH0 Hta Hla H1 IH1 H2 IH2
    |Γ Δ F e m k C ub c U HΔ HUc Hb IH
    |Θ Γ Δ F e m k C ub c U xs ss c0 Hxs HC Hss Hsi Hub H IH
    |Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 Hu Hsc [Hbot Hh] Hub H IH Hag Hsub
    |Θ Γ Δ F e S0 x m T S a mS c0 Hu Hsc Hub H IH
    |Θ Γ Δ F e S0 x a mS c0 Hu Hub H IH
    |i Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
    |Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
    |Θ Γ Δ F e S x a1 m1 a2 m2 c0 H IH Hl1 Hl2
    |Θ Γ Δ F e ub lb c' a c0 H IH
    |Γ Δ F C S m1 m2 HΔ HC Hm HSc
    |Γ Δ F x κf S m1 m2 HΔ Hm HSc
    |Θ Γ Δ F e T T' c c' H IH Hsub Hc HTc
    |Θ Γ Δ F e lb m C T xs c Hxs HC Hwf Hp H IH
    |Θ Γ Δ F e i lb m C T U c Hi Hun Hcons H IH]; intros HΘ HΔc.
  - (* E-Unit *)
    rewrite tenv_bd_empty. by apply e_unit, lenv_unl_bd.
  - (* E-Var *)
    rewrite tenv_bd_empty. by apply e_var, lenv_only_bd.
  - (* E-Chan *)
    rewrite tenv_bd_singleton. cbn [ty_bd]. apply e_chan; [by apply lenv_unl_bd|exact Hmt].
  - (* E-Abs *)
    cbn [ty_bd]. eapply e_abs.
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact Hlb.
    + by apply thage_bd.
    + by apply lage_bd.
    + by rewrite tcontr_bd.
    + by apply plain_bd.
    + exact (IH (thage_contr _ _ _ Hth HΘ) (lenv_contr_some _ _ HTc (lage_contr _ _ _ Hlc HΔc))).
  - (* E-App *)
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2], (lenv_split_contr _ _ _ Hl HΔc) as [HΔ1 HΔ2].
    eapply e_app; [by apply tsplit_bd|by apply lenv_split_bd|exact Hub|by apply plain_bd| |by apply thage_bd|by apply lage_bd| |exact Hc].
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact (IH1 HΘ1 HΔ1).
    + exact (IH2 (thage_contr _ _ _ Hta HΘ2) (lage_contr _ _ _ Hla HΔ2)).
  - (* E-Pair *)
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2], (lenv_split_contr _ _ _ Hl HΔc) as [HΔ1 HΔ2].
    cbn [ty_bd]. eapply e_pair; [by apply tsplit_bd|by apply lenv_split_bd|by apply (plain_bd (Some N) T1)|by apply (plain_bd (Some N) T2)| |by apply thage_bd|by apply lage_bd| |by apply tage_bd].
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact (IH1 HΘ1 HΔ1).
    + rewrite heads_bd, hbot_bd. exact (IH2 (thage_contr _ _ _ Hta HΘ2) (lage_contr _ _ _ Hla HΔ2)).
  - (* E-LetU *)
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2], (lenv_split_contr _ _ _ Hl HΔc) as [HΔ1 HΔ2].
    eapply e_letu; [by apply tsplit_bd|by apply lenv_split_bd| |by apply thage_bd|by apply lage_bd|].
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact (IH1 HΘ1 HΔ1).
    + exact (IH2 (thage_contr _ _ _ Hta HΘ2) (lage_contr _ _ _ Hla HΔ2)).
  - (* E-LetP *)
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2], (lenv_split_contr _ _ _ Hl HΔc) as [HΔ1 HΔ2].
    pose proof (typed_scontr _ _ _ _ _ _ _ _ _ (IH1 HΘ1 HΔ1) (tenv_contr_bd _ _ HΘ1) (lenv_contr_bd _ _ HΔ1)) as HP.
    rewrite tcontr_bd in HP. cbn [tcontr] in HP. apply Is_true_andb in HP as [HT1 HT2].
    eapply e_letp; [by apply tsplit_bd|by apply lenv_split_bd| |by apply thage_bd|by apply lage_bd|].
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact (IH1 HΘ1 HΔ1).
    + exact (IH2 (thage_contr _ _ _ Hta HΘ2)
        (lenv_contr_some _ _ HT2 (lenv_contr_some _ _ HT1 (lage_contr _ _ _ Hla HΔ2)))).
  - (* E-Inj *)
    assert (tcontr (TSum (ty_bd (Some N) T) (ty_bd (Some N) U))) as HTc'
      by (change (tcontr (ty_bd (Some N) (TSum T U))); by rewrite tcontr_bd).
    destruct i; cbn [ty_bd]; apply e_inj; first [exact HTc'|by apply plain_bd|exact (IH HΘ HΔc)].
  - (* E-Case *)
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2], (lenv_split_contr _ _ _ Hl HΔc) as [HΔ1 HΔ2].
    pose proof (typed_scontr _ _ _ _ _ _ _ _ _ (IH0 HΘ1 HΔ1) (tenv_contr_bd _ _ HΘ1) (lenv_contr_bd _ _ HΔ1)) as HS.
    rewrite tcontr_bd in HS. cbn [tcontr] in HS. apply Is_true_andb in HS as [HT1 HT2].
    eapply e_case; [by apply tsplit_bd|by apply lenv_split_bd| |by apply thage_bd|by apply lage_bd| |].
    + rewrite tenv_heads_bd, lenv_heads_bd, lenv_bot_bd. exact (IH0 HΘ1 HΔ1).
    + exact (IH1 (thage_contr _ _ _ Hta HΘ2) (lenv_contr_some _ _ HT1 (lage_contr _ _ _ Hla HΔ2))).
    + exact (IH2 (thage_contr _ _ _ Hta HΘ2) (lenv_contr_some _ _ HT2 (lage_contr _ _ _ Hla HΔ2))).
  - (* E-Box: the body at fresh variables α_M, …, α_{M+k−1}, instantiated by ss' *)
    rewrite tenv_bd_empty. cbn [ty_bd].
    apply e_box_tbox; [by apply lenv_unl_bd|by rewrite tcontr_bd|].
    intros ss' Hk Hss'.
    remember ((tfv U - k) `max` lfv Δ) as M eqn:HM.
    assert (lenv_contr (lenv_pinst (pshift m) (Some (tbox m k C ub c U) :: Δ))) as Hctx
      by (apply lenv_contr_pinst, lenv_contr_some; done).
    pose proof (IH (svars M k) (length_svars M k) (sinsts_svars _ M k) tenv_contr_empty Hctx) as Hb0.
    rewrite tenv_bd_empty, ty_bd_sinst in Hb0.
    rewrite (sinst_ty_ext (ty_bd (Some N) U) (sty_bd (Some N) ∘ slist (svars M k)) (slist (svars M k))) in Hb0
      by (intros a; unfold compose; destruct (decide (a < k));
          [by rewrite slist_svars_lt|by rewrite slist_svars_ge by lia]).
    pose proof (typed_sinst _ _ _ _ _ _ _ _ _ Hb0 (sfresh_inst M ss') (sinst_ok_fresh _ M ss' Hss')
                  tenv_contr_empty (lenv_contr_bd _ _ Hctx)) as Hb1.
    rewrite tenv_sinst_empty in Hb1.
    assert (lenv_sinst (sfresh_inst M ss') (lenv_bd (Some N) (lenv_pinst (pshift m) (Some (tbox m k C ub c U) :: Δ))) =
            lenv_bd (Some N) (lenv_pinst (pshift m) (Some (tbox m k C ub c U) :: Δ))) as E1.
    { etransitivity; [|apply lenv_sinst_ids]. apply lenv_sinst_fv. intros a Ha.
      rewrite lfv_bd, lfv_pinst in Ha. simpl in Ha. unfold sfresh_inst. rewrite decide_True; [done|lia]. }
    assert (sinst_ty (sfresh_inst M ss') (sinst_ty (slist (svars M k)) (ty_bd (Some N) U)) =
            sinst_ty (slist ss') (ty_bd (Some N) U)) as E2.
    { rewrite sinst_ty_sinst. apply sinst_fv_mut. intros a Ha. rewrite tfv_bd in Ha. unfold compose.
      destruct (decide (a < k)) as [Hak|Hak].
      - rewrite slist_svars_lt by done. cbn [sinst]. unfold sfresh_inst.
        rewrite decide_False by lia. f_equal. lia.
      - rewrite slist_svars_ge by lia. cbn [sinst]. unfold sfresh_inst. rewrite decide_True by lia.
        unfold slist. rewrite lookup_ge_None_2 by lia. f_equal. lia. }
    rewrite E1, E2, lenv_bd_pinst in Hb1. exact Hb1.
  - (* E-Force *)
    rewrite ty_bd_sinst_map, <-ty_inst_bd.
    eapply e_force_at; [done|done|by rewrite length_fmap|by apply sinsts_bd|done|exact (IH HΘ HΔc)].
  - (* E-Send *)
    cbn [ty_bd].
    eapply e_send with (T := ty_bd (Some N) T) (S := sty_bd (Some N) S) (mS := (mS.1, Some N));
      [by rewrite unfoldS_bd, Hu|by apply pscoped_bd| |exact Hub|exact (IH HΘ HΔc)|by apply tage_bd|].
    + split; [by rewrite payload_at_bd, hbot_bd|].
      intros y Hy. apply Hh. by rewrite payload_at_bd, heads_bd in Hy.
    + rewrite payload_at_bd. by apply tsub_bd.
  - (* E-Recv *)
    cbn [ty_bd]. rewrite <-payload_at_bd.
    eapply e_recv with (T := ty_bd (Some N) T) (S := sty_bd (Some N) S) (mS := (mS.1, Some N));
      [by rewrite unfoldS_bd, Hu|by apply pscoped_bd|exact Hub|exact (IH HΘ HΔc)].
  - (* E-Close *)
    eapply e_close; [left; by rewrite unfoldS_bd, Hu|exact Hub|exact (IH HΘ HΔc)].
  - (* E-Select *)
    destruct i; cbn [ty_bd].
    + eapply (e_select _ _ true) with (S1 := sty_bd (Some N) S1) (S2 := sty_bd (Some N) S2) (mS := (mS.1, Some N));
        [by rewrite unfoldS_bd, Hu|exact Hub|exact (IH HΘ HΔc)].
    + eapply (e_select _ _ false) with (S1 := sty_bd (Some N) S1) (S2 := sty_bd (Some N) S2) (mS := (mS.1, Some N));
        [by rewrite unfoldS_bd, Hu|exact Hub|exact (IH HΘ HΔc)].
  - (* E-Branch *)
    cbn [ty_bd].
    eapply e_branch with (S1 := sty_bd (Some N) S1) (S2 := sty_bd (Some N) S2) (mS := (mS.1, Some N));
      [by rewrite unfoldS_bd, Hu|exact Hub|exact (IH HΘ HΔc)].
  - (* E-Link *)
    pose proof (IH HΘ HΔc) as IH'. cbn [ty_bd] in IH'. rewrite sty_bd_dual in IH'.
    eapply e_link; [exact IH'|by apply tlink_at|by apply tlink_at].
  - (* E-Spawn *)
    eapply e_spawn. exact (IH HΘ HΔc).
  - (* E-New *)
    rewrite tenv_bd_empty. cbn [ty_bd]. rewrite sty_bd_dual.
    eapply e_new_ex with (m1 := (m1.1, Some N)) (m2 := (m2.1, Some N));
      [by apply lenv_unl_bd|exact HC|by apply tpair_at
      |apply tfin_fin; exact (tsum_ok_fin_l _ _ _ Hm)|apply tfin_fin; exact (tsum_ok_fin_r _ _ _ Hm)
      |by rewrite scontr_bd].
  - (* E-New-Field *)
    rewrite tenv_bd_empty. cbn [ty_bd]. rewrite sty_bd_dual.
    eapply e_new_fld with (m1 := (m1.1, Some N)) (m2 := (m2.1, Some N));
      [by apply lenv_unl_bd|by apply tpair_at
      |apply tfin_fin; exact (tsum_ok_fin_l _ _ _ Hm)|apply tfin_fin; exact (tsum_ok_fin_r _ _ _ Hm)
      |by rewrite scontr_bd].
  - (* E-Sub *)
    eapply e_sub; [exact (IH HΘ HΔc)|by apply tsub_bd|done|by rewrite !tcontr_bd].
  - (* E-Pack *)
    cbn [ty_bd]. eapply e_pack_ex; [done|done| | |by apply plain_bd].
    + unfold ex_wf in *. by rewrite heads_bd, hbot_bd.
    + rewrite ty_inst_bd. exact (IH HΘ HΔc).
  - (* E-Open *)
    eapply e_open_ex with (i := i) (lb := lb) (m := m) (C := C) (T := ty_bd (Some N) T);
      [by rewrite lenv_bd_lookup, Hi|by rewrite unlimited_bd|exact Hcons|].
    assert (tcontr T) as HT by (by apply (HΔc i (TEx lb m C T))).
    pose proof (IH (tenv_contr_pinst _ _ HΘ) (lenv_contr_insert _ _ _ HT (lenv_contr_pinst _ _ HΔc))) as IH'.
    rewrite tenv_bd_pinst, lenv_bd_insert, lenv_bd_pinst, ty_bd_pinst in IH'. exact IH'.
Qed.

Theorem nptyped_ptyped N η W Σ p T :
  nptyped N η W Σ p T →
  ptyped (Some tt) (iann_bd (Some N) η) W (senv_bd (Some N) Σ) p (ty_bd (Some N) T).
Proof.
  induction 1 as [W Σ ΘB C0 t T c HT HB HC Hp HΣc Hd Htk Ht HW
                 |W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T _ IH1 _ IH2 H12 H1C H2C HC12 HC1 HC2 Hs HW].
  - assert (tenv_contr (tenv_ofk η Σ ∪ ΘB)) as Hctr.
    { intros o e He. apply lookup_union_Some_raw in He as [He|[_ He]].
      - rewrite lookup_tenv_ofk in He. destruct (Σ !! o) as [e0|] eqn:E; simplify_eq/=. exact (HΣc o e0 E).
      - assert (ech o ∈ C0) as Ho by (apply HB; by eapply elem_of_dom_2).
        destruct (Hd (ech o) Ho) as (S & x & m & m' & _ & HS & H1 & H2).
        destruct o as [ch|ch]; simpl in *; rewrite ?H1, ?H2 in He; simplify_eq/=; [done|by rewrite scontr_dual]. }
    apply (p_term (Some tt) (iann_bd (Some N) η) W (senv_bd (Some N) Σ) (tenv_bd (Some N) ΘB) C0 t (ty_bd (Some N) T) c).
    + by apply tfree_bd.
    + intros o. unfold tenv_bd. rewrite dom_fmap_L. apply HB.
    + by rewrite chans_of_bd.
    + by apply pfree_bd.
    + intros o e. unfold senv_bd. rewrite lookup_fmap. destruct (Σ !! o) as [e0|] eqn:E; [|done].
      intros [= <-]. simpl. rewrite scontr_bd. exact (HΣc o e0 E).
    + intros ch Hch. destruct (Hd ch Hch) as (S & x & m & m' & Hm & HS & H1 & H2).
      exists (sty_bd (Some N) S), x, (m.1, Some N), (m'.1, Some N). split_and!.
      * by apply tpair_at.
      * apply tfin_fin. exact (tsum_ok_fin_l _ _ _ Hm).
      * apply tfin_fin. exact (tsum_ok_fin_r _ _ _ Hm).
      * by rewrite scontr_bd.
      * unfold tenv_bd. by rewrite lookup_fmap, H1.
      * unfold tenv_bd. rewrite lookup_fmap, H2, <-sty_bd_dual. done.
    + intros o Ho. rewrite dom_senv_bd in Ho. apply tfin_fin. exact (fle_some_fin _ _ (Htk o Ho)).
    + rewrite tenv_ofk_bd, <-tenv_bd_union.
      assert (lenv_contr []) as Hnil by (intros i T' Hi; by rewrite lookup_nil in Hi).
      exact (ntyped_typed _ _ _ _ _ _ _ _ _ Ht Hctr Hnil).
    + exact HW.
  - rewrite senv_bd_union, <-(chans_of_bd (Some N) ΣC).
    apply p_connect.
    + by rewrite <-senv_bd_union.
    + rewrite senv_bd_union, senv_bd_dual in IH2. exact IH2.
    + by rewrite !chans_of_bd.
    + by rewrite !chans_of_bd.
    + by rewrite !chans_of_bd.
    + exact HC12.
    + by rewrite !chans_of_bd.
    + by rewrite !chans_of_bd.
    + intros o Ho. rewrite dom_senv_bd in Ho. by apply tpair_at, Hs.
    + exact HW.
Qed.
