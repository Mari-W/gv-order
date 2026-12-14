(** * Readiness and futures (stage S3, proposal §2.6)

    Readiness ready_W excludes circular waiting. It is the readiness of
    theories/relation/Readiness.v with one entry per end. A term with
    future F that is stable and reducible offers some held ends, and every
    offered end lies below the dual point of every held end it does not
    offer, and below every point of F. A process offers some interface
    end, and every interface end it holds and does not offer has an
    offered end below its dual point. An end at Skip counts, because the
    deadlock-free mode closes it ([close_ok], types/Types.v). A link
    redex compares nothing.

    The environments of the relation map an end to a session type at a
    point, S@x, with no credit: Θ and Σ share the type [senv] of
    static/Contexts.v. Ends have their own names, so an end offered by a
    label is the subject of the label, and no polarity test picks an
    entry. *)

From GV Require Export lang.Safety static.Typing.

(** ** Heads, lower and upper points

    heads(o : S@x) = {x‾}. The lower point of a closure bounds its heads
    from below, l ≼ heads Θ, and its upper point bounds the future of
    its caller from below, u ≺ F. *)

Definition senv_heads (Θ : senv) : gset point :=
  list_to_set ((λ oe : cend * (sty * point), (oe.2.2)‾) <$> map_to_list Θ).

Lemma elem_of_senv_heads Θ y : y ∈ senv_heads Θ ↔ ∃ o S x, Θ !! o = Some (S, x) ∧ y = x‾.
Proof.
  unfold senv_heads. rewrite elem_of_list_to_set, list_elem_of_fmap. split.
  - intros ([o [S x]] & -> & Ho). apply elem_of_map_to_list in Ho. eauto.
  - intros (o & S & x & Ho & ->). exists (o, (S, x)). split; [done|].
    by apply elem_of_map_to_list.
Qed.

Lemma senv_heads_empty : senv_heads ∅ = ∅.
Proof. unfold senv_heads. by rewrite map_to_list_empty. Qed.


Definition ub_lt (W : world) (ub : option point) (F : gset point) : Prop :=
  match ub with None => True | Some x => ∀ y, y ∈ F → W ⊢ x ≺ y end.

(** u ≺ F for the upper point of an arrow (entry 12). ⊤ admits only the
    empty future. *)
Definition ub_ltu (W : world) (ub : ubound) (F : gset point) : Prop :=
  match ub with UNone => True | UPt x => ∀ y, y ∈ F → W ⊢ x ≺ y | UTop => F = ∅ end.

Lemma ub_ltu_of W o F : ub_ltu W (ubound_of o) F ↔ ub_lt W o F.
Proof. by destruct o. Qed.

Lemma ub_ltu_empty W ub : ub_ltu W ub ∅.
Proof. destruct ub; simpl; set_solver. Qed.

Definition lbx_le (W : world) (lb : lbound) (H : gset point) : Prop :=
  match lb with LBot => True | LNone => H = ∅ | LPt x => ∀ y, y ∈ H → w_le W x y end.

(** C holds at the instance xs in W. *)
Definition wholds (W : world) (C : bcs) (xs : list point) : Prop :=
  ∀ x y, bcs_at C xs (FLt x y) → W ⊢ x ≺ y.

Lemma w_le_mono W W' x y : W ⊑ W' → w_le W x y → w_le W' x y.
Proof. intros HW [->|H]; [by left|right; by eapply w_lt_mono]. Qed.


Lemma ub_lt_mono W W' ub F : W ⊑ W' → ub_lt W ub F → ub_lt W' ub F.
Proof. intros HW. destruct ub; simpl; [|done]. intros Hl y Hy. eauto using w_lt_mono. Qed.

Lemma ub_ltu_mono W W' ub F : W ⊑ W' → ub_ltu W ub F → ub_ltu W' ub F.
Proof. intros HW. destruct ub; simpl; try done. intros Hl y Hy. eauto using w_lt_mono. Qed.

Lemma lbx_le_mono W W' lb H : W ⊑ W' → lbx_le W lb H → lbx_le W' lb H.
Proof. intros HW. destruct lb; simpl; try done. intros Hl y Hy. eauto using w_le_mono. Qed.

Lemma wholds_mono W W' C xs : W ⊑ W' → wholds W C xs → wholds W' C xs.
Proof. intros HW H x y Hxy. eapply w_lt_mono; [done|]. by apply H. Qed.

(** ** Offered ends *)

(** The ends a session label acts on. *)
Definition sends (σ : slabel) : gset cend :=
  match σ with
  | SSend o _ | SRecv o _ | SClose o | SSel o _ | SBra o _ => {[o]}
  | SLink os => os
  end.

Definition offered_t (Θ : senv) (t : expr) (o : cend) : Prop :=
  o ∈ dom Θ ∧ ∃ σ t', tstep t (LSess σ) t' ∧ o ∈ sends σ.

Definition offered_p (Σ : senv) (p : proc) (o : cend) : Prop :=
  o ∈ dom Σ ∧ ∃ σ p', pstep p (PSess σ) p' ∧ o ∈ sends σ.

(** ** Stability and links *)

(** No step but an offer. *)
Definition stable_t (t : expr) : Prop := ∀ α t', tstep t α t' → ∃ σ, α = LSess σ.

(** No τ step. *)
Definition stable_p (p : proc) : Prop := ∀ p', ¬ preduction p p'.

(** A link redex. A link never waits, so it compares nothing. *)
Definition link_t (t : expr) : Prop := ∃ os t', tstep t (LSess (SLink os)) t'.
Definition link_p (p : proc) : Prop := ∃ os p', pstep p (PSess (SLink os)) p'.

(** ** ready_W *)

(** Every offered end at u lies below x‾ for every held end at x it does
    not offer, and below every point of F. An end at Skip counts. In the
    deadlock-free mode a partner may wait to close it. *)
Definition below_rest (W : world) (Θ : senv) (off : cend → Prop) (F : gset point) : Prop :=
  ∀ o S x, off o → Θ !! o = Some (S, x) →
    (∀ o' S' x', Θ !! o' = Some (S', x') → ¬ off o' → W ⊢ x ≺ x'‾) ∧
    (∀ y, y ∈ F → W ⊢ x ≺ y).

(** Every held end at x that is not offered has an offered end below
    x‾. *)
Definition above_offered (W : world) (Σ : senv) (off : cend → Prop) : Prop :=
  ∀ o S x, Σ !! o = Some (S, x) → ¬ off o →
    ∃ o' S' x', off o' ∧ Σ !! o' = Some (S', x') ∧ W ⊢ x' ≺ x‾.

(** ready_W(Θ ∣ F, t). E asks it only of a reducible term, so a
    stable term offers a held end. *)
Definition ready_t (W : world) (Θ : senv) (F : gset point) (t : expr) : Prop :=
  stable_t t →
    (∃ o, offered_t Θ t o) ∧ (link_t t ∨ below_rest W Θ (offered_t Θ t) F).

(** ready_W(Σ, p). P asks it only of a reducible process, so a stable
    process is at a link or offers an end of Σ. *)
Definition ready_p (W : world) (Σ : senv) (p : proc) : Prop :=
  stable_p p →
    link_p p ∨ ((∃ o, offered_p Σ p o) ∧ above_offered W Σ (offered_p Σ p)).

Notation "'ready' '_' W ( Θ ∣ F , t )" := (ready_t W Θ F t)
  (at level 10, W at level 0, format "'ready'  '_'  W ( Θ  ∣  F ,  t )").
Notation "'ready' '_' W ( Σ , p )" := (ready_p W Σ p)
  (at level 10, W at level 0, format "'ready'  '_'  W ( Σ ,  p )").

(** ** Basic facts *)

Lemma below_rest_future W Θ off F F' :
  F' ⊆ F → below_rest W Θ off F → below_rest W Θ off F'.
Proof.
  intros HF H o S x Ho Hx. destruct (H o S x Ho Hx) as [H1 H2].
  split; [done|]. intros y Hy. apply H2. set_solver.
Qed.

Lemma ready_t_future W Θ t F F' : F' ⊆ F → ready _ W(Θ ∣ F, t) → ready _ W(Θ ∣ F', t).
Proof.
  intros HF H Hs. destruct (H Hs) as [? [?|?]]; split; [done|by left|done|].
  right. by eapply below_rest_future.
Qed.

(** ** The order condition of a session step

    A session step on o at x asks x below the dual point of every other
    held end, an end at Skip included as in [below_rest], and below
    every point of F, the condition RT-Below
    reads for its subject o. A link step asks nothing. E asks it in the
    step obligations O-Send, O-Recv, O-Close, O-Select and O-Branch, so
    readiness is a consequence of E ([ready_of_steps]) and implies the
    condition back ([ready_below_end]). *)
Definition below_end (W : world) (Θ : senv) (o : cend) (x : point) (F : gset point) : Prop :=
  (∀ o' S' x', o' ≠ o → Θ !! o' = Some (S', x') → W ⊢ x ≺ x'‾) ∧
  (∀ y, y ∈ F → W ⊢ x ≺ y).

Lemma below_end_future W Θ o x F F' : F' ⊆ F → below_end W Θ o x F → below_end W Θ o x F'.
Proof. intros HF [H1 H2]. split; [done|]. intros y Hy. apply H2. set_solver. Qed.

(** The end a session label acts on, none for a link. *)
Definition ssubj (σ : slabel) : option cend :=
  match σ with
  | SSend o _ | SRecv o _ | SClose o | SSel o _ | SBra o _ => Some o
  | SLink _ => None
  end.

Lemma ssubj_sends σ o : ssubj σ = Some o → sends σ = {[o]}.
Proof. destruct σ; simpl; intros H; try discriminate; by injection H as ->. Qed.

(** An action that admits a session label on o admits only session
    labels on o. *)
Lemma offers_subj a σ o α :
  offers a (LSess σ) → ssubj σ = Some o → offers a α → ∃ σ', α = LSess σ' ∧ ssubj σ' = Some o.
Proof.
  intros H1 H2 H3.
  destruct a as [| | |v|o1|o1 v|o1|o1 o2|o1 i|o1];
    destruct σ as [o0 w|o0 w|o0|o0 j|o0 j|os]; simpl in H1, H2; try contradiction; try discriminate.
  all: injection H2 as <-.
  all: destruct α as [| |c|v'|σ']; simpl in H3; try contradiction.
  all: destruct σ' as [o3 w'|o3 w'|o3|o3 j'|o3 j'|os']; simpl in H3; try contradiction.
  all: eexists; split; [reflexivity|]; simpl; destruct_and?; by subst.
Qed.

(** A term has one redex. A session step on o makes it stable, without a
    link step, and every session step of it acts on o. *)
Lemma sess_step_one e σ e' o :
  tstep e (LSess σ) e' → ssubj σ = Some o →
  stable_t e ∧ ¬ link_t e ∧ (∀ σ' e'', tstep e (LSess σ') e'' → ssubj σ' = Some o).
Proof.
  intros Hst Ho. destruct (act_step _ _ _ Hst) as (a & Ha & Hoff).
  assert (∀ α e'', tstep e α e'' → ∃ σ', α = LSess σ' ∧ ssubj σ' = Some o) as Hall.
  { intros α e'' Hs. destruct (act_step _ _ _ Hs) as (a' & Ha' & Hoff').
    rewrite Ha in Ha'. injection Ha' as <-. exact (offers_subj _ _ _ _ Hoff Ho Hoff'). }
  split_and!.
  - intros α e'' Hs. destruct (Hall _ _ Hs) as (σ' & -> & _). by exists σ'.
  - intros (os & e'' & Hs). destruct (Hall _ _ Hs) as (σ' & Heq & Hσ').
    injection Heq as <-. simpl in Hσ'. discriminate.
  - intros σ' e'' Hs. destruct (Hall _ _ Hs) as (σ'' & Heq & Hσ). by injection Heq as <-.
Qed.

Lemma red_step e : ¬ irred e → ∃ α e', tstep e α e'.
Proof.
  intros Hni. destruct (act e) as [a|] eqn:Ha.
  - destruct (act_offer e a (alabel a) Ha (offers_alabel a)) as [e' Hst]. eauto.
  - exfalso. apply Hni. by apply act_None_irred.
Qed.

(** Readiness from the step conditions: a link step holds an end, and a
    session step on o finds o at x with the order condition. *)
Lemma ready_of_steps W Θ F e :
  ¬ irred e →
  (∀ os e', tstep e (LSess (SLink os)) e' → ∃ o, o ∈ os ∧ o ∈ dom Θ) →
  (∀ σ e' o, tstep e (LSess σ) e' → ssubj σ = Some o →
     ∃ S x, Θ !! o = Some (S, x) ∧ below_end W Θ o x F) →
  ready _ W(Θ ∣ F, e).
Proof.
  intros Hni Hl Hs Hstab. destruct (red_step e Hni) as (α & e' & Hst).
  destruct (Hstab _ _ Hst) as [σ ->].
  destruct (ssubj σ) as [o|] eqn:Ho.
  - destruct (Hs _ _ _ Hst Ho) as (S & x & Hx & [Hb HF]).
    destruct (sess_step_one _ _ _ _ Hst Ho) as (_ & _ & Hone).
    assert (offered_t Θ e o) as Hoff.
    { split; [by eapply elem_of_dom_2|]. exists σ, e'. split; [done|].
      rewrite (ssubj_sends _ _ Ho). set_solver. }
    split; [by exists o|]. right.
    intros o1 S1 x1 [_ (σ1 & e1 & Hst1 & Hin1)] Hx1.
    rewrite (ssubj_sends _ _ (Hone _ _ Hst1)) in Hin1. apply elem_of_singleton in Hin1 as ->.
    rewrite Hx in Hx1. injection Hx1 as <- <-. split; [|done].
    intros o' S' x' Hx' Hno. apply (Hb o' S' x'); [|done].
    intros ->. by apply Hno.
  - destruct σ as [o0 w|o0 w|o0|o0 j|o0 j|os]; simpl in Ho; try discriminate.
    destruct (Hl _ _ Hst) as (o & Hos & Hdom). split.
    + exists o. split; [done|]. by exists (SLink os), e'.
    + left. by exists os, e'.
Qed.

(** The order condition from readiness. *)
Lemma ready_below_end W Θ F e σ e' o S x :
  ready _ W(Θ ∣ F, e) → tstep e (LSess σ) e' → ssubj σ = Some o → Θ !! o = Some (S, x) →
  below_end W Θ o x F.
Proof.
  intros Hr Hst Ho Hx. destruct (sess_step_one _ _ _ _ Hst Ho) as (Hstab & Hnl & Hone).
  destruct (Hr Hstab) as [_ [Hl|Hb]]; [done|].
  assert (offered_t Θ e o) as Hoff.
  { split; [by eapply elem_of_dom_2|]. exists σ, e'. split; [done|].
    rewrite (ssubj_sends _ _ Ho). set_solver. }
  destruct (Hb o S x Hoff Hx) as [H1 H2]. split; [|done].
  intros o' S' x' Hne Hx'. apply (H1 o' S' x' Hx').
  intros [_ (σ1 & e1 & Hst1 & Hin1)]. rewrite (ssubj_sends _ _ (Hone _ _ Hst1)) in Hin1.
  apply elem_of_singleton in Hin1. by apply Hne.
Qed.

(** ** Semantic placements of a new point (2026-12-14, split-fresh)

    The semantic forms of (gen-new) in a ranked world and of (acyc-new)
    in a strict world, with the environment of the constraint already
    instantiated, moved here from compat/Redex.v so that the relation
    can read them. A placement of a new point is an existing point
    (E-At), with no condition, or a fresh base under a constraint C
    (E-Fresh), which the world has to admit. *)
(** The semantic form of (gen-new) in the ranked world W, with the
    environment of C already instantiated. *)
Definition gen_new_sem (W : world) (C : bcs) : Prop :=
  well_founded (new_step C) ∧
  (∀ x y, cfact C x y → ¬ in_tree0 x → ¬ in_tree0 y → W ⊢ ctx_pt C x ≺ ctx_pt C y) ∧
  ∃ Sr : point → list point → Prop,
    (∀ s T, Sr s T → T ≠ []) ∧
    (∀ u y, cfact C u y → in_tree0 u → ¬ in_tree0 y →
       ∃ T, Sr u T ∧ ∀ t, t ∈ T → W ⊢ t ≺ ctx_pt C y) ∧
    (∀ s T s', Sr s T → new_step C s' s →
       ∃ T', Sr s' T' ∧ ∀ t', t' ∈ T' → ∃ t, t ∈ T ∧ W ⊢ t' ≺ t) ∧
    (∀ s T z, Sr s T → cfact C z s → ¬ in_tree0 z → ∃ t, t ∈ T ∧ W ⊢ ctx_pt C z ≺ t).

Lemma gen_new_sem_mono W W' C : W ⊑ W' → gen_new_sem W C → gen_new_sem W' C.
Proof.
  intros HW (Hwf & Hcc & Sr & Hne & Hex & Hst & Hen). split_and!; [done| |exists Sr; split_and!; [done| | |]].
  - intros. eapply w_lt_mono; [exact HW|]. by apply Hcc.
  - intros u y Hf Hu Hy. destruct (Hex u y Hf Hu Hy) as (T & HT & H). exists T. split; [done|].
    intros t Ht. eapply w_lt_mono; [exact HW|]. by apply H.
  - intros s T s' HT Hs. destruct (Hst s T s' HT Hs) as (T' & HT' & H). exists T'. split; [done|].
    intros t' Ht'. destruct (H t' Ht') as (t & Ht & Hlt). exists t. split; [done|]. by eapply w_lt_mono.
  - intros s T z HT Hf Hz. destruct (Hen s T z HT Hf Hz) as (t & Ht & Hlt). exists t. split; [done|].
    by eapply w_lt_mono.
Qed.

(** The semantic form of (acyc-new) in the world W, with the
    environment of C already instantiated. *)
Definition acyc_new_sem (W : world) (C : bcs) : Prop :=
  (∀ x, in_tree0 x → ¬ tc (new_step C) x x) ∧
  (∀ z y, cbridge C z y → W ⊢ ctx_pt C z ≺ ctx_pt C y).

Lemma acyc_new_sem_mono W W' C : W ⊑ W' → acyc_new_sem W C → acyc_new_sem W' C.
Proof. intros HW [H1 H2]. split; [done|]. intros z y Hb. eapply w_lt_mono; [exact HW|]. by apply H2. Qed.

(** A strict world asks (acyc-new), a ranked world (gen-new), which
    implies (acyc-new) ([gen_new_acyc], compat/Redex.v). Excluded
    middle enters only at a ranked world. *)
Definition new_sem (W : world) (C : bcs) : Prop :=
  acyc_new_sem W C ∧ (wranked W → gen_new_sem W C).

Lemma new_sem_mono W W' C : W ⊑ W' → new_sem W C → new_sem W' C.
Proof.
  intros HW [H1 H2]. split; [by eapply acyc_new_sem_mono|].
  intros Hr. eapply gen_new_sem_mono; [exact HW|]. apply H2. by apply (wext_ranked W W').
Qed.

Definition place_sem (W : world) (ρ : place) : Prop :=
  match ρ with PAt _ => True | PFresh C => new_sem W C end.

Lemma place_sem_mono W W' ρ : W ⊑ W' → place_sem W ρ → place_sem W' ρ.
Proof. destruct ρ; [done|]. apply new_sem_mono. Qed.

Lemma place_sem_at W p : place_sem W (PAt p).
Proof. exact I. Qed.

(** The types a И type reaches by placements. E at Иι. T reads E at
    every placed type, so the readers of one unfolding of E are read at
    these types ([MEbody_mono], relation/Relation.v). *)
Inductive fdesc : ty → ty → Prop :=
  | fdesc_refl T : fdesc T T
  | fdesc_place T T0 ρ : fdesc T (TFresh T0) → fdesc T (placed T0 ρ).

Lemma fdesc_trans T T' T'' : fdesc T T' → fdesc T' T'' → fdesc T T''.
Proof. intros H1 H2. induction H2 as [|T1 T0 ρ _ IH]; [exact H1|exact (fdesc_place _ _ _ (IH H1))]. Qed.

Lemma fdesc_plain T T' : plain T → fdesc T T' → T' = T.
Proof. intros Hp H. induction H as [|T1 T0 ρ H IH]; [done|]. exfalso. rewrite <-(IH Hp) in Hp. exact Hp. Qed.

