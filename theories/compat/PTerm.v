(** * P-Term (stage S4)

    A single thread in E at the empty future, over the interface Σ and the
    ends Θ_B of the restricted channels C, both ends of each held as dual
    pairs at dual points, with Σ free of dual pairs, is in P:

      sem_p_term : tfree T → sth Θ Σ Θ_B C → t ∈ E[κ]^W _ n⟦Θ ⊢ T⟧^∅ →
                   (C, {t}) ∈ P[κ]^W _ n⟦Σ ⊢ T⟧

    [sth] packs the conditions on the environments: Θ = Σ ∪ Θ_B, the ends
    of Θ_B are those of C, Σ holds no end of C, Σ is free of dual pairs
    ([pfree]), and the ends of Θ_B are dual pairs at dual points
    ([dpairs]).

    The proof is a strong induction on the level and, inside it, an
    induction over the steps of cost 0 whose predicate is closed under
    renaming ([Erel_ind_ren]). A spawn splits the environment of the thread by O-Spawn: the channels
    with one end on each side become the cut of P-Connect, which composes
    the parent and the child ([spawn_split], [conn_all]). *)

From GV Require Export compat.ConnectP compat.RenameInd.

(** ** The environments of a single thread *)

Inductive sth (Θ Σ ΘB : senv) (C : gset chan) : Prop :=
  | Sth (st_env : Θ = Σ ∪ ΘB) (st_dom : ∀ o, o ∈ dom ΘB ↔ ech o ∈ C)
      (st_disj : chans_of Σ ## C) (st_free : pfree Σ) (st_pairs : dpairs C ΘB).

Section sth_proj.
  Context Θ Σ ΘB C (H : sth Θ Σ ΘB C).
  Lemma st_env : Θ = Σ ∪ ΘB. Proof. by destruct H. Qed.
  Lemma st_dom : ∀ o, o ∈ dom ΘB ↔ ech o ∈ C. Proof. by destruct H. Qed.
  Lemma st_disj : chans_of Σ ## C. Proof. by destruct H. Qed.
  Lemma st_free : pfree Σ. Proof. by destruct H. Qed.
  Lemma st_pairs : dpairs C ΘB. Proof. by destruct H. Qed.
End sth_proj.

Lemma ech_inj_dual o o' : ech o = ech o' → o = o' ∨ o = edual o'.
Proof. destruct o, o'; simpl; intros ->; auto. Qed.

Lemma pfree_sub' (Σ Σ' : senv) : dom Σ' ⊆ dom Σ → pfree Σ → pfree Σ'.
Proof. intros Hs H o Ho Hd. apply (H o); set_solver. Qed.

Section sth.
  Implicit Types (Θ Σ ΘB : senv) (C : gset chan).

  Lemma sth_disj Θ Σ ΘB C : sth Θ Σ ΘB C → Σ ##ₘ ΘB.
  Proof.
    intros [_ Hd Hc _ _]. apply map_disjoint_spec. intros o v1 v2 H1 H2.
    apply (Hc (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|].
    apply Hd. by eapply elem_of_dom_2.
  Qed.

  Lemma sth_lookup_B Θ Σ ΘB C o v : sth Θ Σ ΘB C → ΘB !! o = Some v → Θ !! o = Some v.
  Proof.
    intros Hs H. rewrite (st_env _ _ _ _ Hs). apply lookup_union_Some_r; [|done].
    by apply (sth_disj _ _ _ _ Hs).
  Qed.

  Lemma sth_lookup_S Θ Σ ΘB C o v : sth Θ Σ ΘB C → Σ !! o = Some v → Θ !! o = Some v.
  Proof. intros Hs H. rewrite (st_env _ _ _ _ Hs). by apply lookup_union_Some_l. Qed.

  Lemma sth_lookup_nC Θ Σ ΘB C o v : sth Θ Σ ΘB C → ech o ∉ C → Θ !! o = Some v → Σ !! o = Some v.
  Proof.
    intros Hs Hc H. rewrite (st_env _ _ _ _ Hs) in H. apply lookup_union_Some_raw in H as [H|[_ H]]; [done|].
    exfalso. apply Hc, (st_dom _ _ _ _ Hs). by eapply elem_of_dom_2.
  Qed.

  (** Both ends of a restricted channel are held. *)
  Lemma sth_both Θ Σ ΘB C o : sth Θ Σ ΘB C → ech o ∈ C → o ∈ dom Θ ∧ edual o ∈ dom Θ.
  Proof.
    intros Hs Hc. destruct (st_pairs _ _ _ _ Hs o Hc) as (S & x & S' & H1 & H2 & _).
    split; eapply elem_of_dom_2; eapply sth_lookup_B; eauto.
  Qed.

  (** The thread holds the dual end of an end only on a restricted channel. *)
  Lemma sth_partner Θ Σ ΘB C o : sth Θ Σ ΘB C → o ∈ dom Θ → edual o ∈ dom Θ → ech o ∈ C.
  Proof.
    intros Hs H1 H2. destruct (decide (ech o ∈ C)) as [|Hn]; [done|exfalso].
    apply elem_of_dom in H1 as [v1 H1], H2 as [v2 H2].
    apply (sth_lookup_nC _ _ _ _ _ _ Hs Hn) in H1.
    assert (ech (edual o) ∉ C) as Hn' by by rewrite ech_edual.
    apply (sth_lookup_nC _ _ _ _ _ _ Hs Hn') in H2.
    apply (st_free _ _ _ _ Hs o); by eapply elem_of_dom_2.
  Qed.
End sth.

(** ** Steps of a single thread *)

Lemma soup_single M e i e0 : soup M = {[+ e +]} → M !! i = Some e0 → e0 = e ∧ delete i M = ∅.
Proof.
  intros H Hi. rewrite (soup_delete M i e0 Hi) in H.
  assert (e0 ∈ ({[+ e +]} : gmultiset expr)) as He0 by (rewrite <-H; multiset_solver).
  apply gmultiset_elem_of_singleton in He0 as ->. split; [done|].
  assert (soup (delete i M) = ∅) as H0 by multiset_solver.
  apply map_empty. intros j. destruct (delete i M !! j) as [x|] eqn:Hj; [|done].
  assert (x ∈ soup (delete i M)) as Hx by (apply elem_of_soup; eauto).
  rewrite H0 in Hx. multiset_solver.
Qed.

Lemma soup_single_two M e i j e1 e2 : soup M = {[+ e +]} → i ≠ j → M !! i = Some e1 → M !! j = Some e2 → False.
Proof.
  intros H Hij Hi Hj. destruct (soup_single M e i e1 H Hi) as [_ Hd].
  assert (delete i M !! j = Some e2) as Hj' by (by rewrite lookup_delete_ne).
  by rewrite Hd, lookup_empty in Hj'.
Qed.

Lemma soup_single_upd M e i e0 e' : soup M = {[+ e +]} → M !! i = Some e0 → soup (<[i := e']> M) = {[+ e' +]}.
Proof.
  intros H Hi. destruct (soup_single M e i e0 H Hi) as [_ Hd].
  rewrite (soup_update M i e0 e' Hi), Hd, soup_empty. multiset_solver.
Qed.

(** The steps of (C, {e}): an administrative step, a link of a
    restricted channel, or an offer on free channels. *)
Lemma istep_single q ev q' C e :
  erase q = (C, {[+ e +]}) → istep q ev q' →
  (∃ i α e', ev = EvSolo i α PickNone ∧ beta_lbl α ∧ tstep e α e' ∧ erase q' = (C, {[+ e' +]})) ∨
  (∃ i c e', ev = EvSolo i (LNew c) PickNone ∧ tstep e (LNew c) e' ∧ c ∉ C ∧ c ∉ fchans e ∧
     erase q' = (C ∪ {[c]}, {[+ e' +]})) ∨
  (∃ i j v e', ev = EvSolo i (LSpawn v) (PickChild j) ∧ tstep e (LSpawn v) e' ∧
     erase q' = (C, {[+ e' +]} ⊎ {[+ App v EUnit +]})) ∨
  (∃ i o1 o2 e', ev = EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2) ∧ tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' ∧ ech o1 ∈ C ∧
     erase q' = (C ∖ {[ech o1]}, {[+ emap (csub o1 o2) e' +]})) ∨
  (∃ i σ e', ev = EvOffer i σ ∧ tstep e (LSess σ) e' ∧ subjs σ ## C ∧
     erase q' = (C ∖ sentc σ, {[+ e' +]})).
Proof.
  intros Hq Hst. destruct q as [C' M]. unfold erase in Hq. simpl in Hq. injection Hq as -> HM.
  inversion Hst; subst;
    try (exfalso; match goal with
      | H1 : M !! ?i = Some _, H2 : M !! ?j = Some _, Hn : ?i ≠ ?j |- _ =>
          exact (soup_single_two _ _ _ _ _ _ HM Hn H1 H2) end);
    match goal with H : M !! ?i = Some _ |- _ => pose proof H as Hi; destruct (soup_single _ _ _ _ HM H) as [-> _] end;
    try match goal with H : _ ∉ echans _ |- _ => rewrite HM, echans_singleton in H end;
    unfold erase; simpl.
  - left. eexists _, _, _. split_and!; [done|done|done|]. by erewrite soup_single_upd.
  - right; left. eexists _, _, _. split_and!; [done|done|done|done|]. by erewrite soup_single_upd.
  - do 2 right; left. eexists _, _, _, _. split_and!; [done|done|].
    match goal with H : M !! ?j = None |- _ => rename H into Hj end.
    rewrite soup_insert; [by erewrite soup_single_upd|].
    rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  - do 3 right; left. eexists _, _, _, _. split_and!; [done|done|done|].
    rewrite soup_fmap. erewrite soup_single_upd by done. by rewrite gmultiset_map_singleton.
  - do 4 right. eexists _, _, _. split_and!; [done|done|done|]. by erewrite soup_single_upd.
Qed.

(** ** Splitting the environment at a spawn *)

Ltac mcrush := apply map_eq; intros ?o; rewrite ?lookup_union, ?map_lookup_filter;
  repeat match goal with |- context [?m !! ?o] => destruct (m !! o) eqn:?; simpl end;
  repeat (case_guard; simpl); try done.

Lemma elem_of_dom_filter (P : cend * (sty * point) → Prop) `{!∀ x, Decision (P x)} (m : senv) o :
  o ∈ dom (filter P m) ↔ ∃ v, m !! o = Some v ∧ P (o, v).
Proof. rewrite elem_of_dom. split; [intros [v Hv]; apply map_lookup_filter_Some in Hv; eauto|].
  intros (v & H1 & H2). exists v. by apply map_lookup_filter_Some. Qed.

Lemma elem_of_chans_of_iff c (Σ : senv) : c ∈ chans_of Σ ↔ ∃ o, c = ech o ∧ o ∈ dom Σ.
Proof. unfold chans_of. apply elem_of_map. Qed.

Lemma both_ends (P : cend → Prop) o : P (EPos (ech o)) ∧ P (ENeg (ech o)) ↔ P o ∧ P (edual o).
Proof. destruct o; simpl; tauto. Qed.

Section split.
  Context (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C).

  (** The part Θs of Θ, its interface, its cut ends (dual end outside Θs),
      its restricted ends and channels. *)
  Context (Θs : senv) (Hsub : Θs ⊆ Θ).
  Definition s_if : senv := filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) Θs.
  Definition s_cut : senv := filter (λ oe : cend * (sty * point), ech oe.1 ∈ C ∧ edual oe.1 ∉ dom Θs) Θs.
  Definition s_res : senv := filter (λ oe : cend * (sty * point), ech oe.1 ∈ C ∧ edual oe.1 ∈ dom Θs) Θs.
  Definition s_ch : gset chan := filter (λ c, EPos c ∈ dom Θs ∧ ENeg c ∈ dom Θs) C.

  Lemma sub_lookup o v : Θs !! o = Some v → Θ !! o = Some v.
  Proof. intros H. by eapply lookup_weaken. Qed.

  Lemma side_sth : sth Θs (s_if ∪ s_cut) s_res s_ch.
  Proof.
    constructor.
    - unfold s_if, s_cut, s_res. mcrush. all: exfalso; tauto.
    - intros o. unfold s_res, s_ch. rewrite elem_of_dom_filter, elem_of_filter.
      rewrite (both_ends (λ o, o ∈ dom Θs)). split.
      + intros (v & Hv & Hc & Hd). simpl in *. split_and!; [by eapply elem_of_dom_2|done|done].
      + intros [[H1 H2] Hc]. apply elem_of_dom in H1 as [v Hv]. eauto.
    - intros c Hc1 Hc2. apply elem_of_chans_of_iff in Hc1 as (o & -> & Ho).
      rewrite dom_union_L in Ho. apply elem_of_filter in Hc2 as [Hb Hc].
      apply (both_ends (λ o, o ∈ dom Θs) o) in Hb as [_ Hb]; cbv beta in Hb.
      apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_dom_filter in Ho as (v & _ & Hp); simpl in Hp;
        [exact (Hp Hc)|exact (proj2 Hp Hb)].
    - intros o Ho Hd. rewrite dom_union_L in Ho, Hd.
      assert (o ∈ dom Θs ∧ edual o ∈ dom Θs) as [H1 H2].
      { unfold s_if, s_cut in Ho, Hd. rewrite !elem_of_union, !elem_of_dom_filter in Ho, Hd.
        split; [destruct Ho as [(v & Hv & _)|(v & Hv & _)]|destruct Hd as [(v & Hv & _)|(v & Hv & _)]];
          by eapply elem_of_dom_2. }
      assert (ech o ∈ C) as Hc.
      { apply elem_of_dom in H1 as [v1 V1], H2 as [v2 V2].
        apply (sth_partner _ _ _ _ _ Hs); [exact (elem_of_dom_2 _ _ _ (sub_lookup _ _ V1))
          |exact (elem_of_dom_2 _ _ _ (sub_lookup _ _ V2))]. }
      unfold s_if, s_cut in Ho. rewrite !elem_of_union, !elem_of_dom_filter in Ho.
      destruct Ho as [(v & _ & Hp)|(v & _ & _ & Hp)]; simpl in Hp; tauto.
    - intros o Hc. apply elem_of_filter in Hc as [Hb Hc].
      apply (both_ends (λ o, o ∈ dom Θs) o) in Hb as [Hb1 Hb2]; cbv beta in Hb1, Hb2.
      destruct (st_pairs _ _ _ _ Hs o Hc) as (S & x & S' & H1 & H2 & Hd).
      apply elem_of_dom in Hb1 as [v1 V1], Hb2 as [v2 V2].
      pose proof (sth_lookup_B _ _ _ _ _ _ Hs H1) as T1. pose proof (sth_lookup_B _ _ _ _ _ _ Hs H2) as T2.
      rewrite (sub_lookup _ _ V1) in T1. rewrite (sub_lookup _ _ V2) in T2. simplify_eq.
      exists S, x, S'. unfold s_res. rewrite !map_lookup_filter_Some. simpl. rewrite ech_edual, edual_edual.
      split_and!; try done; by eapply elem_of_dom_2.
  Qed.
End split.

Lemma sth_if Θ Σ ΘB C : sth Θ Σ ΘB C → Σ = filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) Θ.
Proof.
  intros Hs. apply map_eq. intros o. rewrite map_lookup_filter. destruct (Θ !! o) as [v|] eqn:E; simpl.
  - case_guard as Hc; simpl.
    + symmetry. by apply (sth_lookup_nC _ _ _ _ _ _ Hs Hc) in E.
    + destruct (Σ !! o) eqn:E'; [|done]. exfalso.
      apply (st_disj _ _ _ _ Hs (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done].
  - destruct (Σ !! o) eqn:E'; [|done]. by rewrite (sth_lookup_S _ _ _ _ _ _ Hs E') in E.
Qed.

(** O-Spawn splits Θ into ΘM ∪ Θr. The channels with one end on each side
    become the cut of P-Connect. *)
Lemma spawn_split Θ Σ ΘB C ΘM Θr :
  sth Θ Σ ΘB C → ΘM ##ₘ Θr → Θ = ΘM ∪ Θr →
  sth Θr (s_if C Θr ∪ s_cut C Θr) (s_res C Θr) (s_ch C Θr) ∧
  sth ΘM (s_if C ΘM ∪ s_cut C ΘM) (s_res C ΘM) (s_ch C ΘM) ∧
  conn (s_if C Θr) (s_cut C Θr) (s_ch C Θr) (s_if C ΘM) (s_cut C ΘM) (s_ch C ΘM) ∧
  Σ = s_if C Θr ∪ s_if C ΘM ∧ C = s_ch C Θr ∪ s_ch C ΘM ∪ chans_of (s_cut C Θr).
Proof.
  intros Hs Hd ->.
  assert (Θr ⊆ ΘM ∪ Θr) as Sr by (by apply map_union_subseteq_r).
  assert (ΘM ⊆ ΘM ∪ Θr) as SM by (apply map_union_subseteq_l).
  pose proof (side_sth _ _ _ _ Hs Θr Sr) as Hr. pose proof (side_sth _ _ _ _ Hs ΘM SM) as HM.
  assert (∀ o, o ∈ dom ΘM → o ∉ dom Θr) as Hx.
  { intros o H1 H2. apply elem_of_dom in H1 as [? H1], H2 as [? H2]. by eapply (map_disjoint_spec ΘM Θr). }
  (** A restricted end lies on exactly one side. *)
  assert (∀ o, ech o ∈ C → o ∈ dom ΘM ∨ o ∈ dom Θr) as Hone.
  { intros o Hc. destruct (sth_both _ _ _ _ o Hs Hc) as [H _]. by rewrite dom_union_L, elem_of_union in H. }
  split_and!; [done|done| |..].
  - constructor.
    + apply map_disjoint_spec. intros o v1 v2 V1 V2. unfold s_if, s_cut in *.
      apply map_lookup_filter_Some in V1 as [_ P1], V2 as [_ P2]. simpl in *. tauto.
    + apply map_disjoint_spec. intros o v1 v2 V1 V2. unfold s_if, s_cut in *.
      apply map_lookup_filter_Some in V1 as [_ P1], V2 as [_ P2]. simpl in *. tauto.
    + split.
      * intros o. unfold s_cut. rewrite !elem_of_dom_filter. simpl. rewrite ech_edual, edual_edual. split.
        -- intros (v & Hv & Hc & Hn). destruct (Hone (edual o)) as [H|H]; [by rewrite ech_edual|done|].
           apply elem_of_dom in H as [w Hw]. exists w. split_and!; [done|done|].
           intros Hn'. apply (Hx o); [by eapply elem_of_dom_2|done].
        -- intros (v & Hv & Hc & Hn). destruct (Hone o Hc) as [H|H]; [|done].
           apply elem_of_dom in H as [w Hw]. exists w. split_and!; [done|done|].
           intros Hn'. apply (Hx (edual o)); [done|by eapply elem_of_dom_2].
      * intros o S x Ho. unfold s_cut in Ho. apply map_lookup_filter_Some in Ho as (Ho & Hc & Hn). simpl in *.
        destruct (st_pairs _ _ _ _ Hs o Hc) as (S1 & x1 & S' & H1 & H2 & Hdu).
        pose proof (sth_lookup_B _ _ _ _ _ _ Hs H1) as T1. pose proof (sth_lookup_B _ _ _ _ _ _ Hs H2) as T2.
        rewrite (lookup_union_r ΘM Θr o) in T1 by (apply not_elem_of_dom; intros Hm; apply (Hx o Hm); by eapply elem_of_dom_2).
        rewrite Ho in T1. simplify_eq.
        assert (edual o ∈ dom ΘM) as HdM.
        { destruct (Hone (edual o)) as [H|H]; [by rewrite ech_edual|done|done]. }
        rewrite lookup_union_l' in T2 by (by apply elem_of_dom).
        exists S'. split; [|done]. unfold s_cut. apply map_lookup_filter_Some. simpl.
        rewrite ech_edual, edual_edual. split_and!; [done|done|]. intros Hm. apply (Hx o Hm). by eapply elem_of_dom_2.
    + eapply pfree_sub'; [|exact (st_free _ _ _ _ Hr)]. rewrite dom_union_L. set_solver.
    + eapply pfree_sub'; [|exact (st_free _ _ _ _ HM)]. rewrite dom_union_L. set_solver.
    + eapply pfree_sub'; [|exact (st_free _ _ _ _ Hr)]. rewrite dom_union_L. set_solver.
    + intros c H1 H2. apply elem_of_chans_of_iff in H1 as (o1 & -> & H1), H2 as (o2 & Heq & H2).
      unfold s_if in H1, H2. apply elem_of_dom_filter in H1 as (v1 & V1 & C1), H2 as (v2 & V2 & C2). simpl in *.
      destruct (ech_inj_dual o2 o1 (eq_sym Heq)) as [-> | ->].
      * apply (Hx o1); by eapply elem_of_dom_2.
      * apply C1. apply (sth_partner _ _ _ _ _ Hs); rewrite dom_union_L; apply elem_of_union;
          [right|left]; by eapply elem_of_dom_2.
    + intros c H1 H2. apply elem_of_chans_of_iff in H1 as (o1 & -> & H1), H2 as (o2 & Heq & H2).
      unfold s_if, s_cut in H1, H2. apply elem_of_dom_filter in H1 as (v1 & V1 & C1), H2 as (v2 & V2 & C2 & _).
      simpl in *. by rewrite <-Heq in C2.
    + intros c H1 H2. apply elem_of_chans_of_iff in H1 as (o1 & -> & H1), H2 as (o2 & Heq & H2).
      unfold s_if, s_cut in H1, H2. apply elem_of_dom_filter in H1 as (v1 & V1 & C1), H2 as (v2 & V2 & C2 & _).
      simpl in *. by rewrite <-Heq in C2.
    + intros c H1 H2. unfold s_ch in H1, H2. apply elem_of_filter in H1 as [[H1 _] _], H2 as [[H2 _] _].
      by apply (Hx (EPos c)).
    + intros c H1 H2. unfold s_ch in H1. apply elem_of_filter in H1 as [Hb Hc].
      apply elem_of_union in H2 as [H2|H2]; [apply elem_of_union in H2 as [H2|H2]|];
        apply elem_of_chans_of_iff in H2 as (o & -> & Ho); unfold s_if, s_cut in Ho.
      * apply elem_of_dom_filter in Ho as (v & _ & Hp). simpl in Hp. tauto.
      * apply elem_of_dom_filter in Ho as (v & _ & Hp). simpl in Hp. tauto.
      * apply elem_of_dom_filter in Ho as (v & _ & _ & Hp). simpl in Hp.
        apply (both_ends (λ o, o ∈ dom Θr) o) in Hb. cbv beta in Hb. tauto.
    + intros c H1 H2. unfold s_ch in H1. apply elem_of_filter in H1 as [Hb Hc].
      apply (both_ends (λ o, o ∈ dom ΘM) (EPos c)) in Hb as [Hb1 Hb2]. cbv beta in Hb1, Hb2. simpl in Hb2.
      apply elem_of_union in H2 as [H2|H2]; [apply elem_of_union in H2 as [H2|H2]|];
        apply elem_of_chans_of_iff in H2 as (o & -> & Ho); unfold s_if, s_cut in Ho.
      * apply elem_of_dom_filter in Ho as (v & _ & Hp). simpl in Hp. tauto.
      * apply elem_of_dom_filter in Ho as (v & _ & Hp). simpl in Hp. tauto.
      * apply elem_of_dom_filter in Ho as (v & Hv & _ & Hp). simpl in Hp.
        destruct o; simpl in *; [apply (Hx _ Hb1)|apply (Hx _ Hb2)]; by eapply elem_of_dom_2.
  - rewrite (sth_if _ _ _ _ Hs), map_filter_union by done. unfold s_if. by apply map_union_comm, map_disjoint_filter.
  - apply set_eq. intros c. rewrite !elem_of_union. unfold s_ch. rewrite !elem_of_filter. split.
    + intros Hc. destruct (Hone (EPos c) Hc) as [P1|P1]; destruct (Hone (ENeg c) Hc) as [N1|N1].
      * left; right. auto.
      * right. apply elem_of_chans_of_iff. exists (ENeg c). split; [done|]. unfold s_cut. apply elem_of_dom_filter.
        apply elem_of_dom in N1 as [v Hv]. exists v. simpl. split_and!; [done|done|]. by apply Hx.
      * right. apply elem_of_chans_of_iff. exists (EPos c). split; [done|]. unfold s_cut. apply elem_of_dom_filter.
        apply elem_of_dom in P1 as [v Hv]. exists v. simpl. split_and!; [done|done|]. by apply Hx.
      * left; left. auto.
    + intros [[[_ Hc]|[_ Hc]]|Hc]; [done|done|]. apply elem_of_chans_of_iff in Hc as (o & -> & Ho).
      unfold s_cut in Ho. apply elem_of_dom_filter in Ho as (v & _ & Hc & _). done.
Qed.

(** ** The environments after a step *)

Section steps_env.
  Context (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C).

  Lemma sth_cfresh c : c ∉ C → c ∉ chans_of Σ → cfresh c Θ.
  Proof.
    intros H1 H2. rewrite (st_env _ _ _ _ Hs). unfold cfresh. rewrite !dom_union_L, !elem_of_union.
    assert (∀ o, ech o = c → o ∉ dom Σ ∧ o ∉ dom ΘB) as Hn.
    { intros o <-. split; [intros Ho; apply H2; by apply elem_of_chans_of|rewrite (st_dom _ _ _ _ Hs); done]. }
    destruct (Hn (EPos c) eq_refl), (Hn (ENeg c) eq_refl). tauto.
  Qed.

  Lemma sth_new c S x : c ∉ C → c ∉ chans_of Σ →
    sth (new_env c S x Θ) Σ (new_env c S x ΘB) (C ∪ {[c]}).
  Proof.
    intros H1 H2. pose proof (sth_disj _ _ _ _ Hs) as Hd. constructor.
    - rewrite (st_env _ _ _ _ Hs). unfold new_env. rewrite !insert_union_r; [done|..];
        apply not_elem_of_dom; intros Ho; apply H2;
        first [change c with (ech (ENeg c)); by apply elem_of_chans_of
              |change c with (ech (EPos c)); by apply elem_of_chans_of].
    - intros o. unfold new_env. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton, (st_dom _ _ _ _ Hs).
      destruct o; simpl; naive_solver.
    - intros c' Hc1 Hc2. apply elem_of_union in Hc2 as [Hc2| ->%elem_of_singleton]; [|done].
      by apply (st_disj _ _ _ _ Hs c').
    - exact (st_free _ _ _ _ Hs).
    - intros o Ho. apply elem_of_union in Ho as [Ho|Ho].
      + destruct (st_pairs _ _ _ _ Hs o Ho) as (S1 & x1 & S1' & L1 & L2 & Hdu). exists S1, x1, S1'.
        unfold new_env. assert (ech o ≠ c) by (intros <-; done).
        rewrite !lookup_insert_ne; [done|..]; try (intros <-; simpl in *; by rewrite ?ech_edual in *).
        all: destruct o; simpl in *; congruence.
      + apply elem_of_singleton in Ho. unfold new_env. destruct o as [c0|c0]; simpl in Ho; subst c0; simpl.
        * exists S, x, (dual S). rewrite lookup_insert_eq, lookup_insert_ne, lookup_insert_eq by done.
          split_and!; [done|done|]. apply seqv_refl.
        * exists (dual S), x‾, S. rewrite lookup_insert_ne, lookup_insert_eq, lookup_insert_eq by done.
          rewrite pt_dual_dual. split_and!; [done|done|]. unfold sdual. rewrite dual_involutive. apply seqv_refl.
  Qed.

  Lemma sth_upd o v : ech o ∉ C → o ∈ dom Θ → sth (<[o := v]> Θ) (<[o := v]> Σ) ΘB C.
  Proof.
    intros Hc Ho. assert (o ∈ dom Σ) as HoΣ.
    { apply elem_of_dom in Ho as [w Hw]. eapply elem_of_dom_2. by apply (sth_lookup_nC _ _ _ _ _ _ Hs Hc). }
    constructor.
    - by rewrite (st_env _ _ _ _ Hs), insert_union_l.
    - exact (st_dom _ _ _ _ Hs).
    - unfold chans_of. rewrite dom_insert_L. assert ({[o]} ∪ dom Σ = dom Σ) as -> by set_solver.
      exact (st_disj _ _ _ _ Hs).
    - intros o'. rewrite dom_insert_L. assert ({[o]} ∪ dom Σ = dom Σ) as -> by set_solver.
      exact (st_free _ _ _ _ Hs o').
    - exact (st_pairs _ _ _ _ Hs).
  Qed.

  Lemma sth_del o : ech o ∉ C → sth (delete o Θ) (delete o Σ) ΘB C.
  Proof.
    intros Hc. constructor.
    - rewrite (st_env _ _ _ _ Hs), delete_union. f_equal. apply delete_id.
      apply not_elem_of_dom. rewrite (st_dom _ _ _ _ Hs). done.
    - exact (st_dom _ _ _ _ Hs).
    - intros c H1 H2. apply (st_disj _ _ _ _ Hs c); [|done]. unfold chans_of in *. set_solver.
    - eapply pfree_sub'; [|exact (st_free _ _ _ _ Hs)]. set_solver.
    - exact (st_pairs _ _ _ _ Hs).
  Qed.
End steps_env.

(** ** Offers and readiness of a single thread *)

Lemma offers_sends a σ σ' : offers a (LSess σ) → offers a (LSess σ') → sends σ = sends σ'.
Proof. destruct a, σ, σ'; simpl; intros; destruct_and?; subst; done. Qed.

Lemma subjs_sends σ : subjs σ = set_map ech (sends σ).
Proof. destruct σ; simpl; by rewrite ?set_map_singleton_L. Qed.

(** A thread that offers no link offers one end. *)
Lemma offered_one Θ e o o' : offered_t Θ e o → offered_t Θ e o' → ¬ link_t e → o = o'.
Proof.
  intros [_ (σ & e1 & H1 & Ho)] [_ (σ' & e2 & H2 & Ho')] Hl.
  destruct (act_step _ _ _ H1) as (a & Ha & Hoff). destruct (act_step _ _ _ H2) as (a' & Ha' & Hoff').
  rewrite Ha in Ha'. injection Ha' as <-. rewrite <-(offers_sends a σ σ' Hoff Hoff') in Ho'.
  destruct σ; simpl in Ho, Ho'; [set_solver..|exfalso; apply Hl; by exists os, e1].
Qed.

Definition q1 (C : gset chan) (e : expr) : config := (C, {[0 := e]}).

Lemma soup_q1 e : soup {[0 := e]} = {[+ e +]}.
Proof. rewrite <-insert_empty, (soup_insert ∅ 0 e) by apply lookup_empty. by rewrite soup_empty, (left_id_L ∅ (⊎)). Qed.

Lemma erase_q1 C e : erase (q1 C e) = (C, {[+ e +]}).
Proof.
  unfold erase, q1. cbn [fst snd]. by rewrite soup_q1.
Qed.

Lemma single_sess C e σ e' : tstep e (LSess σ) e' → subjs σ ## C →
  pstep (C, {[+ e +]}) (PSess σ) (C ∖ sentc σ, {[+ e' +]}).
Proof.
  intros Hs Hc. exists (q1 C e), (EvOffer 0 σ), (C ∖ sentc σ, <[0 := e']> {[0 := e]}).
  split_and!; [apply erase_q1|by eapply p_act_session; [rewrite lookup_singleton_eq| |]|  |done].
  unfold erase. simpl. rewrite insert_singleton. by rewrite <-(erase_q1 _ e').
Qed.

(** A non-session step of the thread is a τ step of (C, {e}). *)
Lemma single_tau C e α e' : tstep e α e' → (∀ σ, α ≠ LSess σ) → ∃ p', preduction (C, {[+ e +]}) p'.
Proof.
  intros Hs Hα. destruct α as [| |c|v|σ].
  - eexists. exists (q1 C e), (EvSolo 0 LBeta PickNone), (C, <[0 := e']> {[0 := e]}). split_and!; [apply erase_q1| |done|done].
    eapply p_act_beta; [by rewrite lookup_singleton_eq|done|by left].
  - eexists. exists (q1 C e), (EvSolo 0 LForce PickNone), (C, <[0 := e']> {[0 := e]}). split_and!; [apply erase_q1| |done|done].
    eapply p_act_beta; [by rewrite lookup_singleton_eq|done|by right].
  - set (c' := fresh (C ∪ fchans e)). pose proof (is_fresh (C ∪ fchans e)) as Hf. fold c' in Hf.
    destruct (new_retarget e c e' c' Hs) as [e'' He''].
    eexists. exists (q1 C e), (EvSolo 0 (LNew c') PickNone), (C ∪ {[c']}, <[0 := e'']> {[0 := e]}). split_and!; [apply erase_q1| |done|done].
    eapply p_act_new; [by rewrite lookup_singleton_eq|done|set_solver|].
    rewrite soup_q1, echans_singleton. set_solver.
  - eexists. exists (q1 C e), (EvSolo 0 (LSpawn v) (PickChild 1)), (C, <[1 := App v EUnit]> (<[0 := e']> {[0 := e]})).
    split_and!; [apply erase_q1| |done|done].
    eapply p_act_spawn; [by rewrite lookup_singleton_eq|done|by rewrite lookup_singleton_ne].
  - by destruct (Hα σ).
Qed.

(** A link of a restricted channel is a τ step. *)
Lemma single_link_tau C e os e' o : tstep e (LSess (SLink os)) e' → o ∈ os → ech o ∈ C →
  ∃ p', preduction (C, {[+ e +]}) p'.
Proof.
  intros Hs Ho Hc. destruct (act_step _ _ _ Hs) as (a & Ha & Hoff).
  destruct a as [| | | | | | |o1 o2| |]; simpl in Hoff; try contradiction. subst os.
  assert (∃ o', tstep e (LSess (SLink ({[o]} ∪ {[o']}))) e') as [o' Hs'].
  { apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho.
    - exists o2. by rewrite Ho.
    - exists o1. by rewrite Ho, (union_comm_L {[o2]}). }
  eexists. exists (q1 C e), (EvSolo 0 (LSess (SLink ({[o]} ∪ {[o']}))) (PickLink o o')), (C ∖ {[ech o]}, emap (csub o o') <$> (<[0 := e']> {[0 := e]})).
  split_and!; [apply erase_q1| |done|done].
  eapply p_act_link; [by rewrite lookup_singleton_eq|done|done].
Qed.

Global Instance link_t_dec e : Decision (link_t e).
Proof.
  destruct (act e) as [a|] eqn:Ha.
  - destruct a as [| | | | | | |o1 o2| |];
      try (right; intros (os & e' & Hs); destruct (act_step _ _ _ Hs) as (a' & Ha' & Hoff);
           rewrite Ha in Ha'; injection Ha' as <-; simpl in Hoff; done).
    left. destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' He']. by eexists _, _.
  - right. intros (os & e' & Hs). destruct (act_step _ _ _ Hs) as (a' & Ha' & _). by rewrite Ha in Ha'.
Qed.

Section single_ready.
  Context (W1 : world) (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C) (e : expr).

  (** A stable (C, {e}) gives a stable e, and a link offer of e is one of
      (C, {e}). *)
  Lemma single_stable : stable_p (C, {[+ e +]}) → stable_t e ∧ (link_t e → link_p (C, {[+ e +]})).
  Proof.
    intros Hst. split.
    - intros α e' Hs'. destruct α as [| | | |σ]; [..|by eauto];
        (destruct (single_tau C e _ e' Hs') as [p' Hp']; [done|]; by destruct (Hst p')).
    - intros (os & e' & Hl). destruct (decide (subjs (SLink os) ## C)) as [Hd|Hd].
      + exists os, (C ∖ sentc (SLink os), {[+ e' +]}). by apply single_sess.
      + exfalso. rewrite subjs_sends in Hd. simpl in Hd.
        destruct (decide (∃ o, o ∈ os ∧ ech o ∈ C)) as [(o & Ho & Hc)|Hn].
        * destruct (single_link_tau C e os e' o Hl Ho Hc) as [p' Hp']. by destruct (Hst p').
        * apply Hd. intros c H1 H2. apply elem_of_map in H1 as (o & -> & Ho). eauto.
  Qed.

  (** Below the rest at the empty future, an offered end is free. *)
  Lemma offered_free o : below_rest W1 Θ (offered_t Θ e) ∅ → ¬ link_t e → offered_t Θ e o → ech o ∉ C.
  Proof.
    intros Hb Hl Ho Hc. destruct (st_pairs _ _ _ _ Hs o Hc) as (S & x & S' & H1 & H2 & _).
    apply (sth_lookup_B _ _ _ _ _ _ Hs) in H1, H2.
    destruct (Hb o S x Ho H1) as [B _].
    assert (¬ offered_t Θ e (edual o)) as Hn.
    { intros Ho'. pose proof (offered_one _ _ _ _ Ho Ho' Hl) as Heq. destruct o; discriminate. }
    pose proof (B _ _ _ H2 Hn) as Hlt. rewrite pt_dual_dual in Hlt. by apply (w_lt_irrefl W1 x).
  Qed.

  Lemma offered_sess o : offered_t Θ e o → ¬ link_t e → ech o ∉ C →
    o ∈ dom Σ ∧ offered_p Σ (C, {[+ e +]}) o.
  Proof.
    intros Ho Hl Hc. destruct Ho as [Hd (σ & e' & Hs' & Hσ)].
    assert (o ∈ dom Σ) as HoΣ.
    { apply elem_of_dom in Hd as [v Hv]. eapply elem_of_dom_2. by apply (sth_lookup_nC _ _ _ _ _ _ Hs Hc). }
    split; [done|]. split; [done|]. exists σ, (C ∖ sentc σ, {[+ e' +]}). split; [|done].
    apply single_sess; [done|]. rewrite subjs_sends.
    destruct σ; simpl in Hσ |- *; try (exfalso; apply Hl; by eexists _, _).
    all: apply elem_of_singleton in Hσ as ->; rewrite set_map_singleton_L; set_solver.
  Qed.
End single_ready.

(** ** The environments of Q-Send *)

Definition rpart (C : gset chan) (ΘM Θr : senv) : senv :=
  filter (λ oe : cend * (sty * point), ech oe.1 ∈ C ∧ edual oe.1 ∈ dom ΘM) Θr.
Definition rkeep (C : gset chan) (ΘM Θr : senv) : senv :=
  filter (λ oe : cend * (sty * point), ech oe.1 ∈ C ∧ edual oe.1 ∉ dom ΘM) Θr.
Definition rin (C : gset chan) (Θ : senv) : senv := filter (λ oe : cend * (sty * point), ech oe.1 ∈ C) Θ.
Definition rout (C : gset chan) (Θ : senv) : senv := filter (λ oe : cend * (sty * point), ech oe.1 ∉ C) Θ.

Section send.
  Context (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C).
  Context (o : cend) (S0 : sty) (x : point) (Ho : Θ !! o = Some (S0, x)) (Hc : ech o ∉ C).
  Context (ΘM Θr : senv) (Hd : ΘM ##ₘ Θr) (HΘ : delete o Θ = ΘM ∪ Θr).

  Lemma snd_x o' : o' ∈ dom ΘM → o' ∉ dom Θr.
  Proof. intros H1 H2. apply elem_of_dom in H1 as [? H1], H2 as [? H2]. by apply (proj1 (map_disjoint_spec _ _) Hd o' _ _ H1 H2). Qed.

  Lemma snd_lookup o' w : (ΘM ∪ Θr) !! o' = Some w → Θ !! o' = Some w ∧ o' ≠ o.
  Proof. rewrite <-HΘ. intros H. apply lookup_delete_Some in H as [Hne H]. split; [done|]. intros ->. done. Qed.

  Lemma snd_M o' w : ΘM !! o' = Some w → Θ !! o' = Some w ∧ o' ≠ o.
  Proof. intros H. apply snd_lookup. by apply lookup_union_Some_l. Qed.

  Lemma snd_r o' w : Θr !! o' = Some w → Θ !! o' = Some w ∧ o' ≠ o.
  Proof. intros H. apply snd_lookup. by apply lookup_union_Some_r. Qed.

  Lemma snd_held o' : ech o' ∈ C → o' ∈ dom ΘM ∨ o' ∈ dom Θr.
  Proof.
    intros Hc'. destruct (sth_both _ _ _ _ o' Hs Hc') as [H _].
    assert (o' ≠ o) by (intros ->; done).
    assert (o' ∈ dom (delete o Θ)) as H' by (rewrite dom_delete_L; set_solver).
    by rewrite HΘ, dom_union_L, elem_of_union in H'.
  Qed.

  Lemma snd_Σo : Σ !! o = Some (S0, x).
  Proof. by apply (sth_lookup_nC _ _ _ _ _ _ Hs Hc). Qed.

  Lemma snd_split : rout C ΘM ##ₘ rout C Θr ∧ delete o Σ = rout C ΘM ∪ rout C Θr.
  Proof.
    split; [by apply map_disjoint_filter|].
    rewrite (sth_if _ _ _ _ Hs), <-map_filter_delete, HΘ. by apply map_filter_union.
  Qed.

  Lemma snd_ΘM : rout C ΘM ∪ rin C ΘM = ΘM.
  Proof. unfold rout, rin. mcrush. Qed.

  Lemma snd_send_split : send_split Σ (rpart C ΘM Θr) (rin C ΘM).
  Proof.
    split_and!.
    - intros o' Ho'. apply elem_of_dom_filter in Ho' as (w & _ & Hc'). simpl in Hc'.
      split; intros Hin; apply (st_disj _ _ _ _ Hs (ech o')); [by apply elem_of_chans_of|done| |done].
      rewrite <-ech_edual. by apply elem_of_chans_of.
    - intros o'. unfold rpart, rin. rewrite !elem_of_dom_filter. simpl. rewrite ech_edual. split.
      + intros (w & Hw & Hc' & HM). apply elem_of_dom in HM as [w' Hw']. split; [eauto|].
        intros (w'' & Hw'' & _). apply (snd_x o'); by eapply elem_of_dom_2.
      + intros [(w & Hw & Hc') Hn]. destruct (snd_held o' Hc') as [H|H].
        * exfalso. apply Hn. apply elem_of_dom in H as [w' Hw']. eauto.
        * apply elem_of_dom in H as [w' Hw']. exists w'. split_and!; [done|done|by eapply elem_of_dom_2].
    - intros o' S y Ho'. unfold rin in Ho'. apply map_lookup_filter_Some in Ho' as [Ho' Hc']. simpl in Hc'.
      destruct (st_pairs _ _ _ _ Hs o' Hc') as (S1 & y1 & S' & H1 & H2 & Hdu).
      apply (sth_lookup_B _ _ _ _ _ _ Hs) in H1, H2. rewrite (proj1 (snd_M _ _ Ho')) in H1. simplify_eq.
      exists S'. split; [|done].
      assert (ech (edual o') ∈ C) as Hc'' by by rewrite ech_edual.
      destruct (snd_held (edual o') Hc'') as [HM|Hr].
      + apply elem_of_dom in HM as [w Hw]. rewrite (proj1 (snd_M _ _ Hw)) in H2. simplify_eq.
        apply lookup_union_Some_r; [apply map_disjoint_spec; intros ? ? ? A B;
          apply map_lookup_filter_Some in A as [A _], B as [B _]; apply (snd_x _ (elem_of_dom_2 _ _ _ B)); by eapply elem_of_dom_2|].
        apply map_lookup_filter_Some. split; [done|]. simpl. by rewrite ech_edual.
      + apply elem_of_dom in Hr as [w Hw]. rewrite (proj1 (snd_r _ _ Hw)) in H2. simplify_eq.
        apply lookup_union_Some_l. apply map_lookup_filter_Some. split; [done|]. simpl.
        rewrite ech_edual, edual_edual. split; [done|by eapply elem_of_dom_2].
  Qed.

  Lemma snd_sth v : sth (<[o := v]> Θr) (<[o := v]> (rout C Θr ∪ rpart C ΘM Θr)) (rkeep C ΘM Θr)
                        (C ∖ set_map ech (dom ΘM)).
  Proof.
    assert (Θr = rout C Θr ∪ rpart C ΘM Θr ∪ rkeep C ΘM Θr) as Er.
    { unfold rout, rpart, rkeep. mcrush. all: exfalso; tauto. }
    assert (∀ o', o' ∈ dom (rout C Θr ∪ rpart C ΘM Θr) → (ech o' ∉ C ∨ edual o' ∈ dom ΘM) ∧ o' ∈ dom Θr) as Hif.
    { intros o'. rewrite dom_union_L, elem_of_union. unfold rout, rpart. rewrite !elem_of_dom_filter.
      intros [(w & Hw & Hp)|(w & Hw & Hp & Hq)]; simpl in *; (split; [tauto|by eapply elem_of_dom_2]). }
    constructor.
    - by rewrite <-insert_union_l, <-Er.
    - intros o'. unfold rkeep. rewrite elem_of_dom_filter, elem_of_difference. simpl. split.
      + intros (w & Hw & Hc' & Hn). split; [done|]. intros (o'' & Heq & Ho'')%elem_of_map.
        destruct (ech_inj_dual o' o'' Heq) as [<- | ->]; [apply (snd_x o' Ho''); by eapply elem_of_dom_2|].
        by rewrite edual_edual in Hn.
      + intros [Hc' Hn]. destruct (snd_held o' Hc') as [H|H].
        * exfalso. apply Hn. apply elem_of_map. by exists o'.
        * apply elem_of_dom in H as [w Hw]. exists w. split_and!; [done|done|].
          intros H. apply Hn. apply elem_of_map. exists (edual o'). by rewrite ech_edual.
    - intros c H1 H2. apply elem_of_chans_of_iff in H1 as (o' & -> & Ho'). apply elem_of_difference in H2 as [H2 H3].
      rewrite dom_insert_L, elem_of_union in Ho'. destruct Ho' as [->%elem_of_singleton|Ho']; [done|].
      destruct (Hif o' Ho') as [[Hn|HM] _]; [done|]. apply H3. apply elem_of_map. exists (edual o'). by rewrite ech_edual.
    - intros o' H1 H2. rewrite dom_insert_L, elem_of_union in H1, H2.
      assert (∀ o'', o'' ∈ dom (rout C Θr ∪ rpart C ΘM Θr) → o'' ∈ dom Θ ∧ o'' ≠ o) as HΘd.
      { intros o'' H. destruct (Hif o'' H) as [_ Hr]. apply elem_of_dom in Hr as [w Hw].
        destruct (snd_r _ _ Hw) as [A B]. split; [by eapply elem_of_dom_2|done]. }
      assert (o ∈ dom Θ) as HoΘ by (by eapply elem_of_dom_2).
      destruct H1 as [->%elem_of_singleton|H1], H2 as [H2%elem_of_singleton|H2].
      + by destruct o.
      + apply Hc. apply (sth_partner _ _ _ _ _ Hs); [done|apply HΘd, H2].
      + apply Hc. apply (sth_partner _ _ _ _ _ Hs); [done|]. rewrite <-H2, edual_edual. apply HΘd, H1.
      + destruct (Hif o' H1) as [P1 R1], (Hif (edual o') H2) as [P2 R2].
        assert (ech o' ∈ C) as Hc' by (apply (sth_partner _ _ _ _ _ Hs); [apply HΘd, H1|apply HΘd, H2]).
        rewrite ech_edual, edual_edual in P2. destruct P1 as [?|P1]; [done|]. destruct P2 as [?|P2]; [done|].
        by apply (snd_x o').
    - intros o' Ho'. apply elem_of_difference in Ho' as [Hc' Hn].
      destruct (st_pairs _ _ _ _ Hs o' Hc') as (S & y & S' & H1 & H2 & Hdu).
      apply (sth_lookup_B _ _ _ _ _ _ Hs) in H1, H2. exists S, y, S'.
      assert (∀ o'', ech o'' = ech o' → o'' ∉ dom ΘM) as HnM.
      { intros o'' Heq H. apply Hn. apply elem_of_map. by exists o''. }
      assert (∀ o'' w, ech o'' = ech o' → Θ !! o'' = Some w → Θr !! o'' = Some w) as Hr.
      { intros o'' w Heq Hw. assert (ech o'' ∈ C) as Hc'' by by rewrite Heq.
        destruct (snd_held o'' Hc'') as [H|H]; [by destruct (HnM o'' Heq)|].
        apply elem_of_dom in H as [w' Hw']. rewrite (proj1 (snd_r _ _ Hw')) in Hw. by simplify_eq. }
      unfold rkeep. rewrite !map_lookup_filter_Some. simpl. rewrite ech_edual, edual_edual.
      split_and!; [by apply Hr| | |by apply Hr; rewrite ?ech_edual| | |done]; try done.
      + apply HnM. by rewrite ech_edual.
      + by apply HnM.
  Qed.
End send.

(** ** The environments of Q-Recv *)

Definition rback (Σ Θ2 : senv) : senv :=
  filter (λ oe : cend * (sty * point), ech oe.1 ∈ recv_back Σ Θ2) (Σ ∪ Θ2).

Section recv.
  Context (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C).
  Context (Θ2 : senv) (HC2 : set_map ech (dom Θ2) ## C) (Hok : recv_ok Σ Θ2).

  Lemma rcv_Σ2 o : o ∈ dom Θ2 → o ∉ dom Σ.
  Proof. apply Hok. Qed.

  Lemma rcv_C2 o : o ∈ dom Θ2 → ech o ∉ C.
  Proof. intros Ho Hc. apply (HC2 (ech o)); [apply elem_of_map; by exists o|done]. Qed.

  Lemma rcv_disj : Θ ##ₘ Θ2.
  Proof.
    apply map_disjoint_spec. intros o v1 v2 H1 H2. rewrite (st_env _ _ _ _ Hs) in H1.
    apply lookup_union_Some_raw in H1 as [H1|[_ H1]].
    - apply (rcv_Σ2 o); by eapply elem_of_dom_2.
    - apply (rcv_C2 o); [by eapply elem_of_dom_2|]. apply (st_dom _ _ _ _ Hs). by eapply elem_of_dom_2.
  Qed.

  (** The channel of an end of Σ ∪ Θ2 is brought back iff its dual end is
      held as well. *)
  Lemma rcv_back o : o ∈ dom Σ ∪ dom Θ2 → ech o ∈ recv_back Σ Θ2 ↔ edual o ∈ dom Σ ∪ dom Θ2 ∧ (o ∈ dom Θ2 ∨ edual o ∈ dom Θ2).
  Proof.
    intros Ho. unfold recv_back. rewrite elem_of_map. split.
    - intros (o' & Heq & Ho'). apply elem_of_filter in Ho' as [Hp Ho'].
      destruct (ech_inj_dual o o' Heq) as [-> | ->]; [set_solver|]. rewrite edual_edual. set_solver.
    - intros [Hd [H2|H2]].
      + exists o. split; [done|]. apply elem_of_filter. set_solver.
      + exists (edual o). rewrite ech_edual. split; [done|]. apply elem_of_filter. split; [rewrite edual_edual|]; set_solver.
  Qed.

  Lemma rcv_sth : sth (Θ ∪ Θ2) (recv_env Σ Θ2) (ΘB ∪ rback Σ Θ2) (C ∪ recv_back Σ Θ2).
  Proof.
    pose proof (sth_disj _ _ _ _ Hs) as HdB.
    assert (recv_back Σ Θ2 ## C) as HRC.
    { intros c H1 H2. unfold recv_back in H1. apply elem_of_map in H1 as (o & -> & Ho).
      apply elem_of_filter in Ho as [_ Ho]. by apply (rcv_C2 o). }
    assert (∀ o, ech o ∈ C → Σ !! o = None ∧ Θ2 !! o = None) as HnC.
    { intros o Hc. split; apply not_elem_of_dom; intros Ho.
      - apply (st_disj _ _ _ _ Hs (ech o)); [by apply elem_of_chans_of|done].
      - by apply (rcv_C2 o). }
    assert (∀ o, ΘB !! o ≠ None → ech o ∈ C) as HBC.
    { intros o Ho. apply (st_dom _ _ _ _ Hs). apply elem_of_dom. destruct (ΘB !! o); [by eexists|done]. }
    constructor.
    - rewrite (st_env _ _ _ _ Hs). apply map_eq. intros o. unfold recv_env, rback.
      rewrite !lookup_union, !map_lookup_filter, !lookup_union.
      destruct (ΘB !! o) eqn:EB.
      { assert (ech o ∈ C) as Hc by (apply HBC; by rewrite EB). destruct (HnC o Hc) as [-> ->]. simpl.
        by rewrite ?(left_id_L None union), ?(right_id_L None union). }
      destruct (Σ !! o) eqn:E1, (Θ2 !! o) eqn:E2; simpl.
      + exfalso. apply (rcv_Σ2 o); by eapply elem_of_dom_2.
      + assert (o ∈ dom Σ ∪ dom Θ2) as Hd by (apply elem_of_union; left; by eapply elem_of_dom_2).
        pose proof (rcv_back o Hd) as Hb.
        assert (o ∉ dom Θ2) by (by apply not_elem_of_dom).
        repeat (case_guard; simpl); try done; exfalso;
        clear Hs HC2 Hok HdB HRC HnC HBC EB E1 E2; set_solver.
      + assert (o ∈ dom Σ ∪ dom Θ2) as Hd by (apply elem_of_union; right; by eapply elem_of_dom_2).
        pose proof (rcv_back o Hd) as Hb.
        assert (o ∈ dom Θ2) by (by eapply elem_of_dom_2).
        repeat (case_guard; simpl); try done; exfalso;
        clear Hs HC2 Hok HdB HRC HnC HBC EB E1 E2; set_solver.
      + done.
    - intros o. rewrite dom_union_L, elem_of_union, (st_dom _ _ _ _ Hs), elem_of_union. unfold rback.
      rewrite elem_of_dom_filter. split; [intros [?|(w & _ & ?)]; auto|].
      intros [?|Hb]; [by left|right].
      assert (o ∈ dom Σ ∪ dom Θ2) as Hd.
      { unfold recv_back in Hb. apply elem_of_map in Hb as (o' & Heq & Ho'). apply elem_of_filter in Ho' as [Hp Ho'].
        destruct (ech_inj_dual o o' Heq) as [-> | ->]; set_solver. }
      rewrite <-dom_union_L in Hd. apply elem_of_dom in Hd as [w Hw]. eauto.
    - intros c H1 H2. apply elem_of_chans_of_iff in H1 as (o & -> & Ho). unfold recv_env in Ho.
      rewrite dom_union_L, elem_of_union, !elem_of_dom_filter in Ho.
      assert (o ∈ dom Σ ∪ dom Θ2) as Hd.
      { destruct Ho as [(w & Hw & _)|(w & Hw & _)]; apply elem_of_union; [left|right]; by eapply elem_of_dom_2. }
      apply elem_of_union in H2 as [H2|H2].
      + destruct Ho as [(w & Hw & _)|(w & Hw & _)].
        * apply (st_disj _ _ _ _ Hs (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done].
        * apply (rcv_C2 o); [by eapply elem_of_dom_2|done].
      + apply (rcv_back o Hd) in H2. simpl in Ho. destruct Ho as [(w & Hw & P)|(w & Hw & P)].
        * assert (o ∉ dom Θ2) by (intros H; apply (rcv_Σ2 o H); by eapply elem_of_dom_2). set_solver.
        * set_solver.
    - intros o H1 H2. unfold recv_env in H1, H2. rewrite dom_union_L, elem_of_union, !elem_of_dom_filter in H1, H2.
      simpl in H1, H2. rewrite edual_edual in H2.
      destruct H1 as [(w & Hw & P)|(w & Hw & P)]; destruct H2 as [(w' & Hw' & P')|(w' & Hw' & P')].
      + apply (st_free _ _ _ _ Hs o); by eapply elem_of_dom_2.
      + apply P. by eapply elem_of_dom_2.
      + apply (proj1 P). by eapply elem_of_dom_2.
      + apply (proj2 P). by eapply elem_of_dom_2.
    - intros o Ho. apply elem_of_union in Ho as [Hc|Hb].
      + destruct (st_pairs _ _ _ _ Hs o Hc) as (S & y & S' & H1 & H2 & Hdu). exists S, y, S'.
        split_and!; [by apply lookup_union_Some_l..|done].
      + assert (ech o ∉ C) as Hc by set_solver.
        assert (∀ o', ech o' = ech o → ΘB !! o' = None) as HN.
        { intros o' Heq. destruct (ΘB !! o') eqn:E; [|done]. exfalso. apply Hc. rewrite <-Heq. apply HBC. by rewrite E. }
        assert (o ∈ dom Σ ∪ dom Θ2) as Hd.
        { unfold recv_back in Hb. apply elem_of_map in Hb as (o' & Heq & Ho'). apply elem_of_filter in Ho' as [Hp Ho'].
          destruct (ech_inj_dual o o' Heq) as [-> | ->]; set_solver. }
        pose proof (proj1 (rcv_back o Hd) Hb) as [Hd' H2].
        assert (∀ o' w, ech o' = ech o → (Σ ∪ Θ2) !! o' = Some w → (ΘB ∪ rback Σ Θ2) !! o' = Some w) as Hl.
        { intros o' w Heq Hw. rewrite lookup_union_r by (by apply HN). unfold rback.
          apply map_lookup_filter_Some. split; [done|]. simpl. by rewrite Heq. }
        destruct H2 as [H2|H2].
        * apply elem_of_dom in H2 as [[S y] Hy].
          rewrite <-dom_union_L in Hd'. apply elem_of_dom in Hd' as [[S' y'] Hy'].
          assert ((Σ ∪ Θ2) !! o = Some (S, y)) as Hy2 by (rewrite lookup_union_r; [done|]; apply not_elem_of_dom, rcv_Σ2; by eapply elem_of_dom_2).
          destruct (proj2 Hok o S y S' y' Hy Hy') as [-> Hdu].
          exists S, y, S'. split_and!; [apply Hl; done|apply Hl; [by rewrite ech_edual|done]|done].
        * apply elem_of_dom in H2 as [[S y] Hy].
          assert (o ∈ dom (Σ ∪ Θ2)) as Hd2 by (by rewrite dom_union_L).
          apply elem_of_dom in Hd2 as [[S' y'] Hy'].
          rewrite <-(edual_edual o) in Hy' at 1.
          destruct (proj2 Hok (edual o) S y S' y' Hy Hy') as [-> Hdu].
          assert ((Σ ∪ Θ2) !! edual o = Some (S, y)) as Hy2.
          { rewrite lookup_union_r; [done|]. apply not_elem_of_dom, rcv_Σ2. by eapply elem_of_dom_2. }
          exists S', y‾, S. rewrite pt_dual_dual. split_and!; [apply Hl; [done|by rewrite edual_edual in Hy']|apply Hl; [by rewrite ech_edual|done]|].
          by apply sdual_sym.
  Qed.
End recv.

(** ** A link of a restricted channel *)

Lemma kren_csub (Θ0 : senv) o1 o2 v1 :
  Θ0 !! edual o1 = Some v1 → o1 ∉ dom Θ0 → o2 ∉ dom Θ0 → ech o2 ≠ ech o1 →
  kinj (csub o1 o2) Θ0 ∧ kren (csub o1 o2) Θ0 = <[o2 := v1]> (delete (edual o1) Θ0).
Proof.
  intros H1 N1 N2 Hne.
  assert (∀ o, o ∈ dom Θ0 → o ≠ edual o1 → csub o1 o2 o = o) as Hfix.
  { intros o Ho Hn. unfold csub. rewrite decide_False by done. rewrite decide_False; [done|]. by intros ->. }
  assert (csub o1 o2 (edual o1) = o2) as Hc by (unfold csub; by rewrite decide_True).
  assert (kinj (csub o1 o2) Θ0) as Hk.
  { intros a b va vb Ha Hb Heq. apply elem_of_dom_2 in Ha, Hb.
    destruct (decide (a = edual o1)) as [->|Na], (decide (b = edual o1)) as [->|Nb]; [done| | |].
    - rewrite Hc, (Hfix b Hb Nb) in Heq. subst. done.
    - rewrite Hc, (Hfix a Ha Na) in Heq. subst. done.
    - by rewrite (Hfix a Ha Na), (Hfix b Hb Nb) in Heq. }
  split; [done|].
  rewrite <-(insert_delete_id Θ0 (edual o1) v1 H1) at 1. rewrite kren_insert by (by rewrite insert_delete_id).
  rewrite Hc, kren_id; [done|]. intros o Ho. rewrite dom_delete_L in Ho. apply Hfix; set_solver.
Qed.

Section link.
  Context (Θ Σ ΘB : senv) (C : gset chan) (Hs : sth Θ Σ ΘB C).
  Context (o1 o2 : cend) (A1 A2 : sty) (y : point) (H1 : Θ !! o1 = Some (A1, y)) (H2 : Θ !! o2 = Some (A2, y‾)).
  Context (Hdu : sdual A1 A2) (Hne : o1 ≠ o2) (Hc : ech o1 ∈ C).

  Lemma lk_res : kinj (csub o1 o2) (delete o1 (delete o2 Θ)) ∧
    ∃ Σ'' ΘB'', sth (kren (csub o1 o2) (delete o1 (delete o2 Θ))) Σ'' ΘB'' (C ∖ {[ech o1]}) ∧ senv_eqv Σ'' Σ.
  Proof.
    pose proof (sth_disj _ _ _ _ Hs) as HdB.
    destruct (st_pairs _ _ _ _ Hs o1 Hc) as (A1x & yx & A1' & B1 & B1' & Hd1).
    rewrite (sth_lookup_B _ _ _ _ _ _ Hs B1) in H1. simplify_eq.
    assert (Σ !! o1 = None) as S1 by (apply not_elem_of_dom; intros Ho; apply (st_disj _ _ _ _ Hs (ech o1)); [by apply elem_of_chans_of|done]).
    assert (Σ !! edual o1 = None) as S1'.
    { apply not_elem_of_dom; intros Ho; apply (st_disj _ _ _ _ Hs (ech o1)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
    assert (∀ c, c ≠ ech o1 → c ∈ C → c ∈ C ∖ {[ech o1]}) as HCd by set_solver.
    destruct (decide (o2 = edual o1)) as [->|N2].
    { (* a link of the two ends of one channel *)
      assert (∀ o, csub o1 (edual o1) o = o) as Hid.
      { intros o. unfold csub. case_decide; [done|]. case_decide; [subst; by rewrite edual_edual|done]. }
      assert (kinj (csub o1 (edual o1)) (delete o1 (delete (edual o1) Θ))) as Hk.
      { intros a b va vb _ _. by rewrite !Hid. }
      split; [done|]. rewrite kren_id by (intros; apply Hid).
      exists Σ, (delete o1 (delete (edual o1) ΘB)). split; [|apply senv_eqv_refl]. constructor.
      - rewrite (st_env _ _ _ _ Hs), !delete_union, (delete_id Σ (edual o1)), (delete_id Σ o1) by done. done.
      - intros o. rewrite !dom_delete_L, elem_of_difference, elem_of_difference, (st_dom _ _ _ _ Hs), elem_of_difference, !elem_of_singleton.
        split; [intros [[Hc' N1] N1']; split; [done|]; intros Heq; destruct (ech_inj_dual o o1 Heq) as [-> | ->]; done|].
        intros [Hc' Hn]. split_and!; [done|intros ->; by rewrite ech_edual in Hn|intros ->; done].
      - intros c Hc1 Hc2. apply (st_disj _ _ _ _ Hs c); set_solver.
      - exact (st_free _ _ _ _ Hs).
      - intros o Ho. apply elem_of_difference in Ho as [Ho Hn].
        destruct (st_pairs _ _ _ _ Hs o Ho) as (S & x & S' & L1 & L2 & D). exists S, x, S'.
        assert (o ≠ o1 ∧ o ≠ edual o1 ∧ edual o ≠ o1 ∧ edual o ≠ edual o1) as (? & ? & ? & ?).
        { split_and!; intros Heq; apply Hn, elem_of_singleton; apply (f_equal ech) in Heq; rewrite ?ech_edual in Heq; done. }
        rewrite !lookup_delete_ne by done. done. }
    assert (ech o2 ≠ ech o1) as Nc.
    { intros Heq. destruct (ech_inj_dual o2 o1 Heq) as [-> | ->]; done. }
    assert (edual o1 ≠ o2) as N2' by (intros <-; done).
    assert (edual o1 ≠ o1) as N11 by (destruct o1; discriminate).
    destruct (kren_csub (delete o1 (delete o2 Θ)) o1 o2 (A1', y‾)) as [Hk Hren].
    { rewrite !lookup_delete_ne by done. exact (sth_lookup_B _ _ _ _ _ _ Hs B1'). }
    { rewrite !dom_delete_L. set_solver. }
    { rewrite !dom_delete_L. set_solver. }
    { done. }
    split; [done|]. rewrite Hren.
    destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
    - (* the other channel is restricted as well *)
      destruct (st_pairs _ _ _ _ Hs o2 Hc2) as (A2x & yy & A2' & B2 & B2' & Hd2).
      rewrite (sth_lookup_B _ _ _ _ _ _ Hs B2) in H2. simplify_eq. rewrite pt_dual_dual in B2'.
      assert (Σ !! o2 = None) as S2 by (apply not_elem_of_dom; intros Ho; apply (st_disj _ _ _ _ Hs (ech o2)); [by apply elem_of_chans_of|done]).
      exists Σ, (<[o2 := (A1', y‾)]> (delete (edual o1) (delete o1 (delete o2 ΘB)))). split; [|apply senv_eqv_refl].
      constructor.
      + rewrite (st_env _ _ _ _ Hs), !delete_union, (delete_id Σ o2), (delete_id Σ o1), (delete_id Σ (edual o1)) by done.
        rewrite insert_union_r by done. done.
      + intros o. rewrite dom_insert_L, !dom_delete_L, elem_of_union, !elem_of_difference, !elem_of_singleton, (st_dom _ _ _ _ Hs).
        split.
        * intros [->|[[[Ho N1] N2''] N3]]; [split; [done|done]|].
          split; [done|]. intros Heq. destruct (ech_inj_dual o o1 Heq) as [-> | ->]; done.
        * intros [Ho Hn]. destruct (decide (o = o2)) as [->|No2]; [by left|right].
          split_and!; [done|..]; intros ->; [done|apply Hn; set_solver|apply Hn; rewrite ech_edual; set_solver].
      + intros c Hc1 Hc2'. apply (st_disj _ _ _ _ Hs c); set_solver.
      + exact (st_free _ _ _ _ Hs).
      + intros o Ho. apply elem_of_difference in Ho as [Ho Hn].
        assert (ech o ≠ ech o1) as Neo by set_solver.
        destruct (decide (ech o = ech o2)) as [Heq|Neq].
        * destruct (ech_inj_dual o o2 Heq) as [-> | ->].
          -- exists A1', y‾, A2'. rewrite lookup_insert_eq, lookup_insert_ne by (destruct o2; discriminate).
             rewrite !lookup_delete_ne by (intros Heq'; apply Nc; apply (f_equal ech) in Heq'; rewrite ?ech_edual in Heq'; congruence).
             rewrite ?lookup_delete_ne by (destruct o2; discriminate).
             rewrite pt_dual_dual. split_and!; [done|done|]. by eapply sdual_dual_dual.
          -- exists A2', y, A1'. rewrite edual_edual, lookup_insert_eq, lookup_insert_ne by (destruct o2; discriminate).
             rewrite !lookup_delete_ne by (intros Heq'; apply Nc; apply (f_equal ech) in Heq'; rewrite ?ech_edual in Heq'; congruence).
             rewrite ?lookup_delete_ne by (destruct o2; discriminate).
             split_and!; [done|done|]. apply sdual_sym. by eapply sdual_dual_dual.
        * destruct (st_pairs _ _ _ _ Hs o Ho) as (S & x & S' & L1 & L2 & D). exists S, x, S'.
          assert (∀ o', ech o' = ech o → o' ≠ o2 ∧ o' ≠ o1 ∧ o' ≠ edual o1) as Hn'.
          { intros o' Heq. split_and!; intros ->; [done|done|by rewrite ech_edual in Heq]. }
          destruct (Hn' o eq_refl) as (? & ? & ?). destruct (Hn' (edual o) (ech_edual o)) as (? & ? & ?).
          rewrite !lookup_insert_ne, !lookup_delete_ne by done. done.
    - (* the other end is free: the holder of o1‾ now holds o2 *)
      assert (Σ !! o2 = Some (A2, y‾)) as S2 by (by apply (sth_lookup_nC _ _ _ _ _ _ Hs Hc2)).
      exists (<[o2 := (A1', y‾)]> Σ), (delete (edual o1) (delete o1 ΘB)). split.
      + constructor.
        * assert (ΘB !! o2 = None) as B2 by (apply not_elem_of_dom; rewrite (st_dom _ _ _ _ Hs); done).
          rewrite (st_env _ _ _ _ Hs). apply map_eq. intros o.
          destruct (decide (o = o2)) as [->|No].
          { rewrite lookup_insert_eq, lookup_union, lookup_insert_eq, !lookup_delete_ne, B2 by done. done. }
          rewrite lookup_insert_ne, lookup_union, lookup_insert_ne by done.
          destruct (decide (o = o1)) as [->|N1].
          { rewrite lookup_delete_ne, lookup_delete_eq, S1, lookup_delete_ne, lookup_delete_eq by done. done. }
          destruct (decide (o = edual o1)) as [->|N1'].
          { rewrite !lookup_delete_eq, S1'. done. }
          rewrite !lookup_delete_ne by done. by rewrite lookup_union.
        * intros o. rewrite !dom_delete_L, !elem_of_difference, !elem_of_singleton, (st_dom _ _ _ _ Hs).
          split.
          -- intros [[Ho N1] N2'']. split; [done|]. intros Heq.
             destruct (ech_inj_dual o o1 Heq) as [-> | ->]; done.
          -- intros [Ho Hn]. split_and!; [done|..]; intros ->; apply Hn; rewrite ?ech_edual; set_solver.
        * intros c H1' H2'. apply elem_of_chans_of_iff in H1' as (o & -> & Ho). rewrite dom_insert_L in Ho.
          apply elem_of_difference in H2' as [H2' _]. apply elem_of_union in Ho as [->%elem_of_singleton|Ho]; [done|].
          apply (st_disj _ _ _ _ Hs (ech o)); [by apply elem_of_chans_of|done].
        * intros o. rewrite !dom_insert_L. assert ({[o2]} ∪ dom Σ = dom Σ) as -> by (apply elem_of_dom_2 in S2; set_solver).
          apply (st_free _ _ _ _ Hs).
        * intros o Ho. apply elem_of_difference in Ho as [Ho Hn].
          destruct (st_pairs _ _ _ _ Hs o Ho) as (S & x & S' & L1 & L2 & D). exists S, x, S'.
          assert (∀ o', ech o' = ech o → o' ≠ o1 ∧ o' ≠ edual o1) as Hn'.
          { intros o' Heq. split; intros ->; apply Hn; rewrite <-Heq, ?ech_edual; set_solver. }
          destruct (Hn' o eq_refl) as (? & ?). destruct (Hn' (edual o) (ech_edual o)) as (? & ?).
          rewrite !lookup_delete_ne by done. done.
      + intros o. destruct (decide (o = o2)) as [->|No].
        * rewrite lookup_insert_eq, S2. constructor. split; [done|]. by eapply sdual_trans_l.
        * rewrite lookup_insert_ne by done. destruct (Σ !! o) as [[S x]|]; constructor. split; [done|apply seqv_refl].
  Qed.
End link.

(** ** The environments of a single thread at a mode

    E reads the thread at its real environment Θ, P reads its interface
    Ψ, the entries of Θ on free channels. At mode [Some N] every counter
    is at most its tickets, and the two ends of a restricted channel make
    a pair ([mdp]). *)

Definition mdp (N : fuel) (C : gset chan) (Θ : menv) : Prop :=
  ∀ o en en', ech o ∈ C → Θ !! o = Some en → Θ !! edual o = Some en' → mpair N en en'.

Definition msth (cm : option fuel) (Θ Ψ ΘB : menv) (C : gset chan) : Prop :=
  sth (mproj Θ) (mproj Ψ) (mproj ΘB) C ∧ Θ = Ψ ∪ ΘB ∧ cnt cm (λ N, mwf Θ ∧ mdp N C Θ).

Definition mfiltC (C : gset chan) (Θ : menv) : menv := filter (λ oe : cend * mentry, ech oe.1 ∉ C) Θ.
Definition mfiltB (C : gset chan) (Θ : menv) : menv := filter (λ oe : cend * mentry, ech oe.1 ∈ C) Θ.

Lemma mfiltC_lookup C Θ o en : mfiltC C Θ !! o = Some en ↔ Θ !! o = Some en ∧ ech o ∉ C.
Proof. unfold mfiltC. by rewrite map_lookup_filter_Some. Qed.

Lemma sth_B Θ Σ ΘB C : sth Θ Σ ΘB C → ΘB = filter (λ oe : cend * (sty * point), ech oe.1 ∈ C) Θ.
Proof.
  intros Hs. apply map_eq. intros o. rewrite map_lookup_filter. destruct (Θ !! o) as [v|] eqn:E; simpl.
  - case_guard as Hc; simpl.
    + rewrite (st_env _ _ _ _ Hs) in E. apply lookup_union_Some_raw in E as [E|[_ E]]; [|done].
      exfalso. apply (st_disj _ _ _ _ Hs (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done].
    + destruct (ΘB !! o) eqn:E'; [|done]. exfalso. apply Hc, (st_dom _ _ _ _ Hs). by eapply elem_of_dom_2.
  - destruct (ΘB !! o) eqn:E'; [|done]. by rewrite (sth_lookup_B _ _ _ _ _ _ Hs E') in E.
Qed.

Lemma msth_canon cm Θ Σ ΘB C : sth (mproj Θ) Σ ΘB C → cnt cm (λ N, mwf Θ ∧ mdp N C Θ) →
  msth cm Θ (mfiltC C Θ) (mfiltB C Θ) C ∧ mproj (mfiltC C Θ) = Σ.
Proof.
  intros Hs Hc.
  assert (mproj (mfiltC C Θ) = Σ) as E1.
  { unfold mfiltC. rewrite (mproj_filter _ (λ oe : cend * (sty * point), ech oe.1 ∉ C)); [|done].
    by rewrite (sth_if _ _ _ _ Hs). }
  assert (mproj (mfiltB C Θ) = ΘB) as E2.
  { unfold mfiltB. rewrite (mproj_filter _ (λ oe : cend * (sty * point), ech oe.1 ∈ C)); [|done].
    by rewrite (sth_B _ _ _ _ Hs). }
  split; [|done]. split_and!; [by rewrite E1, E2| |done].
  unfold mfiltC, mfiltB. rewrite map_union_comm.
  - symmetry. apply map_filter_union_complement.
  - apply map_disjoint_sym, map_disjoint_filter_complement.
Qed.

Lemma msth_iface cm Θ Ψ ΘB C : msth cm Θ Ψ ΘB C → Ψ = mfiltC C Θ.
Proof.
  intros [Hs [HΘ _]]. apply (submap_dom_eq _ _ Θ).
  - rewrite HΘ. apply map_union_subseteq_l.
  - apply map_filter_subseteq.
  - rewrite <-!dom_mproj. f_equal. rewrite (sth_if _ _ _ _ Hs). unfold mfiltC.
    rewrite (mproj_filter _ (λ oe : cend * (sty * point), ech oe.1 ∉ C)); done.
Qed.

Lemma lookup_mtick (Θ : menv) o : mtick Θ !! o = (λ en : mentry, (en.1, ctick en.2)) <$> Θ !! o.
Proof. unfold mtick. by rewrite lookup_fmap. Qed.

Lemma eleq_tick en : eleq (en.1, ctick en.2) en.
Proof.
  split_and!; [done| |apply fle_refl]. simpl. destruct en as [? [[f|] ?]]; simpl; [lia|done].
Qed.

Lemma mwf_mtick Θ : mwf Θ → mwf (mtick Θ).
Proof.
  intros H o en Ho. rewrite lookup_mtick in Ho. destruct (Θ !! o) as [e0|] eqn:E; [|done].
  simpl in Ho. injection Ho as <-. simpl. eapply fle_trans; [|exact (H o e0 E)].
  destruct e0 as [? [[f|] ?]]; simpl; [lia|done].
Qed.

Lemma mdp_mtick N C Θ : mdp N C Θ → mdp N C (mtick Θ).
Proof.
  intros H o en en' Hc H1 H2. rewrite lookup_mtick in H1, H2.
  destruct (Θ !! o) as [e1|] eqn:E1; [|done]. destruct (Θ !! edual o) as [e2|] eqn:E2; [|done].
  simpl in H1, H2. injection H1 as <-. injection H2 as <-. exact (H o e1 e2 Hc E1 E2).
Qed.

Lemma mdp_sub N C C' (Θ Θ' : menv) : C' ⊆ C → Θ' ⊆ Θ → mdp N C Θ → mdp N C' Θ'.
Proof.
  intros HC HΘ H o en en' Hc H1 H2. apply (H o); [set_solver|by eapply lookup_weaken|by eapply lookup_weaken].
Qed.

(** The two ends of a restricted channel after a link of one of them
    with an interface end or an end of another restricted channel. *)
Lemma mpair_link N e1 e1' e2 e2' :
  mpair N e1 e1' → mpair N e2 e2' → ssub e1.1.1 (dual e2.1.1) →
  lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 → fle e1.2.1 e1.2.2 → fle e2.2.1 e2.2.2 →
  mpair N e1' e2'.
Proof.
  intros [T1 P1] [T2 P2] Hl L1 L2 W1 W2. split.
  - unfold tsum_ok, lgt in *. destruct N as [k|]; [|apply fle_inf].
    destruct e1 as [? [f1 m1]], e1' as [? [f1' m1']], e2 as [? [f2 m2]], e2' as [? [f2' m2']]; simpl in *.
    destruct f1, m1, m1', f2, m2, m2'; simpl in *; try done; lia.
  - apply pdual_sym in P1. eapply ssub_trans; [exact P1|]. eapply ssub_trans; [exact Hl|exact P2].
Qed.

(** A mixed link of a single thread. *)
Lemma mixfit_link N eo ec ec' :
  mpair N ec ec' → ssub ec.1.1 (dual eo.1.1) → lgt N ec.2.1 eo.2.2 → lgt N eo.2.1 ec.2.2 →
  fle ec.2.1 ec.2.2 → fle ec'.2.1 ec'.2.2 → ec'.1.2 = eo.1.2 → mixfit N eo ec'.
Proof.
  intros [T P] Hl L1 L2 W1 W2 Hx. split_and!; [done| |done|].
  - apply plink_sym in Hl. eapply ssub_trans; [exact Hl|exact P].
  - exists ec.2.2, ec.2.1. split_and!; [done|done|done|done].
Qed.

(** A solo link of an interface end at a mode: at mode [Some N] the
    interface takes the new entry, at mode None it keeps the protocols. *)
Lemma tau_mixed κ cm n c W1 (Ψ : menv) T p' C i o1 o2 en en' :
  tfree T → Ψ !! o2 = Some en → o2 ∈ dom Ψ → ech o1 ∈ C → en'.1.2 = en.1.2 → seqv en'.1.1 en.1.1 →
  (∀ N, cm = Some N → mixfit N en en') →
  mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (<[o2 := en']> Ψ) T p' →
  ∃ Ψ', ctau cm C (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ' ∧
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 Ψ' T p'.
Proof.
  intros HT Ho Hd Hc Hx Hs Hfit A. destruct cm as [N|].
  - exists (<[o2 := en']> Ψ). split; [|done]. split; [split|].
    + intros o (i' & c' & Hev & _ & _). injection Hev. intros; subst. exists en, en'. split_and!; [done|by apply Hfit|done].
    + intros Hn. exfalso. apply (Hn o2). exists i, o1. split_and!; done.
    + intros i' c' o Hev _. injection Hev. intros; subst. by left.
  - exists Ψ. split; [done|]. destruct A as [A1 A2]. split.
    + intros Hc0. apply (Pm_crel κ None n W1 (<[o2 := en']> Ψ) Ψ T p' HT); [|by apply A1].
      simpl. rewrite mproj_insert. rewrite <-(insert_id (mproj Ψ) o2 en.1) at 2 by (by rewrite lookup_mproj, Ho).
      destruct en as [[S x] fm], en' as [[S' x'] fm']; simpl in *. subst x'.
      apply senv_eqv_insert; [apply senv_eqv_refl|done].
    + intros Hc0 j Hj. apply (Pm_crel κ None j W1 (<[o2 := en']> Ψ) Ψ T p' HT); [|by apply A2].
      simpl. rewrite mproj_insert. rewrite <-(insert_id (mproj Ψ) o2 en.1) at 2 by (by rewrite lookup_mproj, Ho).
      destruct en as [[S x] fm], en' as [[S' x'] fm']; simpl in *. subst x'.
      apply senv_eqv_insert; [apply senv_eqv_refl|done].
Qed.

(** A solo link of two ends of restricted channels keeps the interface. *)
Lemma tau_plain cm C (Ψ : menv) i o1 o2 : o2 ∉ dom Ψ → ech o2 ∈ C →
  ctau cm C (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ.
Proof.
  intros Hd Hc. destruct cm as [N|]; [|done]. split; [split|].
  - intros o (i' & c' & Hev & _ & Ho). injection Hev. intros; subst. done.
  - done.
  - intros i' c' o Hev _. injection Hev. intros; subst. by right.
Qed.

Lemma tau_plain_dual cm C (Ψ : menv) i o1 : ech o1 ∈ C → edual o1 ∉ dom Ψ →
  ctau cm C (EvSolo i (LSess (SLink ({[o1]} ∪ {[edual o1]}))) (PickLink o1 (edual o1))) Ψ Ψ.
Proof. intros Hc Hd. apply tau_plain; [done|by rewrite ech_edual]. Qed.

Definition PTermL (κ : ctable) (cm : option fuel) (m : Ix) : Prop :=
  ∀ W Θ T t Ψ ΘB C, tfree T → msth cm Θ Ψ ΘB C → Em κ cm m W Θ T ∅ None t →
    Pm κ cm m W Ψ T (C, {[+ t +]}).

Lemma istep_single_sess q i σ q' C e : erase q = (C, {[+ e +]}) → istep q (EvOffer i σ) q' →
  ∃ e', tstep e (LSess σ) e' ∧ subjs σ ## C ∧ erase q' = (C ∖ sentc σ, {[+ e' +]}).
Proof.
  intros Hq Hst.
  destruct (istep_single _ _ _ _ _ Hq Hst) as [(?&?&?&Heq&_)|[(?&?&?&?&Heq&_)|[(?&?&?&?&?&Heq&_)|
    [(?&?&?&?&Heq&_)|(?&?&?&Heq&?&?&?)]]]]; try discriminate.
  injection Heq as <- <-. eauto.
Qed.

(** A link label read with the removed channel first. *)
Lemma link_norm_m (Θ : menv) o1 o2 p1 p2 S1 S2 x fm1 fm2 :
  ({[o1]} ∪ {[o2]}) = ({[p1]} ∪ {[p2]} : gset cend) → p1 ≠ p2 →
  Θ !! p1 = Some ((S1, x), fm1) → Θ !! p2 = Some ((S2, x‾), fm2) → sdual S1 S2 →
  ∃ A1 A2 y g1 g2, o1 ≠ o2 ∧ Θ !! o1 = Some ((A1, y), g1) ∧ Θ !! o2 = Some ((A2, y‾), g2) ∧ sdual A1 A2 ∧
    delete o1 (delete o2 Θ) = delete p1 (delete p2 Θ).
Proof.
  intros Hos Hne H1 H2 Hd.
  assert (o1 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as E1 by (rewrite <-Hos; set_solver).
  assert (o2 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as E2 by (rewrite <-Hos; set_solver).
  assert (p1 ∈ (({[o1]} ∪ {[o2]}) : gset cend)) as F1 by (rewrite Hos; set_solver).
  assert (p2 ∈ (({[o1]} ∪ {[o2]}) : gset cend)) as F2 by (rewrite Hos; set_solver).
  apply elem_of_union in E1 as [E1|E1], E2 as [E2|E2]; apply elem_of_singleton in E1, E2; subst.
  - exfalso. apply Hne. set_solver.
  - exists S1, S2, x, fm1, fm2. split_and!; done.
  - exists S2, S1, x‾, fm2, fm1. rewrite pt_dual_dual. split_and!; [done|done|done|by apply sdual_sym|apply delete_delete].
  - exfalso. apply Hne. set_solver.
Qed.

(** ** The environment of a single thread after a link of a restricted end *)

Lemma ren_link_lookup (Θ : menv) o1 o2 k en : o1 ≠ o2 → o2 ≠ edual o1 →
  kinj (csub o1 o2) (delete o1 (delete o2 Θ)) →
  mren (csub o1 o2) (delete o1 (delete o2 Θ)) !! k = Some en ↔
  (k = o2 ∧ Θ !! edual o1 = Some en) ∨ (k ≠ o1 ∧ k ≠ o2 ∧ k ≠ edual o1 ∧ Θ !! k = Some en).
Proof.
  intros N12 N2 Hk. assert (edual o1 ≠ o1) as N11 by (destruct o1; discriminate). split.
  - intros H. destruct (gren_lookup_inv _ _ _ _ H) as (k0 & -> & H0).
    apply lookup_delete_Some in H0 as [Nk1 H0]. apply lookup_delete_Some in H0 as [Nk2 H0].
    unfold csub. case_decide as E1; [subst; left; done|]. case_decide as E2; [done|].
    right. split_and!; done.
  - intros [[-> H]|(Nk1 & Nk2 & Nk3 & H)].
    + assert (csub o1 o2 (edual o1) = o2) as Hc by (unfold csub; by rewrite decide_True).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 Θ)) (edual o1) en Hk) as G.
      rewrite Hc in G. apply G. rewrite !lookup_delete_ne by (by intros ?; subst). done.
    + assert (csub o1 o2 k = k) as Hc by (unfold csub; by rewrite !decide_False).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 Θ)) k en Hk) as G.
      rewrite Hc in G. apply G. by rewrite !lookup_delete_ne by done.
Qed.

Lemma mwf_mren h (Ψ : menv) : mwf Ψ → mwf (mren h Ψ).
Proof. intros H o en Ho. destruct (gren_lookup_inv _ _ _ _ Ho) as (k & -> & Hk). by apply (H k). Qed.

Section link_m.
  Context (cm : option fuel) (Θ Ψ ΘB : menv) (C : gset chan) (Hm : msth cm Θ Ψ ΘB C).
  Context (o1 o2 : cend) (Hne : o1 ≠ o2) (Hc1 : ech o1 ∈ C) (N2 : o2 ≠ edual o1).
  Context (Hk : kinj (csub o1 o2) (delete o1 (delete o2 Θ))).
  Local Abbreviation Θ'' := (mren (csub o1 o2) (delete o1 (delete o2 Θ))).
  Local Abbreviation C' := (C ∖ {[ech o1]}).

  Local Lemma Hs : sth (mproj Θ) (mproj Ψ) (mproj ΘB) C.
  Proof. by destruct Hm. Qed.

  Local Lemma HΨ : Ψ = mfiltC C Θ.
  Proof. exact (msth_iface _ _ _ _ _ Hm). Qed.

  Local Lemma o1_not : o1 ∉ dom Ψ ∧ edual o1 ∉ dom Ψ.
  Proof.
    rewrite <-!dom_mproj. split; intros Hd; apply (st_disj _ _ _ _ Hs (ech o1)); try done;
      [|rewrite <-ech_edual]; by apply elem_of_chans_of.
  Qed.

  (** The interface after the link: the same when o2 lies on a restricted
      channel, o2 at the entry of o1‾ when o2 is an interface end. *)
  Lemma link_iface_res : ech o2 ∈ C → Ψ ⊆ Θ''.
  Proof.
    intros Hc2. apply map_subseteq_spec. intros k en Hk'. rewrite HΨ in Hk'. apply mfiltC_lookup in Hk' as [Hk' Nk].
    apply ren_link_lookup; [done|done|done|]. right. split_and!; [intros ->; done|intros ->; done|intros ->; by rewrite ech_edual in Nk|done].
  Qed.

  Lemma link_iface_if en' : o2 ∈ dom Ψ → Θ !! edual o1 = Some en' → <[o2 := en']> Ψ ⊆ Θ''.
  Proof.
    intros Ho2 Hd. apply map_subseteq_spec. intros k en Hk'. apply lookup_insert_Some in Hk' as [[<- <-]|[Nk Hk']].
    - apply ren_link_lookup; [done|done|done|]. by left.
    - rewrite HΨ in Hk'. apply mfiltC_lookup in Hk' as [Hk' Nc].
      apply ren_link_lookup; [done|done|done|]. right. split_and!; [intros ->; done|done|intros ->; by rewrite ech_edual in Nc|done].
  Qed.

  Lemma link_mdp_if N : cnt cm (λ N, mwf Θ ∧ mdp N C Θ) → cm = Some N → ech o2 ∉ C →
    mwf Θ'' ∧ mdp N C' Θ''.
  Proof.
    intros Hinv Ecm Nc2. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0]. split.
    - apply mwf_mren. by do 2 apply mwf_delete.
    - intros k en en' Hk1 E1 E2. apply elem_of_difference in Hk1 as [Hk1 Nk1].
      apply ren_link_lookup in E1; [|done|done|done]. apply ren_link_lookup in E2; [|done|done|done].
      destruct E1 as [[-> _]|(_ & _ & _ & E1)]; [done|].
      destruct E2 as [[E _]|(_ & _ & _ & E2)].
      + exfalso. apply Nc2. by rewrite <-E, ech_edual.
      + by apply (D0 k).
  Qed.

  Lemma link_mdp_res N : cnt cm (λ N, mwf Θ ∧ mdp N C Θ) → cm = Some N → ech o2 ∈ C →
    (∀ e1 e2, Θ !! o1 = Some e1 → Θ !! o2 = Some e2 →
      ssub e1.1.1 (dual e2.1.1) ∧ lgt N e1.2.1 e2.2.2 ∧ lgt N e2.2.1 e1.2.2) →
    mwf Θ'' ∧ mdp N C' Θ''.
  Proof.
    intros Hinv Ecm Hc2 Hl. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0]. split.
    - apply mwf_mren. by do 2 apply mwf_delete.
    - assert (∃ e1, Θ !! o1 = Some e1) as [e1 L1].
      { destruct (sth_both _ _ _ _ o1 Hs Hc1) as [D _]. rewrite dom_mproj in D. by apply elem_of_dom. }
      assert (∃ e2, Θ !! o2 = Some e2) as [e2 L2].
      { destruct (sth_both _ _ _ _ o2 Hs Hc2) as [D _]. rewrite dom_mproj in D. by apply elem_of_dom. }
      destruct (Hl e1 e2 L1 L2) as (Hss & L12 & L21).
      assert (∀ ea eb, Θ !! edual o1 = Some ea → Θ !! edual o2 = Some eb → mpair N ea eb) as Hnew.
      { intros ea eb Ea Eb. eapply mpair_link; [exact (D0 o1 e1 ea Hc1 L1 Ea)|exact (D0 o2 e2 eb Hc2 L2 Eb)
          |done|done|done|exact (W0 o1 e1 L1)|exact (W0 o2 e2 L2)]. }
      intros k en en' Hk1 E1 E2. apply elem_of_difference in Hk1 as [Hk1 Nk1].
      apply ren_link_lookup in E1; [|done|done|done]. apply ren_link_lookup in E2; [|done|done|done].
      destruct E1 as [[-> E1]|(Nk1' & Nk2 & Nk3 & E1)].
      + destruct E2 as [[E _]|(_ & _ & _ & E2)]; [exfalso; destruct o2; simpl in E; discriminate|]. by apply Hnew.
      + destruct E2 as [[E E2]|(_ & _ & _ & E2)].
        * apply mpair_sym, Hnew; [done|]. rewrite <-E, edual_edual. done.
        * by apply (D0 k).
  Qed.
End link_m.

(** ** Facts of single-thread steps *)

Lemma upair_eq (a b c d : cend) : ({[a]} ∪ {[b]} : gset cend) = {[c]} ∪ {[d]} → c ≠ d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c).
Proof.
  intros E Hne. assert (a ∈ ({[c]} ∪ {[d]} : gset cend)) as A1 by (rewrite <-E; set_solver).
  assert (b ∈ ({[c]} ∪ {[d]} : gset cend)) as A2 by (rewrite <-E; set_solver).
  assert (c ∈ ({[a]} ∪ {[b]} : gset cend)) as B1 by (rewrite E; set_solver).
  assert (d ∈ ({[a]} ∪ {[b]} : gset cend)) as B2 by (rewrite E; set_solver).
  set_solver.
Qed.

(** The counters of a link of two held ends at mode [Some N]. *)
Lemma link_cnt N (Θ : menv) o1 o2 p1 p2 e1 e2 :
  ({[o1]} ∪ {[o2]} : gset cend) = {[p1]} ∪ {[p2]} → p1 ≠ p2 → o1 ≠ o2 →
  Θ !! o1 = Some e1 → Θ !! o2 = Some e2 →
  plink (mpen Θ) ({[p1]} ∪ {[p2]}) ∧ lok N (mctr Θ) ({[p1]} ∪ {[p2]}) →
  ssub e1.1.1 (dual e2.1.1) ∧ lgt N e1.2.1 e2.2.2 ∧ lgt N e2.2.1 e1.2.2.
Proof.
  intros Hos Hne Hne' L1 L2 [(q1 & q2 & T1 & T2 & Eq & Nq & P1 & P2 & Hss) Hl].
  assert (mpen Θ !! o1 = Some e1.1.1) as M1 by (unfold mpen; by rewrite lookup_fmap, L1).
  assert (mpen Θ !! o2 = Some e2.1.1) as M2 by (unfold mpen; by rewrite lookup_fmap, L2).
  assert (mctr Θ !! o1 = Some e1.2) as C1 by (unfold mctr; by rewrite lookup_fmap, L1).
  assert (mctr Θ !! o2 = Some e2.2) as C2 by (unfold mctr; by rewrite lookup_fmap, L2).
  rewrite <-Hos in Eq, Hl. destruct (Hl o1 o2 e1.2 e2.2 eq_refl Hne' C1 C2) as [L12 L21].
  split; [|done]. destruct (upair_eq _ _ _ _ Eq Nq) as [[-> ->]|[-> ->]].
  - rewrite M1 in P1. rewrite M2 in P2. by injection P1 as <-; injection P2 as <-.
  - rewrite M2 in P1. rewrite M1 in P2. injection P1 as <-. injection P2 as <-. by apply plink_sym.
Qed.

Lemma lok_restr N (Θ Ψ : menv) os : Ψ ⊆ Θ → lok N (mctr Θ) os → lok N (mctr Ψ) os.
Proof.
  intros Hs Hl o1 o2 p1 p2 Hos Hne H1 H2. apply (Hl o1 o2 p1 p2 Hos Hne).
  - unfold mctr in *. rewrite lookup_fmap in H1 |- *. destruct (Ψ !! o1) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E Hs).
  - unfold mctr in *. rewrite lookup_fmap in H2 |- *. destruct (Ψ !! o2) eqn:E; [|done].
    by rewrite (lookup_weaken _ _ _ _ E Hs).
Qed.

Lemma plink_restr (Θ Ψ : menv) os : Ψ ⊆ Θ → os ⊆ dom Ψ → plink (mpen Θ) os → plink (mpen Ψ) os.
Proof.
  intros Hs Hd (q1 & q2 & T1 & T2 & Eq & Nq & P1 & P2 & Hss). exists q1, q2, T1, T2. split_and!; [done|done| | |done].
  - assert (q1 ∈ dom Ψ) as [en E]%elem_of_dom by set_solver. unfold mpen in *. rewrite lookup_fmap in P1 |- *.
    by rewrite E; rewrite (lookup_weaken _ _ _ _ E Hs) in P1.
  - assert (q2 ∈ dom Ψ) as [en E]%elem_of_dom by set_solver. unfold mpen in *. rewrite lookup_fmap in P2 |- *.
    by rewrite E; rewrite (lookup_weaken _ _ _ _ E Hs) in P2.
Qed.

Lemma fspare_restr (Θ Ψ : menv) X : Ψ ⊆ Θ → dom Ψ ⊆ X → fspare (mpen Θ) (mctr Θ) X → fspare (mpen Ψ) (mctr Ψ) (dom Ψ).
Proof.
  intros Hs Hd H o f Ho Hf Hi. unfold mctr in Hf. rewrite lookup_fmap in Hf.
  destruct (Ψ !! o) as [en|] eqn:E; [|done]. simpl in Hf. injection Hf as <-.
  pose proof (lookup_weaken _ _ _ _ E Hs) as E'.
  apply (H o en.2); [set_solver|unfold mctr; by rewrite lookup_fmap, E'|].
  intros (S & HS & Hid). apply Hi. exists S. split; [|done]. unfold mpen in *. rewrite lookup_fmap in HS |- *.
  rewrite E' in HS. by rewrite E.
Qed.

Lemma mpair_tick_l N en en' : mpair N en en' → mpair N (en.1, ctick en.2) en'.
Proof. done. Qed.

Lemma mpair_tick_r N en en' : mpair N en en' → mpair N en (en'.1, ctick en'.2).
Proof. done. Qed.

(** ** The clauses of a single thread *)

Lemma ex_refl_w {A} W (P Q : A → Prop) : (∃ a, P a ∧ Q a) → ∃ a, W ⊑ W ∧ P a ∧ Q a.
Proof. intros (a & ? & ?). exists a. split_and!; [apply wext_refl|done|done]. Qed.

Lemma mwf_le (A B : menv) : A ⊆ B → mwf B → mwf A.
Proof. intros Hs H o en Ho. apply (H o). by eapply lookup_weaken. Qed.

Section core.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (IH : ∀ j, olt j n → PTermL κ cm j).
  Context (X : merel) (HXr : merel_ren X).
  Context (HX : ∀ W Θ T e Ψ ΘB C, tfree T → msth cm Θ Ψ ΘB C → X W Θ T ∅ None e →
                 Pm κ cm n W Ψ T (C, {[+ e +]})).

  (** A continuation of E gives the continuation of P at every interface
      on the same ends that holds views of the entries of E on free
      channels. *)
  Lemma ac_EP W Θ' T e ΨP Σ'' ΘBs C' c : tfree T → sth (mproj Θ') Σ'' ΘBs C' → dom Σ'' = dom ΨP →
    cnt cm (λ N, mwf Θ' ∧ mdp N C' Θ') →
    (∀ o en, Θ' !! o = Some en → ech o ∉ C' → ∃ en', ΨP !! o = Some en' ∧ eleq en en') →
    mat_cost_E n c (Em κ cm) X W Θ' T ∅ None e →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W ΨP T (C', {[+ e +]}).
  Proof.
    intros HT Hs Hdom Hc Hv [A1 A2]. destruct (msth_canon cm Θ' Σ'' ΘBs C' Hs Hc) as [Hm E1].
    assert (mle (mfiltC C' Θ') ΨP) as Hle.
    { apply mle_of_entries; [by rewrite <-Hdom, <-E1, dom_mproj|].
      intros o en Ho. apply mfiltC_lookup in Ho as [Ho Hn]. by apply Hv. }
    split.
    - intros Hc0. apply (Pm_cle κ cm n W _ _ T _ HT Hle). exact (HX _ _ _ _ _ _ _ HT Hm (A1 Hc0)).
    - intros Hc0 j Hj. apply (Pm_cle κ cm j W _ _ T _ HT Hle).
      exact (IH j (oadd_lt _ _ _ Hc0 Hj) W Θ' T e _ _ _ HT Hm (A2 Hc0 j Hj)).
  Qed.

  Local Lemma views_same (Θ Ψ : menv) C : Ψ = mfiltC C Θ →
    ∀ o en, Θ !! o = Some en → ech o ∉ C → ∃ en', Ψ !! o = Some en' ∧ eleq en en'.
  Proof. intros -> o en Ho Hn. exists en. split; [by apply mfiltC_lookup|apply eleq_refl]. Qed.

  Local Lemma views_tick (Θ Ψ : menv) C : Ψ = mfiltC C Θ →
    ∀ o en, mtick Θ !! o = Some en → ech o ∉ C → ∃ en', Ψ !! o = Some en' ∧ eleq en en'.
  Proof.
    intros -> o en Ho Hn. rewrite lookup_mtick in Ho. destruct (Θ !! o) as [e0|] eqn:E; [|done].
    simpl in Ho. injection Ho as <-. exists e0. split; [by apply mfiltC_lookup|apply eleq_tick].
  Qed.

  Local Lemma views_tick_upd (Θ Ψ : menv) C o v : Ψ = mfiltC C Θ →
    ∀ k en, <[o := v]> (mtick Θ) !! k = Some en → ech k ∉ C → ∃ en', <[o := v]> Ψ !! k = Some en' ∧ eleq en en'.
  Proof.
    intros HΨ k en Hk Hn. apply lookup_insert_Some in Hk as [[<- <-]|[Nk Hk]].
    - exists v. rewrite lookup_insert_eq. split; [done|apply eleq_refl].
    - rewrite lookup_insert_ne by done. by eapply views_tick.
  Qed.

  Local Lemma inv_tick N C (Θ : menv) : cnt cm (λ N, mwf Θ ∧ mdp N C Θ) → cm = Some N → mwf (mtick Θ) ∧ mdp N C (mtick Θ).
  Proof. intros H Ecm. destruct (cnt_elim _ _ _ Ecm H) as [W0 D0]. split; [by apply mwf_mtick|by apply mdp_mtick]. Qed.

  Local Lemma inv_upd C (Θ : menv) o v : ech o ∉ C → fle v.2.1 v.2.2 → cnt cm (λ N, mwf Θ ∧ mdp N C Θ) →
    cnt cm (λ N, mwf (<[o := v]> (mtick Θ)) ∧ mdp N C (<[o := v]> (mtick Θ))).
  Proof.
    intros Hc Hf H. apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm H) as [W0 D0]. split.
    - apply mwf_insert; [by apply mwf_mtick|done].
    - intros k en en' Hk E1 E2. assert (k ≠ o) by (intros ->; done).
      assert (edual k ≠ o) by (intros E; apply Hc; by rewrite <-E, ech_edual).
      rewrite lookup_insert_ne in E1 by done. rewrite lookup_insert_ne in E2 by done.
      by apply (mdp_mtick N C Θ D0 k).
  Qed.

  Lemma core W Θ T e Ψ ΘB C : olt ozero n → tfree T → msth cm Θ Ψ ΘB C → Em κ cm n W Θ T ∅ None e →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) X W Θ T ∅ None e →
    (∀ W1, W ⊑ W1 → ∀ v e', tstep e (LSpawn v) e' →
       mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ψ T (C, {[+ e' +]} ⊎ {[+ App v EUnit +]})) →
    ∀ W1, W ⊑ W1 →
    MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 Ψ T (C, {[+ e +]}).
  Proof.
    intros Hn0 HT Hm HE Hb Hsp W1 HW1.
    pose proof Hm as (Hs & HΘ & Hinv). pose proof (msth_iface _ _ _ _ _ Hm) as HΨ.
    pose proof (Em_mono κ cm _ _ _ _ _ _ _ _ HW1 HE) as HE1.
    destruct (Hb W1 HW1) as (Hstop & Hready & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (∀ o en, Θ !! o = Some en → ech o ∉ C → Ψ !! o = Some en) as LΨ.
    { intros o en Ho Hn. rewrite HΨ. by apply mfiltC_lookup. }
    assert (∀ o en, Ψ !! o = Some en → Θ !! o = Some en ∧ ech o ∉ C) as LΘ.
    { intros o en Ho. rewrite HΨ in Ho. by apply mfiltC_lookup in Ho. }
    assert (Ψ ⊆ Θ) as HΨΘ by (rewrite HΨ; apply map_filter_subseteq).
    assert (∀ o sx fm, Θ !! o = Some (sx, fm) → mproj Θ !! o = Some sx) as Lp.
    { intros o sx fm H. by rewrite lookup_mproj, H. }
    (** An offer of a stable thread without a link offer. *)
    assert (∀ a, act e = Some a → stable_t e → ¬ link_t e →
              ∃ o, o ∈ dom (mproj Ψ) ∧ offered_p (mproj Ψ) (C, {[+ e +]}) o ∧ offered_t (mproj Θ) e o ∧
                   below_rest W1 (mproj Θ) (offered_t (mproj Θ) e) ∅) as Hoff.
    { intros a Ha Hst Hl. destruct (act_offer _ _ (alabel a) Ha (offers_alabel a)) as [e' He'].
      assert (¬ irred e) as Hni by (intros Hi; exact (Hi _ _ He')).
      destruct (Hready Hni Hst) as [_ [Hl'|Hbr]]; [done|].
      destruct (Hst _ _ He') as [σ Hσ]. rewrite Hσ in He'.
      assert (∃ o, sends σ = {[o]}) as [o Ho].
      { destruct σ; simpl; eauto. exfalso. apply Hl. by eexists _, _. }
      assert (offered_t (mproj Θ) e o) as Hot.
      { split; [|exists σ, e'; split; [done|rewrite Ho; by apply elem_of_singleton]].
        pose proof (Em_sends_any κ cm n W1 Θ T ∅ None e σ e' HE1 He') as Hsub. rewrite dom_mproj.
        apply Hsub. rewrite Ho. by apply elem_of_singleton. }
      pose proof (offered_free W1 (mproj Θ) (mproj Ψ) (mproj ΘB) C Hs e o Hbr Hl Hot) as Hc.
      destruct (offered_sess (mproj Θ) (mproj Ψ) (mproj ΘB) C Hs e o Hot Hl Hc) as [HoΣ Hop]. eauto. }
    assert (∀ π p', pstep (C, {[+ e +]}) π p' → ¬ irred e) as Hps.
    { intros π p' (q & ev & q' & Hq & Hst & _) Hi.
      destruct (istep_single _ _ _ _ _ Hq Hst) as [(?&?&?&_&_&Hs'&_)|[(?&?&?&_&Hs'&_)|
        [(?&?&?&?&_&Hs'&_)|[(?&?&?&?&_&Hs'&_)|(?&?&?&_&Hs'&_)]]]]; by eapply Hi. }
    assert (∀ o σ, subjs σ ## C → o ∈ sends σ → ech o ∉ C) as HsubC.
    { intros o σ Hsub Ho Hc. apply (Hsub (ech o)); [|done]. rewrite subjs_sends. by apply elem_of_map_2. }
    split; [|split; [|unfold MPsteps; split_and!]].
    - (* P-Stop *)
      intros Hpi. destruct (act e) as [a|] eqn:Ha.
      + exfalso. assert (stable_p (C, {[+ e +]})) as Hsp' by (intros p' Hp'; by apply (Hpi PTau p')).
        destruct (single_stable C e Hsp') as [Hst Hlk].
        destruct (decide (link_t e)) as [Hl|Hl].
        * destruct (Hlk Hl) as (os & p' & Hp'). exact (Hpi _ p' Hp').
        * destruct (Hoff a ltac:(first [exact Ha|reflexivity]) Hst Hl) as (o & _ & (_ & σ & p' & Hp' & _) & _). exact (Hpi _ p' Hp').
      + apply irred_act in Ha. pose proof (Hstop Ha) as Hv.
        pose proof (Vm_tfree_nil κ cm _ _ _ _ _ HT Hv) as HΘ0.
        assert (Ψ = ∅) as HΣ by (apply map_empty; intros k; apply eq_None_not_Some; intros [en Hk];
          pose proof (lookup_weaken _ _ _ _ Hk HΨΘ) as Hk'; by rewrite HΘ0 in Hk').
        assert (C = ∅) as HC.
        { apply set_eq. intros c. split; [|intros Hc; by apply elem_of_empty in Hc]. intros Hc.
          destruct (sth_both _ _ _ _ (EPos c) Hs Hc) as [Hd _]. by rewrite HΘ0, mproj_empty, dom_empty_L in Hd. }
        exists e, ∅. split_and!.
        * rewrite HC. f_equal. by rewrite (right_id_L ∅ (⊎)).
        * rewrite HΣ, <-HΘ0. exact Hv.
        * intros e0 He0. clear -He0. multiset_solver.
    - (* P-Ready *)
      intros Hni Hstab. destruct (single_stable C e Hstab) as [Hst Hlk].
      destruct (decide (link_t e)) as [Hl|Hl]; [left; by apply Hlk|right].
      destruct (act e) as [a|] eqn:Ha.
      2: { exfalso. apply Hni. intros π p' Hp'. apply (Hps π p' Hp'). by apply irred_act. }
      destruct (Hoff a ltac:(first [exact Ha|reflexivity]) Hst Hl) as (o & HoΣ & Hop & Hot & Hbr). split.
      + intros Hno. by destruct (Hno o).
      + intros o' S' x' Ho' Hno'. apply elem_of_dom in HoΣ as [[S0 x0] HoS].
        exists o, S0, x0. split_and!; [done|done|].
        apply (proj1 (Hbr o S0 x0 Hot (sth_lookup_S _ _ _ _ _ _ Hs HoS)) o' S' x' (sth_lookup_S _ _ _ _ _ _ Hs Ho')).
        intros Hot'. apply Hno'. by rewrite <-(offered_one _ _ _ _ Hot Hot' Hl).
    - (* Q-Admin, Q-Comm and Q-Link-Mixed *)
      intros q ev q' Hq Hst Hτ.
      destruct (istep_single _ _ _ _ _ Hq Hst) as [(i & α & e' & -> & Hα & Hs' & ->)|[(i & c & e' & -> & Hs' & HcC & Hce & ->)|
        [(i & j & v & e' & -> & Hs' & ->)|
        [(i & o1 & o2 & e' & -> & Hs' & Hc1 & ->)|(i & σ & e' & -> & _)]]]]; cbn [fst ev_cost]; intros Hdisj.
      + exists W1, Ψ. split_and!; [apply wext_refl|apply ctau_nolink; intros ? ? ? [=]|].
        destruct Hα as [->| ->]; cbn [ev_cost tcost].
        * eapply ac_EP; [done|exact Hs|by rewrite dom_mproj|exact Hinv|exact (views_same Θ Ψ C HΨ)|by apply H1].
        * destruct (H3 e' Hs') as [_ A]. eapply ac_EP; [done| |by rewrite dom_mproj| |exact (views_tick Θ Ψ C HΨ)|exact A].
          -- rewrite mproj_mtick. exact Hs.
          -- apply cnt_intro. intros N Ecm. by apply (inv_tick N).
      + cbn [fst] in Hdisj. assert (c ∉ chans_of (mproj Ψ)) as HcΣ by (clear -Hdisj; set_solver).
        destruct (H2 c e' Hs' ltac:(by apply (sth_cfresh _ _ _ _ Hs c HcC HcΣ))) as (S & π & Wn & m1 & m2 & HWn & Hm12 & HS).
        exists Wn, Ψ. split_and!; [done|apply ctau_nolink; intros ? ? ? [=]|].
        assert (EPos c ∉ dom Θ ∧ ENeg c ∉ dom Θ) as [Np Nn].
        { pose proof (sth_cfresh _ _ _ _ Hs c HcC HcΣ) as [A B]. by rewrite dom_mproj in A, B. }
        eapply ac_EP; [done| |by rewrite dom_mproj| | |exact HS].
        * rewrite mproj_mnew. by apply sth_new.
        * apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
          pose proof (cnt_elim _ _ _ Ecm Hm12) as T12.
          split.
          -- unfold mnew. apply mwf_insert; [apply mwf_insert; [done|apply fle_refl]|apply fle_refl].
          -- intros o en en' Ho E1 E2. unfold mnew in E1, E2.
             destruct (decide (ech o = c)) as [Ec|Ec].
             ++ destruct o as [c0|c0]; simpl in Ec; subst c0; simpl in E1, E2.
                ** rewrite lookup_insert_eq in E1. rewrite lookup_insert_ne, lookup_insert_eq in E2 by done.
                   injection E1 as <-. injection E2 as <-. split; [done|]. simpl. apply ssub_refl.
                ** rewrite lookup_insert_ne, lookup_insert_eq in E1 by done. rewrite lookup_insert_eq in E2.
                   injection E1 as <-. injection E2 as <-. split; [by apply tsum_ok_comm|]. simpl.
                   rewrite dual_involutive. apply ssub_refl.
             ++ assert (ech o ∈ C) as HoC by (apply elem_of_union in Ho as [?|?%elem_of_singleton]; done).
                rewrite !lookup_insert_ne in E1 by (intros <-; done).
                rewrite !lookup_insert_ne in E2 by (intros E; apply Ec; rewrite <-(ech_edual o), <-E; done).
                by apply (D0 o).
        * intros o en Ho Hn. unfold mnew in Ho. rewrite !lookup_insert_ne in Ho by (intros <-; set_solver).
          apply (views_same Θ Ψ C HΨ); [done|set_solver].
      + exists W1, Ψ. split_and!; [apply wext_refl|apply ctau_nolink; intros ? ? ? [=]|]. by apply (Hsp W1 HW1 v e').
      + (* a link of a restricted end *)
        exists W1. destruct (H10 _ _ Hs') as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & Hd & Hcnt & HA).
        destruct (link_norm_m Θ o1 o2 p1 p2 S1 S2 x fm1 fm2 Hos Hne L1 L2 Hd) as (A1 & A2 & y & g1 & g2 & Hne' & K1 & K2 & Hd' & Edel).
        rewrite <-Edel in HA.
        pose proof (Lp _ _ _ K1) as K1s. pose proof (Lp _ _ _ K2) as K2s.
        destruct (lk_res (mproj Θ) (mproj Ψ) (mproj ΘB) C Hs o1 o2 A1 A2 y K1s K2s Hd' Hne' Hc1) as [Hk (Σ'' & ΘB'' & Hs'' & Heqv)].
        rewrite <-!mproj_delete in Hk, Hs''.
        assert (kinj (csub o1 o2) (delete o1 (delete o2 Θ))) as Hkm by (by apply kinj_mproj_iff).
        rewrite <-(mproj_mren (csub o1 o2) _ Hkm) in Hs''.
        assert (dom Σ'' = dom Ψ) as HdΣ by (by rewrite (senv_eqv_dom _ _ Heqv), dom_mproj).
        assert (mat_cost_E n (c_link κ) (Em κ cm) X W1 (mren (csub o1 o2) (delete o1 (delete o2 Θ))) T ∅ None (emap (csub o1 o2) e')) as HA'.
        { destruct HA as [B1 B2]. split; intros Hc; [apply HXr; [done|by apply B1]|].
          intros j Hj. apply Em_rename; [done|by apply B2]. }
        assert (∀ N, cm = Some N → ssub A1 (dual A2) ∧ lgt N g1.1 g2.2 ∧ lgt N g2.1 g1.2) as Hlk.
        { intros N Ecm. exact (link_cnt N Θ o1 o2 o1 o2 _ _ eq_refl Hne' Hne' K1 K2 (cnt_elim _ _ _ Ecm Hcnt)). }
        destruct (st_pairs _ _ _ _ Hs o1 Hc1) as (A1x & yx & A1' & B1 & B1' & Hd1).
        rewrite (sth_lookup_B _ _ _ _ _ _ Hs B1) in K1s. injection K1s as -> ->.
        assert (∃ g1', Θ !! edual o1 = Some ((A1', y‾), g1')) as [g1' K1'].
        { pose proof (sth_lookup_B _ _ _ _ _ _ Hs B1') as T2. rewrite lookup_mproj in T2.
          destruct (Θ !! edual o1) as [[[? ?] g]|] eqn:E; [|done]. simpl in T2. injection T2 as -> ->. by exists g. }
        assert (edual o1 ∉ dom Ψ) as Nd1.
        { rewrite <-dom_mproj. intros Hd0. apply (st_disj _ _ _ _ Hs (ech o1)); [rewrite <-ech_edual; by apply elem_of_chans_of|done]. }
        destruct (decide (o2 = edual o1)) as [->|N2].
        * (* the two ends of one channel *)
          exists Ψ. split_and!; [apply wext_refl|by apply tau_plain_dual|].
          assert (∀ o, csub o1 (edual o1) o = o) as Hid.
          { intros o. unfold csub. case_decide; [done|]. case_decide; [subst; by rewrite edual_edual|done]. }
          assert (mren (csub o1 (edual o1)) (delete o1 (delete (edual o1) Θ)) = delete o1 (delete (edual o1) Θ)) as EΘ
            by (apply gren_id; intros; apply Hid).
          rewrite EΘ in HA', Hs''. eapply ac_EP; [done|exact Hs''|done| | |exact HA'].
          -- apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
             split; [by do 2 apply mwf_delete|]. apply (mdp_sub N C _ Θ); [set_solver| |done].
             etrans; [apply delete_subseteq|apply delete_subseteq].
          -- intros o en Ho Hn. apply lookup_delete_Some in Ho as [N1 Ho].
             apply lookup_delete_Some in Ho as [N1' Ho]. apply (views_same Θ Ψ C HΨ); [done|].
             intros HC. apply Hn. apply elem_of_difference. split; [done|]. intros Ech%elem_of_singleton.
             destruct (ech_inj_dual o o1 Ech) as [-> | ->]; done.
        * assert (o1 ∉ dom Ψ) as Nd0.
          { rewrite <-dom_mproj. intros Hd0. apply (st_disj _ _ _ _ Hs (ech o1)); [by apply elem_of_chans_of|done]. }
          assert (∀ k en, mren (csub o1 o2) (delete o1 (delete o2 Θ)) !! k = Some en → k ≠ o2 →
                    ech k ∉ C ∖ {[ech o1]} → ∃ en', Ψ !! k = Some en' ∧ eleq en en') as Hvk.
          { intros k en Hk' Nk2 Hn. apply ren_link_lookup in Hk' as [[? _]|(Nk1 & _ & Nk3 & Hk')]; [done| | | |]; try done.
            apply (views_same Θ Ψ C HΨ); [done|]. intros HC. apply Hn. apply elem_of_difference. split; [done|].
            intros Ech%elem_of_singleton. destruct (ech_inj_dual k o1 Ech) as [-> | ->]; done. }
          destruct (decide (ech o2 ∈ C)) as [Hc2|Nc2].
          -- (* o2 on a restricted channel *)
             assert (o2 ∉ dom Ψ) as Nd2.
             { rewrite <-dom_mproj. intros Hd0. apply (st_disj _ _ _ _ Hs (ech o2)); [by apply elem_of_chans_of|done]. }
             exists Ψ. split_and!; [apply wext_refl|by apply tau_plain|].
             eapply ac_EP; [done|exact Hs''|done| | |exact HA'].
             ++ apply cnt_intro. intros N Ecm.
                apply (link_mdp_res cm Θ Ψ ΘB C Hm o1 o2 Hne' Hc1 N2 Hkm N Hinv Ecm Hc2).
                intros e1 e2 E1 E2. rewrite K1 in E1. rewrite K2 in E2. injection E1 as <-. injection E2 as <-.
                exact (Hlk N Ecm).
             ++ intros k en Hk' Hn. destruct (decide (k = o2)) as [->|Nk2]; [|by apply (Hvk k)].
                exfalso. apply Hn. apply elem_of_difference. split; [done|]. intros Ech%elem_of_singleton.
                destruct (ech_inj_dual o2 o1 Ech) as [-> | ->]; done.
          -- (* o2 an interface end: Q-Link-Mixed *)
             assert (Ψ !! o2 = Some ((A2, y‾), g2)) as Ko2 by (by apply LΨ).
             assert (o2 ∈ dom Ψ) as Do2 by (by eapply elem_of_dom_2).
             apply ex_refl_w. apply (tau_mixed κ cm n (c_link κ) W1 Ψ T _ C i o1 o2 ((A2, y‾), g2) ((A1', y‾), g1') HT Ko2 Do2 Hc1 eq_refl).
             ++ simpl. by eapply sdual_trans_l.
             ++ intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0]. destruct (Hlk N Ecm) as (Hss & L12 & L21).
                apply (mixfit_link N _ ((A1, y), g1)); [exact (D0 o1 _ _ Hc1 K1 K1')|done|done|done
                  |exact (W0 o1 _ K1)|exact (W0 _ _ K1')|done].
             ++ eapply ac_EP; [done|exact Hs''|by rewrite HdΣ, dom_insert_L; set_solver| | |exact HA'].
                ** apply cnt_intro. intros N Ecm. exact (link_mdp_if cm Θ C o1 o2 Hne' N2 Hkm N Hinv Ecm Nc2).
                ** intros k en Hk' Hn. destruct (decide (k = o2)) as [->|Nk2].
                   --- apply ren_link_lookup in Hk' as [[_ Hk']|(_ & ? & _)]; [|done|done|done|done].
                       rewrite K1' in Hk'. injection Hk' as <-.
                       exists ((A1', y‾), g1'). rewrite lookup_insert_eq. split; [done|apply eleq_refl].
                   --- rewrite lookup_insert_ne by done. by apply (Hvk k).
      + exfalso. unfold ev_tau in Hτ. simpl in Hτ. discriminate.
    - (* Q-Send *)
      intros q i o w q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H5 _ _ _ Hs') as (S0 & x & fm & m & U & S & ΘM & Θr & Ho & Hu & Hd & HΘd & _ & Hsp' & HV & HA).
      assert (ech o ∉ C) as Hc by (apply (HsubC o (SSend o w)); [done|simpl; set_solver]).
      assert (dom ΘM = fends w) as HM.
      { rewrite <-(dom_mtick ΘM). exact (mat_cost_V_exact κ cm _ _ _ _ _ _ Hn0 HV). }
      assert (mproj ΘM ##ₘ mproj Θr) as Hd' by (by apply mdisj).
      assert (delete o (mproj Θ) = mproj ΘM ∪ mproj Θr) as HΘd' by (by rewrite <-mproj_delete, HΘd, mproj_union).
      pose proof (Lp _ _ _ Ho) as Hos.
      set (Ψe := filter (λ oe : cend * mentry, ech oe.1 ∈ C ∧ edual oe.1 ∈ dom ΘM) Θr).
      assert (mproj Ψe = rpart C (mproj ΘM) (mproj Θr)) as EΨe.
      { unfold Ψe, rpart. apply mproj_filter. intros k en. simpl. by rewrite dom_mproj. }
      assert (∀ Θ0 : menv, mproj (mfiltC C Θ0) = rout C (mproj Θ0)) as ER by (intros; by apply mproj_filter).
      assert (ΘM ⊆ Θ ∧ Θr ⊆ Θ) as [SM Sr].
      { assert (ΘM ∪ Θr ⊆ Θ) as Hsub' by (rewrite <-HΘd; apply delete_subseteq).
        split; (etrans; [|exact Hsub']); [apply map_union_subseteq_l|by apply map_union_subseteq_r]. }
      assert (∀ k en, ΘM !! k = Some en → Θr !! k = None) as DMr.
      { intros k en Hk. by eapply map_disjoint_Some_l. }
      assert (C ∖ sentc (SSend o w) = C ∖ set_map ech (dom (mproj ΘM))) as EC.
      { simpl. unfold fchans. by rewrite dom_mproj, HM. }
      change (ftick None) with (None : fuel) in HA.
      exists S0, x, fm, m, U, S, (mfiltC C ΘM), (mfiltC C Θr), (rin C (mproj ΘM)), (rpart C (mproj ΘM) (mproj Θr)),
        (mtick ΘM), Ψe.
      split_and!.
      + by apply LΨ.
      + done.
      + by apply map_disjoint_filter.
      + rewrite HΨ. unfold mfiltC. rewrite <-map_filter_delete, HΘd. by apply map_filter_union.
      + intros o'. unfold rin. rewrite elem_of_dom_filter, <-HM. simpl. split.
        * intros (v & Hv & Hc'). split; [|done]. rewrite <-dom_mproj. by eapply elem_of_dom_2.
        * intros [Hv Hc']. rewrite <-dom_mproj in Hv. apply elem_of_dom in Hv as [v Hv]. eauto.
      + exact (snd_send_split (mproj Θ) (mproj Ψ) (mproj ΘB) C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd').
      + by rewrite mproj_mtick, ER, snd_ΘM.
      + done.
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
        pose proof (cnt_elim _ _ _ Ecm Hsp') as Hsp0. split_and!.
        * split.
          -- eapply fspare_restr; [etrans; [apply map_filter_subseteq|exact SM]| |exact Hsp0].
             intros k Hk. apply elem_of_dom in Hk as [en Hk]. apply mfiltC_lookup in Hk as [Hk _]. by eapply elem_of_dom_2.
          -- intros k en en' E1 E2. apply mfiltC_lookup in E1 as [E1 _]. rewrite lookup_mtick, E1 in E2.
             injection E2 as <-. split; [apply fle_refl|apply fle_refl].
        * intros k en en' Hk E1 E2. rewrite lookup_mtick in E1. destruct (ΘM !! k) as [e1|] eqn:Ek; [|done].
          simpl in E1. injection E1 as <-. apply mpair_tick_l.
          assert (ech k ∈ C) as Hkc.
          { unfold rin in Hk. apply elem_of_dom_filter in Hk as (? & _ & ?). done. }
          apply lookup_union_Some_raw in E2 as [E2|[_ E2]].
          -- apply map_lookup_filter_Some in E2 as [E2 _].
             apply (D0 k e1 en' Hkc (lookup_weaken _ _ _ _ Ek SM)). by eapply lookup_weaken.
          -- rewrite lookup_mtick in E2. destruct (ΘM !! edual k) as [e2|] eqn:Ek2; [|done].
             simpl in E2. injection E2 as <-. apply mpair_tick_r.
             exact (D0 k e1 e2 Hkc (lookup_weaken _ _ _ _ Ek SM) (lookup_weaken _ _ _ _ Ek2 SM)).
        * apply mwf_mtick. by apply (mwf_le ΘM Θ).
        * apply (mwf_le Ψe Θ); [|done]. etrans; [apply map_filter_subseteq|exact Sr].
      + done.
      + rewrite EC. eapply ac_EP; [done| | | | |exact HA].
        * rewrite mproj_insert, mproj_mtick. exact (snd_sth (mproj Θ) (mproj Ψ) (mproj ΘB) C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd' _).
        * by rewrite !dom_insert_L, !dom_union_L, <-ER, <-EΨe, !dom_mproj.
        * apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0]. split.
          -- apply mwf_insert; [|apply fle_refl]. apply mwf_mtick. by apply (mwf_le Θr Θ).
          -- intros k en en' Hk E1 E2. apply elem_of_difference in Hk as [Hk Nk].
             assert (k ≠ o) as Nko by (intros ->; done).
             assert (edual k ≠ o) as Nko' by (intros E; apply Hc; by rewrite <-E, ech_edual).
             rewrite lookup_insert_ne, lookup_mtick in E1 by done. rewrite lookup_insert_ne, lookup_mtick in E2 by done.
             destruct (Θr !! k) as [e1|] eqn:Ek; [|done]. destruct (Θr !! edual k) as [e2|] eqn:Ek2; [|done].
             simpl in E1, E2. injection E1 as <-. injection E2 as <-.
             apply mpair_tick_l, mpair_tick_r. apply (D0 k); [done|by eapply lookup_weaken|by eapply lookup_weaken].
        * intros k en Hk Hn. apply lookup_insert_Some in Hk as [[<- <-]|[Nk Hk]].
          { exists ((S, x⁺), (fm.2, fm.2)). rewrite lookup_insert_eq. split; [done|apply eleq_refl]. }
          rewrite lookup_insert_ne by done. rewrite lookup_mtick in Hk. destruct (Θr !! k) as [e1|] eqn:Ek; [|done].
          simpl in Hk. injection Hk as <-. exists e1. split; [|apply eleq_tick].
          destruct (decide (ech k ∈ C)) as [Hkc|Hkc].
          -- assert (ech k ∈ (set_map ech (dom (mproj ΘM)) : gset chan)) as Hkm.
             { apply dec_stable. intros Hx. apply Hn. by apply elem_of_difference. }
             apply elem_of_map in Hkm as (k' & Ek' & Hk'). rewrite dom_mproj in Hk'.
             apply lookup_union_Some_raw. right. split.
             ++ apply eq_None_not_Some. intros [? Hx]. by apply mfiltC_lookup in Hx as [_ Hx].
             ++ apply map_lookup_filter_Some. split; [done|]. simpl. split; [done|].
                destruct (ech_inj_dual k k' Ek') as [<- | ->].
                ** apply elem_of_dom in Hk' as [? Hk']. by rewrite (DMr _ _ Hk') in Ek.
                ** by rewrite edual_edual.
          -- apply lookup_union_Some_l. by apply mfiltC_lookup.
    - (* Q-Recv *)
      intros q i o w q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H6 _ _ _ Hs') as (S0 & x & fm & m & U & S & Ho & Hu & _ & HR).
      assert (ech o ∉ C) as Hc by (apply (HsubC o (SRecv o w)); [done|simpl; set_solver]).
      exists S0, x, fm, m, U, S. split_and!; [by apply LΨ|done|].
      intros j Ψin Hj HC2 Hok Hcin Hw. simpl. rewrite difference_empty_L.
      set (v := ((S, x⁺), (fm.2, fm.2)) : mentry).
      set (Θu := <[o := v]> (mtick Θ)). set (Ψu := <[o := v]> Ψ).
      assert (o ∈ dom Θ) as HoΘ by (by eapply elem_of_dom_2).
      assert (sth (mproj Θu) (mproj Ψu) (mproj ΘB) C) as Hs1.
      { unfold Θu, Ψu. rewrite !mproj_insert, mproj_mtick. apply sth_upd; [done|done|by rewrite dom_mproj]. }
      assert (set_map ech (dom (mproj Ψin)) ## C) as HC2' by (by rewrite dom_mproj).
      pose proof (rcv_disj _ _ _ _ Hs1 (mproj Ψin) HC2' Hok) as Hd1. apply mdisj in Hd1.
      assert (Θ ##ₘ Ψin) as Hd.
      { apply map_disjoint_dom. apply map_disjoint_dom in Hd1. unfold Θu in Hd1.
        rewrite dom_insert_L, dom_mtick in Hd1. set_solver. }
      pose proof (HR j Ψin Hj Hd Hw) as HE'. change (ftick None) with (None : fuel) in HE'.
      pose proof (rcv_sth _ _ _ _ Hs1 (mproj Ψin) HC2' Hok) as Hs2. rewrite <-mproj_union in Hs2.
      set (C2 := C ∪ recv_back (mproj Ψu) (mproj Ψin)).
      assert (∀ k, k ∈ dom Ψin → ech k ∉ C) as HinC.
      { intros k Hk. apply (rcv_C2 C (mproj Ψin) HC2'). by rewrite dom_mproj. }
      assert (dom Ψu ⊆ dom Θu) as HdΨu.
      { unfold Ψu, Θu. rewrite !dom_insert_L, dom_mtick. intros k Hk. apply elem_of_union in Hk as [Hk|Hk]; [set_solver|].
        apply elem_of_dom in Hk as [en Hk]. apply LΘ in Hk as [Hk _]. apply elem_of_union_r. by eapply elem_of_dom_2. }
      (** The entries of Θu on free channels, against those of Ψu. *)
      assert (∀ k en, Θu !! k = Some en → ech k ∉ C →
                ∃ en0, Ψu !! k = Some en0 ∧ en.1 = en0.1 ∧ en.2.2 = en0.2.2 ∧ eleq en en0) as LΘu.
      { intros k en Hk Hn. unfold Θu in Hk. unfold Ψu. apply lookup_insert_Some in Hk as [[<- <-]|[Nk Hk]].
        - exists v. rewrite lookup_insert_eq. split_and!; [done|done|done|apply eleq_refl].
        - rewrite lookup_insert_ne by done. rewrite lookup_mtick in Hk.
          destruct (Θ !! k) as [e0|] eqn:Ek; [|done]. simpl in Hk. injection Hk as <-.
          exists e0. split_and!; [by apply LΨ|done|done|apply eleq_tick]. }
      (** The entries of Θu on restricted channels. *)
      assert (∀ k en, Θu !! k = Some en → ech k ∈ C → ∃ e0, Θ !! k = Some e0 ∧ en = (e0.1, ctick e0.2)) as LΘr.
      { intros k en Hk Hk'. unfold Θu in Hk. apply lookup_insert_Some in Hk as [[<- _]|[Nk Hk]]; [done|].
        rewrite lookup_mtick in Hk. destruct (Θ !! k) as [e0|] eqn:Ek; [|done]. simpl in Hk. injection Hk as <-. eauto. }
      assert (Ψu ##ₘ Ψin) as HdΨ.
      { apply map_disjoint_dom. apply map_disjoint_dom in Hd1. set_solver. }
      assert (∀ k, k ∈ dom Ψu ∪ dom Ψin → ech k ∈ recv_back (mproj Ψu) (mproj Ψin) ↔
                edual k ∈ dom Ψu ∪ dom Ψin ∧ (k ∈ dom Ψin ∨ edual k ∈ dom Ψin)) as Hback.
      { intros k Hk. rewrite <-!dom_mproj. apply (rcv_back _ _ _ _ Hs1 (mproj Ψin) HC2' Hok). by rewrite !dom_mproj. }
      assert (cnt cm (λ N, mwf (Θu ∪ Ψin) ∧ mdp N C2 (Θu ∪ Ψin))) as Hinv2.
      { apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
        destruct (cnt_elim _ _ _ Ecm Hcin) as [Win Rin]. split.
        - apply mwf_union; [|done]. unfold Θu. apply mwf_insert; [by apply mwf_mtick|apply fle_refl].
        - intros k en en' Hk E1 E2. apply elem_of_union in Hk as [Hk|Hk].
          + assert (∀ k' en0, (Θu ∪ Ψin) !! k' = Some en0 → ech k' ∈ C → Θu !! k' = Some en0) as Lc.
            { intros k' en0 Hk0 Hc0. apply lookup_union_Some_raw in Hk0 as [?|[_ Hk0]]; [done|].
              exfalso. apply (HinC k'); [by eapply elem_of_dom_2|done]. }
            apply Lc in E1; [|done]. apply Lc in E2; [|by rewrite ech_edual].
            destruct (LΘr k en E1 Hk) as (e1 & K1 & ->). destruct (LΘr _ en' E2 ltac:(by rewrite ech_edual)) as (e2 & K2 & ->).
            apply mpair_tick_l, mpair_tick_r. exact (D0 k e1 e2 Hk K1 K2).
          + assert (ech k ∉ C) as Nk.
            { unfold recv_back in Hk. apply elem_of_map in Hk as (k' & Ek & Hk'). apply elem_of_filter in Hk' as [_ Hk'].
              rewrite Ek. apply HinC. by rewrite <-dom_mproj. }
            assert (ech (edual k) ∉ C) as Nk' by (by rewrite ech_edual).
            (** Read an entry of Θu ∪ Ψin on a free channel as one of Ψu ∪ Ψin. *)
            assert (∀ k' en0, (Θu ∪ Ψin) !! k' = Some en0 → ech k' ∉ C →
                      ∃ en1, (Ψu ∪ Ψin) !! k' = Some en1 ∧ en0.1 = en1.1 ∧ en0.2.2 = en1.2.2 ∧ (Ψin !! k' = Some en0 → en1 = en0)) as Lf.
            { intros k' en0 Hk0 Hc0. apply lookup_union_Some_raw in Hk0 as [Hk0|[Nk0 Hk0]].
              - destruct (LΘu k' en0 Hk0 Hc0) as (en1 & K1 & A1 & A2 & _). exists en1. split_and!; [by apply lookup_union_Some_l|done|done|].
                intros Hi. exfalso. apply map_disjoint_dom in Hd1. apply (Hd1 k'); by eapply elem_of_dom_2.
              - exists en0. split_and!; [|done|done|done]. apply lookup_union_Some_raw. right. split; [|done].
                apply not_elem_of_dom. intros Hx. apply HdΨu in Hx. apply not_elem_of_dom in Nk0. done. }
            destruct (Lf k en E1 Nk) as (en1 & F1 & A1 & A2 & _). destruct (Lf _ en' E2 Nk') as (en2 & F2 & B1 & B2 & _).
            unfold recv_back in Hk. apply elem_of_map in Hk as (k' & Ek & Hk'). apply elem_of_filter in Hk' as [_ Hk'].
            rewrite dom_mproj in Hk'. apply elem_of_dom in Hk' as [ei Hi].
            assert (mpair N en1 en2 → mpair N en en') as Hm'.
            { unfold mpair. intros [P1 P2]. rewrite A2, B2, A1, B1. done. }
            apply Hm'. destruct (ech_inj_dual k k' Ek) as [-> | ->].
            * assert (en1 = ei) as -> by (apply lookup_union_Some_raw in F1 as [F1|[_ F1]];
                [exfalso; apply map_disjoint_dom in HdΨ; apply (HdΨ k'); by eapply elem_of_dom_2|congruence]).
              exact (Rin k' ei en2 Hi F2).
            * rewrite edual_edual in F2. assert (en2 = ei) as -> by (apply lookup_union_Some_raw in F2 as [F2|[_ F2]];
                [exfalso; apply map_disjoint_dom in HdΨ; apply (HdΨ k'); by eapply elem_of_dom_2|congruence]).
              apply mpair_sym. exact (Rin k' ei en1 Hi F1). }
      destruct (msth_canon cm (Θu ∪ Ψin) _ _ _ Hs2 Hinv2) as [Hm2 E2].
      pose proof (IH j (c_take_lt κ n j Hj) W1 _ T e' _ _ _ HT Hm2 HE') as HP.
      refine (Pm_cle κ cm j W1 _ _ T _ HT _ HP).
      apply mle_of_entries.
      { by rewrite dom_mrecv_env, <-E2, dom_mproj. }
      intros k en Hk. apply mfiltC_lookup in Hk as [Hk Hn].
      assert (ech k ∉ C) as Nk by (intros ?; apply Hn; unfold C2; set_solver).
      apply lookup_union_Some_raw in Hk as [Hk|[Nk0 Hk]].
      + destruct (LΘu k en Hk Nk) as (en0 & K0 & _ & _ & Heq). exists en0. split; [|done].
        apply lookup_union_Some_l. apply map_lookup_filter_Some. split; [done|]. simpl. intros Hdi.
        apply Hn. apply elem_of_union_r. apply Hback; [apply elem_of_union_l; by eapply elem_of_dom_2|]. split; [set_solver|by right].
      + exists en. split; [|apply eleq_refl]. apply lookup_union_Some_raw. right. split.
        * apply map_lookup_filter_None. left. apply not_elem_of_dom. intros Hx. apply HdΨu in Hx.
          apply not_elem_of_dom in Nk0. done.
        * apply map_lookup_filter_Some. split; [done|]. simpl.
          assert (k ∈ dom Ψin) as Hki by (by eapply elem_of_dom_2).
          split; intros Hdi; apply Hn; apply elem_of_union_r; apply Hback; (split; [set_solver|by left]) || set_solver.
    - (* Q-Close *)
      intros q i o q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H7 _ _ Hs') as (S0 & x & fm & Ho & Hu & _ & HA).
      assert (ech o ∉ C) as Hc by (apply (HsubC o (SClose o)); [done|simpl; set_solver]).
      change (ftick None) with (None : fuel) in HA.
      exists S0, x, fm. split_and!; [by apply LΨ|done|]. simpl. rewrite difference_empty_L.
      eapply ac_EP; [done| | | | |exact HA].
      + rewrite mproj_mtick, mproj_delete. by apply sth_del.
      + by rewrite <-mproj_delete, dom_mproj.
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0]. split.
        * apply mwf_mtick. apply (mwf_le _ Θ); [apply delete_subseteq|done].
        * apply mdp_mtick. apply (mdp_sub N C C Θ); [done|apply delete_subseteq|done].
      + intros k en Hk Hn. unfold mtick in Hk. rewrite fmap_delete in Hk. apply lookup_delete_Some in Hk as [Nk Hk].
        rewrite lookup_delete_ne by done. exact (views_tick Θ Ψ C HΨ k en Hk Hn).
    - (* Q-Select *)
      intros q i o b q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H8 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & _ & HA).
      assert (ech o ∉ C) as Hc by (apply (HsubC o (SSel o b)); [done|simpl; set_solver]).
      change (ftick None) with (None : fuel) in HA.
      exists S0, x, fm, S1, S2. split_and!; [by apply LΨ|done|]. simpl. rewrite difference_empty_L.
      eapply ac_EP; [done| | | |exact (views_tick_upd Θ Ψ C o _ HΨ)|exact HA].
      + rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2].
      + by rewrite !dom_insert_L, dom_mproj.
      + apply inv_upd; [done|apply fle_refl|done].
    - (* Q-Branch *)
      intros q i o b q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H9 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & _ & HA).
      assert (ech o ∉ C) as Hc by (apply (HsubC o (SBra o b)); [done|simpl; set_solver]).
      change (ftick None) with (None : fuel) in HA.
      exists S0, x, fm, S1, S2. split_and!; [by apply LΨ|done|]. simpl. rewrite difference_empty_L.
      eapply ac_EP; [done| | | |exact (views_tick_upd Θ Ψ C o _ HΨ)|exact HA].
      + rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2].
      + by rewrite !dom_insert_L, dom_mproj.
      + apply inv_upd; [done|apply fle_refl|done].
    - (* Q-Link *)
      intros q i os q' Hq Hst. destruct (istep_single_sess _ _ _ _ _ _ Hq Hst) as (e' & Hs' & Hsub & ->).
      destruct (H10 _ _ Hs') as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & Hd & Hcnt & HA).
      assert (ech o1 ∉ C) as Hc1 by (apply (HsubC o1 (SLink os)); [done|simpl; set_solver]).
      assert (ech o2 ∉ C) as Hc2 by (apply (HsubC o2 (SLink os)); [done|simpl; set_solver]).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done|done|by apply LΨ|by apply LΨ|done| |].
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcnt) as [Hp Hl]. split.
        * by apply (lok_restr N Θ).
        * apply (plink_restr Θ); [done| |done]. rewrite Hos.
          apply union_subseteq; split; apply singleton_subseteq_l; eapply elem_of_dom_2; by apply LΨ.
      + simpl. rewrite difference_empty_L.
        eapply ac_EP; [done| | | | |exact HA].
        * rewrite !mproj_delete. apply sth_del; [|done]. by apply sth_del.
        * by rewrite <-!mproj_delete, dom_mproj.
        * apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
          assert (delete o1 (delete o2 Θ) ⊆ Θ) as Hsb by (etrans; apply delete_subseteq).
          split; [by apply (mwf_le _ Θ)|by apply (mdp_sub N C C Θ)].
        * intros k en Hk Hn. apply lookup_delete_Some in Hk as [N1 Hk]. apply lookup_delete_Some in Hk as [N2 Hk].
          rewrite !lookup_delete_ne by done. exact (views_same Θ Ψ C HΨ k en Hk Hn).
  Qed.
End core.

(** ** The induction over the steps of cost 0 *)

Lemma app_thunk_step e1 α e' : tstep (App (Lam e1) EUnit) α e' → α = LBeta ∧ e' = subst1 EUnit e1.
Proof.
  intros Hs. assert (tstep (App (Lam e1) EUnit) LBeta (subst1 EUnit e1)) as Hb by (by apply tstep_head, t_act_app).
  destruct (act_step _ _ _ Hs) as (a & Ha & Hoff). simpl in Ha. injection Ha as <-.
  destruct α; simpl in Hoff; try contradiction. split; [done|]. by eapply tstep_det.
Qed.

(** The ends of one side of a spawn on a restricted channel whose other
    end lies on the other side: the cut of P-Connect. *)
Definition mcutof (C : gset chan) (Θs : menv) : menv :=
  filter (λ oe : cend * mentry, ech oe.1 ∈ C ∧ edual oe.1 ∉ dom Θs) Θs.

Lemma side_if C (Θs : menv) : mproj (mfiltC C Θs) = s_if C (mproj Θs).
Proof. by apply mproj_filter. Qed.

Lemma side_cut C (Θs : menv) : mproj (mcutof C Θs) = s_cut C (mproj Θs).
Proof. apply mproj_filter. intros o en. simpl. by rewrite dom_mproj. Qed.

Lemma side_iface C (Θs : menv) k en : Θs !! k = Some en → ech k ∉ s_ch C (mproj Θs) →
  (mfiltC C Θs ∪ mcutof C Θs) !! k = Some en.
Proof.
  intros Hk Hn. destruct (decide (ech k ∈ C)) as [Hc|Hc].
  - apply lookup_union_Some_raw. right. split.
    + apply eq_None_not_Some. intros [? Hx]. by apply mfiltC_lookup in Hx as [_ Hx].
    + apply map_lookup_filter_Some. split; [done|]. simpl. split; [done|]. intros Hd. apply Hn.
      apply elem_of_filter. split; [|done]. rewrite !dom_mproj.
      destruct k as [c|c]; simpl in *; (split; [by eapply elem_of_dom_2|done]) || (split; [done|by eapply elem_of_dom_2]).
  - apply lookup_union_Some_l. by apply mfiltC_lookup.
Qed.

Section node.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (IH : ∀ j, olt j n → PTermL κ cm j).

  Definition Φt : merel := λ W Θ T F d e, F = ∅ → d = None → tfree T → ∀ Ψ ΘB C, msth cm Θ Ψ ΘB C →
    Pm κ cm n W Ψ T (C, {[+ e +]}).
  Definition Xt : merel := λ W Θ T F d e, Em κ cm n W Θ T F d e ∧ Φren Φt W Θ T F d e.

  Lemma Xt_ren : merel_ren Xt.
  Proof.
    intros W Θ T F d e h Hk [H1 H2]. split; [by apply Em_rename|].
    intros g Hg. rewrite gren_gren by done. rewrite emap_emap. apply H2.
    apply (kinj_compose g h Θ (mren h Θ)); [by apply gren_renk|done|done].
  Qed.

  Lemma Xt_P W Θ T e Ψ ΘB C : tfree T → msth cm Θ Ψ ΘB C → Xt W Θ T ∅ None e → Pm κ cm n W Ψ T (C, {[+ e +]}).
  Proof.
    intros HT Hm [_ H]. pose proof (H id (kinj_id Θ)) as H'. rewrite mren_id_map, emap_id in H'.
    exact (H' eq_refl eq_refl HT Ψ ΘB C Hm).
  Qed.

  Lemma Xt_E W Θ T F d e : MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xt W Θ T F d e → Em κ cm n W Θ T F d e.
  Proof. intros Hb. apply Em_iff. revert Hb. apply MEbody_mapX. by intros ? ? ? ? ? ? [? _]. Qed.

  (** A single thread is in P, given its spawns. *)
  Lemma node_gen W Θ T e :
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xt W Θ T ∅ None e →
    (∀ Ψ ΘB C, tfree T → msth cm Θ Ψ ΘB C → ∀ W1, W ⊑ W1 → ∀ v e', tstep e (LSpawn v) e' →
       mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ψ T (C, {[+ e' +]} ⊎ {[+ App v EUnit +]})) →
    Φt W Θ T ∅ None e.
  Proof.
    intros Hb Hsp _ _ HT Ψ ΘB C Hm. apply Pm_iff. intros Hn0 W1 HW1.
    pose proof (Xt_E _ _ _ _ _ _ Hb) as HE.
    exact (core κ cm n IH Xt Xt_ren Xt_P W Θ T e Ψ ΘB C Hn0 HT Hm HE Hb (Hsp Ψ ΘB C HT Hm) W1 HW1).
  Qed.

  (** A thread whose redex is a β-redex spawns nothing. *)
  Lemma node_beta W Θ T e : act e = Some ABeta →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xt W Θ T ∅ None e → Φt W Θ T ∅ None e.
  Proof.
    intros Ha Hb. apply node_gen; [done|]. intros Ψ ΘB C _ _ W1 _ v e' Hs. exfalso.
    destruct (act_step _ _ _ Hs) as (a & Ha' & Hoff). rewrite Ha in Ha'. injection Ha' as <-. done.
  Qed.

  (** The spawned thread. *)
  Lemma child W ΘM v Ψ2 ΘBM CM :
    MVarr κ cm n (Vm κ cm) (Em κ cm) (λ _ _ Ψ' w, Ψ' = ∅ ∧ w = EUnit)
      (λ _ W' Ψ' F' e0, Xt W' Ψ' TUnit F' None e0) TUnit TUnit UTop LBot None (Some 0) W ΘM v →
    msth cm ΘM Ψ2 ΘBM CM → ∀ m, ole m n → Pm κ cm m W Ψ2 TUnit (CM, {[+ App v EUnit +]}).
  Proof.
    intros (e1 & -> & _ & _ & _ & Hv0) Hm m Hle.
    assert (cnt cm (λ _, ccall (Some 0) (mctr ΘM) (mctr ΘM))) as Hcc.
    { apply cnt_intro. intros N _. split; [done|]. intros o f f' H1 H2. rewrite H1 in H2. injection H2 as <-.
      split; [done|apply fsub_le]. }
    pose proof (λ W' j HW Hj, Hv0 W' j ΘM ∅ EUnit ∅ HW Hj (map_disjoint_empty_r _) eq_refl eq_refl Hcc) as Hv.
    simpl in Hv. clear Hv0.
    assert (tstep (App (Lam e1) EUnit) LBeta (subst1 EUnit e1)) as Hβ by (by apply tstep_head, t_act_app).
    assert (∀ W', W ⊑ W' → ¬ irred (App (Lam e1) EUnit) ∧ ready _ W'(mproj ΘM ∣ ∅, App (Lam e1) EUnit)) as Hrd.
    { intros W' _. split; [intros Hi; exact (Hi _ _ Hβ)|]. intros Hst. destruct (Hst _ _ Hβ) as [σ Hσ]. discriminate. }
    apply (Pm_down κ cm m n); [exact Hle|].
    refine (node_beta W ΘM TUnit (App (Lam e1) EUnit) eq_refl _ eq_refl eq_refl tfree_unit Ψ2 ΘBM CM Hm).
    intros W' HW'. destruct (Hrd W' HW') as [Hni Hr].
    split; [intros Hi; by destruct Hni|split; [by intros _|unfold MEsteps; split_and!]].
    all: intros; match goal with H : tstep _ _ _ |- _ => apply app_thunk_step in H as [Hα ->] end; try discriminate.
    split.
    - intros Hc. assert (ole (oadd n (c_beta κ)) n) as Hn by (rewrite Hc; apply ole_refl).
      destruct (Hv W' n HW' Hn) as [_ B]. rewrite map_union_empty in B. by apply B.
    - intros Hc j Hj. destruct (Hv W' j HW' Hj) as [B _]. rewrite map_union_empty in B.
      apply B; [exact (oadd_lt _ _ _ Hc Hj)|by apply Vm_unit_iff].
  Qed.

  (** A spawn: the parent and the child compose over the cut of the
      channels with one end on each side (P-Connect). *)
  Lemma spawn_case W Θ T e Ψ ΘB C : tfree T → msth cm Θ Ψ ΘB C →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xt W Θ T ∅ None e →
    ∀ W1, W ⊑ W1 → ∀ v e', tstep e (LSpawn v) e' →
      mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ψ T (C, {[+ e' +]} ⊎ {[+ App v EUnit +]}).
  Proof.
    intros HT Hm Hb W1 HW1 v e' Hst. pose proof Hm as (Hs & _ & Hinv). pose proof (msth_iface _ _ _ _ _ Hm) as HΨ.
    destruct (Hb W1 HW1) as (_ & _ & _ & _ & _ & H4 & _).
    destruct (H4 _ _ Hst) as (ΘM & Θr & Hd & HΘ & Hth & HA).
    assert (mproj ΘM ##ₘ mproj Θr) as Hd' by (by apply mdisj).
    assert (mproj Θ = mproj ΘM ∪ mproj Θr) as HΘ' by (by rewrite HΘ, mproj_union).
    destruct (spawn_split (mproj Θ) (mproj Ψ) (mproj ΘB) C (mproj ΘM) (mproj Θr) Hs Hd' HΘ') as (Hr & HM & Hc & _ & HC).
    assert (ΘM ⊆ Θ ∧ Θr ⊆ Θ) as [SM Sr] by (rewrite HΘ; split; [apply map_union_subseteq_l|by apply map_union_subseteq_r]).
    assert (s_ch C (mproj Θr) ⊆ C ∧ s_ch C (mproj ΘM) ⊆ C) as [SCr SCM].
    { unfold s_ch. split; intros c Hc'; by apply elem_of_filter in Hc' as [_ ?]. }
    assert (mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 (mfiltC C Θr ∪ mcutof C Θr) T
              (s_ch C (mproj Θr), {[+ e' +]})) as [P1 P2].
    { eapply (ac_EP κ cm n IH Xt Xt_P); [done|exact Hr| | | |exact HA].
      - by rewrite <-dom_mproj, mproj_union, side_if, side_cut.
      - apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
        split; [by apply (mwf_le _ Θ)|by apply (mdp_sub N C _ Θ)].
      - intros k en Hk Hn. exists en. split; [by apply side_iface|apply eleq_refl]. }
    assert (∀ m, ole m n → Pm κ cm m W1 (mfiltC C ΘM ∪ mcutof C ΘM) TUnit (s_ch C (mproj ΘM), {[+ App v EUnit +]})) as HCh.
    { intros m Hm'.
      assert (cnt cm (λ N, mwf ΘM ∧ mdp N (s_ch C (mproj ΘM)) ΘM)) as HinvM.
      { apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
        split; [by apply (mwf_le _ Θ)|by apply (mdp_sub N C _ Θ)]. }
      destruct (msth_canon cm ΘM _ _ _ HM HinvM) as [HmM EM].
      apply (Pm_cle κ cm m W1 (mfiltC (s_ch C (mproj ΘM)) ΘM) _ TUnit _ tfree_unit); [|exact (child W1 ΘM v _ _ _ Hth HmM m Hm')].
      apply mle_of_entries; [by rewrite <-dom_mproj, EM, <-dom_mproj, mproj_union, side_if, side_cut|].
      intros k en Hk. apply mfiltC_lookup in Hk as [Hk Hn]. exists en. split; [by apply side_iface|apply eleq_refl]. }
    assert (mconn cm (mfiltC C Θr) (mcutof C Θr) (s_ch C (mproj Θr)) (mfiltC C ΘM) (mcutof C ΘM) (s_ch C (mproj ΘM))) as Hmc.
    { split; [by rewrite !side_if, !side_cut|].
      apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hinv) as [W0 D0].
      assert (∀ A, A ⊆ ΘM ∨ A ⊆ Θr → mwf A) as Hw.
      { intros A [HA'|HA']; apply (mwf_le _ Θ); [by etrans| |by etrans|]; done. }
      split_and!.
      - intros k en en' Hk Hk'. apply map_lookup_filter_Some in Hk as [Hk [Hc1 _]]. apply map_lookup_filter_Some in Hk' as [Hk' _].
        exact (D0 k en en' Hc1 (lookup_weaken _ _ _ _ Hk Sr) (lookup_weaken _ _ _ _ Hk' SM)).
      - apply Hw. right. apply map_filter_subseteq.
      - apply Hw. right. apply map_filter_subseteq.
      - apply Hw. left. apply map_filter_subseteq.
      - apply Hw. left. apply map_filter_subseteq. }
    assert (mfiltC C Θr ∪ mfiltC C ΘM = Ψ) as EΨ.
    { rewrite HΨ, HΘ. unfold mfiltC. rewrite map_filter_union by done. apply map_union_comm. by apply map_disjoint_filter. }
    assert (pconn (s_ch C (mproj Θr), {[+ e' +]}) (s_ch C (mproj ΘM), {[+ App v EUnit +]}) (chans_of (mproj (mcutof C Θr))) =
            (C, {[+ e' +]} ⊎ {[+ App v EUnit +]})) as Ep.
    { unfold pconn. cbn [fst snd]. rewrite side_cut. f_equal. symmetry. exact HC. }
    assert (∀ m, ole m n → Pm κ cm m W1 (mfiltC C Θr ∪ mcutof C Θr) T (s_ch C (mproj Θr), {[+ e' +]}) →
              Pm κ cm m W1 Ψ T (C, {[+ e' +]} ⊎ {[+ App v EUnit +]})) as Hcomp.
    { intros m Hm' H1. rewrite <-EΨ, <-Ep. exact (sem_pm_connect κ cm m W1 _ _ _ _ _ _ T HT H1 (HCh m Hm') Hmc). }
    split.
    - intros Hc0. apply Hcomp; [apply ole_refl|]. by apply P1.
    - intros Hc0 j Hj. apply Hcomp; [exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj))|]. by apply P2.
  Qed.

  Lemma node W Θ T e : MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xt W Θ T ∅ None e → Φt W Θ T ∅ None e.
  Proof.
    intros Hb. apply node_gen; [done|]. intros Ψ ΘB C HT Hm. exact (spawn_case W Θ T e Ψ ΘB C HT Hm Hb).
  Qed.
End node.

(** ** P-Term *)

Lemma pterm_level κ cm n : (∀ j, olt j n → PTermL κ cm j) → PTermL κ cm n.
Proof.
  intros IH W Θ T t Ψ ΘB C HT Hm Ht.
  assert (∀ W Θ T F d e, MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n)
            (λ W Θ T F d e, Em κ cm n W Θ T F d e ∧ Φren (Φt κ cm n) W Θ T F d e) W Θ T F d e →
            Φt κ cm n W Θ T F d e) as Hnode.
  { intros W' Θ' T' F d e Hb HF Hd. subst F d. exact (node κ cm n IH W' Θ' T' e Hb eq_refl eq_refl). }
  pose proof (Em_ind_ren κ cm n (Φt κ cm n) Hnode W Θ T ∅ None t Ht id (kinj_id Θ)) as H.
  rewrite mren_id_map, emap_id in H. exact (H eq_refl eq_refl HT Ψ ΘB C Hm).
Qed.

Theorem pterm_all κ cm m : PTermL κ cm m.
Proof.
  induction m as [m IH] using oind. by apply pterm_level.
Qed.

(** P-Term at a mode: a single thread in E at the empty future and frame,
    over an interface that reads the free ends of its environment, is in
    P. *)
Theorem sem_pm_term κ cm n W Θ Ψ ΘB C t T :
  tfree T → msth cm Θ Ψ ΘB C → Em κ cm n W Θ T ∅ None t → Pm κ cm n W Ψ T (C, {[+ t +]}).
Proof. intros HT Hm Ht. exact (pterm_all κ cm n W Θ T t Ψ ΘB C HT Hm Ht). Qed.

(** P-Term: a single thread in E at the empty future, over Σ free of dual pairs
    and the dual pairs Θ_B of its restricted channels, is in P. *)
Theorem sem_p_term κ n W Θ Σ ΘB C t T :
  tfree T → sth Θ Σ ΘB C → t ∈ E[κ]^W _ n⟦Θ ⊢ T⟧^∅ → (C, {[+ t +]}) ∈ P[κ]^W _ n⟦Σ ⊢ T⟧.
Proof.
  intros HT Hs Ht. apply (sem_pm_term κ None n W (mlift Θ) (mlift Σ) (mlift ΘB) C t T HT).
  - split_and!; [by rewrite !mproj_mlift|by rewrite (st_env _ _ _ _ Hs), mlift_union|done].
  - apply Em_none_rel. by rewrite mproj_mlift.
Qed.
