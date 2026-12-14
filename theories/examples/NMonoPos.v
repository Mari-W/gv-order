(** * The composite of NMono is accepted with bounds per end (co-tickets)

    With one global bound N, P at mode Some N is not monotone in N
    (branch n-mono, lockfree/NMono.v). The composite link⟨c⁺, d⁻⟩ ∥
    close e⁺, with c⁺ and d⁻ at credit and tickets 1 and e⁺ at credit
    and tickets 2, is in no lf_semx at any N there ([nm_compose_none]).
    At N ≤ 1 the cap m ≤ N fails at e⁺. At N ≥ 2 the offered link asks
    1 + 1 > N and fails.

    Each end now carries its own bound u. The interface η' puts c⁺ and
    d⁻ at credit 1, tickets 1 and bound 1, and e⁺ at credit 2, tickets 2
    and any bound u. The cap reads no bound, so e⁺ passes it. Close reads
    no bound either. The link reads only the bounds of its own two ends,
    1 + 1 ≥ 1 + 1 ([tlink]). The two components meet at the empty cut,
    so P-Connect asks no [tpair]. The mode N plays no part.

    - [nm_link_typed] types the link by P-Term.
    - [nm_close_typed] types the close by P-Term.
    - [nm_compose_typed] types the composite by P-Connect over the empty
      cut, at every N and every bound u of e⁺.
    - [nm_compose_sem] puts the composite in lf_sems at the interface η',
      by [lf_fundamental]. *)

From GV Require Import examples.LFTools examples.LFLink examples.LFClose.

Definition le_ : cend := EPos "e".

(** c⁺ and d⁻ at credit, tickets and bound 1, e⁺ at credit and tickets 2
    with bound u, every other end at 0 within 1. *)
Definition np_eta (u : fuel) : iann :=
  λ o, if decide (o = lc ∨ o = ld) then (Some 1, (Some 1, Some 1))
       else if decide (o = le_) then (Some 2, (Some 2, u)) else (Some 0, (Some 0, Some 1)).

Lemma np_eta_lc u : np_eta u lc = (Some 1, (Some 1, Some 1)).
Proof. unfold np_eta. by rewrite decide_True by (by left). Qed.
Lemma np_eta_ld u : np_eta u ld = (Some 1, (Some 1, Some 1)).
Proof. unfold np_eta. by rewrite decide_True by (by right). Qed.
Lemma np_eta_le u : np_eta u le_ = (Some 2, (Some 2, u)).
Proof.
  unfold np_eta. rewrite decide_False; [by rewrite decide_True|].
  intros [H|H]; inversion H.
Qed.

(** ** The link *)

Definition np_Θ (x : point) : tenv :=
  {[lc := TE SEnd x (Some 1) (Some 1, Some 1)]} ∪ {[ld := TE (dual SEnd) x‾ (Some 1) (Some 1, Some 1)]}.

Lemma np_disj x :
  ({[lc := TE SEnd x (Some 1) (Some 1, Some 1)]} : tenv) ##ₘ {[ld := TE (dual SEnd) x‾ (Some 1) (Some 1, Some 1)]}.
Proof. apply map_disjoint_singleton_l, lookup_singleton_ne. discriminate. Qed.

(** The thread at any mode. E-Link asks 1 + 1 ≥ 1 + 1 at each end. *)
Lemma np_link_thread (M : mode) W x :
  typed W M (np_Θ x) hc_empty [] (∅, None) lk_link TUnit (fadd (Some 0) (Some 0)).
Proof.
  eapply e_link.
  - eapply (e_pair W M (np_Θ x) {[lc := TE SEnd x (Some 1) (Some 1, Some 1)]}
      {[ld := TE (dual SEnd) x‾ (Some 1) (Some 1, Some 1)]}
      {[ld := TE (dual SEnd) x‾ (Some 1) (Some 1, Some 1)]} hc_empty [] [] [] [] _ _ _ _ _ _ (Some 0) (Some 0)).
    + split; [exact (np_disj x)|done].
    + constructor.
    + shelve.
    + shelve.
    + apply e_chan; [apply spare_unl; intros y o Hy; by rewrite lookup_nil in Hy|solve [done|apply fle_refl|cbn; lia]].
    + intros o. destruct (decide (o = ld)) as [->|Hne].
      * rewrite lookup_singleton_eq. simpl. split_and!; [done|done|done|lia|done|lia].
      * by rewrite lookup_singleton_ne.
    + constructor.
    + apply e_chan; [apply spare_unl; intros y o Hy; by rewrite lookup_nil in Hy|solve [done|apply fle_refl|cbn; lia]].
    + apply age_sess. simpl. lia.
  - unfold tlink. simpl. lia.
  - unfold tlink. simpl. lia.
Unshelve. all: exact I.
Qed.

Lemma np_link_tenv u x : tenv_ofk (np_eta u) (Σl x) ∪ ∅ = np_Θ x.
Proof.
  rewrite map_union_empty. apply map_eq. intros o. rewrite lookup_tenv_ofk. unfold Σl, np_Θ.
  destruct (decide (o = lc)) as [->|H1]; [|destruct (decide (o = ld)) as [->|H2]].
  - rewrite lookup_union_r by (by rewrite lookup_singleton_ne).
    rewrite lookup_union_l' by (by rewrite lookup_singleton_eq). rewrite !lookup_singleton_eq, np_eta_lc. done.
  - rewrite lookup_union_l' by (by rewrite lookup_singleton_eq).
    rewrite lookup_union_r by (by rewrite lookup_singleton_ne). rewrite !lookup_singleton_eq, np_eta_ld. done.
  - rewrite !lookup_union_r by (by rewrite lookup_singleton_ne). by rewrite !lookup_singleton_ne.
Qed.

Lemma np_dom_Σl x o : o ∈ dom (Σl x) → o = lc ∨ o = ld.
Proof.
  unfold Σl. rewrite dom_union_L, !dom_singleton_L.
  intros Ho. apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho; tauto.
Qed.

Theorem nm_link_typed u x :
  ptyped (Some tt) (np_eta u) sw_empty (Σl x) (∅, {[+ lk_link +]}) TUnit.
Proof.
  apply (p_term (Some tt) (np_eta u) sw_empty (Σl x) ∅ ∅ _ TUnit (fadd (Some 0) (Some 0))).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - set_solver.
  - intros o Ho Hd. unfold Σl in Ho, Hd. rewrite dom_union_L, !dom_singleton_L in Ho, Hd.
    apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->;
      apply elem_of_union in Hd as [Hd|Hd]; apply elem_of_singleton in Hd; discriminate Hd.
  - intros o e He. unfold Σl in He. apply lookup_union_Some_raw in He as [He|[_ He]];
      apply lookup_singleton_Some in He as [_ <-]; exact I.
  - set_solver.
  - intros o Ho. destruct (np_dom_Σl x o Ho) as [->| ->]; [rewrite np_eta_lc|rewrite np_eta_ld];
      apply tfin_fin; by eexists.
  - rewrite np_link_tenv. apply np_link_thread.
  - apply sw_empty_ok.
Qed.

(** ** The close *)

Theorem nm_close_typed u y :
  ptyped (Some tt) (np_eta u) W_cl {[le_ := (SEnd, y)]} (∅, {[+ cl le_ +]}) TUnit.
Proof.
  apply (p_term (Some tt) (np_eta u) W_cl _ ∅ ∅ _ TUnit (fadd (Some 0) (Some 1))).
  - constructor.
  - intros o'. rewrite dom_empty_L. set_solver.
  - set_solver.
  - apply pfree_singleton.
  - intros o' e' He. apply lookup_singleton_Some in He as [_ <-]. done.
  - set_solver.
  - intros o' Ho'. rewrite dom_singleton_L, elem_of_singleton in Ho'. subst o'.
    rewrite np_eta_le. apply tfin_fin. by eexists.
  - rewrite map_union_empty.
    assert (tenv_ofk (np_eta u) {[le_ := (SEnd, y)]} = {[le_ := TE SEnd y (Some 2) (Some 2, u)]}) as ->.
    { apply map_eq. intros o'. rewrite lookup_tenv_ofk. destruct (decide (o' = le_)) as [->|Hne].
      - rewrite !lookup_singleton_eq, np_eta_le. done.
      - by rewrite !lookup_singleton_ne. }
    apply cl_typed, fle_refl.
  - apply sw_empty_ok.
Qed.

(** ** The composite *)

Definition Σab (x y : point) : senv := Σl x ∪ {[le_ := (SEnd, y)]}.

Lemma np_chans_Σl x : chans_of (Σl x) = {["d"]} ∪ {["c"]}.
Proof. unfold chans_of, Σl. by rewrite dom_union_L, !dom_singleton_L, set_map_union_L, !set_map_singleton_L. Qed.

Lemma np_senv_dual_empty : senv_dual ∅ = ∅.
Proof. unfold senv_dual. by rewrite fmap_empty, kmap_empty. Qed.

(** link⟨c⁺, d⁻⟩ ∥ close e⁺ over the interface Σab at η', at every mode
    N and every bound u of e⁺. *)
Theorem nm_compose_typed u x y :
  ptyped (Some tt) (np_eta u) (sw_empty ⊔ W_cl) (Σab x y) (∅, {[+ lk_link +]} ⊎ {[+ cl le_ +]}) TUnit.
Proof.
  pose proof (p_connect (Some tt) (np_eta u) sw_empty W_cl (Σl x) {[le_ := (SEnd, y)]} ∅
    ∅ ∅ {[+ lk_link +]} {[+ cl le_ +]} TUnit) as H.
  rewrite np_senv_dual_empty, chans_of_none, !(right_id_L ∅ (∪)) in H.
  unfold Σab. apply H; clear H.
  - apply nm_link_typed.
  - apply nm_close_typed.
  - rewrite np_chans_Σl, chans_of_single. set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - set_solver.
  - intros o Ho. rewrite dom_empty_L in Ho. set_solver.
  - apply wok_overlap_join, swf_wok, swf_bare. intros g [Hg|Hg]; destruct Hg.
Qed.

(** The composite is in lf_sems at the interface η'. *)
Theorem nm_compose_sem (EM : excluded_middle) u x y :
  lf_sems (np_eta u) (sw_empty ⊔ W_cl) (Σab x y) (∅, {[0 := lk_link]} ∪ {[1 := cl le_]}) TUnit.
Proof. apply (lf_fundamental EM). rewrite erase_two by done. apply nm_compose_typed. Qed.
