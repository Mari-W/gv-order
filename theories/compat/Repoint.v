(** * Re-choices of points under the operations of composition

    A τ step at mode [Some μ] may choose the points of restricted ends
    again ([hrepoint], relation/Relation.v). The composite of P-Connect
    and the fused configuration of [Pm_gfuse] re-choose what their parts
    re-choose. This file proves that a re-choice keeps the interface
    ([hrepoint_hifc]), is the identity off the restricted channels
    ([hrepoint_lookup_off]), and survives forgetting channels
    ([hrepoint_forget]), a disjoint frame ([hrepoint_frame]) and a
    renaming of the held ends ([hrepoint_gren]). *)

From GV Require Export compat.Occ compat.Connect relation.MRename compat.CrelRename.


Lemma chans_of_elem_r c (Σ : senv) : c ∈ chans_of Σ ↔ ∃ o, o ∈ dom Σ ∧ ech o = c.
Proof. unfold chans_of. rewrite elem_of_map. naive_solver. Qed.

(** ** Waiting threads

    Whether a thread waits on an end is decided by its redex
    ([waits_act]). *)

Definition aends (a : action) : gset cend :=
  match a with
  | ARecv o | ASend o _ | AClose o | ASel o _ | ABra o => {[o]}
  | ALink o1 o2 => {[o1]} ∪ {[o2]}
  | _ => ∅
  end.

Lemma waits_act (q : config) s o : waits q s o ↔ ∃ e a, q.2 !! s = Some e ∧ act e = Some a ∧ o ∈ aends a.
Proof.
  split.
  - intros (e & σ & e' & He & Hst & Ho). destruct (act_step _ _ _ Hst) as (a & Ha & Hoff).
    exists e, a. split_and!; [done|done|].
    destruct a, σ; simpl in Hoff, Ho |- *; try done; destruct_and?; subst; set_solver.
  - intros (e & a & He & Ha & Ho).
    destruct a as [| | | |b|b v|b|b1 b2|b k|b|b]; simpl in Ho; try (exfalso; set_solver).
    + destruct (act_offer_sig e _ (LSess (SRecv b EUnit)) Ha (conj eq_refl I)) as [e' Hst].
      exists e, (SRecv b EUnit), e'. split_and!; [done|done|simpl; set_solver].
    + destruct (act_offer_sig e _ (LSess (SSend b v)) Ha (conj eq_refl eq_refl)) as [e' Hst].
      exists e, (SSend b v), e'. split_and!; [done|done|simpl; set_solver].
    + destruct (act_offer_sig e _ (LSess (SClose b)) Ha eq_refl) as [e' Hst].
      exists e, (SClose b), e'. split_and!; [done|done|simpl; set_solver].
    + destruct (act_offer_sig e _ (LSess (SLink ({[b1]} ∪ {[b2]}))) Ha eq_refl) as [e' Hst].
      exists e, (SLink ({[b1]} ∪ {[b2]})), e'. split_and!; [done|done|simpl; set_solver].
    + destruct (act_offer_sig e _ (LSess (SSel b k)) Ha (conj eq_refl eq_refl)) as [e' Hst].
      exists e, (SSel b k), e'. split_and!; [done|done|simpl; set_solver].
    + destruct (act_offer_sig e _ (LSess (SBra b true)) Ha eq_refl) as [e' Hst].
      exists e, (SBra b true), e'. split_and!; [done|done|simpl; set_solver].
Qed.

Global Instance waits_dec (q : config) s o : Decision (waits q s o).
Proof.
  destruct (q.2 !! s) as [e|] eqn:He; [destruct (act e) as [a|] eqn:Ha|].
  - destruct (decide (o ∈ aends a)) as [Ho|Ho]; [left|right]; rewrite waits_act.
    + by exists e, a.
    + intros (e' & a' & He' & Ha' & Ho'). rewrite He in He'. injection He' as <-.
      rewrite Ha in Ha'. injection Ha' as <-. done.
  - right. rewrite waits_act. intros (e' & a' & He' & Ha' & _). rewrite He in He'. injection He' as <-. congruence.
  - right. rewrite waits_act. intros (e' & a' & He' & _). congruence.
Defined.

(** A session step other than a link: its thread has no link redex. *)
Lemma notlink_at (q : config) s e σ f : q.2 !! s = Some e → tstep e (LSess σ) f → ¬ slink σ → ¬ link_at q s.
Proof.
  intros He Hst Nl (e0 & os & f0 & He0 & Hst0). rewrite He in He0. injection He0 as <-.
  destruct (act_step _ _ _ Hst) as (a & Ha & Hoa). destruct (act_step _ _ _ Hst0) as (a' & Ha' & Hoa').
  rewrite Ha in Ha'. injection Ha' as <-. destruct (offers_link _ _ Hoa') as (b1 & b2 & -> & _).
  destruct σ; simpl in Hoa; try done.
Qed.

(** A link redex on an end off the restricted channels: the end is held
    (the τ link and the offered link both read its entry). *)
Lemma link_held_side κ cm n Vl Pl VN X W Ξ T (q : config) N s e os f o : cm = Some N →
  MPsteps κ cm n Vl Pl VN X W Ξ T q → q.2 !! s = Some e → tstep e (LSess (SLink os)) f → o ∈ os → ech o ∉ q.1 →
  o ∈ dom Ξ.
Proof.
  intros HN HS He Hst Ho Nc. destruct (act_step _ _ _ Hst) as (a & Ha & Hoa).
  destruct (offers_link _ _ Hoa) as (b1 & b2 & -> & ->).
  assert (∃ z, ({[b1]} ∪ {[b2]} : gset cend) = {[o]} ∪ {[z]}) as [z Ez].
  { apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; [by exists b2|exists b1; set_solver]. }
  rewrite Ez in Hst. pose proof HS as (Htau & _ & _ & _ & _ & _ & Hlnk & _).
  destruct q as [C M]. simpl in He, Nc.
  destruct (decide (ech z ∈ C)) as [Hz0|Hz0].
  - assert (tstep e (LSess (SLink ({[z]} ∪ {[o]}))) f) as Hst' by (by rewrite (comm_L (∪) {[z]})).
    pose proof (p_act_link C M s e z o f He Hst' Hz0) as St.
    destruct (Htau _ _ St eq_refl (λ H, H)) as (W' & Ξ' & _ & Hht & _).
    { simpl. intros c Hc1 Hc2. apply elem_of_difference in Hc1 as [Hc1 _].
      apply chans_of_elem_r in Hc2 as (u & Hu & <-). rewrite dom_mproj in Hu. apply dom_hifc in Hu as [Hu _]. done. }
    rewrite HN in Hht. destruct Hht as (Ξ00 & (Ξ0 & Hs0 & _) & _). simpl in Hs0.
    destruct Hs0 as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _)|(_ & _ & Hs0)]; [by eapply elem_of_dom_2|].
    destruct (Hs0 Nc) as (t & j & S2 & x & fm & _ & _ & E & _). by eapply elem_of_dom_2.
  - assert (istep (C, M) (EvOffer s (SLink ({[o]} ∪ {[z]}))) (C ∖ ∅, <[s := f]> M)) as St.
    { eapply p_act_session; [done|exact Hst|]. simpl. intros c (u & -> & Hu)%elem_of_map Hc.
      apply elem_of_union in Hu as [Hu|Hu]; apply elem_of_singleton in Hu as ->; done. }
    destruct (Hlnk _ _ _ St) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & Eos & _ & L1 & L2 & _).
    assert (o = o1 ∨ o = o2) as [->| ->].
    { assert (o ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A by (rewrite <-Eos; apply elem_of_union_l, elem_of_singleton; done).
      clear -A. set_solver. }
    + apply lookup_hifc_Some in L1 as [_ [t L1]]. by eapply elem_of_dom_2.
    + apply lookup_hifc_Some in L2 as [_ [t L2]]. by eapply elem_of_dom_2.
Qed.

Section repoint.
  Implicit Types (W : world) (q : config) (Ξ : held).

  Lemma hrepoint_dom W q Ξ Ξ' : hrepoint W q Ξ Ξ' → dom Ξ' = dom Ξ.
  Proof. by intros [? _]. Qed.

  Lemma hrepoint_some W q Ξ Ξ' o he : hrepoint W q Ξ Ξ' → Ξ !! o = Some he →
    ∃ he', Ξ' !! o = Some he' ∧ hrepoint_at W q o he he'.
  Proof.
    intros [Hd H] E. assert (o ∈ dom Ξ') as Ho by (rewrite Hd; by eapply elem_of_dom_2).
    apply elem_of_dom in Ho as [he' E']. exists he'. split; [done|]. by apply (H o).
  Qed.

  Lemma hrepoint_none W q Ξ Ξ' o : hrepoint W q Ξ Ξ' → Ξ !! o = None → Ξ' !! o = None.
  Proof.
    intros Hr E. apply not_elem_of_dom. rewrite (hrepoint_dom _ _ _ _ Hr). by apply not_elem_of_dom.
  Qed.

  Lemma hrepoint_at_off W q o he he' : hrepoint_at W q o he he' → ech o ∉ q.1 → he' = he.
  Proof.
    destruct he as [t [[S x] fm]], he' as [t' [[S' x'] fm']].
    intros (H1 & H2 & H3 & H4 & _) Ho. simpl in *. specialize (H4 Ho). by subst.
  Qed.

  Lemma hrepoint_lookup_off W q Ξ Ξ' o : hrepoint W q Ξ Ξ' → ech o ∉ q.1 → Ξ' !! o = Ξ !! o.
  Proof.
    intros Hr Ho. destruct (Ξ !! o) as [he|] eqn:E.
    - destruct (hrepoint_some _ _ _ _ _ _ Hr E) as (he' & E' & Ha). rewrite E'. f_equal.
      exact (hrepoint_at_off _ _ _ _ _ Ha Ho).
    - exact (hrepoint_none _ _ _ _ _ Hr E).
  Qed.

  (** A re-choice keeps the interface. *)
  Lemma hrepoint_hifc W q Ξ Ξ' : hrepoint W q Ξ Ξ' → hifc q.1 Ξ' = hifc q.1 Ξ.
  Proof.
    intros Hr. apply map_eq. intros o. destruct (decide (ech o ∈ q.1)) as [Hc|Hc].
    - transitivity (@None mentry); [|symmetry]; apply lookup_hifc_None; by left.
    - rewrite !lookup_hifc by done. by rewrite (hrepoint_lookup_off _ _ _ _ _ Hr Hc).
  Qed.

  (** Forgetting channels keeps a re-choice. *)
  Lemma hrepoint_forget W q K Ξ Ξ' : hrepoint W q Ξ Ξ' → hrepoint W q (hforget K Ξ) (hforget K Ξ').
  Proof.
    intros Hr. split.
    - apply set_eq. intros o. rewrite !elem_of_dom, !lookup_hforget.
      destruct (Ξ !! o) as [he|] eqn:E.
      + destruct (hrepoint_some _ _ _ _ _ _ Hr E) as (he' & E' & (H1 & H2 & _)). rewrite E'. simpl. rewrite H2.
        destruct (decide (ech o ∈ K)), (decide (idle he'.2.1.1)); split; intros [? ?]; try discriminate; eauto.
      + by rewrite (hrepoint_none _ _ _ _ _ Hr E).
    - intros o he he' (he0 & E0 & C0)%hforget_lookup_Some (he1 & E1 & C1)%hforget_lookup_Some.
      destruct Hr as [_ H]. destruct (H o he0 he1 E0 E1) as (H1 & H2 & H3 & H4 & H5).
      destruct C0 as [[Nk ->]|(Hk & _ & ->)], C1 as [[Nk' ->]|(Hk' & _ & ->)]; try done; split_and!; simpl; done.
  Qed.

  (** A re-choice of a part is a re-choice of its union with a disjoint
      part, at a configuration with more restricted channels whose
      threads wait on a re-chosen end of the part only where q does. *)
  Lemma hrepoint_frame W q q' Ξ Ξ' Ξ2 :
    hrepoint W q Ξ Ξ' → dom Ξ ## dom Ξ2 → q.1 ⊆ q'.1 →
    (∀ s o, waits q' s o → o ∈ dom Ξ → ech o ∈ q.1 → waits q s o) →
    hrepoint W q' (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros Hr Hd Hq Hw. split.
    - rewrite !dom_union_L. by rewrite (hrepoint_dom _ _ _ _ Hr).
    - intros o he he' E E'. destruct (Ξ !! o) as [he0|] eqn:E0.
      + rewrite (lookup_union_Some_l _ _ _ _ E0) in E. assert (he = he0) as -> by congruence.
        destruct (hrepoint_some _ _ _ _ _ _ Hr E0) as (he1 & E1 & Ha).
        rewrite (lookup_union_Some_l _ _ _ _ E1) in E'. assert (he' = he1) as -> by congruence.
        destruct Ha as (H1 & H2 & H3 & H4 & H5). split_and!; [done..| |].
        * intros Ho. apply H4. intros A. apply Ho. by apply Hq.
        * intros s Hs. destruct (decide (ech o ∈ q.1)) as [Ho|Ho].
          -- apply (H5 s). apply Hw; [done|by eapply elem_of_dom_2|done].
          -- left. symmetry. by apply H4.
      + pose proof (hrepoint_none _ _ _ _ _ Hr E0) as E1.
        rewrite lookup_union_r in E by done. rewrite lookup_union_r in E' by done.
        rewrite E in E'. assert (he' = he) as -> by congruence.
        split_and!; [done..|intros _; done|intros s _; by left].
  Qed.

  Lemma hrepoint_frame_r W q q' Ξ Ξ' Ξ1 :
    hrepoint W q Ξ Ξ' → dom Ξ1 ## dom Ξ → q.1 ⊆ q'.1 →
    (∀ s o, waits q' s o → o ∈ dom Ξ → ech o ∈ q.1 → waits q s o) →
    hrepoint W q' (Ξ1 ∪ Ξ) (Ξ1 ∪ Ξ').
  Proof.
    intros Hr Hd Hq Hw.
    rewrite (map_union_comm Ξ1 Ξ) by (by apply map_disjoint_dom).
    rewrite (map_union_comm Ξ1 Ξ') by (apply map_disjoint_dom; by rewrite (hrepoint_dom _ _ _ _ Hr)).
    apply (hrepoint_frame W q q' Ξ Ξ' Ξ1); [done|by apply disjoint_sym|done|done].
  Qed.

  (** A renaming of the held ends keeps a re-choice when the restricted
      channels go to restricted channels, and a thread that waits on the
      image of a re-chosen end waits on that end. *)
  Lemma hrepoint_gren W p q h Ξ Ξ' : hrepoint W p Ξ Ξ' → kinj h Ξ →
    (∀ o, o ∈ dom Ξ → ech o ∈ p.1 → ech (h o) ∈ q.1) →
    (∀ s o, waits q s (h o) → o ∈ dom Ξ → ech o ∈ p.1 → waits p s o) →
    hrepoint W q (gren h Ξ) (gren h Ξ').
  Proof.
    intros Hr Hk Hf Hw. pose proof (hrepoint_dom _ _ _ _ Hr) as Hd.
    assert (kinj h Ξ') as Hk' by (apply (kinj_dom h Ξ); [by rewrite Hd|done]).
    split; [by rewrite (gren_dom h Ξ' Hk'), (gren_dom h Ξ Hk), Hd|].
    intros o' he he' (u & -> & Eu)%gren_lookup_inv (u' & Eu' & E')%gren_lookup_inv.
    assert (u' ∈ dom Ξ) as Hu' by (rewrite <-Hd; by eapply elem_of_dom_2).
    apply elem_of_dom in Hu' as [v Ev]. assert (u' = u) as -> by (apply (Hk u' u v he Ev Eu); by symmetry).
    destruct (hrepoint_some _ _ _ _ _ _ Hr Eu) as (he1 & E1 & Ha). rewrite E1 in E'. injection E' as ->.
    destruct Ha as (H1 & H2 & H3 & H4 & H5). split_and!; [done|done|done| |].
    - intros Hq. apply H4. intros Hp. apply Hq. apply Hf; [by eapply elem_of_dom_2|done].
    - intros s Hs. destruct (decide (ech u ∈ p.1)) as [Hp|Hp].
      + apply (H5 s). apply Hw; [done|by eapply elem_of_dom_2|done].
      + left. symmetry. by apply H4.
  Qed.

  (** Whether every thread of q that waits on the image of a restricted
      end of Ξ waits on that end in p is decided. *)
  Lemma waits_img_dec (p q : config) (h : cend → cend) (Ξ : held) :
    (∀ s o, waits q s (h o) → o ∈ dom Ξ → ech o ∈ p.1 → waits p s o) ∨
    ¬ (∀ s o, waits q s (h o) → o ∈ dom Ξ → ech o ∈ p.1 → waits p s o).
  Proof.
    destruct (decide (set_Forall (λ o, set_Forall (λ s, ech o ∈ p.1 → waits q s (h o) → waits p s o) (dom q.2)) (dom Ξ)))
      as [Y|Y]; [left|right].
    - intros s o Hw Ho Hc. apply (Y o Ho s); [|done|done].
      destruct Hw as (e & _ & _ & He & _). by eapply elem_of_dom_2.
    - intros J. apply Y. intros o Ho s _ Hc Hw. by apply J.
  Qed.
End repoint.
