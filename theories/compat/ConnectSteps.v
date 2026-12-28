(** * P-Connect, the step clause of the composite (stage S4)

    One lemma per kind of step of the composite, over the clauses of the
    two components (compat/Connect.v). *)

From GV Require Export compat.ConnectCtx compat.ConnectRen.

(** ** The held ends of a composite: one side acts, the other is a frame

    An event of one side changes only the entries of that side: the
    other side's entries have other holders and other ends. *)

Section frame.
  Implicit Types (Ξ : held).

  Lemma lookup_union_r_held Ξ Ξ2 o : o ∉ dom Ξ → (Ξ ∪ Ξ2) !! o = Ξ2 !! o.
  Proof. intros Ho. apply not_elem_of_dom in Ho. rewrite lookup_union, Ho. by destruct (Ξ2 !! o). Qed.

  Lemma hlow_frame i X Ξ Ξ' Ξ2 : hlow i X Ξ Ξ' → (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) →
    hlow i X (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros (Hd & Hk & Hdec) H2. split_and!.
    - by rewrite !dom_union_L, Hd.
    - intros o he E Hc. apply lookup_union_Some_raw in E as [E|[E0 E]].
      + apply lookup_union_Some_l. by apply Hk.
      + apply lookup_union_Some_raw. right. split; [|done]. apply not_elem_of_dom. rewrite Hd. by apply not_elem_of_dom.
    - intros o en E HoX HoM. apply lookup_union_Some_raw in E as [E|[E0 E]].
      + destruct (Hdec o en E HoX HoM) as [A B]. split.
        * intros Hid. apply lookup_union_Some_l. by apply A.
        * intros Hid. destruct (B Hid) as (a' & E' & Ha). exists a'. split; [by apply lookup_union_Some_l|done].
      + exfalso. by apply (H2 o (i, en) E).
  Qed.

  Lemma hmove_frame i j A Ξ Ξ' Ξ2 : hmove i j A Ξ Ξ' → (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) →
    hmove i j A (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros (Hd & Hk & Hmv) H2. split_and!.
    - by rewrite !dom_union_L, Hd.
    - intros o he E Ho. apply lookup_union_Some_raw in E as [E|[E0 E]].
      + apply lookup_union_Some_l. by apply Hk.
      + apply lookup_union_Some_raw. right. split; [|done]. apply not_elem_of_dom. rewrite Hd. by apply not_elem_of_dom.
    - intros o en Ho E. apply lookup_union_Some_raw in E as [E|[E0 E]].
      + destruct (Hmv o en Ho E) as (a' & E' & Ha). exists a'. split; [by apply lookup_union_Some_l|done].
      + exfalso. by apply (H2 o (i, en) E).
  Qed.

  Lemma hown_frame (A : gset cend) j Ξ Ξ2 : (∀ o, o ∈ dom Ξ2 → o ∉ A) → hown A j (Ξ ∪ Ξ2) = hown A j Ξ ∪ Ξ2.
  Proof.
    intros H2. apply map_eq. intros o. rewrite lookup_hown, !lookup_union, lookup_hown.
    destruct (Ξ !! o) as [he|] eqn:E, (Ξ2 !! o) as [he2|] eqn:E2; simpl; try done.
    rewrite decide_False; [done|]. apply H2. by eapply elem_of_dom_2.
  Qed.

  Lemma kmapr_csub_frame o1 o2 Ξ Ξ2 : o1 ∉ dom Ξ2 → edual o1 ∉ dom Ξ2 → o2 ∉ dom Ξ2 → o1 ≠ o2 →
    kmapr (csub o1 o2) (delete o1 (delete o2 (Ξ ∪ Ξ2))) = kmapr (csub o1 o2) (delete o1 (delete o2 Ξ)) ∪ Ξ2.
  Proof.
    intros N1 N1' N2 Ne. apply map_eq. intros k.
    rewrite lookup_union, (lookup_kmapr_csub o1 o2 (delete o1 (delete o2 (Ξ ∪ Ξ2)))) by (first [done|rewrite !dom_delete_L; set_solver]).
    rewrite (lookup_kmapr_csub o1 o2 (delete o1 (delete o2 Ξ))) by (first [done|rewrite !dom_delete_L; set_solver]).
    assert (o1 ≠ edual o1) as A1 by (intros Eq; apply (edual_ne o1); by rewrite <-Eq).
    destruct (decide (k = o2)) as [->|Nk2].
    - destruct (decide (o2 = edual o1)) as [E|E].
      + rewrite <-E. rewrite !(lookup_delete_ne _ o1 o2) by done. rewrite !lookup_delete_eq.
        apply not_elem_of_dom in N2. by rewrite N2.
      + rewrite !lookup_delete_ne by (by apply not_eq_sym). rewrite lookup_union.
        apply not_elem_of_dom in N1', N2. rewrite N1', N2. by destruct (Ξ !! edual o1).
    - destruct (decide (k = edual o1)) as [->|Nk1].
      + apply not_elem_of_dom in N1'. by rewrite N1'.
      + destruct (decide (k = o1)) as [->|Nk].
        * rewrite !lookup_delete_eq. apply not_elem_of_dom in N1. by rewrite N1.
        * rewrite !lookup_delete_ne by (by apply not_eq_sym). by rewrite lookup_union.
  Qed.

  Lemma filter_frame (A : gset cend) Ξ Ξ2 : (∀ o, o ∈ dom Ξ2 → o ∉ A) →
    filter (λ oe : cend * hentry, oe.1 ∉ A) (Ξ ∪ Ξ2) = filter (λ oe : cend * hentry, oe.1 ∉ A) Ξ ∪ Ξ2.
  Proof.
    intros H2. apply map_eq. intros o. rewrite lookup_union.
    destruct (decide (o ∈ A)) as [Ho|Ho].
    - rewrite !map_lookup_filter_None_2; [|by right; intros ? _; simpl; tauto|by right; intros ? _; simpl; tauto].
      + destruct (Ξ2 !! o) eqn:E; [|done]. exfalso. apply (H2 o); [by eapply elem_of_dom_2|done].
    - destruct ((Ξ ∪ Ξ2) !! o) as [he|] eqn:E.
      + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. rewrite lookup_union in E.
        destruct (Ξ !! o) as [he1|] eqn:E1.
        * rewrite (map_lookup_filter_Some_2 _ _ _ _ E1) by done. done.
        * rewrite map_lookup_filter_None_2 by (by left). done.
      + pose proof E as E'. apply lookup_union_None in E' as [E1 E2]. rewrite !map_lookup_filter_None_2 by (by left). by rewrite E2.
  Qed.

  Lemma delete_frame o Ξ Ξ2 : o ∉ dom Ξ2 → delete o (Ξ ∪ Ξ2) = delete o Ξ ∪ Ξ2.
  Proof. intros Ho. rewrite delete_union, (delete_id Ξ2); [done|]. by apply not_elem_of_dom. Qed.

  Lemma holds_frame Ξ Ξ2 i o : holds Ξ i o → holds (Ξ ∪ Ξ2) i o.
  Proof. intros [en E]. exists en. by apply lookup_union_Some_l. Qed.

  Lemma lookup_hsty1_eq o S Ξ t S0 x fm : Ξ !! o = Some (t, ((S0, x), fm)) → hsty1 o S Ξ !! o = Some (t, ((S, x), fm)).
  Proof. intros E. unfold hsty1. by rewrite lookup_alter_eq, E. Qed.

  Lemma lookup_hsty1_ne o S Ξ k : k ≠ o → hsty1 o S Ξ !! k = Ξ !! k.
  Proof. intros Nk. unfold hsty1. by rewrite lookup_alter_ne by (by apply not_eq_sym). Qed.

  Lemma dom_hsty1 o S Ξ : dom (hsty1 o S Ξ) = dom Ξ.
  Proof. unfold hsty1. by rewrite dom_alter_L. Qed.

  (** The protocol of an end of one side set, the other side a frame. *)
  Lemma hsty1_frame o S Ξ Ξ2 : o ∉ dom Ξ2 → hsty1 o S (Ξ ∪ Ξ2) = hsty1 o S Ξ ∪ Ξ2.
  Proof.
    intros Ho. apply not_elem_of_dom in Ho. apply map_eq. intros k. unfold hsty1.
    destruct (decide (k = o)) as [->|Nk].
    - rewrite lookup_alter_eq, !lookup_union, lookup_alter_eq, Ho. by destruct (Ξ !! o).
    - by rewrite lookup_alter_ne, !lookup_union, lookup_alter_ne by (by apply not_eq_sym).
  Qed.

  (** Filters on the key, the other side a frame. *)
  Lemma filter_ech_frame c Ξ Ξ2 : (∀ o, o ∈ dom Ξ2 → ech o ≠ c) →
    filter (λ oe : cend * hentry, ech oe.1 ≠ c) (Ξ ∪ Ξ2) = filter (λ oe : cend * hentry, ech oe.1 ≠ c) Ξ ∪ Ξ2.
  Proof.
    intros H2. apply map_eq. intros o. rewrite lookup_union, !map_lookup_filter, lookup_union.
    destruct (Ξ !! o) as [he|] eqn:E, (Ξ2 !! o) as [he2|] eqn:E2; simpl; try done;
      first [assert (ech o ≠ c) by (apply H2; by eapply elem_of_dom_2)|idtac];
      destruct (decide (ech o ≠ c)); rewrite ?option_guard_True, ?option_guard_False by done; done.
  Qed.

  Lemma filter_rel_frame (R : gset chan) Ξ Ξ2 : (∀ o, o ∈ dom Ξ2 → ech o ∉ R) →
    filter (λ oe : cend * hentry, ech oe.1 ∉ R) (Ξ ∪ Ξ2) = filter (λ oe : cend * hentry, ech oe.1 ∉ R) Ξ ∪ Ξ2.
  Proof.
    intros H2. apply map_eq. intros o. rewrite lookup_union, !map_lookup_filter, lookup_union.
    destruct (Ξ !! o) as [he|] eqn:E, (Ξ2 !! o) as [he2|] eqn:E2; simpl; try done;
      first [assert (ech o ∉ R) by (apply H2; by eapply elem_of_dom_2)|idtac];
      destruct (decide (ech o ∉ R)); rewrite ?option_guard_True, ?option_guard_False by done; done.
  Qed.

  Lemma hopen_frame C1 C Mw Xa Xb Ξ2 : C1 ⊆ C → (∀ o, o ∈ dom Ξ2 → ech o ∉ C1) →
    hopen C1 Mw Xa Xb → hopen C Mw (Xa ∪ Ξ2) (Xb ∪ Ξ2).
  Proof.
    intros HC H2 [H1 H1']. split.
    - intros o he E. apply lookup_union_Some_raw in E as [E|[E0 E]].
      + destruct (H1 o he E) as (S & E' & HS). exists S. split; [by apply lookup_union_Some_l|].
        destruct HS as [(A & B & Cc)|HS]; [left; split_and!; [set_solver|done|done]|by right].
      + exists he.2.1.1. split; [|by right]. apply lookup_union_Some_raw. right. split.
        * destruct (Xb !! o) as [he'|] eqn:F; [|done]. exfalso. destruct (H1' o he' F E0) as [A _].
          apply (H2 o); [by eapply elem_of_dom_2|done].
        * by destruct he as [? [[? ?] ?]].
    - intros o he' E Hn. apply lookup_union_None in Hn as [Hn1 Hn2].
      apply lookup_union_Some_raw in E as [E|[_ E]]; [|by rewrite E in Hn2].
      destruct (H1' o he' E Hn1) as (A & B & Cc). split_and!; [set_solver|done..].
  Qed.

  Lemma hlink_o2 C i o1 o2 Ξ Ξ' : hlink C i o1 o2 Ξ Ξ' → o2 ∈ dom Ξ ∨ ech o2 ∈ C.
  Proof.
    intros [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _)|(_ & _ & H)]; [left; by eapply elem_of_dom_2|].
    destruct (decide (ech o2 ∈ C)) as [?|Hc]; [by right|left].
    destruct (H Hc) as (t & j & S2 & x & fm & _ & _ & E2 & _). by eapply elem_of_dom_2.
  Qed.

  Lemma filter_frame_P (P : cend * hentry → Prop) `{∀ x, Decision (P x)} Ξ Ξ2 : dom Ξ ## dom Ξ2 →
    (∀ o he, Ξ2 !! o = Some he → P (o, he)) →
    filter P (Ξ ∪ Ξ2) = filter P Ξ ∪ Ξ2.
  Proof.
    intros Hd H2. apply map_eq. intros o. apply option_eq. intros he.
    rewrite map_lookup_filter_Some, !lookup_union_Some_raw, map_lookup_filter_Some, map_lookup_filter_None.
    split.
    - intros [[E|[En E]] Hp]; [left; by split|]. right. split; [by left|done].
    - intros [[E Hp]|[_ E]]; [split; [by left|done]|]. split; [|by apply H2].
      right. split; [|done]. apply not_elem_of_dom. intros A. apply (Hd o A). by eapply elem_of_dom_2.
  Qed.

  Lemma hlink_frame C1 C i o1 o2 Ξ Ξ' Ξ2 : C1 ⊆ C → hlink C1 i o1 o2 Ξ Ξ' → dom Ξ ## dom Ξ2 →
    (∀ o, o ∈ dom Ξ2 → ech o ∉ C1) → ech o1 ∈ C1 → (ech o2 ∈ C ↔ ech o2 ∈ C1) →
    hlink C i o1 o2 (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros HC Hl Hdj H2 Ho1 Ho2.
    assert (∀ o, o ∈ dom Ξ → o ∉ dom Ξ2) as D by (intros o A B; by apply (Hdj o)).
    assert (o1 ∉ dom Ξ2) as N1 by (intros A; by apply (H2 o1 A)).
    assert (edual o1 ∉ dom Ξ2) as N1' by (intros A; apply (H2 _ A); by rewrite ech_edual).
    destruct Hl as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & H1 & H1' & ->)|(Hn & Hl1 & Hl2)].
    - left. assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2 as _ E; by apply (pt_dual_ne x)).
      exists S1, S2, x, a1, m1, a2, m2, S'. split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|done|done| | |].
      + intros A. apply H1. by rewrite <-Ho2.
      + intros A. apply H1'. by rewrite <-Ho2.
      + rewrite hsty1_frame by done. symmetry. apply kmapr_csub_frame; [done|done| |done].
        apply D. by eapply elem_of_dom_2.
    - right. split_and!.
      + rewrite !dom_union_L. destruct Hn as [Hn|Hn]; [left; set_solver|].
        destruct (decide (ech o2 ∈ C1)) as [Hc|Hc].
        * right. apply not_elem_of_union. split; [done|]. intros A. by apply (H2 o2 A).
        * exfalso. destruct (Hl2 Hc) as (t & j & S2 & x & fm & S' & fm' & E & _). apply Hn. by eapply elem_of_dom_2.
      + intros Hc. apply Ho2 in Hc. rewrite (Hl1 Hc). symmetry. apply filter_frame_P; [done|].
        intros o he E. simpl. pose proof (H2 o (elem_of_dom_2 _ _ _ E)) as A. split; intros B; apply A; by rewrite B.
      + intros Hc. assert (ech o2 ∉ C1) as Hc' by (by rewrite <-Ho2).
        destruct (Hl2 Hc') as (t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->).
        exists t, j, S2, x, fm, S', fm'. split_and!; [by apply lookup_union_Some_l|done|done|by rewrite insert_union_l].
  Qed.

  (** The frame rule of the event's own update, over a larger set of
      restricted channels. *)
  Lemma hsnd_frame C1 C Mw i o Ξ Ξ' Ξ2 : C1 ⊆ C → hsnd C1 Mw i o Ξ Ξ' → dom Ξ ## dom Ξ2 →
    (∀ o' he, Ξ2 !! o' = Some he → he.1 ≠ i) → (∀ o', o' ∈ dom Ξ2 → ech o' ∉ C1) →
    hsnd C Mw i o (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros HC Hnx Hdj H2 H2C.
    assert (∀ o', o' ∈ dom Ξ → o' ∉ dom Ξ2) as D by (intros o' A B; by apply (Hdj o')).
    assert (∀ i' o', holds Ξ i' o' → o' ∉ dom Ξ2) as Dh by (intros i' o' A; by apply D, (holds_dom Ξ i' o')).
    destruct Hnx as (S0 & x & a & m & ξ & U & S & Ξa & Ξb & E1 & U1 & Hw & L1 & R1 & ->).
    exists S0, x, a, m, ξ, U, S, (Ξa ∪ Ξ2), (Ξb ∪ Ξ2).
    split_and!; [by apply lookup_union_Some_l|done| |by apply hlow_frame| |].
    - intros e He. destruct (Hw e He) as [A|[A B]]; [left; by apply holds_frame|right].
      split; [|set_solver]. rewrite dom_union_L. apply not_elem_of_union. split; [done|]. intros Z. by apply (H2C e Z).
    - apply (hopen_frame C1); [done|done|done].
    - rewrite filter_frame, insert_union_l; [done|]. intros o' Ho' Hw'.
      destruct (Hw o' Hw') as [A|[_ A]]; [by apply (Dh i o' A)|by apply (H2C o' Ho')].
  Qed.

  Lemma hstep_frame C1 C ev Ξ Ξ' Ξ2 : C1 ⊆ C → hstep C1 ev Ξ Ξ' → dom Ξ ## dom Ξ2 →
    (∀ o he, Ξ2 !! o = Some he → he.1 ∉ ev_parts ev) →
    (∀ o, o ∈ dom Ξ2 → ech o ∉ cpost C1 ev ∪ C1) →
    (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o1 ∈ C1 ∧ (ech o2 ∈ C ↔ ech o2 ∈ C1)) →
    (∀ i o π, ev = EvSolo i (LDiscard o) π → (ech o ∈ C ↔ ech o ∈ C1) ∧ o ∉ dom Ξ2) →
    hstep C ev (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros HC Hnx Hdj Hp Hch Hlk Hdc.
    assert (∀ o, o ∈ dom Ξ → o ∉ dom Ξ2) as D by (intros o A B; by apply (Hdj o)).
    assert (∀ i o, holds Ξ i o → o ∉ dom Ξ2) as Dh by (intros i o A; by apply D, (holds_dom Ξ i o)).
    assert (∀ o, o ∈ dom Ξ2 → ech o ∉ C1) as H2C by (intros o Ho A; apply (Hch o Ho); set_solver).
    assert (∀ i, i ∈ ev_parts ev → ∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as Hpi.
    { intros i Hi o he E Eh. apply (Hp o he E). by rewrite Eh. }
    assert (∀ i (Mw : gset cend), (∀ e, e ∈ Mw → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C1)) →
      ∀ e, e ∈ Mw → holds (Ξ ∪ Ξ2) i e ∨ (e ∉ dom (Ξ ∪ Ξ2) ∧ ech e ∈ C)) as Hpay.
    { intros i Mw Hw e He. destruct (Hw e He) as [A|[A B]]; [left; by apply holds_frame|right].
      split; [|set_solver]. rewrite dom_union_L. apply not_elem_of_union. split; [done|]. intros Z. by apply (H2C e Z). }
    destruct ev as [i α π|i j σ|i σ]; simpl in Hnx, Hpi.
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2 by (apply Hpi; set_solver).
      destruct α as [| |c|v|σ|od]; simpl in Hnx |- *.
      + destruct π; subst; done.
      + destruct π; by apply hlow_frame.
      + destruct π; (destruct Hnx as (π' & m1 & m2 & ->); exists π', m1, m2;
          by rewrite !insert_union_l).
      + destruct π as [|j|o1 o2]; try (subst; done). destruct Hnx as (A & HA & ->). exists A. split.
        * intros e He. by apply holds_frame, HA.
        * rewrite hown_frame; [done|]. intros o Ho HoA. by apply (Dh i o (HA o HoA)).
      + destruct σ as [o w|o w|o|o b|o b|os]; try (destruct π; subst; done).
        destruct π as [| |o1 o2]; try (subst; done). destruct (Hlk i os o1 o2 eq_refl) as [Ho1 Ho2].
        apply (hlink_frame C1); done.
      + destruct (Hdc i od π eq_refl) as [HCC Hn2].
        destruct Hnx as (Ξo & D1 & D2 & D3 & ->). exists Ξo. split_and!; [done|by rewrite HCC|done|].
        destruct (decide (ech od ∈ C1)) as [Hin|Hin]; destruct (decide (ech od ∈ C)) as [Hin'|Hin']; try tauto.
        * assert (edual od ∉ dom Ξ2) as Hn2'.
          { intros A. apply (H2C _ A). by rewrite ech_edual. }
          rewrite !delete_frame; [|done|done]. by rewrite map_union_assoc.
        * rewrite (D2 Hin), !(left_id_L ∅ (∪)). symmetry. by apply delete_frame.
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2i by (apply Hpi; set_solver).
      assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ j) as H2j by (apply Hpi; set_solver).
      destruct σ as [o w|o|o b| | |]; try done.
      + destruct Hnx as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
          E1 & E2 & Hw & La & Lb & Mc & Ξn & Hn & ->).
        exists Mw, S0, x, a, m, S0', x', a', m', (Ξa ∪ Ξ2), (Ξb ∪ Ξ2), (Ξc ∪ Ξ2).
        split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|by apply (Hpay i Mw)| | | |].
        * by apply hlow_frame.
        * by apply hlow_frame.
        * by apply hmove_frame.
        * exists Ξn. split.
          -- intros k Hk. destruct (Hn k Hk) as (A & B & Cc). split_and!; [by apply HC|done|].
             rewrite dom_union_L. apply not_elem_of_union. split; [done|]. intros Z. by apply (H2C k Z).
          -- assert (Ξc ∪ Ξ2 ∪ Ξn = Ξc ∪ Ξn ∪ Ξ2) as ->; [|by rewrite !insert_union_l].
             rewrite <-!map_union_assoc, (map_union_comm Ξ2 Ξn); [done|].
             apply map_disjoint_dom. intros k Z1 Z2. destruct (Hn k Z2) as [A _]. by apply (H2C k Z1).
      + destruct Hnx as (Ξa & Ξb & Ho & Ho' & La & Lb & ->). exists (Ξa ∪ Ξ2), (Ξb ∪ Ξ2).
        split_and!; [by apply holds_frame|by apply holds_frame|by apply hlow_frame|by apply hlow_frame|].
        rewrite !delete_frame; [done|first [by apply (Dh j)|by apply (Dh i)]..].
      + destruct Hnx as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & La & Lb & ->).
        exists S0, x, a, m, S0', x', a', m', (Ξa ∪ Ξ2), (Ξb ∪ Ξ2).
        split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|by apply hlow_frame|by apply hlow_frame|].
        by rewrite !insert_union_l.
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2 by (apply Hpi; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; try done.
      + destruct Hnx as (Mw & HM). exists Mw. by apply (hsnd_frame C1).
      + destruct Hnx as (Ξa & Ho & L1 & ->). exists (Ξa ∪ Ξ2). split_and!; [by apply holds_frame|by apply hlow_frame|].
        rewrite delete_frame; [done|by apply (Dh i)].
      + destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξa & E1 & U1 & L1 & ->).
        exists S0, x, a, m, S1, S2, (Ξa ∪ Ξ2). split_and!; [by apply lookup_union_Some_l|done|by apply hlow_frame|].
        by rewrite insert_union_l.
      + destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξa & E1 & U1 & L1 & ->).
        exists S0, x, a, m, S1, S2, (Ξa ∪ Ξ2). split_and!; [by apply lookup_union_Some_l|done|by apply hlow_frame|].
        by rewrite insert_union_l.
      + destruct Hnx as (o1 & o2 & -> & Ne & Hl & ->). exists o1, o2. split_and!; [done|done| |].
        * destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hl). exists S1, S2, x, a1, m1, a2, m2.
          split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|apply Hl..].
        * destruct (hlinkok_dom _ _ _ _ Hl) as [Ho1 Ho2].
          rewrite !delete_frame; [done|first [by apply D, Ho1|by apply D, Ho2]..].
  Qed.

  Lemma hghost_frame K Y Y' Ξ2 : hghost K Y Y' → (∀ o, o ∈ dom Ξ2 → ech o ∉ K) → hghost K (Y ∪ Ξ2) (Y' ∪ Ξ2).
  Proof.
    intros (R & HR & ->) H. exists R. split; [done|]. symmetry. apply filter_rel_frame. intros o Ho A. apply (H o Ho), HR, A.
  Qed.

  Lemma cghost_mono C1 C ev : C1 ⊆ C → cghost C1 ev ⊆ cghost C ev.
  Proof. intros HC. unfold cghost, cpost. repeat case_match; set_solver. Qed.

  Lemma hsnd_hnext C Mw i o w Ξ Ξ' : hsnd C Mw i o Ξ Ξ' → hnext C (EvOffer i (SSend o w)) Ξ Ξ'.
  Proof. intros H. exists Ξ'. split; [by exists Mw|simpl; apply hghost_refl]. Qed.

  (** The frame rule of the update. *)
  Lemma hnext_frame C1 C ev Ξ Ξ' Ξ2 : C1 ⊆ C → hnext C1 ev Ξ Ξ' → dom Ξ ## dom Ξ2 →
    (∀ o he, Ξ2 !! o = Some he → he.1 ∉ ev_parts ev) →
    (∀ o, o ∈ dom Ξ2 → ech o ∉ cpost C1 ev ∪ C1) →
    (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o1 ∈ C1 ∧ (ech o2 ∈ C ↔ ech o2 ∈ C1)) →
    (∀ i o π, ev = EvSolo i (LDiscard o) π → (ech o ∈ C ↔ ech o ∈ C1) ∧ o ∉ dom Ξ2) →
    hnext C ev (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros HC (Ξ0 & Hs & Hg) Hdj Hp Hch Hlk Hdc. exists (Ξ0 ∪ Ξ2). split; [by apply (hstep_frame C1)|].
    apply (hghost_mono (cghost C1 ev)); [by apply cghost_mono|]. apply hghost_frame; [done|].
    intros o Ho A. apply (Hch o Ho). apply elem_of_union_l. by apply cghost_sub.
  Qed.
End frame.

(** ** The interface after a τ step at mode [Some N] (design fix X4)

    At mode [Some N] Q-Tau fixes the held ends by [hnext] alone. With
    P-Held the interface is kept up to ≈: every update acts on restricted
    channels, except a link of a restricted end with an interface end,
    which hands the interface end the entry of the dual of the restricted
    end, ≈ to the old one. *)

Lemma senv_eqv_of_lookup (Θ Θ' : senv) : (∀ o, Θ !! o = Θ' !! o ∨ ∃ S S' x, Θ !! o = Some (S, x) ∧ Θ' !! o = Some (S', x) ∧ seqv S S') →
  senv_eqv Θ Θ'.
Proof.
  intros H o. destruct (H o) as [->|(S & S' & x & -> & -> & Hs)].
  - destruct (Θ' !! o) as [[S x]|]; constructor. split; [done|apply sequiv_refl].
  - constructor. by split.
Qed.

Lemma hk_both T (q : config) Ξ o : hok T q Ξ → o ∈ dom Ξ → edual o ∈ dom Ξ → ech o ∈ q.1.
Proof.
  intros Hk Ho Ho'. destruct (decide (ech o ∈ q.1)) as [|Nc]; [done|]. exfalso.
  apply (hk_ifc Hk o); rewrite dom_mproj; apply dom_hifc; split; rewrite ?ech_edual; done.
Qed.

(** The interface after a link that releases a restricted channel. *)
Lemma ifc_filter_ech C c c1 (Ξ : held) : c ∈ C → c1 ∈ C → (c1 ≠ c → ∀ k, ech k = c1 → k ∉ dom Ξ) →
  mproj (hifc (C ∖ {[c1]}) (filter (λ oe : cend * hentry, ech oe.1 ≠ c) Ξ)) = mproj (hifc C Ξ).
Proof.
  intros Hc Hc1 H. apply mproj_hifc_eq. intros k. rewrite !lookup_hfst, map_lookup_filter.
  destruct (decide (ech k ∈ C ∖ {[c1]})) as [A|A]; [rewrite decide_True by set_solver; done|].
  destruct (decide (ech k ∈ C)) as [B|B].
  - destruct (decide (ech k = c1)) as [Ek|Nk]; [|exfalso; apply A; clear -B Nk; set_solver]. destruct (Ξ !! k) as [he|] eqn:E; simpl; [|done].
    destruct (decide (c1 = c)) as [->|Nc].
    + rewrite option_guard_False; [done|]. simpl. tauto.
    + exfalso. apply (H Nc k Ek). by eapply elem_of_dom_2.
  - destruct (Ξ !! k) as [he|] eqn:E; simpl; [|done]. rewrite option_guard_True; [done|]. simpl. intros E0. apply B. by rewrite E0.
Qed.

Lemma tau_iface T (q : config) Ξ ev q' Ξ' : hok T q Ξ → istep q ev q' → ev_tau ev → ¬ ev_dis ev → hnext q.1 ev Ξ Ξ' →
  q'.1 ## chans_of (mproj (hifc q.1 Ξ)) → senv_eqv (mproj (hifc q'.1 Ξ')) (mproj (hifc q.1 Ξ)).
Proof.
  intros Hk Hst Hτ Hnd (Ξ0 & Hnx & Hgh) Hg.
  assert (hifc q'.1 Ξ' = hifc q'.1 Ξ0) as ->.
  { apply (hifc_hghost q'.1 (cghost q.1 ev)); [|done]. rewrite <-(istep_cpost_f _ _ _ Hst). apply cghost_sub. }
  clear Hgh. inversion Hst; subst; simpl in Hnx, Hτ |- *; try done.
  - (* β, force *)
    destruct H1 as [-> | ->]; simpl in Hnx; [subst; apply senv_eqv_refl|].
    rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hlow _ _ _ _ Hnx)). apply senv_eqv_refl.
  - (* new *)
    destruct Hnx as (π & m1 & m2 & ->). apply senv_eqv_of_lookup. intros k. left.
    rewrite !lookup_mproj_hifc, !lookup_hfst. destruct (decide (ech k ∈ C ∪ {[c]})) as [Hc|Hc].
    + destruct (decide (ech k ∈ C)) as [|Nc]; [done|]. assert (ech k = c) as Ek by set_solver.
      destruct (Ξ !! k) eqn:E; [|done]. exfalso. apply (Hg c); [set_solver|].
      rewrite <-Ek. apply elem_of_chans_of. rewrite dom_mproj. apply dom_hifc. split; [done|by eapply elem_of_dom_2].
    + rewrite decide_False by set_solver. rewrite !lookup_insert_ne; [done|..]; intros <-; apply Hc; simpl; set_solver.
  - (* spawn *)
    destruct Hnx as (A & _ & ->). rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hown _ _ _)). apply senv_eqv_refl.
  - (* message *)
    destruct Hnx as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & Hw' & La & Lb & Mc & Ξn & Hn & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    rewrite !mproj_hifc_ins_restr by (rewrite ?ech_edual; done).
    assert (mproj (hifc C (Ξc ∪ Ξn)) = mproj (hifc C Ξc)) as ->.
    { apply mproj_hifc_eq. intros k. destruct (decide (ech k ∈ C)) as [|Nk]; [done|].
      rewrite !lookup_hfst, lookup_union_l; [done|]. apply not_elem_of_dom. intros Z. by destruct (Hn k Z) as [? _]. }
    rewrite (mproj_hifc_hfst_eq _ Ξc Ξ); [apply senv_eqv_refl|].
    assert (∀ e, e ∈ Mw → e ∈ dom Ξb → holds Ξb i e) as Hwb.
    { intros e0 He Hd. rewrite (hlow_dom _ _ _ _ Lb), (hlow_dom _ _ _ _ La) in Hd.
      destruct (Hw' e0 He) as [A|[A _]]; [|done]. apply (hlow_holds _ _ _ _ _ _ Lb), (hlow_holds _ _ _ _ _ _ La), A. }
    by rewrite (hfst_hmove' _ _ _ _ _ Hwb Mc), (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La).
  - (* close *)
    destruct Hnx as (Ξa & Ξb & Ho1 & Ho2 & La & Lb & ->).
    assert (ech o ∈ C) as Hoc.
    { destruct Ho1 as [? Ho1], Ho2 as [? Ho2]. apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2. }
    apply senv_eqv_of_lookup. intros k. left.
    rewrite !lookup_mproj_hifc, !lookup_hfst. destruct (decide (ech k ∈ C ∖ {[ech o]})) as [Hc|Hc].
    + rewrite decide_True by set_solver. done.
    + destruct (decide (ech k = ech o)) as [Ek|Nk].
      * rewrite decide_True by (rewrite Ek; done). symmetry in Ek. apply ech_eq in Ek as [-> | ->].
        -- by rewrite lookup_delete_eq.
        -- rewrite lookup_delete_ne by (intros E; by apply (edual_ne o)). by rewrite lookup_delete_eq.
      * rewrite decide_False by set_solver. rewrite !lookup_delete_ne by (intros <-; apply Nk; by rewrite ?ech_edual).
        rewrite <-!lookup_hfst, (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La). done.
  - (* choice *)
    destruct Hnx as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & La & Lb & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    rewrite !mproj_hifc_ins_restr by (rewrite ?ech_edual; done).
    rewrite (mproj_hifc_hfst_eq _ Ξb Ξ); [apply senv_eqv_refl|].
    by rewrite (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La).
  - (* link *)
    assert (ech o1 ∈ C) as Hc1 by (match goal with H : ech o1 ∈ C |- _ => exact H end).
    assert (∀ k, ech k = ech o1 → o1 ∉ dom Ξ → k ∉ dom Ξ) as Hgone.
    { intros k Ek No1 Hk0. symmetry in Ek. apply ech_eq in Ek as [<- | ->]; [done|].
      apply No1. rewrite <-(edual_edual o1). apply (hk_restr Hk); [by rewrite ech_edual|done]. }
    apply (hlink_iff4 C i o1 o2 Ξ _ Hc1 (hk_restr Hk)) in Hnx.
    destruct Hnx as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _ & _ & Hs & _ & ->)
           |[(No1 & Hc2 & ->)|[(No1 & Hc2 & t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->)|(Yo1 & Hc2 & No2 & ->)]]].
    + assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2; intros; apply (pt_dual_ne x); congruence).
      exact (link_ifc_eqv T C M Ξ i o1 o2 S1 S2 x a1 m1 a2 m2 S' Hk Hc1 E1 E2 Hs Ne).
    + rewrite (ifc_filter_ech C (ech o2) (ech o1) Ξ Hc2 Hc1); [apply senv_eqv_refl|].
      intros _ k Ek. by apply Hgone.
    + apply senv_eqv_of_lookup. intros k. rewrite !lookup_mproj_hifc, !lookup_hfst.
      assert (ech o2 ≠ ech o1) as N21 by (intros E; by rewrite E in Hc2).
      destruct (decide (k = o2)) as [->|Nk].
      * rewrite lookup_insert_eq, E2. rewrite !decide_False by set_solver. right.
        exists S', S2, x. split_and!; [done|done|]. exact (sequiv_sym _ _ (ssub_df _ _ Hs)).
      * left. rewrite lookup_insert_ne by done. destruct (decide (ech k = ech o1)) as [Ek|Nk1].
        -- rewrite (decide_True (P := ech k ∈ C)) by (by rewrite Ek).
           rewrite (not_elem_of_dom_1 Ξ k (Hgone k Ek No1)). by case_decide.
        -- by rewrite (decide_ext (ech k ∈ C ∖ {[ech o1]}) (ech k ∈ C)) by set_solver.
    + rewrite (ifc_filter_ech C (ech o1) (ech o1) Ξ Hc1 Hc1); [apply senv_eqv_refl|done].
Qed.

(** ** The entries of the cut after a τ step of one side

    A τ step keeps the protocol, point and tickets of every entry on a
    channel of K, the cut, unless it is a link that hands a cut end the
    entry of the dual of a restricted end ([tau_shD]). *)

Lemma hcut_shD K Ξ1 Ξ1' Ξ2 : hshD id K Ξ1 Ξ1' → hcut K Ξ1 Ξ2 → hcut K Ξ1' Ξ2.
Proof.
  intros Hs H o he he' Ho E1 E2. destruct (Hs o he E1 Ho) as (he0 & E0 & Q1 & Q2).
  apply (mpairi_shape he0.2 he'.2); [done|done|by rewrite Q2|done|exact (H o he0 he' Ho E0 E2)].
Qed.

Lemma istep_new_chan (q q' : config) i c π : istep q (EvSolo i (LNew c) π) q' → c ∈ q'.1.
Proof.
  intros Hst. inversion Hst; subst; [|simpl; set_solver].
  match goal with H : beta_lbl _ |- _ => destruct H as [Hb|Hb]; discriminate Hb end.
Qed.

Lemma tau_shD T (q : config) Ξ ev q' Ξ' (K : gset chan) : hok T q Ξ → istep q ev q' → ev_tau ev → hnext q.1 ev Ξ Ξ' →
  K ## q.1 → K ## q'.1 →
  (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o2 ∉ K) → hshD id K Ξ Ξ'.
Proof.
  intros Hk Hst Hτ (Ξ0 & Hnx & Hgh) HK HK' Hlk.
  apply (hshD_hghost id K (cghost q.1 ev) Ξ Ξ0 Ξ'); [|clear Hgh|exact Hgh].
  { intros o Ho A. unfold id in A. apply (HK' (ech o)); [done|]. rewrite <-(istep_cpost_f _ _ _ Hst). by apply cghost_sub. }
  inversion Hst; subst; simpl in Hnx, HK', Hτ |- *; try done.
  - destruct H1 as [-> | ->]; simpl in Hnx; [subst; apply hshD_refl|exact (hshD_hlow _ _ _ _ _ _ Hnx)].
  - destruct Hnx as (π & m1 & m2 & ->). apply hshD_insert; [simpl; set_solver|].
    apply hshD_insert; [simpl; set_solver|apply hshD_refl].
  - destruct Hnx as (A & _ & ->). apply hshD_hown.
  - destruct Hnx as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & Hw' & La & Lb & Mc & Ξn & Hn & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    assert (∀ e, e ∈ Mw → e ∈ dom Ξb → holds Ξb i e) as Hwb.
    { intros e0 He Hd. rewrite (hlow_dom _ _ _ _ Lb), (hlow_dom _ _ _ _ La) in Hd.
      destruct (Hw' e0 He) as [A|[A _]]; [|done]. apply (hlow_holds _ _ _ _ _ _ Lb), (hlow_holds _ _ _ _ _ _ La), A. }
    apply hshD_insert; [simpl; clear Hn; set_solver|]. apply hshD_insert; [simpl; rewrite ech_edual; clear Hn; set_solver|].
    assert (hshD id K Ξ Ξc) as H3x.
    { eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|]. eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ Lb)|].
      exact (hshD_hmove _ _ _ _ _ _ _ Hwb Mc). }
    intros k he' E Hk'. apply lookup_union_Some_raw in E as [E|[_ E]]; [exact (H3x k he' E Hk')|].
    exfalso. destruct (Hn k (elem_of_dom_2 _ _ _ E)) as [A _]. unfold id in Hk'. by apply (HK (ech k)).
  - destruct Hnx as (Ξa & Ξb & Ho1 & Ho2 & La & Lb & ->). apply hshD_delete, hshD_delete.
    eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)].
  - destruct Hnx as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & La & Lb & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    apply hshD_insert; [simpl; set_solver|]. apply hshD_insert; [simpl; rewrite ech_edual; set_solver|].
    eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)].
  - assert (ech o2 ∉ K) as N2 by (exact (Hlk i _ o1 o2 eq_refl)).
    assert (ech o1 ∈ C) as Hc1 by (match goal with H : ech o1 ∈ C |- _ => exact H end).
    apply (hlink_iff4 C i o1 o2 Ξ _ Hc1 (hk_restr Hk)) in Hnx.
    destruct Hnx as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & _ & _ & _ & _ & ->)
           |[(No1 & Hc2 & ->)|[(No1 & Hc2 & t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->)|(Yo1 & Hc2 & No2 & ->)]]].
    + assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2; intros; apply (pt_dual_ne x); congruence).
      intros k he' E Hk'. simpl in Hk'.
      rewrite lookup_kmapr_csub in E by (rewrite ?dom_delete_L; first [done|set_solver]).
      destruct (decide (k = o2)) as [->|Nk2]; [done|].
      destruct (decide (k = edual o1)) as [->|Nk1]; [done|].
      rewrite !lookup_delete_ne in E by (intros Eq; subst; first [done|set_solver]).
      rewrite lookup_hsty1_ne in E by done.
      exists he'. by split_and!.
    + apply hshD_sub, map_filter_subseteq.
    + apply hshD_insert; [done|apply hshD_refl].
    + apply hshD_sub, map_filter_subseteq.
  - destruct Hnx as (Ξo & D1 & D2 & D3 & ->). intros k he' E Hkk. unfold id in Hkk.
    apply lookup_union_Some_raw in E as [E|[_ E]].
    + exfalso. pose proof (elem_of_dom_2 _ _ _ E) as Ek. apply D1, elem_of_singleton in Ek as ->.
      destruct (decide (ech o ∈ C)) as [Hc|Hc]; [rewrite ech_edual in Hkk; by apply (HK (ech o))|].
      rewrite (D2 Hc), lookup_empty in E. discriminate.
    + exists he'. split_and!; [|done|done]. apply lookup_delete_Some in E as [_ E].
      case_decide; [apply lookup_delete_Some in E as [_ E]|]; done.
Qed.

(** The tickets of the two ends left by a link: the arithmetic of
    [mpair_link] without protocols. *)
Lemma tsum_link a1 m1 m1' a2 m2 m2' : tpair m1 m1' → tpair m2 m2' →
  tlink a1 m2 → tlink a2 m1 → tcap a1 m1 → tcap a2 m2 → tpair m1' m2'.
Proof. intros T1 T2 L1 L2 W1 W2. exact (tlink_tpair a1 a2 m1 m2 m1' m2' L1 L2 W1 W2 T1 T2). Qed.

Lemma mpairi_idle_l en en' : mpairi en en' → idle en.1.1 → idle en'.1.1.
Proof. intros [Hp|[_ I]] Hi; [by apply (mpair_idle _ _ Hp)|done]. Qed.

(** A link of a restricted end o1 with a cut end o2: if both are held,
    o2 takes the entry of o1‾ at a protocol above the one of o2, which
    makes a pair with o2‾ on the other side; if o1 is released, o2 is
    idle and acquired again, idle, as o2‾. *)
Lemma hcut_link K C1 i o1 o2 (Ξ1 Ξ1' Ξ2 : held) :
  hlink C1 i o1 o2 Ξ1 Ξ1' → ech o1 ∈ C1 → ech o2 ∈ K → K ## C1 →
  (∀ he he', Ξ1 !! o1 = Some he → Ξ1 !! edual o1 = Some he' → tpair he.2.2.2 he'.2.2.2) →
  (∀ o he, Ξ1 !! o = Some he → tcap he.2.2.1 he.2.2.2) →
  hcut K Ξ1 Ξ2 → hcut K Ξ1' Ξ2.
Proof.
  intros Hl Hc1 Hc2 HK Ht1 Hcap Hc o he he' Ho F1 F2.
  assert (ech o ≠ ech o1) as No1 by (intros E; rewrite E in Ho; set_solver).
  assert (o ≠ o1) as Neo1 by (intros ->; done).
  assert (o ≠ edual o1) as Neo1' by (intros ->; rewrite ech_edual in No1; done).
  assert (ech o2 ∉ C1) as Hc2n by (clear -Hc2 HK; set_solver).
  destruct Hl as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & Hs & _ & ->)|(_ & _ & Hl)];
    [|destruct (Hl Hc2n) as (t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->)].
  - assert (ech o2 ∉ C1) as Nc2 by (clear -Hc2 HK; set_solver). specialize (Hs Nc2).
    assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2; intros; apply (pt_dual_ne x); congruence).
    rewrite lookup_kmapr_csub in F1 by (rewrite ?dom_delete_L; first [done|set_solver]).
    destruct (decide (o = o2)) as [->|Nk2].
    + assert (o1 ≠ edual o1) as A1 by (intros Eq; by apply (edual_ne o1)).
      assert (o2 ≠ edual o1) as A2 by (intros Eq; apply No1; by rewrite Eq, ech_edual).
      rewrite !lookup_delete_ne in F1 by done.
      unfold hsty1 in F1. rewrite lookup_alter_eq in F1.
      destruct (Ξ1 !! edual o1) as [[t1 [[S1' x1'] [a1' m1']]]|] eqn:E1'; [|done]. simpl in F1. injection F1 as <-.
      pose proof (Hc o2 _ he' Ho E2 F2) as P. simpl.
      destruct (decide (idle S2)) as [Hi|Hi].
      * right. split; [simpl; by apply (idle_ssub _ _ Hs)|exact (mpairi_idle_l _ _ P Hi)].
      * left. destruct (mpairi_live _ _ P Hi) as [T2 P2]. simpl in T2, P2. split; simpl.
        -- apply (tsum_link a1 m1 m1' a2 m2 he'.2.2.2); [exact (Ht1 _ _ E1 eq_refl)|done|done|done| |].
           ++ exact (Hcap o1 _ E1).
           ++ exact (Hcap o2 _ E2).
        -- eapply ssub_trans; [apply ssub_dual, Hs|exact P2].
    + rewrite decide_False in F1 by done.
      rewrite !lookup_delete_ne in F1 by (intros Eq; subst; done).
      rewrite lookup_hsty1_ne in F1 by done. exact (Hc o he he' Ho F1 F2).
  - apply lookup_insert_Some in F1 as [[<- <-]|[Nk F1]]; [|exact (Hc o he he' Ho F1 F2)].
    pose proof (Hc o2 _ he' Ho E2 F2) as P. right. split; [simpl; by apply (idle_ssub _ _ Hs)|exact (mpairi_idle_l _ _ P Hid)].
Qed.

(** ** A τ step of one side on the forgotten held ends

    The composite holds hforget K (Ξ1 ∪ Ξ2). A τ step of one side that
    acts on no cut channel commutes with forgetting K ([hnext_forget]).
    A link of a restricted end o1 with a cut end o2 is a link of the
    composite of two restricted ends ([hnext_forget_link]). *)

Definition ev_offK (K : gset chan) (ev : event) : Prop :=
  match ev with
  | EvSync _ _ (SSend o _) | EvSync _ _ (SClose o) | EvSync _ _ (SSel o _) => ech o ∉ K
  | EvSolo _ (LSess (SLink _)) (PickLink o1 o2) => ech o1 ∉ K ∧ ech o2 ∉ K
  | EvSolo _ (LDiscard o) _ => ech o ∉ K
  | _ => True
  end.

Lemma hghost_hforget K' K (Y Y' : held) : K' ## K → hghost K' Y Y' → hghost K' (hforget K Y) (hforget K Y').
Proof. intros HK. apply hforget_hrel. Qed.

Lemma hstep_forget C K ev (Ξ Ξ' : held) : K ## C → ev_offK K ev → (∀ i σ, ev ≠ EvOffer i σ) →
  hstep C ev Ξ Ξ' → hstep (C ∪ K) ev (hforget K Ξ) (hforget K Ξ').
Proof.
  intros HK Hoff Hno Hs.
  assert (∀ i o, ech o ∉ K → holds Ξ i o → holds (hforget K Ξ) i o) as Hh.
  { intros i o Ho [en E]. exists en. by rewrite hforget_lookup_ifc. }
  assert (∀ o he, ech o ∉ K → Ξ !! o = Some he → hforget K Ξ !! o = Some he) as Hl.
  { intros o he Ho E. by rewrite hforget_lookup_ifc. }
  destruct ev as [i α π|i j σ|i σ]; [| |by destruct (Hno i σ)]; simpl in Hs, Hoff |- *.
  - destruct α as [| |c|v|σ|od]; simpl in Hs |- *.
    + destruct π; by subst.
    + destruct π; by apply hlow_hforget.
    + destruct π; (destruct Hs as (π' & m1 & m2 & ->); exists π', m1, m2; by rewrite !hforget_insert_sres).
    + destruct π as [|j|o1 o2]; try (by subst). destruct Hs as (A & HA & ->).
      exists (A ∩ dom (hforget K Ξ)). split.
      * intros e (He & Hd)%elem_of_intersection. apply holds_hforget_r; [by apply HA|done].
      * by rewrite hown_inter, hforget_hown.
    + destruct σ as [o w|o w|o|o b|o b|os]; try (destruct π; by subst).
      destruct π as [| |o1 o2]; try (by subst). destruct Hoff as [N1 N2].
      assert (ech (edual o1) ∉ K) as N1' by (by rewrite ech_edual).
      destruct Hs as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & H1 & H1' & ->)|(Hn & Hs1 & Hs2)].
      * left. assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2; intros; apply (pt_dual_ne x); congruence).
        exists S1, S2, x, a1, m1, a2, m2, S'. split_and!; [by apply Hl|by apply Hl|done|done| | |].
        -- intros A. apply H1. set_solver.
        -- intros A. apply H1'. set_solver.
        -- rewrite <-(hforget_hsty1_out K Ξ (edual o1) S' N1'), <-!hforget_delete.
           apply (gren_hforget (csub o1 o2) K K); [apply kinj_csub; rewrite ?dom_delete_L; set_solver|].
           intros k Hk. rewrite !dom_delete_L in Hk.
           destruct (csub_cases o1 o2 k) as [[-> ->]|[[-> _]|(_ & _ & ->)]]; [rewrite ech_edual; tauto|set_solver|done].
      * right. split_and!.
        -- destruct Hn as [A|A]; [left|right]; intros B; apply A, (dom_hforget K Ξ), B.
        -- intros Hc2. assert (ech o2 ∈ C) as Hc2' by set_solver. rewrite (Hs1 Hc2').
           apply hforget_filter_key. intros; simpl; tauto.
        -- intros Hc2. assert (ech o2 ∉ C) as Hc2' by set_solver.
           destruct (Hs2 Hc2') as (t & j & S2 & x & fm & S' & fm' & E2 & Hid & Hs & ->).
           exists t, j, S2, x, fm, S', fm'. split_and!; [by apply Hl|done|done|by rewrite hforget_insert].
    + destruct Hs as (Ξo & D1 & D2 & D3 & ->). exists Ξo.
      assert (hforget K Ξo = Ξo) as EΞo.
      { apply map_eq. intros k. destruct (decide (ech k ∈ K)) as [Hk|Hk]; [|by apply hforget_lookup_ifc].
        assert (Ξo !! k = None) as Ek.
        { apply not_elem_of_dom. intros B. apply D1, elem_of_singleton in B as ->. rewrite ech_edual in Hk. done. }
        rewrite Ek. apply hforget_lookup_None. by left. }
      split_and!; [done|intros A; apply D2; set_solver|done|].
      destruct (decide (ech od ∈ C)) as [Hin|Hin]; destruct (decide (ech od ∈ C ∪ K)) as [Hin'|Hin']; try set_solver.
      * rewrite hforget_union_disj; [by rewrite EΞo, !hforget_delete|].
        apply map_disjoint_spec. intros k he he' A B. apply elem_of_dom_2, D1, elem_of_singleton in A as ->.
        rewrite lookup_delete_ne in B; [by rewrite lookup_delete_eq in B|]. apply not_eq_sym, edual_ne.
      * rewrite (D2 Hin), !(left_id_L ∅ (∪)). apply hforget_delete.
  - destruct σ as [o w|o|o b| | |]; try done.
    + destruct Hs as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & Hw & La & Lb & Mc & Ξn & Hn & ->).
      assert (Ξc ##ₘ Ξn) as Dcn.
      { apply map_disjoint_dom. intros k Z1 Z2. destruct (Hn k Z2) as (_ & _ & Z3). apply Z3.
        pose proof Mc as [Dc _]. by rewrite <-(hlow_dom _ _ _ _ La), <-(hlow_dom _ _ _ _ Lb), <-Dc. }
      exists Mw, S0, x, a, m, S0', x', a', m', (hforget K Ξa), (hforget K Ξb), (hforget K Ξc).
      split_and!; [by apply Hl|apply Hl; [by rewrite ech_edual|done]| |by apply hlow_hforget|by apply hlow_hforget| |].
      * intros e He. destruct (Hw e He) as [A|[A B]].
        -- destruct (decide (e ∈ dom (hforget K Ξ))) as [D|D]; [left; by apply holds_hforget_r|right].
           split; [done|]. destruct A as [en E]. apply not_elem_of_dom in D.
           apply hforget_lookup_None in D as [D|(he & E' & HKe & _)]; [by rewrite E in D|clear Hn; set_solver].
        -- right. split; [intros Z; apply A, (dom_hforget K Ξ), Z|clear Hn; set_solver].
      * apply hmove_hforget; [|done]. intros e He Hd. rewrite (hlow_dom _ _ _ _ Lb), (hlow_dom _ _ _ _ La) in Hd.
        destruct (Hw e He) as [A|[A _]]; [|done]. apply (hlow_holds _ _ _ _ _ _ Lb), (hlow_holds _ _ _ _ _ _ La), A.
      * exists (hforget K Ξn). split.
        -- intros k Hk. apply dom_hforget in Hk. destruct (Hn k Hk) as (A & B & Cc). split_and!; [by apply elem_of_union_l|done|].
           intros Z. by apply Cc, (dom_hforget K Ξ).
        -- by rewrite !hforget_insert_sres, hforget_union_disj.
    + destruct Hs as (Ξa & Ξb & Ho & Ho' & La & Lb & ->). exists (hforget K Ξa), (hforget K Ξb).
      split_and!; [by apply Hh|apply Hh; [by rewrite ech_edual|done]|by apply hlow_hforget|by apply hlow_hforget|].
      by rewrite !hforget_delete.
    + destruct Hs as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & La & Lb & ->).
      exists S0, x, a, m, S0', x', a', m', (hforget K Ξa), (hforget K Ξb).
      split_and!; [by apply Hl|apply Hl; [by rewrite ech_edual|done]|by apply hlow_hforget|by apply hlow_hforget|].
      by rewrite !hforget_insert_sres.
Qed.

Lemma hnext_forget C K ev (Ξ Ξ' : held) : K ## C → ev_offK K ev → (∀ i σ, ev ≠ EvOffer i σ) → cghost C ev ## K →
  hnext C ev Ξ Ξ' → hnext (C ∪ K) ev (hforget K Ξ) (hforget K Ξ').
Proof.
  intros HK Hoff Hno Hg (Ξ0 & Hs & Hgh). exists (hforget K Ξ0). split; [by apply hstep_forget|].
  apply (hghost_mono (cghost C ev)); [apply cghost_mono; set_solver|]. by apply hghost_hforget.
Qed.

Lemma hnext_forget_link C K i os o1 o2 (Ξ Ξ' : held) : K ## C → ech o1 ∈ C → ech o2 ∈ K →
  (∀ k he, Ξ !! k = Some he → ech k ∈ C → he.2.1.1 = sres) →
  (∀ he he', Ξ !! o2 = Some he → Ξ !! edual o2 = Some he' → idle he.2.1.1 → idle he'.2.1.1) →
  (o1 ∉ dom Ξ → edual o1 ∉ dom Ξ) →
  hnext C (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) Ξ Ξ' →
  hnext (C ∪ K) (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) (hforget K Ξ) (hforget K Ξ').
Proof.
  intros HK H1 H2 Hsh Hid Hr1 (Ξ0 & Hs & Hgh). simpl in Hs, Hgh. apply hghost_empty in Hgh as ->.
  exists (hforget K Ξ0). split; [|simpl; apply hghost_refl]. simpl.
  assert (ech o1 ∉ K) as N1 by (clear -HK H1; set_solver). assert (ech o2 ∉ C) as N2 by (clear -HK H2; set_solver).
  assert (ech o1 ≠ ech o2) as N12 by (intros E; apply N1; by rewrite E).
  assert (∀ o he, ech o ∉ K → Ξ !! o = Some he → hforget K Ξ !! o = Some he) as Hl.
  { intros o he Ho E. by rewrite hforget_lookup_ifc. }
  assert (hforget (K ∪ {[ech o1]}) Ξ = hforget K Ξ) as EK.
  { apply hforget_add_sres. intros o he E Eo. apply (Hsh o he E). by rewrite Eo. }
  assert (∀ he, Ξ !! edual o1 = Some he → ¬ idle he.2.1.1) as Hd1.
  { intros he F. rewrite (Hsh _ he F) by (by rewrite ech_edual). apply sres_live. }
  assert (∀ he, Ξ !! o2 = Some he → idle he.2.1.1 → hforget K Ξ !! edual o2 = None) as HidQ.
  { intros he E2 Hid2. apply hforget_lookup_None. destruct (Ξ !! edual o2) as [he'|] eqn:F; [right|by left].
    exists he'. split_and!; [done|by rewrite ech_edual|exact (Hid _ he' E2 eq_refl Hid2)]. }
  clear Hsh Hid.
  destruct Hs as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & Hss & _ & ->)|(Hn & _ & Hs2)];
    [|destruct (Hs2 N2) as (t & j & S2 & x & fm & S' & fm' & E2 & Hid2 & Hss & ->)].
  - specialize (Hss N2). assert (o1 ≠ o2) as Ne by (intros <-; rewrite E1 in E2; injection E2; intros; apply (pt_dual_ne x); congruence).
    set (X := delete o1 (delete o2 (hsty1 (edual o1) S' Ξ))).
    assert (hforget K (kmapr (csub o1 o2) X) = kmapr (csub o1 o2) (hforget (K ∪ {[ech o1]}) X)) as EX.
    { apply (gren_hforget (csub o1 o2) K (K ∪ {[ech o1]})); [apply kinj_csub; unfold X; rewrite ?dom_delete_L; set_solver|].
      intros k Hk. unfold X in Hk. rewrite !dom_delete_L in Hk.
      destruct (csub_cases o1 o2 k) as [[-> ->]|[[-> _]|(Nk1 & Nk & ->)]]; [rewrite ech_edual; set_solver|set_solver|].
      split; [set_solver|]. intros [A|A%elem_of_singleton]%elem_of_union; [done|].
      symmetry in A. apply ech_eq in A as [A|A]; congruence. }
    destruct (decide (idle S2)) as [Hi|Hi].
    + assert (idle S') as Hi' by (by apply (idle_ssub _ _ Hss)).
      apply hlink_rel2; [apply elem_of_dom; eexists; by apply Hl|set_solver| | |].
      * apply not_elem_of_dom, hforget_lookup_None. right. eexists. by split_and!.
      * apply not_elem_of_dom. exact (HidQ _ E2 Hi).
      * rewrite EX. unfold X. rewrite !hforget_delete, (hforget_hsty1_idle (K ∪ {[ech o1]}) _ (edual o1) S' ltac:(rewrite ech_edual; set_solver) Hi'), EK.
        assert (hforget K Ξ !! o2 = None) as Q2 by (apply hforget_lookup_None; right; eexists; by split_and!).
        rewrite (delete_delete _ o2 (edual o1)), (delete_id (hforget K Ξ) o2 Q2).
        rewrite kmapr_csub_id; [by rewrite filter_ech_delete|].
        intros k Hk. rewrite !dom_delete_L in Hk. intros Ek. symmetry in Ek. apply ech_eq in Ek as [-> | ->]; set_solver.
    + assert (¬ idle S') as Hi' by (intros A; apply Hi; by apply (idle_ssub _ _ Hss)).
      left. exists S1, sres, x, a1, m1, a2, m2, sres. split_and!; [by apply Hl| |done|done|set_solver|done|].
      * rewrite hforget_lookup_Some. eexists. split; [exact E2|]. right. by split_and!.
      * rewrite EX. unfold X. rewrite !hforget_delete.
        rewrite (hforget_hsty1_live (K ∪ {[ech o1]}) Ξ (edual o1) S'); [by rewrite EK|rewrite ech_edual; set_solver|done|done].
  - assert (idle S') as Hi' by (by apply (idle_ssub _ _ Hss)).
    assert (o1 ∉ dom Ξ) as No1 by (destruct Hn as [?|A]; [done|exfalso; apply A; by eapply elem_of_dom_2]).
    apply hlink_rel1; [intros A; apply No1, (dom_hforget K Ξ), A|set_solver| |].
    { intros A. apply (Hr1 No1), (dom_hforget K Ξ), A. }
    rewrite (hforget_insert_idle K Ξ o2 (t, ((S', x), fm')) H2 Hi'), filter_ech_delete.
    pose proof (HidQ _ E2 Hid2) as Q.
    by rewrite (delete_id (hforget K Ξ) (edual o2) Q).
Qed.
(** A renaming that fixes every held end is a fusion. *)
Lemma fz_ren cm Ξ T (q : config) g : dcomm g → (∀ o, pheld (mproj (hifc q.1 Ξ)) (erase q) o → g o = o) →
  (∀ o, o ∈ dom Ξ → g o = o) → fside ∅ (mproj (hifc q.1 Ξ)) T (erase q) →
  fz cm Ξ T q g ∅ (q.1, emap g <$> q.2) Ξ.
Proof.
  intros Hd Hid HΞ Hs. destruct (ren_held_id g _ _ Hd Hid) as (Hok & _ & E1).
  split_and!; [done| | |].
  - split_and!; [by apply pren_fuse_ok| |].
    + simpl. rewrite (right_id_L ∅ (∪)). unfold pmap in E1. simpl in E1. by rewrite E1.
    + intros i. simpl. rewrite lookup_fmap. destruct (q.2 !! i) as [e|]; simpl; [|done].
      apply crel_emap. intros o _ _. done.
  - destruct cm; simpl; [|done]. intros ? ? ? ? HD. set_solver.
  - rewrite gren_id, hforget_empty; [apply hcrel_refl|done].
Qed.

(** A τ step is a link handing a cut end a new entry, or it keeps the cut. *)
Lemma ev_link_dec (ev : event) (K : gset chan) :
  (∃ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) ∧ ech o2 ∈ K) ∨
  (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o2 ∉ K).
Proof.
  destruct ev as [i α π|i j σ|i σ]; try (right; intros; discriminate).
  destruct α as [| | | |σ|]; try (right; intros; discriminate).
  destruct σ as [| | | | |os]; try (right; intros; discriminate).
  destruct π as [| |o1 o2]; try (right; intros; discriminate).
  destruct (decide (ech o2 ∈ K)) as [H|H]; [left; by exists i, os, o1, o2|right].
  intros i' os' o1' o2' E. injection E as <- <- <- <-. done.
Qed.

Lemma cpost_split C1 C2 ev : cpost (C1 ∪ C2) ev ⊆ cpost C1 ev ∪ C2.
Proof. unfold cpost. repeat case_match; set_solver. Qed.

Lemma ev_not_offer ev : ev_tau ev → ∀ i σ, ev ≠ EvOffer i σ.
Proof. intros Hτ i σ ->. unfold ev_tau in Hτ. simpl in Hτ. discriminate. Qed.

Lemma ev_offK_of T (q q' : config) Ξ ev Ξ' K : hok T q Ξ → istep q ev q' → hnext q.1 ev Ξ Ξ' → K ## q.1 →
  (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o2 ∉ K) → ¬ ev_dis ev → ev_offK K ev.
Proof.
  intros Hk Hst (Ξ0 & Hs & _) HK Hlk Hnd.
  inversion Hst; subst; simpl in Hs, Hnd |- *; try (exfalso; by apply Hnd);
    try (match goal with H : beta_lbl _ |- _ => destruct H as [-> | ->] end; done); try done.
  - destruct Hs as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & E1 & E2 & _).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    intros A. by apply (HK (ech o)).
  - destruct Hs as (Ξa & Ξb & [? E1] & [? E2] & _).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    intros A. by apply (HK (ech o)).
  - destruct Hs as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & _).
    assert (ech o ∈ C) as Ho by (apply (hk_both T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    intros A. by apply (HK (ech o)).
  - split; [intros A; by apply (HK (ech o1))|exact (Hlk i _ o1 o2 eq_refl)].
Qed.

(** Entries off the restricted channels of a re-choice are kept, so a
    re-choice of one side keeps the pairs of a cut. *)
Lemma hcut_repoint_l W (q : config) K Ξ Ξ' Ξ2 : hrepoint W q Ξ Ξ' → K ## q.1 → hcut K Ξ Ξ2 → hcut K Ξ' Ξ2.
Proof.
  intros Hr HK Hc o he he' Ho E E'. rewrite (hrepoint_lookup_off _ _ _ _ _ Hr) in E; [|set_solver].
  exact (Hc o he he' Ho E E').
Qed.

Section core.
  Context (κ : ctable) (cm : option mode) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma KD : chans_of ΣD = K.
  Proof. exact (hc_KD _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma ch1 o : o ∈ dom Ξ1 → ech o ∈ q1.1 ∨ ech o ∈ chans_of Σ1 ∨ ech o ∈ K.
  Proof. exact (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma ch2 o : o ∈ dom Ξ2 → ech o ∈ q2.1 ∨ ech o ∈ chans_of Σ2 ∨ ech o ∈ K.
  Proof. exact (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma hok1 N : cm = Some N → hok T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma fs1 D : fside D (mproj (hifc q1.1 Ξ1)) T (erase q1).
  Proof. rewrite E1. exact (conn_fside1 _ _ _ _ _ _ (erase q1) D T (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) eq_refl Hc). Qed.
  Local Lemma fs2 D : fside D (mproj (hifc q2.1 Ξ2)) TUnit (erase q2).
  Proof. rewrite E2. exact (conn_fside2 _ _ _ _ _ _ (erase q2) D TUnit tfree_unit eq_refl Hc). Qed.
  Local Lemma thr1 N : cm = Some N → ∀ o he, Ξ1 !! o = Some he → he.1 ∈ dom q1.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok1 N Hcm) o t en E). Qed.
  Local Lemma thr2 N : cm = Some N → ∀ o he, Ξ2 !! o = Some he → he.1 ∈ dom q2.2.
  Proof. intros Hcm o [t en] E. apply elem_of_dom. exact (hk_thread (hok2 N Hcm) o t en E). Qed.
  Local Lemma one1 o : ech o ∈ K → o ∈ dom Ξ1 → edual o ∈ dom Ξ2.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_dom1 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. apply Hcd. by rewrite edual_edual.
  Qed.
  Local Lemma one2 o : ech o ∈ K → o ∈ dom Ξ2 → edual o ∈ dom Ξ1.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    destruct (hc_dom2 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H2C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. by apply Hcd.
  Qed.
  Local Lemma cap12 N : cm = Some N → ∀ o he, (Ξ1 ∪ Ξ2) !! o = Some he → tcap he.2.2.1 he.2.2.2.
  Proof.
    intros Hcm o he E. apply lookup_union_Some_raw in E as [E|[_ E]].
    - destruct (hk_cap (hok1 N Hcm) o he.2) as (_ & ? & ?); [unfold hview; by rewrite lookup_fmap, E|by split].
    - destruct (hk_cap (hok2 N Hcm) o he.2) as (_ & ? & ?); [unfold hview; by rewrite lookup_fmap, E|by split].
  Qed.

  (** A τ step that q1 takes alone. *)
  Lemma tau_l1 ev q' :
    istep qc ev q' → ev_tau ev → ¬ ev_dis ev → ev_local q1.1 q1.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm W' ev qc q' (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q'.
  Proof.
    intros Hst Hτ Hnd Hloc Hfr.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    assert (q1.1 ## q2.1 ∪ K) as HC12 by set_solver.
    destruct (istep_local q1.1 q2.1 K q1.2 q2.2 ev q' HMd HC12 Hst Hloc) as (q1' & Hst1 & -> & Hsub & Hdj & Hd').
    simpl in Hfr. rewrite chans_of_union in Hfr. rewrite <-surjective_pairing in Hst1.
    set (g := ev_ren ev). set (q2r := (q2.1, emap g <$> q2.2)).
    assert (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o1 ∈ q1.1) as Hl1.
    { intros i os o1 o2 ->. by destruct Hloc as [_ ?]. }
    assert (dcomm g) as Hgd.
    { unfold g. destruct ev as [? ? [| |? ?]| |]; simpl; try done. apply csub_dcomm_all. }
    assert (∀ o, ech o ∉ q1.1 → g o = o) as Hg1.
    { intros o Ho. unfold g. destruct ev as [i α [| |o1 o2]|? ? ?|? ?]; simpl; try done.
      apply csub_ne. intros E. apply Ho. rewrite E. by destruct Hloc as [_ ?]. }
    assert (∀ o, pheld (mproj (hifc q2.1 Ξ2)) (erase q2) o → g o = o) as Hgid.
    { intros o Ho. apply Hg1. rewrite E2 in Ho. destruct Ho as [Ho|Ho]; intros A.
      - apply elem_of_chans_of in Ho. rewrite chans_of_union, HKD in Ho. set_solver.
      - simpl in Ho. set_solver. }
    assert (∀ o, o ∈ dom Ξ2 → g o = o) as HgΞ.
    { intros o Ho. apply Hg1. intros A. destruct (ch2 o Ho) as [B|[B|B]]; set_solver. }
    assert (∀ j, ole j n → Pm κ cm j W1 Ξ2 TUnit q2r) as HP2r.
    { intros j Hj. eapply Pm_down; [exact Hj|]. apply (cc_HP2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC g ∅).
      by apply fz_ren; [| | |apply fs2]. }
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & Ht1 & _).
    assert (q1'.1 ## chans_of (mproj (hifc q1.1 Ξ1))) as Hg1'.
    { rewrite E1, chans_of_union. set_solver. }
    destruct (Ht1 ev q1' Hst1 Hτ Hnd Hg1') as (W' & Ξ1' & HW' & Hct & A).
    assert (conn Σ1 ΣC q1'.1 Σ2 ΣD q2.1) as Hcn' by (apply (conn_C1 _ _ q1.1); [done|set_solver|set_solver]).
    assert (q1'.2 ##ₘ q2r.2) as HMd'.
    { simpl. apply map_disjoint_dom. rewrite dom_fmap_L. by apply map_disjoint_dom. }
    assert (∃ Σ1' ΣC', hconn cm Ξ1' q1' Ξ2 q2r Σ1' ΣC' Σ2 ΣD ∧ chans_of ΣC' = K ∧
      htau cm W' ev qc (qconn q1' q2r K) (hforget K (Ξ1 ∪ Ξ2)) (hforget K (Ξ1' ∪ Ξ2))) as (Σ1' & ΣC' & Hc' & EK & Hτ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - rewrite Hcm in Hct. simpl in Hct. rewrite E1 in Hct.
        assert (hconn cm Ξ1' q1' Ξ2 q2r Σ1 ΣC Σ2 ΣD) as Hc' by (split_and!; [done|exact E2|done|done|by rewrite Hcm]).
        exists Σ1, ΣC. split_and!; [done|done|]. rewrite Hcm.
        change (mproj (hifc (qconn q1' q2r K).1 (hforget K (Ξ1' ∪ Ξ2))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). done.
      - rewrite Hcm in Hct. simpl in Hct. destruct Hct as (Ξ10 & Hct & Hrp). pose proof (hok1 N Hcm) as Hk.
        pose proof (tau_iface T q1 Ξ1 ev q1' Ξ10 Hk Hst1 Hτ Hnd Hct Hg1') as Hif. rewrite E1 in Hif.
        rewrite <-(hrepoint_hifc _ _ _ _ Hrp) in Hif.
        destruct (senv_eqv_split Σ1 ΣC _ (senv_eqv_sym _ _ Hif) Hd1) as (Σ1' & ΣC' & EΣ & _ & Q1 & QC).
        assert (chans_of ΣC' = K) as EK by (symmetry; by apply chans_of_conv).
        assert (hcut K Ξ1' Ξ2) as Hcut'.
        { apply (hcut_repoint_l W' q1' K Ξ10); [done|clear -Hdj; set_solver|].
          destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
          - pose proof Hct as (Ξ0 & Hs0 & Hg0). simpl in Hs0, Hg0. apply hghost_empty in Hg0 as ->.
            assert (ech o1 ∈ q1.1) as Ho1 by (by apply (Hl1 i os o1 o2)).
            apply (hcut_link K q1.1 i o1 o2 Ξ1 Ξ0 Ξ2 Hs0 Ho1 Ho2); [set_solver| | |exact (hcut0 N Hcm)].
            + intros he he' F1 F2.
              apply (hk_tsum Hk o1); [done|unfold hview; by rewrite lookup_fmap, F1|unfold hview; by rewrite lookup_fmap, F2].
            + intros o he E. apply (cap12 N Hcm o he). by apply lookup_union_Some_l.
          - apply (hcut_shD K Ξ1 Ξ10 Ξ2); [|exact (hcut0 N Hcm)].
            apply (tau_shD T q1 Ξ1 ev q1' Ξ10 K Hk Hst1 Hτ Hct); [set_solver|set_solver|exact Hnl]. }
        assert (hconn cm Ξ1' q1' Ξ2 q2r Σ1' ΣC' Σ2 ΣD) as Hc'.
        { split_and!; [done|exact E2|done| |rewrite Hcm; simpl; by rewrite EK].
          eapply conn_conv; [exact (senv_eqv_sym _ _ Q1)|exact (senv_eqv_sym _ _ QC)|exact Hcn']. }
        assert (dom Ξ10 ## dom Ξ2) as HD10.
        { rewrite <-(hrepoint_dom _ _ _ _ Hrp). exact (hc_disj _ _ _ _ _ _ _ _ _ Hc'). }
        exists Σ1', ΣC'. split_and!.
        + exact Hc'.
        + done.
        + rewrite Hcm. simpl. exists (hforget K (Ξ10 ∪ Ξ2)). split; last first.
          { (* q1 re-chooses its restricted points, and a thread of q2 waits on no end of them *)
            apply hrepoint_forget. apply (hrepoint_frame W' q1' _ Ξ10 Ξ1' Ξ2 Hrp); [done|unfold qconn; simpl; clear; set_solver|].
            intros s o (e & σ & e' & He & Hs & Ho) Hd Hc1.
            unfold qconn, q2r in He. simpl in He.
            apply lookup_union_Some_raw in He as [He|[_ He]]; [by exists e, σ, e'|exfalso].
            rewrite lookup_fmap in He. destruct (q2.2 !! s) as [e0|] eqn:E0; simpl in He; [|done].
            injection He as <-.
            destruct (tstep_emap_sess g e0 σ e' Hs) as (σ0 & f0 & Hs0 & Eσ). rewrite Eσ in Ho.
            apply elem_of_map in Ho as (o0 & -> & Ho0).
            assert (waits q2 s o0) as Wq by (exists e0, σ0, f0; done).
            assert (o0 ∈ dom Ξ2 ∨ ech o0 ∈ q2.1) as Hc2.
            { destruct σ0 as [o1 w|o1 w|o1|o1 b|o1 b|os].
              6: { destruct (decide (ech o0 ∈ q2.1)) as [?|Nc]; [by right|left].
                   pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS2).
                   exact (link_held_side κ cm n _ _ _ _ W1 Ξ2 TUnit q2 N s e0 os f0 o0 Hcm HS2 E0 Hs0 Ho0 Nc). }
              all: left; destruct (hk_redex (hok2 N Hcm) s o0 Wq (or_intror (notlink_at q2 s e0 _ f0 E0 Hs0 (λ x, x))))
                as [en En]; by eapply elem_of_dom_2. }
            destruct Hc2 as [Hc2|Hc2].
            - rewrite (HgΞ o0 Hc2) in Hd. exact (HD10 o0 Hd Hc2).
            - rewrite (Hg1 o0) in Hc1 by (clear -Hc2 HC12; set_solver). clear -Hc1 Hc2 Hdj. set_solver. }
          assert (hnext (q1.1 ∪ q2.1) ev (Ξ1 ∪ Ξ2) (Ξ10 ∪ Ξ2)) as Hfr'.
          { apply (hnext_frame q1.1); [set_solver|done|exact Hdis| | | |intros ? ? ? ->; exfalso; apply Hnd; exact I].
            * intros o he E Hp. destruct Hloc as [Hp1 _]. pose proof (thr2 N Hcm o he E) as Ath.
              pose proof HMd as HMd0. apply (map_disjoint_dom (q1.2) (q2.2)) in HMd0. apply (HMd0 he.1); [by apply Hp1|done].
            * intros o Ho. rewrite (istep_cpost_f _ _ _ Hst1). destruct (ch2 o Ho) as [Z|[Z|Z]]; set_solver.
            * intros i os o1 o2 ->. split; [by apply (Hl1 i os o1 o2)|]. split; [|set_solver]. intros Z.
              pose proof Hct as (Ξ0 & Hs0 & _). simpl in Hs0. destruct (hlink_o2 _ _ _ _ _ _ Hs0) as [B|B]; [|done].
              destruct (ch1 _ B) as [Y|[Y|Y]]; [done|set_solver|set_solver]. }
          assert (cghost (q1.1 ∪ q2.1) ev ## K) as HgK.
          { intros c Ac Bc. apply cghost_sub, cpost_split in Ac. rewrite (istep_cpost_f _ _ _ Hst1) in Ac. set_solver. }
          destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
          * apply (hnext_forget_link (q1.1 ∪ q2.1) K i os o1 o2); [set_solver|apply elem_of_union_l, (Hl1 i os o1 o2 eq_refl)|done| | | |exact Hfr'].
            -- intros k [t [[S x] fm]] E Hk0. apply lookup_union_Some_raw in E as [E|[_ E]].
               ++ apply (hk_shape (hok1 N Hcm) k t S x fm); [|done].
                  destruct (ch1 k (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; [done|set_solver|set_solver].
               ++ apply (hk_shape (hok2 N Hcm) k t S x fm); [|done].
                  destruct (ch2 k (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; [done|set_solver|set_solver].
            -- intros he he' F1 F2 Hi. pose proof (hcut0 N Hcm) as Hct0.
               apply lookup_union_Some_raw in F1 as [F1|[F1n F1]], F2 as [F2|[F2n F2]].
               ++ exfalso. pose proof (one1 o2 Ho2 (elem_of_dom_2 _ _ _ F1)) as Z. apply (Hdis (edual o2)); [by eapply elem_of_dom_2|done].
               ++ exact (mpairi_idle_l _ _ (Hct0 o2 he he' Ho2 F1 F2) Hi).
               ++ apply (mpairi_idle_l he.2 he'.2); [|done]. apply mpairi_sym.
                  apply (Hct0 (edual o2) he' he); [by rewrite ech_edual|done|by rewrite edual_edual].
               ++ exfalso. pose proof (one2 o2 Ho2 (elem_of_dom_2 _ _ _ F1)) as Z. apply not_elem_of_dom in F2n. done.
            -- intros No1 Hdd1. apply No1. apply elem_of_dom in Hdd1 as [he E].
               pose proof (Hl1 i os o1 o2 eq_refl) as Ho1.
               apply lookup_union_Some_raw in E as [E|[_ E]].
               ++ rewrite dom_union_L. apply elem_of_union_l. rewrite <-(edual_edual o1).
                  apply (hk_restr (hok1 N Hcm)); [by rewrite ech_edual|by eapply elem_of_dom_2].
               ++ exfalso. destruct (ch2 _ (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; rewrite ech_edual in Y; set_solver.
          * apply (hnext_forget (q1.1 ∪ q2.1) K); [set_solver| |exact (ev_not_offer ev Hτ)|exact HgK|exact Hfr'].
            apply (ev_offK_of T q1 q1' Ξ1 ev Ξ10 K Hk Hst1 Hct); [set_solver|exact Hnl|exact Hnd]. }
    exists W', (hforget K (Ξ1' ∪ Ξ2)). split_and!; [done|exact Hτ'|]. split.
    - intros Hc0. pose proof (proj1 A Hc0) as HX. rewrite <-EK.
      apply (cc_G1W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC W' Ξ1' q1' id q1' Ξ1' Ξ2 q2r Σ1' ΣC' Σ2 ΣD HW' HX).
      + apply fz_id. rewrite (hc_E1 _ _ _ _ _ _ _ _ _ Hc').
        exact (conn_fside1 _ _ _ _ _ _ (erase q1') ∅ T (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) eq_refl (hc_conn _ _ _ _ _ _ _ _ _ Hc')).
      + eapply Pm_mono; [exact HW'|apply HP2r, ole_refl].
      + exact Hc'.
    - intros Hc0 j Hj. rewrite <-EK.
      apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W' (oadd_lt _ _ _ Hc0 Hj) Ξ1' Ξ2 q1' q2r Σ1' ΣC' Σ2 ΣD).
      + by apply (proj2 A).
      + eapply Pm_mono; [exact HW'|apply HP2r, olt_ole, (oadd_lt _ _ _ Hc0 Hj)].
      + exact Hc'.
  Qed.

  (** A τ step that q2 takes alone. *)
  Lemma tau_l2 ev q' :
    istep qc ev q' → ev_tau ev → ¬ ev_dis ev → ev_local q2.1 q2.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm W' ev qc q' (hforget K (Ξ1 ∪ Ξ2)) Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q'.
  Proof.
    intros Hst Hτ Hnd Hloc Hfr.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    assert (q2.1 ## q1.1 ∪ K) as HC21 by set_solver.
    assert (qc = (q2.1 ∪ q1.1 ∪ K, q2.2 ∪ q1.2)) as Esw.
    { unfold qconn. f_equal; [set_solver|by apply map_union_comm, HMd]. }
    rewrite Esw in Hst.
    destruct (istep_local q2.1 q1.1 K q2.2 q1.2 ev q' (map_disjoint_sym _ _ HMd) HC21 Hst Hloc)
      as (q2' & Hst2 & -> & Hsub & Hdj & Hd').
    simpl in Hfr. rewrite chans_of_union in Hfr. rewrite <-surjective_pairing in Hst2.
    set (g := ev_ren ev). set (q1r := (q1.1, emap g <$> q1.2)).
    assert ((q2'.1 ∪ q1.1 ∪ K, q2'.2 ∪ (emap g <$> q1.2)) = qconn q1r q2' K) as Eq'.
    { unfold qconn, q1r. simpl. f_equal; [set_solver|]. apply map_union_comm.
      apply map_disjoint_dom. rewrite dom_fmap_L. by apply map_disjoint_dom. }
    rewrite Eq'.
    assert (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o1 ∈ q2.1) as Hl2.
    { intros i os o1 o2 ->. by destruct Hloc as [_ ?]. }
    assert (dcomm g) as Hgd.
    { unfold g. destruct ev as [? ? [| |? ?]| |]; simpl; try done. apply csub_dcomm_all. }
    assert (∀ o, ech o ∉ q2.1 → g o = o) as Hg2.
    { intros o Ho. unfold g. destruct ev as [i α [| |o1 o2]|? ? ?|? ?]; simpl; try done.
      apply csub_ne. intros E. apply Ho. rewrite E. by destruct Hloc as [_ ?]. }
    assert (∀ o, pheld (mproj (hifc q1.1 Ξ1)) (erase q1) o → g o = o) as Hgid.
    { intros o Ho. apply Hg2. rewrite E1 in Ho. destruct Ho as [Ho|Ho]; intros A.
      - apply elem_of_chans_of in Ho. rewrite chans_of_union in Ho. set_solver.
      - simpl in Ho. set_solver. }
    assert (∀ o, o ∈ dom Ξ1 → g o = o) as HgΞ.
    { intros o Ho. apply Hg2. intros A. destruct (ch1 o Ho) as [B|[B|B]]; set_solver. }
    assert (hforget ∅ (gren g Ξ1) = Ξ1) as EgΞ by (rewrite gren_id; [apply hforget_empty|done]).
    assert (fz cm Ξ1 T q1 g ∅ q1r (hforget ∅ (gren g Ξ1))) as Hfz1.
    { rewrite EgΞ. by apply fz_ren; [| | |apply fs1]. }
    assert (∀ j, ole j n → Pm κ cm j W1 Ξ1 T q1r) as HP1r.
    { intros j Hj. eapply Pm_down; [exact Hj|]. pose proof (cc_HP1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC g ∅ q1r _ Hfz1) as HP. by rewrite EgΞ in HP. }
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & Ht2 & _).
    assert (q2'.1 ## chans_of (mproj (hifc q2.1 Ξ2))) as Hg2'.
    { rewrite E2, chans_of_union, HKD. set_solver. }
    destruct (Ht2 ev q2' Hst2 Hτ Hnd Hg2') as (W' & Ξ2' & HW' & Hct & A).
    assert (conn Σ1 ΣC q1r.1 Σ2 ΣD q2'.1) as Hcn'.
    { apply conn_sym. apply (conn_C1 _ _ q2.1); [by apply conn_sym|rewrite HKD; set_solver|set_solver]. }
    assert (q1r.2 ##ₘ q2'.2) as HMd'.
    { simpl. apply map_disjoint_dom. rewrite dom_fmap_L. apply map_disjoint_dom, map_disjoint_sym, Hd'. }
    assert (∃ Σ2' ΣD', hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2' ΣD' ∧
      htau cm W' ev qc (qconn q1r q2' K) (hforget K (Ξ1 ∪ Ξ2)) (hforget K (Ξ1 ∪ Ξ2'))) as (Σ2' & ΣD' & Hc' & Hτ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - rewrite Hcm in Hct. simpl in Hct. rewrite E2 in Hct.
        assert (hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2 ΣD) as Hc' by (split_and!; [exact E1|done|done|done|by rewrite Hcm]).
        exists Σ2, ΣD. split; [done|]. rewrite Hcm.
        change (mproj (hifc (qconn q1r q2' K).1 (hforget K (Ξ1 ∪ Ξ2'))) = mproj (hifc qc.1 (hforget K (Ξ1 ∪ Ξ2)))).
        rewrite (hc_iface_f _ _ _ _ _ _ _ _ _ Hc'), (hc_iface_f _ _ _ _ _ _ _ _ _ Hm). done.
      - rewrite Hcm in Hct. simpl in Hct. destruct Hct as (Ξ20 & Hct & Hrp). pose proof (hok2 N Hcm) as Hk.
        pose proof (tau_iface TUnit q2 Ξ2 ev q2' Ξ20 Hk Hst2 Hτ Hnd Hct Hg2') as Hif. rewrite E2 in Hif.
        rewrite <-(hrepoint_hifc _ _ _ _ Hrp) in Hif.
        destruct (senv_eqv_split Σ2 ΣD _ (senv_eqv_sym _ _ Hif) Hd2) as (Σ2' & ΣD' & EΣ & _ & Q2 & QD).
        assert (hcut K Ξ2' Ξ1) as Hcut'.
        { apply (hcut_repoint_l W' q2' K Ξ20); [done|clear -Hdj; set_solver|].
          pose proof (hcut_sym _ _ _ (hcut0 N Hcm)) as Hc21.
          destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
          - pose proof Hct as (Ξ0 & Hs0 & Hg0). simpl in Hs0, Hg0. apply hghost_empty in Hg0 as ->.
            assert (ech o1 ∈ q2.1) as Ho1 by (by apply (Hl2 i os o1 o2)).
            apply (hcut_link K q2.1 i o1 o2 Ξ2 Ξ0 Ξ1 Hs0 Ho1 Ho2); [rewrite <-HKD; set_solver| | |exact Hc21].
            + intros he he' F1 F2.
              apply (hk_tsum Hk o1); [done|unfold hview; by rewrite lookup_fmap, F1|unfold hview; by rewrite lookup_fmap, F2].
            + intros o he E. apply (cap12 N Hcm o he). apply lookup_union_Some_raw. right. split; [|done].
              apply not_elem_of_dom. intros Z. apply (Hdis o); [done|by eapply elem_of_dom_2].
          - apply (hcut_shD K Ξ2 Ξ20 Ξ1); [|exact Hc21].
            apply (tau_shD TUnit q2 Ξ2 ev q2' Ξ20 K Hk Hst2 Hτ Hct); [set_solver|set_solver|exact Hnl]. }
        assert (hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2' ΣD') as Hc'.
        { split_and!; [exact E1|done|done| |rewrite Hcm; by apply hcut_sym].
          apply conn_sym. eapply conn_conv; [exact (senv_eqv_sym _ _ Q2)|exact (senv_eqv_sym _ _ QD)|by apply conn_sym]. }
        assert (dom Ξ1 ## dom Ξ20) as HD20.
        { rewrite <-(hrepoint_dom _ _ _ _ Hrp). exact (hc_disj _ _ _ _ _ _ _ _ _ Hc'). }
        exists Σ2', ΣD'. split; [done|]. rewrite Hcm. simpl. exists (hforget K (Ξ1 ∪ Ξ20)). split; last first.
        { (* q2 re-chooses its restricted points, and a thread of q1 waits on no end of them *)
          apply hrepoint_forget. apply (hrepoint_frame_r W' q2' _ Ξ20 Ξ2' Ξ1 Hrp); [done|unfold qconn; simpl; clear; set_solver|].
          intros s o (e & σ & e' & He & Hs & Ho) Hd Hc1.
          unfold qconn, q1r in He. simpl in He.
          apply lookup_union_Some_raw in He as [He|[_ He]]; [exfalso|by exists e, σ, e'].
          rewrite lookup_fmap in He. destruct (q1.2 !! s) as [e0|] eqn:E0; simpl in He; [|done].
          injection He as <-.
          destruct (tstep_emap_sess g e0 σ e' Hs) as (σ0 & f0 & Hs0 & Eσ). rewrite Eσ in Ho.
          apply elem_of_map in Ho as (o0 & -> & Ho0).
          assert (waits q1 s o0) as Wq by (exists e0, σ0, f0; done).
          assert (o0 ∈ dom Ξ1 ∨ ech o0 ∈ q1.1) as Hc2.
          { destruct σ0 as [o1 w|o1 w|o1|o1 b|o1 b|os].
            6: { destruct (decide (ech o0 ∈ q1.1)) as [?|Nc]; [by right|left].
                 pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS1).
                 exact (link_held_side κ cm n _ _ _ _ W1 Ξ1 T q1 N s e0 os f0 o0 Hcm HS1 E0 Hs0 Ho0 Nc). }
            all: left; destruct (hk_redex (hok1 N Hcm) s o0 Wq (or_intror (notlink_at q1 s e0 _ f0 E0 Hs0 (λ x, x))))
              as [en En]; by eapply elem_of_dom_2. }
          destruct Hc2 as [Hc2|Hc2].
          - rewrite (HgΞ o0 Hc2) in Hd. exact (HD20 o0 Hc2 Hd).
          - rewrite (Hg2 o0) in Hc1 by (clear -Hc2 HC21; set_solver). clear -Hc1 Hc2 Hdj. set_solver. }
        rewrite !(map_union_comm Ξ1) by (apply map_disjoint_dom; first [exact Hdis|exact HD20]).
        assert (hnext (q1.1 ∪ q2.1) ev (Ξ2 ∪ Ξ1) (Ξ20 ∪ Ξ1)) as Hfr'.
        { apply (hnext_frame q2.1); [set_solver|done|apply disjoint_sym, Hdis| | | |intros ? ? ? ->; exfalso; apply Hnd; exact I].
          + intros o he E Hp. destruct Hloc as [Hp1 _]. pose proof (thr1 N Hcm o he E) as Ath.
            pose proof HMd as HMd0. apply (map_disjoint_dom (q1.2) (q2.2)) in HMd0. apply (HMd0 he.1); [done|by apply Hp1].
          + intros o Ho. rewrite (istep_cpost_f _ _ _ Hst2). destruct (ch1 o Ho) as [Z|[Z|Z]]; set_solver.
          + intros i os o1 o2 ->. split; [by apply (Hl2 i os o1 o2)|]. split; [|set_solver]. intros Z.
            pose proof Hct as (Ξ0 & Hs0 & _). simpl in Hs0. destruct (hlink_o2 _ _ _ _ _ _ Hs0) as [B|B]; [|done].
            destruct (ch2 _ B) as [Y|[Y|Y]]; [done|set_solver|set_solver]. }
        assert (cghost (q1.1 ∪ q2.1) ev ## K) as HgK.
        { intros c Ac Bc. rewrite (comm_L (∪)) in Ac. apply cghost_sub, cpost_split in Ac. rewrite (istep_cpost_f _ _ _ Hst2) in Ac. set_solver. }
        destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
        * apply (hnext_forget_link (q1.1 ∪ q2.1) K i os o1 o2); [set_solver|apply elem_of_union_r, (Hl2 i os o1 o2 eq_refl)|done| | | |exact Hfr'].
          -- intros k [t [[S x] fm]] E Hk0. apply lookup_union_Some_raw in E as [E|[_ E]].
             ++ apply (hk_shape (hok2 N Hcm) k t S x fm); [|done].
                destruct (ch2 k (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; [done|set_solver|set_solver].
             ++ apply (hk_shape (hok1 N Hcm) k t S x fm); [|done].
                destruct (ch1 k (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; [done|set_solver|set_solver].
          -- intros he he' F1 F2 Hi. pose proof (hcut0 N Hcm) as Hct0.
             apply lookup_union_Some_raw in F1 as [F1|[F1n F1]], F2 as [F2|[F2n F2]].
             ++ exfalso. pose proof (one2 o2 Ho2 (elem_of_dom_2 _ _ _ F1)) as Z. apply (Hdis (edual o2)); [done|by eapply elem_of_dom_2].
             ++ apply (mpairi_idle_l he.2 he'.2); [|done]. apply mpairi_sym.
                apply (Hct0 (edual o2) he' he); [by rewrite ech_edual|done|by rewrite edual_edual].
             ++ exact (mpairi_idle_l _ _ (Hct0 o2 he he' Ho2 F1 F2) Hi).
             ++ exfalso. pose proof (one1 o2 Ho2 (elem_of_dom_2 _ _ _ F1)) as Z. apply not_elem_of_dom in F2n. done.
          -- intros No1 Hdd1. apply No1. apply elem_of_dom in Hdd1 as [he E].
             pose proof (Hl2 i os o1 o2 eq_refl) as Ho1.
             apply lookup_union_Some_raw in E as [E|[En E]].
             ++ rewrite dom_union_L. apply elem_of_union_l. rewrite <-(edual_edual o1).
                apply (hk_restr (hok2 N Hcm)); [by rewrite ech_edual|by eapply elem_of_dom_2].
             ++ exfalso. pose proof Hc as [_ _ _ _ _ _ Z12 Z1C Z2C ZCC ZC1 ZC2].
                destruct (ch1 _ (elem_of_dom_2 _ _ _ E)) as [Y|[Y|Y]]; rewrite ech_edual in Y.
                ** exact (ZCC _ Y Ho1).
                ** exact (ZC2 _ Ho1 (elem_of_union_l _ _ _ (elem_of_union_l _ _ _ Y))).
                ** exact (ZC2 _ Ho1 (elem_of_union_r _ _ _ Y)).
        * apply (hnext_forget (q1.1 ∪ q2.1) K); [set_solver| |exact (ev_not_offer ev Hτ)|exact HgK|exact Hfr'].
          apply (ev_offK_of TUnit q2 q2' Ξ2 ev Ξ20 K Hk Hst2 Hct); [rewrite <-HKD; set_solver|exact Hnl|exact Hnd]. }
    exists W', (hforget K (Ξ1 ∪ Ξ2')). split_and!; [done|exact Hτ'|]. split.
    - intros Hc0. pose proof (proj1 A Hc0) as HX.
      pose proof (cc_G2W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC W' Ξ2' q2' id q2' Ξ2' g ∅ q1r Σ1 ΣC Σ2' ΣD' HW' HX) as HG.
      rewrite EgΞ in HG. apply HG.
      + apply fz_id. rewrite (hc_E2 _ _ _ _ _ _ _ _ _ Hc').
        exact (conn_fside2 _ _ _ _ _ _ (erase q2') ∅ TUnit tfree_unit eq_refl (hc_conn _ _ _ _ _ _ _ _ _ Hc')).
      + rewrite EgΞ in Hfz1. exact Hfz1.
      + exact Hc'.
    - intros Hc0 j Hj.
      apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W' (oadd_lt _ _ _ Hc0 Hj) Ξ1 Ξ2' q1r q2' Σ1 ΣC Σ2' ΣD').
      + eapply Pm_mono; [exact HW'|apply HP1r, olt_ole, (oadd_lt _ _ _ Hc0 Hj)].
      + by apply (proj2 A).
      + exact Hc'.
  Qed.
End core.
