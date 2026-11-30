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

  (** The frame rule of the update. *)
  Lemma hnext_frame N ev Ξ Ξ' Ξ2 : hnext N ev Ξ Ξ' → dom Ξ ## dom Ξ2 →
    (∀ o he, Ξ2 !! o = Some he → he.1 ∉ ev_parts ev) →
    (∀ i c π, ev = EvSolo i (LNew c) π → EPos c ∉ dom Ξ2 ∧ ENeg c ∉ dom Ξ2) →
    (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → edual o1 ∉ dom Ξ2) →
    hnext N ev (Ξ ∪ Ξ2) (Ξ' ∪ Ξ2).
  Proof.
    intros Hnx Hdj Hp Hnew Hlk.
    assert (∀ o, o ∈ dom Ξ → o ∉ dom Ξ2) as D by (intros o A B; by apply (Hdj o)).
    assert (∀ i o, holds Ξ i o → o ∉ dom Ξ2) as Dh by (intros i o A; by apply D, (holds_dom Ξ i o)).
    assert (∀ i, i ∈ ev_parts ev → ∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as Hpi.
    { intros i Hi o he E Eh. apply (Hp o he E). by rewrite Eh. }
    destruct ev as [i α π|i j σ|i σ]; simpl in Hnx, Hpi.
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2 by (apply Hpi; set_solver).
      destruct α as [| |c|v|σ]; simpl in Hnx |- *.
      + destruct π; subst; done.
      + destruct π; by apply hlow_frame.
      + destruct π; (destruct Hnx as (S & π' & m1 & m2 & Ht & ->); exists S, π', m1, m2; split; [done|];
          by rewrite !insert_union_l).
      + destruct π as [|j|o1 o2]; try (subst; done). destruct Hnx as (A & HA & ->). exists A. split.
        * intros e He. by apply holds_frame, HA.
        * rewrite hown_frame; [done|]. intros o Ho HoA. by apply (Dh i o (HA o HoA)).
      + destruct σ as [o w|o w|o|o b|o b|os]; try (destruct π; subst; done).
        destruct π as [| |o1 o2]; try (subst; done). destruct Hnx as (Hl & ->).
        destruct (hlinkok_dom _ _ _ _ _ Hl) as [Ho1 Ho2]. split.
        * destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hl). exists S1, S2, x, a1, m1, a2, m2.
          split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|apply Hl..].
        * symmetry. apply kmapr_csub_frame; [by apply D|by apply (Hlk i os o1 o2)|by apply D|].
          exact (hlinkok_ne _ _ _ _ _ Hl).
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2i by (apply Hpi; set_solver).
      assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ j) as H2j by (apply Hpi; set_solver).
      destruct σ as [o w|o|o b| | |]; try done.
      + destruct Hnx as (S0 & x & a & m & ξ & U & S & S0' & x' & a' & m' & ξ' & U' & S' & Ξa & Ξb & Ξc &
          E1 & U1 & E2 & U2 & Hw & La & Lb & Mc & ->).
        exists S0, x, a, m, ξ, U, S, S0', x', a', m', ξ', U', S', (Ξa ∪ Ξ2), (Ξb ∪ Ξ2), (Ξc ∪ Ξ2).
        split_and!; [by apply lookup_union_Some_l|done|by apply lookup_union_Some_l|done| | | | |].
        * intros e He. by apply holds_frame, Hw.
        * by apply hlow_frame.
        * by apply hlow_frame.
        * by apply hmove_frame.
        * by rewrite !insert_union_l.
      + destruct Hnx as (Ξa & Ξb & Ho & Ho' & La & Lb & ->). exists (Ξa ∪ Ξ2), (Ξb ∪ Ξ2).
        split_and!; [by apply holds_frame|by apply holds_frame|by apply hlow_frame|by apply hlow_frame|].
        rewrite !delete_frame; [done|first [by apply (Dh j)|by apply (Dh i)]..].
      + destruct Hnx as (S0 & x & a & m & S1 & S2 & S0' & x' & a' & m' & S1' & S2' & Ξa & Ξb &
          E1 & U1 & E2 & U2 & La & Lb & ->).
        exists S0, x, a, m, S1, S2, S0', x', a', m', S1', S2', (Ξa ∪ Ξ2), (Ξb ∪ Ξ2).
        split_and!; [by apply lookup_union_Some_l|done|by apply lookup_union_Some_l|done|by apply hlow_frame|by apply hlow_frame|].
        by rewrite !insert_union_l.
    - assert (∀ o he, Ξ2 !! o = Some he → he.1 ≠ i) as H2 by (apply Hpi; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; try done.
      + destruct Hnx as (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & U1 & Hw & L1 & ->).
        exists S0, x, a, m, ξ, U, S, (Ξ1 ∪ Ξ2). split_and!; [by apply lookup_union_Some_l|done| |by apply hlow_frame|].
        * intros e He. by apply holds_frame, Hw.
        * rewrite filter_frame, insert_union_l; [done|]. intros o' Ho' Hw'. by apply (Dh i o' (Hw o' Hw')).
      + destruct Hnx as (Ξ1 & Ho & L1 & ->). exists (Ξ1 ∪ Ξ2). split_and!; [by apply holds_frame|by apply hlow_frame|].
        rewrite delete_frame; [done|by apply (Dh i)].
      + destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & L1 & ->).
        exists S0, x, a, m, S1, S2, (Ξ1 ∪ Ξ2). split_and!; [by apply lookup_union_Some_l|done|by apply hlow_frame|].
        by rewrite insert_union_l.
      + destruct Hnx as (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & L1 & ->).
        exists S0, x, a, m, S1, S2, (Ξ1 ∪ Ξ2). split_and!; [by apply lookup_union_Some_l|done|by apply hlow_frame|].
        by rewrite insert_union_l.
      + destruct Hnx as (o1 & o2 & -> & Ne & Hl & ->). exists o1, o2. split_and!; [done|done| |].
        * destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hl). exists S1, S2, x, a1, m1, a2, m2.
          split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|apply Hl..].
        * destruct (hlinkok_dom _ _ _ _ _ Hl) as [Ho1 Ho2].
          rewrite !delete_frame; [done|first [by apply D, Ho1|by apply D, Ho2]..].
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

Lemma hk_both N T (q : config) Ξ o : hok N T q Ξ → o ∈ dom Ξ → edual o ∈ dom Ξ → ech o ∈ q.1.
Proof.
  intros Hk Ho Ho'. destruct (decide (ech o ∈ q.1)) as [|Nc]; [done|]. exfalso.
  apply (hk_ifc Hk o); rewrite dom_mproj; apply dom_hifc; split; rewrite ?ech_edual; done.
Qed.

Lemma tau_iface N T (q : config) Ξ ev q' Ξ' : hok N T q Ξ → istep q ev q' → ev_tau ev → hnext N ev Ξ Ξ' →
  q'.1 ## chans_of (mproj (hifc q.1 Ξ)) → senv_eqv (mproj (hifc q'.1 Ξ')) (mproj (hifc q.1 Ξ)).
Proof.
  intros Hk Hst Hτ Hnx Hg.
  assert (∀ s o, waits q s o → o ∈ dom Ξ) as Hw by (intros s o W; exact (holds_dom _ _ _ (hk_redex Hk s o W))).
  inversion Hst; subst; simpl in Hnx, Hτ |- *; try done.
  - (* β, force *)
    destruct H1 as [-> | ->]; simpl in Hnx; [subst; apply senv_eqv_refl|].
    rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hlow _ _ _ _ Hnx)). apply senv_eqv_refl.
  - (* new *)
    destruct Hnx as (S & π & m1 & m2 & _ & ->). apply senv_eqv_of_lookup. intros k. left.
    rewrite !lookup_mproj_hifc, !lookup_hfst. destruct (decide (ech k ∈ C ∪ {[c]})) as [Hc|Hc].
    + destruct (decide (ech k ∈ C)) as [|Nc]; [done|]. assert (ech k = c) as Ek by set_solver.
      destruct (Ξ !! k) eqn:E; [|done]. exfalso. apply (Hg c); [set_solver|].
      rewrite <-Ek. apply elem_of_chans_of. rewrite dom_mproj. apply dom_hifc. split; [done|by eapply elem_of_dom_2].
    + rewrite decide_False by set_solver. rewrite !lookup_insert_ne; [done|..]; intros <-; apply Hc; simpl; set_solver.
  - (* spawn *)
    destruct Hnx as (A & _ & ->). rewrite (mproj_hifc_hfst_eq _ _ _ (hfst_hown _ _ _)). apply senv_eqv_refl.
  - (* message *)
    destruct Hnx as (S0 & x & a & m & ξ & U & S & S0' & x' & a' & m' & ξ' & U' & S' & Ξa & Ξb & Ξc &
      E1 & U1 & E2 & U2 & Hw' & La & Lb & Mc & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both N T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    rewrite !mproj_hifc_ins_restr by (rewrite ?ech_edual; done).
    rewrite (mproj_hifc_hfst_eq _ Ξc Ξ); [apply senv_eqv_refl|].
    assert (∀ e, e ∈ fends v → holds Ξb i e) as Hwb.
    { intros e0 He. apply (hlow_holds _ _ _ _ _ _ Lb), (hlow_holds _ _ _ _ _ _ La), Hw', He. }
    by rewrite (hfst_hmove _ _ _ _ _ Hwb Mc), (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La).
  - (* close *)
    destruct Hnx as (Ξa & Ξb & Ho1 & Ho2 & La & Lb & ->). apply senv_eqv_of_lookup. intros k. left.
    rewrite !lookup_mproj_hifc, !lookup_hfst. destruct (decide (ech k ∈ C ∖ {[ech o]})) as [Hc|Hc].
    + rewrite decide_True by set_solver. done.
    + destruct (decide (ech k = ech o)) as [Ek|Nk].
      * rewrite decide_True by (rewrite Ek; done). symmetry in Ek. apply ech_eq in Ek as [-> | ->].
        -- by rewrite lookup_delete_eq.
        -- rewrite lookup_delete_ne by (intros E; by apply (edual_ne o)). by rewrite lookup_delete_eq.
      * rewrite decide_False by set_solver. rewrite !lookup_delete_ne by (intros <-; apply Nk; by rewrite ?ech_edual).
        rewrite <-!lookup_hfst, (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La). done.
  - (* choice *)
    destruct Hnx as (S0 & x & a & m & S1 & S2 & S0' & x' & a' & m' & S1' & S2' & Ξa & Ξb &
      E1 & U1 & E2 & U2 & La & Lb & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both N T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    rewrite !mproj_hifc_ins_restr by (rewrite ?ech_edual; done).
    rewrite (mproj_hifc_hfst_eq _ Ξb Ξ); [apply senv_eqv_refl|].
    by rewrite (hfst_hlow _ _ _ _ Lb), (hfst_hlow _ _ _ _ La).
  - (* link *)
    destruct Hnx as (Hl & ->). pose proof (hlinkok_ne _ _ _ _ _ Hl) as Ne.
    destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hs12 & _ & _).
    assert (ech o1 ∈ C) as Hc1 by (match goal with H : ech o1 ∈ C |- _ => exact H end).
    destruct (hk_restr Hk o1 Hc1) as [_ He1']. apply elem_of_dom in He1' as [he1' E1'].
    destruct he1' as [t1 [[S1' x1'] fm1']].
    destruct (hk_dual Hk o1 i t1 S1 x S1' x1' (a1, m1) fm1' Hc1 E1 E1') as [-> Hs1].
    apply senv_eqv_of_lookup. intros k. rewrite !lookup_mproj_hifc, lookup_hfst.
    rewrite lookup_kmapr_csub by (rewrite ?dom_delete_L; first [done|set_solver]).
    destruct (decide (k = o2)) as [->|Nk2].
    + destruct (decide (ech o2 ∈ C ∖ {[ech o1]})) as [Hc|Hc].
      * left. by rewrite decide_True by set_solver.
      * destruct (decide (o2 = edual o1)) as [Eo|Eo].
        -- left. rewrite decide_True by (rewrite Eo, ech_edual; done). rewrite Eo, lookup_delete_ne by (intros E; apply (edual_ne o1); by rewrite <-E).
           by rewrite lookup_delete_eq.
        -- assert (ech o2 ≠ ech o1) as N21 by (intros E; symmetry in E; apply ech_eq in E as [E|E]; congruence).
           assert (ech o2 ∉ C) as Nc2 by (intros A; apply Hc; set_solver).
           destruct (decide (ech o2 ∈ C)) as [|_]; [done|].
           rewrite !lookup_delete_ne by (first [done|intros E; apply (edual_ne o1); by rewrite <-E]).
           right. exists S1', S2, (x‾). rewrite E1'. simpl. rewrite lookup_hfst, E2. split_and!; [done|done|].
           apply ssub_df in Hs1. apply ssub_df in Hs12. apply seqv_dual' in Hs12. rewrite dual_involutive in Hs12.
           exact (sequiv_trans _ _ _ (sequiv_sym _ _ Hs1) Hs12).
    + left. destruct (decide (k = edual o1)) as [->|Nk1].
      * rewrite (decide_True (P := ech (edual o1) ∈ C)) by (by rewrite ech_edual). by case_decide.
      * destruct (decide (k = o1)) as [->|Nk1'].
        -- rewrite lookup_delete_eq. rewrite (decide_True (P := ech o1 ∈ C)) by done. by case_decide.
        -- rewrite !lookup_delete_ne by (by apply not_eq_sym).
           destruct (decide (ech k = ech o1)) as [Ek|Nk].
           ++ symmetry in Ek. apply ech_eq in Ek as [-> | ->]; done.
           ++ rewrite (decide_ext (ech k ∈ C ∖ {[ech o1]}) (ech k ∈ C)) by set_solver. by rewrite lookup_hfst.
Qed.

(** ** The entries of the cut after a τ step of one side

    A τ step keeps the protocol, point and tickets of every entry on a
    channel of K, the cut, unless it is a link that hands a cut end the
    entry of the dual of a restricted end ([tau_shD]). *)

Lemma hcut_shD N K Ξ1 Ξ1' Ξ2 : hshD id K Ξ1 Ξ1' → hcut N K Ξ1 Ξ2 → hcut N K Ξ1' Ξ2.
Proof.
  intros Hs H o he he' Ho E1 E2. destruct (Hs o he E1 Ho) as (he0 & E0 & Q1 & Q2).
  destruct (H o he0 he' Ho E0 E2) as [M1 M2]. split; [by rewrite <-Q2|by rewrite <-Q1].
Qed.

Lemma istep_new_chan (q q' : config) i c π : istep q (EvSolo i (LNew c) π) q' → c ∈ q'.1.
Proof.
  intros Hst. inversion Hst; subst; [|simpl; set_solver].
  match goal with H : beta_lbl _ |- _ => destruct H as [Hb|Hb]; discriminate Hb end.
Qed.

Lemma tau_shD N T (q : config) Ξ ev q' Ξ' (K : gset chan) : hok N T q Ξ → istep q ev q' → ev_tau ev → hnext N ev Ξ Ξ' →
  K ## q.1 → K ## q'.1 →
  (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o2 ∉ K) → hshD id K Ξ Ξ'.
Proof.
  intros Hk Hst Hτ Hnx HK HK' Hlk.
  inversion Hst; subst; simpl in Hnx, HK', Hτ |- *; try done.
  - destruct H1 as [-> | ->]; simpl in Hnx; [subst; apply hshD_refl|exact (hshD_hlow _ _ _ _ _ _ Hnx)].
  - destruct Hnx as (S & π & m1 & m2 & _ & ->). apply hshD_insert; [simpl; set_solver|].
    apply hshD_insert; [simpl; set_solver|apply hshD_refl].
  - destruct Hnx as (A & _ & ->). apply hshD_hown.
  - destruct Hnx as (S0 & x & a & m & ξ & U & S & S0' & x' & a' & m' & ξ' & U' & S' & Ξa & Ξb & Ξc &
      E1 & U1 & E2 & U2 & Hw' & La & Lb & Mc & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both N T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    assert (∀ e, e ∈ fends v → holds Ξb i e) as Hwb.
    { intros e0 He. apply (hlow_holds _ _ _ _ _ _ Lb), (hlow_holds _ _ _ _ _ _ La), Hw', He. }
    apply hshD_insert; [simpl; set_solver|]. apply hshD_insert; [simpl; rewrite ech_edual; set_solver|].
    eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|]. eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ Lb)|].
    exact (hshD_hmove _ _ _ _ _ _ _ Hwb Mc).
  - destruct Hnx as (Ξa & Ξb & Ho1 & Ho2 & La & Lb & ->). apply hshD_delete, hshD_delete.
    eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)].
  - destruct Hnx as (S0 & x & a & m & S1 & S2 & S0' & x' & a' & m' & S1' & S2' & Ξa & Ξb &
      E1 & U1 & E2 & U2 & La & Lb & ->).
    assert (ech o ∈ C) as Ho by (apply (hk_both N T (C, M) Ξ o Hk); by eapply elem_of_dom_2).
    apply hshD_insert; [simpl; set_solver|]. apply hshD_insert; [simpl; rewrite ech_edual; set_solver|].
    eapply hshD_trans; [exact (hshD_hlow _ _ _ _ _ _ La)|exact (hshD_hlow _ _ _ _ _ _ Lb)].
  - destruct Hnx as (Hl & ->). pose proof (hlinkok_ne _ _ _ _ _ Hl) as Ne.
    assert (ech o2 ∉ K) as N2 by (exact (Hlk i _ o1 o2 eq_refl)).
    assert (ech o1 ∈ C) as Hc1 by (match goal with H : ech o1 ∈ C |- _ => exact H end).
    intros k he' E Hk'. simpl in Hk'.
    rewrite lookup_kmapr_csub in E by (rewrite ?dom_delete_L; first [done|set_solver]).
    destruct (decide (k = o2)) as [->|Nk2]; [done|].
    destruct (decide (k = edual o1)) as [->|Nk1]; [done|].
    rewrite !lookup_delete_ne in E by (intros Eq; subst; first [done|set_solver]).
    exists he'. by split_and!.
Qed.

(** A link of a restricted end o1 with a cut end o2 hands o2 the entry of
    o1‾, which makes a pair with o2‾ on the other side ([hpaired_link]). *)
Lemma hcut_link N K i o1 o2 (Ξ1 Ξ2 : held) :
  hlinkok N i o1 o2 Ξ1 → ech o1 ∉ K → ech o2 ∈ K → dom Ξ1 ## dom Ξ2 →
  (∀ o, ech o = ech o1 → o ∉ dom Ξ2) →
  (∀ o he he', ech o = ech o1 → Ξ1 !! o = Some he → Ξ1 !! edual o = Some he' → mpair N he.2 he'.2) →
  (∀ o he, (Ξ1 ∪ Ξ2) !! o = Some he → fle he.2.2.1 he.2.2.2) →
  (∀ o, ech o ∈ K → o ∈ dom Ξ1 → edual o ∈ dom Ξ2) → (∀ o, ech o ∈ K → o ∈ dom Ξ2 → edual o ∈ dom Ξ1) →
  hcut N K Ξ1 Ξ2 → hcut N K (kmapr (csub o1 o2) (delete o1 (delete o2 Ξ1))) Ξ2.
Proof.
  intros Hl N1 H2 Hdj Hn1 Hp1 Hcap Ho1 Ho2 Hc.
  destruct (hlinkok_dom _ _ _ _ _ Hl) as [D1 D2]. pose proof (hlinkok_ne _ _ _ _ _ Hl) as Ne.
  assert (ech o1 ≠ ech o2) as Nc by (intros E; apply N1; by rewrite E).
  assert (∀ o, o ∈ dom Ξ1 → o ∉ dom Ξ2) as D by (intros o A B; by apply (Hdj o)).
  assert (hlinkok N i o1 o2 (Ξ1 ∪ Ξ2)) as Hl'.
  { destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & Hl). exists S1, S2, x, a1, m1, a2, m2.
    split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|apply Hl..]. }
  assert (hpaired N (ech o1) (Ξ1 ∪ Ξ2)) as P1.
  { intros o he he' Eo E1 E2.
    apply lookup_union_Some_raw in E1 as [E1|[_ E1]]; [|exfalso; apply (Hn1 o Eo); by eapply elem_of_dom_2].
    apply lookup_union_Some_raw in E2 as [E2|[_ E2]]; [exact (Hp1 o he he' Eo E1 E2)|].
    exfalso. apply (Hn1 (edual o)); [by rewrite ech_edual|by eapply elem_of_dom_2]. }
  assert (hpaired N (ech o2) (Ξ1 ∪ Ξ2)) as P2.
  { intros o he he' Eo E1 E2. assert (ech o ∈ K) as Ho by (by rewrite Eo).
    apply lookup_union_Some_raw in E1 as [E1|[N1' E1]].
    - assert (edual o ∈ dom Ξ2) as A by (apply Ho1; [done|by eapply elem_of_dom_2]).
      rewrite lookup_union_r_held in E2 by (intros B; by apply (D _ B)). exact (Hc o he he' Ho E1 E2).
    - assert (edual o ∈ dom Ξ1) as A by (apply Ho2; [done|by eapply elem_of_dom_2]).
      apply lookup_union_Some_raw in E2 as [E2|[N2' E2]]; [|by apply not_elem_of_dom in N2'].
      apply mpair_sym. apply (Hc (edual o) he' he); [by rewrite ech_edual|done|by rewrite edual_edual]. }
  pose proof (hpaired_link N (Ξ1 ∪ Ξ2) i o1 o2 Hl' Ne Hcap P1 P2 (ech o2) (λ _ Nn, False_rect _ (Nn eq_refl))) as PL.
  rewrite kmapr_csub_frame in PL; [|by apply D|apply Hn1; by rewrite ech_edual|by apply D|done].
  set (X := kmapr (csub o1 o2) (delete o1 (delete o2 Ξ1))).
  assert (∀ k, X !! k = if decide (k = o2) then delete o1 (delete o2 Ξ1) !! edual o1
    else if decide (k = edual o1) then None else delete o1 (delete o2 Ξ1) !! k) as LX.
  { intros k. unfold X. apply lookup_kmapr_csub; [rewrite !dom_delete_L; set_solver..|done]. }
  assert (∀ k, k ∈ dom X → k = o2 ∨ k ∈ dom Ξ1) as DX.
  { intros k [v Hv]%elem_of_dom. rewrite LX in Hv. destruct (decide (k = o2)) as [->|_]; [by left|].
    destruct (decide (k = edual o1)); [done|]. right. apply lookup_delete_Some in Hv as [_ Hv].
    apply lookup_delete_Some in Hv as [_ Hv]. by eapply elem_of_dom_2. }
  intros o he he' Ho E1 E2.
  destruct (decide (ech o = ech o2)) as [Eo|Eo].
  - apply (PL o he he' Eo); [by apply lookup_union_Some_l|]. rewrite lookup_union_r_held; [done|].
    intros A. destruct (DX _ A) as [Ed|Ed].
    + apply (D o2 D2). rewrite <-Ed. by eapply elem_of_dom_2.
    + apply (D _ Ed). by eapply elem_of_dom_2.
  - rewrite LX in E1. rewrite decide_False in E1 by (intros ->; done).
    rewrite decide_False in E1 by (intros ->; apply N1; by rewrite <-ech_edual).
    rewrite !lookup_delete_ne in E1 by (intros Eq; subst; first [done|by apply N1|by apply Eo]).
    exact (Hc o he he' Ho E1 E2).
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
  - rewrite gren_id; [apply hcrel_refl|done].
Qed.

(** A τ step is a link handing a cut end a new entry, or it keeps the cut. *)
Lemma ev_link_dec (ev : event) (K : gset chan) :
  (∃ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) ∧ ech o2 ∈ K) ∨
  (∀ i os o1 o2, ev = EvSolo i (LSess (SLink os)) (PickLink o1 o2) → ech o2 ∉ K).
Proof.
  destruct ev as [i α π|i j σ|i σ]; try (right; intros; discriminate).
  destruct α as [| | | |σ]; try (right; intros; discriminate).
  destruct σ as [| | | | |os]; try (right; intros; discriminate).
  destruct π as [| |o1 o2]; try (right; intros; discriminate).
  destruct (decide (ech o2 ∈ K)) as [H|H]; [left; by exists i, os, o1, o2|right].
  intros i' os' o1' o2' E. injection E as <- <- <- <-. done.
Qed.

Section core.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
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
  Local Lemma hok1 N : cm = Some N → hok N T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok N TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut N K Ξ1 Ξ2.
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
  Local Lemma cap12 N : cm = Some N → ∀ o he, (Ξ1 ∪ Ξ2) !! o = Some he → fle he.2.2.1 he.2.2.2.
  Proof.
    intros Hcm o he E. apply lookup_union_Some_raw in E as [E|[_ E]].
    - apply (hk_cap (hok1 N Hcm) o he.2). unfold hview. by rewrite lookup_fmap, E.
    - apply (hk_cap (hok2 N Hcm) o he.2). unfold hview. by rewrite lookup_fmap, E.
  Qed.

  (** A τ step that q1 takes alone. *)
  Lemma tau_l1 ev q' :
    istep qc ev q' → ev_tau ev → ev_local q1.1 q1.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm ev qc q' (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q'.
  Proof.
    intros Hst Hτ Hloc Hfr.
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
    destruct (Ht1 ev q1' Hst1 Hτ Hg1') as (W' & Ξ1' & HW' & Hct & A).
    assert (conn Σ1 ΣC q1'.1 Σ2 ΣD q2.1) as Hcn' by (apply (conn_C1 _ _ q1.1); [done|set_solver|set_solver]).
    assert (q1'.2 ##ₘ q2r.2) as HMd'.
    { simpl. apply map_disjoint_dom. rewrite dom_fmap_L. by apply map_disjoint_dom. }
    assert (∃ Σ1' ΣC', hconn cm Ξ1' q1' Ξ2 q2r Σ1' ΣC' Σ2 ΣD ∧ chans_of ΣC' = K ∧
      htau cm ev qc (qconn q1' q2r K) (Ξ1 ∪ Ξ2) (Ξ1' ∪ Ξ2)) as (Σ1' & ΣC' & Hc' & EK & Hτ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - rewrite Hcm in Hct. simpl in Hct. rewrite E1 in Hct.
        assert (hconn cm Ξ1' q1' Ξ2 q2r Σ1 ΣC Σ2 ΣD) as Hc' by (split_and!; [done|exact E2|done|done|by rewrite Hcm]).
        exists Σ1, ΣC. split_and!; [done|done|]. rewrite Hcm.
        change (mproj (hifc (qconn q1' q2r K).1 (Ξ1' ∪ Ξ2)) = mproj (hifc qc.1 (Ξ1 ∪ Ξ2))).
        rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc'), (hc_iface _ _ _ _ _ _ _ _ _ Hm). done.
      - rewrite Hcm in Hct. simpl in Hct. pose proof (hok1 N Hcm) as Hk.
        pose proof (tau_iface N T q1 Ξ1 ev q1' Ξ1' Hk Hst1 Hτ Hct Hg1') as Hif. rewrite E1 in Hif.
        destruct (senv_eqv_split Σ1 ΣC _ (senv_eqv_sym _ _ Hif) Hd1) as (Σ1' & ΣC' & EΣ & _ & Q1 & QC).
        assert (chans_of ΣC' = K) as EK by (symmetry; by apply chans_of_conv).
        assert (hcut N K Ξ1' Ξ2) as Hcut'.
        { destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
          - simpl in Hct. destruct Hct as (Hl & ->). assert (ech o1 ∈ q1.1) as Ho1 by (by apply (Hl1 i os o1 o2)).
            apply (hcut_link N K i o1 o2 Ξ1 Ξ2); [done|set_solver|done|exact Hdis| | |exact (cap12 N Hcm)|exact one1|exact one2|exact (hcut0 N Hcm)].
            + intros o Eo Ho. destruct (ch2 o Ho) as [B|[B|B]]; rewrite Eo in B; set_solver.
            + intros o he he' Eo F1 F2. rewrite <-Eo in Ho1. split.
              * apply (hk_tsum Hk o); [done|unfold hview; by rewrite lookup_fmap, F1|unfold hview; by rewrite lookup_fmap, F2].
              * destruct he as [t [[S x] fm]], he' as [t' [[S' x'] fm']]. exact (proj2 (hk_dual Hk o t t' S x S' x' fm fm' Ho1 F1 F2)).
          - apply (hcut_shD N K Ξ1 Ξ1' Ξ2); [|exact (hcut0 N Hcm)].
            apply (tau_shD N T q1 Ξ1 ev q1' Ξ1' K Hk Hst1 Hτ Hct); [set_solver|set_solver|exact Hnl]. }
        exists Σ1', ΣC'. split_and!.
        + split_and!; [done|exact E2|done| |rewrite Hcm; simpl; by rewrite EK].
          eapply conn_conv; [exact (senv_eqv_sym _ _ Q1)|exact (senv_eqv_sym _ _ QC)|exact Hcn'].
        + done.
        + rewrite Hcm. simpl. apply hnext_frame; [done|exact Hdis| | |].
          * intros o he E Hp. destruct Hloc as [Hp1 _]. pose proof (thr2 N Hcm o he E) as Ath.
            pose proof HMd as HMd0. apply (map_disjoint_dom (q1.2) (q2.2)) in HMd0. apply (HMd0 he.1); [by apply Hp1|done].
          * intros i c π ->. pose proof (istep_new_chan _ _ _ _ _ Hst1) as Hcn.
            split; intros B; destruct (ch2 _ B) as [Z|[Z|Z]]; simpl in Z; set_solver.
          * intros i os o1 o2 -> B. pose proof (Hl1 i os o1 o2 eq_refl) as Ho1.
            destruct (ch2 _ B) as [Z|[Z|Z]]; rewrite ech_edual in Z; set_solver. }
    exists W', (Ξ1' ∪ Ξ2). split_and!; [done|exact Hτ'|]. split.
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
    istep qc ev q' → ev_tau ev → ev_local q2.1 q2.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm ev qc q' (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q'.
  Proof.
    intros Hst Hτ Hloc Hfr.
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
    assert (gren g Ξ1 = Ξ1) as EgΞ by (by apply gren_id).
    assert (fz cm Ξ1 T q1 g ∅ q1r (gren g Ξ1)) as Hfz1.
    { rewrite EgΞ. by apply fz_ren; [| | |apply fs1]. }
    assert (∀ j, ole j n → Pm κ cm j W1 Ξ1 T q1r) as HP1r.
    { intros j Hj. eapply Pm_down; [exact Hj|]. pose proof (cc_HP1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC g ∅ q1r _ Hfz1) as HP. by rewrite EgΞ in HP. }
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & Ht2 & _).
    assert (q2'.1 ## chans_of (mproj (hifc q2.1 Ξ2))) as Hg2'.
    { rewrite E2, chans_of_union, HKD. set_solver. }
    destruct (Ht2 ev q2' Hst2 Hτ Hg2') as (W' & Ξ2' & HW' & Hct & A).
    assert (conn Σ1 ΣC q1r.1 Σ2 ΣD q2'.1) as Hcn'.
    { apply conn_sym. apply (conn_C1 _ _ q2.1); [by apply conn_sym|rewrite HKD; set_solver|set_solver]. }
    assert (q1r.2 ##ₘ q2'.2) as HMd'.
    { simpl. apply map_disjoint_dom. rewrite dom_fmap_L. apply map_disjoint_dom, map_disjoint_sym, Hd'. }
    assert (∃ Σ2' ΣD', hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2' ΣD' ∧
      htau cm ev qc (qconn q1r q2' K) (Ξ1 ∪ Ξ2) (Ξ1 ∪ Ξ2')) as (Σ2' & ΣD' & Hc' & Hτ').
    { destruct (cm_cases cm) as [Hcm|[N Hcm]].
      - rewrite Hcm in Hct. simpl in Hct. rewrite E2 in Hct.
        assert (hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2 ΣD) as Hc' by (split_and!; [exact E1|done|done|done|by rewrite Hcm]).
        exists Σ2, ΣD. split; [done|]. rewrite Hcm.
        change (mproj (hifc (qconn q1r q2' K).1 (Ξ1 ∪ Ξ2')) = mproj (hifc qc.1 (Ξ1 ∪ Ξ2))).
        rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc'), (hc_iface _ _ _ _ _ _ _ _ _ Hm). done.
      - rewrite Hcm in Hct. simpl in Hct. pose proof (hok2 N Hcm) as Hk.
        pose proof (tau_iface N TUnit q2 Ξ2 ev q2' Ξ2' Hk Hst2 Hτ Hct Hg2') as Hif. rewrite E2 in Hif.
        destruct (senv_eqv_split Σ2 ΣD _ (senv_eqv_sym _ _ Hif) Hd2) as (Σ2' & ΣD' & EΣ & _ & Q2 & QD).
        assert (hcut N K Ξ2' Ξ1) as Hcut'.
        { pose proof (hcut_sym _ _ _ _ (hcut0 N Hcm)) as Hc21.
          destruct (ev_link_dec ev K) as [(i & os & o1 & o2 & -> & Ho2)|Hnl].
          - simpl in Hct. destruct Hct as (Hl & ->). assert (ech o1 ∈ q2.1) as Ho1 by (by apply (Hl2 i os o1 o2)).
            apply (hcut_link N K i o1 o2 Ξ2 Ξ1); [done|set_solver|done|apply disjoint_sym, Hdis| | | |exact one2|exact one1|exact Hc21].
            + intros o Eo Ho. destruct (ch1 o Ho) as [B|[B|B]]; rewrite Eo in B; set_solver.
            + intros o he he' Eo F1 F2. rewrite <-Eo in Ho1. split.
              * apply (hk_tsum Hk o); [done|unfold hview; by rewrite lookup_fmap, F1|unfold hview; by rewrite lookup_fmap, F2].
              * destruct he as [t [[S x] fm]], he' as [t' [[S' x'] fm']]. exact (proj2 (hk_dual Hk o t t' S x S' x' fm fm' Ho1 F1 F2)).
            + intros o he E. rewrite map_union_comm in E by (apply map_disjoint_dom, disjoint_sym, Hdis). exact (cap12 N Hcm o he E).
          - apply (hcut_shD N K Ξ2 Ξ2' Ξ1); [|exact Hc21].
            apply (tau_shD N TUnit q2 Ξ2 ev q2' Ξ2' K Hk Hst2 Hτ Hct); [set_solver|set_solver|exact Hnl]. }
        assert (hconn cm Ξ1 q1r Ξ2' q2' Σ1 ΣC Σ2' ΣD') as Hc'.
        { split_and!; [exact E1|done|done| |rewrite Hcm; by apply hcut_sym].
          apply conn_sym. eapply conn_conv; [exact (senv_eqv_sym _ _ Q2)|exact (senv_eqv_sym _ _ QD)|by apply conn_sym]. }
        exists Σ2', ΣD'. split; [done|]. rewrite Hcm. simpl.
        rewrite !(map_union_comm Ξ1) by (apply map_disjoint_dom; first [exact Hdis|exact (hc_disj _ _ _ _ _ _ _ _ _ Hc')]).
        apply hnext_frame; [done|apply disjoint_sym, Hdis| | |].
        + intros o he E Hp. destruct Hloc as [Hp1 _]. pose proof (thr1 N Hcm o he E) as Ath.
          pose proof HMd as HMd0. apply (map_disjoint_dom (q1.2) (q2.2)) in HMd0. apply (HMd0 he.1); [done|by apply Hp1].
        + intros i c π ->. pose proof (istep_new_chan _ _ _ _ _ Hst2) as Hcn.
          split; intros B; destruct (ch1 _ B) as [Z|[Z|Z]]; simpl in Z; set_solver.
        + intros i os o1 o2 -> B. pose proof (Hl2 i os o1 o2 eq_refl) as Ho1.
          destruct (ch1 _ B) as [Z|[Z|Z]]; rewrite ech_edual in Z; set_solver. }
    exists W', (Ξ1 ∪ Ξ2'). split_and!; [done|exact Hτ'|]. split.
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
