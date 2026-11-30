(** * The held ends of P at mode [Some N] in the form of the paper

    The paper shows the update of the held ends after an event
    (relation/Relation.v, [hnext]) and the obligations of P at mode
    [Some N] in a compact form. This file proves that form equal to the
    definitions the proofs use.

    - A message is the update of the offered send, selection or close of
      the sender followed by the update of the receive, branch or close
      of the receiver, with the moved ends of the send arriving at the
      receiver ([hnext_msg], [hnext_choice], [hnext_close_msg]). The
      receiver's update [hrecv_by] pays like any actor, any decrement of
      its other live ends.
    - A moved end leaves within its tickets, and a live one at a lower
      credit ([hsend_out_iff], [hmove_iff]). This is the moved-end clause
      of X8 without its disjunct.
    - Q-Recv asks the receiver's update once, before the arriving ends,
      as every other obligation does: the receiver pays like any actor
      ([mq_recv_uniform]). The conditions on the arriving ends are one
      condition on the held ends after the receive ([recv_okN]), and the
      interface equation of the clause holds of that update.
    - The payment of an actor on Ξ without the acted ends is the Rocq's
      payment on Ξ with them exempt ([hlow_minus], [hlow_minus_back]).
    - Q-Link replaces the duality of the deadlock-free instance by the
      annotated one ([ssub_dual_sdual]).
    - The interface equations of Q-Close, Q-Select, Q-Branch and Q-Link
      hold of the update ([ifc_close], [ifc_choice], [ifc_link]).

    An end is live when its protocol is not Skip ([idle]). *)

From GV Require Export compat.Fusion.

(** ** Small facts on held maps *)

Section facts.
  Implicit Types (Ξ : held).

  Lemma hlow_delete i X Ξ Ξ' k : k ∈ X ∨ (∀ he, Ξ !! k = Some he → he.1 ≠ i) ∨ Ξ !! k = None →
    hlow i X Ξ Ξ' → hlow i X (delete k Ξ) (delete k Ξ').
  Proof.
    intros _ (Hd & Hk & Hdec). split_and!.
    - by rewrite !dom_delete_L, Hd.
    - intros o he E Hc. apply lookup_delete_Some in E as [Ne E]. rewrite lookup_delete_ne by done. by apply Hk.
    - intros o en E Ho HM. apply lookup_delete_Some in E as [Ne E]. rewrite !lookup_delete_ne by done.
      by apply Hdec.
  Qed.

  Lemma hlow_insert_other i X Ξ Ξ' k he : he.1 ≠ i ∨ k ∈ X →
    hlow i X Ξ Ξ' → hlow i X (<[k := he]> Ξ) (<[k := he]> Ξ').
  Proof.
    intros Hc (Hd & Hk & Hdec). split_and!.
    - by rewrite !dom_insert_L, Hd.
    - intros o he' E Hc'. destruct (decide (o = k)) as [->|Ne].
      + rewrite lookup_insert_eq in E |- *. done.
      + rewrite lookup_insert_ne in E |- * by done. by apply Hk.
    - intros o en E Ho HM. destruct (decide (o = k)) as [->|Ne].
      + rewrite lookup_insert_eq in E. injection E as ->. exfalso. destruct Hc as [Hc|Hc]; [by simpl in Hc|by apply Ho].
      + rewrite lookup_insert_ne in E |- * by done. by apply Hdec.
  Qed.

  (** The two ends of a channel differ. *)
  Lemma edual_ne o : edual o ≠ o.
  Proof. destruct o; discriminate. Qed.
  Lemma ne_edual o : o ≠ edual o.
  Proof. destruct o; discriminate. Qed.
End facts.

Ltac dne := first [apply edual_ne|apply ne_edual|done].


(** ** A message is the update of the sender followed by that of the receiver *)

(** The update of an offered receive on o by i with the arriving entries
    Ψin: i pays on its other live ends, o goes to its next protocol and
    point and back to its tickets, and i holds the arrivals. *)
Definition hrecv_by (i : nat) (o : cend) (Ψin : menv) (Ξ Ξ' : held) : Prop :=
  ∃ S0 x a m ξ U S Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ unfoldS S0 = SSeq (SRcv ξ U) S ∧
    hlow i {[o]} Ξ Ξ1 ∧ Ξ' = <[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin).

(** The update of [hrecv] is the one of [hrecv_by] at the exact decrement. *)
Lemma hrecv_hrecv_by i o Ψin Ξ Ξ' : hrecv i o Ψin Ξ Ξ' → hrecv_by i o Ψin Ξ Ξ'.
Proof.
  intros (S0 & x & a & m & ξ & U & S & Ξ1 & E & U1 & HL & _ & ->).
  exists S0, x, a, m, ξ, U, S, Ξ1. done.
Qed.

Section msg.
  Implicit Types (Ξ : held).

  Theorem hnext_close_msg N i j o Ξ Ξ' : i ≠ j →
    hnext N (EvSync i j (SClose o)) Ξ Ξ' ↔
    ∃ Ξ1, hnext N (EvOffer i (SClose o)) Ξ Ξ1 ∧ hnext N (EvOffer j (SClose (edual o))) Ξ1 Ξ'.
  Proof.
    intros Nij. simpl. split.
    - intros (Ξa & Ξb & [eno Ho] & [ed Hd] & La & Lb & ->).
      exists (delete o Ξa). split; [exists Ξa; split_and!; [by exists eno|done|done]|].
      assert (Ξa !! edual o = Some (j, ed)) as Ha.
      { destruct La as (_ & Hk & _). apply Hk; [done|]. left. done. }
      exists (delete o Ξb). split_and!.
      + exists ed. rewrite lookup_delete_ne; [done|]. dne.
      + apply hlow_delete; [|done]. right. left. intros he E. rewrite (proj1 (proj2 La) o (i, eno) Ho (or_intror (elem_of_singleton_2 _ _ eq_refl))) in E.
        injection E as <-. simpl. exact Nij.
      + by rewrite delete_delete.
    - intros (Ξ1 & (Ξa & [eno Ho] & La & ->) & (Ξ2 & [ed Hd] & Lb & ->)).
      assert (Ξa !! o = Some (i, eno)) as Hao.
      { destruct La as (_ & Hk & _). apply Hk; [done|]. right. set_solver. }
      assert (Ξa !! edual o = Some (j, ed)) as Hd'.
      { rewrite lookup_delete_ne in Hd; [done|]. dne. }
      exists Ξa, (<[o := (i, eno)]> Ξ2). split_and!.
      + by exists eno.
      + exists ed. exact (hlow_other i j _ _ _ _ _ Nij La Hd').
      + done.
      + rewrite <-(insert_delete_id Ξa o (i, eno) Hao).
        apply hlow_insert_other; [left; done|done].
      + assert (Ξ2 !! o = None) as N2.
        { apply not_elem_of_dom. rewrite (hlow_dom _ _ _ _ Lb), dom_delete_L. set_solver. }
        rewrite delete_insert_ne by dne.
        rewrite delete_insert_eq, delete_delete. by rewrite (delete_id Ξ2 o N2).
  Qed.

  Theorem hnext_choice N i j o b Ξ Ξ' : i ≠ j →
    hnext N (EvSync i j (SSel o b)) Ξ Ξ' ↔
    ∃ Ξ1, hnext N (EvOffer i (SSel o b)) Ξ Ξ1 ∧ hnext N (EvOffer j (SBra (edual o) b)) Ξ1 Ξ'.
  Proof.
    intros Nij. simpl. split.
    - intros (S0 & x & a & m & S1 & S2 & S0' & x' & a' & m' & S1' & S2' & Ξa & Ξb & Ho & Uo & Hd & Ud & La & Lb & ->).
      exists (<[o := (i, ((bsel b S1 S2, sel_pt x b), (m, m)))]> Ξa). split.
      + exists S0, x, a, m, S1, S2, Ξa. done.
      + assert (Ξa !! edual o = Some (j, ((S0', x'), (a', m')))) as Ha.
        { destruct La as (_ & Hk & _). apply Hk; [done|]. left. done. }
        exists S0', x', a', m', S1', S2', (<[o := (i, ((bsel b S1 S2, sel_pt x b), (m, m)))]> Ξb).
        split_and!.
        * rewrite lookup_insert_ne; [done|]. dne.
        * done.
        * apply hlow_insert_other; [left; done|done].
        * apply insert_insert_ne. dne.
    - intros (Ξ1 & (S0 & x & a & m & S1 & S2 & Ξa & Ho & Uo & La & ->) &
              (S0' & x' & a' & m' & S1' & S2' & Ξ2 & Hd & Ud & Lb & ->)).
      rewrite lookup_insert_ne in Hd by dne.
      assert (Ξa !! o = Some (i, ((S0, x), (a, m)))) as Hao.
      { destruct La as (_ & Hk & _). apply Hk; [done|]. right. set_solver. }
      assert (Ξ2 !! o = Some (i, ((bsel b S1 S2, sel_pt x b), (m, m)))) as H2o.
      { destruct Lb as (_ & Hk & _). apply Hk; [apply lookup_insert_eq|]. left. done. }
      exists S0, x, a, m, S1, S2, S0', x', a', m', S1', S2', Ξa, (<[o := (i, ((S0, x), (a, m)))]> Ξ2).
      split_and!; try done.
      + exact (hlow_other i j _ _ _ _ _ Nij La Hd).
      + pose proof (hlow_insert_other j _ _ _ o (i, ((S0, x), (a, m))) (or_introl Nij) Lb) as HH.
        rewrite insert_insert_eq, (insert_id Ξa o _ Hao) in HH. exact HH.
      + rewrite (insert_insert_ne _ (edual o) o) by dne.
        rewrite insert_insert_eq. rewrite (insert_insert_ne _ o (edual o)) by dne.
        f_equal. by rewrite insert_id.
  Qed.

  (** The moved entries of a message as an environment. *)
  Definition hpart (M : gset cend) (Ξ : held) : menv := snd <$> filter (λ oe : cend * hentry, oe.1 ∈ M) Ξ.

  Lemma lookup_hpart M Ξ k : hpart M Ξ !! k = if decide (k ∈ M) then snd <$> Ξ !! k else None.
  Proof.
    unfold hpart. rewrite lookup_fmap. case_decide as Hk.
    - destruct (Ξ !! k) eqn:E; simpl.
      + by rewrite (map_lookup_filter_Some_2 _ _ _ _ E Hk).
      + by rewrite map_lookup_filter_None_2 by (by left).
    - rewrite map_lookup_filter_None_2; [done|]. right. intros he _. done.
  Qed.

  Theorem hnext_msg N i j o w Ξ Ξ' : i ≠ j →
    hnext N (EvSync i j (SSend o w)) Ξ Ξ' ↔
    ∃ Ξ1 Ψ, hnext N (EvOffer i (SSend o w)) Ξ Ξ1 ∧ hsend_out i w Ξ Ψ ∧ hrecv_by j (edual o) Ψ Ξ1 Ξ'.
  Proof.
    intros Nij. simpl. split.
    - intros (S0 & x & a & m & ξ & U & S & S0' & x' & a' & m' & ξ' & U' & S' & Ξa & Ξb & Ξc &
              Ho & Uo & Hd & Ud & Hh & La & Lb & Mv & ->).
      assert (edual o ∉ fends w) as Nd.
      { intros Hin. destruct (Hh _ Hin) as [en E]. rewrite Hd in E. injection E as E. by apply Nij. }
      assert (∀ e, e ∈ fends w → ∀ he, Ξ !! e = Some he → Ξb !! e = Some he) as Kb.
      { intros e He he E. destruct (Hh e He) as [en E']. rewrite E in E'. injection E' as ->.
        destruct Lb as (_ & Kb' & _). apply Kb'; [|left; exact Nij].
        destruct La as (_ & Ka & _). apply Ka; [done|]. right. set_solver. }
      set (Ξ1 := <[o := (i, ((S, x⁺), (m, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξa)).
      exists Ξ1, (hpart (fends w) Ξc). split_and!.
      + exists S0, x, a, m, ξ, U, S, Ξa. done.
      + split.
        * apply set_eq. intros k. rewrite elem_of_dom, lookup_hpart. case_decide as Hk.
          -- split; [done|]. intros _. destruct (Hh k Hk) as [en E].
             assert (k ∈ dom Ξc) as [he Hc]%elem_of_dom.
             { destruct Mv as (Dc & _). rewrite Dc, (hlow_dom _ _ _ _ Lb), (hlow_dom _ _ _ _ La). by eapply elem_of_dom_2. }
             rewrite Hc. by eexists.
          -- split; [intros [? ?]; done|done].
        * intros e en E He. destruct Mv as (_ & _ & Hm). destruct (Hm e en He (Kb e He _ E)) as (a1 & E1 & Ha1).
          exists a1. split; [|done]. rewrite lookup_hpart, decide_True by done. by rewrite E1.
      + assert (Ξa !! edual o = Some (j, ((S0', x'), (a', m')))) as Ha.
        { destruct La as (_ & Ka & _). apply Ka; [done|]. left. done. }
        exists S0', x', a', m', ξ', U', S', (<[o := (i, ((S, x⁺), (m, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξb)).
        split_and!.
        * subst Ξ1. rewrite lookup_insert_ne by dne. by apply map_lookup_filter_Some_2.
        * done.
        * subst Ξ1. apply hlow_insert_other; [left; done|].
          destruct Lb as (Db & Kb' & Hb). split_and!.
          -- apply set_eq. intros k. rewrite !elem_of_dom. destruct (decide (k ∈ fends w)) as [Hk|Hk].
             ++ rewrite !map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). done.
             ++ destruct (Ξb !! k) eqn:E1; destruct (Ξa !! k) eqn:E2.
                ** rewrite (map_lookup_filter_Some_2 _ _ _ _ E1), (map_lookup_filter_Some_2 _ _ _ _ E2) by done. split; eauto.
                ** exfalso. apply not_elem_of_dom in E2. apply E2. rewrite <-Db. by eapply elem_of_dom_2.
                ** exfalso. apply not_elem_of_dom in E1. apply E1. rewrite Db. by eapply elem_of_dom_2.
                ** rewrite !map_lookup_filter_None_2 by (by left). done.
          -- intros k he E Hc. apply map_lookup_filter_Some in E as [E Hk]. apply map_lookup_filter_Some_2; [|done].
             by apply Kb'.
          -- intros k en E Hk HM. apply map_lookup_filter_Some in E as [E Hkw]. simpl in Hkw.
             destruct (Hb k en E Hk HM) as [B1 B2]. split.
             ++ intros Hi. apply map_lookup_filter_Some_2; [by apply B1|done].
             ++ intros Hi. destruct (B2 Hi) as (a1 & E1 & H1). exists a1. split; [|done].
                by apply map_lookup_filter_Some_2.
        * apply map_eq. intros k.
          destruct (decide (k = o)) as [->|Nko].
          { rewrite lookup_insert_eq. symmetry. apply lookup_union_Some_raw. left.
            rewrite lookup_insert_ne by dne. by rewrite lookup_insert_eq. }
          rewrite lookup_insert_ne by done.
          destruct (decide (k = edual o)) as [->|Nkd].
          { rewrite lookup_insert_eq. symmetry. apply lookup_union_Some_raw. left. by rewrite lookup_insert_eq. }
          rewrite lookup_insert_ne by done.
          rewrite lookup_union, !lookup_insert_ne by done.
          rewrite lookup_fmap, lookup_hpart.
          destruct Mv as (Dc & Kc & Hm).
          destruct (decide (k ∈ fends w)) as [Hk|Hk].
          -- rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto).
             destruct (Hh k Hk) as [en E]. destruct (Hm k en Hk (Kb k Hk _ E)) as (a1 & E1 & _).
             rewrite E1. done.
          -- destruct (Ξb !! k) eqn:E.
             ++ rewrite (Kc k _ E Hk), (map_lookup_filter_Some_2 _ _ _ _ E) by done. done.
             ++ rewrite map_lookup_filter_None_2 by (by left).
                assert (Ξc !! k = None) as Ec.
                { apply not_elem_of_dom. rewrite Dc. by apply not_elem_of_dom. }
                by rewrite Ec.
    - intros (Ξ1 & Ψ & (S0 & x & a & m & ξ & U & S & Ξa & Ho & Uo & Hh & La & ->) & [DΨ HΨ] &
              (S0' & x' & a' & m' & ξ' & U' & S' & Ξr & Hd1 & Ud & Lr & ->)).
      assert ((edual o ∉ fends w) ∧ Ξa !! edual o = Some (j, ((S0', x'), (a', m')))) as [Nd Ha].
      { rewrite lookup_insert_ne in Hd1 by dne. apply map_lookup_filter_Some in Hd1 as [E Hk]. done. }
      assert (Ξ !! edual o = Some (j, ((S0', x'), (a', m')))) as Hd.
      { exact (hlow_other i j _ _ _ _ _ Nij La Ha). }
      assert (∀ e, e ∈ fends w → ∀ he, Ξ !! e = Some he → Ξa !! e = Some he) as Ka.
      { intros e He he E. destruct La as (_ & Ka & _). apply Ka; [done|]. right. set_solver. }
      set (Ξb := filter (λ oe : cend * hentry, oe.1 ∈ fends w ∨ oe.1 = o) Ξa ∪ Ξr).
      set (Ξc := ((λ en, (j, en)) <$> Ψ) ∪ Ξb).
      assert (∀ k, k ∈ fends w ∨ k = o → Ξb !! k = Ξa !! k) as Lb1.
      { intros k Hk. subst Ξb. rewrite lookup_union. destruct (Ξa !! k) eqn:E.
        - rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. destruct (Ξr !! k); done.
        - rewrite map_lookup_filter_None_2 by (by left). simpl.
          destruct (Ξr !! k) eqn:Er; [|done]. exfalso.
          assert (k ∈ dom Ξr) as Hr by (by eapply elem_of_dom_2).
          rewrite (hlow_dom _ _ _ _ Lr), dom_insert_L, elem_of_union, elem_of_singleton in Hr.
          destruct Hr as [->|Hr].
          + destruct La as (Dl & _). apply not_elem_of_dom in E. apply E. rewrite Dl. by eapply elem_of_dom_2.
          + apply elem_of_dom in Hr as [he Hf]. apply map_lookup_filter_Some in Hf as [Hf _]. by rewrite E in Hf. }
      assert (∀ k, k ∉ fends w → k ≠ o → Ξb !! k = Ξr !! k) as Lb2.
      { intros k Hk Hko. subst Ξb. rewrite lookup_union, map_lookup_filter_None_2; [by destruct (Ξr !! k)|].
        right. intros ? _; simpl. tauto. }
      assert (∀ k, k ∉ fends w → k ≠ o → Ξr !! k = None ↔ Ξa !! k = None) as Rr.
      { intros k Hk Hko. rewrite <-!not_elem_of_dom, (hlow_dom _ _ _ _ Lr), dom_insert_L.
        split.
        - intros Hn Ha'. apply Hn. apply elem_of_union_r. apply elem_of_dom in Ha' as [he Ha'].
          apply elem_of_dom. exists he. by apply map_lookup_filter_Some_2.
        - intros Hn Hr. apply elem_of_union in Hr as [Hr|Hr]; [set_solver|].
          apply elem_of_dom in Hr as [he Hr]. apply map_lookup_filter_Some in Hr as [Hr _].
          apply Hn. by eapply elem_of_dom_2. }
      exists S0, x, a, m, ξ, U, S, S0', x', a', m', ξ', U', S', Ξa, Ξb, Ξc. split_and!; try done.
      + (* the receiver's decrement on Ξa *)
        destruct Lr as (Dr & Kr & Hr). split_and!.
        * apply set_eq. intros k. rewrite !elem_of_dom.
          destruct (decide (k ∈ fends w ∨ k = o)) as [Hk|Hk]; [by rewrite Lb1|].
          rewrite Lb2 by tauto. split; intros [he E]; [|].
          -- destruct (Ξa !! k) eqn:Ea; [by eexists|]. apply (Rr k) in Ea; [|tauto|tauto]. by rewrite Ea in E.
          -- destruct (Ξr !! k) eqn:Er; [by eexists|]. apply (Rr k) in Er; [|tauto|tauto]. by rewrite Er in E.
        * intros k he E Hc. destruct (decide (k ∈ fends w ∨ k = o)) as [Hk|Hk]; [by rewrite Lb1|].
          rewrite Lb2 by tauto. apply Kr; [|done].
          rewrite lookup_insert_ne by (intros ?; subst; apply Hk; by right). apply map_lookup_filter_Some_2; [done|]. simpl. tauto.
        * intros k en E Hk HM. destruct (decide (k ∈ fends w ∨ k = o)) as [Hko|Hko].
          -- exfalso. destruct Hko as [Hko| ->].
             ++ destruct (Hh k Hko) as [en0 E0]. rewrite (Ka k Hko _ E0) in E. injection E as E. by apply Nij.
             ++ destruct La as (_ & Ka' & _). rewrite (Ka' o _ Ho ltac:(right; set_solver)) in E. injection E as E. by apply Nij.
          -- rewrite !Lb2 by tauto.
             assert (Ξ1' : (<[o := (i, ((S, x⁺), (m, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξa)) !! k = Some (j, en)).
             { rewrite lookup_insert_ne by (intros ?; subst; apply Hko; by right). apply map_lookup_filter_Some_2; [done|]. simpl. tauto. }
             exact (Hr k en Ξ1' Hk HM).
      + (* the moved ends *)
        split_and!.
        * subst Ξc. rewrite dom_union_L, dom_fmap_L, DΨ. apply set_eq. intros k. rewrite elem_of_union.
          split; [|tauto]. intros [Hk|Hk]; [|done].
          destruct (Hh k Hk) as [en E]. rewrite elem_of_dom, (Lb1 k (or_introl Hk)), (Ka k Hk _ E). by eexists.
        * intros k he E Hk. subst Ξc. rewrite lookup_union, lookup_fmap.
          assert (Ψ !! k = None) as Nk by (apply not_elem_of_dom; by rewrite DΨ). rewrite Nk, E. done.
        * intros k en Hk E. rewrite (Lb1 k (or_introl Hk)) in E.
          destruct (Hh k Hk) as [en0 E0]. rewrite (Ka k Hk _ E0) in E. injection E as <-.
          destruct (HΨ k en0 E0 Hk) as (a1 & E1 & H1). exists a1. split; [|done].
          subst Ξc. rewrite lookup_union, lookup_fmap, E1. simpl. destruct (Ξb !! k); done.
      + (* the result *)
        apply map_eq. intros k.
        destruct (decide (k = o)) as [->|Nko].
        { rewrite lookup_insert_eq. apply lookup_union_Some_raw. left.
          rewrite lookup_insert_ne by dne.
          destruct Lr as (_ & Kr & _). apply Kr; [apply lookup_insert_eq|]. left. done. }
        rewrite (lookup_insert_ne _ o) by done.
        destruct (decide (k = edual o)) as [->|Nkd].
        { rewrite !lookup_insert_eq. apply lookup_union_Some_raw. left. by rewrite lookup_insert_eq. }
        rewrite !lookup_insert_ne by done. subst Ξc. rewrite !lookup_union, !lookup_fmap.
        rewrite !lookup_insert_ne by done.
        destruct (decide (k ∈ fends w)) as [Hk|Hk].
        * rewrite (Lb1 k (or_introl Hk)).
          assert (Ξr !! k = None) as Nr.
          { apply not_elem_of_dom. rewrite (hlow_dom _ _ _ _ Lr), dom_insert_L, elem_of_union, elem_of_singleton.
            intros [->|Hd']; [done|]. apply elem_of_dom in Hd' as [he Hf]. apply map_lookup_filter_Some in Hf as [_ Hf].
            by apply Hf. }
          assert (is_Some (Ψ !! k)) as [p Hp] by (apply elem_of_dom; by rewrite DΨ).
          rewrite Nr, Hp. destruct (Ξa !! k); done.
        * rewrite (Lb2 k Hk Nko). assert (Ψ !! k = None) as Nk by (apply not_elem_of_dom; by rewrite DΨ).
          rewrite Nk. destruct (Ξr !! k); done.
  Qed.
End msg.

(** ** A moved end leaves within its tickets, a live one at a lower credit *)

Section moved.
  Lemma moved_iff (S : sty) a a' m : fle a m →
    ((idle S ∧ fle a' m) ∨ flt a' a) ↔ (fle a' m ∧ (¬ idle S → flt a' a)).
  Proof.
    intros Ham. split.
    - intros [[Hi Hm]|Hl].
      + split; [done|]. intros Hn. by exfalso.
      + split; [|by intros _]. apply (fle_trans _ a); [|done]. unfold flt in Hl. destruct a', a; simpl in *; lia.
    - intros [Hm Hl]. destruct (decide (idle S)) as [Hi|Hi]; [by left|]. right. by apply Hl.
  Qed.

  Theorem hsend_out_iff i w (Ξ : held) Ψ :
    (∀ e en, Ξ !! e = Some (i, en) → fle en.2.1 en.2.2) →
    hsend_out i w Ξ Ψ ↔
    dom Ψ = fends w ∧ ∀ e en, Ξ !! e = Some (i, en) → e ∈ fends w →
      ∃ a', Ψ !! e = Some (en.1, (a', en.2.2)) ∧ fle a' en.2.2 ∧ (¬ idle en.1.1 → flt a' en.2.1).
  Proof.
    intros Hcap. unfold hsend_out. split; intros [D H]; split; [done| |done|].
    - intros e en E He. destruct (H e en E He) as (a' & E' & Ha). exists a'. split; [done|].
      by apply (moved_iff en.1.1 en.2.1 a' en.2.2 (Hcap e en E)) in Ha.
    - intros e en E He. destruct (H e en E He) as (a' & E' & Hm & Ha). exists a'. split; [done|].
      apply (moved_iff en.1.1 en.2.1 a' en.2.2 (Hcap e en E)). by split.
  Qed.

  Theorem hmove_iff i j M (Ξ Ξ' : held) :
    (∀ e en, Ξ !! e = Some (i, en) → fle en.2.1 en.2.2) →
    hmove i j M Ξ Ξ' ↔
    dom Ξ' = dom Ξ ∧ (∀ o he, Ξ !! o = Some he → o ∉ M → Ξ' !! o = Some he) ∧
    ∀ o en, o ∈ M → Ξ !! o = Some (i, en) →
      ∃ a', Ξ' !! o = Some (j, (en.1, (a', en.2.2))) ∧ fle a' en.2.2 ∧ (¬ idle en.1.1 → flt a' en.2.1).
  Proof.
    intros Hcap. unfold hmove. split; intros (D & K & H); split_and!; try done.
    - intros o en Ho E. destruct (H o en Ho E) as (a' & E' & Ha). exists a'. split; [done|].
      by apply (moved_iff en.1.1 en.2.1 a' en.2.2 (Hcap o en E)) in Ha.
    - intros o en Ho E. destruct (H o en Ho E) as (a' & E' & Hm & Ha). exists a'. split; [done|].
      apply (moved_iff en.1.1 en.2.1 a' en.2.2 (Hcap o en E)). by split.
  Qed.
End moved.

(** ** Q-Link: the annotated duality of the lock-free instance implies
    the duality of the deadlock-free one, so Q-Link replaces the one by
    the other. *)
Lemma ssub_dual_sdual S1 S2 : ssub S1 (dual S2) → sdual S1 S2.
Proof.
  intros H. apply ssub_dual in H. rewrite dual_involutive in H. exact (ssub_df _ _ H).
Qed.

(** ** The payment of an actor on the ends other than those it acts on

    The paper lowers the live ends of t in Ξ ∖ o (or in the ends a send
    keeps); the Rocq lowers them in Ξ with o (and the sent ends) exempt.
    The two agree once the exempt ends are removed. *)
Lemma hlow_minus i X Ξ Ξ1 : hlow i X Ξ Ξ1 →
  hlow i ∅ (filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ) (filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ1).
Proof.
  intros (Hd & Hk & Hdec). split_and!.
  - apply set_eq. intros k. rewrite !elem_of_dom.
    destruct (decide (k ∈ X)) as [Hx|Hx].
    + rewrite !map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). done.
    + destruct (Ξ1 !! k) eqn:E1; destruct (Ξ !! k) eqn:E.
      * rewrite (map_lookup_filter_Some_2 _ _ _ _ E1), (map_lookup_filter_Some_2 _ _ _ _ E) by done. split; eauto.
      * exfalso. apply not_elem_of_dom in E. apply E. rewrite <-Hd. by eapply elem_of_dom_2.
      * exfalso. apply not_elem_of_dom in E1. apply E1. rewrite Hd. by eapply elem_of_dom_2.
      * rewrite !map_lookup_filter_None_2 by (by left). done.
  - intros k he E Hc. apply map_lookup_filter_Some in E as [E Hx]. apply map_lookup_filter_Some_2; [|done].
    apply Hk; [done|]. destruct Hc as [Hc|Hc]; [by left|set_solver].
  - intros k en E _ _. apply map_lookup_filter_Some in E as [E Hx]. simpl in Hx.
    destruct (Hdec k en E Hx ltac:(set_solver)) as [D1 D2]. split.
    + intros Hi. apply map_lookup_filter_Some_2; [by apply D1|done].
    + intros Hi. destruct (D2 Hi) as (a' & E' & Ha). exists a'. split; [|done]. by apply map_lookup_filter_Some_2.
Qed.

Lemma hlow_minus_back i X Ξ Ξ1' : X ⊆ dom Ξ →
  hlow i ∅ (filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ) Ξ1' →
  ∃ Ξ1, hlow i X Ξ Ξ1 ∧ filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ1 = Ξ1'.
Proof.
  intros HX (Hd & Hk & Hdec).
  exists (filter (λ oe : cend * hentry, oe.1 ∈ X) Ξ ∪ Ξ1').
  assert (∀ k, k ∉ X → (filter (λ oe : cend * hentry, oe.1 ∈ X) Ξ ∪ Ξ1') !! k = Ξ1' !! k) as L1.
  { intros k Hx. rewrite lookup_union, map_lookup_filter_None_2; [by destruct (Ξ1' !! k)|]. right. intros ? _. done. }
  assert (∀ k, k ∈ X → (filter (λ oe : cend * hentry, oe.1 ∈ X) Ξ ∪ Ξ1') !! k = Ξ !! k) as L2.
  { intros k Hx. rewrite lookup_union. destruct (Ξ !! k) eqn:E.
    - rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. by destruct (Ξ1' !! k).
    - rewrite map_lookup_filter_None_2 by (by left). simpl.
      assert (Ξ1' !! k = None) as N1; [|by rewrite N1].
      apply not_elem_of_dom. rewrite Hd. intros Hin. apply elem_of_dom in Hin as [he Hf].
      apply map_lookup_filter_Some in Hf as [_ Hf]. by apply Hf. }
  split; [split_and!|].
  - apply set_eq. intros k. destruct (decide (k ∈ X)) as [Hx|Hx].
    + rewrite !elem_of_dom. by rewrite L2.
    + rewrite elem_of_dom, L1 by done. rewrite <-elem_of_dom, Hd, !elem_of_dom. split.
      * intros [he Hf]. apply map_lookup_filter_Some in Hf as [Hf _]. by eexists.
      * intros [he Hf]. exists he. by apply map_lookup_filter_Some_2.
  - intros k he E Hc. destruct (decide (k ∈ X)) as [Hx|Hx]; [by rewrite L2|].
    rewrite L1 by done. apply Hk; [by apply map_lookup_filter_Some_2|]. destruct Hc as [Hc|Hc]; [by left|done].
  - intros k en E Hx _. rewrite L1 by done.
    apply (Hdec k en); [by apply map_lookup_filter_Some_2|set_solver|set_solver].
  - apply map_eq. intros k. destruct (decide (k ∈ X)) as [Hx|Hx].
    + rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto).
      symmetry. apply not_elem_of_dom. rewrite Hd. intros Hin. apply elem_of_dom in Hin as [he Hf].
      apply map_lookup_filter_Some in Hf as [_ Hf]. by apply Hf.
    + rewrite <-(L1 k Hx). destruct ((filter (λ oe : cend * hentry, oe.1 ∈ X) Ξ ∪ Ξ1') !! k) eqn:E.
      * by apply map_lookup_filter_Some_2.
      * by apply map_lookup_filter_None_2; left.
Qed.

(** ** Q-Recv: the receiver pays like any actor *)

(** The arriving ends Ψin of a receive whose receiver holds Ξ0 after its
    update: new to Ξ0, each within its tickets and the bound, and each
    whose dual end is held or arrives sits at the dual point with a dual
    protocol, the tickets of the two ends within the bound. It reads the
    whole of Ξ0; the arrivals avoid the restricted channels, so only the
    interface of Ξ0 matters. *)
Definition recv_okN (N : fuel) (Ξ0 : held) (Ψin : menv) : Prop :=
  (∀ k, k ∈ dom Ψin → k ∉ dom Ξ0) ∧
  ∀ k en, Ψin !! k = Some en → fle en.2.1 en.2.2 ∧ fle en.2.2 N ∧
    ∀ en', (hview Ξ0 ∪ Ψin) !! edual k = Some en' →
      en'.1.2 = en.1.2‾ ∧ sdual en.1.1 en'.1.1 ∧ mpair N en en'.

(** Q-Recv at mode [Some N] in the form of the other obligations: the
    receiver's update first (one decrement Ξ1 of its other live ends,
    chosen once), then every arrival Ψin the conditions admit. *)
Definition mq_recv_u (κ : ctable) (N : fuel) (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel)
    (W : world) (Ξ : held) (T : ty) (q : config) (i : nat) (o : cend) (w : expr) (q' : config) : Prop :=
  ∃ S0 x a m ξ U S Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ (ech o ∉ q.1) ∧
    unfoldS S0 = SSeq (SRcv ξ U) S ∧ hlow i {[o]} Ξ Ξ1 ∧
    ∀ j Ψin, ole (oadd j (c_take κ)) n → set_map ech (dom Ψin) ## q.1 →
      recv_okN N (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1) Ψin →
      Vl j W Ψin (payload_at ξ U x) w →
      Pl j W (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin)) T
        (q'.1 ∪ recv_back (mproj (hview (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1))) (mproj Ψin), q'.2).

Section recv.
  Implicit Types (Ξ : held).

  Lemma istep_offer_inv q i σ q' : istep q (EvOffer i σ) q' →
    ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q'.1 = q.1 ∖ sentc σ.
  Proof. intros H. inversion H; subst. simpl. do 2 eexists. split_and!; [eassumption|eassumption|done|done]. Qed.

  Lemma hlow_entry i X Ξ Ξ1 k t en : hlow i X Ξ Ξ1 → Ξ !! k = Some (t, en) →
    ∃ a', Ξ1 !! k = Some (t, (en.1, (a', en.2.2))).
  Proof.
    intros (Hd & Hk & Hdec) E. destruct (decide (t = i ∧ k ∉ X)) as [[-> Hx]|Hc].
    - destruct (Hdec k en E Hx ltac:(set_solver)) as [D1 D2]. destruct (decide (idle en.1.1)) as [Hi|Hi].
      + exists en.2.1. rewrite (D1 Hi). by destruct en as [? []].
      + destruct (D2 Hi) as (a' & E' & _). by exists a'.
    - exists en.2.1. rewrite (Hk k (t, en) E); [by destruct en as [? []]|]. simpl.
      destruct (decide (t = i)) as [->|Nt]; [right|left; done]. destruct (decide (k ∈ X)); [done|tauto].
  Qed.

  Lemma hview_lift_union (A : held) i (Ψ : menv) : hview (A ∪ ((λ en, (i, en)) <$> Ψ)) = hview A ∪ Ψ.
  Proof.
    unfold hview. rewrite map_fmap_union, <-map_fmap_compose. f_equal.
    apply map_eq. intros k. rewrite lookup_fmap. by destruct (Ψ !! k).
  Qed.

  (** The lookups the clause reads, on the interface and on the whole. *)
  Lemma recv_lookup C i o S x m Ξ Ξ1 Ψin k : hlow i {[o]} Ξ Ξ1 → ech k ∉ C →
    (<[o := (S, x⁺)]> (mproj (hifc C Ξ)) ∪ mproj Ψin) !! k =
    fst <$> (hview (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1) ∪ Ψin) !! k.
  Proof.
    intros HL Hk. rewrite !lookup_union, lookup_mproj, lookup_hview.
    destruct (decide (k = o)) as [->|Nk].
    { rewrite !lookup_insert_eq. by destruct (Ψin !! o). }
    rewrite !lookup_insert_ne by done. rewrite lookup_mproj, lookup_hifc by done.
    destruct (Ξ !! k) as [[t en]|] eqn:E.
    - destruct (hlow_entry _ _ _ _ _ _ _ HL E) as (a' & E'). rewrite E'. simpl. by destruct (Ψin !! k).
    - assert (Ξ1 !! k = None) as E1.
      { apply not_elem_of_dom. rewrite (hlow_dom _ _ _ _ HL). by apply not_elem_of_dom. }
      rewrite E1. simpl. by destruct (Ψin !! k).
  Qed.

  Lemma recv_lookup2 i o S x m Ξ Ξ1 Ψin k : hlow i {[o]} Ξ Ξ1 →
    (∀ en', (<[o := ((S, x⁺), (m, m))]> (hview Ξ) ∪ Ψin) !! k = Some en' →
       ∃ e0, (hview (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1) ∪ Ψin) !! k = Some e0 ∧ e0.1 = en'.1 ∧ e0.2.2 = en'.2.2) ∧
    (∀ e0, (hview (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1) ∪ Ψin) !! k = Some e0 →
       ∃ en', (<[o := ((S, x⁺), (m, m))]> (hview Ξ) ∪ Ψin) !! k = Some en' ∧ en'.1 = e0.1 ∧ en'.2.2 = e0.2.2).
  Proof.
    intros HL. rewrite !lookup_union, !lookup_hview.
    destruct (decide (k = o)) as [->|Nk].
    { rewrite !lookup_insert_eq. split; intros e E; destruct (Ψin !! o); simpl in E; injection E as <-; eauto. }
    rewrite !lookup_insert_ne by done. rewrite !lookup_hview.
    destruct (Ξ !! k) as [[t en]|] eqn:E.
    - destruct (hlow_entry _ _ _ _ _ _ _ HL E) as (a' & E'). rewrite E'. simpl.
      split; intros e Ee; destruct (Ψin !! k); simpl in Ee; injection Ee as <-; eexists; split_and!; reflexivity.
    - assert (Ξ1 !! k = None) as E1.
      { apply not_elem_of_dom. rewrite (hlow_dom _ _ _ _ HL). by apply not_elem_of_dom. }
      rewrite E1. simpl. split; intros e Ee; eexists; split_and!; [exact Ee|done|done|exact Ee|done|done].
  Qed.

  Lemma recv_back_whole C i o S x m Ξ Ξ1 Θ2 : hlow i {[o]} Ξ Ξ1 → set_map ech (dom Θ2) ## C →
    recv_back (mproj (hview (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1))) Θ2 =
    recv_back (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) Θ2.
  Proof.
    intros HL Hc. unfold recv_back. f_equal. apply set_eq. intros k. rewrite !elem_of_filter.
    destruct (decide (k ∈ dom Θ2)) as [Hk|Hk]; [|tauto].
    assert (ech (edual k) ∉ C) as Hk'.
    { rewrite ech_edual. intros Hin. apply (Hc (ech k)); [by apply elem_of_map_2|done]. }
    rewrite !dom_mproj, dom_hview, !dom_insert_L, dom_mproj.
    rewrite !elem_of_union, !elem_of_singleton, dom_hifc, (hlow_dom _ _ _ _ HL). tauto.
  Qed.

  (** The interface equation of the clause holds of the receiver's update. *)
  Lemma recv_ifc C i o S x m Ξ Ξ1 Ψin : hlow i {[o]} Ξ Ξ1 → ech o ∉ C →
    set_map ech (dom Ψin) ## C →
    recv_ok (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
    mproj (hifc (C ∪ recv_back (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin))
            (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin))) =
    recv_env (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin).
  Proof.
    intros HL Ho Hc [Hfresh Hdual].
    set (Σ' := <[o := (S, x⁺)]> (mproj (hifc C Ξ))).
    set (Θ2 := mproj Ψin).
    assert (∀ k, k ∈ dom Θ2 → ech k ∉ C) as HcΨ.
    { intros k Hk Hin. subst Θ2. rewrite dom_mproj in Hk. apply (Hc (ech k)); [by apply elem_of_map_2|done]. }
    assert (∀ k, k ∈ dom Σ' → ech k ∉ C) as HcΣ.
    { intros k Hk. subst Σ'. rewrite dom_insert_L, elem_of_union, elem_of_singleton, dom_mproj, dom_hifc in Hk.
      destruct Hk as [->|[Hk _]]; done. }
    assert (∀ k, ech k ∈ recv_back Σ' Θ2 ↔
              (k ∈ dom Θ2 ∧ (edual k ∈ dom Σ' ∨ edual k ∈ dom Θ2)) ∨
              (edual k ∈ dom Θ2 ∧ (k ∈ dom Σ' ∨ k ∈ dom Θ2))) as Hrb.
    { intros k. unfold recv_back. rewrite elem_of_map. setoid_rewrite elem_of_filter. split.
      - intros (k2 & Ek & Hd2 & Hm2). apply ech_eq in Ek as [<-| ->].
        + left. tauto.
        + right. rewrite edual_edual in Hd2. tauto.
      - intros [[Hm Hd]|[Hm Hd]].
        + exists k. tauto.
        + exists (edual k). rewrite ech_edual, edual_edual. tauto. }
    assert (∀ k, mproj (hifc (C ∪ recv_back Σ' Θ2)
            (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin))) !! k =
            if decide (ech k ∈ C ∪ recv_back Σ' Θ2) then None else (Σ' ∪ Θ2) !! k) as HL'.
    { intros k. rewrite lookup_mproj. case_decide as Hk.
      - by rewrite (proj2 (lookup_hifc_None _ _ _)) by (by left).
      - rewrite lookup_hifc by done. subst Σ' Θ2. rewrite (recv_lookup C i o S x m Ξ Ξ1 Ψin k HL) by set_solver.
        rewrite <-(hview_lift_union _ i Ψin), lookup_hview. done. }
    apply map_eq. intros k. rewrite HL'. unfold recv_env. rewrite !lookup_union.
    destruct (decide (k ∈ dom Θ2)) as [HkΘ|HkΘ].
    - assert (k ∉ dom Σ') as HkΣ by (subst Θ2; apply Hfresh; done).
      rewrite (map_lookup_filter_None_2 _ Σ') by (left; by apply not_elem_of_dom).
      apply elem_of_dom in HkΘ as [sx Hsx].
      rewrite (proj1 (not_elem_of_dom _ _) HkΣ), Hsx.
      case_decide as Hin.
      + rewrite map_lookup_filter_None_2; [done|]. right. intros sx' Hsx' [Hn1 Hn2]. simpl in *.
        apply elem_of_union in Hin as [Hin|Hin]; [exact (HcΨ k (elem_of_dom_2 _ _ _ Hsx) Hin)|].
        apply Hrb in Hin. destruct Hin as [[_ Hd]|[Hd _]]; tauto.
      + rewrite (map_lookup_filter_Some_2 _ _ _ _ Hsx); [done|]. simpl. split.
        * intros Hd. apply Hin. apply elem_of_union_r. apply Hrb. left. split; [by eapply elem_of_dom_2|by left].
        * intros Hd. apply Hin. apply elem_of_union_r. apply Hrb. left. split; [by eapply elem_of_dom_2|by right].
    - rewrite (map_lookup_filter_None_2 _ Θ2) by (left; by apply not_elem_of_dom).
      rewrite (proj1 (not_elem_of_dom _ _) HkΘ).
      destruct (Σ' !! k) as [sx|] eqn:Hs.
      + case_decide as Hin.
        * rewrite map_lookup_filter_None_2; [done|]. right. intros sx' Hsx' Hn. simpl in *.
          apply elem_of_union in Hin as [Hin|Hin]; [exact (HcΣ k (elem_of_dom_2 _ _ _ Hs) Hin)|].
          apply Hrb in Hin. destruct Hin as [[Hd _]|[Hd _]]; tauto.
        * rewrite (map_lookup_filter_Some_2 _ _ _ _ Hs); [done|]. simpl. intros Hd. apply Hin.
          apply elem_of_union_r. apply Hrb. right. split; [done|]. left. by eapply elem_of_dom_2.
      + rewrite map_lookup_filter_None_2 by (by left). by case_decide.
  Qed.

  Theorem mq_recv_uniform κ N n Vl W Ξ T q i o w q' :
    hok N T q Ξ → istep q (EvOffer i (SRecv o w)) q' →
    mq_recv κ (Some N) n Vl (Pm κ (Some N)) W Ξ T q i o w q' ↔
    mq_recv_u κ N n Vl (Pm κ (Some N)) W Ξ T q i o w q'.
  Proof.
    intros Hk Hst. destruct (istep_offer_inv _ _ _ _ Hst) as (e & e' & Hq & Ht & Hsub & Hq').
    simpl in Hsub, Hq'. assert (ech o ∉ q.1) as Ho by set_solver.
    assert (q'.1 = q.1) as Eq' by (rewrite Hq'; set_solver).
    assert (holds Ξ i o) as [eno Hio].
    { apply (hk_redex Hk). exists e, (SRecv o w), e'. split_and!; [done|done|]. simpl. set_solver. }
    assert (∀ k en, hview Ξ !! k = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2) as Hcap.
    { intros k en E. destruct (hk_cap Hk k en E) as (A & B & _). done. }
    assert (∀ k he, Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2) as Hcap'.
    { intros k he E. apply (Hcap k he.2). by rewrite lookup_hview, E. }
    unfold mq_recv, mq_recv_u. rewrite Eq'. simpl. split.
    - intros (S0 & x & fm & ξ & U & S & Hl & Uo & [Ξw Hw] & HR).
      apply lookup_hifc_Some in Hl as [_ [t Ht']]. rewrite Hio in Ht'. injection Ht' as <- ->.
      destruct fm as [a m].
      exists S0, x, a, m, ξ, U, S, (hlmax i {[o]} Ξ). split_and!; [done|done|done| |].
      { apply hlmax_hlow. exact (hpay_of_hlow _ _ _ _ Hw). }
      intros j Ψin Hj Hcj [Hfr Hok] HV.
      assert (hlow i {[o]} Ξ (hlmax i {[o]} Ξ)) as HL by (apply hlmax_hlow; exact (hpay_of_hlow _ _ _ _ Hw)).
      assert (recv_ok (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin)) as Hrok.
      { split.
        - intros k Hk' Hin. rewrite dom_mproj in Hk'. apply (Hfr k Hk').
          rewrite dom_insert_L, dom_mproj, elem_of_union, elem_of_singleton, dom_hifc in Hin.
          rewrite dom_insert_L, elem_of_union, elem_of_singleton, (hlow_dom _ _ _ _ HL). tauto.
        - intros k S1 y S1' y' E1 E2.
          assert (k ∈ dom Ψin) as Hkd by (rewrite <-dom_mproj; by eapply elem_of_dom_2).
          assert (ech (edual k) ∉ q.1) as Hck.
          { rewrite ech_edual. intros Hin. apply (Hcj (ech k)); [by apply elem_of_map_2|done]. }
          rewrite (recv_lookup q.1 i o S x m Ξ _ Ψin _ HL Hck) in E2.
          apply fmap_Some in E2 as (en' & E2 & Hen'). apply lookup_mproj_Some in E1 as (fm1 & E1).
          destruct (Hok k _ E1) as (_ & _ & Hd). destruct (Hd en' E2) as (Hy & Hs & _).
          rewrite <-Hen' in *. simpl in *. done. }
      rewrite (recv_back_whole q.1 i o S x m Ξ _ (mproj Ψin) HL) by (by rewrite dom_mproj).
      eapply (HR j Ψin); [done|done|exact Hrok| | |done].
      + apply (recv_ifc q.1 i o S x m Ξ _ Ψin HL Ho Hcj Hrok).
      + split_and!.
        * intros k en E. by destruct (Hok k en E) as (A & _).
        * intros k en E. by destruct (Hok k en E) as (_ & B & _).
        * intros k en en' E1 E2. destruct (Hok k en E1) as (_ & _ & Hd).
          destruct (proj1 (recv_lookup2 i o S x m Ξ _ Ψin (edual k) HL) en' E2) as (e0 & E0 & A & B).
          destruct (Hd e0 E0) as (_ & _ & Hp). exact (mpair_shape N en e0 en' A B Hp).
        * exists S0, x, a, m, ξ, U, S, (hlmax i {[o]} Ξ). done.
    - intros (S0 & x & a & m & ξ & U & S & Ξ1 & Hl & _ & Uo & HL & HU).
      exists S0, x, (a, m), ξ, U, S. split_and!.
      { apply lookup_hifc_Some. split; [done|]. by exists i. }
      { done. }
      { by exists Ξ1. }
      intros j Ψin Ξ' Hj Hcj Hrok Heq (Hmwf & Hcp & Hmr & Hrv) HV.
      destruct Hrv as (S0' & x' & a' & m' & ξ' & U' & S' & Ξd & Hl' & Uo' & _ & -> & ->).
      rewrite Hl in Hl'. injection Hl' as <- <- <- <-. rewrite Uo in Uo'. injection Uo' as <- <- <-.
      assert (recv_okN N (<[o := (i, ((S, x⁺), (m, m)))]> Ξ1) Ψin) as HokN.
      { split.
        - intros k Hk' Hin. destruct Hrok as [Hfr _]. apply (Hfr k); [by rewrite dom_mproj|].
          assert (ech k ∉ q.1) as Hck by (intros Hc'; apply (Hcj (ech k)); [by apply elem_of_map_2|done]).
          rewrite dom_insert_L, elem_of_union, elem_of_singleton, (hlow_dom _ _ _ _ HL) in Hin.
          rewrite dom_insert_L, elem_of_union, elem_of_singleton, dom_mproj, dom_hifc. tauto.
        - intros k en E. split_and!; [exact (Hmwf k en E)|exact (Hcp k en E)|].
          intros en' E2.
          assert (ech (edual k) ∉ q.1) as Hck.
          { rewrite ech_edual. intros Hin. apply (Hcj (ech k)); [apply elem_of_map_2; by eapply elem_of_dom_2|done]. }
          destruct Hrok as [_ Hd].
          assert ((<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ)) ∪ mproj Ψin) !! edual k = Some en'.1) as E2'.
          { rewrite (recv_lookup q.1 i o S x m Ξ Ξ1 Ψin _ HL Hck), E2. done. }
          assert (mproj Ψin !! k = Some en.1) as E1' by (rewrite lookup_mproj, E; done).
          destruct en as [[S1 y] fm1], en' as [[S1' y'] fm1']. simpl in *.
          destruct (Hd k S1 y S1' y' E1' E2') as [Hy Hs]. split_and!; [done|done|].
          destruct (proj2 (recv_lookup2 i o S x m Ξ Ξ1 Ψin (edual k) HL) _ E2) as (e2 & E2'' & A & B).
          eapply mpair_shape; [exact A|exact B|]. exact (Hmr k _ e2 E E2''). }
      pose proof (HU j Ψin Hj Hcj HokN HV) as HP.
      rewrite (recv_back_whole q.1 i o S x m Ξ Ξ1 (mproj Ψin) HL) in HP by (by rewrite dom_mproj).
      revert HP. apply Pm_cup. apply hcup_union, hcup_insert. exact (hlmax_max i {[o]} Ξ Ξ1 Hcap' HL).
  Qed.
End recv.

(** ** The interface equations of Q-Close, Q-Select, Q-Branch and Q-Link
    hold of the update (X4): the interface after the action is the
    interface before it, updated at the acted ends. *)
Section ifc.
  Implicit Types (Ξ : held).

  Lemma ifc_close C i o Ξ Ξ1 : hlow i {[o]} Ξ Ξ1 →
    mproj (hifc C (delete o Ξ1)) = delete o (mproj (hifc C Ξ)).
  Proof.
    intros HL. rewrite !mproj_hifc_hfst. unfold hfst at 1. rewrite fmap_delete.
    change ((λ he : hentry, he.2.1) <$> Ξ1) with (hfst Ξ1). rewrite (hfst_hlow _ _ _ _ HL).
    by rewrite map_filter_delete.
  Qed.

  Lemma ifc_choice C i o Ξ Ξ1 he : hlow i {[o]} Ξ Ξ1 → ech o ∉ C →
    mproj (hifc C (<[o := he]> Ξ1)) = <[o := he.2.1]> (mproj (hifc C Ξ)).
  Proof.
    intros HL Ho. rewrite !mproj_hifc_hfst. unfold hfst at 1. rewrite fmap_insert.
    change ((λ he : hentry, he.2.1) <$> Ξ1) with (hfst Ξ1). rewrite (hfst_hlow _ _ _ _ HL).
    by rewrite map_filter_insert_True.
  Qed.

  Lemma ifc_link C o1 o2 Ξ :
    mproj (hifc C (delete o1 (delete o2 Ξ))) = delete o1 (delete o2 (mproj (hifc C Ξ))).
  Proof. rewrite !mproj_hifc_hfst. unfold hfst. by rewrite !fmap_delete, !map_filter_delete. Qed.
End ifc.
