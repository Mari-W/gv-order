(** * The held ends of P at mode [Some N] in the form of the paper

    The paper shows the own update of an event ([hstep] in
    relation/Relation.v, fig:proc-next) and the obligations of P at mode
    [Some N] in a compact form. This file proves that form equal to the
    definitions the proofs use.

    - A synchronised close is the offered close of the sender followed by
      that of the receiver ([hnext_close_msg]). A synchronised choice is
      the selection of the sender followed by the branch of the receiver,
      each end back at a restricted entry ([hnext_choice], [hact_by]). In
      a synchronised message the sender and the receiver pay on Ξ without
      o, o‾ and the sent ends, the held sent ends go to the receiver at Θ
      within their tickets, released sent ends are carried unchecked, and
      o, o‾ take restricted entries ([hnext_msg]). The receive of
      [hrecv] is [hrecv_by] followed by [hforget] on the closed channels
      ([hrecv_hrecv_by]).
    - A moved end leaves within its tickets, and a live one at a lower
      credit ([hsend_out_iff], [hmove_iff]).
    - The payment of an actor on Ξ without the acted ends is the Rocq's
      payment on Ξ with them exempt ([hlow_minus], [hlow_minus_back]).
    - Q-Link replaces the duality of the deadlock-free instance by the
      annotated one ([ssub_dual_sdual]).
    - The interface equations of Q-Close, Q-Select, Q-Branch and Q-Link
      hold of the update ([ifc_close], [ifc_choice], [ifc_link]).
    - The two chosen environments of Q-Send open the channels
      ([ifc_send_chosen]), and the interface equation of the clause holds of
      the update through [hopen] ([send_ifc]).
    - Q-Recv names the receiver's update once, before the arrivals, and
      the arrivals pair with the held ends up to idleness ([ifc_matchesN],
      [mq_recv_u], [mq_recv_uniform]).
    - Q-Send splits all of Ξ ∖ o into the held moved ends and the rest,
      with the released ends of the value unheld ([mq_send_u],
      [mq_send_uniform]).
    - The bounds that an update leaves to P-Held at its result: the ghost
      acquisition in the form with every bound ([hacq_full],
      [hghost_full]), the tickets of a creation ([hnew_tsum]), and the
      bounds of an end acquired again at a send or a link ([hopen_cap]). *)

From GV Require Export compat.Fusion.
From GV Require Import relation.MPClosure.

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
    hlow i {[o]} Ξ Ξ1 ∧ Ξ' = <[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin).

(** The update of [hrecv] is the one of [hrecv_by], then the channels the
    receive closes forget their protocols. *)
Lemma hrecv_hrecv_by K i o Ψin Ξ Ξ' : hrecv K i o Ψin Ξ Ξ' → ∃ Ξ0, hrecv_by i o Ψin Ξ Ξ0 ∧ Ξ' = hforget K Ξ0.
Proof.
  intros (S0 & x & a & m & ξ & U & S & Ξ1 & E & U1 & HL & _ & ->).
  eexists. split; [exists S0, x, a, m, ξ, U, S, Ξ1; done|done].
Qed.

Section msg.
  Implicit Types (Ξ : held).

  Theorem hnext_close_msg C i j o Ξ Ξ' : i ≠ j →
    hstep C (EvSync i j (SClose o)) Ξ Ξ' ↔
    ∃ Ξ1, hstep C (EvOffer i (SClose o)) Ξ Ξ1 ∧ hstep C (EvOffer j (SClose (edual o))) Ξ1 Ξ'.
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

  (** The update of an action of i on o that gives o the protocol S at
      the point f x: i pays on its other live ends. *)
  Definition hact_by (i : nat) (o : cend) (S : sty) (f : point → point) (Ξ Ξ' : held) : Prop :=
    ∃ S0 x a m Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ hlow i {[o]} Ξ Ξ1 ∧
      Ξ' = <[o := (i, ((S, f x), (m.1, m)))]> Ξ1.

  (** A choice: the selection of i followed by the branch of j, the two
      ends of the restricted channel at restricted entries. *)
  Theorem hnext_choice C i j o b Ξ Ξ' : i ≠ j →
    hstep C (EvSync i j (SSel o b)) Ξ Ξ' ↔
    ∃ Ξ1, hact_by i o sres (λ x, sel_pt x b) Ξ Ξ1 ∧ hact_by j (edual o) sres (λ x, bra_pt x b) Ξ1 Ξ'.
  Proof.
    intros Nij. simpl. split.
    - intros (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ho & Hd & La & Lb & ->).
      exists (<[o := (i, ((sres, sel_pt x b), (m.1, m)))]> Ξa). split; [by exists S0, x, a, m, Ξa|].
      assert (Ξa !! edual o = Some (j, ((S0', x'), (a', m')))) as Ha.
      { destruct La as (_ & Hk & _). apply Hk; [done|]. left. done. }
      exists S0', x', a', m', (<[o := (i, ((sres, sel_pt x b), (m.1, m)))]> Ξb). split_and!.
      + rewrite lookup_insert_ne; [done|]. dne.
      + apply hlow_insert_other; [left; done|done].
      + apply insert_insert_ne. dne.
    - intros (Ξ1 & (S0 & x & a & m & Ξa & Ho & La & ->) & (S0' & x' & a' & m' & Ξ2 & Hd & Lb & ->)).
      rewrite lookup_insert_ne in Hd by dne.
      assert (Ξa !! o = Some (i, ((S0, x), (a, m)))) as Hao.
      { destruct La as (_ & Hk & _). apply Hk; [done|]. right. set_solver. }
      assert (Ξ2 !! o = Some (i, ((sres, sel_pt x b), (m.1, m)))) as H2o.
      { destruct Lb as (_ & Hk & _). apply Hk; [apply lookup_insert_eq|]. left. done. }
      exists S0, x, a, m, S0', x', a', m', Ξa, (<[o := (i, ((S0, x), (a, m)))]> Ξ2).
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

  (** A message, in the form of the paper: the sender i and the receiver
      j pay on Ξ without o, o‾ and the sent ends, the sent ends that are
      held go to j at Θ within their tickets, a live one at a lower
      credit, released sent ends are carried unchecked, and o, o‾ take
      restricted entries back at their tickets. *)
  Theorem hnext_msg C i j o w Ξ Ξ' : i ≠ j →
    hstep C (EvSync i j (SSend o w)) Ξ Ξ' ↔
    ∃ S0 x a m S0' x' a' m' Ξa Ξb Θ,
      Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ Ξ !! edual o = Some (j, ((S0', x'), (a', m'))) ∧
      (∀ e, e ∈ fends w → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C)) ∧
      hlow i ({[o]} ∪ fends w) Ξ Ξa ∧ hlow j {[edual o]} Ξa Ξb ∧
      dom Θ = fends w ∩ dom Ξ ∧
      (∀ e en, Ξ !! e = Some (i, en) → e ∈ fends w →
         ∃ a1, Θ !! e = Some (en.1, (a1, en.2.2)) ∧ (idle en.1.1 ∧ fle a1 en.2.2.1 ∨ flt a1 en.2.1)) ∧
      Ξ' = <[o := (i, ((sres, x⁺), (m.1, m)))]> (<[edual o := (j, ((sres, x'⁺), (m'.1, m')))]>
             (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξb ∪ ((λ en, (j, en)) <$> Θ))).
  Proof.
    intros Nij. simpl.
    assert (∀ Ξa Ξb, (∀ e, e ∈ fends w → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C)) →
      hlow i ({[o]} ∪ fends w) Ξ Ξa → hlow j {[edual o]} Ξa Ξb →
      ∀ e, e ∈ fends w → ∀ he, Ξ !! e = Some he → Ξb !! e = Some he) as Kb0.
    { intros Ξa Ξb Hw La Lb e He he E. destruct (Hw e He) as [[en E']|[Nd _]]; [|by apply elem_of_dom_2 in E].
      rewrite E in E'. injection E' as ->.
      destruct Lb as (_ & Kb' & _). apply Kb'; [|left; exact Nij].
      destruct La as (_ & Ka & _). apply Ka; [done|]. right. set_solver. }
    split.
    - intros (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc & Ho & Hd & Hw & La & Lb & Mv & ->).
      pose proof (Kb0 Ξa Ξb Hw La Lb) as Kb.
      pose proof (hlow_dom _ _ _ _ La) as Da. pose proof (hlow_dom _ _ _ _ Lb) as Db.
      destruct Mv as (Dc & Kc & Hm).
      exists S0, x, a, m, S0', x', a', m', Ξa, Ξb, (hpart (fends w) Ξc). split_and!; try done.
      + apply set_eq. intros k. rewrite elem_of_dom, lookup_hpart, elem_of_intersection. case_decide as Hk.
        * rewrite fmap_is_Some, <-elem_of_dom, Dc, Db, Da. tauto.
        * split; [intros [? ?]; done|tauto].
      + intros e en E He. destruct (Hm e en He (Kb e He _ E)) as (a1 & E1 & Ha1). exists a1. split; [|done].
        by rewrite lookup_hpart, decide_True, E1.
      + apply map_eq. intros k.
        destruct (decide (k = o)) as [->|Nko]; [by rewrite !lookup_insert_eq|]. rewrite !(lookup_insert_ne _ o) by done.
        destruct (decide (k = edual o)) as [->|Nkd]; [by rewrite !lookup_insert_eq|]. rewrite !lookup_insert_ne by done.
        rewrite lookup_union, lookup_fmap, lookup_hpart. destruct (decide (k ∈ fends w)) as [Hk|Hk].
        * rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto).
          destruct (Ξc !! k) as [hc|] eqn:Ec; simpl; [|done].
          assert (k ∈ dom Ξ) as Hkd by (rewrite <-Da, <-Db, <-Dc; by eapply elem_of_dom_2).
          destruct (Hw k Hk) as [[en E]|[Nd _]]; [|done].
          destruct (Hm k en Hk (Kb k Hk _ E)) as (a1 & E1 & _). rewrite E1 in Ec. by injection Ec as <-.
        * destruct (Ξb !! k) as [hb|] eqn:Eb.
          -- rewrite (Kc k hb Eb Hk), (map_lookup_filter_Some_2 _ _ _ _ Eb) by done. done.
          -- assert (Ξc !! k = None) as -> by (apply not_elem_of_dom; rewrite Dc; by apply not_elem_of_dom).
             by rewrite map_lookup_filter_None_2 by (by left).
    - intros (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Θ & Ho & Hd & Hw & La & Lb & DΘ & HΘ & ->).
      pose proof (Kb0 Ξa Ξb Hw La Lb) as Kb.
      pose proof (hlow_dom _ _ _ _ La) as Da. pose proof (hlow_dom _ _ _ _ Lb) as Db.
      set (Ξc := map_imap (λ k he, Some (if decide (k ∈ fends w) then (j, default he.2 (Θ !! k)) else he)) Ξb).
      assert (∀ k, Ξc !! k = (λ he, if decide (k ∈ fends w) then (j, default he.2 (Θ !! k)) else he) <$> Ξb !! k) as LC.
      { intros k. unfold Ξc. rewrite map_lookup_imap. by destruct (Ξb !! k). }
      exists S0, x, a, m, S0', x', a', m', Ξa, Ξb, Ξc. split_and!; try done.
      + split_and!.
        * unfold Ξc. by rewrite dom_imap_some.
        * intros k he E Hk. rewrite LC, E. simpl. by rewrite decide_False.
        * intros k en Hk E. destruct (Hw k Hk) as [[en0 E0]|[Nd _]].
          2:{ exfalso. apply Nd. rewrite <-Da, <-Db. by eapply elem_of_dom_2. }
          rewrite (Kb k Hk _ E0) in E. injection E as <-.
          destruct (HΘ k en0 E0 Hk) as (a1 & E1 & H3). exists a1. split; [|done].
          rewrite LC, (Kb k Hk _ E0). simpl. rewrite decide_True by done. by rewrite E1.
      + apply map_eq. intros k.
        destruct (decide (k = o)) as [->|Nko]; [by rewrite !lookup_insert_eq|]. rewrite !(lookup_insert_ne _ o) by done.
        destruct (decide (k = edual o)) as [->|Nkd]; [by rewrite !lookup_insert_eq|]. rewrite !lookup_insert_ne by done.
        rewrite lookup_union, lookup_fmap, LC. destruct (decide (k ∈ fends w)) as [Hk|Hk].
        * rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto).
          destruct (Ξb !! k) as [hb|] eqn:Eb; simpl.
          -- assert (k ∈ dom Θ) as [θ Eθ]%elem_of_dom.
             { rewrite DΘ, elem_of_intersection, <-Da, <-Db. split; [done|by eapply elem_of_dom_2]. }
             by rewrite Eθ.
          -- assert (Θ !! k = None) as ->; [|done]. apply not_elem_of_dom. rewrite DΘ, elem_of_intersection, <-Da, <-Db.
             intros [_ A]. apply not_elem_of_dom in Eb. done.
        * assert (Θ !! k = None) as -> by (apply not_elem_of_dom; rewrite DΘ; set_solver).
          destruct (Ξb !! k) as [hb|] eqn:Eb; simpl.
          -- by rewrite (map_lookup_filter_Some_2 _ _ _ _ Eb) by done.
          -- by rewrite map_lookup_filter_None_2 by (by left).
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

  Theorem hsend_out_iff C i w (Ξ : held) Ψ :
    (∀ e en, Ξ !! e = Some (i, en) → fle en.2.1 en.2.2.1) →
    hsend_out C i w Ξ Ψ ↔
    dom Ψ = fends w ∧ ∀ e en, Ξ !! e = Some (i, en) → e ∈ fends w →
      ∃ S a', Ψ !! e = Some ((S, en.1.2), (a', en.2.2)) ∧
        (ech e ∉ C → S = en.1.1) ∧ fle a' en.2.2.1 ∧ (¬ idle en.1.1 → flt a' en.2.1).
  Proof.
    intros Hcap. unfold hsend_out. split; intros [D H]; split; [done| |done|].
    - intros e en E He. destruct (H e en E He) as (S & a' & E' & H2 & Ha). exists S, a'.
      apply (moved_iff en.1.1 en.2.1 a' en.2.2.1 (Hcap e en E)) in Ha. tauto.
    - intros e en E He. destruct (H e en E He) as (S & a' & E' & H2 & Hm & Ha). exists S, a'.
      split_and!; [done|done|]. apply (moved_iff en.1.1 en.2.1 a' en.2.2.1 (Hcap e en E)). by split.
  Qed.

  Theorem hmove_iff i j M (Ξ Ξ' : held) :
    (∀ e en, Ξ !! e = Some (i, en) → fle en.2.1 en.2.2.1) →
    hmove i j M Ξ Ξ' ↔
    dom Ξ' = dom Ξ ∧ (∀ o he, Ξ !! o = Some he → o ∉ M → Ξ' !! o = Some he) ∧
    ∀ o en, o ∈ M → Ξ !! o = Some (i, en) →
      ∃ a', Ξ' !! o = Some (j, (en.1, (a', en.2.2))) ∧ fle a' en.2.2.1 ∧ (¬ idle en.1.1 → flt a' en.2.1).
  Proof.
    intros Hcap. unfold hmove. split; intros (D & K & H); split_and!; try done.
    - intros o en Ho E. destruct (H o en Ho E) as (a' & E' & Ha). exists a'. split; [done|].
      by apply (moved_iff en.1.1 en.2.1 a' en.2.2.1 (Hcap o en E)) in Ha.
    - intros o en Ho E. destruct (H o en Ho E) as (a' & E' & Hm & Ha). exists a'. split; [done|].
      apply (moved_iff en.1.1 en.2.1 a' en.2.2.1 (Hcap o en E)). by split.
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

Lemma hlow_minus_back i X Ξ Ξ1' :
  hlow i ∅ (filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ) Ξ1' →
  ∃ Ξ1, hlow i X Ξ Ξ1 ∧ filter (λ oe : cend * hentry, oe.1 ∉ X) Ξ1 = Ξ1'.
Proof.
  intros (Hd & Hk & Hdec).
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
    protocol, the two a pair up to idleness ([mpairi]: the tickets within
    the bound and the protocols dual up to ⊑, or both ends idle). It
    reads the whole of Ξ0; the arrivals avoid the restricted channels, so
    only the interface of Ξ0 matters. *)
Definition ifc_matchesN (Ξ0 : held) (Ψin : menv) : Prop :=
  (∀ k, k ∈ dom Ψin → k ∉ dom Ξ0) ∧
  ∀ k en, Ψin !! k = Some en → fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1 ∧
    ∀ en', (hview Ξ0 ∪ Ψin) !! edual k = Some en' →
      en'.1.2 = en.1.2‾ ∧ sdual en.1.1 en'.1.1 ∧ mpairi en en'.

(** [ifc_recvN Ξ0 Ψin K] is the condition of Q-Recv at mode [Some N]. K
    is the set of channels the arrivals close, and they match Ξ0. *)
Definition ifc_recvN (Ξ0 : held) (Ψin : menv) (K : gset chan) : Prop :=
  K = ifc_closed (mproj (hview Ξ0)) (mproj Ψin) ∧ ifc_matchesN Ξ0 Ψin.

(** Q-Recv at mode [Some N] in the form of the other obligations: the
    receiver's update Ξ0 first (one decrement Ξ1 of its other live ends,
    chosen once), then every arrival Ψin the conditions admit, and the
    channels K that the receive closes forget their protocols. *)
Definition mq_recv_u (κ : ctable) (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel)
    (W : world) (Ξ : held) (T : ty) (q : config) (i : nat) (o : cend) (w : expr) (q' : config) : Prop :=
  ∃ S0 x a m ξ U S Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ (ech o ∉ q.1) ∧
    unfoldS S0 = SSeq (SRcv ξ U) S ∧ hlow i {[o]} Ξ Ξ1 ∧
    ∀ j Ψin K, ole (oadd j (c_take κ)) n → set_map ech (dom Ψin) ## q.1 →
      ifc_recvN (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1) Ψin K →
      Vl j W Ψin (payload_at ξ U x) w →
      Pl j W (hforget K (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin))) T
        (q'.1 ∪ K, q'.2).

Section recv.
  Implicit Types (Ξ : held).

  Lemma istep_offer_inv q i σ q' : istep q (EvOffer i σ) q' →
    ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q'.1 = q.1.
  Proof. intros H. inversion H; subst. simpl. do 2 eexists. split_and!; [eassumption|eassumption|done|done]. Qed.

  (** A session step other than a link: its thread has no link redex. *)
  Lemma hf_notlink (q : config) s e σ f : q.2 !! s = Some e → tstep e (LSess σ) f → ¬ slink σ → ¬ link_at q s.
  Proof.
    intros He Hst Nl (e0 & os & f0 & He0 & Hst0). rewrite He in He0. injection He0 as <-.
    destruct (act_step _ _ _ Hst) as (a & Ha & Hoa). destruct (act_step _ _ _ Hst0) as (a' & Ha' & Hoa').
    rewrite Ha in Ha'. injection Ha' as <-. destruct (offers_link _ _ Hoa') as (b1 & b2 & -> & _).
    destruct σ; simpl in Hoa; try done.
  Qed.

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
    fst <$> (hview (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1) ∪ Ψin) !! k.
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
    (∀ en', (<[o := ((S, x⁺), (m.1, m))]> (hview Ξ) ∪ Ψin) !! k = Some en' →
       ∃ e0, (hview (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1) ∪ Ψin) !! k = Some e0 ∧ e0.1 = en'.1 ∧ e0.2.2 = en'.2.2) ∧
    (∀ e0, (hview (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1) ∪ Ψin) !! k = Some e0 →
       ∃ en', (<[o := ((S, x⁺), (m.1, m))]> (hview Ξ) ∪ Ψin) !! k = Some en' ∧ en'.1 = e0.1 ∧ en'.2.2 = e0.2.2).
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

  Lemma ifc_closed_whole C i o S x m Ξ Ξ1 Θ2 : hlow i {[o]} Ξ Ξ1 → set_map ech (dom Θ2) ## C →
    ifc_closed (mproj (hview (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1))) Θ2 =
    ifc_closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) Θ2.
  Proof.
    intros HL Hc. unfold ifc_closed. f_equal. apply set_eq. intros k. rewrite !elem_of_filter.
    destruct (decide (k ∈ dom Θ2)) as [Hk|Hk]; [|tauto].
    assert (ech (edual k) ∉ C) as Hk'.
    { rewrite ech_edual. intros Hin. apply (Hc (ech k)); [by apply elem_of_map_2|done]. }
    rewrite !dom_mproj, dom_hview, !dom_insert_L, dom_mproj.
    rewrite !elem_of_union, !elem_of_singleton, dom_hifc, (hlow_dom _ _ _ _ HL). tauto.
  Qed.

  (** The interface equation of the clause holds of the receiver's update. *)
  Lemma recv_ifc C i o S x m Ξ Ξ1 Ψin : hlow i {[o]} Ξ Ξ1 → ech o ∉ C →
    set_map ech (dom Ψin) ## C →
    ifc_matches (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin) →
    mproj (hifc (C ∪ ifc_closed (<[o := (S, x⁺)]> (mproj (hifc C Ξ))) (mproj Ψin))
            (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin))) =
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
    assert (∀ k, ech k ∈ ifc_closed Σ' Θ2 ↔
              (k ∈ dom Θ2 ∧ (edual k ∈ dom Σ' ∨ edual k ∈ dom Θ2)) ∨
              (edual k ∈ dom Θ2 ∧ (k ∈ dom Σ' ∨ k ∈ dom Θ2))) as Hrb.
    { intros k. unfold ifc_closed. rewrite elem_of_map. setoid_rewrite elem_of_filter. split.
      - intros (k2 & Ek & Hd2 & Hm2). apply ech_eq in Ek as [<-| ->].
        + left. tauto.
        + right. rewrite edual_edual in Hd2. tauto.
      - intros [[Hm Hd]|[Hm Hd]].
        + exists k. tauto.
        + exists (edual k). rewrite ech_edual, edual_edual. tauto. }
    assert (∀ k, mproj (hifc (C ∪ ifc_closed Σ' Θ2)
            (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin))) !! k =
            if decide (ech k ∈ C ∪ ifc_closed Σ' Θ2) then None else (Σ' ∪ Θ2) !! k) as HL'.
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

  Theorem mq_recv_uniform κ n Vl W Ξ T q i o w q' :
    hok T q Ξ → istep q (EvOffer i (SRecv o w)) q' →
    mq_recv κ (Some (Some tt)) n Vl (Pm κ (Some (Some tt))) W Ξ T q i o w q' ↔
    mq_recv_u κ n Vl (Pm κ (Some (Some tt))) W Ξ T q i o w q'.
  Proof.
    intros Hk Hst. destruct (istep_offer_inv _ _ _ _ Hst) as (e & e' & Hq & Ht & Hsub & Hq').
    simpl in Hsub, Hq'. assert (ech o ∉ q.1) as Ho by set_solver.
    assert (q'.1 = q.1) as Eq' by (rewrite Hq'; set_solver).
    assert (holds Ξ i o) as [eno Hio].
    { assert (waits q i o) as Hw by (exists e, (SRecv o w), e'; split_and!; [done|done|simpl; set_solver]).
      exact (hk_redex Hk i o Hw (or_intror (hf_notlink q i e (SRecv o w) e' Hq Ht (λ H, H)))). }
    assert (∀ k en, hview Ξ !! k = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2.1) as Hcap.
    { intros k en E. destruct (hk_cap Hk k en E) as (A & B & _). done. }
    assert (∀ k he, Ξ !! k = Some he → is_Some he.2.2.1 ∧ fle he.2.2.1 he.2.2.2.1) as Hcap'.
    { intros k he E. apply (Hcap k he.2). by rewrite lookup_hview, E. }
    unfold mq_recv, mq_recv_u. rewrite Eq'. simpl. split.
    - intros (S0 & x & fm & ξ & U & S & Hl & Uo & [Ξw Hw] & HR).
      apply lookup_hifc_Some in Hl as [_ [t Ht']]. rewrite Hio in Ht'. injection Ht' as <- ->.
      destruct fm as [a m].
      exists S0, x, a, m, ξ, U, S, (hlmax i {[o]} Ξ). split_and!; [done|done|done| |].
      { apply hlmax_hlow. exact (hpay_of_hlow _ _ _ _ Hw). }
      intros j Ψin K Hj Hcj [-> [Hfr Hok]] HV.
      assert (hlow i {[o]} Ξ (hlmax i {[o]} Ξ)) as HL by (apply hlmax_hlow; exact (hpay_of_hlow _ _ _ _ Hw)).
      assert (ifc_matches (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin)) as Hrok.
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
      rewrite (ifc_closed_whole q.1 i o S x m Ξ _ (mproj Ψin) HL) by (by rewrite dom_mproj).
      eapply (HR j Ψin _ (ifc_closed (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin)));
        [done|done|split; [reflexivity|exact Hrok]| | |done].
      + rewrite hifc_hforget by set_solver. apply (recv_ifc q.1 i o S x m Ξ _ Ψin HL Ho Hcj Hrok).
      + split_and!.
        * intros k en E. by destruct (Hok k en E) as (A & _).
        * intros k en E. by destruct (Hok k en E) as (_ & B & _).
        * intros k en en' E1 E2. destruct (Hok k en E1) as (_ & _ & Hd).
          destruct (proj1 (recv_lookup2 i o S x m Ξ _ Ψin (edual k) HL) en' E2) as (e0 & E0 & A & B).
          destruct (Hd e0 E0) as (_ & _ & Hp). exact (mpairi_shape en e0 en en' eq_refl A eq_refl B Hp).
        * exists S0, x, a, m, ξ, U, S, (hlmax i {[o]} Ξ). split_and!; [done|done|exact HL|done|done].
    - intros (S0 & x & a & m & ξ & U & S & Ξ1 & Hl & _ & Uo & HL & HU).
      exists S0, x, (a, m), ξ, U, S. split_and!.
      { apply lookup_hifc_Some. split; [done|]. by exists i. }
      { done. }
      { by exists Ξ1. }
      intros j Ψin Ξ' K Hj Hcj [-> Hrok] Heq (Hmwf & Hcp & Hmr & Hrv) HV.
      destruct Hrv as (S0' & x' & a' & m' & ξ' & U' & S' & Ξd & Hl' & Uo' & _ & -> & ->).
      rewrite Hl in Hl'. injection Hl' as <- <- <- <-. rewrite Uo in Uo'. injection Uo' as <- <- <-.
      assert (ifc_matchesN (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1) Ψin) as HokN.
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
          exact (mpairi_shape _ _ _ _ eq_refl A eq_refl B (Hmr k _ e2 E E2'')). }
      pose proof (HU j Ψin (ifc_closed (mproj (hview (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1))) (mproj Ψin))
                    Hj Hcj (conj eq_refl HokN) HV) as HP.
      rewrite (ifc_closed_whole q.1 i o S x m Ξ Ξ1 (mproj Ψin) HL) in HP by (by rewrite dom_mproj).
      revert HP. apply Pm_cup. apply hcup_hforget, hcup_union, hcup_insert. exact (hlmax_max i {[o]} Ξ Ξ1 Hcap' HL).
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


(** ** Q-Send: the paper splits all of Ξ ∖ o

    The paper splits Ξ ∖ o at a send into the moved ends Ξ_v of the
    sender and the rest Ξ_r. The moved ends leave at Θ' ≤ Ξ_v − 1, and
    the sender pays on the rest, Ξ_r' ≤ Ξ_r −_t 1. [mq_send] is generic
    over the mode, and at mode None it only sees the interface, so it
    splits the interface into Ψv and Ψr and reads the moved ends on
    restricted channels through Θe. At mode [Some N], under [hok] and
    the step, the two agree ([mq_send_uniform]), and the interface
    equation of the clause holds of the update ([send_ifc]). The paper
    form fixes the ends of the payload, so the positive level of
    [mq_send_uniform] is no longer used; it stays in the statement. *)

(** Θ' ≤ Θ − 1 at chosen protocols: each held moved end of Ψ keeps its
    point and tickets in Ψ', an end of a channel of C takes a chosen
    protocol and any other end keeps its protocol, and each leaves within
    its tickets, a live one at a lower credit. *)
Definition mlow (C : gset chan) (Ψ Ψ' : menv) : Prop :=
  ∀ e en, Ψ !! e = Some en →
    ∃ S a', Ψ' !! e = Some ((S, en.1.2), (a', en.2.2)) ∧
      (ech e ∉ C → S = en.1.1) ∧ fle a' en.2.2.1 ∧ (¬ idle en.1.1 → flt a' en.2.1).

(** The entries of Ψ on the channels C, as an environment. *)
Definition mrestr (C : gset chan) (Ψ : menv) : senv := mproj (filter (λ oe : cend * mentry, ech oe.1 ∈ C) Ψ).

(** The moved ends of a send on restricted channels, and the ends of
    those channels that stay, at their protocols and points in Ξ. *)
Definition sent_restr (C : gset chan) (w : expr) (Ξ : held) : senv :=
  mproj (filter (λ oe : cend * mentry, oe.1 ∈ fends w ∧ ech oe.1 ∈ C) (hview Ξ)).
Definition sent_duals (C : gset chan) (w : expr) (Ξ : held) : senv :=
  mproj (filter (λ oe : cend * mentry, ech oe.1 ∈ C ∧ oe.1 ∉ fends w ∧ edual oe.1 ∈ fends w) (hview Ξ)).

(** Q-Send at mode [Some N] in the form of the paper. Ξ ∖ o is the held
    moved ends Ψv of i and the rest Ξr, and an end of w outside Ψv is
    released: unheld and on a restricted channel. The payload Ψv' has
    exactly the ends of w, Ψv' ≤ Ψv − 1 at chosen protocols ([mlow]), and
    Θe is its part on restricted channels. i pays on the rest, Ξr1 ≤ Ξr
    −_t 1, and Ξr' opens the restricted channels of w ([hopen]: a held
    end that stays takes a protocol, a released channel whose end stays
    comes back with that end idle), Σe the ends that stay. Θe and Σe open
    the channels and are dual up to ⊑. A held sent end of a restricted
    channel and its dual have tickets within N. A released sent end has
    its credit within its tickets within N, and two released ends of one
    channel sent together make a pair up to idleness ([mpairi]). *)
Definition mq_send_u (κ : ctable) (n : Ix) (Vl : Ix → mvrel) (VN : mvrel) (Pl : Ix → mprel)
    (X : mprel) (W : world) (Ξ : held) (T : ty) (q : config) (i : nat) (o : cend) (w : expr) (q' : config) : Prop :=
  ∃ S0 x a m ξ U S Ψv Ξr Ψv' Ξr1 Ξr' Θe Σe, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ (ech o ∉ q.1) ∧
    unfoldS S0 = SSeq (SSnd ξ U) S ∧
    dom Ψv ## dom Ξr ∧ delete o Ξ = ((λ en, (i, en)) <$> Ψv) ∪ Ξr ∧
    (∀ e, e ∈ fends w → e ∉ dom Ψv → e ∉ dom Ξr ∧ ech e ∈ q.1) ∧
    dom Ψv' = fends w ∧ mlow q.1 Ψv Ψv' ∧ hlow i ∅ Ξr Ξr1 ∧ hopen q.1 w Ξr1 Ξr' ∧
    Θe = mrestr q.1 Ψv' ∧ Σe = sent_duals q.1 w Ξr' ∧ ifc_send (mproj (hifc q.1 Ξ)) Σe Θe ∧
    (∀ e S y S' y', Θe !! e = Some (S, y) → (Σe ∪ Θe) !! edual e = Some (S', y') → ssub (dual S) S') ∧
    (∀ e en en', ech e ∈ q.1 → e ∈ dom Ψv → Ψv' !! e = Some en → (hview Ξr' ∪ Ψv') !! edual e = Some en' →
       tpair en.2.2 en'.2.2) ∧
    (∀ e en, ech e ∈ q.1 → e ∉ dom Ψv → Ψv' !! e = Some en → fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1) ∧
    (∀ e en en', ech e ∈ q.1 → e ∉ dom Ψv → Ψv' !! e = Some en → Ψv' !! edual e = Some en' → mpairi en en') ∧
    mat_cost_V n (c_give κ) Vl VN W Ψv' (payload_at ξ U x) w ∧
    mat_cost_P n (c_give κ) Pl X W (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξr') T (sscope q' Θe).

Section send.
  Implicit Types (Ξ : held).

  Lemma ech_fchans k w : ech k ∈ fchans w ↔ k ∈ fends w ∨ edual k ∈ fends w.
  Proof.
    rewrite elem_of_fchans. split.
    - intros (o' & Ho' & E). apply ech_eq in E as [<-| ->]; [by left|]. right. by rewrite edual_edual.
    - intros [H|H]; [by exists k|]. exists (edual k). by rewrite ech_edual.
  Qed.

  Lemma lookup_sent_restr C w Ξ k :
    sent_restr C w Ξ !! k = if decide (k ∈ fends w ∧ ech k ∈ C) then hfst Ξ !! k else None.
  Proof.
    unfold sent_restr. rewrite lookup_mproj, lookup_hfst. case_decide as Hk.
    - destruct (hview Ξ !! k) as [en|] eqn:E.
      + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. rewrite lookup_hview in E.
        destruct (Ξ !! k); simpl in *; [by injection E as <-|done].
      + rewrite map_lookup_filter_None_2 by (by left). rewrite lookup_hview in E. by destruct (Ξ !! k).
    - rewrite map_lookup_filter_None_2; [done|]. right. intros ? _ Hp. exact (Hk Hp).
  Qed.

  Lemma lookup_sent_duals C w Ξ k :
    sent_duals C w Ξ !! k =
      if decide (ech k ∈ C ∧ k ∉ fends w ∧ edual k ∈ fends w) then hfst Ξ !! k else None.
  Proof.
    unfold sent_duals. rewrite lookup_mproj, lookup_hfst. case_decide as Hk.
    - destruct (hview Ξ !! k) as [en|] eqn:E.
      + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. rewrite lookup_hview in E.
        destruct (Ξ !! k); simpl in *; [by injection E as <-|done].
      + rewrite map_lookup_filter_None_2 by (by left). rewrite lookup_hview in E. by destruct (Ξ !! k).
    - rewrite map_lookup_filter_None_2; [done|]. right. intros ? _ Hp. exact (Hk Hp).
  Qed.

  Lemma is_Some_hfst Ξ k : is_Some (hfst Ξ !! k) ↔ k ∈ dom Ξ.
  Proof.
    rewrite lookup_hfst, elem_of_dom. split; intros [he E].
    - apply fmap_Some in E as (he' & E & _). by eexists.
    - rewrite E. by eexists.
  Qed.

  Lemma dom_sent_restr C w Ξ k : k ∈ dom (sent_restr C w Ξ) ↔ (k ∈ fends w ∧ ech k ∈ C) ∧ k ∈ dom Ξ.
  Proof.
    rewrite elem_of_dom, lookup_sent_restr. case_decide as Hk.
    - rewrite is_Some_hfst. tauto.
    - split; [intros [? ?]; discriminate|tauto].
  Qed.

  Lemma dom_sent_duals C w Ξ k :
    k ∈ dom (sent_duals C w Ξ) ↔ (ech k ∈ C ∧ k ∉ fends w ∧ edual k ∈ fends w) ∧ k ∈ dom Ξ.
  Proof.
    rewrite elem_of_dom, lookup_sent_duals. case_decide as Hk.
    - rewrite is_Some_hfst. tauto.
    - split; [intros [? ?]; discriminate|tauto].
  Qed.

  (** Two chosen environments for the moved ends Θe of the restricted
      channels and the ends Σe of those channels that stay, at the points
      of Ξ and dual up to ⊑, open those channels, by [hk_restr] and
      [hk_dual]. *)
  Lemma ifc_send_chosen T q Ξ w Θe Σe : hok T q Ξ → fends w ⊆ dom Ξ →
    (∀ k, k ∈ dom Θe ↔ k ∈ fends w ∧ ech k ∈ q.1) →
    (∀ k, k ∈ dom Σe ↔ ech k ∈ q.1 ∧ k ∉ fends w ∧ edual k ∈ fends w) →
    (∀ k S y, (Σe ∪ Θe) !! k = Some (S, y) → ∃ he, Ξ !! k = Some he ∧ he.2.1.2 = y) →
    (∀ e S y S' y', Θe !! e = Some (S, y) → (Σe ∪ Θe) !! edual e = Some (S', y') → ssub (dual S) S') →
    ifc_send (mproj (hifc q.1 Ξ)) Σe Θe.
  Proof.
    intros Hk Hw DΘ DΣ Hpt Hdu. split_and!.
    - intros k Hk'. apply DΘ in Hk'. rewrite !dom_mproj, !dom_hifc, ech_edual. tauto.
    - intros k. rewrite DΣ, !DΘ, ech_edual. tauto.
    - intros k S y E.
      assert (k ∈ dom Θe) as Hkd by (by eapply elem_of_dom_2). apply DΘ in Hkd as [Hkw Hc].
      assert (edual k ∈ dom (Σe ∪ Θe)) as [[S' y'] E']%elem_of_dom.
      { rewrite dom_union_L, elem_of_union, DΣ, DΘ, ech_edual, edual_edual. destruct (decide (edual k ∈ fends w)); tauto. }
      exists S'. destruct (Hpt k S y ltac:(apply lookup_union_Some_raw; right; split; [apply not_elem_of_dom; rewrite DΣ; tauto|exact E]))
        as ([t [[S1 y1] fm]] & Ek & Ey). simpl in Ey. subst y1.
      destruct (Hpt (edual k) S' y' E') as ([t' [[S2 y2] fm']] & Ek' & Ey'). simpl in Ey'. subst y2.
      pose proof (hk_dual Hk k t t' S1 y S2 y' fm fm' Hc Ek Ek') as Hy. rewrite <-Hy. split; [done|].
      unfold sdual, seqv. apply sequiv_sym. exact (ssub_df _ _ (Hdu k S y S' y' E E')).
  Qed.

  (** The interface equation of Q-Send holds of the update: after the
      send the interface is the rest Ψr of the interface, the ends that
      stay of the restricted channels the send opens, and o at its next
      protocol and point. *)
  Lemma send_ifc C i o S x m w Ξ Ξ1 Ξ2 Ψv Ψr : ech o ∉ C →
    hlow i ({[o]} ∪ fends w) Ξ Ξ1 → hopen C w Ξ1 Ξ2 →
    Ψv ##ₘ Ψr → delete o (hifc C Ξ) = Ψv ∪ Ψr → (∀ k, k ∈ dom Ψv ↔ k ∈ fends w ∧ ech k ∉ C) →
    mproj (hifc (C ∖ fchans w)
      (<[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξ2))) =
      <[o := (S, x⁺)]> (mproj Ψr ∪ sent_duals C w Ξ2).
  Proof.
    intros Ho HL Hq Hdj Hsp HdΨ.
    assert (∀ k, ech k ∉ C → hfst Ξ2 !! k = hfst Ξ !! k) as HF2.
    { intros k Hk. rewrite <-(hfst_hlow _ _ _ _ HL), !lookup_hfst. by rewrite (hopen_out _ _ _ _ k Hq Hk). }
    apply map_eq. intros k.
    rewrite lookup_mproj_hifc.
    destruct (decide (k = o)) as [->|Nk].
    { rewrite decide_False by (rewrite elem_of_difference; tauto).
      by rewrite lookup_hfst, !lookup_insert_eq. }
    rewrite (lookup_insert_ne _ o k) by done. rewrite lookup_hfst, lookup_insert_ne by done.
    assert ((λ he : hentry, he.2.1) <$> filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξ2 !! k =
              if decide (k ∈ fends w) then None else hfst Ξ2 !! k) as Hf.
    { case_decide as Hw.
      - rewrite map_lookup_filter_None_2; [done|]. right. intros ? _ Hp. exact (Hp Hw).
      - rewrite lookup_hfst.
        destruct (Ξ2 !! k) eqn:E.
        + by rewrite (map_lookup_filter_Some_2 _ _ _ _ E).
        + by rewrite map_lookup_filter_None_2 by (by left). }
    rewrite Hf. clear Hf.
    pose proof (f_equal (.!! k) Hsp) as Ek. simpl in Ek. rewrite lookup_delete_ne in Ek by done.
    assert (ech k ∈ C ∨ k ∈ fends w → Ψr !! k = None) as HΨ1.
    { intros Hc. destruct (Ψr !! k) as [en|] eqn:Er; [|done]. exfalso.
      destruct (decide (ech k ∈ C)) as [Hc'|Hc'].
      - rewrite (proj2 (lookup_hifc_None _ _ _) (or_introl Hc')) in Ek.
        symmetry in Ek. apply lookup_union_None in Ek as [_ Ek]. by rewrite Er in Ek.
      - destruct Hc as [Hc|Hw]; [done|].
        destruct (proj1 (elem_of_dom Ψv k) (proj2 (HdΨ k) (conj Hw Hc'))) as [ev Ev].
        exact (proj1 (map_disjoint_spec Ψv Ψr) Hdj k _ _ Ev Er). }
    assert (ech k ∉ C → k ∉ fends w → Ψr !! k = snd <$> Ξ !! k) as HΨ2.
    { intros Hc Hw. assert (Ψv !! k = None) as Ev.
      { apply not_elem_of_dom. rewrite HdΨ. tauto. }
      rewrite lookup_union_r in Ek by done. rewrite <-Ek. by apply lookup_hifc. }
    destruct (decide (ech k ∈ C)) as [Hc|Hc].
    - rewrite lookup_union_r by (by rewrite lookup_mproj, HΨ1 by tauto).
      rewrite lookup_sent_duals. pose proof (ech_fchans k w) as Hf.
      repeat case_decide; try done; exfalso; repeat rewrite elem_of_difference in *; tauto.
    - rewrite lookup_union_l by (rewrite lookup_sent_duals, decide_False; [done|tauto]).
      rewrite decide_False by (rewrite elem_of_difference; tauto).
      rewrite lookup_mproj, HF2 by done. rewrite lookup_hfst. case_decide as Hw.
      + by rewrite HΨ1 by tauto.
      + rewrite HΨ2 by done. by destruct (Ξ !! k).
  Qed.

  Lemma filter_minus_delete o (M : gset cend) Ξ :
    filter (λ oe : cend * hentry, oe.1 ∉ {[o]} ∪ M) Ξ = filter (λ oe : cend * hentry, oe.1 ∉ M) (delete o Ξ).
  Proof.
    apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk].
    - rewrite !map_lookup_filter_None_2; [done|left; apply lookup_delete_eq|].
      right. intros ? _ Hp. apply Hp. set_solver.
    - destruct (decide (k ∈ M)) as [Hm|Hm].
      + rewrite !map_lookup_filter_None_2; [done|right; intros ? _ Hp; exact (Hp Hm)|].
        right. intros ? _ Hp. apply Hp. set_solver.
      + destruct (Ξ !! k) as [he|] eqn:E.
        * assert (delete o Ξ !! k = Some he) as E' by (by rewrite lookup_delete_ne).
          rewrite (map_lookup_filter_Some_2 _ _ _ _ E), (map_lookup_filter_Some_2 _ _ _ _ E'); [done|done|].
          simpl. set_solver.
        * assert (delete o Ξ !! k = None) as E' by (by rewrite lookup_delete_ne).
          rewrite !map_lookup_filter_None_2; [done|by left|by left].
  Qed.

  Lemma lookup_filter_notin (M : gset cend) Ξ k : k ∉ M → filter (λ oe : cend * hentry, oe.1 ∉ M) Ξ !! k = Ξ !! k.
  Proof.
    intros Hk. destruct (Ξ !! k) as [he|] eqn:E.
    - by apply map_lookup_filter_Some_2.
    - apply map_lookup_filter_None_2. by left.
  Qed.

  Lemma lookup_filter_delete_ne (M : gset cend) Ξ o k : k ≠ o →
    filter (λ oe : cend * hentry, oe.1 ∉ M) (delete o Ξ) !! k = filter (λ oe : cend * hentry, oe.1 ∉ M) Ξ !! k.
  Proof.
    intros Nk. destruct (decide (k ∈ M)) as [Hm|Hm].
    - rewrite !map_lookup_filter_None_2; [done|right; intros ? _ Hp; exact (Hp Hm)|right; intros ? _ Hp; exact (Hp Hm)].
    - rewrite !lookup_filter_notin by done. by rewrite lookup_delete_ne.
  Qed.

  Lemma sent_duals_ext C w (A B : held) o : ech o ∉ C →
    (∀ k, k ≠ o → k ∉ fends w → A !! k = B !! k) → sent_duals C w A = sent_duals C w B.
  Proof.
    intros Ho H. apply map_eq. intros k. rewrite !lookup_sent_duals. case_decide as Hk; [|done].
    rewrite !lookup_hfst, H; [done| |tauto]. intros ->. tauto.
  Qed.

  (** [hopen] commutes with removing keys. *)
  Lemma hopen_filter C w (M : gset cend) (A B : held) : hopen C w A B →
    hopen C w (filter (λ oe : cend * hentry, oe.1 ∉ M) A) (filter (λ oe : cend * hentry, oe.1 ∉ M) B).
  Proof.
    intros [H1 H2]. split.
    - intros k he E. apply map_lookup_filter_Some in E as [E Hk]. destruct (H1 k he E) as (S1 & E' & HS).
      exists S1. split; [by apply map_lookup_filter_Some_2|done].
    - intros k he' E E0. apply map_lookup_filter_Some in E as [E Hk]. apply (H2 k he' E).
      destruct (A !! k) as [he|] eqn:Ea; [|done]. exfalso.
      rewrite (map_lookup_filter_Some_2 _ _ _ _ Ea) in E0 by done. discriminate.
  Qed.

  Theorem mq_send_uniform κ n W Ξ T q i o w q' X : olt ozero n →
    hok T q Ξ → istep q (EvOffer i (SSend o w)) q' →
    mq_send κ (Some (Some tt)) n (Vm κ (Some (Some tt))) (Pm κ (Some (Some tt))) (Vm κ (Some (Some tt)) n) X W Ξ T q i o w q' ↔
    mq_send_u κ n (Vm κ (Some (Some tt))) (Vm κ (Some (Some tt)) n) (Pm κ (Some (Some tt))) X W Ξ T q i o w q'.
  Proof.
    intros _ Hk Hst. destruct (istep_offer_inv _ _ _ _ Hst) as (e & e' & Hq & Ht & Hsub & Hq').
    simpl in Hsub, Hq'. assert (ech o ∉ q.1) as Ho by set_solver.
    assert (∀ k en, Ξ !! k = Some (i, en) → fle en.2.1 en.2.2.1) as Hcap.
    { intros k en E. destruct (hk_cap Hk k en) as (_ & B & _); [by rewrite lookup_hview, E|done]. }
    unfold mq_send, mq_send_u. simpl. split.
    - intros (S0 & x & fm & ξ & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & Hl & Uo & Hdj & Hsp & HΘ & Hss &
              Hout & Heq & (Hso & Hnx & Hdu & Htk & Hrb & Hrp) & HV & HP).
      destruct Hnx as (Ξ0 & Hnx & Hg). apply hghost_empty in Hg as ->.
      destruct Hnx as (S0' & x' & a & m & ξ' & U' & S' & Ξ1 & Ξ2 & Ho' & Uo' & Hh & HL & Hq2 & ->).
      apply lookup_hifc_Some in Hl as [_ [t Ht']]. rewrite Ho' in Ht'. injection Ht' as <- <- <- <-.
      rewrite Uo in Uo'. injection Uo' as <- <- <-.
      pose proof Hso as Hso'. apply hsend_out_iff in Hso' as [DΨ HΨ]; [|done].
      assert (∀ k, k ∈ dom Ψv ∪ dom Ψr → k ≠ o ∧ ech k ∉ q.1) as HΨC.
      { intros k Hk'. assert (k ∈ dom (delete o (hifc q.1 Ξ))) as Hk2 by (by rewrite Hsp, dom_union_L).
        rewrite dom_delete_L, elem_of_difference, dom_hifc in Hk2. set_solver. }
      assert (o ∉ fends w) as Now.
      { intros Hin. rewrite <-DΨ, <-dom_mproj, Hout, dom_union_L, elem_of_union, dom_mproj in Hin.
        destruct Hin as [Hin|Hin].
        - destruct (HΨC o) as [? _]; [set_solver|done].
        - apply HΘ in Hin as [_ Hin]. by apply Ho. }
      assert (Θe = mrestr q.1 Ψout) as EΘ.
      { apply map_eq. intros k. unfold mrestr. rewrite lookup_mproj. destruct (decide (ech k ∈ q.1)) as [Hc|Hc].
        - destruct (Ψout !! k) as [en|] eqn:E.
          + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. simpl.
            pose proof (f_equal (.!! k) Hout) as Ek. simpl in Ek. rewrite lookup_mproj, E in Ek. simpl in Ek.
            rewrite lookup_union_r in Ek; [by rewrite <-Ek|]. rewrite lookup_mproj. apply fmap_None, not_elem_of_dom.
            intros Hv. exact (proj2 (HΨC k ltac:(set_solver)) Hc).
          + rewrite map_lookup_filter_None_2 by (by left). simpl. apply not_elem_of_dom. intros Hd.
            assert (k ∈ dom (mproj Ψout)) as Hd' by (rewrite Hout, dom_union_L; set_solver).
            rewrite dom_mproj in Hd'. apply elem_of_dom in Hd' as [? ?]. congruence.
        - rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). simpl.
          apply not_elem_of_dom. rewrite HΘ. tauto. }
      assert (Σe = sent_duals q.1 w (filter (λ oe : cend * hentry, oe.1 ∉ fends w) (delete o Ξ2))) as EΣ.
      { destruct Hss as (_ & Ss2 & _). apply map_eq. intros k. rewrite lookup_sent_duals.
        case_decide as Hk'.
        - destruct Hk' as (Hc & Hkw & Hkd). assert (k ≠ o) as Nko by (intros ->; done).
          pose proof (f_equal (.!! k) Heq) as Ek. unfold sscope in Ek. simpl in Ek. rewrite Hq', (send_scope _ w q.1 HΘ) in Ek.
          rewrite lookup_mproj_hifc, decide_False in Ek by (rewrite elem_of_difference, ech_fchans; tauto).
          rewrite lookup_hfst, !lookup_insert_ne in Ek by done. rewrite lookup_filter_notin in Ek by done.
          rewrite lookup_union_r in Ek.
          + rewrite <-Ek, lookup_hfst, lookup_filter_notin by done. by rewrite lookup_delete_ne by done.
          + rewrite lookup_mproj. apply fmap_None, not_elem_of_dom. intros Hr. exact (proj2 (HΨC k ltac:(set_solver)) Hc).
        - destruct (Σe !! k) as [v|] eqn:Ev; [|done]. exfalso. apply Hk'.
          assert (k ∈ dom Σe) as Hd by (by eapply elem_of_dom_2). apply Ss2 in Hd as [Hd1 Hd2].
          apply HΘ in Hd1 as [Hw Hc]. rewrite ech_edual in Hc. split_and!; [done| |done].
          intros Hkw. apply Hd2. by apply HΘ. }
      assert (∀ k, k ∈ fends w → k ∉ dom (hpart (fends w) Ξ) → k ∉ dom Ξ) as Hnv.
      { intros k Hw Hv Hd. apply Hv. apply elem_of_dom in Hd as [he Ehe].
        apply elem_of_dom. rewrite lookup_hpart, decide_True, Ehe by done. by eexists. }
      exists S0', x', a, m, ξ, U, S, (hpart (fends w) Ξ),
        (filter (λ oe : cend * hentry, oe.1 ∉ fends w) (delete o Ξ)), Ψout,
        (filter (λ oe : cend * hentry, oe.1 ∉ fends w) (delete o Ξ1)),
        (filter (λ oe : cend * hentry, oe.1 ∉ fends w) (delete o Ξ2)), Θe, Σe.
      split_and!; try done.
      + apply elem_of_disjoint. intros k H1 H2.
        apply elem_of_dom in H1 as [? H1]. rewrite lookup_hpart in H1. case_decide as Hw; [|done].
        apply elem_of_dom in H2 as [? H2]. apply map_lookup_filter_Some in H2 as [_ H2]. by apply H2.
      + apply map_eq. intros k. rewrite lookup_union, lookup_fmap, lookup_hpart.
        destruct (decide (k = o)) as [->|Nk].
        { rewrite decide_False by done. rewrite lookup_delete_eq.
          rewrite map_lookup_filter_None_2; [done|]. left. apply lookup_delete_eq. }
        rewrite lookup_delete_ne by done. case_decide as Hw.
        * rewrite map_lookup_filter_None_2 by (right; intros ? _ Hp; exact (Hp Hw)).
          destruct (Hh k Hw) as [[en E]|[Nd _]]; [by rewrite E|]. apply not_elem_of_dom in Nd. by rewrite Nd.
        * rewrite lookup_filter_notin by done. rewrite lookup_delete_ne by done. by destruct (Ξ !! k).
      + intros k Hw Hv. destruct (Hh k Hw) as [[en E]|[Nd Hc]].
        * exfalso. apply (Hnv k Hw Hv). by eapply elem_of_dom_2.
        * split; [|done]. intros Hr. apply elem_of_dom in Hr as [? Hr].
          apply map_lookup_filter_Some in Hr as [_ Hr]. by apply Hr.
      + intros k en E. rewrite lookup_hpart in E. case_decide as Hw; [|done].
        destruct (Hh k Hw) as [[en0 E0]|[Nd _]].
        * rewrite E0 in E. injection E as <-. exact (HΨ k en0 E0 Hw).
        * apply not_elem_of_dom in Nd. by rewrite Nd in E.
      + rewrite <-!filter_minus_delete. exact (hlow_minus _ _ _ _ HL).
      + rewrite <-!filter_minus_delete. by apply hopen_filter.
      + intros k en en' Hc Hk' E E'. assert (edual k ≠ o) as Nko.
        { intros Ek. apply Ho. by rewrite <-Ek, ech_edual. }
        apply (Htk k en en' Hc); [|done|].
        * apply elem_of_dom in Hk' as [? Hk']. rewrite lookup_hpart in Hk'. case_decide; [|done].
          apply fmap_Some in Hk' as (he & Ehe & _). by eapply elem_of_dom_2.
        * rewrite lookup_union, lookup_hview, lookup_insert_ne by done.
          rewrite lookup_union, lookup_hview in E'. rewrite lookup_filter_delete_ne in E' by done. exact E'.
      + intros k en Hc Hk' E. apply (Hrb k en Hc); [|done].
        apply (Hnv k); [rewrite <-DΨ; by eapply elem_of_dom_2|done].
      + intros k en en' Hc Hk' E E'. apply (Hrp k en en' Hc); [|done|done].
        apply (Hnv k); [rewrite <-DΨ; by eapply elem_of_dom_2|done].
      + rewrite map_filter_delete, insert_delete_eq. exact HP.
    - intros (S0 & x & a & m & ξ & U & S & Ψv & Ξr & Ψv' & Ξr1 & Ξr' & Θe & Σe & Hol & _ & Uo & Hdj & Hdel &
              Hrl & Dml & Hml & HLr & Hqr & EΘ & EΣ & Hss & Hdu & Htk & Hrb & Hrp & HV & HP).
      assert (∀ k en, Ψv !! k = Some en → Ξ !! k = Some (i, en) ∧ k ≠ o) as Hv0.
      { intros k en Ev. assert (k ≠ o) as Nk.
        { intros ->. assert (o ∈ dom (delete o Ξ)) as Hd.
          { rewrite Hdel, dom_union_L, dom_fmap_L. apply elem_of_union_l. by eapply elem_of_dom_2. }
          rewrite dom_delete_L in Hd. set_solver. }
        split; [|done]. rewrite <-(lookup_delete_ne Ξ o k) by done. rewrite Hdel, lookup_union, lookup_fmap, Ev.
        assert (Ξr !! k = None) as Er.
        { apply not_elem_of_dom. intros Hr. apply (Hdj k); [by eapply elem_of_dom_2|done]. }
        by rewrite Er. }
      assert (∀ k, k ∈ dom Ψv → k ∈ fends w) as HvW.
      { intros k [en Ev]%elem_of_dom. destruct (Hml k en Ev) as (S1 & a1 & E1 & _).
        rewrite <-Dml. by eapply elem_of_dom_2. }
      assert (∀ k, k ∈ fends w → k ∉ dom Ψv → Ξ !! k = None) as Hrel.
      { intros k Hw Hd. destruct (Hrl k Hw Hd) as [Hr Hc].
        assert (k ≠ o) as Nk by (intros Ek; apply Ho; by rewrite <-Ek).
        rewrite <-(lookup_delete_ne Ξ o k) by done. rewrite Hdel, lookup_union, lookup_fmap.
        rewrite (proj1 (not_elem_of_dom _ _) Hd), (proj1 (not_elem_of_dom _ _) Hr). done. }
      assert (o ∉ fends w) as Now.
      { intros Hin. destruct (decide (o ∈ dom Ψv)) as [Hd|Hd].
        - apply elem_of_dom in Hd as [en Ev]. destruct (Hv0 o en Ev) as [_ Ne]. by apply Ne.
        - destruct (Hrl o Hin Hd) as [_ Hc]. by apply Ho. }
      assert (∀ k, k ∈ fends w → ∀ he, Ξ !! k = Some he → ∃ en, he = (i, en) ∧ Ψv !! k = Some en) as Hv.
      { intros k Hw he E. destruct (decide (k ∈ dom Ψv)) as [[en Ev]%elem_of_dom|Hd].
        - destruct (Hv0 k en Ev) as [E' _]. rewrite E in E'. injection E' as ->. by exists en.
        - by rewrite (Hrel k Hw Hd) in E. }
      assert (Ξr = filter (λ oe : cend * hentry, oe.1 ∉ {[o]} ∪ fends w) Ξ) as EΞr.
      { rewrite filter_minus_delete, Hdel. apply map_eq. intros k.
        destruct (decide (k ∈ fends w)) as [Hw|Hw].
        - rewrite map_lookup_filter_None_2; [|right; intros ? _ Hp; exact (Hp Hw)].
          apply not_elem_of_dom. intros Hr. destruct (decide (k ∈ dom Ψv)) as [Hd|Hd].
          + exact (Hdj k Hd Hr).
          + destruct (Hrl k Hw Hd) as [Hr' _]. by apply Hr'.
        - assert (Ψv !! k = None) as Ev by (apply not_elem_of_dom; intros Hd; by apply Hw, HvW).
          rewrite lookup_filter_notin by done. by rewrite lookup_union_r by (by rewrite lookup_fmap, Ev). }
      pose proof HLr as HLr0. rewrite EΞr in HLr.
      destruct (hlow_minus_back _ _ _ _ HLr) as (Ξ1 & HL & EΞ1).
      set (X0 := {[o]} ∪ fends w).
      set (Ξ2 := filter (λ oe : cend * hentry, oe.1 ∈ X0) Ξ1 ∪ Ξr').
      assert (∀ k, k ∈ X0 → Ξr' !! k = None) as NX.
      { intros k Hk'. destruct (Ξr' !! k) as [he'|] eqn:E; [|done]. exfalso.
        destruct (Ξr1 !! k) as [he1|] eqn:E1.
        - assert (k ∈ dom Ξr1) as Hd by (by eapply elem_of_dom_2). rewrite <-EΞ1 in Hd.
          apply elem_of_dom in Hd as [? Hf]. apply map_lookup_filter_Some in Hf as [_ Hf]. by apply Hf.
        - destruct Hqr as [_ Hq2]. destruct (Hq2 k he' E E1) as (Hc & _ & Hkw & _).
          unfold X0 in Hk'. apply elem_of_union in Hk' as [->%elem_of_singleton|Hk']; [by apply Ho|by apply Hkw]. }
      assert (∀ k, k ∈ X0 → Ξ2 !! k = Ξ1 !! k) as L2a.
      { intros k Hk'. unfold Ξ2. rewrite lookup_union, NX by done. destruct (Ξ1 !! k) eqn:E.
        - by rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done.
        - by rewrite map_lookup_filter_None_2 by (by left). }
      assert (∀ k, k ∉ X0 → Ξ2 !! k = Ξr' !! k) as L2b.
      { intros k Hk'. unfold Ξ2. rewrite lookup_union, map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto).
        by destruct (Ξr' !! k). }
      assert (hopen q.1 w Ξ1 Ξ2) as Hq12.
      { destruct Hqr as [Hq1 Hq2]. split.
        - intros k he E. destruct (decide (k ∈ X0)) as [Hk'|Hk'].
          + exists he.2.1.1. rewrite L2a, E by done. split; [|by right]. by destruct he as [? [[? ?] ?]].
          + rewrite L2b by done. apply Hq1. rewrite <-EΞ1. by rewrite lookup_filter_notin.
        - intros k he' E E1. destruct (decide (k ∈ X0)) as [Hk'|Hk'].
          + rewrite L2a, E1 in E by done. discriminate.
          + rewrite L2b in E by done. apply (Hq2 k he' E). rewrite <-EΞ1. by rewrite lookup_filter_notin. }
      assert (<[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξ2) =
              <[o := (i, ((S, x⁺), (m.1, m)))]> Ξr') as EΞ'.
      { apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk]; [by rewrite !lookup_insert_eq|].
        rewrite !lookup_insert_ne by done. destruct (decide (k ∈ fends w)) as [Hw|Hw].
        - rewrite map_lookup_filter_None_2 by (right; intros ? _; simpl; tauto). symmetry. apply NX. unfold X0. set_solver.
        - rewrite lookup_filter_notin by done. apply L2b. unfold X0. set_solver. }
      rewrite <-EΞ' in HP.
      set (ΨvR := filter (λ oe : cend * mentry, ech oe.1 ∉ q.1) Ψv).
      set (ΨrR := hifc q.1 Ξr).
      assert (∀ k, k ∈ dom ΨvR ↔ k ∈ fends w ∧ ech k ∉ q.1) as DΨvR.
      { intros k. subst ΨvR. rewrite elem_of_dom. destruct (decide (ech k ∈ q.1)) as [Hc|Hc].
        - rewrite map_lookup_filter_None_2; [split; [intros [? ?]; discriminate|tauto]|].
          right. intros ? _ Hp. exact (Hp Hc).
        - destruct (Ψv !! k) as [en|] eqn:E.
          + rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by done. split; [|by eexists].
            intros _. split; [|done]. apply HvW. by eapply elem_of_dom_2.
          + rewrite map_lookup_filter_None_2 by (by left). split; [intros [? ?]; discriminate|].
            intros [Hw _]. apply not_elem_of_dom in E. destruct (Hrl k Hw E) as [_ Hc']. exfalso. by apply Hc. }
      assert (ΨvR ##ₘ ΨrR) as HdjR.
      { apply map_disjoint_dom. intros k H1 H2. apply elem_of_dom in H1 as [en H1].
        subst ΨvR. apply map_lookup_filter_Some in H1 as [H1 _].
        subst ΨrR. apply dom_hifc in H2 as [_ H2]. exact (Hdj k (elem_of_dom_2 _ _ _ H1) H2). }
      assert (delete o (hifc q.1 Ξ) = ΨvR ∪ ΨrR) as HspR.
      { apply map_eq. intros k. destruct (decide (k = o)) as [->|Nk].
        { rewrite lookup_delete_eq. symmetry. apply lookup_union_None. split.
          - apply not_elem_of_dom. rewrite DΨvR. tauto.
          - subst ΨrR. rewrite EΞr. apply lookup_hifc_None. right.
            apply map_lookup_filter_None_2. right. intros ? _ Hp. apply Hp. set_solver. }
        rewrite lookup_delete_ne by done. destruct (decide (ech k ∈ q.1)) as [Hc|Hc].
        - rewrite (proj2 (lookup_hifc_None _ _ _) (or_introl Hc)). symmetry. apply lookup_union_None. split.
          + apply not_elem_of_dom. rewrite DΨvR. tauto.
          + subst ΨrR. apply lookup_hifc_None. by left.
        - rewrite lookup_hifc by done. destruct (decide (k ∈ fends w)) as [Hw|Hw].
          + assert (k ∈ dom Ψv) as [en Ev]%elem_of_dom.
            { destruct (decide (k ∈ dom Ψv)) as [Hd|Hd]; [done|]. destruct (Hrl k Hw Hd) as [_ Hc']. exfalso. by apply Hc. }
            destruct (Hv0 k en Ev) as [E _]. rewrite E.
            assert (ΨvR !! k = Some en) as Ev' by (subst ΨvR; by rewrite (map_lookup_filter_Some_2 _ _ _ _ Ev)).
            rewrite lookup_union_l' by (rewrite Ev'; by eexists). by rewrite Ev'.
          + rewrite lookup_union_r.
            * subst ΨrR. rewrite lookup_hifc by done. rewrite EΞr.
              destruct (Ξ !! k) as [he|] eqn:E.
              -- by rewrite (map_lookup_filter_Some_2 _ _ _ _ E) by set_solver.
              -- by rewrite map_lookup_filter_None_2 by (by left).
            * apply not_elem_of_dom. rewrite DΨvR. tauto. }
      assert (∀ k, k ∈ dom Θe ↔ k ∈ fends w ∧ ech k ∈ q.1) as DΘ.
      { intros k. rewrite EΘ. unfold mrestr. rewrite dom_mproj, elem_of_dom. split.
        - intros [en Hf]. apply map_lookup_filter_Some in Hf as [Hf Hc]. split; [|done].
          rewrite <-Dml. by eapply elem_of_dom_2.
        - intros [Hw Hc]. assert (k ∈ dom Ψv') as [en E]%elem_of_dom by (by rewrite Dml).
          exists en. by apply map_lookup_filter_Some_2. }
      exists S0, x, (a, m), ξ, U, S, ΨvR, ΨrR, Θe, Σe, Ψv',
        (<[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξ2)).
      split_and!; try done.
      + apply lookup_hifc_Some. split; [done|]. by exists i.
      + rewrite EΘ. apply map_eq. intros k. unfold mrestr. rewrite lookup_union, !lookup_mproj.
        destruct (decide (ech k ∈ q.1)) as [Hc|Hc].
        * subst ΨvR. rewrite (map_lookup_filter_None_2 _ Ψv) by (right; intros ? _ Hp; exact (Hp Hc)).
          destruct (Ψv' !! k) as [en'|] eqn:E'.
          -- by rewrite (map_lookup_filter_Some_2 _ _ _ _ E') by done.
          -- by rewrite map_lookup_filter_None_2 by (by left).
        * rewrite (map_lookup_filter_None_2 _ Ψv') by (right; intros ? _ Hp; exact (Hc Hp)).
          subst ΨvR. destruct (Ψv !! k) as [en|] eqn:Ev.
          -- rewrite (map_lookup_filter_Some_2 _ _ _ _ Ev) by done.
             destruct (Hml k en Ev) as (S2 & a' & E' & H2 & _). rewrite E'. simpl. rewrite (H2 Hc).
             by destruct en as [[? ?] ?].
          -- rewrite map_lookup_filter_None_2 by (by left).
             destruct (Ψv' !! k) as [en'|] eqn:E'; [|done]. exfalso.
             assert (k ∈ fends w) as Hw by (rewrite <-Dml; by eapply elem_of_dom_2).
             apply not_elem_of_dom in Ev. destruct (Hrl k Hw Ev) as [_ Hc']. by apply Hc.
      + unfold sscope. simpl. rewrite Hq', (send_scope _ w q.1 DΘ), (send_ifc q.1 i o S x m w Ξ Ξ1 Ξ2 ΨvR ΨrR Ho HL Hq12 HdjR HspR DΨvR). rewrite EΣ.
        do 2 f_equal. apply (sent_duals_ext _ _ _ _ o Ho). intros k Nk Hkw. apply L2b. unfold X0. set_solver.
      + apply hsend_out_iff; [done|]. split; [done|].
        intros k en E Hw. destruct (Hv k Hw _ E) as (en' & Eq & Ev). injection Eq as <-.
        exact (Hml k en Ev).
      + exists (<[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) Ξ2)). split.
        * exists S0, x, a, m, ξ, U, S, Ξ1, Ξ2. split_and!; try done.
          intros k Hw. destruct (Ξ !! k) as [he|] eqn:E.
          -- left. destruct (Hv k Hw he E) as (en & -> & _). by exists en.
          -- right. split; [by apply not_elem_of_dom|]. destruct (decide (k ∈ dom Ψv)) as [Hd|Hd].
             ++ apply elem_of_dom in Hd as [en Ev]. destruct (Hv0 k en Ev) as [E' _]. by rewrite E in E'.
             ++ by destruct (Hrl k Hw Hd).
        * simpl. eexists. split; [apply hacq_refl|apply hrel_refl].
      + intros k en en' Hc Hk' E E'.
        assert (k ∈ fends w) as Hw by (rewrite <-Dml; by eapply elem_of_dom_2).
        assert (k ∈ dom Ψv) as Hd.
        { destruct (decide (k ∈ dom Ψv)) as [Hd|Hd]; [done|]. apply elem_of_dom in Hk' as [he Ehe].
          by rewrite (Hrel k Hw Hd) in Ehe. }
        assert (edual k ≠ o) as Nko by (intros Ek; apply Ho; by rewrite <-Ek, ech_edual).
        apply (Htk k en en' Hc Hd E). rewrite EΞ' in E'.
        rewrite lookup_union, lookup_hview, lookup_insert_ne in E' by done.
        rewrite lookup_union, lookup_hview. exact E'.
      + intros k en Hc Hk' E. apply (Hrb k en Hc); [|done]. intros [en0 Ev]%elem_of_dom. apply Hk'.
        destruct (Hv0 k en0 Ev) as [E0 _]. by eapply elem_of_dom_2.
      + intros k en en' Hc Hk' E E'. apply (Hrp k en en' Hc); [|done|done]. intros [en0 Ev]%elem_of_dom. apply Hk'.
        destruct (Hv0 k en0 Ev) as [E0 _]. by eapply elem_of_dom_2.
  Qed.
End send.

(** ** P-Stop at Ξ

    An irreducible configuration in P-Stop has no restricted channel, so
    its interface is all of Ξ without the threads, and the value of
    P-Stop is read at Ξ ([hifc_stop]). *)
Lemma hifc_stop (q : config) (Ξ : held) E : erase q = (∅, E) → hifc q.1 Ξ = hview Ξ.
Proof.
  intros He. assert (q.1 = ∅) as Hq by exact (f_equal fst He).
  rewrite Hq. unfold hifc. apply map_filter_id. intros o en _. simpl. set_solver.
Qed.


(** ** Bounds left to P-Held at the result (log D5)

    The update of an event states no bound that P-Held at its result
    implies. The ghost acquisition with every bound, as it was stated
    before D5, follows from P-Held at the result of the ghost step: the
    acquired channels that stay are restricted entries at dual points,
    credits within tickets within N, tickets within N together, and the
    others can be left out of the acquisition. *)
Definition hacq_full (K : gset chan) (Ξ Ξ' : held) : Prop :=
  (∀ o he, Ξ !! o = Some he → Ξ' !! o = Some he) ∧
  (∀ o he', Ξ' !! o = Some he' → Ξ !! o = None →
     ech o ∈ K ∧ Ξ !! edual o = None ∧ he'.2.1.1 = sres ∧ fle he'.2.2.1 he'.2.2.2.1 ∧ is_Some he'.2.2.2.1 ∧
     ∃ he'', Ξ' !! edual o = Some he'' ∧ he''.2.1.2 = (he'.2.1.2)‾ ∧ tpair he'.2.2.2 he''.2.2.2).

Lemma hghost_full T (q : config) K (Ξ Ξ' : held) : K ⊆ q.1 → hok T q Ξ' → hghost K Ξ Ξ' →
  ∃ Ξa, hacq_full K Ξ Ξa ∧ Relation.hrel K Ξa Ξ'.
Proof.
  intros HK Hk (Ξa & [H1 H2] & (R & HR & EΞ')).
  assert (Ξ' ⊆ Ξa) as Hsub by (rewrite EΞ'; apply map_filter_subseteq).
  assert (∀ o he', Ξ' !! o = Some he' → Ξ !! o = None → ech o ∈ K ∧ Ξ !! edual o = None) as H2'.
  { intros o he' E Hn. destruct (H2 o he' (lookup_weaken _ _ _ _ E Hsub) Hn) as (A & B & _). by split. }
  exists (Ξ' ∪ Ξ). split; [split|].
  - intros o he E. destruct (Ξ' !! o) as [he'|] eqn:F; [|by rewrite lookup_union_r].
    apply lookup_union_Some_l. rewrite F. f_equal.
    pose proof (lookup_weaken _ _ _ _ F Hsub) as G. rewrite (H1 o he E) in G. by injection G as ->.
  - intros o he' E Hn. apply lookup_union_Some_raw in E as [E|[_ E]]; [|by rewrite E in Hn].
    destruct (H2' o he' E Hn) as [Ho Hn'].
    assert (ech o ∈ q.1) as Hq by (by apply HK).
    destruct he' as [t [[S x] [a m]]].
    pose proof (hk_shape Hk o t S x (a, m) Hq E) as HS. subst S.
    destruct (hk_cap Hk o ((sres, x), (a, m))) as (_ & Ca & Cm); [by rewrite lookup_hview, E|].
    destruct (proj1 (elem_of_dom Ξ' (edual o)) (hk_restr Hk o Hq (elem_of_dom_2 _ _ _ E))) as [[t' [[S' x'] [a' m']]] E'].
    split_and!; [done|done|done|done|done|].
    exists (t', ((S', x'), (a', m'))). split_and!.
    + by apply lookup_union_Some_l.
    + exact (hk_dual Hk o t t' sres x S' x' (a, m) (a', m') Hq E E').
    + apply (hk_tsum Hk o ((sres, x), (a, m)) ((S', x'), (a', m'))); [done|by rewrite lookup_hview, E|by rewrite lookup_hview, E'].
  - exists R. split; [done|]. apply map_eq. intros o. apply option_eq. intros he.
    rewrite map_lookup_filter_Some, lookup_union_Some_raw. split.
    + intros E. split; [by left|]. rewrite EΞ' in E. apply map_lookup_filter_Some in E as [_ Hr]. exact Hr.
    + intros [[E|[En E]] Hr]; [done|]. rewrite EΞ'. apply map_lookup_filter_Some. split; [by apply H1|exact Hr].
Qed.

(** The tickets of a creation are within N after the ghost step, unless
    it releases the channel. *)
Lemma hnew_tsum T (q : config) i c π m1 m2 (Ξ Ξa Ξ' : held) : c ∈ q.1 → hok T q Ξ' →
  Ξa = <[EPos c := (i, ((sres, π), (m1.1, m1)))]> (<[ENeg c := (i, ((sres, π‾), (m2.1, m2)))]> Ξ) →
  hghost (q.1) Ξa Ξ' → EPos c ∈ dom Ξ' → tpair m1 m2.
Proof.
  intros Hc Hk -> Hg Hd.
  assert (ENeg c ∈ dom Ξ') as Hd' by (apply (hk_restr Hk (EPos c)); [done|done]).
  assert (Ξ' !! EPos c = Some (i, ((sres, π), (m1.1, m1)))) as E1.
  { apply elem_of_dom in Hd as [he E]. destruct Hg as (Ξb & [G1 _] & (R & _ & EΞ')).
    rewrite EΞ' in E |- *. apply map_lookup_filter_Some in E as [E Hr].
    apply map_lookup_filter_Some. split; [|done]. apply G1. by rewrite lookup_insert_eq. }
  assert (Ξ' !! ENeg c = Some (i, ((sres, π‾), (m2.1, m2)))) as E2.
  { apply elem_of_dom in Hd' as [he E]. destruct Hg as (Ξb & [G1 _] & (R & _ & EΞ')).
    rewrite EΞ' in E |- *. apply map_lookup_filter_Some in E as [E Hr].
    apply map_lookup_filter_Some. split; [|done]. apply G1. rewrite lookup_insert_ne; [by rewrite lookup_insert_eq|discriminate]. }
  apply (hk_tsum Hk (EPos c) ((sres, π), (m1.1, m1)) ((sres, π‾), (m2.1, m2))); [done|by rewrite lookup_hview, E1|].
  rewrite lookup_hview. change (edual (EPos c)) with (ENeg c). by rewrite E2.
Qed.

(** An end acquired again at an offered send or a link sits at an
    interface entry of the result, so P-Held bounds its credit and
    tickets. *)
Lemma hopen_cap T (q : config) (Ξ' : held) o he : ech o ∉ q.1 → hok T q Ξ' → Ξ' !! o = Some he →
  fle he.2.2.1 he.2.2.2.1 ∧ is_Some he.2.2.2.1.
Proof.
  intros Ho Hk E. destruct (hk_cap Hk o he.2) as (_ & A & B); [by rewrite lookup_hview, E|]. by split.
Qed.
