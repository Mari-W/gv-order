(** * The ends an event touches (stage S8)

    In a soup, the ends a step acts on are held by its actors
    ([s_ev_ends]). A step hands on only moved ends its actor holds. So the entry of an end held by a thread
    outside a step other than a link is kept ([own_next_keep]), and the
    entry of an end of an actor that the step does not act on only ticks
    or moves with one unit less ([own_next_tick]). *)

From stdpp Require Import relations.
From GV Require Export soup.LFLocal.
From GV Require Import compat.Redex.

Definition owns (K : own) (o : cend) (t : nat) : Prop := ∃ h, K !! o = Some h ∧ h.(h_th) = t.

Definition ev_ends (K : own) (ev : event) : Prop :=
  match ev with
  | EvSync i j (SSend o _) | EvSync i j (SClose o) | EvSync i j (SSel o _) => owns K o i ∧ owns K (edual o) j
  | EvSolo u α k =>
      let fr := match α with
                | LNew c => ∀ p, p ∈ dom K → ech p = c → edual p ∉ dom K
                | LDiscard o => owns K o u
                | _ => True
                end in
      match k with
      | PickLink o1 o2 => owns K o1 u ∧ owns K o2 u ∧ o1 ≠ o2
      | PickChild _ => match α with LSpawn _ => True | _ => fr end
      | PickNone => fr
      end
  | _ => True
  end.

Lemma owns_unique K o t s : owns K o t → owns K o s → t = s.
Proof. intros (h & H1 & <-) (h' & H2 & <-). congruence. Qed.

Lemma owns_of {Y : Type} (K : own) t (m : gmap cend Y) o v : kres K t m !! o = Some v → owns K o t.
Proof. intros H. apply lookup_kres in H as [_ H]. done. Qed.

Lemma owns_of_k (A : senv) (K : own) t o v : kenv A K t !! o = Some v → owns K o t.
Proof. destruct v as [sx f]. intros H. apply lookup_kenv in H as [H _]. exact (owns_of _ _ _ _ _ H). Qed.

Lemma s_ev_ends n W T C Mq K Ws A U ev q' :
  olt ozero n → soup_inv n W ∅ T (LFState (C, Mq) K Ws) A U →
  istep (C, Mq) ev q' → ev_tau ev → ev_ends K ev.
Proof.
  intros Hn Hs Hst Hτ.
  pose proof (l_obl _ _ _ _ _ _ Hs) as Hobl. cbn [s_q s_K] in Hobl.
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hc
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC|C0 M0 i e o e' Hi Hs']; subst; simpl; try done.
  - intros p Hp Hc'. destruct (s_closed _ _ _ _ _ _ Hs p Hp) as [Hx|[Hr _]]; [|exact Hr].
    exfalso. apply HC. by rewrite <-Hc'.
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl_r] in H1, H2.
    destruct H1 as (S0 & x & fm & m & U0 & S & ΨM & Ψr & Ho & _).
    destruct H2 as (S0' & x' & fm' & m' & U0' & S' & Ho' & _).
    split; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')].
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl_r] in H1, H2.
    destruct H1 as (S0 & x & fm & Ho & _). destruct H2 as (S0' & x' & fm' & Ho' & _).
    split; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')].
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl_r] in H1, H2.
    destruct H1 as (S0 & x & fm & S1 & S2 & Ho & _). destruct H2 as (S0' & x' & fm' & S1' & S2' & Ho' & _).
    split; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')].
  - destruct (link_obl _ ozero Hn _ _ _ _ _ _ _ _ Hs i e o1 o2 e' Hi Hs') as (H12 & H1 & H2 & _). done.
  - pose proof (Hobl i e _ e' Hi Hs') as H1. cbn [MEobl_r] in H1.
    destruct H1 as (S0 & x & fm & Ho & _). exact (owns_of_k _ _ _ _ _ Ho).
Qed.

(** ** Entries after an event *)

Lemma owns_ne K o h t o' p : K !! o = Some h → h.(h_th) = t → owns K o' p → p ≠ t → o ≠ o'.
Proof. intros Ho Eh (h' & Ho' & Ep) Hpt ->. rewrite Ho in Ho'. by simplify_eq. Qed.

Ltac ne_tac Ho Eh :=
  first [ eapply (owns_ne _ _ _ _ _ _ Ho Eh); [eassumption|set_solver] ].


(** A creation keeps the entry of an end whose dual end is held, which is
    no end of the new channel. *)
Lemma own_keep_new m1 m2 i c x d K o h :
  (∀ p, p ∈ dom K → ech p = c → edual p ∉ dom K) → edual o ∈ dom K → K !! o = Some h →
  knew m1 m2 i c x (kmove c d K) !! o = Some h.
Proof.
  intros Hen Hdo Ho. assert (ech o ≠ c) as Hoc by (intros Hx; exact (Hen o (elem_of_dom_2 _ _ _ Ho) Hx Hdo)).
  unfold knew. rewrite !lookup_insert_ne by (intros <-; by apply Hoc). by apply kmove_keep.
Qed.

Lemma own_keep_del K o' i o h t : owns K o' i → K !! o = Some h → h.(h_th) = t → t ≠ i → delete o' K !! o = Some h.
Proof.
  intros (h' & Ho' & E') Ho Eh Hti. rewrite lookup_delete_ne; [done|]. intros ->.
  rewrite Ho in Ho'. injection Ho' as <-. congruence.
Qed.

Lemma own_next_keep tc ev K t o h :
  ev_ends K ev → (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → t ∉ ev_parts ev →
  K !! o = Some h → h.(h_th) = t → edual o ∈ dom K → own_next tc ev K !! o = Some h.
Proof.
  intros Hen Hnl Ht Ho Eh Hdo.
  destruct ev as [i α [|j|o1 o2]|i j [o' M|o' M|o'|o' b|o' b|os]|i σ];
    [destruct α as [| |c|M|σ|o']..| | | | | | | ]; simpl in Hen, Ht |- *; try done.
  all: try (exfalso; eapply Hnl; reflexivity).
  all: try (unfold ktick; rewrite lookup_kmod, Ho; simpl; rewrite decide_False; [done|]; rewrite Eh; set_solver).
  all: try (by apply own_keep_new).
  all: try (by eapply own_keep_del; [exact Hen|exact Ho|exact Eh|set_solver]).
  - rewrite lookup_kspawn, Ho. simpl. case_decide as Hm; [|done].
    apply elem_of_kmine in Hm as [_ (h' & Ho' & <-)]. rewrite Ho in Ho'. simplify_eq. set_solver.
  - destruct Hen as (H1 & H2).
    assert (o ≠ o') by ne_tac Ho Eh. assert (o ≠ edual o') by ne_tac Ho Eh.
    assert (o ∉ kmine K i (tc_M tc) ∖ {[o']}) as HoM.
    { intros Hm. apply elem_of_difference in Hm as [Hm _]. apply elem_of_kmine in Hm as [_ Hm'].
      by apply (owns_ne _ _ _ _ _ _ Ho Eh Hm'); [set_solver|]. }
    rewrite lookup_ksync, !decide_False by done. rewrite Ho. simpl.
    rewrite !decide_False; [done|subst t; set_solver|done].
  - destruct Hen as (H1 & H2).
    assert (o ≠ o') by ne_tac Ho Eh. assert (o ≠ edual o') by ne_tac Ho Eh.
    unfold ktick. rewrite lookup_kmod, !lookup_delete_ne by done. rewrite Ho. simpl.
    rewrite decide_False; [done|subst t; set_solver].
  - destruct Hen as (H1 & H2).
    assert (o ≠ o') by ne_tac Ho Eh. assert (o ≠ edual o') by ne_tac Ho Eh.
    rewrite lookup_ksync, !decide_False by done. rewrite Ho. simpl.
    rewrite !decide_False; [done|subst t; set_solver|set_solver].
Qed.
