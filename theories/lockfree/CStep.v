(** * Steps of a composite configuration (P_LF v2, stage 3, P-Connect runs)

    A composite configuration splits its threads into two components,
    M = M1 ∪ M2, and its restricted channels into C1 ∪ C2 ∪ K, the
    channels of each side and the cut. Every step of the composite is one
    of ([cstep_inv]):

    - a step of one side alone, with the cut losing the channels an offer
      sends away ([CLoc]);
    - a close of a cut channel whose two ends one side holds, two offers
      of that side ([CClose2]);
    - a sync across the cut, an offer on each side ([CCross]);
    - a link by one side of a cut end, a step of that side, and every
      thread of both sides renamed by [csub] ([CLinkX]).

    The names of the two sides are apart: no thread of one side mentions
    a restricted channel of the other. *)

From GV Require Import lockfree.OpenRun compat.Connect relation.Readiness.

(** ** The subject ends of an action are ends of the term *)

Definition asub_ends (a : action) : gset cend :=
  match a with
  | ASend o v => {[o]} ∪ fends v
  | ARecv o | AClose o | ASel o _ | ABra o => {[o]}
  | ALink o1 o2 => ({[o1]} ∪ {[o2]})
  | _ => ∅
  end.

Lemma act_ends e : ∀ a, act e = Some a → asub_ends a ⊆ fends e.
Proof.
  induction e; intros a H; simpl in H; repeat case_match; simplify_eq/=; try set_solver.
  all: try (apply IHe1 in H; set_solver); try (apply IHe2 in H; set_solver); try (apply IHe in H; set_solver).
  all: unfold act_op in H; repeat case_match; simplify_eq/=; set_solver.
Qed.

Lemma tstep_sends e σ e' : tstep e (LSess σ) e' → sends σ ⊆ fends e.
Proof.
  intros Hs. destruct (act_step _ _ _ Hs) as (a & Ha & Ho). pose proof (act_ends _ _ Ha) as He.
  destruct a, σ; simpl in Ho; try done; destruct_and?; subst; simpl in *; set_solver.
Qed.

Lemma subjs_sends' σ : subjs σ = set_map ech (sends σ).
Proof. destruct σ; simpl; [..|done]; by rewrite set_map_singleton_L. Qed.

Lemma tstep_subjs e σ e' : tstep e (LSess σ) e' → subjs σ ⊆ fchans e.
Proof.
  intros Hs. rewrite subjs_sends'. unfold fchans. pose proof (tstep_sends _ _ _ Hs). set_solver.
Qed.

Lemma fchans_soup (M : gmap nat expr) i e : M !! i = Some e → fchans e ⊆ echans (soup M).
Proof.
  intros Hi c Hc. apply elem_of_echans. exists e. split; [|done]. apply elem_of_soup. by exists i.
Qed.

(** A renaming that moves only the ends of a channel no thread
    mentions leaves the threads. *)
Lemma csub_soup_id (M : gmap nat expr) o1 o2 : ech o1 ∉ echans (soup M) → emap (csub o1 o2) <$> M = M.
Proof.
  intros Hn. apply map_eq. intros i. rewrite lookup_fmap. destruct (M !! i) as [e|] eqn:E; [simpl|done].
  f_equal. rewrite <-(emap_id e) at 2. apply emap_ext_on. intros o Ho. apply csub_ne.
  intros Hc. apply Hn. apply (fchans_soup M i e E). apply elem_of_fchans. exists o. done.
Qed.

(** ** The kinds of composite steps *)

Definition evsent (ev : event) : gset chan := match ev with EvOffer _ σ => sentc σ | _ => ∅ end.

Definition sdual_lbl (σ : slabel) : slabel :=
  match σ with
  | SSend o v => SRecv (edual o) v
  | SRecv o v => SSend (edual o) v
  | SClose o => SClose (edual o)
  | SSel o b => SBra (edual o) b
  | SBra o b => SSel (edual o) b
  | SLink os => SLink os
  end.

Definition ev_nolinkx (ev : event) : Prop := ∀ i os o1 o2, ev ≠ EvSolo i (LSess (SLink os)) (PickLink o1 o2).

(** The renaming a step applies to every thread: [csub] at a link of a
    restricted end, the identity otherwise. *)
Definition evsub (ev : event) : cend → cend :=
  match ev with EvSolo _ _ (PickLink o1 o2) => csub o1 o2 | _ => id end.

Lemma fmap_emap_id (M : gmap nat expr) : emap id <$> M = M.
Proof.
  apply map_eq. intros i. rewrite lookup_fmap. destruct (M !! i) as [e|]; [simpl|done]. by rewrite emap_id.
Qed.

(** The redexes of a soup: their subjects avoid Z, and the values of its
    offers (the subjects avoid C) avoid Z too. *)
Definition ract (M : gmap nat expr) (C Z : gset chan) : Prop :=
  ∀ i e σ e', M !! i = Some e → tstep e (LSess σ) e' → subjs σ ## Z ∧ (subjs σ ## C → sentc σ ## Z).

(** One step of the composite, the side a acting (or both sides). *)
Inductive cside (Ca Cb K : gset chan) (Ma Mb : gmap nat expr) (ev : event) (q' : config) : Prop :=
  | CLoc qa' :
      ev_parts ev ⊆ dom Ma → istep (Ca, Ma) ev qa' →
      q' = (qa'.1 ∪ Cb ∪ (K ∖ evsent ev), qa'.2 ∪ (emap (evsub ev) <$> Mb)) → cside Ca Cb K Ma Mb ev q'
  | CClose2 i j o qa1 qa2 :
      ev = EvSync i j (SClose o) → i ∈ dom Ma → j ∈ dom Ma → ech o ∈ K →
      istep (Ca, Ma) (EvOffer i (SClose o)) qa1 → istep qa1 (EvOffer j (SClose (edual o))) qa2 →
      q' = (Ca ∪ Cb ∪ (K ∖ {[ech o]}), qa2.2 ∪ Mb) → cside Ca Cb K Ma Mb ev q'
  | CCross i j σ qa' qb' :
      ev = EvSync i j σ → i ∈ dom Ma → j ∈ dom Mb →
      istep (Ca, Ma) (EvOffer i σ) qa' → istep (Cb, Mb) (EvOffer j (sdual_lbl σ)) qb' →
      q' = ((Ca ∪ Cb ∪ K) ∖ (match σ with SClose o => {[ech o]} | _ => ∅ end), qa'.2 ∪ qb'.2) →
      cside Ca Cb K Ma Mb ev q'
  | CLinkX i e e' o1 o2 :
      ev = EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2) → Ma !! i = Some e →
      tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ K →
      (ech o2 ∈ Ca → istep (Ca, Ma) (EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1))
                        (Ca ∖ {[ech o2]}, emap (csub o2 o1) <$> <[i := e']> Ma)) →
      (ech o2 ∉ Ca → istep (Ca, Ma) (EvOffer i (SLink ({[o1]} ∪ {[o2]}))) (Ca, <[i := e']> Ma)) →
      q' = ((Ca ∪ Cb ∪ K) ∖ {[ech o1]}, (emap (csub o1 o2) <$> <[i := e']> Ma) ∪ (emap (csub o1 o2) <$> Mb)) →
      cside Ca Cb K Ma Mb ev q'.

Lemma tstep_sent e σ e' : tstep e (LSess σ) e' → sentc σ ⊆ fchans e.
Proof.
  intros Hs. destruct (act_step _ _ _ Hs) as (a & Ha & Ho). pose proof (act_ends _ _ Ha) as He.
  destruct σ; simpl; try set_solver. destruct a; simpl in Ho; try done. destruct Ho as [-> ->]. simpl in He.
  unfold fchans. set_solver.
Qed.

(** The thread that acts: the actor of a solo step or an offer, the
    sender of a sync. *)
Definition ev_actor (ev : event) : nat :=
  match ev with EvSolo i _ _ | EvOffer i _ | EvSync i _ _ => i end.

Lemma istep_actor q ev q' : istep q ev q' → ev_actor ev ∈ dom q.2.
Proof. destruct 1; simpl; by eapply elem_of_dom_2. Qed.

Section side.
  Context (Ca Cb K : gset chan) (Ma Mb : gmap nat expr).
  Context (Hd : Ma ##ₘ Mb) (Ha : ract Ma Ca Cb) (Hb : ract Mb Cb Ca)
    (Hab : Ca ## Cb) (HaK : Ca ## K) (HbK : Cb ## K).

  Local Lemma ina i e : Ma !! i = Some e → fchans e ⊆ echans (soup Ma).
  Proof. apply fchans_soup. Qed.
  Local Lemma inb i e : Mb !! i = Some e → fchans e ⊆ echans (soup Mb).
  Proof. apply fchans_soup. Qed.
  Local Lemma noneb i e : Ma !! i = Some e → Mb !! i = None.
  Proof. intros H. destruct (Mb !! i) eqn:E; [|done]. exfalso. by eapply (disj_lookup_n Ma Mb). Qed.
  Local Lemma nonea i e : Mb !! i = Some e → Ma !! i = None.
  Proof. intros H. destruct (Ma !! i) eqn:E; [|done]. exfalso. by eapply (disj_lookup_n Ma Mb). Qed.
  Local Lemma lookup_l i e : Ma !! i = Some e → (Ma ∪ Mb) !! i = Some e.
  Proof. intros H. by apply lookup_union_Some_l. Qed.
  Local Lemma sa i e σ e' : Ma !! i = Some e → tstep e (LSess σ) e' → subjs σ ## Cb.
  Proof. intros H1 H2. exact (proj1 (Ha i e σ e' H1 H2)). Qed.
  Local Lemma sb i e σ e' : Mb !! i = Some e → tstep e (LSess σ) e' → subjs σ ## Ca.
  Proof. intros H1 H2. exact (proj1 (Hb i e σ e' H1 H2)). Qed.

  Lemma side_inv ev q' : istep (Ca ∪ Cb ∪ K, Ma ∪ Mb) ev q' → ev_actor ev ∈ dom Ma → cside Ca Cb K Ma Mb ev q'.
  Proof.
    intros Hst Hi. inversion Hst as
      [C M i α e e' HM Hs Hb' | C M i e c e' HM Hs Hc1 Hc2 | C M i j e v e' HM Hs Hj
      | C M i j o v e e' f f' Hij HMi HMj Hs Hf | C M i j o e e' f f' Hij HMi HMj Hs Hf Ho
      | C M i j o b e e' f f' Hij HMi HMj Hs Hf | C M i e o1 o2 e' HM Hs Ho | C M i e σ e' HM Hs Ho];
      subst; simpl in Hi; apply elem_of_dom in Hi as [e0 He0].
    - (* beta *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HM. injection HM as <-.
      apply (CLoc _ _ _ _ _ _ _ (Ca, <[i := e']> Ma)); simpl.
      + intros x Hx. apply elem_of_singleton in Hx as ->. by eapply elem_of_dom_2.
      + by eapply p_act_beta.
      + by rewrite difference_empty_L, insert_union_l, fmap_emap_id.
    - (* new *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HM. injection HM as <-.
      rewrite soup_union, echans_disj_union in Hc2 by done.
      apply (CLoc _ _ _ _ _ _ _ (Ca ∪ {[c]}, <[i := e']> Ma)); simpl.
      + intros x Hx. apply elem_of_singleton in Hx as ->. by eapply elem_of_dom_2.
      + eapply p_act_new; [exact He0|exact Hs|set_solver|set_solver].
      + rewrite difference_empty_L, insert_union_l, fmap_emap_id. f_equal. set_solver.
    - (* spawn *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HM. injection HM as <-.
      apply lookup_union_None in Hj as [Hj1 Hj2].
      apply (CLoc _ _ _ _ _ _ _ (Ca, <[j := App v EUnit]> (<[i := e']> Ma))); simpl.
      + intros x Hx. apply elem_of_singleton in Hx as ->. by eapply elem_of_dom_2.
      + by eapply p_act_spawn.
      + by rewrite difference_empty_L, !insert_union_l, fmap_emap_id.
    - (* message *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HMi. injection HMi as <-.
      apply (lookup_union_Some Ma Mb j f Hd) in HMj as [HMj|HMj].
      + apply (CLoc _ _ _ _ _ _ _ (Ca, <[j := f']> (<[i := e']> Ma))); simpl.
        * intros x Hx. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->; by eapply elem_of_dom_2.
        * by eapply p_act_msg.
        * by rewrite difference_empty_L, !insert_union_l, fmap_emap_id.
      + apply (CCross _ _ _ _ _ _ _ i j (SSend o v) (Ca ∖ fchans v, <[i := e']> Ma) (Cb, <[j := f']> Mb)); simpl.
        * done.
        * by eapply elem_of_dom_2.
        * by eapply elem_of_dom_2.
        * apply (p_act_session Ca Ma i e0 (SSend o v) e'); [done|done|]. simpl.
          pose proof (sb _ _ _ _ HMj Hf) as Hs'. simpl in Hs'.
          rewrite ech_edual in Hs'. set_solver.
        * pose proof (p_act_session Cb Mb j f (SRecv (edual o) v) f' HMj Hf) as H. simpl in H.
          rewrite difference_empty_L in H. apply H.
          pose proof (sa _ _ _ _ He0 Hs) as Hs'. simpl in Hs'.
          rewrite ech_edual. set_solver.
        * rewrite difference_empty_L. f_equal. rewrite insert_union_l, insert_union_r; [done|]. rewrite lookup_insert_ne by done. by eapply nonea.
    - (* close *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HMi. injection HMi as <-.
      pose proof (sa _ _ _ _ He0 Hs) as Hs'. simpl in Hs'.
      apply (lookup_union_Some Ma Mb j f Hd) in HMj as [HMj|HMj].
      + destruct (decide (ech o ∈ Ca)) as [HoA|HoA].
        * apply (CLoc _ _ _ _ _ _ _ (Ca ∖ {[ech o]}, <[j := f']> (<[i := e']> Ma))); simpl.
          -- intros x Hx. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->; by eapply elem_of_dom_2.
          -- by eapply p_act_close.
          -- rewrite difference_empty_L, !insert_union_l, fmap_emap_id. f_equal. set_solver.
        * assert (ech o ∈ K) as HoK by set_solver.
          pose proof (p_act_session Ca Ma i e0 (SClose o) e' He0 Hs) as H1. simpl in H1. rewrite difference_empty_L in H1.
          assert (<[i := e']> Ma !! j = Some f) as HMj' by (rewrite lookup_insert_ne; done).
          pose proof (p_act_session Ca (<[i := e']> Ma) j f (SClose (edual o)) f' HMj' Hf) as H2. simpl in H2.
          rewrite difference_empty_L, ech_edual in H2.
          apply (CClose2 _ _ _ _ _ _ _ i j o (Ca, <[i := e']> Ma) (Ca, <[j := f']> (<[i := e']> Ma))); try done.
          -- by eapply elem_of_dom_2.
          -- by eapply elem_of_dom_2.
          -- apply H1. set_solver.
          -- apply H2. set_solver.
          -- simpl. rewrite !insert_union_l. f_equal. set_solver.
      + apply (CCross _ _ _ _ _ _ _ i j (SClose o) (Ca, <[i := e']> Ma) (Cb, <[j := f']> Mb)); simpl.
        * done.
        * by eapply elem_of_dom_2.
        * by eapply elem_of_dom_2.
        * pose proof (p_act_session Ca Ma i e0 (SClose o) e' He0 Hs) as H. simpl in H. rewrite difference_empty_L in H.
          apply H. pose proof (sb _ _ _ _ HMj Hf) as Hf'. simpl in Hf'.
          rewrite ech_edual in Hf'. set_solver.
        * pose proof (p_act_session Cb Mb j f (SClose (edual o)) f' HMj Hf) as H. simpl in H.
          rewrite difference_empty_L in H. apply H. rewrite ech_edual. set_solver.
        * f_equal. rewrite insert_union_l, insert_union_r; [done|]. rewrite lookup_insert_ne by done. by eapply nonea.
    - (* choice *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HMi. injection HMi as <-.
      apply (lookup_union_Some Ma Mb j f Hd) in HMj as [HMj|HMj].
      + apply (CLoc _ _ _ _ _ _ _ (Ca, <[j := f']> (<[i := e']> Ma))); simpl.
        * intros x Hx. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->; by eapply elem_of_dom_2.
        * by eapply p_act_choice.
        * by rewrite difference_empty_L, !insert_union_l, fmap_emap_id.
      + apply (CCross _ _ _ _ _ _ _ i j (SSel o b) (Ca, <[i := e']> Ma) (Cb, <[j := f']> Mb)); simpl.
        * done.
        * by eapply elem_of_dom_2.
        * by eapply elem_of_dom_2.
        * pose proof (p_act_session Ca Ma i e0 (SSel o b) e' He0 Hs) as H. simpl in H. rewrite difference_empty_L in H.
          apply H. pose proof (sb _ _ _ _ HMj Hf) as Hf'. simpl in Hf'.
          rewrite ech_edual in Hf'. set_solver.
        * pose proof (p_act_session Cb Mb j f (SBra (edual o) b) f' HMj Hf) as H. simpl in H.
          rewrite difference_empty_L in H. apply H.
          pose proof (sa _ _ _ _ He0 Hs) as Hs'. simpl in Hs'.
          rewrite ech_edual. set_solver.
        * rewrite difference_empty_L. f_equal. rewrite insert_union_l, insert_union_r; [done|]. rewrite lookup_insert_ne by done. by eapply nonea.
    - (* link *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HM. injection HM as <-.
      pose proof (sa _ _ _ _ He0 Hs) as Hs'. simpl in Hs'.
      rewrite set_map_union_L, !set_map_singleton_L in Hs'.
      destruct (decide (ech o1 ∈ Ca)) as [H1|H1].
      + apply (CLoc _ _ _ _ _ _ _ (Ca ∖ {[ech o1]}, emap (csub o1 o2) <$> <[i := e']> Ma)); simpl.
        * intros x Hx. apply elem_of_singleton in Hx as ->. by eapply elem_of_dom_2.
        * by eapply p_act_link.
        * rewrite difference_empty_L, insert_union_l, map_fmap_union.
          f_equal. set_solver.
      + assert (ech o1 ∈ K) as HK by set_solver.
        apply (CLinkX _ _ _ _ _ _ _ i e0 e' o1 o2); try done.
        * intros H2. eapply p_act_link; [exact He0| |done]. by rewrite (union_comm_L {[o2]}).
        * intros H2. pose proof (p_act_session Ca Ma i e0 (SLink ({[o1]} ∪ {[o2]})) e' He0 Hs) as H. simpl in H.
          rewrite difference_empty_L in H. apply H. rewrite set_map_union_L, !set_map_singleton_L. set_solver.
        * by rewrite insert_union_l, map_fmap_union.
    - (* offer *)
      rewrite (lookup_union_Some_l _ _ _ _ He0) in HM. injection HM as <-.
      assert (sentc σ ## Cb) as Hs' by (apply (proj2 (Ha i e0 σ e' He0 Hs)); set_solver).
      apply (CLoc _ _ _ _ _ _ _ (Ca ∖ sentc σ, <[i := e']> Ma)); simpl.
      + intros x Hx. apply elem_of_singleton in Hx as ->. by eapply elem_of_dom_2.
      + eapply p_act_session; [exact He0|exact Hs|set_solver].
      + rewrite insert_union_l, fmap_emap_id. f_equal. set_solver.
  Qed.
End side.

(** Every step of a composite is a step of one of its sides. *)
Theorem cstep_inv C1 C2 K M1 M2 ev q' :
  M1 ##ₘ M2 → ract M1 C1 C2 → ract M2 C2 C1 → C1 ## C2 → C1 ## K → C2 ## K →
  istep (C1 ∪ C2 ∪ K, M1 ∪ M2) ev q' →
  cside C1 C2 K M1 M2 ev q' ∨ cside C2 C1 K M2 M1 ev q'.
Proof.
  intros Hd H1 H2 H12 H1K H2K Hst. pose proof (istep_actor _ _ _ Hst) as Hi. simpl in Hi.
  rewrite dom_union_L, elem_of_union in Hi. destruct Hi as [Hi|Hi].
  - left. by apply side_inv.
  - right. assert (istep (C2 ∪ C1 ∪ K, M2 ∪ M1) ev q') as Hst'.
    { by rewrite (union_comm_L C2 C1), (map_union_comm M2 M1) by (by apply map_disjoint_sym). }
    apply (side_inv C2 C1 K M2 M1); [by apply map_disjoint_sym|done|done|set_solver|done|done|exact Hst'|exact Hi].
Qed.
