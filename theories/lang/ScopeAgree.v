(** * Agreement of the scope semantics (clean scope, version 2)

    The step relation keeps C at an offer ([p_act_session]). The old
    relation, kept here as [istep_old], removed the channels of a sent
    value. The τ fragments are the same relation, so closed reduction and
    deadlock freedom agree on every configuration ([istep_agree] and its
    corollaries). Every predicate over τ runs ([lock_free] among them)
    reads [itstep] alone, which [itstep_agree] equates with the old one.

    Two alternatives for the guards of close and link are checked here.
    A close without its guard changes closed reduction on a configuration
    whose channels are all restricted ([guard_free_close_disagrees]). A
    growing set K of retired names, checked by close and link, agrees with
    the guards on every configuration of [kinv] ([kstep_agree]), and every
    τ step keeps [kinv] ([kstep_kinv]). *)

From stdpp Require Import relations.
From GV Require Import lang.Safety.

(** ** The old step relation *)

Inductive istep_old : config → event → config → Prop :=
  | o_act_beta C M i α e e' :
      M !! i = Some e → tstep e α e' → beta_lbl α →
      istep_old (C, M) (EvSolo i α PickNone) (C, <[i := e']> M)
  | o_act_new C M i e c e' :
      M !! i = Some e → tstep e (LNew c) e' →
      c ∉ C → c ∉ echans (soup M) →
      istep_old (C, M) (EvSolo i (LNew c) PickNone) (C ∪ {[c]}, <[i := e']> M)
  | o_act_spawn C M i j e v e' :
      M !! i = Some e → tstep e (LSpawn v) e' → M !! j = None →
      istep_old (C, M) (EvSolo i (LSpawn v) (PickChild j)) (C, <[j := App v EUnit]> (<[i := e']> M))
  | o_act_msg C M i j o v e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SSend o v)) e' → tstep f (LSess (SRecv o‾ v)) f' →
      istep_old (C, M) (EvSync i j (SSend o v)) (C, <[j := f']> (<[i := e']> M))
  | o_act_close C M i j o e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose o‾)) f' → ech o ∈ C →
      istep_old (C, M) (EvSync i j (SClose o)) (C ∖ {[ech o]}, <[j := f']> (<[i := e']> M))
  | o_act_choice C M i j o b e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra o‾ b)) f' →
      istep_old (C, M) (EvSync i j (SSel o b)) (C, <[j := f']> (<[i := e']> M))
  | o_act_link C M i e o1 o2 e' :
      M !! i = Some e → tstep e (LSess (SLink {[o1; o2]})) e' → ech o1 ∈ C →
      istep_old (C, M) (EvSolo i (LSess (SLink {[o1; o2]})) (PickLink o1 o2))
        (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> M))
  | o_act_session C M i e σ e' :
      M !! i = Some e → tstep e (LSess σ) e' → subjs σ ## C →
      istep_old (C, M) (EvOffer i σ) (C ∖ sentc σ, <[i := e']> M).

(** The scope update of the old relation at an offer. *)
Definition sentc_ev (ev : event) : gset chan :=
  match ev with EvOffer _ σ => sentc σ | _ => ∅ end.

Definition scope_old (ev : event) (q : config) : config := (q.1 ∖ sentc_ev ev, q.2).

(** ** Agreement on every configuration *)

Theorem istep_agree q ev q' :
  istep_old q ev q' ↔ ∃ q0, istep q ev q0 ∧ q' = scope_old ev q0.
Proof.
  split.
  - destruct 1.
    + eexists. split; [by eapply p_act_beta|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_new|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_spawn|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_msg|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_close|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_choice|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_link|]. unfold scope_old. simpl. by rewrite difference_empty_L.
    + eexists. split; [by eapply p_act_session|]. done.
  - intros (q0 & Hst & ->). destruct Hst; unfold scope_old; simpl; rewrite ?difference_empty_L.
    + by eapply o_act_beta.
    + by eapply o_act_new.
    + by eapply o_act_spawn.
    + by eapply o_act_msg.
    + by eapply o_act_close.
    + by eapply o_act_choice.
    + by eapply o_act_link.
    + by eapply o_act_session.
Qed.

Lemma ev_tau_sentc ev : ev_tau ev → sentc_ev ev = ∅.
Proof. destruct ev; unfold ev_tau; simpl; [done|done|discriminate]. Qed.

Corollary istep_tau_agree q ev q' : ev_tau ev → istep_old q ev q' ↔ istep q ev q'.
Proof.
  intros Hτ. rewrite istep_agree. split.
  - intros (q0 & H & ->). unfold scope_old. rewrite (ev_tau_sentc _ Hτ), difference_empty_L.
    destruct q0. exact H.
  - intros H. exists q'. split; [done|]. unfold scope_old. rewrite (ev_tau_sentc _ Hτ), difference_empty_L.
    by destruct q'.
Qed.

Definition itstep_old (q : config) (ev : event) (q' : config) : Prop := istep_old q ev q' ∧ ev_tau ev.

Corollary itstep_agree q ev q' : itstep_old q ev q' ↔ itstep q ev q'.
Proof.
  unfold itstep_old, itstep. split; intros [H Hτ]; (split; [|done]); by apply (istep_tau_agree q ev q' Hτ).
Qed.

Definition pstep_old (p : proc) (π : plabel) (p' : proc) : Prop :=
  ∃ q ev q', erase q = p ∧ istep_old q ev q' ∧ erase q' = p' ∧ ev_plabel ev = π.
Definition preduction_old (p p' : proc) : Prop := pstep_old p PTau p'.
Definition safe_old (p : proc) : Prop := terminated p ∨ ∃ p', preduction_old p p'.
Definition deadlock_free_old (p : proc) : Prop := ∀ p', rtc preduction_old p p' → safe_old p'.

Corollary preduction_agree p p' : preduction_old p p' ↔ preduction p p'.
Proof.
  unfold preduction_old, preduction, pstep_old, pstep. split.
  - intros (q & ev & q' & Hq & Hst & Hq' & Hπ). exists q, ev, q'. split_and!; [done| |done|done].
    by apply (istep_tau_agree q ev q' Hπ).
  - intros (q & ev & q' & Hq & Hst & Hq' & Hπ). exists q, ev, q'. split_and!; [done| |done|done].
    by apply (istep_tau_agree q ev q' Hπ).
Qed.

Corollary pred_star_agree p p' : rtc preduction_old p p' ↔ pred_star p p'.
Proof.
  split; induction 1 as [|x y z H _ IH]; [done| |done|].
  - eapply rtc_l; [|exact IH]. by apply preduction_agree.
  - eapply rtc_l; [|exact IH]. by apply preduction_agree.
Qed.

Corollary deadlock_free_agree p : deadlock_free_old p ↔ deadlock_free p.
Proof.
  unfold deadlock_free_old, deadlock_free, safe_old, safe. split.
  - intros H p' Hs. destruct (H p' (proj2 (pred_star_agree p p') Hs)) as [Ht|[p'' Hp]];
      [by left|right; exists p''; by apply preduction_agree].
  - intros H p' Hs. destruct (H p' (proj1 (pred_star_agree p p') Hs)) as [Ht|[p'' Hp]];
      [by left|right; exists p''; by apply preduction_agree].
Qed.

(** ** The ends a step mentions *)

(** The ends a label acts on. *)
Definition lsubj (α : tlabel) : gset cend :=
  match α with
  | LSess (SSend o _) | LSess (SRecv o _) | LSess (SClose o)
  | LSess (SSel o _) | LSess (SBra o _) => {[o]}
  | LSess (SLink os) => os
  | _ => ∅
  end.

(** The ends a label brings into the thread, and those it moves out. *)
Definition lin (α : tlabel) : gset cend :=
  match α with LNew c => {[c⁺; c⁻]} | LSess (SRecv _ v) => fends v | _ => ∅ end.

Definition lout (α : tlabel) : gset cend :=
  match α with LSpawn v | LSess (SSend _ v) => fends v | _ => ∅ end.

Lemma fends_subst1 v e : fends (subst1 v e) ⊆ fends e ∪ fends v.
Proof. apply fends_subst. apply allfv_forall. intros [|x]; simpl; set_solver. Qed.

Lemma fends_subst2 u v e : fends (subst2 u v e) ⊆ fends e ∪ (fends u ∪ fends v).
Proof. apply fends_subst. apply allfv_forall. intros [|[|x]]; simpl; set_solver. Qed.

Lemma tstep_lsubj e α e' : tstep e α e' → lsubj α ⊆ fends e.
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH].
  - destruct Hh; simpl; set_solver.
  - etrans; [exact IH|]. destruct f; simpl; set_solver.
Qed.

Lemma tstep_lout e α e' : tstep e α e' → lout α ⊆ fends e.
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH].
  - destruct Hh; simpl; set_solver.
  - etrans; [exact IH|]. destruct f; simpl; set_solver.
Qed.

Lemma tstep_post e α e' : tstep e α e' → fends e' ⊆ fends e ∪ lin α.
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH].
  - destruct Hh; simpl;
      try match goal with
      | |- fends (subst1 ?v ?e) ⊆ _ => pose proof (fends_subst1 v e) as Hsb; simpl in Hsb
      | |- fends (subst2 ?u ?v ?e) ⊆ _ => pose proof (fends_subst2 u v e) as Hsb
      end; set_solver.
  - destruct f; simpl; set_solver.
Qed.

Lemma elem_of_echans_soup c (M : gmap nat expr) :
  c ∈ echans (soup M) ↔ ∃ i e o, M !! i = Some e ∧ o ∈ fends e ∧ ech o = c.
Proof.
  rewrite elem_of_echans. split.
  - intros (e & He & Hc). apply elem_of_soup in He as [i Hi]. apply elem_of_fchans in Hc as (o & Ho & Ec).
    by exists i, e, o.
  - intros (i & e & o & Hi & Ho & Ec). exists e. split; [apply elem_of_soup; eauto|].
    apply elem_of_fchans. eauto.
Qed.

(** ** A growing set of retired names

    Configurations (C, K, M), K the retired names. Close and link ask that
    the channel is not retired, in place of restricted, and retire it.
    New takes the name out of K, so a retired name that no thread mentions
    may come back. Only the τ rules, the closed semantics. *)

Definition kconfig : Type := gset chan * gset chan * gmap nat expr.

Inductive kstep : kconfig → event → kconfig → Prop :=
  | k_act_beta C K M i α e e' :
      M !! i = Some e → tstep e α e' → beta_lbl α →
      kstep (C, K, M) (EvSolo i α PickNone) (C, K, <[i := e']> M)
  | k_act_new C K M i e c e' :
      M !! i = Some e → tstep e (LNew c) e' → c ∉ C → c ∉ echans (soup M) →
      kstep (C, K, M) (EvSolo i (LNew c) PickNone) (C ∪ {[c]}, K ∖ {[c]}, <[i := e']> M)
  | k_act_spawn C K M i j e v e' :
      M !! i = Some e → tstep e (LSpawn v) e' → M !! j = None →
      kstep (C, K, M) (EvSolo i (LSpawn v) (PickChild j)) (C, K, <[j := App v EUnit]> (<[i := e']> M))
  | k_act_msg C K M i j o v e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SSend o v)) e' → tstep f (LSess (SRecv o‾ v)) f' →
      kstep (C, K, M) (EvSync i j (SSend o v)) (C, K, <[j := f']> (<[i := e']> M))
  | k_act_close C K M i j o e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose o‾)) f' → ech o ∉ K →
      kstep (C, K, M) (EvSync i j (SClose o)) (C ∖ {[ech o]}, K ∪ {[ech o]}, <[j := f']> (<[i := e']> M))
  | k_act_choice C K M i j o b e e' f f' :
      i ≠ j → M !! i = Some e → M !! j = Some f →
      tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra o‾ b)) f' →
      kstep (C, K, M) (EvSync i j (SSel o b)) (C, K, <[j := f']> (<[i := e']> M))
  | k_act_link C K M i e o1 o2 e' :
      M !! i = Some e → tstep e (LSess (SLink {[o1; o2]})) e' → ech o1 ∉ K →
      kstep (C, K, M) (EvSolo i (LSess (SLink {[o1; o2]})) (PickLink o1 o2))
        (C ∖ {[ech o1]}, K ∪ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> M)).

Definition kpost (K : gset chan) (ev : event) : gset chan :=
  match ev with
  | EvSolo _ (LNew c) _ => K ∖ {[c]}
  | EvSync _ _ (SClose o) => K ∪ {[ech o]}
  | EvSolo _ (LSess (SLink _)) (PickLink o1 _) => K ∪ {[ech o1]}
  | _ => K
  end.

(** The class: restricted and retired names are apart, and every end a
    thread mentions is of one of them. It holds of every configuration
    whose channels are all restricted, at K = ∅. *)
Definition kinv (q : kconfig) : Prop := q.1.1 ## q.1.2 ∧ echans (soup q.2) ⊆ q.1.1 ∪ q.1.2.

Lemma kinv_closed C M : echans (soup M) ⊆ C → kinv (C, ∅, M).
Proof. intros H. split; simpl; set_solver. Qed.

Theorem kstep_agree C K M ev C' K' M' : kinv (C, K, M) →
  kstep (C, K, M) ev (C', K', M') ↔ itstep (C, M) ev (C', M') ∧ K' = kpost K ev.
Proof.
  intros [HCK HM]. simpl in HCK, HM.
  assert (∀ i e o α e', M !! i = Some e → tstep e α e' → o ∈ lsubj α → ech o ∈ C ∪ K) as Hsub.
  { intros i e o α e' Hi Hs Ho. apply HM. apply elem_of_echans_soup. exists i, e, o.
    split_and!; [done|by apply (tstep_lsubj e α e' Hs)|done]. }
  split.
  - intros Hst. inversion Hst as [C0 K0 M0 i α e e' Hi Hs Hα|C0 K0 M0 i e c e' Hi Hs Hc Hce
      |C0 K0 M0 i j e v e' Hi Hs Hj|C0 K0 M0 i j o v e e' f f' Hij Hi Hj He Hf
      |C0 K0 M0 i j o e e' f f' Hij Hi Hj He Hf HK|C0 K0 M0 i j o b e e' f f' Hij Hi Hj He Hf
      |C0 K0 M0 i e o1 o2 e' Hi Hs HK]; subst.
    + split; [split; [by eapply p_act_beta|done]|]. by destruct Hα as [-> | ->].
    + split; [split; [by eapply p_act_new|done]|done].
    + split; [split; [by eapply p_act_spawn|done]|done].
    + split; [split; [by eapply p_act_msg|done]|done].
    + split; [split; [|done]|done]. eapply p_act_close; [done|done|done|done|done|].
      assert (ech o ∈ C ∪ K) as Ho by (apply (Hsub i e o _ e' Hi He); simpl; set_solver).
      set_solver.
    + split; [split; [by eapply p_act_choice|done]|done].
    + split; [split; [|done]|done]. eapply p_act_link; [done|done|].
      assert (ech o1 ∈ C ∪ K) as Ho by (apply (Hsub i e o1 _ e' Hi Hs); simpl; set_solver).
      set_solver.
  - intros [[Hst Hτ] ->]. inversion Hst as [C0 M0 i α e e' Hi Hs Hα|C0 M0 i e c e' Hi Hs Hc Hce
      |C0 M0 i j e v e' Hi Hs Hj|C0 M0 i j o v e e' f f' Hij Hi Hj He Hf
      |C0 M0 i j o e e' f f' Hij Hi Hj He Hf HC|C0 M0 i j o b e e' f f' Hij Hi Hj He Hf
      |C0 M0 i e o1 o2 e' Hi Hs HC|C0 M0 i e σ e' Hi Hs HC]; subst.
    + destruct Hα as [-> | ->]; simpl; (eapply k_act_beta; [done|done|unfold beta_lbl; auto]).
    + simpl. by eapply k_act_new.
    + simpl. by eapply k_act_spawn.
    + simpl. by eapply k_act_msg.
    + simpl. eapply k_act_close; [done|done|done|done|done|]. set_solver.
    + simpl. by eapply k_act_choice.
    + simpl. eapply k_act_link; [done|done|]. set_solver.
    + unfold ev_tau in Hτ. simpl in Hτ. discriminate.
Qed.

Lemma kinv_intro (C K : gset chan) M :
  C ## K → (∀ i e o, M !! i = Some e → o ∈ fends e → ech o ∈ C ∪ K) → kinv (C, K, M).
Proof.
  intros HCK HM. split; [done|]. simpl. intros c (i & e & o & Hi & Ho & <-)%elem_of_echans_soup.
  by apply (HM i e o).
Qed.

Lemma kinv_elim C K M i e o : kinv (C, K, M) → M !! i = Some e → o ∈ fends e → ech o ∈ C ∪ K.
Proof. intros [_ HM] Hi Ho. apply HM, elem_of_echans_soup. by exists i, e, o. Qed.

Lemma union_retire (C K : gset chan) c x : x ∈ C ∪ K → x ∈ (C ∖ {[c]}) ∪ (K ∪ {[c]}).
Proof. intros H. destruct (decide (x = c)); set_solver. Qed.

Lemma kstep_kinv q ev q' : kinv q → kstep q ev q' → kinv q'.
Proof.
  intros Hinv Hst. pose proof Hinv as [HCK _].
  destruct Hst as [C K M i α e e' Hi Hs Hα|C K M i e c e' Hi Hs Hc Hce
      |C K M i j e v e' Hi Hs Hj|C K M i j o v e e' f f' Hij Hi Hj He Hf
      |C K M i j o e e' f f' Hij Hi Hj He Hf HK|C K M i j o b e e' f f' Hij Hi Hj He Hf
      |C K M i e o1 o2 e' Hi Hs HK]; simpl in HCK.
  - apply kinv_intro; [done|]. intros t g u Ht Hu.
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu)].
    pose proof (tstep_post _ _ _ Hs) as Hp. destruct Hα as [-> | ->]; simpl in Hp;
      (apply (kinv_elim _ _ _ _ _ _ Hinv Hi); set_solver).
  - apply kinv_intro; [set_solver|]. intros t g u Ht Hu.
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]].
    + pose proof (tstep_post _ _ _ Hs) as Hp. simpl in Hp. apply Hp in Hu.
      apply elem_of_union in Hu as [Hu|Hu].
      * pose proof (kinv_elim _ _ _ _ _ _ Hinv Hi Hu) as A.
        assert (ech u ≠ c) as Nc.
        { intros Ec. apply Hce. apply elem_of_echans_soup. by exists i, e, u. }
        set_solver.
      * apply elem_of_union in Hu as [Hu|Hu]; apply elem_of_singleton in Hu as ->; simpl; set_solver.
    + pose proof (kinv_elim _ _ _ _ _ _ Hinv Ht Hu) as A.
      assert (ech u ≠ c) as Nc.
      { intros Ec. apply Hce. apply elem_of_echans_soup. by exists t, g, u. }
      set_solver.
  - apply kinv_intro; [done|]. intros t g u Ht Hu.
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]].
    + simpl in Hu. rewrite union_empty_r_L in Hu. pose proof (tstep_lout _ _ _ Hs) as Hp. simpl in Hp.
      apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
    + apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu)].
      pose proof (tstep_post _ _ _ Hs) as Hp. simpl in Hp.
      apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
  - apply kinv_intro; [done|]. intros t g u Ht Hu.
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]].
    + pose proof (tstep_post _ _ _ Hf) as Hp. simpl in Hp. apply Hp in Hu.
      apply elem_of_union in Hu as [Hu|Hu]; [exact (kinv_elim _ _ _ _ _ _ Hinv Hj Hu)|].
      pose proof (tstep_lout _ _ _ He) as Hq. simpl in Hq. apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
    + apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu)].
      pose proof (tstep_post _ _ _ He) as Hp. simpl in Hp.
      apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
  - apply kinv_intro; [set_solver|]. intros t g u Ht Hu.
    enough (ech u ∈ C ∪ K) as Hu' by (by apply union_retire).
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]].
    + pose proof (tstep_post _ _ _ Hf) as Hp. simpl in Hp. apply (kinv_elim _ _ _ _ _ _ Hinv Hj). set_solver.
    + apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu)].
      pose proof (tstep_post _ _ _ He) as Hp. simpl in Hp.
      apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
  - apply kinv_intro; [done|]. intros t g u Ht Hu.
    apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]].
    + pose proof (tstep_post _ _ _ Hf) as Hp. simpl in Hp. apply (kinv_elim _ _ _ _ _ _ Hinv Hj). set_solver.
    + apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu)].
      pose proof (tstep_post _ _ _ He) as Hp. simpl in Hp.
      apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver.
  - apply kinv_intro; [set_solver|]. intros t g u Ht Hu.
    apply lookup_fmap_Some in Ht as (g0 & <- & Ht). rewrite fends_emap in Hu.
    apply elem_of_map in Hu as (u0 & -> & Hu0).
    assert (ech u0 ∈ C ∪ K) as A0.
    { apply lookup_insert_Some in Ht as [[<- <-]|[_ Ht]]; [|exact (kinv_elim _ _ _ _ _ _ Hinv Ht Hu0)].
      pose proof (tstep_post _ _ _ Hs) as Hp. simpl in Hp. apply (kinv_elim _ _ _ _ _ _ Hinv Hi). set_solver. }
    assert (ech o2 ∈ C ∪ K) as A2.
    { apply (kinv_elim _ _ _ _ _ _ Hinv Hi). apply (tstep_lsubj _ _ _ Hs). simpl. set_solver. }
    assert (ech (csub o1 o2 u0) = ech u0 ∨ ech (csub o1 o2 u0) = ech o2) as Hc.
    { unfold csub. case_decide; [by right|]. case_decide; [right; apply ech_edual|by left]. }
    apply union_retire. by destruct Hc as [-> | ->].
Qed.

(** ** A close without its guard

    Every channel of [q_dup] is restricted, and each end sits in one
    thread, twice. Today the first close is τ and the second pair is
    stuck, so the configuration is not deadlock free. A close without its
    guard closes the pair again and terminates. *)

Definition gc : chan := "c".
Definition dclose (o : cend) : expr := LetU (EClose (Chan o)) (EClose (Chan o)).

Definition q_dup : config := ({[gc]}, <[1 := dclose (gc⁻)]> {[0 := dclose (gc⁺)]}).
Definition q_stuck : config := (∅, <[1 := EClose (Chan (gc⁻))]> {[0 := EClose (Chan (gc⁺))]}).

Definition gf_close (q : config) (ev : event) (q' : config) : Prop :=
  ∃ C M i j o e e' f f', q = (C, M) ∧ ev = EvSync i j (SClose o) ∧ i ≠ j ∧
    M !! i = Some e ∧ M !! j = Some f ∧
    tstep e (LSess (SClose o)) e' ∧ tstep f (LSess (SClose o‾)) f' ∧
    q' = (C ∖ {[ech o]}, <[j := f']> (<[i := e']> M)).

Lemma close_only o α e' : tstep (EClose (Chan o)) α e' → α = LSess (SClose o).
Proof.
  intros Hs. destruct (act_step _ _ _ Hs) as (a & Ha & Hoff). simpl in Ha. injection Ha as <-.
  destruct α as [| | | |[]]; simpl in Hoff; try contradiction. by subst.
Qed.

Lemma stuck_thread i e :
  (<[1 := EClose (Chan (gc⁻))]> {[0 := EClose (Chan (gc⁺))]} : gmap nat expr) !! i = Some e →
  ∃ o, e = EClose (Chan o).
Proof. rewrite lookup_insert_Some, lookup_singleton_Some. intros [[_ <-]|[_ [_ <-]]]; eauto. Qed.

Lemma close_step o : tstep (EClose (Chan o)) (LSess (SClose o)) EUnit.
Proof. apply tstep_head. constructor. Qed.

Lemma dclose_step o : tstep (dclose o) (LSess (SClose o)) (LetU EUnit (EClose (Chan o))).
Proof. apply (tstep_fill (FLetU _) (EClose (Chan o)) _ EUnit I). apply close_step. Qed.

Lemma unit_step e : tstep (LetU EUnit e) LBeta e.
Proof. apply tstep_head. constructor. Qed.

Lemma q_stuck_stuck : stuck q_stuck.
Proof.
  intros ev q' [Hst Hτ]. unfold q_stuck in Hst.
  inversion Hst; subst;
    repeat match goal with
    | H : _ !! _ = Some ?e, Hs : tstep ?e _ _ |- _ =>
        let o := fresh "o" in
        destruct (stuck_thread _ _ H) as [o ->]; apply close_only in Hs; clear H
    end;
    try discriminate; try set_solver.
  all: first [match goal with H : beta_lbl _ |- _ => destruct H; congruence end
             |unfold ev_tau in Hτ; simpl in Hτ; discriminate].
Qed.

Theorem guard_free_close_disagrees :
  echans (soup q_dup.2) ⊆ q_dup.1 ∧ itsteps q_dup q_stuck ∧ stuck q_stuck ∧
  ¬ terminated (erase q_stuck) ∧
  ∃ ev q', gf_close q_stuck ev q' ∧ ev_tau ev ∧ terminated (erase q').
Proof.
  split_and!.
  - intros c (i & e & o & Hi & Ho & <-)%elem_of_echans_soup. simpl in Hi.
    apply lookup_insert_Some in Hi as [[_ <-]|[_ Hi]]; [|apply lookup_singleton_Some in Hi as [_ <-]];
      simpl in Ho; apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; simpl; set_solver.
  - eapply rtc_l.
    { exists (EvSync 0 1 (SClose (gc⁺))). split; [|done].
      eapply (p_act_close _ _ 0 1 (gc⁺)); [done| |by rewrite lookup_insert_eq|apply dclose_step|apply dclose_step|].
      - rewrite lookup_insert_ne by done; apply lookup_singleton_eq.
      - simpl. set_solver. }
    rewrite (insert_insert_ne _ 0 1) by done. rewrite insert_insert_eq, insert_singleton.
    eapply rtc_l.
    { exists (EvSolo 0 LBeta PickNone). split; [|done].
      eapply (p_act_beta _ _ 0); [|apply unit_step|by left].
      rewrite lookup_insert_ne by done; apply lookup_singleton_eq. }
    rewrite (insert_insert_ne _ 0 1) by done. rewrite insert_singleton.
    eapply rtc_l.
    { exists (EvSolo 1 LBeta PickNone). split; [|done].
      eapply (p_act_beta _ _ 1); [by rewrite lookup_insert_eq|apply unit_step|by left]. }
    rewrite insert_insert_eq. unfold q_stuck. rewrite difference_diag_L. done.
  - exact q_stuck_stuck.
  - intros (v & E & Heq & Hv & HE). unfold erase, q_stuck in Heq. simpl in Heq. injection Heq as Hs.
    assert (v ∈ soup (<[1 := EClose (Chan (gc⁻))]> {[0 := EClose (Chan (gc⁺))]})) as Hin
      by (rewrite Hs; multiset_solver).
    apply elem_of_soup in Hin as [i Hi]. destruct (stuck_thread _ _ Hi) as [o ->].
    simpl in Hv. done.
  - exists (EvSync 0 1 (SClose (gc⁺))), (∅ ∖ {[gc]}, <[1 := EUnit]> (<[0 := EUnit]>
      (<[1 := EClose (Chan (gc⁻))]> {[0 := EClose (Chan (gc⁺))]}))).
    split_and!.
    + exists ∅, (<[1 := EClose (Chan (gc⁻))]> {[0 := EClose (Chan (gc⁺))]}), 0, 1, (gc⁺),
        (EClose (Chan (gc⁺))), EUnit, (EClose (Chan (gc⁻))), EUnit.
      split_and!; [done|done|done| |by rewrite lookup_insert_eq|apply close_step|apply close_step|done].
      rewrite lookup_insert_ne by done; apply lookup_singleton_eq.
    + done.
    + rewrite (insert_insert_ne _ 0 1) by done. rewrite insert_insert_eq, insert_singleton.
      assert ((∅ ∖ {[gc]} : gset chan) = ∅) as -> by set_solver.
      exists EUnit, {[+ EUnit +]}. unfold erase. simpl. split_and!.
      * f_equal. rewrite soup_insert by (by rewrite lookup_singleton_ne).
        rewrite <-insert_empty, soup_insert, soup_empty by done. multiset_solver.
      * done.
      * intros e He. by apply gmultiset_elem_of_singleton in He.
Qed.
