(** * Adequacy of P_Ξ, the lock-free process relation with held ends

      plf_adequacy : wranked R → hifc q.1 Ξ = ∅ →
                     (∀ n, Pm live (Some (Some N)) n R Ξ T q) → lock_free (erase q)

    Without the fields [hk_fit] and [hk_busy] of P-Held the statement is
    false. The counterexample and the fix are X9 of
    .claude/notes/redesign/p-xi-log.md; the liveness of a restricted end
    is now [hk_shape] (C12, §8 of p-xi-internal-protocols.md).

    The proof instantiates [lf_run_criterion] (lockfree/Criterion.v) along
    one weakly fair maximal run r, with a world and held ends (W_k, Ξ_k)
    at every position ([prun]). A step of P_Ξ gives a successor at every
    level below, and [exist_prop] picks one for every level ([PX_step]).
    The interface stays empty along the run ([closed_next]).

    - The dependency [wt k t s]: t is pending on an end o and s holds the
      dual end o‾ in Ξ_k. Ξ_k is a map, so the holder is unique.
    - Local progress: the holder of o‾ has a redex ([hk_busy], o‾ is held
      by [hk_restr] and never idle by [hk_shape]). It is
      administrative, or on o‾ (the two labels fit by [hk_fit], so the
      redexes are [compat], [lfit_compat]), or on an end below o
      ([hready] and the points of [hk_dual]). By well-founded induction
      on the point under ≺_W.
    - The rank of t is the point of o in Ξ_k, stable while t does not act.
    - The measure of t is the credit of o‾ in Ξ_k, lowered by [hdec] when
      the holder acts on another end, by [hmove] when it sends o‾, and by
      the tickets of a link of o‾ ([hlinkok], [hk_tsum], [tlink_tpair_lt]).
      A spawn hands o‾ to a child at its credit ([pstay], the [tRs] case).
    - Restricted links and no free divergence come from P along every
      closed run of q ([PX_steps], [PX_acc]); a link of two interface
      ends would be an offer, which Q-Link refuses at the empty
      interface ([PX_link_closed]). A link that releases a channel
      renames no end that stays held ([link_cases], [link_sub_off]). *)

From stdpp Require Import relations.
From GV Require Export soup.LFRunFacts soup.LinkMaps soup.Relabel relation.MPClosure lockfree.Criterion.
#[local] Set Default Proof Using "All".

(** ** Facts of one configuration *)

Definition closedX (q : config) (Ξ : held) : Prop := ∀ o, o ∈ dom Ξ → ech o ∈ q.1.

Lemma hifc_empty C Ξ : hifc C Ξ = ∅ ↔ ∀ o, o ∈ dom Ξ → ech o ∈ C.
Proof.
  unfold hifc. rewrite map_empty_filter. split.
  - intros H o (he & Ho)%elem_of_dom. destruct (decide (ech o ∈ C)) as [?|Hn]; [done|].
    exfalso. apply (H o he.2); [|done]. unfold hview. by rewrite lookup_fmap, Ho.
  - intros H o en Ho. simpl. unfold hview in Ho. rewrite lookup_fmap in Ho.
    apply fmap_Some in Ho as (he & Ho & _). intros Hn. apply Hn, H. by apply elem_of_dom_2 in Ho.
Qed.

Lemma pt_dual_ne' x : pt_dual x ≠ x.
Proof. destruct x as [a b c]. unfold pt_dual. simpl. intros E. injection E. destruct b; discriminate. Qed.

Lemma ech_eq o k : ech k = ech o → k = o ∨ k = edual o.
Proof. destruct o, k; simpl; intros ->; auto. Qed.

Lemma lookup_hown' (A : gset cend) j Ξ o :
  hown A j Ξ !! o = (λ he : hentry, if decide (o ∈ A) then (j, he.2) else he) <$> Ξ !! o.
Proof. unfold hown. rewrite map_lookup_imap. by destruct (Ξ !! o). Qed.

Lemma lookup_hentry Ξ o i en : Ξ !! o = Some (i, en) → hview Ξ !! o = Some en.
Proof. intros H. unfold hview. by rewrite lookup_fmap, H. Qed.

(** Two redexes on the two ends of a channel whose labels fit are
    compatible. *)
Lemma lfit_compat a1 a2 σ1 σ2 o :
  offers a1 (LSess σ1) → offers a2 (LSess σ2) → aend a1 = Some o → aend a2 = Some (edual o) →
  lfit σ1 σ2 → compat a1 a2.
Proof.
  intros H1 H2 Ho1 Ho2 Hf.
  destruct a1; simpl in Ho1; simplify_eq; destruct a2; simpl in Ho2; simplify_eq;
    destruct σ1; simpl in H1; try done; destruct σ2; simpl in H2; try done; simpl in Hf |- *; done.
Qed.

Lemma rend_of q t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → rend q t = Some o.
Proof. intros He Ha Ho. unfold rend. by rewrite He; simpl; rewrite Ha. Qed.

Lemma rend_emap q t g e a1 o : q.2 !! t = Some (emap g e) → act e = Some a1 → aend a1 = Some o →
  rend q t = Some (g o).
Proof. intros He Ha Ho. unfold rend. rewrite He. simpl. rewrite act_emap, Ha. simpl. by apply aend_amap. Qed.

Lemma pend_cases q t : pend q t →
  ∃ e a1, q.2 !! t = Some e ∧ act e = Some a1 ∧
    ((∃ o1 o2, a1 = ALink o1 o2) ∨ ∃ o, aend a1 = Some o ∧ rend q t = Some o).
Proof.
  intros (e & a1 & He & Ha & Hs). exists e, a1. split_and!; [done|done|].
  destruct a1; simpl in Hs; try (by destruct Hs); eauto.
  all: right; eexists; split; [done|]; unfold rend; by rewrite He; simpl; rewrite Ha.
Qed.

Lemma npend_end q t : npend q t → ∃ e a1 o, q.2 !! t = Some e ∧ act e = Some a1 ∧ aend a1 = Some o ∧ rend q t = Some o.
Proof.
  intros [Hp Hna]. destruct (pend_cases q t Hp) as (e & a1 & He & Ha & [(o1 & o2 & ->)|(o & Ho & Hr)]).
  - exfalso. apply Hna. by exists e, (ALink o1 o2).
  - eauto 10.
Qed.

Lemma compat_enabled' q t s e es a1 a2 :
  t ≠ s → q.2 !! t = Some e → q.2 !! s = Some es → act e = Some a1 → act es = Some a2 → compat a1 a2 →
  (∀ o, a1 = AClose o → ech o ∈ q.1) → tenabled q t.
Proof. destruct q as [C M]. apply compat_enabled. Qed.

Section hok_facts.
  Context (N : fuel) (T : ty) (q : config) (Ξ : held) (Hh : hok N T q Ξ) (Hc : closedX q Ξ).

  (** A thread holds the end of its redex. *)
  Lemma held_redex t e a o : q.2 !! t = Some e → act e = Some a → aend a = Some o → holds Ξ t o.
  Proof.
    intros He Ha Ho. destruct (aend_step e a o Ha Ho) as (σ & e' & Hs & Hσ).
    apply (hk_redex Hh).
    - exists e, σ, e'. split_and!; [done|done|]. rewrite Hσ. set_solver.
    - right. intros (e0 & os & e0' & He0 & Hs0). rewrite He in He0. injection He0 as <-.
      destruct (act_step _ _ _ Hs0) as (a' & Ha' & Hoff). rewrite Ha in Ha'. injection Ha' as <-.
      exact (aend_not_link _ _ _ Ho Hoff).
  Qed.

  Lemma held_closed t o : holds Ξ t o → ech o ∈ q.1.
  Proof. intros [en Ho]. apply Hc. by apply elem_of_dom_2 in Ho. Qed.

  (** The dual end of a held end is held by a thread. *)
  Lemma partner_of t o : holds Ξ t o → ∃ s en, Ξ !! edual o = Some (s, en) ∧ ∃ es, q.2 !! s = Some es.
  Proof.
    intros Hho. pose proof (hk_restr Hh o (held_closed t o Hho) ltac:(destruct Hho as [? Hx]; by apply elem_of_dom_2 in Hx))
      as Hd. apply elem_of_dom in Hd as [[s en] Hs].
    exists s, en. split; [done|]. exact (hk_thread Hh _ _ _ Hs).
  Qed.

  Lemma holder_act o s en : Ξ !! o = Some (s, en) → ¬ idle en.1.1 → ∃ es a, q.2 !! s = Some es ∧ act es = Some a.
  Proof.
    intros Ho Hi. destruct (hk_busy Hh o s en Ho Hi) as (es & α & e' & Hes & Hs).
    destruct (act_step _ _ _ Hs) as (a & Ha & _). eauto.
  Qed.

  (** The dual end of a waited-on end is restricted and held, hence not
      idle ([hk_shape]). *)
  Lemma partner_busy t e a o s en' : q.2 !! t = Some e → act e = Some a → aend a = Some o →
    Ξ !! edual o = Some (s, en') → ¬ idle en'.1.1.
  Proof.
    intros He Ha Ho Ho'. destruct (held_redex t e a o He Ha Ho) as [en Hen].
    destruct en' as [[S' x'] fm']. simpl.
    rewrite (hk_shape Hh (edual o) s S' x' fm'); [apply sres_live| |done].
    rewrite ech_edual. exact (held_closed t o (ex_intro _ _ Hen)).
  Qed.

  (** Two redexes on the two ends of a channel fit. *)
  Lemma redex_compat t e a1 o s es a2 : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o →
    q.2 !! s = Some es → act es = Some a2 → aend a2 = Some (edual o) → compat a1 a2.
  Proof.
    intros He Ha Ho Hes Ha2 Ho2. pose proof (held_redex t e a1 o He Ha Ho) as Hto.
    destruct (aend_step e a1 o Ha Ho) as (σ1 & e' & Hs1 & Hσ1).
    destruct (aend_step es a2 _ Ha2 Ho2) as (σ2 & es' & Hs2 & Hσ2).
    destruct (act_step _ _ _ Hs1) as (b1 & Hb1 & Hoff1). rewrite Ha in Hb1. injection Hb1 as <-.
    destruct (act_step _ _ _ Hs2) as (b2 & Hb2 & Hoff2). rewrite Ha2 in Hb2. injection Hb2 as <-.
    apply (lfit_compat a1 a2 σ1 σ2 o Hoff1 Hoff2 Ho Ho2).
    apply (hk_fit Hh t s e e' es es' σ1 σ2 o (held_closed t o Hto) He Hs1 ltac:(rewrite Hσ1; set_solver)
      Hes Hs2 ltac:(rewrite Hσ2; set_solver)).
  Qed.

  (** The holder of o‾ waits on an end below o. *)
  Lemma redex_rank W t e a1 o s en' es a2 o2 : hready W q Ξ →
    q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → Ξ !! edual o = Some (s, en') →
    q.2 !! s = Some es → act es = Some a2 → aend a2 = Some o2 → o2 ≠ edual o →
    W ⊢ hpt Ξ o2 ≺ hpt Ξ o.
  Proof.
    intros Hr He Ha Ho Ho' Hes Ha2 Ho2 Hne.
    destruct (aend_step es a2 o2 Ha2 Ho2) as (σ & es' & Hs & Hσ).
    assert (¬ link_at q s) as Hnl.
    { intros (e0 & os & e0' & He0 & Hs0). rewrite Hes in He0. injection He0 as <-.
      destruct (act_step _ _ _ Hs0) as (a' & Ha' & Hoff). rewrite Ha2 in Ha'. injection Ha' as <-.
      exact (aend_not_link _ _ _ Ho2 Hoff). }
    assert (waits q s o2) as Hw by (exists es, σ, es'; split_and!; [done|done|rewrite Hσ; set_solver]).
    pose proof (Hr s o2 Hw Hnl (edual o) en' Ho' (not_eq_sym Hne) (partner_busy t e a1 o s en' He Ha Ho Ho')) as Hlt.
    destruct (held_redex t e a1 o He Ha Ho) as [[[S x] fm] Hen].
    destruct en' as [[S' x'] fm'].
    pose proof (hk_dual Hh o t s S x S' x' fm fm' (held_closed t o (ex_intro _ _ Hen)) Hen Ho') as Hx'. subst x'.
    unfold hpt at 2. rewrite Hen. simpl in Hlt |- *. by rewrite pt_dual_dual in Hlt.
  Qed.
End hok_facts.

(** ** The update of an event: its own update, then the ghost step *)

Lemma hnext_of N C ev Ξ Ξ' : hstep N C ev Ξ Ξ' → hnext N C ev Ξ Ξ'.
Proof. intros Hs. exists Ξ'. split; [done|]. exists Ξ'. split; [apply hacq_refl|apply hrel_refl]. Qed.

Lemma istep_cpost q ev q' : istep q ev q' → cpost q.1 ev = q'.1.
Proof. intros Hst. inversion Hst as [C M i α e e' _ _ Hb| | | | | | |]; subst; simpl; try done. by destruct Hb as [-> | ->]. Qed.

Lemma cghost_sub C ev : cghost C ev ⊆ cpost C ev.
Proof. unfold cghost. repeat case_match; set_solver. Qed.

(** An entry whose end or dual end is held after the ghost step is kept. *)
Lemma hghost_keep N K Ξ Ξ' o he : hghost N K Ξ Ξ' → Ξ !! o = Some he → o ∈ dom Ξ' ∨ edual o ∈ dom Ξ' →
  Ξ' !! o = Some he.
Proof. intros (Ξa & Hq & Hr) Ho Hd. apply (hrel_keep _ _ _ _ _ Hr); [exact (hacq_keep _ _ _ _ _ _ Hq Ho)|done]. Qed.

Lemma hghost_dom N K Ξ Ξ' k : hghost N K Ξ Ξ' → k ∈ dom Ξ' → k ∈ dom Ξ ∨ ech k ∈ K.
Proof. intros (Ξa & Hq & Hr) Hk. apply (hacq_dom _ _ _ _ _ Hq). by apply (hrel_dom _ _ _ Hr). Qed.

Lemma csub_edual o1 o2 p : csub o1 o2 (edual p) = edual (csub o1 o2 p).
Proof.
  unfold csub. repeat case_decide; subst; rewrite ?edual_edual in *; try done.
  all: try (exfalso; by apply (edual_ne o1)).
  all: try (exfalso; by apply (edual_ne p)).
  all: try match goal with H : edual _ = edual _ |- _ => apply edual_inj in H; subst end; try done.
Qed.

Lemma compat_amap' g a1 a2 o :
  compat a1 a2 → aend a1 = Some o → g (edual o) = edual (g o) → compat (amap g a1) (amap g a2).
Proof.
  intros Hc Ho H. destruct a1; simpl in Ho; simplify_eq; destruct a2; simpl in Hc |- *; try done;
    subst; by rewrite H.
Qed.

(** ** The interface stays empty along a closed step *)

Lemma closed_next N ev q q' Ξ Ξ' :
  itstep q ev q' → hnext N q.1 ev Ξ Ξ' → closedX q Ξ → (∀ o, ech o ∈ q.1 → o ∈ dom Ξ → edual o ∈ dom Ξ) →
  closedX q' Ξ'.
Proof.
  intros [Hst Hτ] (Ξ0 & Hn & Hg) Hc Hr.
  enough (closedX q' Ξ0) as Hc0.
  { intros k Hk. destruct (hghost_dom _ _ _ _ k Hg Hk) as [Hk0|Hk0]; [by apply Hc0|].
    rewrite <-(istep_cpost _ _ _ Hst). by apply cghost_sub. }
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf HC
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC]; subst; cbn [hstep] in Hn; unfold closedX in *; cbn [fst] in *.
  - by subst.
  - destruct Hn as [Hd _]. rewrite Hd. done.
  - destruct Hn as (π & m1 & m2 & ->).
    intros k. rewrite !dom_insert_L. intros Hk. apply elem_of_union in Hk as [Hk|Hk]; [|apply elem_of_union in Hk as [Hk|Hk]].
    + apply elem_of_singleton in Hk as ->. set_solver.
    + apply elem_of_singleton in Hk as ->. set_solver.
    + apply elem_of_union_l. by apply Hc.
  - destruct Hn as (M & _ & ->). intros k (he & Hk)%elem_of_dom. rewrite lookup_hown' in Hk.
    apply fmap_Some in Hk as (he0 & Hk & _). apply Hc. by apply elem_of_dom_2 in Hk.
  - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
      Ho & Ho' & _ & [Ha _] & [Hb _] & [Hm _] & ->).
    intros k. rewrite !dom_insert_L, Hm, Hb, Ha. intros Hk.
    apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_singleton in Hk as ->; apply Hc; by apply elem_of_dom_2 in Ho|].
    apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_singleton in Hk as ->; apply Hc; by apply elem_of_dom_2 in Ho'|].
    by apply Hc.
  - destruct Hn as (Ξa & Ξb & _ & _ & [Ha _] & [Hb _] & ->).
    intros k Hk. rewrite !dom_delete_L, Hb, Ha in Hk.
    apply elem_of_difference in Hk as [Hk Hk1]. apply elem_of_difference in Hk as [Hk Hk2].
    apply elem_of_difference. split; [by apply Hc|]. intros Hx. apply elem_of_singleton in Hx.
    destruct (ech_eq o k Hx) as [->| ->]; set_solver.
  - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb &
      Ho & Ho' & [Ha _] & [Hb _] & ->).
    intros k. rewrite !dom_insert_L, Hb, Ha. intros Hk.
    apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_singleton in Hk as ->; apply Hc; by apply elem_of_dom_2 in Ho|].
    apply elem_of_union in Hk as [Hk|Hk]; [apply elem_of_singleton in Hk as ->; apply Hc; by apply elem_of_dom_2 in Ho'|].
    by apply Hc.
  - apply hlink_iff4 in Hn; [|done|done].
    destruct Hn as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & H1 & H2 & _ & _ & _ & _ & ->)
      |[(H1 & H2 & ->)|[(H1 & H2 & t & j & S2_ & x_ & fm_ & S2'_ & fm'_ & E & _)|(H1 & H2 & H3 & ->)]]].
    2: { intros k (he & Hk)%elem_of_dom. apply map_lookup_filter_Some in Hk as [Hk _].
         apply elem_of_difference. split; [apply Hc; by apply elem_of_dom_2 in Hk|].
         intros Hx. apply elem_of_singleton in Hx. destruct (ech_eq o1 k Hx) as [->| ->].
         - apply H1. by apply elem_of_dom_2 in Hk.
         - apply H1. rewrite <-(edual_edual o1). apply Hr; [by rewrite ech_edual|by apply elem_of_dom_2 in Hk]. }
    2: { exfalso. apply H2, Hc. by apply elem_of_dom_2 in E. }
    2: { intros k (he & Hk)%elem_of_dom. apply map_lookup_filter_Some in Hk as [Hk Hne]. simpl in Hne.
         apply elem_of_difference. split; [apply Hc; by apply elem_of_dom_2 in Hk|]. set_solver. }
    assert (o1 ≠ o2) as H12.
    { intros <-. rewrite H1 in H2. injection H2 as _ Hx. by apply (pt_dual_ne' x). }
    intros k' (v & Hk)%elem_of_dom. apply kmapr_lookup_inv in Hk as (k & -> & Hk).
    apply lookup_delete_Some in Hk as (Hk1 & Hk). apply lookup_delete_Some in Hk as (Hk2 & Hk).
    apply elem_of_difference. destruct (decide (k = edual o1)) as [->|Hk3].
    + unfold csub. rewrite decide_True by done. split; [apply Hc; by apply elem_of_dom_2 in H2|].
      intros Hx. apply elem_of_singleton in Hx. destruct (ech_eq o1 o2 Hx) as [?|?]; congruence.
    + rewrite csub_eq_off by done. unfold hsty1 in Hk. rewrite lookup_alter_ne in Hk by congruence.
      split; [apply Hc; by apply elem_of_dom_2 in Hk|].
      intros Hx. apply elem_of_singleton in Hx. destruct (ech_eq o1 k Hx); congruence.
  - by unfold ev_tau in Hτ.
Qed.

(** ** P along closed steps *)

Definition PX (N : nat) (W : world) (Ξ : held) (T : ty) (q : config) : Prop :=
  ∀ n, Pm live (Some (Some N)) n W Ξ T q.

Lemma olt_zero_one : olt ozero (onat 1).
Proof. done. Qed.

Section px.
  Context (N : nat) (T : ty).

  Lemma PX_clauses W Ξ q : PX N W Ξ T q →
    MPclauses live (Some (Some N)) (onat 1) (Vm live (Some (Some N))) (Pm live (Some (Some N)))
      (Vm live (Some (Some N)) (onat 1)) (Pm live (Some (Some N)) (onat 1)) W Ξ T q.
  Proof. intros HP. apply (Pm_clauses _ _ (onat 1) W); [exact olt_zero_one|apply HP|apply wext_refl]. Qed.

  Lemma PX_hok W Ξ q : PX N W Ξ T q → hok (Some N) T q Ξ.
  Proof. intros HP. exact (proj1 (proj2 (proj2 (PX_clauses W Ξ q HP)))). Qed.

  Lemma PX_hready W Ξ q t o : PX N W Ξ T q → closedX q Ξ → holds Ξ t o → hready W q Ξ.
  Proof.
    intros HP Hc Hho. destruct (PX_clauses W Ξ q HP) as (Hstop & Hrdy & _).
    apply Hrdy. intros Hirr. destruct (Hstop Hirr) as (v & E & Hq & _).
    unfold erase in Hq. injection Hq as Hq1 _.
    pose proof (held_closed _ _ q Ξ (PX_hok W Ξ q HP) Hc t o Hho) as Hx. rewrite Hq1 in Hx. set_solver.
  Qed.

  (** A link redex of a closed configuration has a restricted end: an
      offered link would need two interface ends (Q-Link). *)
  Lemma PX_link_closed W Ξ q s es o1 o2 : PX N W Ξ T q → closedX q Ξ → q.2 !! s = Some es →
    act es = Some (ALink o1 o2) → ech o1 ∈ q.1 ∨ ech o2 ∈ q.1.
  Proof.
    intros HP Hc Hes Ha. destruct (decide (ech o1 ∈ q.1 ∨ ech o2 ∈ q.1)) as [?|Hn]; [done|exfalso].
    destruct (act_offer es _ (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' Hs].
    destruct (PX_clauses W Ξ q HP) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HL).
    destruct q as [C M]. simpl in *.
    assert (istep (C, M) (EvOffer s (SLink ({[o1]} ∪ {[o2]}))) (C ∖ sentc (SLink ({[o1]} ∪ {[o2]})), <[s := e']> M)) as Hst.
    { apply (p_act_session C M s es); [done|done|]. simpl. set_solver. }
    destruct (HL _ _ _ Hst) as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Ξ' & _ & _ & Hp1 & _).
    rewrite (proj2 (hifc_empty _ _) Hc) in Hp1. done.
  Qed.

  Context (EM : excluded_middle) (FC : functional_choice).

  (** A closed step of P_Ξ: one successor for every level. *)
  Lemma PX_step W Ξ q ev q' : PX N W Ξ T q → closedX q Ξ → itstep q ev q' →
    ∃ W' Ξ', wext W W' ∧ hnext (Some N) q.1 ev Ξ Ξ' ∧ PX N W' Ξ' T q'.
  Proof.
    intros HP Hc Hst.
    destruct (exist_prop EM FC (world * held)
      (λ x lv, wext W x.1 ∧ hnext (Some N) q.1 ev Ξ x.2 ∧ Pm live (Some (Some N)) lv x.1 x.2 T q'))
      as ([W' Ξ'] & Hx).
    - intros x a b Hab (H1 & H2 & H3). split_and!; [done|done|]. by eapply Pm_down.
    - intros lv. set (c := ev_cost live ev). set (m := oadd (osucc lv) c).
      assert (olt ozero m) as Hm0.
      { apply (olt_trans_le _ (osucc lv)); [done|apply ole_oadd]. }
      destruct (Pm_clauses _ _ m W Ξ T q Hm0 (HP m) W (wext_refl W)) as (_ & _ & _ & Htau & _).
      destruct (Htau ev q' (proj1 Hst) (proj2 Hst)) as (W' & Ξ' & HW & Hn & Hcost).
      { rewrite (proj2 (hifc_empty _ _) Hc). unfold chans_of, mproj. rewrite fmap_empty, dom_empty_L. set_solver. }
      exists (W', Ξ'). split_and!; [done|done|]. simpl.
      destruct (decide (c = 0)) as [Hc0|Hc0].
      + apply (Pm_down _ _ lv m); [unfold m; rewrite Hc0, oadd_0; apply ole_succ_r, ole_refl|].
        exact (proj1 Hcost Hc0).
      + apply (proj2 Hcost Hc0). unfold m. apply oadd_mono_l, ole_succ_r, ole_refl.
    - exists W', Ξ'. split_and!; [exact (proj1 (Hx ozero))|exact (proj1 (proj2 (Hx ozero)))|].
      intros n. exact (proj2 (proj2 (Hx n))).
  Qed.

  Lemma PX_steps W Ξ q q' : PX N W Ξ T q → closedX q Ξ → itsteps q q' →
    ∃ W' Ξ', PX N W' Ξ' T q' ∧ closedX q' Ξ'.
  Proof.
    intros HP Hc Hs. revert W Ξ HP Hc. induction Hs as [q|q q1 q2 [ev H1] _ IH]; intros W Ξ HP Hc; [eauto|].
    destruct (PX_step W Ξ q ev q1 HP Hc H1) as (W' & Ξ' & _ & Hn & HP').
    exact (IH W' Ξ' HP' (closed_next _ _ _ _ _ _ H1 Hn Hc (hk_restr (PX_hok W Ξ q HP)))).
  Qed.
End px.

(** ** No divergence by free steps, restricted links *)

Lemma ev_free_rl f ev : ev_free (ev_rl f ev) → ev_free ev.
Proof. by destruct ev. Qed.

Lemma PX_acc N T W Ξ q : PX N W Ξ T q → closedX q Ξ → Acc (λ y x, pfstep x y) (erase q).
Proof.
  intros HP Hc.
  refine (Pm_ind live (Some (Some N)) (onat 1) (λ W Ξ T q, closedX q Ξ → Acc (λ y x, pfstep x y) (erase q))
    olt_zero_one _ W Ξ T q (HP (onat 1)) Hc).
  clear. intros W Ξ T [C M] Hb Hc. constructor. intros y (q0 & ev0 & q0' & E0 & Hst0 & <- & Hfr).
  destruct q0 as [C0 M0]. unfold erase in E0. simpl in E0. injection E0 as -> HM.
  destruct (relabel_map M M0 (eq_sym HM)) as (f & g & Hr1 & Hr2).
  destruct (istep_rl f g C M M0 ev0 q0' (conj Hr1 Hr2) Hst0) as (ev1 & q1' & f' & g' & Hst1 & Eq1 & Hr' & -> & _).
  simpl in Hfr. apply ev_free_rl in Hfr.
  destruct (istep_admin_live _ _ _ Hst1 Hfr) as [Hτ Hcost].
  destruct (Hb W (wext_refl W)) as (_ & _ & Hh & Htau & _).
  destruct (Htau ev1 q1' Hst1 Hτ) as (W' & Ξ' & _ & Hn & Hm).
  { rewrite (proj2 (hifc_empty _ _) Hc). unfold chans_of, mproj. rewrite fmap_empty, dom_empty_L. set_solver. }
  rewrite Hcost in Hm. destruct (proj1 Hm eq_refl) as [_ HΦ].
  assert (erase q0' = erase q1') as ->.
  { unfold erase. rewrite Eq1. f_equal. symmetry. exact (rlb_soup _ _ _ _ Hr'). }
  apply HΦ. exact (closed_next _ _ _ _ _ _ (conj Hst1 Hτ) Hn Hc (hk_restr Hh)).
Qed.

Section lifting.
  Context (EM : excluded_middle) (FC : functional_choice).

  Lemma PX_no_free_divergence N T W Ξ q : PX N W Ξ T q → closedX q Ξ → no_free_divergence (erase q).
  Proof.
    intros HP Hc p Hp. destruct (pred_star_lift _ _ Hp) as (q' & Hq' & <-).
    destruct (PX_steps N T EM FC W Ξ q q' HP Hc Hq') as (W' & Ξ' & HP' & Hc').
    exact (PX_acc N T W' Ξ' q' HP' Hc').
  Qed.

  Lemma PX_links_restricted N T W Ξ q : PX N W Ξ T q → closedX q Ξ → links_restricted (erase q).
  Proof.
    intros HP Hc p E e o1 o2 Hp HE Ha. destruct (pred_star_lift _ _ Hp) as (q' & Hq' & <-).
    destruct (PX_steps N T EM FC W Ξ q q' HP Hc Hq') as (W' & Ξ' & HP' & Hc').
    simpl in HE. assert (e ∈ soup q'.2) as Hin by (rewrite HE; multiset_solver).
    apply elem_of_soup in Hin as [t Ht].
    exact (PX_link_closed N T W' Ξ' q' t e o1 o2 HP' Hc' Ht Ha).
  Qed.
End lifting.

(** ** Entries a closed step keeps *)

Lemma istep_link_lbl q u α o1 o2 q' : istep q (EvSolo u α (PickLink o1 o2)) q' →
  α = LSess (SLink ({[o1]} ∪ {[o2]})).
Proof. intros Hst. by inversion Hst. Qed.

(** An entry held by a thread that does not take part, at a step that
    is not a link, keeps its holder, point, credit and tickets, unless
    its channel is released by the ghost step ([hghost]). *)
Lemma next_keep N ev q q' Ξ Ξ' o h en :
  itstep q ev q' → hnext N q.1 ev Ξ Ξ' → closedX q Ξ → (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) →
  Ξ !! o = Some (h, en) → h ∉ ev_parts ev → o ∈ dom Ξ' ∨ edual o ∈ dom Ξ' →
  ∃ S, Ξ' !! o = Some (h, ((S, en.1.2), en.2)).
Proof.
  intros [Hst Hτ] (Ξ0 & Hn & Hg) Hc Hnl Ho Hh Hd.
  enough (Ξ0 !! o = Some (h, en)) as H0.
  { exists en.1.1. rewrite (hghost_keep _ _ _ _ _ _ Hg H0 Hd). by destruct en as [[? ?] ?]. }
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o' v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o' e e' f f' Hij Hi Hj He Hf HC
    |C0 M0 i j o' b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC]; subst; cbn [hstep] in Hn; simpl in Hh.
  - by subst.
  - destruct Hn as (_ & Hk & _). apply (Hk o (h, en) Ho). left. simpl. set_solver.
  - destruct Hn as (? & ? & ? & ->).
    assert (ech o ∈ C0) as Ho1 by (apply Hc; by apply elem_of_dom_2 in Ho).
    rewrite !lookup_insert_ne; [done|intros <-; simpl in Ho1; done|intros <-; simpl in Ho1; done].
  - destruct Hn as (M & HM & ->). rewrite lookup_hown', Ho. simpl. rewrite decide_False; [done|].
    intros HoM. destruct (HM o HoM) as [en' Ho']. rewrite Ho in Ho'. injection Ho' as -> _. set_solver.
  - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
      Ho1 & Ho2 & HM & [_ [Ha _]] & [_ [Hb _]] & [_ [Hm _]] & ->).
    assert (h ≠ i) by set_solver. assert (h ≠ j) by set_solver.
    assert (Ξc !! o = Some (h, en)) as Hoc.
    { apply Hm; [apply Hb; [apply Ha; [done|by left]|by left]|].
      intros HoM. destruct (HM o HoM) as [[en' Ho']|[Hn' _]]; [|by apply elem_of_dom_2 in Ho]. rewrite Ho in Ho'. congruence. }
    rewrite !lookup_insert_ne; [exact Hoc| intros <-; rewrite Ho in Ho2; congruence | intros <-; rewrite Ho in Ho1; congruence].
  - destruct Hn as (Ξa & Ξb & [en1 Ho1] & [en2 Ho2] & [_ [Ha _]] & [_ [Hb _]] & ->).
    assert (h ≠ i) by set_solver. assert (h ≠ j) by set_solver.
    rewrite !lookup_delete_ne; [| intros <-; rewrite Ho in Ho2; congruence | intros <-; rewrite Ho in Ho1; congruence].
    apply Hb; [apply Ha; [done|by left]|by left].
  - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb &
      Ho1 & Ho2 & [_ [Ha _]] & [_ [Hb _]] & ->).
    assert (h ≠ i) by set_solver. assert (h ≠ j) by set_solver.
    rewrite !lookup_insert_ne; [| intros <-; rewrite Ho in Ho2; congruence | intros <-; rewrite Ho in Ho1; congruence].
    apply Hb; [apply Ha; [done|by left]|by left].
  - exfalso. by eapply Hnl.
  - by unfold ev_tau in Hτ.
Qed.

(** The τ link of two held ends, the first case of [hlink]. *)
Definition hlink1 (N : fuel) (C : gset chan) (i : nat) (o1 o2 : cend) (Ξ Ξ' : held) : Prop :=
  ∃ (S1 S2 : sty) (x : point) a1 m1 a2 m2 S', Ξ !! o1 = Some (i, ((S1, x), (a1, m1))) ∧ Ξ !! o2 = Some (i, ((S2, pt_dual x), (a2, m2))) ∧
     tlink a1 m2 ∧ tlink a2 m1 ∧ (ech o2 ∉ C → ssub S2 S') ∧ (ech o2 ∈ C → S' = sres) ∧
     Ξ' = kmapr (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) S' Ξ))).

(** In a closed configuration the update of a τ link links two held
    ends, or releases channels and renames nothing in Ξ. *)
Lemma link_cases N C i α o1 o2 Ξ Ξ' :
  hstep N C (EvSolo i (LSess (SLink α)) (PickLink o1 o2)) Ξ Ξ' → (∀ p, p ∈ dom Ξ → ech p ∈ C) →
  hlink1 N C i o1 o2 Ξ Ξ' ∨ (Ξ' ⊆ Ξ ∧ (o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ)).
Proof.
  intros Hn Hc. destruct Hn as [H|(Hn & H1 & H2)]; [by left|right].
  destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
  - rewrite (H1 Hc2). split; [apply map_filter_subseteq|done].
  - exfalso. destruct (H2 Hc2) as (t & j & S2_ & x_ & fm_ & S2'_ & fm'_ & E & _).
    apply Hc2, Hc. by apply elem_of_dom_2 in E.
Qed.

(** After a releasing link, an end that stays held is not renamed. *)
Lemma link_sub_off (C : gset chan) (Ξ Ξ' : held) o1 o2 o : (∀ p, p ∈ dom Ξ → ech p ∈ C) →
  (∀ p, ech p ∈ C → p ∈ dom Ξ → edual p ∈ dom Ξ) → Ξ' ⊆ Ξ → (o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) →
  o ∈ dom Ξ → csub o1 o2 o ∈ dom Ξ' → o ≠ o1 ∧ o ≠ edual o1.
Proof.
  intros Hc Hr Hs Hn Ho Ho'. apply subseteq_dom in Hs.
  assert (∀ p, p ∈ dom Ξ → edual p ∈ dom Ξ) as Hr' by (intros p Hp; apply Hr; [by apply Hc|done]).
  split; intros ->.
  - assert (csub o1 o2 o1 = edual o2) as E.
    { unfold csub. rewrite decide_False; [by rewrite decide_True|]. intros Hx. symmetry in Hx. by apply (edual_ne o1). }
    rewrite E in Ho'. assert (edual o2 ∈ dom Ξ) as Ho2 by set_solver.
    apply Hr' in Ho2. rewrite edual_edual in Ho2. by destruct Hn.
  - assert (csub o1 o2 (edual o1) = o2) as E by (unfold csub; by rewrite decide_True).
    rewrite E in Ho'. assert (o2 ∈ dom Ξ) as Ho2 by set_solver.
    apply Hr' in Ho. rewrite edual_edual in Ho. by destruct Hn.
Qed.

(** After a releasing link and its ghost step, which acquires nothing, an
    end held before and renamed to a held end afterwards is not renamed
    and keeps its entry. *)
Lemma link_rel_keep N (C : gset chan) (Ξ Ξ0 Ξ' : held) o1 o2 o he : (∀ p, p ∈ dom Ξ → ech p ∈ C) →
  (∀ p, ech p ∈ C → p ∈ dom Ξ → edual p ∈ dom Ξ) → Ξ0 ⊆ Ξ → (o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) →
  hghost N ∅ Ξ0 Ξ' → Ξ !! o = Some he → csub o1 o2 o ∈ dom Ξ' → o ≠ o1 ∧ o ≠ edual o1 ∧ Ξ' !! o = Some he.
Proof.
  intros Hc Hr Hs Hn Hg Ho Hd. destruct (decide (csub o1 o2 o ∈ dom Ξ0)) as [Hd0|Hd0].
  - destruct (link_sub_off C Ξ Ξ0 o1 o2 o Hc Hr Hs Hn (elem_of_dom_2 _ _ _ Ho) Hd0) as [H1 H2].
    rewrite csub_eq_off in Hd0, Hd by done. split_and!; [done|done|].
    apply elem_of_dom in Hd0 as [he0 Ho0]. pose proof (lookup_weaken _ _ _ _ Ho0 Hs) as E.
    rewrite Ho in E. injection E as <-. exact (hghost_keep _ _ _ _ _ _ Hg Ho0 (or_introl Hd)).
  - exfalso. destruct (hghost_dom _ _ _ _ _ Hg Hd) as [?|HK]; [done|set_solver].
Qed.

Lemma link_keep' N {C : gset chan} i o1 o2 Ξ Ξ' o he :
  hlink1 N C i o1 o2 Ξ Ξ' → Ξ !! o = Some he → o ≠ o1 → o ≠ o2 →
  ∃ S, Ξ' !! csub o1 o2 o = Some (he.1, ((S, he.2.1.2), he.2.2)).
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & S' & _ & _ & _ & _ & _ & _ & ->) Ho H1 H2.
  assert (∃ S, hsty1 (edual o1) S' Ξ !! o = Some (he.1, ((S, he.2.1.2), he.2.2))) as [S HS].
  { unfold hsty1. destruct (decide (o = edual o1)) as [->|Hne].
    - exists S'. by rewrite lookup_alter_eq, Ho.
    - exists he.2.1.1. rewrite lookup_alter_ne by congruence. rewrite Ho. by destruct he as [? [[? ?] ?]]. }
  exists S. apply kmapr_lookup; [exact (kinj_csub o1 o2 _)|].
  exact (proj2 (lookup_kdel2 o1 o2 _ _ _) (conj H1 (conj H2 HS))).
Qed.

Lemma link_keep N {C : gset chan} i o1 o2 Ξ Ξ' o he :
  hlink1 N C i o1 o2 Ξ Ξ' → Ξ !! o = Some he → o ≠ o1 → o ≠ o2 →
  o ≠ edual o1 → Ξ' !! csub o1 o2 o = Some he.
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & S' & _ & _ & _ & _ & _ & _ & ->) Ho H1 H2 H3. apply kmapr_lookup; [exact (kinj_csub o1 o2 _)|].
  apply (proj2 (lookup_kdel2 o1 o2 _ _ _)). split_and!; [done|done|].
  unfold hsty1. by rewrite lookup_alter_ne by congruence.
Qed.

Lemma link_holders N {C : gset chan} i o1 o2 Ξ Ξ' :
  hlink1 N C i o1 o2 Ξ Ξ' → holds Ξ i o1 ∧ holds Ξ i o2 ∧ o1 ≠ o2.
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & S' & H1 & H2 & _).
  split_and!; [by eexists|by eexists|]. intros <-. rewrite H1 in H2. injection H2 as _ Hx.
  by apply (pt_dual_ne' x).
Qed.

Lemma holds_fun Ξ s s' o : holds Ξ s o → holds Ξ s' o → s = s'.
Proof. intros [en H1] [en' H2]. rewrite H1 in H2. congruence. Qed.

Lemma holds_ne Ξ s s' o o' : holds Ξ s o → holds Ξ s' o' → s ≠ s' → o ≠ o'.
Proof. intros H1 H2 Hne <-. by apply Hne, (holds_fun Ξ _ _ o). Qed.

(** ** The run with held ends at every position *)

Section run_states.
  Context (EM : excluded_middle) (FC : functional_choice).

  Lemma prun N T W0 Ξ0 r l : maximal r l → PX N W0 Ξ0 T (r 0) → closedX (r 0) Ξ0 →
    ∃ st : nat → world * held, st 0 = (W0, Ξ0) ∧ ∀ k,
      PX N (st k).1 (st k).2 T (r k) ∧ closedX (r k) (st k).2 ∧ wext (st k).1 (st (S k)).1 ∧
      (∀ ev, l k = Some ev → hnext (Some N) (r k).1 ev (st k).2 (st (S k)).2) ∧ (l k = None → st (S k) = st k).
  Proof.
    intros Hmax H0 Hc0.
    set (Inv := λ (x : world * held) k, PX N x.1 x.2 T (r k) ∧ closedX (r k) x.2).
    assert (∀ xk : (world * held) * nat, ∃ y : world * held, Inv xk.1 xk.2 →
       Inv y (S xk.2) ∧ wext xk.1.1 y.1 ∧ (∀ ev, l xk.2 = Some ev → hnext (Some N) (r xk.2).1 ev xk.1.2 y.2) ∧
       (l xk.2 = None → y = xk.1)) as Hch.
    { intros [x k]. simpl. destruct (EM (Inv x k)) as [[HP Hc]|Hno]; [|exists x; intros H; by destruct Hno].
      destruct (Hmax k) as [(ev & Hl & Hst)|(_ & Heq & Hl)].
      - destruct (PX_step N T EM FC x.1 x.2 (r k) ev (r (S k)) HP Hc Hst) as (W' & Ξ' & HW & Hn & HP').
        exists (W', Ξ'). intros _.
        split_and!; [split; [done|exact (closed_next _ _ _ _ _ _ Hst Hn Hc (hk_restr (PX_hok N T _ _ _ HP)))]|done| |].
        + intros ev' Hl'. rewrite Hl in Hl'. by injection Hl' as <-.
        + intros Hl'. congruence.
      - exists x. intros _. split_and!; [unfold Inv; rewrite Heq; by split|apply wext_refl| |done].
        intros ev' Hl'. congruence. }
    destruct (FC _ _ _ Hch) as [g Hg].
    set (st := fix st (k : nat) : world * held := match k with 0 => (W0, Ξ0) | S k' => g (st k', k') end).
    assert (∀ k, Inv (st k) k) as Hall.
    { induction k as [|k IH]; [by split|]. exact (proj1 (Hg (st k, k) IH)). }
    exists st. split; [done|]. intros k. destruct (Hg (st k, k) (Hall k)) as (_ & HW & Hn & Hs).
    split_and!; [exact (proj1 (Hall k))|exact (proj2 (Hall k))|exact HW|exact Hn|exact Hs].
  Qed.
End run_states.

Lemma istep_sync_ne q i j σ q' : istep q (EvSync i j σ) q' → i ≠ j.
Proof. intros Hst. inversion Hst; subst; done. Qed.

Lemma istep_new_fresh q u c q' : istep q (EvSolo u (LNew c) PickNone) q' → c ∉ q.1.
Proof. intros Hst. inversion Hst; subst; simpl; [by destruct H5|done]. Qed.

Lemma hlow_keep i X Ξ Ξ' p he : hlow i X Ξ Ξ' → Ξ !! p = Some he → he.1 ≠ i ∨ p ∈ X → Ξ' !! p = Some he.
Proof. intros (_ & H & _). apply H. Qed.

Lemma hlow_dec i X Ξ Ξ' p en : hlow i X Ξ Ξ' → Ξ !! p = Some (i, en) → p ∉ X → ¬ idle en.1.1 →
  ∃ a', Ξ' !! p = Some (i, (en.1, (a', en.2.2))) ∧ flt a' en.2.1.
Proof. intros (_ & _ & H) Hp HX Hi. exact (proj2 (H p en Hp HX ltac:(set_solver)) Hi). Qed.

Lemma hmove_keep i j M Ξ Ξ' p he : hmove i j M Ξ Ξ' → Ξ !! p = Some he → p ∉ M → Ξ' !! p = Some he.
Proof. intros (_ & H & _). apply H. Qed.

(** The credit of an entry. *)
Definition hcr (Ξ : held) (o : cend) : nat :=
  match Ξ !! o with Some (_, (_, (Some a, _))) => a | _ => 0 end.

Lemma flt_some a' m : flt a' (Some m) → ∃ m', a' = Some m' ∧ m' < m.
Proof. destruct a' as [m'|]; unfold flt; simpl; intros Hf; [exists m'; split; [done|lia]|done]. Qed.

(** ** The criterion along one run *)

Section run.
  Context (N : nat) (T : ty) (r : nat → config) (l : nat → option event) (Hmax : maximal r l).
  Context (st : nat → world * held).
  Context (Hst : ∀ k, PX N (st k).1 (st k).2 T (r k) ∧ closedX (r k) (st k).2 ∧ wext (st k).1 (st (S k)).1 ∧
      (∀ ev, l k = Some ev → hnext (Some N) (r k).1 ev (st k).2 (st (S k)).2) ∧ (l k = None → st (S k) = st k)).
  Context (HWr : wranked (st 0).1).

  Definition wk (k : nat) : world := (st k).1.
  Definition xk (k : nat) : held := (st k).2.

  Lemma xk_PX k : PX N (wk k) (xk k) T (r k).
  Proof. exact (proj1 (Hst k)). Qed.
  Lemma xk_hok k : hok (Some N) T (r k) (xk k).
  Proof. exact (PX_hok N T _ _ _ (xk_PX k)). Qed.
  Lemma xk_cl k : closedX (r k) (xk k).
  Proof. exact (proj1 (proj2 (Hst k))). Qed.
  Lemma wk_ext k : wext (wk k) (wk (S k)).
  Proof. exact (proj1 (proj2 (proj2 (Hst k)))). Qed.
  Lemma xk_next k ev : l k = Some ev → hnext (Some N) (r k).1 ev (xk k) (xk (S k)).
  Proof. exact (proj1 (proj2 (proj2 (proj2 (Hst k)))) ev). Qed.
  Lemma xk_stut k : l k = None → xk (S k) = xk k.
  Proof. intros Hl. unfold xk. by rewrite (proj2 (proj2 (proj2 (proj2 (Hst k)))) Hl). Qed.

  Lemma wk_ranked k : wranked (wk k).
  Proof.
    assert (wext (wk 0) (wk k)) as H.
    { induction k as [|k IH]; [apply wext_refl|]. eapply wext_trans; [exact IH|apply wk_ext]. }
    by apply (wext_ranked _ _ H).
  Qed.

  Lemma xk_held k t e a o : (r k).2 !! t = Some e → act e = Some a → aend a = Some o → holds (xk k) t o.
  Proof. exact (held_redex _ _ _ _ (xk_hok k) (xk_cl k) t e a o). Qed.

  Definition wt (k t s : nat) : Prop :=
    pend (r k) t ∧ ∃ o, rend (r k) t = Some o ∧ holds (xk k) s (edual o).

  Definition fu (k t : nat) : nat :=
    match rend (r k) t with Some o => hcr (xk k) (edual o) | None => 0 end.

  Definition we (k t : nat) : point :=
    match rend (r k) t with Some o => hpt (xk k) o | None => pvar 0 end.

  (** *** Local progress *)

  Lemma lp_end k : ∀ x t e a1 o, (r k).2 !! t = Some e → act e = Some a1 → aend a1 = Some o →
    hpt (xk k) o = x → ∃ s, rtc (wt k) t s ∧ tenabled (r k) s.
  Proof.
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc.
    intros x. induction x as [x IH] using (well_founded_ind (w_lt_wf (wk k) (wk_ranked k))).
    intros t e a1 o He Ha Ho Hx.
    pose proof (xk_held k t e a1 o He Ha Ho) as Hto.
    destruct (partner_of _ _ _ _ Hh Hc t o Hto) as (s & en' & Ho' & es & Hes).
    assert (Hwt : wt k t s).
    { split; [exists e, a1; split_and!; [done|done|by apply aend_sess in Ho as [? _]]|].
      exists o. split; [by eapply rend_of|by exists en']. }
    pose proof (partner_busy _ _ _ _ Hh Hc t e a1 o s en' He Ha Ho Ho') as Hbusy.
    destruct (holder_act _ _ _ _ Hh Hc _ s en' Ho' Hbusy) as (es' & a2 & Hes' & Ha2).
    rewrite Hes in Hes'. injection Hes' as <-.
    destruct (action_cases a2) as [Had|(o2 & Ho2)].
    - exists s. split; [by apply rtc_once|].
      apply (admin_enabled _ s es a2 Hes Ha2 Had). intros o1 o3 ->. exact (PX_link_closed N T _ _ _ s es o1 o3 (xk_PX k) Hc Hes Ha2).
    - destruct (decide (o2 = edual o)) as [->|Hne].
      + exists t. split; [done|]. apply (compat_enabled' _ t s e es a1 a2); try done.
        * intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
          rewrite Ho in Ho2. injection Ho2 as Hx'. by apply (edual_ne o).
        * exact (redex_compat _ _ _ _ Hh Hc t e a1 o s es a2 He Ha Ho Hes Ha2 Ho2).
        * intros o' ->. simpl in Ho. injection Ho as ->. exact (held_closed _ _ _ _ Hh Hc t o Hto).
      + pose proof (redex_rank _ _ _ _ Hh Hc (wk k) t e a1 o s en' es a2 o2
          (PX_hready N T _ _ _ t o (xk_PX k) Hc Hto) He Ha Ho Ho' Hes Ha2 Ho2 Hne) as Hlt.
        destruct (IH (hpt (xk k) o2) ltac:(by rewrite <-Hx) s es a2 o2 Hes Ha2 Ho2 eq_refl) as (s' & Hch & Hen).
        exists s'. split; [by eapply rtc_l|done].
  Qed.

  Lemma lf_local_progress k t : pend (r k) t → ∃ s, rtc (wt k) t s ∧ tenabled (r k) s.
  Proof.
    intros Hp. destruct (pend_cases _ _ Hp) as (e & a1 & He & Ha & [(o1 & o2 & ->)|(o & Ho & _)]).
    - exists t. split; [done|].
      apply (admin_enabled _ t e _ He Ha I). intros p1 p2 [= <- <-].
      exact (PX_link_closed N T _ _ _ t e o1 o2 (xk_PX k) (xk_cl k) He Ha).
    - exact (lp_end k _ t e a1 o He Ha Ho eq_refl).
  Qed.

  (** *** The dependency *)

  Lemma wt_pend k t s : wt k t s → pend (r k) t.
  Proof. by intros [? _]. Qed.

  Lemma wt_holder k t s : wt k t s → ∃ es, (r k).2 !! s = Some es.
  Proof. intros (_ & o & _ & en & Ho). exact (hk_thread (xk_hok k) _ _ _ Ho). Qed.

  Lemma wt_uniq k t s s' : npend (r k) t → wt k t s → wt k t s' → s = s'.
  Proof.
    intros _ (_ & o & Ho & H1) (_ & o' & Ho' & H2). rewrite Ho in Ho'. injection Ho' as <-.
    exact (holds_fun _ _ _ _ H1 H2).
  Qed.

  (** *** The rank *)

  Lemma lf_rank k t s : npend (r k) t → wt k t s → npend (r k) s →
    tenabled (r k) t ∨ wchain_lt wk (we k s) (we k t).
  Proof.
    intros Hpt (_ & o & Ho & [en' Ho']) Hps.
    destruct (npend_end _ _ Hpt) as (e & a1 & o' & He & Ha & Ho1 & Hr). rewrite Ho in Hr. injection Hr as <-.
    destruct (npend_end _ _ Hps) as (es & a2 & o2 & Hes & Ha2 & Ho2 & Hr2).
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc.
    pose proof (xk_held k t e a1 o He Ha Ho1) as Hto.
    unfold we. rewrite Ho, Hr2.
    destruct (decide (o2 = edual o)) as [->|Hne].
    - left. assert (t ≠ s) as Hts.
      { intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
        rewrite Ho1 in Ho2. injection Ho2 as Hx. by apply (edual_ne o). }
      apply (compat_enabled' _ t s e es a1 a2); try done.
      + exact (redex_compat _ _ _ _ Hh Hc t e a1 o s es a2 He Ha Ho1 Hes Ha2 Ho2).
      + intros o' ->. simpl in Ho1. injection Ho1 as ->. exact (held_closed _ _ _ _ Hh Hc t o Hto).
    - right. exists k. exact (redex_rank _ _ _ _ Hh Hc (wk k) t e a1 o s en' es a2 o2
        (PX_hready N T _ _ _ t o (xk_PX k) Hc Hto) He Ha Ho1 Ho' Hes Ha2 Ho2 Hne).
  Qed.

  (** *** The rank is stable *)

  Lemma lf_stab k t : npend (r k) t → t ∉ lparts (l k) → we (S k) t = we k t.
  Proof.
    intros Hp Ht. destruct (npend_end _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    unfold we. rewrite Hr.
    destruct (xk_held k t e a1 o He Ha Ho) as [en Hen].
    destruct (Hmax k) as [(ev & Hl & Hst')|(_ & Heq & Hl)].
    - rewrite Hl in Ht. simpl in Ht. pose proof (xk_next k ev Hl) as Hn.
      destruct ev as [u α [|j|o1 o2]|i j σ|i σ].
      3: { simpl in Ht. assert (t ≠ u) as Htu by set_solver.
           pose proof (istep_link_lbl _ _ _ _ _ _ (proj1 Hst')) as ->.
           pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst') Htu He) as He'.
           rewrite (rend_emap _ t (csub o1 o2) e a1 o); [|exact He'|done|done].
           assert (holds (xk (S k)) t (csub o1 o2 o)) as [en2 Hen2].
           { apply (xk_held (S k) t _ (amap (csub o1 o2) a1) _ He'); [by rewrite act_emap, Ha|by apply aend_amap]. }
           destruct Hn as (Ξ0 & Hn & Hg).
           destruct (link_cases _ _ _ _ _ _ _ _ Hn (xk_cl k)) as [H1c|(Hsub & Hnd)].
           - destruct (link_holders _ _ _ _ _ _ H1c) as (H1 & H2 & _).
             destruct (link_keep' _ _ _ _ _ _ o _ H1c Hen) as [S' HS'];
               [exact (holds_ne _ _ _ _ _ (ex_intro _ _ Hen) H1 Htu)|exact (holds_ne _ _ _ _ _ (ex_intro _ _ Hen) H2 Htu)|].
             pose proof (hghost_keep _ _ _ _ _ _ Hg HS' (or_introl (elem_of_dom_2 _ _ _ Hen2))) as HS2.
             unfold hpt. by rewrite HS2, Hen.
           - destruct (link_rel_keep _ _ _ _ _ o1 o2 o _ (xk_cl k) (hk_restr (xk_hok k)) Hsub Hnd Hg Hen
               (elem_of_dom_2 _ _ _ Hen2)) as (Ho1 & Ho1' & HS).
             rewrite csub_eq_off by done. unfold hpt. by rewrite HS, Hen. }
      all: assert (He' : (r (S k)).2 !! t = Some e)
             by exact (istep_other_eq _ _ _ t e (proj1 Hst') Ht ltac:(intros ?????; discriminate) He).
      all: rewrite (rend_of _ t e a1 o); [|exact He'|done|done].
      all: destruct (xk_held (S k) t e a1 o He' Ha Ho) as [en2 Hen2].
      all: destruct (next_keep _ _ _ _ _ _ o t en Hst' Hn (xk_cl k) ltac:(intros ?????; discriminate) Hen Ht
             (or_introl (elem_of_dom_2 _ _ _ Hen2))) as [S' HS'].
      all: unfold hpt; by rewrite HS', Hen.
    - rewrite Heq, Hr. by rewrite (xk_stut k Hl).
  Qed.

  (** *** An enabled pending thread stays enabled *)

  Lemma lf_pers k t : npend (r k) t → tenabled (r k) t → t ∉ lparts (l k) → tenabled (r (S k)) t.
  Proof.
    intros Hp Hen Ht. destruct (npend_end _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    destruct (Hmax k) as [(ev & Hl & Hst')|(_ & Heq & Hl)]; [|by rewrite Heq].
    rewrite Hl in Ht. simpl in Ht.
    destruct Hen as (ev0 & q0 & [Hst0 Hτ0] & Ht0).
    destruct (ev_partner _ _ _ t e a1 o Hst0 Hτ0 Ht0 He Ha Ho) as (s & es & a2 & _ & Hst2 & Hes & Ha2 & Ho2 & Hc).
    pose proof (xk_held k t e a1 o He Ha Ho) as Hto.
    pose proof (xk_held k s es a2 _ Hes Ha2 Ho2) as Hso.
    assert (Hs : s ∉ ev_parts ev).
    { intros Hsin. destruct (ev_partner _ _ _ s es a2 (edual o) (proj1 Hst') (proj2 Hst') Hsin Hes Ha2 Ho2)
        as (p & ep & a3 & Hpin & _ & Hep & Ha3 & Ho3 & _). rewrite edual_edual in Ho3.
      pose proof (xk_held k p ep a3 o Hep Ha3 Ho3) as Hpo.
      rewrite <-(holds_fun _ _ _ _ Hto Hpo) in Hpin. done. }
    destruct ev as [u α [|j|o1 o2]|i j σ|i σ].
    3: { simpl in Ht, Hs. assert (t ≠ u) as Htu by set_solver. assert (s ≠ u) as Hsu by set_solver.
      pose proof (istep_link_lbl _ _ _ _ _ _ (proj1 Hst')) as ->.
      pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst') Htu He) as He'.
      pose proof (istep_link_other _ _ _ _ _ _ s es (proj1 Hst') Hsu Hes) as Hes'.
      apply (compat_enabled' _ t s _ _ (amap (csub o1 o2) a1) (amap (csub o1 o2) a2) (not_eq_sym Hst2) He' Hes').
      - by rewrite act_emap, Ha.
      - by rewrite act_emap, Ha2.
      - exact (compat_amap' _ _ _ _ Hc Ho (csub_edual o1 o2 o)).
      - intros o'' Hc'. destruct a1; simpl in Hc', Ho; try discriminate. injection Ho as ->. injection Hc' as <-.
        apply (held_closed _ _ _ _ (xk_hok (S k)) (xk_cl (S k)) t (csub o1 o2 o)).
        apply (xk_held (S k) t _ (AClose (csub o1 o2 o)) (csub o1 o2 o) He'); [by rewrite act_emap, Ha|done]. }
    all: apply (compat_enabled' _ t s e es a1 a2); [exact (not_eq_sym Hst2)
      |exact (istep_other_eq _ _ _ t e (proj1 Hst') Ht ltac:(intros ?????; discriminate) He)
      |exact (istep_other_eq _ _ _ s es (proj1 Hst') Hs ltac:(intros ?????; discriminate) Hes)|done|done|done|].
    all: intros o'' ->; simpl in Ho; injection Ho as ->;
      apply (held_closed _ _ _ _ (xk_hok (S k)) (xk_cl (S k)) t o);
      apply (xk_held (S k) t e (AClose o) o); [exact (istep_other_eq _ _ _ t e (proj1 Hst') Ht ltac:(intros ?????; discriminate) He)|done|done].
  Qed.
  (** *** The measure *)

  (** The measure stays while the holder steps freely; the holder is the
      same thread, or a child it spawned with the dual end. *)
  Definition lf_stay (k t : nat) : Prop :=
    fu (S k) t = fu k t ∧ (∀ s, wt k t s → s ∉ lparts (l k) → wt (S k) t s) ∧
    ∀ s, wt k t s → s ∈ lparts (l k) → free_at (r k) s ∧
      ∀ s', wt (S k) t s' → s' = s ∨
        ∃ es es', (r k).2 !! s = Some es ∧ (r (S k)).2 !! s' = Some es' ∧ tRs (cerase es') (cerase es).

  Lemma lf_fuel k t : npend (r k) t → t ∉ lparts (l k) → fu (S k) t < fu k t ∨ lf_stay k t.
  Proof.
    intros Hp Ht.
    destruct (npend_end _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc.
    pose proof (xk_held k t e a1 o He Ha Ho) as Hto.
    destruct (partner_of _ _ _ _ Hh Hc t o Hto) as (s & en' & Ho' & es & Hes).
    pose proof (partner_busy _ _ _ _ Hh Hc t e a1 o s en' He Ha Ho Ho') as Hbusy.
    destruct (proj1 (hk_cap Hh (edual o) en' (lookup_hentry _ _ _ _ Ho'))) as [m Hm].
    assert (Hwk : ∀ s0, wt k t s0 → s0 = s).
    { intros s0 (_ & o0 & Ho0 & Hown). rewrite Hr in Ho0. injection Ho0 as <-.
      exact (holds_fun _ _ _ _ Hown (ex_intro _ _ Ho')). }
    assert (Hstay : ∀ en'', rend (r (S k)) t = Some o → xk (S k) !! edual o = Some (s, en'') →
        en''.2.1 = en'.2.1 → (s ∈ lparts (l k) → free_at (r k) s) → lf_stay k t).
    { intros en'' Hr' Ho'' Hcr Hfree. split_and!.
      - unfold fu. rewrite Hr', Hr. unfold hcr. rewrite Ho'', Ho'. destruct en'' as [? [? ?]], en' as [? [? ?]]; simpl in *; by subst.
      - intros s0 Hw0 Hs0. rewrite (Hwk s0 Hw0) in Hs0 |- *.
        split; [apply (run_pend r l Hmax); [done|exact (proj1 Hp)]|]. exists o. split; [done|by eexists].
      - intros s0 Hw0 Hin. rewrite (Hwk s0 Hw0) in Hin |- *. split; [by apply Hfree|].
        intros s' (_ & o0 & Ho0 & Hown). left. rewrite Hr' in Ho0. injection Ho0 as <-.
        exact (holds_fun _ _ _ _ Hown (ex_intro _ _ Ho'')). }
    assert (Hdrop : ∀ o' s' en'', rend (r (S k)) t = Some o' → xk (S k) !! edual o' = Some (s', en'') →
        (∃ m', en''.2.1 = Some m' ∧ m' < m) → fu (S k) t < fu k t).
    { intros o' s' en'' Hr' Ho'' (m' & Hm' & Hlt). unfold fu. rewrite Hr', Hr. unfold hcr. rewrite Ho'', Ho'.
      destruct en'' as [? [? ?]], en' as [? [? ?]]; simpl in *; subst; lia. }
    (* the holder lowers the credit of o‾ *)
    assert (Hlow : ∀ a', xk (S k) !! edual o = Some (s, (en'.1, (a', en'.2.2))) → flt a' en'.2.1 →
        rend (r (S k)) t = Some o → fu (S k) t < fu k t).
    { intros a' Ho'' Hf Hr'. apply (Hdrop o s _ Hr' Ho''). simpl. rewrite Hm in Hf. by apply flt_some. }
    destruct (Hmax k) as [(ev & Hl & Hst')|(_ & Heq & Hl)].
    2: { right. apply (Hstay en'); [by rewrite Heq|by rewrite (xk_stut k Hl)|done|rewrite Hl; simpl; set_solver]. }
    rewrite Hl in Ht. simpl in Ht. pose proof (xk_next k ev Hl) as Hn.
    assert (Hnl : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → rend (r (S k)) t = Some o).
    { intros Hne. apply (rend_of _ t e a1 o); [|done|done]. by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht). }
    (* t still waits on o, so o and its dual stay held *)
    assert (Hdo : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → edual (edual o) ∈ dom (xk (S k))).
    { intros Hne. rewrite edual_edual. destruct (xk_held (S k) t e a1 o) as [? Hx]; [|done|done|by apply elem_of_dom_2 in Hx].
      by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht). }
    assert (Hkeep : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → s ∉ ev_parts ev →
        rend (r (S k)) t = Some o → (s ∈ lparts (l k) → free_at (r k) s) → lf_stay k t).
    { intros Hne Hs Hr' Hfree. destruct (next_keep _ _ _ _ _ _ _ _ _ Hst' Hn Hc Hne Ho' Hs (or_intror (Hdo Hne))) as [S0 HS0].
      exact (Hstay _ Hr' HS0 eq_refl Hfree). }
    destruct Hn as (Ξ0 & Hn & Hg).
    (* the entry of o‾ after the event's own update stays after the ghost step *)
    assert (Hgk : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → ∀ he, Ξ0 !! edual o = Some he →
        xk (S k) !! edual o = Some he).
    { intros Hne he H0. apply (hghost_keep _ _ _ _ _ _ Hg H0). right. by apply Hdo. }
    destruct (istep_event _ _ _ (proj1 Hst')) as [(u & α & -> & [-> | ->])|[(u & c & ->)|[(u & j & v & ->)
      |[(i & j & o' & w & ->)|[(i & j & o' & ->)|[(i & j & o' & b & ->)|[(u & o1 & o2 & ->)|(u & σ & ->)]]]]]]].
    - (* β *) right. cbn [hstep] in Hn.
      apply (Hstay en'); [apply Hnl; intros ?????; discriminate|apply Hgk; [intros ?????; discriminate|by rewrite Hn]|done|].
      intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* a force lowers every non-idle end of its thread *)
      destruct (decide (s = u)) as [->|Hsu].
      + left. cbn [hstep] in Hn.
        destruct (hlow_dec _ _ _ _ _ _ Hn Ho' ltac:(set_solver) Hbusy) as (a' & Ho'' & Hf).
        exact (Hlow a' (Hgk ltac:(intros ?????; discriminate) _ Ho'') Hf (Hnl ltac:(intros ?????; discriminate))).
      + right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
        intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver.
    - (* new *) right. apply (Hstay en'); [apply Hnl; intros ?????; discriminate| |done|].
      + apply Hgk; [intros ?????; discriminate|]. cbn [hstep] in Hn. destruct Hn as (? & ? & ? & ->).
        pose proof (istep_new_fresh _ _ _ _ (proj1 Hst')) as Hcf.
        assert (ech (edual o) ∈ (r k).1) as Hx by (apply Hc; by apply elem_of_dom_2 in Ho').
        rewrite !lookup_insert_ne; [done|intros Hy; rewrite <-Hy in Hx; done|intros Hy; rewrite <-Hy in Hx; done].
      + intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* spawn *) cbn [hstep] in Hn. destruct Hn as (M & HM & HΞ).
      destruct (decide (edual o ∈ M)) as [HoM|HoM].
      + (* the dual end goes to the child at its credit *)
        right. assert (s = u) as ->.
        { destruct (HM _ HoM) as [en0 H0]. rewrite Ho' in H0. congruence. }
        destruct (istep_spawn_inv _ _ _ _ _ (proj1 Hst')) as (eu & e' & Heu & Hsu & Hj & Hj' & _).
        assert (Hr' : rend (r (S k)) t = Some o) by (apply Hnl; intros ?????; discriminate).
        assert (HΞ' : xk (S k) !! edual o = Some (j, en')).
        { apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, lookup_hown', Ho'. simpl. by rewrite decide_True. }
        split_and!.
        * unfold fu. rewrite Hr', Hr. unfold hcr. by rewrite HΞ', Ho'.
        * intros s0 Hw0 Hs0. exfalso. apply Hs0. rewrite (Hwk s0 Hw0), Hl. simpl. set_solver.
        * intros s0 Hw0 Hs0. rewrite (Hwk s0 Hw0) in Hs0 |- *. rewrite Hl in Hs0.
          split; [apply (istep_free_actor _ _ _ u (proj1 Hst') ltac:(cbn; discriminate)); simpl; set_solver|].
          intros s' (_ & o0 & Ho0 & Hown). rewrite Hr' in Ho0. injection Ho0 as <-.
          rewrite (holds_fun _ _ _ _ Hown (ex_intro _ _ HΞ')). right.
          exists eu, (App v EUnit). split_and!; [exact Heu|exact Hj'|].
          right. destruct (tstep_cerase _ _ _ Hsu) as (x' & Hx' & _). exists (cerase v), x'.
          split; [exact Hx'|]. unfold cerase. simpl. by rewrite emap_emap.
      + right. apply (Hstay en'); [apply Hnl; intros ?????; discriminate| |done|].
        * apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, lookup_hown', Ho'. simpl. by rewrite decide_False.
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* a message *)
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      2: { right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
           intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver. }
      left. pose proof (istep_sync_ne _ _ _ _ _ (proj1 Hst')) as Hij.
      cbn [hstep] in Hn. destruct Hn as (S0 & x & a & m0 & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
        Hi1 & Hj1 & HM & Ha' & Hb' & Hm' & HΞ).
      simpl in Ht.
      assert (edual o ≠ o') as Hn1.
      { intros Hx. apply Ht. assert (o = edual o') as -> by (by rewrite <-Hx, edual_edual).
        rewrite (holds_fun _ _ _ _ Hto (ex_intro _ _ Hj1)). set_solver. }
      assert (edual o ≠ edual o') as Hn2.
      { intros Hx. apply edual_inj in Hx. subst o'. apply Ht.
        rewrite (holds_fun _ _ _ _ Hto (ex_intro _ _ Hi1)). set_solver. }
      assert (o' ≠ edual o) as Hn1' by (intros Hx; by apply Hn1).
      assert (edual o' ≠ edual o) as Hn2' by (intros Hx; by apply Hn2).
      pose proof (Hnl ltac:(intros ?????; discriminate)) as Hr'.
      (* the dual end is not released: t still waits on o *)
      assert (Hdc : ∀ s' en'', Ξc !! edual o = Some (s', en'') → (∃ m', en''.2.1 = Some m' ∧ m' < m) →
        fu (S k) t < fu k t).
      { intros s' en'' Hxc Hlt. apply (Hdrop o s' en'' Hr'); [|exact Hlt].
        apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, !lookup_insert_ne by done. exact Hxc. }
      destruct Hsij as [->| ->].
      + destruct (decide (edual o ∈ fends w)) as [Hw|Hw].
        * (* the dual end is sent, at a lower credit *)
          pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(right; set_solver)) as Hxa.
          pose proof (hlow_keep _ _ _ _ _ _ Hb' Hxa ltac:(left; done)) as Hxb.
          destruct Hm' as (_ & _ & Hmv). destruct (Hmv (edual o) en' Hw Hxb) as (a'' & Hxc & [[Hid _]|Hf]);
            [by destruct Hbusy|].
          apply (Hdc j _ Hxc). simpl. rewrite Hm in Hf. by apply flt_some.
        * destruct (hlow_dec _ _ _ _ _ _ Ha' Ho' ltac:(set_solver) Hbusy) as (a'' & Hxa & Hf).
          pose proof (hlow_keep _ _ _ _ _ _ Hb' Hxa ltac:(left; done)) as Hxb.
          pose proof (hmove_keep _ _ _ _ _ _ _ Hm' Hxb Hw) as Hxc.
          apply (Hdc _ _ Hxc). simpl. rewrite Hm in Hf. by apply flt_some.
      + pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(left; simpl; congruence)) as Hxa.
        destruct (hlow_dec _ _ _ _ _ _ Hb' Hxa ltac:(set_solver) Hbusy) as (a'' & Hxb & Hf).
        assert (edual o ∉ fends w) as Hw.
        { intros Hw. apply Hij. destruct (HM _ Hw) as [Hh'|[Hn' _]]; [exact (holds_fun _ _ _ _ Hh' (ex_intro _ _ Ho'))|by apply elem_of_dom_2 in Ho']. }
        pose proof (hmove_keep _ _ _ _ _ _ _ Hm' Hxb Hw) as Hxc.
        apply (Hdc _ _ Hxc). simpl. rewrite Hm in Hf. by apply flt_some.
    - (* a close *)
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      2: { right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
           intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver. }
      left. pose proof (istep_sync_ne _ _ _ _ _ (proj1 Hst')) as Hij.
      cbn [hstep] in Hn. destruct Hn as (Ξa & Ξb & Hi1 & Hj1 & Ha' & Hb' & HΞ).
      simpl in Ht.
      assert (o' ≠ edual o) as Hn1'.
      { intros Hx. apply Ht. assert (o = edual o') as -> by (by rewrite Hx, edual_edual).
        rewrite (holds_fun _ _ _ _ Hto Hj1). set_solver. }
      assert (edual o' ≠ edual o) as Hn2'.
      { intros Hx. apply edual_inj in Hx. subst o'. apply Ht.
        rewrite (holds_fun _ _ _ _ Hto Hi1). set_solver. }
      pose proof (Hnl ltac:(intros ?????; discriminate)) as Hr'.
      destruct Hsij as [->| ->].
      + destruct (hlow_dec _ _ _ _ _ _ Ha' Ho' ltac:(set_solver) Hbusy) as (a'' & Hxa & Hf).
        pose proof (hlow_keep _ _ _ _ _ _ Hb' Hxa ltac:(left; done)) as Hxb.
        apply (Hlow a''); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_delete_ne|done|done].
      + pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(left; simpl; congruence)) as Hxa.
        destruct (hlow_dec _ _ _ _ _ _ Hb' Hxa ltac:(set_solver) Hbusy) as (a'' & Hxb & Hf).
        apply (Hlow a''); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_delete_ne|done|done].
    - (* a selection *)
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      2: { right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
           intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver. }
      left. pose proof (istep_sync_ne _ _ _ _ _ (proj1 Hst')) as Hij.
      cbn [hstep] in Hn. destruct Hn as (S0 & x & a & m0 & S0' & x' & a' & m' & Ξa & Ξb &
        Hi1 & Hj1 & Ha' & Hb' & HΞ).
      simpl in Ht.
      assert (o' ≠ edual o) as Hn1'.
      { intros Hx. apply Ht. assert (o = edual o') as -> by (by rewrite Hx, edual_edual).
        rewrite (holds_fun _ _ _ _ Hto (ex_intro _ _ Hj1)). set_solver. }
      assert (edual o' ≠ edual o) as Hn2'.
      { intros Hx. apply edual_inj in Hx. subst o'. apply Ht.
        rewrite (holds_fun _ _ _ _ Hto (ex_intro _ _ Hi1)). set_solver. }
      pose proof (Hnl ltac:(intros ?????; discriminate)) as Hr'.
      destruct Hsij as [->| ->].
      + destruct (hlow_dec _ _ _ _ _ _ Ha' Ho' ltac:(set_solver) Hbusy) as (a'' & Hxa & Hf).
        pose proof (hlow_keep _ _ _ _ _ _ Hb' Hxa ltac:(left; done)) as Hxb.
        apply (Hlow a''); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_insert_ne|done|done].
      + pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(left; simpl; congruence)) as Hxa.
        destruct (hlow_dec _ _ _ _ _ _ Hb' Hxa ltac:(set_solver) Hbusy) as (a'' & Hxb & Hf).
        apply (Hlow a''); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_insert_ne|done|done].
    - (* a link: the dual end of a linked end changes *)
      simpl in Ht. assert (t ≠ u) as Htu by set_solver.
      pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst') Htu He) as He'.
      assert (Hdt : csub o1 o2 o ∈ dom (xk (S k))).
      { destruct (xk_held (S k) t _ (amap (csub o1 o2) a1) (csub o1 o2 o) He') as [? Hx];
          [by rewrite act_emap, Ha|by apply aend_amap|by apply elem_of_dom_2 in Hx]. }
      destruct (link_cases _ _ _ _ _ _ _ _ Hn Hc) as [Hn0|(Hsub & Hnd)].
      2: { (* a releasing link renames nothing t sees *)
        right. destruct Hto as [en1 Hen1].
        destruct (link_rel_keep _ _ _ _ _ o1 o2 o _ Hc (hk_restr Hh) Hsub Hnd Hg Hen1 Hdt) as (Ho1 & Ho1' & Hen2).
        assert (Hc0 : csub o1 o2 o = o) by (apply csub_eq_off; done).
        assert (Hce : csub o1 o2 (edual o) = edual o) by (by rewrite csub_edual, Hc0).
        assert (edual o ∈ dom (xk (S k))) as Hd3.
        { apply (hk_restr (xk_hok (S k))); [apply (xk_cl (S k))|]; by apply elem_of_dom_2 in Hen2. }
        destruct (link_rel_keep _ _ _ _ _ o1 o2 (edual o) _ Hc (hk_restr Hh) Hsub Hnd Hg Ho'
          ltac:(by rewrite Hce)) as (_ & _ & Hen3).
        apply (Hstay en'); [|exact Hen3|done|].
        * rewrite <-Hc0. exact (rend_emap _ t (csub o1 o2) e a1 o He' Ha Ho).
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu). }
      destruct (link_holders _ _ _ _ _ _ Hn0) as (H1 & H2 & H12).
      pose proof Hn0 as Hn1. destruct Hn1 as (S1 & S2 & x & a1' & m1 & a2' & m2 & S' & Hl1 & Hl2 & L1 & L2 & _).
      assert (o ≠ o1) as Ho1 by exact (holds_ne _ _ _ _ _ Hto H1 Htu).
      assert (o ≠ o2) as Ho2 by exact (holds_ne _ _ _ _ _ Hto H2 Htu).
      assert (Htsum : ∀ p en en', holds (xk k) u p → xk k !! p = Some en → xk k !! edual p = Some en' →
                tpair en.2.2.2 en'.2.2.2).
      { intros p en0 en1 Hu Hq Hq'. apply (hk_tsum Hh p); [exact (held_closed _ _ _ _ Hh Hc u p Hu)| |].
        - unfold hview. by rewrite lookup_fmap, Hq.
        - unfold hview. by rewrite lookup_fmap, Hq'. }
      destruct (decide (edual o = o1)) as [Eo1|Ne1]; [|destruct (decide (edual o = o2)) as [Eo2|Ne2]].
      + (* t waits on the dual end of o1, which now faces the dual end of o2 *)
        left. subst o1. rewrite Ho' in Hl1. injection Hl1 as -> ->. simpl in Hm. subst a1'.
        assert (Hc1 : csub (edual o) o2 o = o2) by (unfold csub; rewrite edual_edual, decide_True; done).
        assert (Hr' : rend (r (S k)) t = Some o2).
        { rewrite <-Hc1. exact (rend_emap _ t (csub (edual o) o2) e a1 o He' Ha Ho). }
        pose proof (hk_restr Hh o2 (held_closed _ _ _ _ Hh Hc u o2 H2) ltac:(by apply elem_of_dom_2 in Hl2)) as Hd0.
        apply elem_of_dom in Hd0 as [[s2 r2] Hr2].
        assert (edual o2 ≠ edual o) as Hd1 by (intros Hx; apply Ho2; symmetry; by apply edual_inj).
        assert (edual o2 ≠ o2) as Hd2 by apply edual_ne.
        assert (Hc2 : csub (edual o) o2 (edual o2) = edual o2).
        { apply csub_eq_off; [|done]. rewrite edual_edual. intros Hx. apply H12. by rewrite <-Hx, edual_edual. }
        destruct H2 as [en2 Hen2]. rewrite Hl2 in Hen2. injection Hen2 as <-.
        destruct (tlink_tpair_lt m _ _ (proj2 (proj2 (hk_cap Hh o2 _ (lookup_hentry _ _ _ _ Hl2))) ltac:(done))
          L1 (Htsum o2 _ _ (ex_intro _ _ Hl2) Hl2 Hr2)) as (kr & Ekr & Hkr).
        apply (Hdrop o2 s2 r2 Hr').
        { apply (hghost_keep _ _ _ _ _ _ Hg); [|right; rewrite edual_edual, <-Hc1; exact Hdt].
          rewrite <-Hc2 at 1. apply (link_keep _ _ _ _ _ _ _ _ Hn0 Hr2 Hd1 Hd2). intros Hx%edual_inj; apply H12; by rewrite Hx. }
        destruct (hk_cap Hh (edual o2) r2 (lookup_hentry _ _ _ _ Hr2)) as ([c2 Ec2] & Hc3 & _).
        exists c2. split; [done|]. simpl in Ekr. rewrite Ec2, Ekr in Hc3. simpl in Hc3. lia.
      + (* t waits on o2, whose dual end is now the dual end of o1 *)
        left. subst o2. rewrite Ho' in Hl2. injection Hl2 as -> ->. simpl in Hm. subst a2'.
        assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc0 : csub o1 (edual o) o = o) by (apply csub_eq_off; done).
        assert (Hr' : rend (r (S k)) t = Some o).
        { rewrite <-Hc0. exact (rend_emap _ t (csub o1 (edual o)) e a1 o He' Ha Ho). }
        pose proof (hk_restr Hh o1 (held_closed _ _ _ _ Hh Hc u o1 H1) ltac:(by apply elem_of_dom_2 in Hl1)) as Hd0.
        apply elem_of_dom in Hd0 as [[s1 r1] Hr1].
        assert (edual o1 ≠ o1) as Hd1 by apply edual_ne.
        assert (edual o1 ≠ edual o) as Hd2 by (intros Hx; apply Ho1; symmetry; by apply edual_inj).
        assert (Hc1 : csub o1 (edual o) (edual o1) = edual o) by (unfold csub; by rewrite decide_True).
        destruct (tlink_tpair_lt m _ _ (proj2 (proj2 (hk_cap Hh o1 _ (lookup_hentry _ _ _ _ Hl1))) ltac:(done))
          L2 (Htsum o1 _ _ H1 Hl1 Hr1)) as (kr & Ekr & Hkr).
        destruct (link_keep' _ _ _ _ _ _ _ _ Hn0 Hr1 Hd1 Hd2) as [S1' HS1'].
        apply (Hdrop o s1 ((S1', r1.1.2), r1.2) Hr').
        { rewrite Hc1 in HS1'. apply (hghost_keep _ _ _ _ _ _ Hg HS1'). right. rewrite edual_edual. by rewrite Hc0 in Hdt. }
        destruct (hk_cap Hh (edual o1) r1 (lookup_hentry _ _ _ _ Hr1)) as ([c1 Ec1] & Hc3 & _).
        exists c1. split; [done|]. simpl in Ekr. rewrite Ec1, Ekr in Hc3. simpl in Hc3. lia.
      + (* the link does not touch the dual end of t *)
        right. assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc0 : csub o1 o2 o = o) by (apply csub_eq_off; done).
        assert (edual o ≠ edual o1) as Hd by (intros Hx; apply Ho1; by apply edual_inj).
        assert (Hc' : csub o1 o2 (edual o) = edual o) by (apply csub_eq_off; done).
        apply (Hstay en'); [| |done|].
        * rewrite <-Hc0. exact (rend_emap _ t (csub o1 o2) e a1 o He' Ha Ho).
        * apply (hghost_keep _ _ _ _ _ _ Hg); [|right; rewrite edual_edual; by rewrite Hc0 in Hdt].
          rewrite <-Hc' at 1. exact (link_keep _ _ _ _ _ _ _ _ Hn0 Ho' Ne1 Ne2 Hd).
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - exfalso. by destruct Hst' as [_ Hτ].
  Qed.

End run.

(** ** Adequacy

    Excluded middle and functional choice are explicit hypotheses. They
    pick one successor of P_Ξ for every level, and one per position of a
    run (relation/ExProp.v, [prun]). *)

Section adequacy.
  Context (EM : excluded_middle) (FC : functional_choice).

  (** P_Ξ at the empty interface holds at every lifting of the process. *)
  Lemma PX_lifting N T R Ξ q q0 : PX N R Ξ T q → closedX q Ξ → erase q0 = erase q →
    ∃ Ξ0, PX N R Ξ0 T q0 ∧ closedX q0 Ξ0.
  Proof.
    destruct q as [C M], q0 as [C0 M0]. intros HP Hc E0. unfold erase in E0. simpl in E0.
    injection E0 as -> HM. destruct (relabel_map M M0 (eq_sym HM)) as (f & g & H1 & H2).
    exists (hrelabel f Ξ). split.
    - intros n. exact (Pm_relabel live _ n R Ξ T C M M0 f g (conj H1 H2) (HP n)).
    - intros o. rewrite dom_hrelabel. apply Hc.
  Qed.

  (** ∀ n, P_Ξ^{N,R}⟦Ξ ⊢ T⟧ q at the empty interface ⟹ lock_free (erase q). *)
  Theorem plf_adequacy N T R Ξ q :
    wranked R → hifc q.1 Ξ = ∅ → (∀ n, Pm live (Some (Some N)) n R Ξ T q) → lock_free (erase q).
  Proof.
    intros HWr Hifc HP r l Hr0 Hmax Hfair.
    pose proof (proj1 (hifc_empty _ _) Hifc) as Hc.
    destruct (PX_lifting N T R Ξ q (r 0) HP Hc Hr0) as (Ξ0 & HP0 & Hc0).
    destruct (prun EM FC N T R Ξ0 r l Hmax HP0 Hc0) as (st & Hst0 & Hst).
    assert (wranked (st 0).1) as HWr0 by (by rewrite Hst0).
    refine (lf_run_criterion (erase q) r l Hr0 Hmax Hfair (wt r st) _ _ _ _ _
      nat lt (fu r st) lt_wf _ _ _ point (wchain_lt (wk st)) (we r st)
      (wchain_lt_wf _ (wk_ext N T r l Hmax st Hst HWr0) HWr0) _ _).
    - intros k t s. apply (wt_pend N T r l Hmax st Hst HWr0).
    - intros k t s. apply (wt_holder N T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_local_progress N T r l Hmax st Hst HWr0).
    - exact (PX_no_free_divergence EM FC N T R Ξ q HP Hc).
    - exact (PX_links_restricted EM FC N T R Ξ q HP Hc).
    - intros k t s s'. apply (wt_uniq N T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_pers N T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_fuel N T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_stab N T r l Hmax st Hst HWr0).
    - intros k t s. apply (lf_rank N T r l Hmax st Hst HWr0).
  Qed.

  (** With no τ-divergence, every weakly fair maximal run makes every
      thread progress. *)
  Theorem plf_thread_progress N T R Ξ q :
    wranked R → hifc q.1 Ξ = ∅ → (∀ n, Pm live (Some (Some N)) n R Ξ T q) → no_tau_divergence (erase q) →
    ∀ r l, erase (r 0) = erase q → maximal r l → wfair r l → thread_progress_run r l.
  Proof.
    intros HWr Hifc HP Hnd. pose proof (proj1 (hifc_empty _ _) Hifc) as Hc.
    apply thread_progress; [exact (plf_adequacy N T R Ξ q HWr Hifc HP)|exact Hnd|].
    exact (PX_links_restricted EM FC N T R Ξ q HP Hc).
  Qed.
End adequacy.
