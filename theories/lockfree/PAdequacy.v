(** * Adequacy of P_Ξ, the lock-free process relation with held ends

      plf_adequacy : wranked R → hifc q.1 Ξ = ∅ →
                     (∀ n, Pm live (Some (Some tt)) n R Ξ T q) → lock_free (erase q)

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
From GV Require compat.Fusion.
#[local] Set Default Proof Using "All".

(** ** Facts of one configuration *)

(** Every held end is restricted or idle: a discard may leave the dual
    end of a released channel held at Skip (Q-Discard). *)
Definition closedX (q : config) (Ξ : held) : Prop :=
  ∀ o i en, Ξ !! o = Some (i, en) → ech o ∈ q.1 ∨ idle en.1.1.

Lemma hifc_empty C Ξ : hifc C Ξ = ∅ ↔ ∀ o, o ∈ dom Ξ → ech o ∈ C.
Proof.
  unfold hifc. rewrite map_empty_filter. split.
  - intros H o (he & Ho)%elem_of_dom. destruct (decide (ech o ∈ C)) as [?|Hn]; [done|].
    exfalso. apply (H o he.2); [|done]. unfold hview. by rewrite lookup_fmap, Ho.
  - intros H o en Ho. simpl. unfold hview in Ho. rewrite lookup_fmap in Ho.
    apply fmap_Some in Ho as (he & Ho & _). intros Hn. apply Hn, H. by apply elem_of_dom_2 in Ho.
Qed.

Lemma closedX_of_ifc q Ξ : hifc q.1 Ξ = ∅ → closedX q Ξ.
Proof. intros H o i en Ho. left. apply (proj1 (hifc_empty _ _) H). by eapply elem_of_dom_2. Qed.

Lemma lookup_hifc_Some C Ξ o en : hifc C Ξ !! o = Some en ↔ ech o ∉ C ∧ ∃ i, Ξ !! o = Some (i, en).
Proof.
  unfold hifc, hview. rewrite map_lookup_filter_Some, lookup_fmap. simpl. split.
  - intros [Ho Hc]. apply fmap_Some in Ho as ([i en'] & Ho & ->). simpl. eauto.
  - intros [Hc (i & Ho)]. rewrite Ho. by split.
Qed.

(** The interface holds no dual pair, so two held dual ends are restricted. *)
Lemma ifc_pair C Ξ o i en j en' : pfree (mproj (hifc C Ξ)) →
  Ξ !! o = Some (i, en) → Ξ !! edual o = Some (j, en') → ech o ∈ C.
Proof.
  intros Hpf Ho Ho'. destruct (decide (ech o ∈ C)) as [?|Hn]; [done|exfalso].
  apply (Hpf o); rewrite dom_mproj; apply elem_of_dom.
  - exists en. apply lookup_hifc_Some. eauto.
  - exists en'. apply lookup_hifc_Some. rewrite ech_edual. eauto.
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
  tenabled q t.
Proof. destruct q as [C M]. apply compat_enabled. Qed.

Section hok_facts.
  Context (T : ty) (q : config) (Ξ : held) (Hh : hok T q Ξ).
  Context (Hrc : ∀ t e a o, q.2 !! t = Some e → act e = Some a → aend a = Some o → ech o ∈ q.1).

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

  (** The dual end of the end of a redex is held by a thread. *)
  Lemma partner_of t e a o : q.2 !! t = Some e → act e = Some a → aend a = Some o →
    ∃ s en, Ξ !! edual o = Some (s, en) ∧ ∃ es, q.2 !! s = Some es.
  Proof.
    intros He Ha Ho. pose proof (held_redex t e a o He Ha Ho) as Hho.
    pose proof (hk_restr Hh o (Hrc t e a o He Ha Ho) ltac:(destruct Hho as [? Hx]; by apply elem_of_dom_2 in Hx))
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
    rewrite ech_edual. exact (Hrc t e a o He Ha Ho).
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
    apply (hk_fit Hh t s e e' es es' σ1 σ2 o (Hrc t e a1 o He Ha Ho) He Hs1 ltac:(rewrite Hσ1; set_solver)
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
    pose proof (hk_dual Hh o t s S x S' x' fm fm' (Hrc t e a1 o He Ha Ho) Hen Ho') as Hx'. subst x'.
    unfold hpt at 2. rewrite Hen. simpl in Hlt |- *. by rewrite pt_dual_dual in Hlt.
  Qed.
End hok_facts.

(** ** The update of an event: its own update, then the ghost step *)

Lemma hnext_of C ev Ξ Ξ' : hstep C ev Ξ Ξ' → hnext C ev Ξ Ξ'.
Proof. intros Hs. exists Ξ'. split; [done|]. apply hrel_refl. Qed.

(** ** The re-choice of points after a τ step *)

Lemma hrepoint_dom W q Ξ Ξ' : hrepoint W q Ξ Ξ' → dom Ξ' = dom Ξ.
Proof. by intros [? _]. Qed.

Lemma hrepoint_in W q Ξ Ξ' o : hrepoint W q Ξ Ξ' → o ∈ dom Ξ' → o ∈ dom Ξ.
Proof. intros [Hd _]. by rewrite Hd. Qed.

(** An entry keeps its holder, protocol, credit and tickets, and the end
    a thread waits on keeps its point or takes one below. *)
Lemma hrepoint_lookup W q Ξ Ξ' o i en : hrepoint W q Ξ Ξ' → Ξ !! o = Some (i, en) →
  ∃ x, Ξ' !! o = Some (i, ((en.1.1, x), en.2)) ∧ ∀ s, waits q s o → w_le W x en.1.2.
Proof.
  intros [Hd H] Ho. assert (o ∈ dom Ξ') as Hd' by (rewrite Hd; by eapply elem_of_dom_2).
  apply elem_of_dom in Hd' as [[i' [[S' x'] fm']] Ho'].
  destruct (H o _ _ Ho Ho') as (E1 & E2 & E3 & _ & Hle). simpl in *. subst.
  exists x'. destruct en as [[? ?] ?]. simpl in *. by subst.
Qed.

Lemma hrepoint_back W q Ξ Ξ' o i en' : hrepoint W q Ξ Ξ' → Ξ' !! o = Some (i, en') →
  ∃ en, Ξ !! o = Some (i, en) ∧ en.1.1 = en'.1.1 ∧ en.2 = en'.2.
Proof.
  intros [Hd H] Ho'. assert (o ∈ dom Ξ) as Hd0 by (rewrite <-Hd; by eapply elem_of_dom_2).
  apply elem_of_dom in Hd0 as [[i0 en] Ho].
  destruct (H o _ _ Ho Ho') as (E1 & E2 & E3 & _). simpl in *. subst. by exists en.
Qed.

(** A thread with a redex on o waits on o. *)
Lemma waits_of q t e a o : q.2 !! t = Some e → act e = Some a → aend a = Some o → waits q t o.
Proof.
  intros He Ha Ho. destruct (aend_step e a o Ha Ho) as (σ & e' & Hs & Hσ).
  exists e, σ, e'. split_and!; [done|done|]. rewrite Hσ. set_solver.
Qed.

Lemma istep_cpost q ev q' : istep q ev q' → cpost q.1 ev = q'.1.
Proof. intros Hst. inversion Hst as [C M i α e e' _ _ Hb| | | | | | | |]; subst; simpl; try done. by destruct Hb as [-> | ->]. Qed.

Lemma cghost_sub C ev : cghost C ev ⊆ cpost C ev.
Proof. unfold cghost. repeat case_match; set_solver. Qed.

(** An entry whose end or dual end is held after the ghost step is kept. *)
Lemma hghost_keep K Ξ Ξ' o he : hghost K Ξ Ξ' → Ξ !! o = Some he → o ∈ dom Ξ' ∨ edual o ∈ dom Ξ' →
  Ξ' !! o = Some he.
Proof. intros Hr Ho Hd. by apply (hrel_keep _ _ _ _ _ Hr). Qed.

Lemma hghost_dom K Ξ Ξ' k : hghost K Ξ Ξ' → k ∈ dom Ξ' → k ∈ dom Ξ ∨ ech k ∈ K.
Proof. intros Hr Hk. left. by apply (hrel_dom _ _ _ Hr). Qed.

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

(** ** Held ends stay restricted or idle along a closed step *)

(** An update that keeps the protocol of every entry it keeps. *)
Lemma hlow_back i X Ξ Ξ' o j en' : hlow i X Ξ Ξ' → Ξ' !! o = Some (j, en') →
  ∃ i0 en, Ξ !! o = Some (i0, en) ∧ en.1 = en'.1.
Proof.
  intros (Hd & Hk & Hdec) Ho'. assert (o ∈ dom Ξ) as Hdo by (rewrite <-Hd; by eapply elem_of_dom_2).
  apply elem_of_dom in Hdo as [[i0 en0] Ho]. exists i0, en0. split; [done|].
  destruct (decide (i0 = i)) as [->|Hne].
  2: { rewrite (Hk o _ Ho (or_introl Hne)) in Ho'. by injection Ho' as <- <-. }
  destruct (decide (o ∈ X)) as [HoX|HoX].
  { rewrite (Hk o _ Ho (or_intror HoX)) in Ho'. by injection Ho' as <- <-. }
  destruct (Hdec o en0 Ho HoX ltac:(set_solver)) as [H1 H2].
  destruct (decide (idle en0.1.1)) as [Hi|Hi].
  - rewrite (H1 Hi) in Ho'. by injection Ho' as <- <-.
  - destruct (H2 Hi) as (a' & Ho2 & _). rewrite Ho2 in Ho'. by injection Ho' as <- <-.
Qed.

Lemma hmove_back i j M Ξ Ξ' o j' en' : hmove i j M Ξ Ξ' → (∀ e, e ∈ M → holds Ξ i e ∨ e ∉ dom Ξ) →
  Ξ' !! o = Some (j', en') → ∃ i0 en, Ξ !! o = Some (i0, en) ∧ en.1 = en'.1.
Proof.
  intros (Hd & Hk & Hm) HM Ho'. assert (o ∈ dom Ξ) as Hdo by (rewrite <-Hd; by eapply elem_of_dom_2).
  apply elem_of_dom in Hdo as [[i0 en0] Ho]. exists i0, en0. split; [done|].
  destruct (decide (o ∈ M)) as [HoM|HoM].
  - destruct (HM o HoM) as [[en1 Ho1]|Hn]; [|by apply elem_of_dom_2 in Ho].
    rewrite Ho in Ho1. injection Ho1 as -> <-.
    destruct (Hm o en0 HoM Ho) as (a' & Ho2 & _). rewrite Ho2 in Ho'. by injection Ho' as <- <-.
  - rewrite (Hk o _ Ho HoM) in Ho'. by injection Ho' as <- <-.
Qed.

Lemma cl_frame (C C' : gset chan) (Ξ Ξ0 : held) :
  (∀ o i en, Ξ !! o = Some (i, en) → ech o ∈ C ∨ idle en.1.1) →
  (∀ k j en', Ξ0 !! k = Some (j, en') → ∃ i en, Ξ !! k = Some (i, en) ∧ en.1 = en'.1 ∧ (ech k ∈ C → ech k ∈ C')) →
  ∀ k j en', Ξ0 !! k = Some (j, en') → ech k ∈ C' ∨ idle en'.1.1.
Proof.
  intros Hc Hb k j en' Hk. destruct (Hb k j en' Hk) as (i & en & Hk0 & Hen & HCC).
  destruct (Hc k i en Hk0) as [H|H]; [left; by apply HCC|right; by rewrite <-Hen].
Qed.

Lemma ech_ne_pair o k : k ≠ o → k ≠ edual o → ech k ≠ ech o.
Proof. intros H1 H2 He. destruct (ech_eq o k He); contradiction. Qed.

Lemma closed_next T ev q q' Ξ Ξ' :
  itstep q ev q' → hnext q.1 ev Ξ Ξ' → closedX q Ξ → hok T q Ξ → closedX q' Ξ'.
Proof.
  intros [Hst Hτ] (Ξ0 & Hn & Hg) Hc Hh.
  pose proof (hk_restr Hh) as Hr. pose proof (hk_ifc Hh) as Hpf.
  enough (closedX q' Ξ0) as Hc0.
  { intros k i en Hk. exact (Hc0 k i en (hrel_lookup _ _ _ _ _ Hg Hk)). }
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC|C0 M0 i e o e' Hi Hs']; subst; cbn [hstep] in Hn; unfold closedX in *; cbn [fst] in *.
  - by subst.
  - apply (cl_frame C0 C0 Ξ); [done|]. intros k j en' Hk.
    destruct (hlow_back _ _ _ _ _ _ _ Hn Hk) as (i0 & en & H0 & E). eauto.
  - destruct Hn as (π & m1 & m2 & ->). intros k j en' Hk.
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [left; set_solver|].
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [left; set_solver|].
    destruct (Hc k j en' Hk) as [H|H]; [left; set_solver|by right].
  - destruct Hn as (M & _ & ->). apply (cl_frame C0 C0 Ξ); [done|]. intros k j' en' Hk.
    rewrite lookup_hown' in Hk. apply fmap_Some in Hk as ([i0 en0] & Hk & E).
    exists i0, en0. split_and!; [done| |done]. case_decide; simplify_eq; done.
  - destruct Hn as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
      Ho & Ho' & HM & Ha & Hb & Hm & Ξn & Hn' & ->).
    pose proof (ifc_pair _ _ _ _ _ _ _ Hpf Ho Ho') as HoC.
    intros k j' en' Hk.
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [by left|].
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [left; by rewrite ech_edual|].
    apply lookup_union_Some_raw in Hk as [Hk|[_ Hk]].
    2:{ left. by destruct (Hn' k (elem_of_dom_2 _ _ _ Hk)) as [? _]. }
    revert k j' en' Hk. apply (cl_frame C0 C0 Ξ); [done|]. intros k j' en' Hk.
    assert (HM' : ∀ e, e ∈ Mw → holds Ξb i e ∨ e ∉ dom Ξb).
    { intros e0 He0. destruct (HM e0 He0) as [Hh0|[Hn0 _]].
      - left. apply (hlow_holds j {[edual o]} Ξa Ξb); [done|]. by apply (hlow_holds i ({[o]} ∪ Mw) Ξ Ξa).
      - right. destruct Ha as [Hda _]. destruct Hb as [Hdb _]. by rewrite Hdb, Hda. }
    destruct (hmove_back _ _ _ _ _ _ _ _ Hm HM' Hk) as (ib & enb & Hkb & Eb).
    destruct (hlow_back _ _ _ _ _ _ _ Hb Hkb) as (ia & ena & Hka & Ea).
    destruct (hlow_back _ _ _ _ _ _ _ Ha Hka) as (i0 & en0 & Hk0 & E0).
    exists i0, en0. split_and!; [done|congruence|by intros].
  - destruct Hn as (Ξa & Ξb & [en1 Ho] & [en2 Ho'] & Ha & Hb & ->).
    pose proof (ifc_pair _ _ _ _ _ _ _ Hpf Ho Ho') as HoC.
    apply (cl_frame C0 _ Ξ); [done|]. intros k j' en' Hk.
    apply lookup_delete_Some in Hk as [Hk1 Hk]. apply lookup_delete_Some in Hk as [Hk2 Hk].
    destruct (hlow_back _ _ _ _ _ _ _ Hb Hk) as (ia & ena & Hka & Ea).
    destruct (hlow_back _ _ _ _ _ _ _ Ha Hka) as (i0 & en0 & Hk0 & E0).
    exists i0, en0. split_and!; [done|congruence|]. intros Hkc. apply elem_of_difference.
    split; [done|]. rewrite elem_of_singleton. apply ech_ne_pair; congruence.
  - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ho & Ho' & Ha & Hb & ->).
    pose proof (ifc_pair _ _ _ _ _ _ _ Hpf Ho Ho') as HoC.
    intros k j' en' Hk.
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [by left|].
    apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [left; by rewrite ech_edual|].
    revert k j' en' Hk. apply (cl_frame C0 C0 Ξ); [done|]. intros k j' en' Hk.
    destruct (hlow_back _ _ _ _ _ _ _ Hb Hk) as (ia & ena & Hka & Ea).
    destruct (hlow_back _ _ _ _ _ _ _ Ha Hka) as (i0 & en0 & Hk0 & E0).
    exists i0, en0. split_and!; [done|congruence|by intros].
  - destruct Hn as [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & H1 & H2 & _ & _ & HS2 & HS2' & ->)|(Hnd & HI1 & HI2)].
    + assert (o1 ≠ o2) as H12.
      { intros <-. rewrite H1 in H2. injection H2 as _ Hx. by apply (pt_dual_ne' x). }
      intros k' j' en' Hk. apply kmapr_lookup_inv in Hk as (k & -> & Hk).
      apply lookup_delete_Some in Hk as (Hk1 & Hk). apply lookup_delete_Some in Hk as (Hk2 & Hk).
      destruct (decide (k = edual o1)) as [->|Hk3].
      * assert (csub o1 o2 (edual o1) = o2) as -> by (unfold csub; by rewrite decide_True).
        unfold hsty1 in Hk. rewrite lookup_alter in Hk. destruct (Ξ !! edual o1) as [[j0 en0]|] eqn:E1; rewrite ?E1 in Hk; rewrite ?decide_True in Hk by done; simplify_eq/=.
        assert (ech o2 ≠ ech o1) as Hne by (apply ech_ne_pair; congruence).
        destruct (decide (ech o2 ∈ C0)) as [Hc2|Hc2]; [left; set_solver|right].
        destruct (Hc o2 _ _ H2) as [?|Hi2]; [done|]. simpl in Hi2. by apply (idle_ssub _ _ (HS2 Hc2)).
      * rewrite csub_eq_off by congruence. unfold hsty1 in Hk. rewrite lookup_alter_ne in Hk by congruence.
        destruct (Hc k _ _ Hk) as [H|H]; [left|by right].
        apply elem_of_difference. split; [done|]. rewrite elem_of_singleton. apply ech_ne_pair; congruence.
    + destruct (decide (ech o2 ∈ C0)) as [Hc2|Hc2].
      * rewrite (HI1 Hc2). intros k j' en' Hk. apply map_lookup_filter_Some in Hk as [Hk [Hne1 _]]. simpl in Hne1.
        destruct (Hc k _ _ Hk) as [H|H]; [left; set_solver|by right].
      * destruct (HI2 Hc2) as (t & j & S2 & x & fm & S' & fm' & E & Hi2 & Hss & ->).
        assert (o1 ∉ dom Ξ) as Hn1.
        { destruct Hnd as [?|Hnd]; [done|]. exfalso. apply Hnd. by eapply elem_of_dom_2. }
        assert (edual o1 ∉ dom Ξ) as Hn1'.
        { intros Hx. apply Hn1. rewrite <-(edual_edual o1). apply Hr; [by rewrite ech_edual|done]. }
        intros k j' en' Hk. apply lookup_insert_Some in Hk as [[<- Ek]|[_ Hk]].
        { right. injection Ek as <- <-. simpl. by apply (idle_ssub _ _ Hss). }
        destruct (Hc k _ _ Hk) as [H|H]; [left|by right].
        apply elem_of_difference. split; [done|]. rewrite elem_of_singleton.
        apply ech_ne_pair; intros ->; [apply Hn1|apply Hn1']; by eapply elem_of_dom_2.
  - by unfold ev_tau in Hτ.
  - destruct Hn as (Ξo & Hdo & Hno & Hid & ->). intros k j' en' Hk.
    apply lookup_union_Some_raw in Hk as [Hk|[_ Hk]]; [right; exact (Hid k _ Hk)|].
    apply lookup_delete_Some in Hk as [Hk1 Hk]. case_decide as HoC.
    + apply lookup_delete_Some in Hk as [Hk2 Hk].
      destruct (Hc k _ _ Hk) as [H|H]; [left|by right].
      apply elem_of_difference. split; [done|]. rewrite elem_of_singleton. apply ech_ne_pair; congruence.
    + destruct (Hc k _ _ Hk) as [H|H]; [left|by right].
      apply elem_of_difference. split; [done|]. rewrite elem_of_singleton. intros Hx. apply HoC. by rewrite <-Hx.
Qed.

Lemma closed_repoint W q Ξ Ξ' : hrepoint W q Ξ Ξ' → closedX q Ξ → closedX q Ξ'.
Proof.
  intros Hrp Hc o i en' Ho'. destruct (hrepoint_back _ _ _ _ _ _ _ Hrp Ho') as (en & Ho & E1 & _).
  destruct (Hc o i en Ho) as [?|Hi]; [by left|right]. by rewrite <-E1.
Qed.

(** ** P along closed steps *)

Definition PX (W : world) (Ξ : held) (T : ty) (q : config) : Prop :=
  ∀ n, Pm live (Some (Some tt)) n W Ξ T q.

Lemma olt_zero_one : olt ozero (onat 1).
Proof. done. Qed.

(** The held ends before the update of a step: a creation may first
    rename the released ends of its channel c to a fresh d. *)
Definition hpre (q : config) (ev : event) (Ξ Ξ1 : held) : Prop :=
  Ξ1 = Ξ ∨ ∃ c d, ev_newc ev = Some c ∧ c ∉ q.1 ∧ d ∉ q.1 ∧ c ≠ d ∧ EPos d ∉ dom Ξ ∧ ENeg d ∉ dom Ξ ∧
    Ξ1 = gren (cmv c d) Ξ.

Lemma hpre_none q ev Ξ Ξ1 : hpre q ev Ξ Ξ1 → ev_newc ev = None → Ξ1 = Ξ.
Proof. intros [?|(c & d & E & _)] Hn; [done|]. congruence. Qed.

Lemma hpre_keep q ev Ξ Ξ1 o he : hpre q ev Ξ Ξ1 → ech o ∈ q.1 → Ξ !! o = Some he → Ξ1 !! o = Some he.
Proof.
  intros [->|(c & d & _ & Hc & Hd & Hcd & Hp & Hn & ->)] Ho H; [done|].
  change (gren (cmv c d) Ξ) with (kmapr (cmv c d) Ξ).
  assert (cmv c d o = o) as Eo by (apply cmv_id; intros Hx; apply Hc; by rewrite <-Hx).
  rewrite <-Eo at 1. apply kmapr_lookup; [by apply kinj_cmv|done].
Qed.

Section px.
  Context (T : ty).

  Lemma PX_clauses W Ξ q : PX W Ξ T q →
    MPclauses live (Some (Some tt)) (onat 1) (Vm live (Some (Some tt))) (Pm live (Some (Some tt)))
      (Vm live (Some (Some tt)) (onat 1)) (Pm live (Some (Some tt)) (onat 1)) W Ξ T q.
  Proof. intros HP. apply (Pm_clauses _ _ (onat 1) W); [exact olt_zero_one|apply HP|apply wext_refl]. Qed.

  Lemma PX_hok W Ξ q : PX W Ξ T q → hok T q Ξ.
  Proof. intros HP. exact (proj1 (proj2 (proj2 (PX_clauses W Ξ q HP)))). Qed.

  Lemma PX_hready W Ξ q t o : PX W Ξ T q → closedX q Ξ → holds Ξ t o → hready W q Ξ.
  Proof.
    intros HP Hc [en Ho]. destruct (PX_clauses W Ξ q HP) as (Hstop & Hrdy & _).
    apply Hrdy. intros Hirr. destruct (Hstop Hirr) as (v & E & Hq & HV & _).
    unfold erase in Hq. injection Hq as Hq1 _.
    pose proof (Vm_tfree_empty _ _ _ _ _ _ _ (hk_tfree (PX_hok W Ξ q HP)) HV) as H0.
    pose proof (proj1 (hifc_empty _ _) H0 o (elem_of_dom_2 _ _ _ Ho)) as Hx. rewrite Hq1 in Hx. set_solver.
  Qed.

  (** The end of a session redex of a closed configuration is restricted:
      an offer on an interface end asks a protocol that is not idle. *)
  Lemma PX_redex_closed W Ξ q t e a o : PX W Ξ T q → closedX q Ξ →
    q.2 !! t = Some e → act e = Some a → aend a = Some o → ech o ∈ q.1.
  Proof.
    intros HP Hc He Ha Ho. destruct (decide (ech o ∈ q.1)) as [?|HoC]; [done|exfalso].
    destruct (aend_step e a o Ha Ho) as (σ & e' & Hs & Hσ).
    destruct (act_step _ _ _ Hs) as (a' & Ha' & Hoff). rewrite Ha in Ha'. injection Ha' as <-.
    destruct (PX_clauses W Ξ q HP) as (_ & _ & _ & _ & Hsn & Hrv & Hcl & Hse & Hbr & _).
    destruct q as [C M]. simpl in *.
    assert (∀ S0 x fm, hifc C Ξ !! o = Some ((S0, x), fm) → unfoldS S0 = SSkip) as Hid.
    { intros S0 x fm H. apply lookup_hifc_Some in H as [_ (i & H)].
      destruct (Hc o i _ H) as [?|Hi]; [done|exact Hi]. }
    assert (Hst : istep (C, M) (EvOffer t σ) (C ∖ sentc σ, <[t := e']> M)).
    { apply (p_act_session C M t e); [done|done|].
      destruct σ as [o0 w|o0 w|o0|o0 b|o0 b|os]; simpl in Hσ |- *;
        [idtac..|exfalso; exact (aend_not_link _ _ _ Ho Hoff)]; assert (o0 = o) as -> by set_solver; set_solver. }
    destruct σ as [o0 w|o0 w|o0|o0 b|o0 b|os]; simpl in Hσ;
      [idtac..|exact (aend_not_link _ _ _ Ho Hoff)]; assert (o0 = o) as -> by set_solver.
    - destruct (Hsn _ _ _ _ Hst) as (S0 & x & fm & ?m & ?U & ?S & ?Ψv & ?Ψr & ?Θe & ?Σe & ?Ψo & ?Ξ1 & Hl & Hu & _).
      pose proof (Hid _ _ _ Hl) as Hi. congruence.
    - destruct (Hrv _ _ _ _ Hst) as (S0 & x & fm & ?y1 & ?y2 & ?y3 & Hl & Hu & _).
      pose proof (Hid _ _ _ Hl) as Hi. congruence.
    - destruct (Hcl _ _ _ Hst) as (S0 & x & fm & ?y1 & Hl & Hu & _).
      pose proof (Hid _ _ _ Hl) as Hi. congruence.
    - destruct (Hse _ _ _ _ Hst) as (S0 & x & fm & ?y1 & ?y2 & ?y3 & Hl & Hu & _).
      pose proof (Hid _ _ _ Hl) as Hi. congruence.
    - destruct (Hbr _ _ _ _ Hst) as (S0 & x & fm & ?y1 & ?y2 & ?y3 & Hl & Hu & _).
      pose proof (Hid _ _ _ Hl) as Hi. congruence.
  Qed.

  (** A link redex of a closed configuration has a restricted end: an
      offered link would need two interface ends that are not idle (Q-Link). *)
  Lemma PX_link_closed W Ξ q s es o1 o2 : PX W Ξ T q → closedX q Ξ → q.2 !! s = Some es →
    act es = Some (ALink o1 o2) → ech o1 ∈ q.1 ∨ ech o2 ∈ q.1.
  Proof.
    intros HP Hc Hes Ha. destruct (decide (ech o1 ∈ q.1 ∨ ech o2 ∈ q.1)) as [?|Hn]; [done|exfalso].
    destruct (act_offer es _ (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' Hs].
    destruct (PX_clauses W Ξ q HP) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HL & _).
    destruct q as [C M]. simpl in *.
    assert (istep (C, M) (EvOffer s (SLink ({[o1]} ∪ {[o2]}))) (C ∖ sentc (SLink ({[o1]} ∪ {[o2]})), <[s := e']> M)) as Hst.
    { apply (p_act_session C M s es); [done|done|]. simpl. set_solver. }
    destruct (HL _ _ _ Hst) as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Ξ' & _ & _ & Hp1 & _ & [_ Hni] & _).
    apply lookup_hifc_Some in Hp1 as [Hp1C (i & Hp1)].
    destruct (Hc p1 i _ Hp1) as [Hx|Hx]; [done|by apply Hni].
  Qed.

  (** Renaming the ends of a channel c that no thread names and no
      restricted channel is, to a fresh d, keeps P (fusion at D = ∅). *)
  Lemma PX_rename W Ξ q c d : PX W Ξ T q → closedX q Ξ →
    c ∉ q.1 → c ∉ echans (soup q.2) → d ∉ q.1 → c ≠ d → EPos d ∉ dom Ξ → ENeg d ∉ dom Ξ →
    PX W (gren (cmv c d) Ξ) T q ∧ closedX q (gren (cmv c d) Ξ).
  Proof.
    intros HP Hc Hc1 Hc2 Hd1 Hcd Hp Hn.
    assert (Hnd : ∀ o, o ∈ dom Ξ → ech o ≠ d).
    { intros o Ho Hx. destruct o; simpl in Hx; subst; [by apply Hp|by apply Hn]. }
    pose proof (PX_hok W Ξ q HP) as Hh.
    assert (Hph : ∀ o, pheld (mproj (hifc q.1 Ξ)) (erase q) o → ech o ≠ d).
    { intros o [Ho|Ho].
      - rewrite dom_mproj in Ho. apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [_ (i & Ho)].
        apply Hnd. by eapply elem_of_dom_2.
      - unfold erase in Ho. simpl in Ho. intros Hx. rewrite Hx in Ho. done. }
    split.
    - intros n. rewrite <-(hforget_empty (gren (cmv c d) Ξ)).
      eapply Fusion.Pm_gfuse; [exact (HP n)| | |].
      + unfold Fusion.fside. split_and!; [|exact (hk_tfree Hh)|exact (hk_ifc Hh)].
        unfold erase. simpl. intros x Hx1 Hx2. unfold chans_of in Hx2. apply elem_of_map in Hx2 as (o & -> & Ho).
        rewrite dom_mproj in Ho. apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [Ho _]. done.
      + unfold Fusion.qfuse. split_and!.
        * unfold fuse_ok. split_and!.
          -- intros o. apply cmv_edual.
          -- intros o1 o2 H1 H2 E. apply (cmv_inj c d); [by apply Hph|by apply Hph|exact E].
          -- intros o1 o2 H1 H2 E. left. rewrite <-cmv_edual in E.
             apply (cmv_inj c d); [by apply Hph| |exact E]. rewrite ech_edual. by apply Hph.
          -- set_solver.
          -- intros o Ho. set_solver.
        * rewrite (right_id_L ∅ (∪)). apply set_eq. intros x. rewrite elem_of_map. split.
          -- intros Hx. exists x. split; [|done]. unfold gch, cmv. simpl. rewrite decide_False; [done|].
             intros ->. done.
          -- intros (y & -> & Hy). unfold gch, cmv. simpl. rewrite decide_False; [done|]. intros ->. done.
        * intros i. destruct (q.2 !! i) as [e|] eqn:Ei; [|done]. apply Occ.crel_refl. intros o Ho. hnf. intros _.
          symmetry. apply cmv_id. intros Hx. apply Hc2. apply elem_of_echans. exists e.
          split; [apply elem_of_soup; eauto|]. apply elem_of_fchans. eauto.
      + unfold Fusion.hfz, cnt, Fusion.hdpairs. intros o o' he he' Hx. set_solver.
    - intros o i en Ho. change (gren (cmv c d) Ξ) with (kmapr (cmv c d) Ξ) in Ho.
      apply kmapr_lookup_inv in Ho as (o0 & -> & Ho0). destruct (Hc o0 i en Ho0) as [H|H]; [left|by right].
      rewrite cmv_id; [done|]. intros Hx. apply Hc1. by rewrite <-Hx.
  Qed.

  Context (EM : excluded_middle) (FC : functional_choice).

  (** A closed step of P_Ξ whose new channel, if any, names no interface
      end: one successor for every level. *)
  Lemma PX_step W Ξ q ev q' : PX W Ξ T q → closedX q Ξ → itstep q ev q' →
    (∀ c, ev_newc ev = Some c → c ∉ chans_of (mproj (hifc q.1 Ξ))) →
    ∃ W' Ξ0 Ξ', wext W W' ∧ hnext q.1 ev Ξ Ξ0 ∧ hrepoint W' q' Ξ0 Ξ' ∧ PX W' Ξ' T q'.
  Proof.
    intros HP Hc Hst Hcl.
    destruct (exist_prop EM FC (world * held)
      (λ x lv, wext W x.1 ∧ (∃ Ξ0, hnext q.1 ev Ξ Ξ0 ∧ hrepoint x.1 q' Ξ0 x.2) ∧
               Pm live (Some (Some tt)) lv x.1 x.2 T q'))
      as ([W' Ξ'] & Hx).
    - intros x a b Hab (H1 & H2 & H3). split_and!; [done|done|]. by eapply Pm_down.
    - intros lv. set (c := ev_cost live ev). set (m := oadd (osucc lv) c).
      assert (olt ozero m) as Hm0.
      { apply (olt_trans_le _ (osucc lv)); [done|apply ole_oadd]. }
      destruct (Pm_clauses _ _ m W Ξ T q Hm0 (HP m) W (wext_refl W))
        as (_ & _ & _ & Htau & _ & _ & _ & _ & _ & _ & Hdis).
      destruct (decide (ev_dis ev)) as [Hd|Hnd].
      + destruct (istep_dis_inv _ _ _ (proj1 Hst) Hd) as (i & o & Eev & _).
        pose proof (proj1 Hst) as Hst1. rewrite Eev in Hst1.
        destruct (Hdis i o q' Hst1) as (_ & Ξ' & _ & Hn & Hcost).
        assert (c = c_link live) as Ec by (unfold c; by rewrite Eev). rewrite <-Ec in Hcost.
        exists (W, Ξ'). split_and!; [apply wext_refl|exists Ξ'; split; [rewrite Eev; exact Hn|apply hrepoint_refl]|]. simpl.
        destruct (decide (c = 0)) as [Hc0|Hc0].
        * apply (Pm_down _ _ lv m); [unfold m; rewrite Hc0, oadd_0; apply ole_succ_r, ole_refl|].
          exact (proj1 Hcost Hc0).
        * apply (proj2 Hcost Hc0). unfold m. apply oadd_mono_l, ole_succ_r, ole_refl.
      + destruct (Htau ev q' (proj1 Hst) (proj2 Hst) Hnd) as (W' & Ξ' & HW & Hn & Hcost).
        { intros c' Hc1 Hc2. destruct (istep_tau_chans _ _ _ (proj1 Hst) (proj2 Hst) Hnd c' Hc1) as [Hc0|Hnew].
          - unfold chans_of in Hc2. apply elem_of_map in Hc2 as (o & -> & Ho). rewrite dom_mproj in Ho.
            apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [Hn _]. done.
          - exact (Hcl c' Hnew Hc2). }
        exists (W', Ξ'). split_and!; [done|done|]. simpl.
        destruct (decide (c = 0)) as [Hc0|Hc0].
        * apply (Pm_down _ _ lv m); [unfold m; rewrite Hc0, oadd_0; apply ole_succ_r, ole_refl|].
          exact (proj1 Hcost Hc0).
        * apply (proj2 Hcost Hc0). unfold m. apply oadd_mono_l, ole_succ_r, ole_refl.
    - destruct (proj1 (proj2 (Hx ozero))) as (Ξ0 & Hn & Hrp).
      exists W', Ξ0, Ξ'. split_and!; [exact (proj1 (Hx ozero))|exact Hn|exact Hrp|].
      intros n. exact (proj2 (proj2 (Hx n))).
  Qed.

  (** A closed step of P_Ξ: a creation first renames the released ends of
      its channel ([PX_rename], [hpre]). *)
  Lemma PX_step' W Ξ q ev q' : PX W Ξ T q → closedX q Ξ → itstep q ev q' →
    ∃ W' Ξ1 Ξ0 Ξ', wext W W' ∧ hpre q ev Ξ Ξ1 ∧ hnext q.1 ev Ξ1 Ξ0 ∧ hrepoint W' q' Ξ0 Ξ' ∧
      PX W' Ξ' T q' ∧ closedX q' Ξ'.
  Proof.
    intros HP Hc Hst.
    destruct (ev_newc ev) as [c|] eqn:Ec.
    - destruct (istep_newc _ _ _ c (proj1 Hst) Ec) as (Hc1 & Hc2 & _).
      set (d := fresh (q.1 ∪ set_map ech (dom Ξ) ∪ {[c]}) : chan).
      assert (Hdf : d ∉ q.1 ∪ set_map ech (dom Ξ) ∪ {[c]}) by apply is_fresh.
      assert (Hd1 : d ∉ q.1) by set_solver. assert (Hcd : c ≠ d) by set_solver.
      assert (Hp : EPos d ∉ dom Ξ).
      { intros Hx. apply Hdf. apply elem_of_union_l, elem_of_union_r, elem_of_map. by exists (EPos d). }
      assert (Hn : ENeg d ∉ dom Ξ).
      { intros Hx. apply Hdf. apply elem_of_union_l, elem_of_union_r, elem_of_map. by exists (ENeg d). }
      destruct (PX_rename W Ξ q c d HP Hc Hc1 Hc2 Hd1 Hcd Hp Hn) as [HP1 Hcl1].
      destruct (PX_step W (gren (cmv c d) Ξ) q ev q' HP1 Hcl1 Hst) as (W' & Ξ0 & Ξ' & HW & Hnx & Hrp & HP').
      { intros c' Ec'. rewrite Ec in Ec'. injection Ec' as <-. intros Hx.
        unfold chans_of in Hx. apply elem_of_map in Hx as (o & Eo & Ho). rewrite dom_mproj in Ho.
        apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [_ (i & Ho)].
        change (gren (cmv c d) Ξ) with (kmapr (cmv c d) Ξ) in Ho.
        apply kmapr_lookup_inv in Ho as (o0 & -> & _).
        destruct (decide (ech o0 = c)) as [E0|E0].
        + apply Hcd. rewrite Eo. destruct o0; simpl in *; by rewrite decide_True.
        + rewrite cmv_id in Eo by done. apply E0. by symmetry. }
      exists W', (gren (cmv c d) Ξ), Ξ0, Ξ'. split_and!; [done| |done|done|done|].
      + right. exists c, d. by split_and!.
      + exact (closed_repoint _ _ _ _ Hrp (closed_next T _ _ _ _ _ Hst Hnx Hcl1 (PX_hok W _ q HP1))).
    - destruct (PX_step W Ξ q ev q' HP Hc Hst) as (W' & Ξ0 & Ξ' & HW & Hnx & Hrp & HP'); [intros c' Hx; congruence|].
      exists W', Ξ, Ξ0, Ξ'. split_and!; [done|by left|done|done|done|].
      exact (closed_repoint _ _ _ _ Hrp (closed_next T _ _ _ _ _ Hst Hnx Hc (PX_hok W _ q HP))).
  Qed.

  Lemma PX_steps W Ξ q q' : PX W Ξ T q → closedX q Ξ → itsteps q q' →
    ∃ W' Ξ', PX W' Ξ' T q' ∧ closedX q' Ξ'.
  Proof.
    intros HP Hc Hs. revert W Ξ HP Hc. induction Hs as [q|q q1 q2 [ev H1] _ IH]; intros W Ξ HP Hc; [eauto|].
    destruct (PX_step' W Ξ q ev q1 HP Hc H1) as (W' & Ξ1 & Ξ0 & Ξ' & _ & _ & _ & _ & HP' & Hc').
    exact (IH W' Ξ' HP' Hc').
  Qed.
End px.

(** ** No divergence by free steps, restricted links *)

Lemma ev_free_rl f ev : ev_free (ev_rl f ev) → ev_free ev.
Proof. by destruct ev. Qed.

Lemma qsw_fresh' a b (q : config) : a ∉ q.1 → b ∉ q.1 → a ∉ echans (soup q.2) → b ∉ echans (soup q.2) →
  qsw a b q = q.
Proof.
  destruct q as [C M]. simpl. intros Ha Hb Ea Eb.
  pose proof (psw_fresh a b (C, soup M) Ha Hb Ea Eb) as E. unfold psw in E. simpl in E. injection E as E1 _.
  unfold qsw. simpl. rewrite E1. f_equal.
  apply map_eq. intros i. rewrite lookup_fmap. destruct (M !! i) as [e|] eqn:Ei; [simpl|done].
  f_equal. apply emap_swap_fresh; intros Hx; [apply Ea|apply Eb]; apply elem_of_echans; exists e;
    (split; [apply elem_of_soup; eauto|done]).
Qed.

(** No free divergence. A creation at the name of a released end is the
    image under a transposition of a creation at a fresh name ([acc_swap]). *)
Lemma PX_acc T W Ξ q : PX W Ξ T q → closedX q Ξ → Acc (λ y x, pfstep x y) (erase q).
Proof.
  intros HP Hc.
  refine (Pm_ind live (Some (Some tt)) (onat 1) (λ W Ξ T q, closedX q Ξ → Acc (λ y x, pfstep x y) (erase q))
    olt_zero_one _ W Ξ T q (HP (onat 1)) Hc).
  clear. intros W Ξ T [C M] Hb Hc.
  destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ Hb (wext_refl W)) as (_ & _ & Hh & Htau & _ & _ & _ & _ & _ & _ & Hdis).
  assert (Hgo : ∀ ev q', istep (C, M) ev q' → ev_free ev →
    (∀ c, ev_newc ev = Some c → c ∉ chans_of (mproj (hifc C Ξ))) → Acc (λ y x, pfstep x y) (erase q')).
  { intros ev q' Hst Hf Hcl.
    destruct (istep_admin_live _ _ _ Hst Hf) as [Hτ Hcost].
    destruct (decide (ev_dis ev)) as [Hd|Hnd].
    - destruct (istep_dis_inv _ _ _ Hst Hd) as (i & o & -> & _).
      destruct (Hdis i o q' Hst) as (_ & Ξ' & _ & Hn & Hm).
      assert (c_link live = 0) as H0 by exact Hcost. rewrite H0 in Hm.
      destruct (proj1 Hm eq_refl) as [_ HΦ]. apply HΦ. exact (closed_next _ _ _ _ _ _ (conj Hst Hτ) Hn Hc Hh).
    - destruct (Htau ev q' Hst Hτ Hnd) as (W' & Ξ' & _ & (Ξ0 & Hn & Hrp) & Hm).
      { intros c' Hc1 Hc2. destruct (istep_tau_chans _ _ _ Hst Hτ Hnd c' Hc1) as [Hc0|Hnew].
        - unfold chans_of in Hc2. apply elem_of_map in Hc2 as (o & -> & Ho). rewrite dom_mproj in Ho.
          apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [Hn _]. done.
        - exact (Hcl c' Hnew Hc2). }
      rewrite Hcost in Hm. destruct (proj1 Hm eq_refl) as [_ HΦ]. apply HΦ.
      exact (closed_repoint _ _ _ _ Hrp (closed_next _ _ _ _ _ _ (conj Hst Hτ) Hn Hc Hh)). }
  constructor. intros y (q0 & ev0 & q0' & E0 & Hst0 & <- & Hfr).
  destruct q0 as [C0 M0]. unfold erase in E0. simpl in E0. injection E0 as -> HM.
  destruct (relabel_map M M0 (eq_sym HM)) as (f & g & Hr1 & Hr2).
  destruct (istep_rl f g C M M0 ev0 q0' (conj Hr1 Hr2) Hst0) as (ev1 & q1' & f' & g' & Hst1 & Eq1 & Hr' & -> & _).
  simpl in Hfr. apply ev_free_rl in Hfr.
  assert (erase q0' = erase q1') as ->.
  { unfold erase. rewrite Eq1. f_equal. symmetry. exact (rlb_soup _ _ _ _ Hr'). }
  destruct (ev_newc ev1) as [c|] eqn:Ec.
  - destruct (istep_newc _ _ _ c Hst1 Ec) as (HcC & HcE & _). simpl in HcC, HcE.
    set (d := fresh (C ∪ echans (soup M) ∪ set_map ech (dom Ξ) ∪ {[c]}) : chan).
    assert (Hd : d ∉ C ∪ echans (soup M) ∪ set_map ech (dom Ξ) ∪ {[c]}) by apply is_fresh.
    assert (qsw c d (C, M) = (C, M)) as Eq by (apply qsw_fresh'; simpl; set_solver).
    pose proof (istep_swap c d _ _ _ Hst1) as Hsw. rewrite Eq in Hsw.
    rewrite <-(psw_invol c d (erase q1')). apply acc_swap. rewrite <-erase_qsw.
    apply (Hgo _ _ Hsw).
    + exact (proj2 (ev_cls_swap c d false ev1) Hfr).
    + intros c' Hc'. rewrite ev_newc_swap, Ec in Hc'. simpl in Hc'. injection Hc' as <-.
      unfold ChannelSwap.cswap. rewrite decide_True by done. intros Hx. apply Hd.
      unfold chans_of in Hx. apply elem_of_map in Hx as (o & -> & Ho). rewrite dom_mproj in Ho.
      apply elem_of_dom in Ho as [en Ho]. apply lookup_hifc_Some in Ho as [_ (i & Ho)].
      apply elem_of_union_l, elem_of_union_r, elem_of_map. exists o. split; [done|by eapply elem_of_dom_2].
  - apply (Hgo _ _ Hst1 Hfr). intros c' Hc'. by rewrite Ec in Hc'.
Qed.
Section lifting.
  Context (EM : excluded_middle) (FC : functional_choice).

  Lemma PX_no_free_divergence T W Ξ q : PX W Ξ T q → closedX q Ξ → no_free_divergence (erase q).
  Proof.
    intros HP Hc p Hp. destruct (pred_star_lift _ _ Hp) as (q' & Hq' & <-).
    destruct (PX_steps T EM FC W Ξ q q' HP Hc Hq') as (W' & Ξ' & HP' & Hc').
    exact (PX_acc T W' Ξ' q' HP' Hc').
  Qed.

  Lemma PX_links_restricted T W Ξ q : PX W Ξ T q → closedX q Ξ → links_restricted (erase q).
  Proof.
    intros HP Hc p E e o1 o2 Hp HE Ha. destruct (pred_star_lift _ _ Hp) as (q' & Hq' & <-).
    destruct (PX_steps T EM FC W Ξ q q' HP Hc Hq') as (W' & Ξ' & HP' & Hc').
    simpl in HE. assert (e ∈ soup q'.2) as Hin by (rewrite HE; multiset_solver).
    apply elem_of_soup in Hin as [t Ht].
    exact (PX_link_closed T W' Ξ' q' t e o1 o2 HP' Hc' Ht Ha).
  Qed.
End lifting.

(** ** Entries a closed step keeps *)

Lemma istep_link_lbl q u α o1 o2 q' : istep q (EvSolo u α (PickLink o1 o2)) q' →
  α = LSess (SLink ({[o1]} ∪ {[o2]})).
Proof. intros Hst. by inversion Hst. Qed.

(** An entry held by a thread that does not take part, at a step that
    is not a link, keeps its holder, point, credit and tickets, unless
    its channel is released by the ghost step ([hghost]). *)
Lemma next_keep ev q q' Ξ Ξ' o h en :
  itstep q ev q' → hnext q.1 ev Ξ Ξ' → ech o ∈ q.1 → ech o ∈ q'.1 → (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) →
  Ξ !! o = Some (h, en) → h ∉ ev_parts ev → o ∈ dom Ξ' ∨ edual o ∈ dom Ξ' →
  ∃ S, Ξ' !! o = Some (h, ((S, en.1.2), en.2)).
Proof.
  intros [Hst Hτ] (Ξ0 & Hn & Hg) HoC HoC' Hnl Ho Hh Hd.
  enough (Ξ0 !! o = Some (h, en)) as H0.
  { exists en.1.1. rewrite (hghost_keep _ _ _ _ _ Hg H0 Hd). by destruct en as [[? ?] ?]. }
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o' v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o' e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o' b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC|C0 M0 i e o' e' Hi Hs']; subst; cbn [hstep] in Hn; simpl in Hh;
    cbn [fst] in HoC, HoC'.
  - by subst.
  - destruct Hn as (_ & Hk & _). apply (Hk o (h, en) Ho). left. simpl. set_solver.
  - destruct Hn as (? & ? & ? & ->).
    assert (ech o ∈ C0) as Ho1 by exact HoC.
    rewrite !lookup_insert_ne; [done|intros <-; simpl in Ho1; done|intros <-; simpl in Ho1; done].
  - destruct Hn as (M & HM & ->). rewrite lookup_hown', Ho. simpl. rewrite decide_False; [done|].
    intros HoM. destruct (HM o HoM) as [en' Ho']. rewrite Ho in Ho'. injection Ho' as -> _. set_solver.
  - destruct Hn as (Mw & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
      Ho1 & Ho2 & HM & [_ [Ha _]] & [_ [Hb _]] & [_ [Hm _]] & Ξn & _ & ->).
    assert (h ≠ i) by set_solver. assert (h ≠ j) by set_solver.
    assert (Ξc !! o = Some (h, en)) as Hoc.
    { apply Hm; [apply Hb; [apply Ha; [done|by left]|by left]|].
      intros HoM. destruct (HM o HoM) as [[en' Ho']|[Hn' _]]; [|by apply elem_of_dom_2 in Ho]. rewrite Ho in Ho'. congruence. }
    rewrite !lookup_insert_ne; [by apply lookup_union_Some_l| intros <-; rewrite Ho in Ho2; congruence | intros <-; rewrite Ho in Ho1; congruence].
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
  - destruct Hn as (Ξo & Hdo & _ & _ & ->).
    assert (ech o ≠ ech o') as Hne by set_solver.
    apply lookup_union_Some_raw. right. split.
    + apply not_elem_of_dom. intros Hx. apply Hdo, elem_of_singleton in Hx. apply Hne. by rewrite Hx, ech_edual.
    + rewrite lookup_delete_ne by (intros ->; by apply Hne). case_decide; [|done].
      rewrite lookup_delete_ne; [done|]. intros Hx. apply Hne. by rewrite <-Hx, ech_edual.
Qed.

(** The τ link of two held ends, the first case of [hlink]. *)
Definition hlink1 (C : gset chan) (i : nat) (o1 o2 : cend) (Ξ Ξ' : held) : Prop :=
  ∃ (S1 S2 : sty) (x : point) a1 m1 a2 m2 S', Ξ !! o1 = Some (i, ((S1, x), (a1, m1))) ∧ Ξ !! o2 = Some (i, ((S2, pt_dual x), (a2, m2))) ∧
     tlink a1 m2 ∧ tlink a2 m1 ∧ (ech o2 ∉ C → ssub S2 S') ∧ (ech o2 ∈ C → S' = sres) ∧
     Ξ' = kmapr (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) S' Ξ))).

(** In a closed configuration the update of a τ link links two held
    ends, or releases channels and renames nothing in Ξ. *)
Lemma link_cases C i α o1 o2 Ξ Ξ' :
  hstep C (EvSolo i (LSess (SLink α)) (PickLink o1 o2)) Ξ Ξ' →
  hlink1 C i o1 o2 Ξ Ξ' ∨
  ((o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) ∧ (ech o2 ∉ C → o1 ∉ dom Ξ) ∧
   ∀ p he, Ξ' !! p = Some he → ech p ∈ C → Ξ !! p = Some he).
Proof.
  intros Hn. destruct Hn as [H|(Hn & H1 & H2)]; [by left|right]. split_and!; [done| |].
  - intros Hc2. destruct (H2 Hc2) as (t & j & S2 & x & fm & S' & fm' & E & _).
    destruct Hn as [?|Hn]; [done|]. exfalso. apply Hn. by eapply elem_of_dom_2.
  - intros p he Hp Hpc. destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
    + rewrite (H1 Hc2) in Hp. by apply map_lookup_filter_Some in Hp as [Hp _].
    + destruct (H2 Hc2) as (t & j & S2 & x & fm & S' & fm' & E & _ & _ & ->).
      apply lookup_insert_Some in Hp as [[<- _]|[_ Hp]]; [done|done].
Qed.

Lemma istep_link_C q u α o1 o2 q' : istep q (EvSolo u α (PickLink o1 o2)) q' → ech o1 ∈ q.1.
Proof. intros Hst. by inversion Hst. Qed.

(** After a link that does not link two held ends, and its ghost step,
    which acquires nothing, a restricted end held before and renamed to a
    held end afterwards is not renamed and keeps its entry. *)
Lemma link_off_keep (C : gset chan) (Ξ Ξ0 Ξ' : held) o1 o2 o he :
  (∀ p, ech p ∈ C → p ∈ dom Ξ → edual p ∈ dom Ξ) → ech o1 ∈ C →
  (o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) → (ech o2 ∉ C → o1 ∉ dom Ξ) →
  (∀ p he', Ξ0 !! p = Some he' → ech p ∈ C → Ξ !! p = Some he') →
  hghost ∅ Ξ0 Ξ' → Ξ !! o = Some he → ech o ∈ C → csub o1 o2 o ∈ dom Ξ' →
  o ≠ o1 ∧ o ≠ edual o1 ∧ Ξ' !! o = Some he.
Proof.
  intros Hr HC1 Hn Hn2 Hs Hg Ho HoC Hd.
  assert (csub o1 o2 o ∈ dom Ξ0) as Hd0.
  { destruct (hghost_dom _ _ _ _ Hg Hd) as [?|HK]; [done|set_solver]. }
  assert (Hin : ∀ p, p ∈ dom Ξ0 → ech p ∈ C → p ∈ dom Ξ).
  { intros p Hp Hpc. apply elem_of_dom in Hp as [he' Hp]. by eapply elem_of_dom_2, Hs. }
  assert (o ≠ o1) as H1.
  { intros ->. assert (csub o1 o2 o1 = edual o2) as E.
    { unfold csub. rewrite decide_False; [by rewrite decide_True|]. intros Hx. symmetry in Hx. by apply (edual_ne o1). }
    rewrite E in Hd0. destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
    - assert (o2 ∈ dom Ξ) as Ho2.
      { rewrite <-(edual_edual o2). apply Hr; [by rewrite ech_edual|]. apply Hin; [done|by rewrite ech_edual]. }
      destruct Hn as [Hn|Hn]; apply Hn; [by eapply elem_of_dom_2|done].
    - apply (Hn2 Hc2). by eapply elem_of_dom_2. }
  assert (o ≠ edual o1) as H2.
  { intros ->. assert (o1 ∈ dom Ξ) as Ho1.
    { rewrite <-(edual_edual o1). apply Hr; [by rewrite ech_edual|by eapply elem_of_dom_2]. }
    assert (csub o1 o2 (edual o1) = o2) as E by (unfold csub; by rewrite decide_True).
    rewrite E in Hd0. destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
    - assert (o2 ∈ dom Ξ) as Ho2 by (by apply Hin). by destruct Hn as [Hn|Hn]; apply Hn.
    - by apply (Hn2 Hc2). }
  rewrite csub_eq_off in Hd by done. rewrite csub_eq_off in Hd0 by done. split_and!; [done|done|].
  apply elem_of_dom in Hd0 as [he0 Ho0]. pose proof (Hs o he0 Ho0 HoC) as E.
  rewrite Ho in E. injection E as <-. exact (hghost_keep _ _ _ _ _ Hg Ho0 (or_introl Hd)).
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
Lemma link_rel_keep (C : gset chan) (Ξ Ξ0 Ξ' : held) o1 o2 o he : (∀ p, p ∈ dom Ξ → ech p ∈ C) →
  (∀ p, ech p ∈ C → p ∈ dom Ξ → edual p ∈ dom Ξ) → Ξ0 ⊆ Ξ → (o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) →
  hghost ∅ Ξ0 Ξ' → Ξ !! o = Some he → csub o1 o2 o ∈ dom Ξ' → o ≠ o1 ∧ o ≠ edual o1 ∧ Ξ' !! o = Some he.
Proof.
  intros Hc Hr Hs Hn Hg Ho Hd. destruct (decide (csub o1 o2 o ∈ dom Ξ0)) as [Hd0|Hd0].
  - destruct (link_sub_off C Ξ Ξ0 o1 o2 o Hc Hr Hs Hn (elem_of_dom_2 _ _ _ Ho) Hd0) as [H1 H2].
    rewrite csub_eq_off in Hd0, Hd by done. split_and!; [done|done|].
    apply elem_of_dom in Hd0 as [he0 Ho0]. pose proof (lookup_weaken _ _ _ _ Ho0 Hs) as E.
    rewrite Ho in E. injection E as <-. exact (hghost_keep _ _ _ _ _ Hg Ho0 (or_introl Hd)).
  - exfalso. destruct (hghost_dom _ _ _ _ Hg Hd) as [?|HK]; [done|set_solver].
Qed.

Lemma link_keep' {C : gset chan} i o1 o2 Ξ Ξ' o he :
  hlink1 C i o1 o2 Ξ Ξ' → Ξ !! o = Some he → o ≠ o1 → o ≠ o2 →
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

Lemma link_keep {C : gset chan} i o1 o2 Ξ Ξ' o he :
  hlink1 C i o1 o2 Ξ Ξ' → Ξ !! o = Some he → o ≠ o1 → o ≠ o2 →
  o ≠ edual o1 → Ξ' !! csub o1 o2 o = Some he.
Proof.
  intros (S1 & S2 & x & a1 & m1 & a2 & m2 & S' & _ & _ & _ & _ & _ & _ & ->) Ho H1 H2 H3. apply kmapr_lookup; [exact (kinj_csub o1 o2 _)|].
  apply (proj2 (lookup_kdel2 o1 o2 _ _ _)). split_and!; [done|done|].
  unfold hsty1. by rewrite lookup_alter_ne by congruence.
Qed.

Lemma link_holders {C : gset chan} i o1 o2 Ξ Ξ' :
  hlink1 C i o1 o2 Ξ Ξ' → holds Ξ i o1 ∧ holds Ξ i o2 ∧ o1 ≠ o2.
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

(** The update of a step to q', after the renaming of a creation
    ([hpre]), and the re-choice of points in W ([hrepoint]). *)
Definition hnext' (W : world) (q q' : config) (ev : event) (Ξ Ξ' : held) : Prop :=
  ∃ Ξ1 Ξ0, hpre q ev Ξ Ξ1 ∧ hnext q.1 ev Ξ1 Ξ0 ∧ hrepoint W q' Ξ0 Ξ'.

Section run_states.
  Context (EM : excluded_middle) (FC : functional_choice).

  Lemma prun T W0 Ξ0 r l : maximal r l → PX W0 Ξ0 T (r 0) → closedX (r 0) Ξ0 →
    ∃ st : nat → world * held, st 0 = (W0, Ξ0) ∧ ∀ k,
      PX (st k).1 (st k).2 T (r k) ∧ closedX (r k) (st k).2 ∧ wext (st k).1 (st (S k)).1 ∧
      (∀ ev, l k = Some ev → hnext' (st (S k)).1 (r k) (r (S k)) ev (st k).2 (st (S k)).2) ∧ (l k = None → st (S k) = st k).
  Proof.
    intros Hmax H0 Hc0.
    set (Inv := λ (x : world * held) k, PX x.1 x.2 T (r k) ∧ closedX (r k) x.2).
    assert (∀ xk : (world * held) * nat, ∃ y : world * held, Inv xk.1 xk.2 →
       Inv y (S xk.2) ∧ wext xk.1.1 y.1 ∧ (∀ ev, l xk.2 = Some ev → hnext' y.1 (r xk.2) (r (S xk.2)) ev xk.1.2 y.2) ∧
       (l xk.2 = None → y = xk.1)) as Hch.
    { intros [x k]. simpl. destruct (EM (Inv x k)) as [[HP Hc]|Hno]; [|exists x; intros H; by destruct Hno].
      destruct (Hmax k) as [(ev & Hl & Hst)|(_ & Heq & Hl)].
      - destruct (PX_step' T EM FC x.1 x.2 (r k) ev (r (S k)) HP Hc Hst) as (W' & Ξ1 & Ξm & Ξ' & HW & Hpre & Hn & Hrp & HP' & Hc').
        exists (W', Ξ'). intros _.
        split_and!; [split; [done|exact Hc']|done| |].
        + intros ev' Hl'. rewrite Hl in Hl'. injection Hl' as <-. by exists Ξ1, Ξm.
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
  Context (T : ty) (r : nat → config) (l : nat → option event) (Hmax : maximal r l).
  Context (st : nat → world * held).
  Context (Hst : ∀ k, PX (st k).1 (st k).2 T (r k) ∧ closedX (r k) (st k).2 ∧ wext (st k).1 (st (S k)).1 ∧
      (∀ ev, l k = Some ev → hnext' (st (S k)).1 (r k) (r (S k)) ev (st k).2 (st (S k)).2) ∧ (l k = None → st (S k) = st k)).
  Context (HWr : wranked (st 0).1).

  Definition wk (k : nat) : world := (st k).1.
  Definition xk (k : nat) : held := (st k).2.

  Lemma xk_PX k : PX (wk k) (xk k) T (r k).
  Proof. exact (proj1 (Hst k)). Qed.
  Lemma xk_hok k : hok T (r k) (xk k).
  Proof. exact (PX_hok T _ _ _ (xk_PX k)). Qed.
  Lemma xk_cl k : closedX (r k) (xk k).
  Proof. exact (proj1 (proj2 (Hst k))). Qed.
  Lemma xk_rc k : ∀ t e a o, (r k).2 !! t = Some e → act e = Some a → aend a = Some o → ech o ∈ (r k).1.
  Proof. intros t e a o. exact (PX_redex_closed T _ _ _ t e a o (xk_PX k) (xk_cl k)). Qed.
  Lemma wk_ext k : wext (wk k) (wk (S k)).
  Proof. exact (proj1 (proj2 (proj2 (Hst k)))). Qed.
  Lemma xk_next k ev : l k = Some ev → hnext' (wk (S k)) (r k) (r (S k)) ev (xk k) (xk (S k)).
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
  Proof. exact (held_redex _ _ _ (xk_hok k) (xk_rc k) t e a o). Qed.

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
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc. pose proof (xk_rc k) as Hrc.
    intros x. induction x as [x IH] using (well_founded_ind (w_lt_wf (wk k) (wk_ranked k))).
    intros t e a1 o He Ha Ho Hx.
    pose proof (xk_held k t e a1 o He Ha Ho) as Hto.
    destruct (partner_of _ _ _ Hh Hrc t e a1 o He Ha Ho) as (s & en' & Ho' & es & Hes).
    assert (Hwt : wt k t s).
    { split; [exists e, a1; split_and!; [done|done|by apply aend_sess in Ho as [? _]]|].
      exists o. split; [by eapply rend_of|by exists en']. }
    pose proof (partner_busy _ _ _ Hh Hrc t e a1 o s en' He Ha Ho Ho') as Hbusy.
    destruct (holder_act _ _ _ Hh Hrc _ s en' Ho' Hbusy) as (es' & a2 & Hes' & Ha2).
    rewrite Hes in Hes'. injection Hes' as <-.
    destruct (action_cases a2) as [Had|(o2 & Ho2)].
    - exists s. split; [by apply rtc_once|].
      apply (admin_enabled _ s es a2 Hes Ha2 Had). intros o1 o3 ->. exact (PX_link_closed T _ _ _ s es o1 o3 (xk_PX k) Hc Hes Ha2).
    - destruct (decide (o2 = edual o)) as [->|Hne].
      + exists t. split; [done|]. apply (compat_enabled' _ t s e es a1 a2); try done.
        * intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
          rewrite Ho in Ho2. injection Ho2 as Hx'. by apply (edual_ne o).
        * exact (redex_compat _ _ _ Hh Hrc t e a1 o s es a2 He Ha Ho Hes Ha2 Ho2).
      + pose proof (redex_rank _ _ _ Hh Hrc (wk k) t e a1 o s en' es a2 o2
          (PX_hready T _ _ _ t o (xk_PX k) Hc Hto) He Ha Ho Ho' Hes Ha2 Ho2 Hne) as Hlt.
        destruct (IH (hpt (xk k) o2) ltac:(by rewrite <-Hx) s es a2 o2 Hes Ha2 Ho2 eq_refl) as (s' & Hch & Hen).
        exists s'. split; [by eapply rtc_l|done].
  Qed.

  Lemma lf_local_progress k t : pend (r k) t → ∃ s, rtc (wt k) t s ∧ tenabled (r k) s.
  Proof.
    intros Hp. destruct (pend_cases _ _ Hp) as (e & a1 & He & Ha & [(o1 & o2 & ->)|(o & Ho & _)]).
    - exists t. split; [done|].
      apply (admin_enabled _ t e _ He Ha I). intros p1 p2 [= <- <-].
      exact (PX_link_closed T _ _ _ t e o1 o2 (xk_PX k) (xk_cl k) He Ha).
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
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc. pose proof (xk_rc k) as Hrc.
    pose proof (xk_held k t e a1 o He Ha Ho1) as Hto.
    unfold we. rewrite Ho, Hr2.
    destruct (decide (o2 = edual o)) as [->|Hne].
    - left. assert (t ≠ s) as Hts.
      { intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
        rewrite Ho1 in Ho2. injection Ho2 as Hx. by apply (edual_ne o). }
      apply (compat_enabled' _ t s e es a1 a2); try done.
      exact (redex_compat _ _ _ Hh Hrc t e a1 o s es a2 He Ha Ho1 Hes Ha2 Ho2).
    - right. exists k. exact (redex_rank _ _ _ Hh Hrc (wk k) t e a1 o s en' es a2 o2
        (PX_hready T _ _ _ t o (xk_PX k) Hc Hto) He Ha Ho1 Ho' Hes Ha2 Ho2 Hne).
  Qed.

  (** *** The rank stays or drops

      The update keeps the point of the awaited end of a thread that does
      not take part ([next_keep]); the re-choice keeps it or lowers it. *)

  Lemma lf_stab k t : npend (r k) t → t ∉ lparts (l k) →
    we (S k) t = we k t ∨ wchain_lt wk (we (S k) t) (we k t).
  Proof.
    intros Hp Ht. destruct (npend_end _ _ Hp) as (e & a1 & o & He & Ha & Ho & Hr).
    unfold we. rewrite Hr.
    destruct (xk_held k t e a1 o He Ha Ho) as [[[S0 x0] fm0] Hen].
    assert (Hfin : ∀ Ξ2 o' Sx fm, hrepoint (wk (S k)) (r (S k)) Ξ2 (xk (S k)) →
        Ξ2 !! o' = Some (t, ((Sx, x0), fm)) → waits (r (S k)) t o' →
        hpt (xk (S k)) o' = hpt (xk k) o ∨ wchain_lt wk (hpt (xk (S k)) o') (hpt (xk k) o)).
    { intros Ξ2 o' Sx fm Hrp H2 Hw. destruct (hrepoint_lookup _ _ _ _ _ _ _ Hrp H2) as (x & Hx & Hle).
      assert (hpt (xk (S k)) o' = x) as -> by (unfold hpt; by rewrite Hx).
      assert (hpt (xk k) o = x0) as -> by (unfold hpt; by rewrite Hen).
      destruct (Hle t Hw) as [->|Hlt]; [by left|right; by exists (S k)]. }
    destruct (Hmax k) as [(ev & Hl & Hst')|(_ & Heq & Hl)].
    - rewrite Hl in Ht. simpl in Ht. pose proof (xk_next k ev Hl) as Hn.
      destruct ev as [u α [|j|o1 o2]|i j σ|i σ].
      3: { simpl in Ht. assert (t ≠ u) as Htu by set_solver.
           pose proof (istep_link_lbl _ _ _ _ _ _ (proj1 Hst')) as ->.
           pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst') Htu He) as He'.
           rewrite (rend_emap _ t (csub o1 o2) e a1 o); [|exact He'|done|done].
           assert (holds (xk (S k)) t (csub o1 o2 o)) as [en2 Hen2].
           { apply (xk_held (S k) t _ (amap (csub o1 o2) a1) _ He'); [by rewrite act_emap, Ha|by apply aend_amap]. }
           assert (waits (r (S k)) t (csub o1 o2 o)) as Hw.
           { apply (waits_of _ t _ (amap (csub o1 o2) a1) _ He'); [by rewrite act_emap, Ha|by apply aend_amap]. }
           destruct Hn as (Ξ1 & Ξ2 & Hpre & (Ξ0 & Hn & Hg) & Hrp). rewrite (hpre_none _ _ _ _ Hpre eq_refl) in Hn.
           assert (csub o1 o2 o ∈ dom Ξ2) as Hd2 by (apply (hrepoint_in _ _ _ _ _ Hrp); by eapply elem_of_dom_2).
           destruct (link_cases _ _ _ _ _ _ _ Hn) as [H1c|(Hnd & Hnd2 & Hsub)].
           - destruct (link_holders _ _ _ _ _ H1c) as (H1 & H2 & _).
             destruct (link_keep' _ _ _ _ _ o _ H1c Hen) as [S' HS'];
               [exact (holds_ne _ _ _ _ _ (ex_intro _ _ Hen) H1 Htu)|exact (holds_ne _ _ _ _ _ (ex_intro _ _ Hen) H2 Htu)|].
             pose proof (hghost_keep _ _ _ _ _ Hg HS' (or_introl Hd2)) as HS2.
             exact (Hfin Ξ2 _ S' fm0 Hrp HS2 Hw).
           - destruct (link_off_keep _ _ _ _ o1 o2 o _ (hk_restr (xk_hok k)) (istep_link_C _ _ _ _ _ _ (proj1 Hst'))
               Hnd Hnd2 Hsub Hg Hen (xk_rc k t e a1 o He Ha Ho) Hd2) as (Ho1 & Ho1' & HS).
             rewrite csub_eq_off in Hw |- * by done. exact (Hfin Ξ2 o S0 fm0 Hrp HS Hw). }
      all: assert (He' : (r (S k)).2 !! t = Some e)
             by exact (istep_other_eq _ _ _ t e (proj1 Hst') Ht ltac:(intros ?????; discriminate) He).
      all: rewrite (rend_of _ t e a1 o); [|exact He'|done|done].
      all: destruct (xk_held (S k) t e a1 o He' Ha Ho) as [en2 Hen2].
      all: destruct Hn as (Ξ1 & Ξ2 & Hpre & Hn & Hrp).
      all: pose proof (xk_rc k t e a1 o He Ha Ho) as HoC.
      all: pose proof (hpre_keep _ _ _ _ _ _ Hpre HoC Hen) as Hen1.
      all: destruct (next_keep _ _ _ _ _ o t _ Hst' Hn HoC (xk_rc (S k) t e a1 o He' Ha Ho)
             ltac:(intros ?????; discriminate) Hen1 Ht
             (or_introl (hrepoint_in _ _ _ _ _ Hrp (elem_of_dom_2 _ _ _ Hen2)))) as [S' HS'].
      all: exact (Hfin Ξ2 o S' fm0 Hrp HS' (waits_of _ t e a1 o He' Ha Ho)).
    - left. rewrite Heq, Hr. by rewrite (xk_stut k Hl).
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
      - exact (compat_amap' _ _ _ _ Hc Ho (csub_edual o1 o2 o)). }
    all: apply (compat_enabled' _ t s e es a1 a2); [exact (not_eq_sym Hst2)
      |exact (istep_other_eq _ _ _ t e (proj1 Hst') Ht ltac:(intros ?????; discriminate) He)
      |exact (istep_other_eq _ _ _ s es (proj1 Hst') Hs ltac:(intros ?????; discriminate) Hes)|done|done|done].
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
    pose proof (xk_hok k) as Hh. pose proof (xk_cl k) as Hc. pose proof (xk_rc k) as Hrc.
    pose proof (xk_held k t e a1 o He Ha Ho) as Hto.
    destruct (partner_of _ _ _ Hh Hrc t e a1 o He Ha Ho) as (s & en' & Ho' & es & Hes).
    pose proof (partner_busy _ _ _ Hh Hrc t e a1 o s en' He Ha Ho Ho') as Hbusy.
    destruct (proj1 (hk_cap Hh (edual o) en' (lookup_hentry _ _ _ _ Ho'))) as [m Hm].
    assert (Hwk : ∀ s0, wt k t s0 → s0 = s).
    { intros s0 (_ & o0 & Ho0 & Hown). rewrite Hr in Ho0. injection Ho0 as <-.
      exact (holds_fun _ _ _ _ Hown (ex_intro _ _ Ho')). }
    (* Ξ2 is the map before the re-choice of points *)
    assert (Hstay : ∀ Ξ2 en'', hrepoint (wk (S k)) (r (S k)) Ξ2 (xk (S k)) → rend (r (S k)) t = Some o →
        Ξ2 !! edual o = Some (s, en'') →
        en''.2.1 = en'.2.1 → (s ∈ lparts (l k) → free_at (r k) s) → lf_stay k t).
    { intros Ξ2 en'' Hrp Hr' Ho2 Hcr Hfree.
      destruct (hrepoint_lookup _ _ _ _ _ _ _ Hrp Ho2) as (x'' & Ho'' & _). split_and!.
      - unfold fu. rewrite Hr', Hr. unfold hcr. rewrite Ho'', Ho'. destruct en'' as [? [? ?]], en' as [? [? ?]]; simpl in *; by subst.
      - intros s0 Hw0 Hs0. rewrite (Hwk s0 Hw0) in Hs0 |- *.
        split; [apply (run_pend r l Hmax); [done|exact (proj1 Hp)]|]. exists o. split; [done|by eexists].
      - intros s0 Hw0 Hin. rewrite (Hwk s0 Hw0) in Hin |- *. split; [by apply Hfree|].
        intros s' (_ & o0 & Ho0 & Hown). left. rewrite Hr' in Ho0. injection Ho0 as <-.
        exact (holds_fun _ _ _ _ Hown (ex_intro _ _ Ho'')). }
    assert (Hdrop : ∀ Ξ2 o' s' en'', hrepoint (wk (S k)) (r (S k)) Ξ2 (xk (S k)) → rend (r (S k)) t = Some o' →
        Ξ2 !! edual o' = Some (s', en'') →
        (∃ m', en''.2.1 = Some m' ∧ m' < m) → fu (S k) t < fu k t).
    { intros Ξ2 o' s' en'' Hrp Hr' Ho2 (m' & Hm' & Hlt).
      destruct (hrepoint_lookup _ _ _ _ _ _ _ Hrp Ho2) as (x'' & Ho'' & _).
      unfold fu. rewrite Hr', Hr. unfold hcr. rewrite Ho'', Ho'.
      destruct en'' as [? [? ?]], en' as [? [? ?]]; simpl in *; subst; lia. }
    (* the holder lowers the credit of o‾ *)
    assert (Hlow : ∀ Ξ2 a', hrepoint (wk (S k)) (r (S k)) Ξ2 (xk (S k)) →
        Ξ2 !! edual o = Some (s, (en'.1, (a', en'.2.2))) → flt a' en'.2.1 →
        rend (r (S k)) t = Some o → fu (S k) t < fu k t).
    { intros Ξ2 a' Hrp Ho'' Hf Hr'. apply (Hdrop Ξ2 o s _ Hrp Hr' Ho''). simpl. rewrite Hm in Hf. by apply flt_some. }
    destruct (Hmax k) as [(ev & Hl & Hst')|(_ & Heq & Hl)].
    2: { right. apply (Hstay (xk (S k)) en' (hrepoint_refl _ _ _)); [by rewrite Heq|by rewrite (xk_stut k Hl)|done|rewrite Hl; simpl; set_solver]. }
    rewrite Hl in Ht. simpl in Ht. destruct (xk_next k ev Hl) as (Ξ1 & Ξ2 & Hpre & Hn & Hrp).
    assert (Hox : Ξ1 !! edual o = Some (s, en')).
    { apply (hpre_keep _ _ _ _ _ _ Hpre); [rewrite ech_edual; exact (Hrc t e a1 o He Ha Ho)|exact Ho']. }
    assert (Hnl : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → rend (r (S k)) t = Some o).
    { intros Hne. apply (rend_of _ t e a1 o); [|done|done]. by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht). }
    (* t still waits on o, so o and its dual stay held *)
    assert (Hdo : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → edual (edual o) ∈ dom Ξ2).
    { intros Hne. rewrite edual_edual. apply (hrepoint_in _ _ _ _ _ Hrp).
      destruct (xk_held (S k) t e a1 o) as [? Hx]; [|done|done|by apply elem_of_dom_2 in Hx].
      by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht). }
    assert (Hkeep : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → s ∉ ev_parts ev →
        rend (r (S k)) t = Some o → (s ∈ lparts (l k) → free_at (r k) s) → lf_stay k t).
    { intros Hne Hs Hr' Hfree.
      assert (He' : (r (S k)).2 !! t = Some e) by (by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht)).
      assert (ech (edual o) ∈ (r k).1) as Hc2 by (rewrite ech_edual; exact (Hrc t e a1 o He Ha Ho)).
      assert (ech (edual o) ∈ (r (S k)).1) as Hc2' by (rewrite ech_edual; exact (xk_rc (S k) t e a1 o He' Ha Ho)).
      destruct (next_keep _ _ _ _ _ _ _ _ Hst' Hn Hc2 Hc2' Hne Hox Hs (or_intror (Hdo Hne))) as [S0 HS0].
      exact (Hstay Ξ2 _ Hrp Hr' HS0 eq_refl Hfree). }
    destruct Hn as (Ξ0 & Hn & Hg).
    (* the entry of o‾ after the event's own update stays after the ghost step *)
    assert (Hgk : (∀ u α o1 o2, ev ≠ EvSolo u α (PickLink o1 o2)) → ∀ he, Ξ0 !! edual o = Some he →
        Ξ2 !! edual o = Some he).
    { intros Hne he H0. apply (hghost_keep _ _ _ _ _ Hg H0). right. by apply Hdo. }
    destruct (istep_event _ _ _ (proj1 Hst')) as [(u & α & -> & [-> | ->])|[(u & c & ->)|[(u & j & v & ->)
      |[(i & j & o' & w & ->)|[(i & j & o' & ->)|[(i & j & o' & b & ->)|[(u & o1 & o2 & ->)|[(u & σ & ->)|(u & p & ->)]]]]]]]].
    all: try rewrite (hpre_none _ _ _ _ Hpre eq_refl) in Hn.
    - (* β *) right. cbn [hstep] in Hn.
      apply (Hstay Ξ2 en' Hrp); [apply Hnl; intros ?????; discriminate|apply Hgk; [intros ?????; discriminate|by rewrite Hn]|done|].
      intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* a force lowers every non-idle end of its thread *)
      destruct (decide (s = u)) as [->|Hsu].
      + left. cbn [hstep] in Hn.
        destruct (hlow_dec _ _ _ _ _ _ Hn Ho' ltac:(set_solver) Hbusy) as (a' & Ho'' & Hf).
        exact (Hlow Ξ2 a' Hrp (Hgk ltac:(intros ?????; discriminate) _ Ho'') Hf (Hnl ltac:(intros ?????; discriminate))).
      + right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
        intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver.
    - (* new *) right. apply (Hstay Ξ2 en' Hrp); [apply Hnl; intros ?????; discriminate| |done|].
      + apply Hgk; [intros ?????; discriminate|]. cbn [hstep] in Hn. destruct Hn as (? & ? & ? & ->).
        pose proof (istep_new_fresh _ _ _ _ (proj1 Hst')) as Hcf.
        assert (ech (edual o) ∈ (r k).1) as Hx by (rewrite ech_edual; exact (Hrc t e a1 o He Ha Ho)).
        rewrite !lookup_insert_ne; [exact Hox|intros Hy; rewrite <-Hy in Hx; done|intros Hy; rewrite <-Hy in Hx; done].
      + intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* spawn *) cbn [hstep] in Hn. destruct Hn as (M & HM & HΞ).
      destruct (decide (edual o ∈ M)) as [HoM|HoM].
      + (* the dual end goes to the child at its credit *)
        right. assert (s = u) as ->.
        { destruct (HM _ HoM) as [en0 H0]. rewrite Ho' in H0. congruence. }
        destruct (istep_spawn_inv _ _ _ _ _ (proj1 Hst')) as (eu & e' & Heu & Hsu & Hj & Hj' & _).
        assert (Hr' : rend (r (S k)) t = Some o) by (apply Hnl; intros ?????; discriminate).
        assert (HΞ2 : Ξ2 !! edual o = Some (j, en')).
        { apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, lookup_hown', Ho'. simpl. by rewrite decide_True. }
        destruct (hrepoint_lookup _ _ _ _ _ _ _ Hrp HΞ2) as (x'' & HΞ' & _).
        split_and!.
        * unfold fu. rewrite Hr', Hr. unfold hcr. rewrite HΞ', Ho'. by destruct en' as [? [? ?]].
        * intros s0 Hw0 Hs0. exfalso. apply Hs0. rewrite (Hwk s0 Hw0), Hl. simpl. set_solver.
        * intros s0 Hw0 Hs0. rewrite (Hwk s0 Hw0) in Hs0 |- *. rewrite Hl in Hs0.
          split; [apply (istep_free_actor _ _ _ u (proj1 Hst') ltac:(cbn; discriminate)); simpl; set_solver|].
          intros s' (_ & o0 & Ho0 & Hown). rewrite Hr' in Ho0. injection Ho0 as <-.
          rewrite (holds_fun _ _ _ _ Hown (ex_intro _ _ HΞ')). right.
          exists eu, (App v EUnit). split_and!; [exact Heu|exact Hj'|].
          right. destruct (tstep_cerase _ _ _ Hsu) as (x' & Hx' & _). exists (cerase v), x'.
          split; [exact Hx'|]. unfold cerase. simpl. by rewrite emap_emap.
      + right. apply (Hstay Ξ2 en' Hrp); [apply Hnl; intros ?????; discriminate| |done|].
        * apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, lookup_hown', Ho'. simpl. by rewrite decide_False.
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - (* a message *)
      destruct (decide (s = i ∨ s = j)) as [Hsij|Hsij].
      2: { right. apply Hkeep; [intros ?????; discriminate|simpl; set_solver|apply Hnl; intros ?????; discriminate|].
           intros Hx; rewrite Hl in Hx; simpl in Hx; set_solver. }
      left. pose proof (istep_sync_ne _ _ _ _ _ (proj1 Hst')) as Hij.
      cbn [hstep] in Hn. destruct Hn as (Mw & S0 & x & a & m0 & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
        Hi1 & Hj1 & HM & Ha' & Hb' & Hm' & Ξn & _ & HΞ).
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
      { intros s' en'' Hxc Hlt. apply (Hdrop Ξ2 o s' en'' Hrp Hr'); [|exact Hlt].
        apply Hgk; [intros ?????; discriminate|]. rewrite HΞ, !lookup_insert_ne by done. by apply lookup_union_Some_l. }
      destruct Hsij as [->| ->].
      + destruct (decide (edual o ∈ Mw)) as [Hw|Hw].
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
        assert (edual o ∉ Mw) as Hw.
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
        apply (Hlow Ξ2 a'' Hrp); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_delete_ne|done|done].
      + pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(left; simpl; congruence)) as Hxa.
        destruct (hlow_dec _ _ _ _ _ _ Hb' Hxa ltac:(set_solver) Hbusy) as (a'' & Hxb & Hf).
        apply (Hlow Ξ2 a'' Hrp); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_delete_ne|done|done].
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
        apply (Hlow Ξ2 a'' Hrp); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_insert_ne|done|done].
      + pose proof (hlow_keep _ _ _ _ _ _ Ha' Ho' ltac:(left; simpl; congruence)) as Hxa.
        destruct (hlow_dec _ _ _ _ _ _ Hb' Hxa ltac:(set_solver) Hbusy) as (a'' & Hxb & Hf).
        apply (Hlow Ξ2 a'' Hrp); [apply Hgk; [intros ?????; discriminate|]; by rewrite HΞ, !lookup_insert_ne|done|done].
    - (* a link: the dual end of a linked end changes *)
      simpl in Ht. assert (t ≠ u) as Htu by set_solver.
      pose proof (istep_link_other _ _ _ _ _ _ t e (proj1 Hst') Htu He) as He'.
      assert (Hdt : csub o1 o2 o ∈ dom Ξ2).
      { apply (hrepoint_in _ _ _ _ _ Hrp).
        destruct (xk_held (S k) t _ (amap (csub o1 o2) a1) (csub o1 o2 o) He') as [? Hx];
          [by rewrite act_emap, Ha|by apply aend_amap|by apply elem_of_dom_2 in Hx]. }
      pose proof (istep_link_C _ _ _ _ _ _ (proj1 Hst')) as HC1. pose proof (Hrc t e a1 o He Ha Ho) as HoC.
      destruct (link_cases _ _ _ _ _ _ _ Hn) as [Hn0|(Hnd & Hnd2 & Hsub)].
      2: { (* a releasing link renames nothing t sees *)
        right. destruct Hto as [en1 Hen1].
        destruct (link_off_keep _ _ _ _ o1 o2 o _ (hk_restr Hh) HC1 Hnd Hnd2 Hsub Hg Hen1 HoC Hdt) as (Ho1 & Ho1' & Hen2).
        assert (Hc0 : csub o1 o2 o = o) by (apply csub_eq_off; done).
        assert (Hce : csub o1 o2 (edual o) = edual o) by (by rewrite csub_edual, Hc0).
        assert (edual o ∈ dom Ξ2) as Hd3.
        { rewrite <-(hrepoint_dom _ _ _ _ Hrp). apply (hk_restr (xk_hok (S k)));
            [|rewrite (hrepoint_dom _ _ _ _ Hrp); by apply elem_of_dom_2 in Hen2].
          rewrite <-(istep_cpost _ _ _ (proj1 Hst')). simpl. apply elem_of_difference. split; [exact HoC|].
          rewrite elem_of_singleton. by apply ech_ne_pair. }
        destruct (link_off_keep _ _ _ _ o1 o2 (edual o) _ (hk_restr Hh) HC1 Hnd Hnd2 Hsub Hg Ho' ltac:(by rewrite ech_edual)
          ltac:(by rewrite Hce)) as (_ & _ & Hen3).
        apply (Hstay Ξ2 en' Hrp); [|exact Hen3|done|].
        * rewrite <-Hc0. exact (rend_emap _ t (csub o1 o2) e a1 o He' Ha Ho).
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu). }
      destruct (link_holders _ _ _ _ _ Hn0) as (H1 & H2 & H12).
      pose proof Hn0 as Hn1. destruct Hn1 as (S1 & S2 & x & a1' & m1 & a2' & m2 & S' & Hl1 & Hl2 & L1 & L2 & _).
      assert (o ≠ o1) as Ho1 by exact (holds_ne _ _ _ _ _ Hto H1 Htu).
      assert (o ≠ o2) as Ho2 by exact (holds_ne _ _ _ _ _ Hto H2 Htu).
      assert (Htsum : ∀ p en en', ech p ∈ (r k).1 → xk k !! p = Some en → xk k !! edual p = Some en' →
                tpair en.2.2.2 en'.2.2.2).
      { intros p en0 en1 Hu Hq Hq'. apply (hk_tsum Hh p); [exact Hu| |].
        - unfold hview. by rewrite lookup_fmap, Hq.
        - unfold hview. by rewrite lookup_fmap, Hq'. }
      destruct (decide (edual o = o1)) as [Eo1|Ne1]; [|destruct (decide (edual o = o2)) as [Eo2|Ne2]].
      + (* t waits on the dual end of o1, which now faces the dual end of o2 *)
        left. subst o1. rewrite Ho' in Hl1. injection Hl1 as -> ->. simpl in Hm. subst a1'.
        assert (Hc1 : csub (edual o) o2 o = o2) by (unfold csub; rewrite edual_edual, decide_True; done).
        assert (Hr' : rend (r (S k)) t = Some o2).
        { rewrite <-Hc1. exact (rend_emap _ t (csub (edual o) o2) e a1 o He' Ha Ho). }
        assert (HoC2 : ech o2 ∈ (r k).1).
        { pose proof (xk_rc (S k) t _ (amap (csub (edual o) o2) a1) o2 He' ltac:(by rewrite act_emap, Ha)
            ltac:(transitivity (Some (csub (edual o) o2 o)); [by apply aend_amap|by rewrite Hc1])) as Hx.
          rewrite <-(istep_cpost _ _ _ (proj1 Hst')) in Hx. simpl in Hx. set_solver. }
        pose proof (hk_restr Hh o2 HoC2 ltac:(by apply elem_of_dom_2 in Hl2)) as Hd0.
        apply elem_of_dom in Hd0 as [[s2 r2] Hr2].
        assert (edual o2 ≠ edual o) as Hd1 by (intros Hx; apply Ho2; symmetry; by apply edual_inj).
        assert (edual o2 ≠ o2) as Hd2 by apply edual_ne.
        assert (Hc2 : csub (edual o) o2 (edual o2) = edual o2).
        { apply csub_eq_off; [|done]. rewrite edual_edual. intros Hx. apply H12. by rewrite <-Hx, edual_edual. }
        destruct H2 as [en2 Hen2]. rewrite Hl2 in Hen2. injection Hen2 as <-.
        destruct (tlink_tpair_lt m _ _ (proj2 (proj2 (hk_cap Hh o2 _ (lookup_hentry _ _ _ _ Hl2))))
          L1 (Htsum o2 _ _ HoC2 Hl2 Hr2)) as (kr & Ekr & Hkr).
        apply (Hdrop Ξ2 o2 s2 r2 Hrp Hr').
        { apply (hghost_keep _ _ _ _ _ Hg); [|right; rewrite edual_edual, <-Hc1; exact Hdt].
          rewrite <-Hc2 at 1. apply (link_keep _ _ _ _ _ _ _ Hn0 Hr2 Hd1 Hd2). intros Hx%edual_inj; apply H12; by rewrite Hx. }
        destruct (hk_cap Hh (edual o2) r2 (lookup_hentry _ _ _ _ Hr2)) as ([c2 Ec2] & Hc3 & _).
        exists c2. split; [done|]. simpl in Ekr. rewrite Ec2, Ekr in Hc3. simpl in Hc3. lia.
      + (* t waits on o2, whose dual end is now the dual end of o1 *)
        left. subst o2. rewrite Ho' in Hl2. injection Hl2 as -> ->. simpl in Hm. subst a2'.
        assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc0 : csub o1 (edual o) o = o) by (apply csub_eq_off; done).
        assert (Hr' : rend (r (S k)) t = Some o).
        { rewrite <-Hc0. exact (rend_emap _ t (csub o1 (edual o)) e a1 o He' Ha Ho). }
        pose proof (hk_restr Hh o1 HC1 ltac:(by apply elem_of_dom_2 in Hl1)) as Hd0.
        apply elem_of_dom in Hd0 as [[s1 r1] Hr1].
        assert (edual o1 ≠ o1) as Hd1 by apply edual_ne.
        assert (edual o1 ≠ edual o) as Hd2 by (intros Hx; apply Ho1; symmetry; by apply edual_inj).
        assert (Hc1 : csub o1 (edual o) (edual o1) = edual o) by (unfold csub; by rewrite decide_True).
        destruct (tlink_tpair_lt m _ _ (proj2 (proj2 (hk_cap Hh o1 _ (lookup_hentry _ _ _ _ Hl1))))
          L2 (Htsum o1 _ _ HC1 Hl1 Hr1)) as (kr & Ekr & Hkr).
        destruct (link_keep' _ _ _ _ _ _ _ Hn0 Hr1 Hd1 Hd2) as [S1' HS1'].
        apply (Hdrop Ξ2 o s1 ((S1', r1.1.2), r1.2) Hrp Hr').
        { rewrite Hc1 in HS1'. apply (hghost_keep _ _ _ _ _ Hg HS1'). right. rewrite edual_edual. by rewrite Hc0 in Hdt. }
        destruct (hk_cap Hh (edual o1) r1 (lookup_hentry _ _ _ _ Hr1)) as ([c1 Ec1] & Hc3 & _).
        exists c1. split; [done|]. simpl in Ekr. rewrite Ec1, Ekr in Hc3. simpl in Hc3. lia.
      + (* the link does not touch the dual end of t *)
        right. assert (o ≠ edual o1) as Hn1 by (intros Hx; apply Ne1; by rewrite Hx, edual_edual).
        assert (Hc0 : csub o1 o2 o = o) by (apply csub_eq_off; done).
        assert (edual o ≠ edual o1) as Hd by (intros Hx; apply Ho1; by apply edual_inj).
        assert (Hc' : csub o1 o2 (edual o) = edual o) by (apply csub_eq_off; done).
        apply (Hstay Ξ2 en' Hrp); [| |done|].
        * rewrite <-Hc0. exact (rend_emap _ t (csub o1 o2) e a1 o He' Ha Ho).
        * apply (hghost_keep _ _ _ _ _ Hg); [|right; rewrite edual_edual; by rewrite Hc0 in Hdt].
          rewrite <-Hc' at 1. exact (link_keep _ _ _ _ _ _ _ Hn0 Ho' Ne1 Ne2 Hd).
        * intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
    - exfalso. by destruct Hst' as [_ Hτ].
    - (* a discard: t still waits on o, so the discarded end is not o‾ *)
      right. apply (Hstay Ξ2 en' Hrp); [apply Hnl; intros ?????; discriminate| |done|].
      + apply Hgk; [intros ?????; discriminate|]. cbn [hstep] in Hn. destruct Hn as (Ξo & Hdo' & _ & _ & ->).
        assert (He' : (r (S k)).2 !! t = Some e) by (by apply (istep_other_eq _ _ _ t e (proj1 Hst') Ht)).
        pose proof (xk_rc (S k) t e a1 o He' Ha Ho) as HoS. rewrite <-(istep_cpost _ _ _ (proj1 Hst')) in HoS.
        simpl in HoS. assert (ech o ≠ ech p) as Hne by set_solver.
        apply lookup_union_Some_raw. right. split.
        * apply not_elem_of_dom. intros Hx. apply Hdo', elem_of_singleton in Hx. apply Hne. apply edual_inj in Hx. by subst.
        * rewrite lookup_delete_ne by (intros ->; apply Hne; by rewrite ech_edual). case_decide; [|exact Ho'].
          rewrite lookup_delete_ne; [exact Ho'|]. intros Hx. apply Hne. apply edual_inj in Hx. by subst.
      + intros Hsu; rewrite Hl in Hsu. exact (istep_free_actor _ _ _ s (proj1 Hst') ltac:(cbn; discriminate) Hsu).
  Qed.

End run.

(** ** Adequacy

    Excluded middle and functional choice are explicit hypotheses. They
    pick one successor of P_Ξ for every level, and one per position of a
    run (relation/ExProp.v, [prun]). *)

Section adequacy.
  Context (EM : excluded_middle) (FC : functional_choice).

  (** P_Ξ at the empty interface holds at every lifting of the process. *)
  Lemma PX_lifting T R Ξ q q0 : PX R Ξ T q → closedX q Ξ → erase q0 = erase q →
    ∃ Ξ0, PX R Ξ0 T q0 ∧ closedX q0 Ξ0.
  Proof.
    destruct q as [C M], q0 as [C0 M0]. intros HP Hc E0. unfold erase in E0. simpl in E0.
    injection E0 as -> HM. destruct (relabel_map M M0 (eq_sym HM)) as (f & g & H1 & H2).
    exists (hrelabel f Ξ). split.
    - intros n. exact (Pm_relabel live _ n R Ξ T C M M0 f g (conj H1 H2) (HP n)).
    - intros o i en Ho. apply hrelabel_Some in Ho as (t0 & Ho & _). exact (Hc o t0 en Ho).
  Qed.

  (** ∀ n, P_Ξ^{N,R}⟦Ξ ⊢ T⟧ q at the empty interface ⟹ lock_free (erase q). *)
  Theorem plf_adequacy T R Ξ q :
    wranked R → hifc q.1 Ξ = ∅ → (∀ n, Pm live (Some (Some tt)) n R Ξ T q) → lock_free (erase q).
  Proof.
    intros HWr Hifc HP r l Hr0 Hmax Hfair.
    pose proof (closedX_of_ifc q Ξ Hifc) as Hc.
    destruct (PX_lifting T R Ξ q (r 0) HP Hc Hr0) as (Ξ0 & HP0 & Hc0).
    destruct (prun EM FC T R Ξ0 r l Hmax HP0 Hc0) as (st & Hst0 & Hst).
    assert (wranked (st 0).1) as HWr0 by (by rewrite Hst0).
    refine (lf_run_criterion (erase q) r l Hr0 Hmax Hfair (wt r st) _ _ _ _ _
      nat lt (fu r st) lt_wf _ _ _ point (wchain_lt (wk st)) (we r st)
      (wchain_lt_wf _ (wk_ext T r l Hmax st Hst HWr0) HWr0) _ _).
    - intros k t s. apply (wt_pend T r l Hmax st Hst HWr0).
    - intros k t s. apply (wt_holder T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_local_progress T r l Hmax st Hst HWr0).
    - exact (PX_no_free_divergence EM FC T R Ξ q HP Hc).
    - exact (PX_links_restricted EM FC T R Ξ q HP Hc).
    - intros k t s s'. apply (wt_uniq T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_pers T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_fuel T r l Hmax st Hst HWr0).
    - intros k t. apply (lf_stab T r l Hmax st Hst HWr0).
    - intros k t s. apply (lf_rank T r l Hmax st Hst HWr0).
  Qed.

  (** With no τ-divergence, every weakly fair maximal run makes every
      thread progress. *)
  Theorem plf_thread_progress T R Ξ q :
    wranked R → hifc q.1 Ξ = ∅ → (∀ n, Pm live (Some (Some tt)) n R Ξ T q) → no_tau_divergence (erase q) →
    ∀ r l, erase (r 0) = erase q → maximal r l → wfair r l → thread_progress_run r l.
  Proof.
    intros HWr Hifc HP Hnd. pose proof (closedX_of_ifc q Ξ Hifc) as Hc.
    apply thread_progress; [exact (plf_adequacy T R Ξ q HWr Hifc HP)|exact Hnd|].
    exact (PX_links_restricted EM FC T R Ξ q HP Hc).
  Qed.
End adequacy.
