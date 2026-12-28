(** * The lock-freedom criterion (stage S8, port of theories/lockfree/Criterion.v)

    [lf_run_criterion] derives [lf_run] of one weakly fair maximal run
    from a dependency relation [wt k t s] between threads at position k,
    a measure under a well-founded decidable order, and a rank under a
    well-founded order. The lock-free judgment supplies all three
    (soup/LFAdequacy.v): the dependency is ownership of the dual end,
    the measure is the counter of the dual end, ordered by < on ℕ, and
    the rank is the point of the end a pending thread offers.

    Proof. For a thread t pending on an end of rank e, by well-founded
    induction on e, then by well-founded induction on the measure, then
    by induction on the admin measure of the holder s ([thread_acc]).
    The holder takes part in a later step, by weak fairness when its
    redex is administrative, and by the rank and the outer induction
    when it is blocked. A step of the holder lowers the measure, unless
    it is administrative, and then it lowers the admin measure. The admin
    measure is the accessibility of the holder's erased term in [tRs],
    which includes the spawned children, because a spawn may pass the
    awaited end to a child at an unchanged counter (F2 of
    .claude/notes/redesign/fable-findings.md).

    The port is the old file without [lf_criterion], [fuel_bound],
    [rank_bound] and [waits], which go (quirk A3). Runs label a step with
    an optional event, so "t takes part at k" reads [t ∈ lparts (l k)]. *)

From stdpp Require Import relations.
From GV Require Export lockfree.TauThread.

Definition npend (q : config) (t : nat) : Prop := pend q t ∧ ¬ admin_at q t.

Lemma is_admin_dec a : {is_admin a} + {¬ is_admin a}.
Proof. destruct a; simpl; auto. Defined.

Global Instance admin_at_dec q t : Decision (admin_at q t).
Proof.
  destruct (q.2 !! t) as [e|] eqn:He; [destruct (act e) as [a|] eqn:Ha|].
  - destruct (is_admin_dec a) as [H|H]; [left; by exists e, a|right].
    intros (e' & a' & He' & Ha' & H'). rewrite He in He'. injection He' as <-.
    rewrite Ha in Ha'. by injection Ha' as <-.
  - right. intros (e' & a' & He' & Ha' & _). rewrite He in He'. injection He' as <-. congruence.
  - right. intros (e' & a' & He' & _). congruence.
Defined.

(** ** Scanning a run *)

Lemma first_hit (Q : nat → Prop) `{∀ n, Decision (Q n)} k j :
  k ≤ j → Q j → ∃ m, k ≤ m ≤ j ∧ Q m ∧ ∀ m', k ≤ m' < m → ¬ Q m'.
Proof.
  intros Hkj. replace j with (k + (j - k)) by lia. generalize (j - k) as d. clear Hkj j.
  intros d. revert k. induction d as [|d IH]; intros k HQ.
  - exists k. split_and!; [lia|lia|by rewrite Nat.add_0_r in HQ|lia].
  - destruct (decide (Q k)) as [Hk|Hk].
    + exists k. split_and!; [lia|lia|done|lia].
    + destruct (IH (S k)) as (m & Hm & Hq & Hf); [by replace (S k + d) with (k + S d) by lia|].
      exists m. split_and!; [lia|lia|done|]. intros m' Hm'.
      destruct (decide (m' = k)) as [->|Hne]; [done|]. apply Hf. lia.
Qed.

(** ** Measures

    A well-founded order is irreflexive. *)

Lemma wf_irrefl {A : Type} (R : A → A → Prop) : well_founded R → ∀ x, ¬ R x x.
Proof. intros H x. induction (H x) as [x _ IH]. intros Hx. exact (IH x Hx Hx). Qed.

(** The proof reads the dependency of a pending thread on another one
    only through a relation [wt k t s] at each position k: t is pending,
    s is a thread, the chain of dependencies from t reaches an enabled
    thread, and the four clauses below hold of it. The lock-free judgment
    takes the thread holding the dual end in the soup's ownership
    (soup/LFAdequacy.v), because a term may name an end in code it never
    runs. *)
Section criterion.
  Context (p : proc) (r : nat → config) (l : nat → option event).
  Context (Hr0 : erase (r 0) = p) (Hmax : maximal r l) (Hfair : wfair r l).
  Context (wt : nat → nat → nat → Prop).
  Context (Hwt_pend : ∀ k t s, wt k t s → pend (r k) t).
  Context (Hwt_holder : ∀ k t s, wt k t s → ∃ es, (r k).2 !! s = Some es).
  Context (HLP : ∀ k t, pend (r k) t → ∃ s, rtc (wt k) t s ∧ tenabled (r k) s).
  Context (Hnd : no_free_divergence p) (Hlr : links_restricted p).
  Context (M : Type) (Rm : M → M → Prop) (fu : nat → nat → M).
  Context (HRm : well_founded Rm) `{HRm_dec : ∀ x y, Decision (Rm x y)}.
  Context (Huniq : ∀ k t s s', npend (r k) t → wt k t s → wt k t s' → s = s').
  Context (Hpers : ∀ k t, npend (r k) t → tenabled (r k) t → t ∉ lparts (l k) → tenabled (r (S k)) t).
  Context (Hfuel : ∀ k t, npend (r k) t → t ∉ lparts (l k) →
       Rm (fu (S k) t) (fu k t) ∨
       (fu (S k) t = fu k t ∧ (∀ s, wt k t s → s ∉ lparts (l k) → wt (S k) t s) ∧
        ∀ s, wt k t s → s ∈ lparts (l k) → free_at (r k) s ∧
          ∀ s', wt (S k) t s' → s' = s ∨
            ∃ es es', (r k).2 !! s = Some es ∧ (r (S k)).2 !! s' = Some es' ∧ tRs (cerase es') (cerase es))).
  Context (E : Type) (R : E → E → Prop) (we : nat → nat → E) (HR : well_founded R).
  Context (Hstab : ∀ k t, npend (r k) t → t ∉ lparts (l k) → we (S k) t = we k t ∨ R (we (S k) t) (we k t)).
  Context (Hrank : ∀ k t s, npend (r k) t → wt k t s → npend (r k) s →
       tenabled (r k) t ∨ R (we k s) (we k t)).

  Lemma reach k : pred_star p (erase (r k)).
  Proof. rewrite <-Hr0. by apply (run_reach r l Hmax). Qed.

  (** A property that persists while t does not take part, and that
      keeps t enabled, makes t take part. *)
  Lemma fair_persist t k (P : nat → Prop) :
    P k → (∀ m, k ≤ m → P m → t ∉ lparts (l m) → P (S m)) → (∀ m, P m → tenabled (r m) t) →
    ∃ j, k ≤ j ∧ t ∈ lparts (l j).
  Proof.
    intros Hk Hstep Hen. destruct (Hfair t k) as (j & Hkj & [Hj|Hj]); [eauto|].
    assert (∀ m, k ≤ m → m ≤ j → (∃ j', k ≤ j' ∧ t ∈ lparts (l j')) ∨ P m) as Hscan.
    { intros m Hkm Hmj. induction Hkm as [|m Hkm IH]; [by right|].
      destruct IH as [?|HP]; [lia|by left|].
      destruct (decide (t ∈ lparts (l m))) as [Ht|Ht]; [left; exists m; split; [lia|done]|].
      right. by apply Hstep. }
    destruct (Hscan j Hkj (Nat.le_refl _)) as [?|HP]; [done|]. by destruct (Hj (Hen _ HP)).
  Qed.

  Lemma run_npend k t : t ∉ lparts (l k) → npend (r k) t → npend (r (S k)) t.
  Proof.
    intros Ht [Hp Hna]. split; [by apply (run_pend r l Hmax)|].
    intros (e' & a' & He' & Ha' & Had). apply Hna.
    destruct Hp as (e & a & He & Ha & _).
    destruct (run_other r l Hmax k t e Ht He) as [g Hg]. rewrite Hg in He'.
    injection He' as <-. rewrite act_emap, Ha in Ha'. injection Ha' as <-.
    exists e, a. split_and!; [done|done|]. by apply (amap_admin g).
  Qed.

  Lemma enabled_fires k t : npend (r k) t → tenabled (r k) t → ∃ j, k ≤ j ∧ t ∈ lparts (l j).
  Proof.
    intros Hp He. apply (fair_persist t k (λ m, npend (r m) t ∧ tenabled (r m) t)).
    - done.
    - intros m _ [Hpm Hem] Ht. split; [by apply run_npend|by apply Hpers].
    - by intros m [_ ?].
  Qed.

  (** An administrative redex fires by weak fairness. *)
  Lemma admin_fires k s : admin_at (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j).
  Proof.
    intros Had. apply (fair_persist s k (λ m, admin_at (r m) s)).
    - done.
    - intros m _ Hm Hsm. by apply (run_admin r l Hmax).
    - intros m (es' & a' & Hes' & Ha' & Had').
      apply (admin_enabled (r m) s es' a' Hes' Ha' Had'). intros c d ->.
      apply (Hlr (erase (r m)) (soup (delete s (r m).2)) es' c d (reach m)); [|done].
      simpl. by apply soup_delete.
  Qed.

  (** Step A. The holder of a waiting thread takes part later, unless
      the waiting thread does. *)
  Lemma holder_moves e
      (IHr : ∀ e', R e' e → ∀ k s, we k s = e' → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j))
      k t s :
    we k t = e → npend (r k) t → wt k t s →
    (∃ j, k ≤ j ∧ t ∈ lparts (l j)) ∨ (∃ j, k ≤ j ∧ s ∈ lparts (l j)).
  Proof.
    intros Hwe Hp Hw.
    destruct (HLP k t (proj1 Hp)) as (u & Hch & Hen).
    destruct Hch as [|t s1 u Hw1 Hch]; [left; by apply enabled_fires|].
    rewrite <-(Huniq k t s s1 Hp Hw Hw1) in Hch.
    assert (tenabled (r k) s ∨ pend (r k) s) as Hs.
    { destruct Hch as [|s s2 u Hw2 _]; [by left|right; by eapply Hwt_pend]. }
    pose proof Hw as Hw0.
    destruct (Hwt_holder k t s Hw) as [es Hes].
    destruct (act es) as [a|] eqn:Ha.
    - destruct (is_admin_dec a) as [Had|Hna].
      + right. apply admin_fires. by exists es, a.
      + assert (npend (r k) s) as Hps.
        { split.
          - exists es, a. split_and!; [done|done|]. destruct a; simpl in Hna; try done;
              unfold is_sess; simpl; by eexists.
          - intros (es' & a' & Hes' & Ha' & Had'). rewrite Hes in Hes'. injection Hes' as <-.
            rewrite Ha in Ha'. injection Ha' as <-. done. }
        destruct (Hrank k t s Hp Hw0 Hps) as [Hent|HR'].
        * left. by apply enabled_fires.
        * right. apply (IHr (we k s)); [by rewrite <-Hwe|done|done].
    - exfalso. destruct Hs as [Hen'|(es' & a' & Hes' & Ha' & _)].
      + destruct (tenabled_act _ _ _ Hen' Hes) as [a' Ha']. congruence.
      + congruence.
  Qed.

  (** The core: well-founded induction on the measure and induction on
      the admin measure of the holder, for a fixed rank. A drop of the
      rank while t waits is covered by the induction on the rank. *)
  Lemma core e
      (IHr : ∀ e', R e' e → ∀ k s, we k s = e' → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j)) :
    ∀ n k t, fu k t = n → we k t = e → npend (r k) t → ∃ j, k ≤ j ∧ t ∈ lparts (l j).
  Proof.
    intros n. induction n as [n IHn] using (well_founded_ind HRm). intros k0 t Hfu0 Hwe0 Hp0.
    (* the rank stays while t waits, or t takes part later *)
    assert (∀ m, k0 ≤ m → npend (r m) t → we m t = e → t ∉ lparts (l m) →
              (∃ j, k0 ≤ j ∧ t ∈ lparts (l j)) ∨ we (S m) t = e) as Hkeep.
    { intros m Hm Hpm Hwm Ht. destruct (Hstab m t Hpm Ht) as [Ew|HR']; [right; congruence|left].
      rewrite Hwm in HR'. destruct (IHr _ HR' (S m) t eq_refl (run_npend m t Ht Hpm)) as (j & Hj & Htj).
      exists j. split; [lia|done]. }
    (* a drop of the measure at any later position closes the goal *)
    assert (∀ m, k0 ≤ m → npend (r m) t → we m t = e → t ∉ lparts (l m) → Rm (fu (S m) t) n →
              ∃ j, k0 ≤ j ∧ t ∈ lparts (l j)) as Hdrop.
    { intros m Hm Hpm Hwm Ht Hlt.
      destruct (Hkeep m Hm Hpm Hwm Ht) as [?|Hwn]; [done|].
      destruct (IHn (fu (S m) t) Hlt (S m) t eq_refl) as (j & Hj & Htj).
      - done.
      - by apply run_npend.
      - exists j. split; [lia|done]. }
    destruct (HLP k0 t (proj1 Hp0)) as (u & Hch & Hen).
    destruct Hch as [|t s u Hw _]; [by apply enabled_fires|].
    destruct (Hwt_holder _ _ _ Hw) as [es Hes].
    pose proof (thread_acc_s p (r k0) s es Hlr Hnd (reach k0) Hes) as Hacc.
    remember (cerase es) as x eqn:Hx.
    assert (∀ k s, k0 ≤ k → fu k t = n → we k t = e → npend (r k) t → wt k t s →
              ∀ es, (r k).2 !! s = Some es → cerase es = x → ∃ j, k0 ≤ j ∧ t ∈ lparts (l j))
      as Hinner; [|by apply (Hinner k0 s (Nat.le_refl _) Hfu0 Hwe0 Hp0 Hw es Hes)].
    clear Hes Hx es Hw Hen u s. revert x Hacc.
    induction 1 as [x _ IHx]. intros k s Hk Hfu Hwe Hp Hw es Hes Hx.
    destruct (holder_moves e IHr k t s Hwe Hp Hw) as [(j & Hj & Htj)|(j1 & Hj1 & Hsj1)].
    { exists j. split; [lia|done]. }
    set (Q := λ m, t ∈ lparts (l m) ∨ Rm (fu (S m) t) (fu m t) ∨ s ∈ lparts (l m)).
    assert (∀ m, Decision (Q m)) by (intros m; unfold Q; apply _).
    destruct (first_hit Q k j1 Hj1 (or_intror (or_intror Hsj1))) as (m & Hm & HQm & Hfirst).
    (* the invariant up to m, unless t takes part on the way *)
    assert (∀ m', k ≤ m' → m' ≤ m → (∃ j, k0 ≤ j ∧ t ∈ lparts (l j)) ∨
       (npend (r m') t ∧ we m' t = e ∧ fu m' t = n ∧ wt m' t s ∧
        ∃ es', (r m').2 !! s = Some es' ∧ cerase es' = x)) as Hinv.
    { intros m' Hkm' Hm'm. induction Hkm' as [|m' Hkm' IH].
      - right. split_and!; [done|done|done|done|]. by exists es.
      - destruct IH as [?|(Hpm & Hwm & Hfm & Hwsm & es' & Hes' & Hx')]; [lia|by left|].
        assert (¬ Q m') as HnQ by (apply Hfirst; lia).
        assert (t ∉ lparts (l m')) as Htm by (intros ?; apply HnQ; by left).
        assert (s ∉ lparts (l m')) as Hsm by (intros ?; apply HnQ; by right; right).
        destruct (Hfuel m' t Hpm Htm) as [Hlt|(Hfeq & Hwiff & _)];
          [destruct HnQ; by right; left|].
        destruct (Hkeep m' ltac:(lia) Hpm Hwm Htm) as [?|Hwn]; [by left|right].
        split_and!.
        + by apply run_npend.
        + done.
        + congruence.
        + by apply Hwiff.
        + destruct (run_other r l Hmax m' s es' Hsm Hes') as [g Hg].
          exists (emap g es'). split; [done|]. by rewrite cerase_emap. }
    destruct (Hinv m ltac:(lia) (Nat.le_refl _)) as [?|(Hpm & Hwm & Hfm & Hwsm & es' & Hes' & Hx')]; [done|].
    destruct (decide (t ∈ lparts (l m))) as [Htm|Htm]; [exists m; split; [lia|done]|].
    destruct (Hfuel m t Hpm Htm) as [Hlt|(Hfeq & Hwiff & Hadm)].
    { apply (Hdrop m); [lia|done|done|done|by rewrite <-Hfm]. }
    destruct HQm as [?|[Hlt|Hsm]]; [done|rewrite Hfeq in Hlt; by destruct (wf_irrefl Rm HRm _ Hlt)|].
    destruct (Hadm s Hwsm Hsm) as [(es'' & a & Hes'' & Ha & Had) Hnext].
    rewrite Hes' in Hes''. injection Hes'' as <-.
    assert (fu (S m) t = n) as Hfn by congruence.
    destruct (Hkeep m ltac:(lia) Hpm Hwm Htm) as [?|Hwn]; [done|].
    assert (npend (r (S m)) t) as Hpn by (by apply run_npend).
    (* the holder after the step: the same thread, or a child it spawned *)
    destruct (HLP (S m) t (proj1 Hpn)) as (u & Hch & Hen).
    destruct Hch as [|t s1 u Hw1 _].
    { destruct (enabled_fires (S m) _ Hpn Hen) as (j & Hj & Htj). exists j. split; [lia|done]. }
    destruct (Hnext s1 Hw1) as [->|(es1 & es2 & Hes1 & Hes2 & HtRs)].
    - destruct (run_free_step r l Hmax m s es' a Hsm Hes' Ha Had) as (α & e2 & g & Hα & Hst2 & He2).
      assert (tRs (cerase (emap g e2)) x) as HtR
        by (left; rewrite cerase_emap, <-Hx'; exact (tR_step false _ α _ Hα Hst2)).
      exact (IHx (cerase (emap g e2)) HtR (S m) s ltac:(lia) Hfn Hwn Hpn Hw1 (emap g e2) He2 eq_refl).
    - rewrite Hes' in Hes1. injection Hes1 as <-. rewrite Hx' in HtRs.
      exact (IHx (cerase es2) HtRs (S m) s1 ltac:(lia) Hfn Hwn Hpn Hw1 es2 Hes2 eq_refl).
  Qed.

  Theorem lf_run_criterion : lf_run r l.
  Proof.
    intros i t Hp.
    destruct (decide (admin_at (r i) t)) as [Had|Hna].
    { by apply admin_fires. }
    assert (npend (r i) t) as Hnp by done. clear Hp Hna.
    cut (∀ e k s, we k s = e → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j)); [eauto|].
    intros e. induction (HR e) as [e _ IHr]. intros k s Hwe Hps.
    exact (core e IHr (fu k s) k s eq_refl Hwe Hps).
  Qed.
End criterion.

