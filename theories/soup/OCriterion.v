(** * The lock-freedom criterion along an open run (P_LF v2, stage 3, item 4)

    The criterion of lockfree/Criterion.v for a run that may offer to an
    environment. A predicate [I k t] says that thread t waits on internal
    ends only at k. (L1)'s hypothesis gives it ([Hint]): a thread that
    never takes part again waits only on internal ends from some
    position on. Every clause of the closed criterion is asked only
    where t waits on internal ends, and the administrative measure of a
    holder is an accessibility hypothesis ([Hacc]) instead of the absence
    of free divergence.

    Proof. For a pending thread t of rank e, by well-founded induction on
    e: if t never takes part from k, [Hint] gives a position from which t
    waits on internal ends, and from there the measure of the dual end
    and the administrative measure of its holder descend forever, as in
    the closed proof. *)

From stdpp Require Import relations.
From GV Require Export soup.OLocal.
From GV Require Import lockfree.Criterion.

Section ocrit.
  Context (EM : FairRun.excluded_middle).
  Context (r : nat → config) (l : nat → option event).
  Context (Hother : ∀ k t e, t ∉ lparts (l k) → (r k).2 !! t = Some e → ∃ g, (r (S k)).2 !! t = Some (emap g e)).
  Context (Hfree : ∀ k s es a, s ∈ lparts (l k) → (r k).2 !! s = Some es → act es = Some a → is_free a →
    ∃ α e2 g, free_lbl α ∧ tstep es α e2 ∧ (r (S k)).2 !! s = Some (emap g e2)).
  Context (Hfair : ∀ t i, ∃ j, i ≤ j ∧ (t ∈ lparts (l j) ∨ ¬ tenabled (r j) t)).
  Context (I : nat → nat → Prop).
  Context (Hint : ∀ k t, (pend (r k) t ∨ admin_at (r k) t) → (∀ j, k ≤ j → t ∉ lparts (l j)) →
    ∃ j1, k ≤ j1 ∧ ∀ j, j1 ≤ j → I j t).
  Context (Hadm : ∀ k t, admin_at (r k) t → I k t → tenabled (r k) t).
  Context (wt : nat → nat → nat → Prop).
  Context (Hhas : ∀ k t, npend (r k) t → I k t → ∃ s, wt k t s).
  Context (Hhact : ∀ k t s, npend (r k) t → I k t → wt k t s → ∃ es a, (r k).2 !! s = Some es ∧ act es = Some a).
  Context (Hpers : ∀ k t, npend (r k) t → I k t → I (S k) t → tenabled (r k) t → t ∉ lparts (l k) →
    tenabled (r (S k)) t).
  Context (M : Type) (Rm : M → M → Prop) (fu : nat → nat → M) (HRm : well_founded Rm) `{HRm_dec : ∀ x y, Decision (Rm x y)}.
  Context (Hfuel : ∀ k t, npend (r k) t → I k t → I (S k) t → t ∉ lparts (l k) →
    Rm (fu (S k) t) (fu k t) ∨
    (fu (S k) t = fu k t ∧ (∀ s, wt k t s → s ∉ lparts (l k) → wt (S k) t s) ∧
     ∀ s, wt k t s → s ∈ lparts (l k) → free_at (r k) s ∧
       ∀ s', wt (S k) t s' → s' = s ∨
         ∃ es es', (r k).2 !! s = Some es ∧ (r (S k)).2 !! s' = Some es' ∧ tRs (cerase es') (cerase es))).
  Context (E : Type) (R : E → E → Prop) (we : nat → nat → E) (HR : well_founded R).
  Context (Hstab : ∀ k t, npend (r k) t → t ∉ lparts (l k) → we (S k) t = we k t).
  Context (Hrank : ∀ k t s, npend (r k) t → I k t → wt k t s → npend (r k) s →
    tenabled (r k) t ∨ R (we k s) (we k t)).
  Context (Hacc : ∀ k s es, (r k).2 !! s = Some es → Acc tRs (cerase es)).

  Lemma o_fair_persist t k (P : nat → Prop) :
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

  Lemma o_pend k t : t ∉ lparts (l k) → pend (r k) t → pend (r (S k)) t.
  Proof.
    intros Ht (e & a & He & Ha & Hs). destruct (Hother k t e Ht He) as [g Hg].
    exists (emap g e), (amap g a). rewrite act_emap, Ha. split_and!; [done|done|]. by apply amap_sess.
  Qed.

  Lemma o_admin k t : t ∉ lparts (l k) → admin_at (r k) t → admin_at (r (S k)) t.
  Proof.
    intros Ht (e & a & He & Ha & Hs). destruct (Hother k t e Ht He) as [g Hg].
    exists (emap g e), (amap g a). rewrite act_emap, Ha. split_and!; [done|done|]. by apply amap_admin.
  Qed.

  Lemma o_npend k t : t ∉ lparts (l k) → npend (r k) t → npend (r (S k)) t.
  Proof.
    intros Ht [Hp Hna]. split; [by apply o_pend|].
    intros (e' & a' & He' & Ha' & Had). apply Hna.
    destruct Hp as (e & a & He & Ha & _).
    destruct (Hother k t e Ht He) as [g Hg]. rewrite Hg in He'.
    injection He' as <-. rewrite act_emap, Ha in Ha'. injection Ha' as <-.
    exists e, a. split_and!; [done|done|]. by apply (amap_admin g).
  Qed.

  (** An administrative redex fires: if its thread never took part
      again, it would wait on internal ends only, where it is enabled. *)
  Lemma o_admin_fires k s : admin_at (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j).
  Proof.
    intros Had. destruct (EM (∃ j, k ≤ j ∧ s ∈ lparts (l j))) as [H|Hn]; [done|].
    assert (∀ j, k ≤ j → s ∉ lparts (l j)) as Hnv by (intros j Hj Hs; apply Hn; eauto).
    destruct (Hint k s (or_intror Had) Hnv) as (j1 & Hj1 & HI).
    assert (∀ m, k ≤ m → admin_at (r m) s) as Hadm'.
    { intros m Hm. induction Hm as [|m Hm IH]; [done|]. apply o_admin; [apply Hnv; lia|done]. }
    destruct (o_fair_persist s j1 (λ m, j1 ≤ m)) as (j & Hj & Hsj).
    - done.
    - intros m Hm _ _. lia.
    - intros m Hm. apply Hadm; [apply Hadm'; lia|by apply HI].
    - exfalso. apply (Hnv j); [lia|done].
  Qed.

  Section never.
    Context (t : nat) (k0 : nat).
    Context (Hnv : ∀ j, k0 ≤ j → t ∉ lparts (l j)) (HI : ∀ j, k0 ≤ j → I j t).

    Lemma o_enabled_never k : k0 ≤ k → npend (r k) t → tenabled (r k) t → False.
    Proof.
      intros Hk Hp He.
      destruct (o_fair_persist t k (λ m, k ≤ m ∧ npend (r m) t ∧ tenabled (r m) t)) as (j & Hj & Htj).
      - done.
      - intros m _ (Hkm & Hpm & Hem) Ht. split_and!; [lia|by apply o_npend|].
        apply Hpers; [done|apply HI; lia|apply HI; lia|done|done].
      - by intros m (_ & _ & ?).
      - apply (Hnv j); [lia|done].
    Qed.

    (** The holder of the dual end takes part later. *)
    Lemma o_holder_moves e
        (IHr : ∀ e', R e' e → ∀ k s, we k s = e' → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j))
        k s : k0 ≤ k → we k t = e → npend (r k) t → wt k t s → ∃ j, k ≤ j ∧ s ∈ lparts (l j).
    Proof.
      intros Hk Hwe Hp Hw.
      destruct (Hhact k t s Hp (HI k Hk) Hw) as (es & a & Hes & Ha).
      destruct (Criterion.is_admin_dec a) as [Had|Hna].
      - apply o_admin_fires. by exists es, a.
      - assert (npend (r k) s) as Hps.
        { split.
          - exists es, a. split_and!; [done|done|]. destruct a; simpl in Hna; try done;
              unfold is_sess; simpl; by eexists.
          - intros (es' & a' & Hes' & Ha' & Had'). rewrite Hes in Hes'. injection Hes' as <-.
            rewrite Ha in Ha'. injection Ha' as <-. done. }
        destruct (Hrank k t s Hp (HI k Hk) Hw Hps) as [Hent|HR'].
        + exfalso. exact (o_enabled_never k Hk Hp Hent).
        + apply (IHr (we k s)); [by rewrite <-Hwe|done|done].
    Qed.

    (** The core: the measure and the administrative measure of the
        holder descend forever. *)
    (** The core for any goal G: the holder of the dual end takes part
        later or G holds, and the measure descends at every step of the
        holder. *)
    Lemma o_core_gen e (G : Prop)
        (Hmv : ∀ k s, k0 ≤ k → we k t = e → npend (r k) t → wt k t s → (∃ j, k ≤ j ∧ s ∈ lparts (l j)) ∨ G) :
      ∀ n k, k0 ≤ k → fu k t = n → we k t = e → npend (r k) t → G.
    Proof.
      intros n. induction n as [n IHn] using (well_founded_ind HRm). intros k1 Hk1 Hfu0 Hwe0 Hp0.
      destruct (Hhas k1 t Hp0 (HI k1 Hk1)) as [s Hw].
      destruct (Hhact k1 t s Hp0 (HI k1 Hk1) Hw) as (es & a0 & Hes & _).
      pose proof (Hacc k1 s es Hes) as Hacc0.
      remember (cerase es) as x eqn:Hx.
      assert (∀ k s, k1 ≤ k → fu k t = n → we k t = e → npend (r k) t → wt k t s →
                ∀ es, (r k).2 !! s = Some es → cerase es = x → G)
        as Hinner; [|by apply (Hinner k1 s (Nat.le_refl _) Hfu0 Hwe0 Hp0 Hw es Hes)].
      clear Hes Hx es Hw s a0. revert x Hacc0.
      induction 1 as [x _ IHx]. intros k s Hk Hfu Hwe Hp Hw es Hes Hx.
      destruct (Hmv k s ltac:(lia) Hwe Hp Hw) as [(j1 & Hj1 & Hsj1)|HG]; [|exact HG].
      set (Q := λ m, Rm (fu (S m) t) (fu m t) ∨ s ∈ lparts (l m)).
      assert (∀ m, Decision (Q m)) by (intros m; unfold Q; apply _).
      destruct (first_hit Q k j1 Hj1 (or_intror Hsj1)) as (m & Hm & HQm & Hfirst).
      assert (∀ m', k ≤ m' → m' ≤ m →
         npend (r m') t ∧ we m' t = e ∧ fu m' t = n ∧ wt m' t s ∧
         ∃ es', (r m').2 !! s = Some es' ∧ cerase es' = x) as Hinv.
      { intros m' Hkm' Hm'm. induction Hkm' as [|m' Hkm' IH].
        - split_and!; [done|done|done|done|]. by exists es.
        - destruct IH as (Hpm & Hwm & Hfm & Hwsm & es' & Hes' & Hx'); [lia|].
          assert (¬ Q m') as HnQ by (apply Hfirst; lia).
          assert (t ∉ lparts (l m')) as Htm by (apply Hnv; lia).
          assert (s ∉ lparts (l m')) as Hsm by (intros ?; apply HnQ; by right).
          destruct (Hfuel m' t Hpm (HI m' ltac:(lia)) (HI (S m') ltac:(lia)) Htm) as [Hlt|(Hfeq & Hwiff & _)];
            [destruct HnQ; by left|].
          split_and!.
          + by apply o_npend.
          + by rewrite Hstab.
          + congruence.
          + by apply Hwiff.
          + destruct (Hother m' s es' Hsm Hes') as [g Hg].
            exists (emap g es'). split; [done|]. by rewrite cerase_emap. }
      destruct (Hinv m ltac:(lia) (Nat.le_refl _)) as (Hpm & Hwm & Hfm & Hwsm & es' & Hes' & Hx').
      assert (t ∉ lparts (l m)) as Htm by (apply Hnv; lia).
      destruct (Hfuel m t Hpm (HI m ltac:(lia)) (HI (S m) ltac:(lia)) Htm) as [Hlt|(Hfeq & Hwiff & Hadm')].
      { apply (IHn (fu (S m) t) ltac:(by rewrite <-Hfm) (S m)); [lia|done|by rewrite Hstab|by apply o_npend]. }
      destruct HQm as [Hlt|Hsm]; [rewrite Hfeq in Hlt; by destruct (wf_irrefl Rm HRm _ Hlt)|].
      destruct (Hadm' s Hwsm Hsm) as [(es'' & a & Hes'' & Ha & Hfr) Hnext].
      rewrite Hes' in Hes''. injection Hes'' as <-.
      assert (fu (S m) t = n) as Hfn by congruence.
      assert (we (S m) t = e) as Hwn by (by rewrite Hstab).
      assert (npend (r (S m)) t) as Hpn by (by apply o_npend).
      destruct (Hhas (S m) t Hpn (HI (S m) ltac:(lia))) as [s1 Hw1].
      destruct (Hnext s1 Hw1) as [->|(es1 & es2 & Hes1 & Hes2 & HtRs)].
      - destruct (Hfree m s es' a Hsm Hes' Ha Hfr) as (α & e2 & g & Hα & Hst2 & He2).
        assert (tRs (cerase (emap g e2)) x) as HtR
          by (left; rewrite cerase_emap, <-Hx'; exact (tR_step false _ α _ Hα Hst2)).
        exact (IHx (cerase (emap g e2)) HtR (S m) s ltac:(lia) Hfn Hwn Hpn Hw1 (emap g e2) He2 eq_refl).
      - rewrite Hes' in Hes1. injection Hes1 as <-. rewrite Hx' in HtRs.
        exact (IHx (cerase es2) HtRs (S m) s1 ltac:(lia) Hfn Hwn Hpn Hw1 es2 Hes2 eq_refl).
    Qed.

    Lemma o_core e
        (IHr : ∀ e', R e' e → ∀ k s, we k s = e' → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j)) :
      ∀ n k, k0 ≤ k → fu k t = n → we k t = e → npend (r k) t → False.
    Proof.
      apply (o_core_gen e False). intros k s Hk Hwe Hp Hw. left. exact (o_holder_moves e IHr k s Hk Hwe Hp Hw).
    Qed.
  End never.

  Theorem o_criterion : ∀ i t, pend (r i) t → ∃ j, i ≤ j ∧ t ∈ lparts (l j).
  Proof.
    intros i t Hp.
    destruct (decide (admin_at (r i) t)) as [Had|Hna]; [by apply o_admin_fires|].
    assert (npend (r i) t) as Hnp by done. clear Hp Hna.
    cut (∀ e k s, we k s = e → npend (r k) s → ∃ j, k ≤ j ∧ s ∈ lparts (l j)); [eauto|].
    intros e. induction (HR e) as [e _ IHr]. intros k s Hwe Hps.
    destruct (EM (∃ j, k ≤ j ∧ s ∈ lparts (l j))) as [H|Hn]; [done|exfalso].
    assert (∀ j, k ≤ j → s ∉ lparts (l j)) as Hnv by (intros j Hj Hs; apply Hn; eauto).
    destruct (Hint k s (or_introl (proj1 Hps)) Hnv) as (j1 & Hj1 & HI).
    assert (∀ m, k ≤ m → npend (r m) s ∧ we m s = e) as Hst.
    { intros m Hm. induction Hm as [|m Hm [IH1 IH2]]; [done|].
      split; [apply o_npend; [apply Hnv; lia|done]|]. rewrite Hstab; [done|done|apply Hnv; lia]. }
    destruct (Hst j1 Hj1) as [Hp1 Hw1].
    exact (o_core s j1 (λ j Hj, Hnv j ltac:(lia)) HI e IHr (fu j1 s) j1 (Nat.le_refl _) eq_refl Hw1 Hp1).
  Qed.
End ocrit.
