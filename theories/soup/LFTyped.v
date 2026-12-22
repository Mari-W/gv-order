(** * The lock-free judgment Σ ⊩^η _ W p : T and its soundness (stage S9,
      proposal §2.12, A.3)

      lf_fundamental   : Σ ⊩^η _ W erase q : T → lf_sems η W Σ q T
      lf_soundness     : ∅ ⊩^η _ W p : T → lock_free p
      lf_soundness_run : with excluded middle and dependent choice, also
                       a maximal weakly fair run starts from p
      lf_soundness_padovani : with the same hypotheses, every pending
                       thread of a reachable configuration can take part
                       in a later step

    Σ ⊩^η _ W p : T is process typing [ptyped] at the lock-free mode
    [Some tt] with the interface annotations η. Each end carries its own
    tickets and bound, and P-Connect types the cut at exactly dual types
    ([senv_dual]) with annotations that make a pair ([tpair]). The proof
    reads a component at the world of its derivation, its thread in the
    one relation at mode [Some (Some tt)] through [lf_thread]
    (relation/MFund.v), inside [lf_p_term].
    The soup reads ranked worlds. *)

From GV Require Import soup.LFAdequacy lockfree.FairRun.
From GV Require Export soup.LFCompose static.FundamentalProc.

Notation "Σ ⊩^ η '_' W p : T" := (ptyped (Some tt) η W Σ p T)
  (at level 74, η at level 0, W at level 0, p at level 60, T at level 60,
   format "Σ  ⊩^ η  '_'  W  p  :  T").

(** ** The fundamental theorem and lock freedom

    Every naming q of the threads of a process typed at W is in the
    relation at every ranked world that models W ([lf_fundamental]). One
    induction on the derivation. P-Term holds by [lf_p_term] at the name
    of the thread, P-Connect by [lf_p_connect] at the join, the names of
    q split along the two components ([soup_split]). *)
Lemma lf_fundamental_names (EM : excluded_middle) η W Σ p T :
  Σ ⊩^η _ W p : T → ∀ q, erase q = p → lf_sems η W Σ q T.
Proof.
  induction 1 as [W' Σ' ΘB C0 t T' c Hp HB HΣ Hpf _ Hd Htk Ht _
                 |W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' Hty1 IH1 Hty2 IH2 H12 H1C H2C HC HC1 HC2 Hts _];
    intros [C M] Hq; unfold erase in Hq; simpl in Hq; injection Hq as -> HM.
  - destruct (soup_one_inv M t HM) as [i ->].
    eapply (lf_p_term EM W'); [done|exact Hpf|done|done|exact Htk| |exact Ht].
    intros ch Hch. destruct (Hd ch Hch) as (S & x & m & m' & Hp1 & Hf1 & Hf2 & _ & H1 & H2).
    exists S, x, m, m'. exact (conj (conj Hp1 (conj Hf1 Hf2)) (conj H1 H2)).
  - destruct (soup_split M E1 E2 HM) as (M1 & M2 & -> & Hd & HM1 & HM2).
    exact (lf_p_connect η W1 W2 Σ1 Σ2 ΣC C1 C2 M1 M2 T'
             (IH1 (C1, M1) ltac:(by unfold erase; simpl; rewrite HM1)) (IH2 (C2, M2) ltac:(by unfold erase; simpl; rewrite HM2))
             Hd Hts H12 H1C H2C HC HC1 HC2).
Qed.

Theorem lf_fundamental (EM : excluded_middle) η W Σ q T : Σ ⊩^η _ W erase q : T → lf_sems η W Σ q T.
Proof. intros Hty. exact (lf_fundamental_names EM η W Σ _ T Hty q eq_refl). Qed.

Theorem lf_soundness η W p T :
  excluded_middle → functional_choice → ptyped (Some tt) η W ∅ p T → lock_free p.
Proof.
  intros EM FC Hty. pose proof (ptyped_wf _ _ _ _ _ _ Hty) as HW.
  destruct (erase_surj p) as [q <-].
  exact (lf_sems_adequacy EM FC η W q T HW (lf_fundamental EM η W ∅ q T Hty)).
Qed.

(** The lock-free judgment with instance P-Term (experiment no-theta,
    2026-12-20): P-Term holds by [lf_p_term_i], from the term theorem at
    Θ = ∅ over the context of the variables. *)
Lemma lf_ifundamental_names (EM : excluded_middle) η W Σ p T :
  iptyped (Some tt) η W Σ p T → ∀ q, erase q = p → lf_sems η W Σ q T.
Proof.
  induction 1 as [W' Σ' ΘB C0 t T' c Hp HB HΣ Hpf _ Hd Htk Ht _
                 |W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' Hty1 IH1 Hty2 IH2 H12 H1C H2C HC HC1 HC2 Hts _];
    intros [C M] Hq; unfold erase in Hq; simpl in Hq; injection Hq as -> HM.
  - destruct (soup_one_inv M t HM) as [i ->].
    eapply (lf_p_term_i EM W'); [done|exact Hpf|done|done|exact Htk| |exact Ht].
    intros ch Hch. destruct (Hd ch Hch) as (S & x & m & m' & Hp1 & Hf1 & Hf2 & _ & H1 & H2).
    exists S, x, m, m'. exact (conj (conj Hp1 (conj Hf1 Hf2)) (conj H1 H2)).
  - destruct (soup_split M E1 E2 HM) as (M1 & M2 & -> & Hd & HM1 & HM2).
    exact (lf_p_connect η W1 W2 Σ1 Σ2 ΣC C1 C2 M1 M2 T'
             (IH1 (C1, M1) ltac:(by unfold erase; simpl; rewrite HM1)) (IH2 (C2, M2) ltac:(by unfold erase; simpl; rewrite HM2))
             Hd Hts H12 H1C H2C HC HC1 HC2).
Qed.

Theorem lf_isoundness η W p T :
  excluded_middle → functional_choice → iptyped (Some tt) η W ∅ p T → lock_free p.
Proof.
  intros EM FC Hty. pose proof (iptyped_wf _ _ _ _ _ _ Hty) as HW.
  destruct (erase_surj p) as [q <-].
  exact (lf_sems_adequacy EM FC η W q T HW (lf_ifundamental_names EM η W ∅ _ T Hty q eq_refl)).
Qed.

(** ** Soundness with a run, and Padovani-style lock freedom

    [lock_free p] quantifies over every maximal weakly fair run. With
    excluded middle and dependent choice as hypotheses such a run exists
    ([fair_run_exists_proc]), so the statement is not vacuous, and the
    reachability form of Padovani 2014, Def. II.1 follows per thread
    ([lock_free_padovani]). *)

Corollary lf_soundness_run η W p T :
  excluded_middle → dependent_choice → functional_choice → ∅ ⊩^η _ W p : T →
  lock_free p ∧ ∃ r l, erase (r 0) = p ∧ maximal r l ∧ wfair r l.
Proof.
  intros EM DC FC Hty. split; [exact (lf_soundness η W p T EM FC Hty)|].
  exact (fair_run_exists_proc EM DC p).
Qed.

Corollary lf_soundness_padovani η W p T :
  excluded_middle → dependent_choice → functional_choice → ∅ ⊩^η _ W p : T →
  lf_padovani p.
Proof.
  intros EM DC FC Hty. exact (lock_free_padovani EM DC p (lf_soundness η W p T EM FC Hty)).
Qed.
