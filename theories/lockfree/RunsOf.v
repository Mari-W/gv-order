(** * The run clauses from an invariant (P_LF v2, stage 3)

    [Runs] asks a causal, total and valid policy. A component that keeps
    an invariant J along its open runs gets one: the policy offers every
    choice that keeps P and, where J holds, keeps J ([gpol]). Where J
    fails, a choice that keeps P exists by the existential property of the
    level ([pm_tau_all], [pm_send_all], EM and FC). Then every run that follows
    the policy keeps J at every position, and the run clauses are a
    property of the runs that keep J:

      runs_of_inv : J causal, J at the start, J along τ steps and sends
                    (with a choice that keeps P), along the other offers and
                    stutters, (L1) (L2) for the fair runs that keep J
                    ⟹ Runs κ N T R Ψ0 p *)

From GV Require Import relation.ExProp lockfree.OpenPolicy.

(** ** The policy of an invariant *)

Definition oset (ρ : orun) (j : nat) (w : world) (Ψ' : menv) : orun :=
  ORun (or_q ρ) (or_l ρ) (λ i, if decide (i = j) then Ψ' else or_Ψ ρ i)
    (λ i, if decide (i = j) then w else or_W ρ i) (or_X ρ).

(** J at position k reads the configurations, views and worlds up to k and
    the events and payload environments before k. *)
Definition jcausal (J : nat → orun → Prop) : Prop :=
  ∀ k ρ ρ', (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) → J k ρ → J k ρ'.

(** F2 reads the prefix up to k. *)
Lemma quiet_causal ρ ρ' j k e f : (∀ m, m ≤ k → or_q ρ m = or_q ρ' m) → (∀ m, m < k → or_l ρ m = or_l ρ' m) →
  (∀ m, m < k → or_Ψ ρ m = or_Ψ ρ' m ∧ or_X ρ m = or_X ρ' m) → quiet ρ j k e f → quiet ρ' j k e f.
Proof.
  intros Hq Hl HΨX (Hjk & ((i1 & o1 & w1 & Hj) & HC & Hc) & Hres & Hsub).
  destruct (HΨX j Hjk) as [EΨ EX]. split; [done|]. unfold qstart. split_and!.
  - exists i1, o1, w1. rewrite <-Hl by lia. done.
  - rewrite <-Hq by lia. done.
  - rewrite <-EX, <-EΨ, <-Hl by lia. done.
  - intros m H1 H2. rewrite <-Hq by lia. by apply Hres.
  - intros m H1 H2. rewrite <-Hl by lia. by apply Hsub.
Qed.

Lemma f2_causal ρ ρ' k Ψ' : oagree ρ ρ' k → f2 ρ k Ψ' → f2 ρ' k Ψ'.
Proof.
  intros (Hq & Hl & HΨ & _ & HX) Hf i o v e j f Hl' Hq'.
  rewrite <-HX by lia. apply (Hf i o v e j f); [by rewrite Hl|].
  apply (quiet_causal ρ'); [intros m Hm; symmetry; apply Hq; lia|intros m Hm; symmetry; apply Hl; lia| |done].
  intros m Hm. split; symmetry; [apply HΨ|apply HX]; lia.
Qed.

(** F2 says nothing at a position that is no send. *)
Lemma f2_nosend ρ k Ψ' : (∀ i o v, or_l ρ k ≠ Some (EvOffer i (SSend o v))) → f2 ρ k Ψ'.
Proof. intros H i o v e j f Hl. by destruct (H i o v). Qed.

Lemma f2_tau ρ k ev Ψ' : or_l ρ k = Some ev → ev_tau ev → f2 ρ k Ψ'.
Proof. intros Hl Hτ. apply f2_nosend. intros i o v E. rewrite Hl in E. injection E as ->. done. Qed.

(** The payload environment at k is not read below k. *)
Lemma jcausal_osx J ρ k X' : jcausal J → J k ρ → J k (osx ρ k X').
Proof.
  intros HJc. apply HJc; [intros j _; done|]. intros j Hj. simpl. split; [done|]. by rewrite decide_False by lia.
Qed.

Lemma jcausal_osx_inv J ρ k X' : jcausal J → J k (osx ρ k X') → J k ρ.
Proof.
  intros HJc. apply HJc; [intros j _; done|]. intros j Hj. simpl. split; [done|]. by rewrite decide_False by lia.
Qed.

Lemma ostep_true κ N A ρ k : ostep κ N A ρ k → ostep κ N (λ _ _ _ _, True) ρ k.
Proof.
  intros [(ev & w & H1 & H2 & H3 & _ & H5)|[(i & σ & q' & K & w & H1 & H2 & H3 & H4 & H5 & _)|H]].
  - left. by exists ev, w.
  - right. left. exists i, σ, q', K, w. split_and!; done.
  - by right; right.
Qed.

Section runs_of.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p : proc).
  Context (J : nat → orun → Prop) (HJc : jcausal J).
  Context (HJ0 : ∀ ρ, erase (or_q ρ 0) = p → or_Ψ ρ 0 = Ψ0 → or_W ρ 0 = R → J 0 ρ).
  Context (HJτ : ∀ k ρ ev, J k ρ → or_l ρ k = Some ev → itstep (or_q ρ k) ev (or_q ρ (S k)) →
    (or_q ρ (S k)).1 ## chans_of (mproj (or_Ψ ρ k)) →
    ∃ w Ψ', ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) Ψ' ∧ wext (or_W ρ k) w ∧
      (∀ n, Pm κ (Some N) n w Ψ' T (erase (or_q ρ (S k)))) ∧ J (S k) (oset ρ (S k) w Ψ')).
  (** At a send the invariant also gives the payload environment, with F2. *)
  Context (HJs : ∀ k ρ i o v, J k ρ → or_l ρ k = Some (EvOffer i (SSend o v)) →
    istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) →
    ∃ Ψ' X', ooffer_x κ N (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' (or_W ρ k) ∅ X' ∧
      (∀ n, Pm κ (Some N) n (or_W ρ k) Ψ' T (erase (or_q ρ (S k)))) ∧
      J (S k) (oset (osx ρ k X') (S k) (or_W ρ k) Ψ') ∧ f2 (osx ρ k X') k Ψ').
  Context (HJo : ∀ k ρ i σ q' K w, J k ρ → or_l ρ k = Some (EvOffer i σ) → istep (or_q ρ k) (EvOffer i σ) q' →
    or_q ρ (S k) = (q'.1 ∪ K, q'.2) →
    ooffer_x κ N (or_q ρ k).1 σ (or_Ψ ρ k) (or_W ρ k) (or_Ψ ρ (S k)) w K (or_X ρ k) →
    (∀ o v, σ ≠ SSend o v) → J (S k) (oset ρ (S k) w (or_Ψ ρ (S k)))).
  Context (HJst : ∀ k ρ, J k ρ → stuck (or_q ρ k) → or_q ρ (S k) = or_q ρ k → or_l ρ k = None →
    or_Ψ ρ (S k) = or_Ψ ρ k → J (S k) (oset ρ (S k) (or_W ρ k) (or_Ψ ρ (S k)))).
  (** Fix W: J survives the environment's growth of the world. *)
  Context (HJw : ∀ k ρ w, J (S k) (oset ρ (S k) w (or_Ψ ρ (S k))) → wext w (or_W ρ (S k)) → J (S k) ρ).
  Context (HJL : ∀ ρ, orun_of κ N (λ _ _ _ _, True) R Ψ0 p ρ → ofair ρ → (∀ k, J k ρ) → rl1 ρ ∧ rl2 ρ).

  Definition gstep (k : nat) (ρ : orun) (w : world) (Ψ' : menv) : Prop :=
    (∃ ev, or_l ρ k = Some ev ∧ itstep (or_q ρ k) ev (or_q ρ (S k)) ∧ ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) Ψ') ∨
    (∃ i o v, or_l ρ k = Some (EvOffer i (SSend o v)) ∧ istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) ∧
       ooffer_x κ N (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' w ∅ (or_X ρ k)).

  Definition gpol : policy := λ k ρ w Ψ',
    gstep k ρ w Ψ' ∧ wext (or_W ρ k) w ∧ (∀ n, Pm κ (Some N) n w Ψ' T (erase (or_q ρ (S k)))) ∧
    (J k ρ → J (S k) (oset ρ (S k) w Ψ')) ∧ (J k ρ → f2 ρ k Ψ').

  Lemma oset_same ρ j : J j (oset ρ j (or_W ρ j) (or_Ψ ρ j)) → J j ρ.
  Proof.
    apply HJc; [|done]. intros i _. simpl. split; [done|]. by destruct (decide (i = j)) as [->|].
  Qed.

  Lemma gpol_causal : pcausal gpol.
  Proof.
    intros k ρ ρ' w Ψ' Hagr (Hg & Hw & HP & HJ & Hf).
    pose proof Hagr as (Hq & Hl & HΨ & HW & HX).
    assert (∀ j, j ≤ k → or_q ρ' j = or_q ρ j ∧ or_Ψ ρ' j = or_Ψ ρ j ∧ or_W ρ' j = or_W ρ j) as Hag.
    { intros j Hj. split_and!; symmetry; [apply Hq; lia|by apply HΨ|by apply HW]. }
    assert (J k ρ' → J k ρ) as HJk.
    { apply (HJc k ρ'); [exact Hag|intros j Hj; split; symmetry; [apply Hl|apply HX]; lia]. }
    split_and!.
    - destruct Hg as [(ev & H1 & H2 & H3)|(i & o & v & H1 & H2 & H3)].
      + left. exists ev. rewrite <-(Hl k), <-(Hq k), <-(Hq (S k)), <-(HΨ k) by lia. done.
      + right. exists i, o, v. rewrite <-(Hl k), <-(Hq k), <-(Hq (S k)), <-(HΨ k), <-(HW k), <-(HX k) by lia. done.
    - by rewrite <-(HW k).
    - by rewrite <-(Hq (S k)).
    - intros HJ'. apply (HJc (S k) (oset ρ (S k) w Ψ')).
      + intros j Hj. simpl. split; [apply Hq; lia|].
        destruct (decide (j = S k)); [done|]. split; [apply HΨ; lia|apply HW; lia].
      + intros j Hj. simpl. split; [apply Hl|apply HX]; lia.
      + apply HJ, HJk, HJ'.
    - intros HJ'. apply (f2_causal ρ); [exact Hagr|]. apply Hf, HJk, HJ'.
  Qed.

  Lemma gpol_valid : pvalid κ N T gpol.
  Proof. intros k ρ w Ψ' _ (_ & Hw & HP & _) _. done. Qed.

  Lemma gpol_total : ptotal κ N T gpol.
  Proof.
    intros k ρ HP. split.
    - intros ev Hl Hst Hd. destruct (EM (J k ρ)) as [HJ|HJ].
      + destruct (HJτ k ρ ev HJ Hl Hst Hd) as (w & Ψ' & Hc & Hw & HP' & HJ'). exists w, Ψ'.
        split; [done|]. split_and!; [left; by exists ev|done|done|by intros _|intros _; apply (f2_tau _ _ ev _ Hl), Hst].
      + destruct (pm_tau_all κ N T EM FC _ _ _ ev _ HP Hst Hd) as (w & Ψ' & Hw & Hc & HP'). exists w, Ψ'.
        split; [done|]. split_and!; [left; by exists ev|done|done|done|done].
    - intros i o v Hl Hst. destruct (EM (J k ρ)) as [HJ|HJ].
      + destruct (HJs k ρ i o v HJ Hl Hst) as (Ψ' & X' & Ho & HP' & HJ' & Hf). exists Ψ', X'.
        split; [done|]. split_and!; [right; exists i, o, v; simpl; by rewrite decide_True|apply wext_refl|done|by intros _|by intros _].
      + destruct (pm_send_all κ N T EM FC _ _ _ i o v _ HP Hst) as (Ψ' & Ho & HP').
        destruct (ooffer_ooffer_x κ N _ _ _ _ _ _ _ Ho) as [X' HoX]. exists Ψ', X'.
        split; [done|]. split_and!; [right; exists i, o, v; simpl; by rewrite decide_True|apply wext_refl|done| |].
        * intros HJ'. by destruct HJ; apply (jcausal_osx_inv J ρ k X').
        * intros HJ'. by destruct HJ; apply (jcausal_osx_inv J ρ k X').
  Qed.

  (** J along a prefix that follows the policy. *)
  Lemma gpol_J k ρ : opre κ N gpol R Ψ0 p ρ k → J k ρ.
  Proof.
    induction k as [|k IH]; intros (H0 & HΨ0 & HW0 & Hst); [by apply HJ0|].
    assert (J k ρ) as HJk by (apply IH; split_and!; [done|done|done|intros j Hj; apply Hst; lia]).
    destruct (Hst k (Nat.lt_succ_diag_r k)) as [Hext Hs].
    destruct Hs as [(ev & w & Hl & Hs & Hc & HA & Hw)|[(i & σ & q' & K & w & Hl & Hs & Hq & Ho & Hw & HA)|(Hk & Hq & Hl & HΨ & HW)]].
    - eapply HJw; [|exact Hw]. by apply HA.
    - eapply HJw; [|exact Hw]. destruct σ as [o v| | | | |];
        try (eapply HJo; [exact HJk|exact Hl|exact Hs|exact Hq|exact Ho|intros o' v'; discriminate]).
      by apply (HA o v eq_refl).
    - eapply HJw; [|exact HW]. by apply HJst.
  Qed.

  Lemma gpol_f2 : pf2 κ N gpol R Ψ0 p.
  Proof. intros k ρ w Ψ' Hpre (_ & _ & _ & _ & Hf). apply Hf, gpol_J, Hpre. Qed.

  Theorem runs_of_inv : Runs κ N T R Ψ0 p.
  Proof.
    exists gpol. split_and!; [apply gpol_causal|apply gpol_total|apply gpol_valid|apply gpol_f2|].
    intros ρ (H0 & HΨ0 & HW0 & Hext & Hst) Hfair.
    assert (∀ k, J k ρ) as HJ.
    { intros k. apply gpol_J. split_and!; [done|done|done|intros j _; split; [apply Hext|apply Hst]]. }
    apply HJL; [|done|done]. split_and!; [done|done|done|done|]. intros k. eapply ostep_true, Hst.
  Qed.
End runs_of.
