(** * The run half of P-Term (P_LF v2, stage 3)

    [runs_of_inv] (lockfree/RunsOf.v) at the invariant "the soup state the
    run computes satisfies [oinv]". The state at a position is a function
    of the prefix: a choice function picks the ownership after each event
    among those that keep [oinv] and follow the event ([osuccK]). *)

From stdpp Require Import relations.
From GV Require Export soup.OpenInv.
From GV Require lockfree.FairRun.

(** The ownership after an offer of thread i. A receive adds the received
    ends Ψin. *)
Definition koffer (i : nat) (σ : slabel) (Ψin : menv) (K : own) : own :=
  match σ with
  | SSend o w => kact o i (pt_shift 1 (kpt K o)) (ktick i i ∅ (mrem (fends w) K))
  | SRecv o w => kact o i (pt_shift 1 (kpt K o)) (ktick i i ∅ K) ∪ kin i Ψin
  | SClose o => ktick i i ∅ (mrem {[o]} K)
  | SSel o b => kact o i (sel_pt (kpt K o) b) (ktick i i ∅ K)
  | SBra o b => kact o i (bra_pt (kpt K o) b) (ktick i i ∅ K)
  | SLink os => mrem os K
  end.

(** The ownership after a position of the run. *)
Definition osuccK (a : lfstate) (l : option event) (K' : own) : Prop :=
  match l with
  | Some ev => (ev_tau ev ∧ ∃ tc, K' = own_next tc ev (s_K a)) ∨
               (∃ i σ Ψin, ev = EvOffer i σ ∧ K' = koffer i σ Ψin (s_K a))
  | None => K' = s_K a
  end.

Definition oarg : Type := (lfstate * option event * config * menv * world)%type.

Section skel.
  Context (N : nat) (T : ty) (R : world) (Ψ0 : menv) (p : proc).

  Definition gspec (g : oarg → own) : Prop :=
    ∀ a l q' Ψ' W', (∃ K', osuccK a l K' ∧ ∃ A U, oinv N T Ψ' W' (LFState q' K' W') A U) →
      osuccK a l (g (a, l, q', Ψ', W')) ∧ ∃ A U, oinv N T Ψ' W' (LFState q' (g (a, l, q', Ψ', W')) W') A U.

  Definition g0spec (g0 : config * menv * world → own) : Prop :=
    ∀ q Ψ W, (∃ K A U, oinv N T Ψ W (LFState q K W) A U) → ∃ A U, oinv N T Ψ W (LFState q (g0 (q, Ψ, W)) W) A U.

  Context (g0 : config * menv * world → own) (g : oarg → own).

  Fixpoint ost (ρ : orun) (k : nat) : lfstate :=
    match k with
    | 0 => LFState (or_q ρ 0) (g0 (or_q ρ 0, or_Ψ ρ 0, or_W ρ 0)) (or_W ρ 0)
    | S k' => LFState (or_q ρ (S k')) (g (ost ρ k', or_l ρ k', or_q ρ (S k'), or_Ψ ρ (S k'), or_W ρ (S k')))
                (or_W ρ (S k'))
    end.

  Definition oJ (k : nat) (ρ : orun) : Prop :=
    (∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (ost ρ k) A U) ∧
    match k with 0 => True | S k' => osuccK (ost ρ k') (or_l ρ k') (s_K (ost ρ k)) end.

  Lemma ost_q ρ k : s_q (ost ρ k) = or_q ρ k.
  Proof. by destruct k. Qed.

  Lemma ost_W ρ k : s_W (ost ρ k) = or_W ρ k.
  Proof. by destruct k. Qed.

  Lemma ost_causal k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j) → ost ρ k = ost ρ' k.
  Proof.
    induction k as [|k IH]; intros H1 H2.
    - simpl. destruct (H1 0 (le_n 0)) as (-> & -> & ->). done.
    - simpl. rewrite IH; [|intros j Hj; apply H1; lia|intros j Hj; apply H2; lia].
      destruct (H1 (S k) (le_n _)) as (-> & -> & ->). rewrite (H2 k (Nat.lt_succ_diag_r k)). done.
  Qed.

  Lemma oJ_causal : jcausal oJ.
  Proof.
    intros k ρ ρ' H1 H2 [(A & U & Hi) Hs].
    assert (ost ρ k = ost ρ' k) as E by (by apply ost_causal).
    destruct (H1 k (le_n k)) as (_ & EΨ & EW). split.
    - exists A, U. by rewrite <-E, <-EΨ, <-EW.
    - destruct k as [|k]; [done|]. rewrite <-E, <-(ost_causal k ρ ρ'), <-(H2 k); [done|lia| |].
      + intros j Hj. apply H1. lia.
      + intros j Hj. apply H2. lia.
  Qed.

  Lemma ost_oset ρ k w Ψ' : ost (oset ρ (S k) w Ψ') k = ost ρ k.
  Proof.
    apply ost_causal; [|done]. intros j Hj. simpl. split; [done|].
    destruct (decide (j = S k)) as [->|]; [lia|done].
  Qed.

  Context (Hg0 : g0spec g0) (Hg : gspec g).

  (** J at the next position from a successor that keeps the invariant. *)
  Lemma oJ_next k ρ K' A' U' : osuccK (ost ρ k) (or_l ρ k) K' →
    oinv N T (or_Ψ ρ (S k)) (or_W ρ (S k)) (LFState (or_q ρ (S k)) K' (or_W ρ (S k))) A' U' → oJ (S k) ρ.
  Proof.
    intros Hs Hi. destruct (Hg (ost ρ k) (or_l ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)))
      as [Hs' (A & U & Hi')]; [exists K'; split; [done|by exists A', U']|].
    split; [by exists A, U|done].
  Qed.
End skel.

(** ** Runs from the invariant *)

Section assemble.
  Context (EM : FairRun.excluded_middle) (FC : FairRun.functional_choice).
  Context (N : nat) (T : ty) (R : world) (Ψ0 : menv) (p : proc).

  Context (Hτ : ∀ Ψ W a A U ev q', oinv N T Ψ W a A U → itstep (s_q a) ev q' → q'.1 ## chans_of (mproj Ψ) →
    ∃ w Ψ' K', ctau (Some (Some N)) (s_q a).1 ev Ψ Ψ' ∧ wext W w ∧ osuccK a (Some ev) K' ∧
      ∃ A' U', oinv N T Ψ' w (LFState q' K' w) A' U').
  Context (Hsnd : ∀ Ψ W a A U i o v q', oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SSend o v)) q' →
    ∃ Ψ' K', ooffer live (Some N) (s_q a).1 (SSend o v) Ψ W Ψ' W ∅ ∧ osuccK a (Some (EvOffer i (SSend o v))) K' ∧
      ∃ A' U', oinv N T Ψ' W (LFState q' K' W) A' U').
  Context (Hoff : ∀ Ψ W a A U i σ q' Kc Ψ' W', oinv N T Ψ W a A U → istep (s_q a) (EvOffer i σ) q' →
    ooffer live (Some N) (s_q a).1 σ Ψ W Ψ' W' Kc → (∀ o v, σ ≠ SSend o v) →
    ∃ K', osuccK a (Some (EvOffer i σ)) K' ∧ ∃ A' U', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) K' W') A' U').
  Context (H0 : ∀ q, erase q = p → ∃ K A U, oinv N T Ψ0 R (LFState q K R) A U).
  Context (HL : ∀ ρ, orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p ρ → ofair ρ →
    ∀ sk : nat → lfstate, (∀ k, s_q (sk k) = or_q ρ k) →
    (∀ k, ∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (sk k) A U) →
    (∀ k, osuccK (sk k) (or_l ρ k) (s_K (sk (S k)))) → rl1 ρ ∧ rl2 ρ).

  Lemma g_ex : ∃ g : oarg → own, gspec N T g.
  Proof.
    destruct (FC oarg own (λ x K', (∃ K', osuccK x.1.1.1.1 x.1.1.1.2 K' ∧
      ∃ A U, oinv N T x.1.2 x.2 (LFState x.1.1.2 K' x.2) A U) →
      osuccK x.1.1.1.1 x.1.1.1.2 K' ∧ ∃ A U, oinv N T x.1.2 x.2 (LFState x.1.1.2 K' x.2) A U)) as [g Hg];
      [|exists g; intros a l q' Ψ' W'; exact (Hg (a, l, q', Ψ', W'))].
    intros [[[[a l] q'] Ψ'] W']. simpl.
    destruct (EM (∃ K', osuccK a l K' ∧ ∃ A U, oinv N T Ψ' W' (LFState q' K' W') A U)) as [(K' & H)|Hn].
    - exists K'. by intros _.
    - exists ∅. intros H. by destruct Hn.
  Qed.

  Lemma g0_ex : ∃ g0 : config * menv * world → own, g0spec N T g0.
  Proof.
    destruct (FC (config * menv * world)%type own (λ x K', (∃ K A U, oinv N T x.1.2 x.2 (LFState x.1.1 K x.2) A U) →
      ∃ A U, oinv N T x.1.2 x.2 (LFState x.1.1 K' x.2) A U)) as [g0 Hg0];
      [|exists g0; intros q Ψ W; exact (Hg0 (q, Ψ, W))].
    intros [[q Ψ] W]. simpl.
    destruct (EM (∃ K A U, oinv N T Ψ W (LFState q K W) A U)) as [(K & H)|Hn].
    - exists K. by intros _.
    - exists ∅. intros H. by destruct Hn.
  Qed.

  Lemma ost_eta g0 g ρ k : ost g0 g ρ k = LFState (or_q ρ k) (s_K (ost g0 g ρ k)) (or_W ρ k).
  Proof. by destruct k. Qed.

  Theorem runs_of_oinv : Runs live (Some N) T R Ψ0 p.
  Proof.
    destruct g0_ex as [g0 Hg0]. destruct g_ex as [g Hg].
    apply (runs_of_inv EM FC live (Some N) T R Ψ0 p (oJ N T g0 g) (oJ_causal N T g0 g)).
    - intros ρ Hp HΨ HW. split; [|done]. simpl. rewrite HΨ, HW. apply Hg0. by apply H0.
    - intros k ρ ev [(A & U & Hi) _] Hl Hst Hd. rewrite <-(ost_q g0 g ρ k) in Hst |- *.
      destruct (Hτ _ _ _ _ _ _ _ Hi Hst Hd) as (w & Ψ' & K' & Hc & Hw & Hs & A' & U' & Hi').
      exists w, Ψ'. split_and!; [done|done| |].
      + exact (oinv_pm N T _ _ _ _ _ Hi').
      + apply (oJ_next N T g0 g Hg k _ K' A' U').
        * rewrite ost_oset. simpl. by rewrite Hl.
        * simpl. rewrite !decide_True by done. exact Hi'.
    - intros k ρ i o v [(A & U & Hi) _] Hl Hst. rewrite <-(ost_q g0 g ρ k) in Hst |- *.
      destruct (Hsnd _ _ _ _ _ _ _ _ _ Hi Hst) as (Ψ' & K' & Ho & Hs & A' & U' & Hi').
      exists Ψ'. split_and!; [done| |].
      + exact (oinv_pm N T _ _ _ _ _ Hi').
      + apply (oJ_next N T g0 g Hg k _ K' A' U').
        * rewrite ost_oset. simpl. by rewrite Hl.
        * simpl. rewrite !decide_True by done. exact Hi'.
    - intros k ρ i σ q' Kc w [(A & U & Hi) _] Hl Hst Hq Ho Hns. rewrite <-(ost_q g0 g ρ k) in Hst, Ho.
      destruct (Hoff _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho Hns) as (K' & Hs & A' & U' & Hi').
      apply (oJ_next N T g0 g Hg k _ K' A' U').
      + rewrite ost_oset. simpl. by rewrite Hl.
      + simpl. rewrite !decide_True by done. by rewrite Hq.
    - intros k ρ [(A & U & Hi) _] _ Hq Hl HΨ.
      apply (oJ_next N T g0 g Hg k _ (s_K (ost g0 g ρ k)) A U).
      + rewrite ost_oset. simpl. by rewrite Hl.
      + simpl. rewrite !decide_True by done. rewrite Hq, HΨ. by rewrite <-ost_eta.
    - intros k ρ w [(A & U & Hi) Hs] Hw.
      rewrite ost_eta in Hi. cbn [oset or_q or_Ψ or_W] in Hi. rewrite !decide_True in Hi by done.
      rewrite ost_oset in Hs. cbn [oset OpenRun.or_l] in Hs.
      apply (oJ_next N T g0 g Hg k ρ _ A U Hs). exact (oinv_wext _ _ _ _ _ _ _ _ _ Hw Hi).
    - intros ρ Hρ Hf HJ. apply (HL ρ Hρ Hf (ost g0 g ρ)).
      + apply ost_q.
      + intros k. apply HJ.
      + intros k. apply (HJ (S k)).
  Qed.
End assemble.
