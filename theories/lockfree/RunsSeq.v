(** * The run clauses from a sequence of states (P_LF v2, stage 3)

    [runs_of_inv] (lockfree/RunsOf.v) at the invariant "the state the
    run computes satisfies [sinv]", for any type of states. The state at
    a position is a function of the prefix: a choice function picks, after
    each position, a successor state that follows the position ([ssucc])
    and keeps the invariant. soup/OpenRuns.v is the instance of P-Term
    written out; P-Connect (lockfree/CRun.v) uses this generic form, whose
    states carry the two side histories.

      runs_of_seq : a state at the start, a successor along τ steps and
                    sends (with a choice that keeps P), along the other
                    offers and stutters, successors closed under the
                    environment's growth of the world, (L1) (L2) for the
                    fair runs with a state sequence
                    ⟹ Runs κ N T R Ψ0 p *)

From GV Require Import relation.ExProp lockfree.OpenPolicy lockfree.RunsOf.

Ltac dsimp := repeat match goal with
  | |- context [decide (?a = ?a)] => destruct (decide (a = a)) as [_|?]; [|congruence]
  | |- context [decide (?a = S ?a)] => destruct (decide (a = S a)) as [?|_]; [lia|]
  | H : context [decide (?a = ?a)] |- _ => destruct (decide (a = a)) as [_|?]; [|congruence]
  | H : context [decide (?a = S ?a)] |- _ => destruct (decide (a = S a)) as [?|_]; [lia|]
  end.

Section skel.
  Context (St : Type) (sinv : config → menv → world → St → Prop)
    (ssucc : St → config → menv → world → option event → config → menv → world → St → Prop).

  Definition sarg : Type := (St * config * menv * world * option event * config * menv * world)%type.

  Definition sgood (x : sarg) (a' : St) : Prop :=
    let '(a, q, Ψ, W, l, q', Ψ', W') := x in ssucc a q Ψ W l q' Ψ' W' a' ∧ sinv q' Ψ' W' a'.

  Definition sgspec (g : sarg → St) : Prop := ∀ x, (∃ a', sgood x a') → sgood x (g x).
  Definition sg0spec (g0 : config * menv * world → St) : Prop :=
    ∀ q Ψ W, (∃ a, sinv q Ψ W a) → sinv q Ψ W (g0 (q, Ψ, W)).

  Context (g0 : config * menv * world → St) (g : sarg → St).

  Fixpoint sst (ρ : orun) (k : nat) : St :=
    match k with
    | 0 => g0 (or_q ρ 0, or_Ψ ρ 0, or_W ρ 0)
    | S k' => g (sst ρ k', or_q ρ k', or_Ψ ρ k', or_W ρ k', or_l ρ k', or_q ρ (S k'), or_Ψ ρ (S k'), or_W ρ (S k'))
    end.

  Definition sJ (k : nat) (ρ : orun) : Prop :=
    sinv (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sst ρ k) ∧
    match k with
    | 0 => True
    | S k' => ssucc (sst ρ k') (or_q ρ k') (or_Ψ ρ k') (or_W ρ k') (or_l ρ k')
                (or_q ρ (S k')) (or_Ψ ρ (S k')) (or_W ρ (S k')) (sst ρ (S k'))
    end.

  Lemma sst_causal k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j) → sst ρ k = sst ρ' k.
  Proof.
    induction k as [|k IH]; intros H1 H2.
    - simpl. destruct (H1 0 (le_n 0)) as (-> & -> & ->). done.
    - simpl. rewrite IH; [|intros j Hj; apply H1; lia|intros j Hj; apply H2; lia].
      destruct (H1 k ltac:(lia)) as (-> & -> & ->). destruct (H1 (S k) (le_n _)) as (-> & -> & ->).
      rewrite (H2 k (Nat.lt_succ_diag_r k)). done.
  Qed.

  Lemma sJ_causal : jcausal sJ.
  Proof.
    intros k ρ ρ' H1 H2 [Hi Hs].
    assert (sst ρ k = sst ρ' k) as E by (by apply sst_causal).
    destruct (H1 k (le_n k)) as (Eq & EΨ & EW). split.
    - by rewrite <-E, <-Eq, <-EΨ, <-EW.
    - destruct k as [|k]; [done|].
      assert (sst ρ k = sst ρ' k) as E0 by (apply sst_causal; intros j Hj; [apply H1|apply H2]; lia).
      destruct (H1 k ltac:(lia)) as (Eq0 & EΨ0 & EW0).
      rewrite <-E, <-E0, <-Eq0, <-EΨ0, <-EW0, <-Eq, <-EΨ, <-EW, <-(H2 k) by lia. exact Hs.
  Qed.

  Lemma sst_oset ρ k w Ψ' : sst (oset ρ (S k) w Ψ') k = sst ρ k.
  Proof.
    apply sst_causal; [|done]. intros j Hj. simpl. split; [done|].
    destruct (decide (j = S k)) as [->|]; [lia|done].
  Qed.

  Context (Hg0 : sg0spec g0) (Hg : sgspec g).

  Lemma sJ_next k ρ a' :
    ssucc (sst ρ k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (or_l ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) a' →
    sinv (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) a' → sJ (S k) ρ.
  Proof.
    intros Hs Hi.
    destruct (Hg (sst ρ k, or_q ρ k, or_Ψ ρ k, or_W ρ k, or_l ρ k, or_q ρ (S k), or_Ψ ρ (S k), or_W ρ (S k)))
      as [Hs' Hi']; [exists a'; by split|].
    split; simpl; done.
  Qed.
End skel.

Section assemble.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p : proc).
  Context (St : Type) (st0 : St) (sinv : config → menv → world → St → Prop)
    (ssucc : St → config → menv → world → option event → config → menv → world → St → Prop).

  Context (H0 : ∀ q, erase q = p → ∃ a, sinv q Ψ0 R a).
  Context (Hτ : ∀ q Ψ W a ev q', sinv q Ψ W a → itstep q ev q' → q'.1 ## chans_of (mproj Ψ) →
    ∃ w Ψ', ctau (Some N) q.1 ev Ψ Ψ' ∧ wext W w ∧ (∀ n, Pm κ (Some N) n w Ψ' T (erase q')) ∧
      ∃ a', ssucc a q Ψ W (Some ev) q' Ψ' w a' ∧ sinv q' Ψ' w a').
  Context (Hs : ∀ q Ψ W a i o v q', sinv q Ψ W a → istep q (EvOffer i (SSend o v)) q' →
    ∃ Ψ', ooffer κ N q.1 (SSend o v) Ψ W Ψ' W ∅ ∧ (∀ n, Pm κ (Some N) n W Ψ' T (erase q')) ∧
      ∃ a', ssucc a q Ψ W (Some (EvOffer i (SSend o v))) q' Ψ' W a' ∧ sinv q' Ψ' W a').
  Context (Hoff : ∀ q Ψ W a i σ q' K Ψ' W', sinv q Ψ W a → istep q (EvOffer i σ) q' →
    ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
    ∃ a', ssucc a q Ψ W (Some (EvOffer i σ)) (q'.1 ∪ K, q'.2) Ψ' W' a' ∧ sinv (q'.1 ∪ K, q'.2) Ψ' W' a').
  Context (Hst : ∀ q Ψ W a, sinv q Ψ W a → stuck q → ∃ a', ssucc a q Ψ W None q Ψ W a' ∧ sinv q Ψ W a').
  Context (Hw : ∀ a q Ψ W l q' Ψ' w W' a', ssucc a q Ψ W l q' Ψ' w a' → sinv q' Ψ' w a' → wext w W' →
    ∃ a'', ssucc a q Ψ W l q' Ψ' W' a'' ∧ sinv q' Ψ' W' a'').
  Context (HL : ∀ ρ, orun_of κ N (λ _ _ _ _, True) R Ψ0 p ρ → ofair ρ →
    ∀ sk : nat → St, (∀ k, sinv (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)) →
    (∀ k, ssucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (or_l ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))) →
    rl1 ρ ∧ rl2 ρ).

  Lemma sg_ex : ∃ g : sarg St → St, sgspec St sinv ssucc g.
  Proof.
    destruct (FC (sarg St) St (λ x a', (∃ a', sgood St sinv ssucc x a') → sgood St sinv ssucc x a')) as [g Hg];
      [|exists g; intros x; exact (Hg x)].
    intros x. destruct (EM (∃ a', sgood St sinv ssucc x a')) as [(a' & H)|Hn].
    - exists a'. by intros _.
    - exists st0. intros H. by destruct Hn.
  Qed.

  Lemma sg0_ex : ∃ g0 : config * menv * world → St, sg0spec St sinv g0.
  Proof.
    destruct (FC (config * menv * world)%type St (λ x a, (∃ a, sinv x.1.1 x.1.2 x.2 a) → sinv x.1.1 x.1.2 x.2 a))
      as [g0 Hg0]; [|exists g0; intros q Ψ W; exact (Hg0 (q, Ψ, W))].
    intros [[q Ψ] W]. simpl. destruct (EM (∃ a, sinv q Ψ W a)) as [(a & H)|Hn].
    - exists a. by intros _.
    - exists st0. intros H. by destruct Hn.
  Qed.

  Theorem runs_of_seq : Runs κ N T R Ψ0 p.
  Proof.
    destruct sg0_ex as [g0 Hg0]. destruct sg_ex as [g Hg].
    set (J := sJ St sinv ssucc g0 g).
    apply (runs_of_inv EM FC κ N T R Ψ0 p J (sJ_causal St sinv ssucc g0 g)).
    - intros ρ Hp HΨ HW. split; [|done]. simpl. apply Hg0. rewrite HΨ, HW. by apply H0.
    - intros k ρ ev [Hi _] Hl Hstp Hd.
      destruct (Hτ _ _ _ _ _ _ Hi Hstp Hd) as (w & Ψ' & Hc & Hww & HP & a' & Hsu & Hi').
      exists w, Ψ'. split_and!; [done|done|done|].
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl.
      + simpl. dsimp. exact Hi'.
    - intros k ρ i o v [Hi _] Hl Hstp.
      destruct (Hs _ _ _ _ _ _ _ _ Hi Hstp) as (Ψ' & Ho & HP & a' & Hsu & Hi').
      exists Ψ'. split_and!; [done|done|].
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl.
      + simpl. dsimp. exact Hi'.
    - intros k ρ i σ q' Kc w [Hi _] Hl Hstp Hq Ho Hns.
      destruct (Hoff _ _ _ _ _ _ _ _ _ _ Hi Hstp Ho Hns) as (a' & Hsu & Hi').
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl, Hq.
      + simpl. dsimp. by rewrite Hq.
    - intros k ρ [Hi _] Hk Hq Hl HΨ.
      destruct (Hst _ _ _ _ Hi Hk) as (a' & Hsu & Hi').
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl, Hq, HΨ.
      + simpl. dsimp. by rewrite Hq, HΨ.
    - intros k ρ w [Hi Hsu] Hww. cbn [sst] in Hi, Hsu. rewrite !sst_oset in Hi, Hsu.
      cbn [oset or_q or_Ψ or_W OpenRun.or_l] in Hi, Hsu. dsimp.
      destruct (Hw _ _ _ _ _ _ _ _ _ _ Hsu Hi Hww) as (a'' & Hsu' & Hi'').
      apply (sJ_next St sinv ssucc g0 g Hg k ρ a'' Hsu' Hi'').
    - intros ρ Hρ Hf HJ. apply (HL ρ Hρ Hf (sst St g0 g ρ)).
      + intros k. apply HJ.
      + intros k. apply (HJ (S k)).
  Qed.
End assemble.
