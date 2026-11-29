(** * The run clauses from a sequence of states (P_LF v2, stage 3)

    [runs_of_inv] (lockfree/RunsOf.v) at the invariant "the state the
    run computes satisfies [sinv]", for any type of states. The state at
    a position is a function of the prefix: a choice function picks, after
    each position, a successor state that follows the position ([ssucc])
    and keeps the invariant. soup/OpenRuns.v is the instance of P-Term
    written out; P-Connect (lockfree/CRun.v) uses this generic form, whose
    states carry the two side histories.

      runs_of_seq : a state at the start, a successor along τ steps and
                    sends (with a choice that keeps P, and F2 at a send
                    along a prefix with states), along the other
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
    (ssucc : St → config → menv → world → option event → menv → config → menv → world → St → Prop).

  (** The successor reads the payload environment X of the position. *)
  Definition sarg : Type := (St * config * menv * world * option event * menv * config * menv * world)%type.

  Definition sgood (x : sarg) (a' : St) : Prop :=
    let '(a, q, Ψ, W, l, X, q', Ψ', W') := x in ssucc a q Ψ W l X q' Ψ' W' a' ∧ sinv q' Ψ' W' a'.

  Definition sgspec (g : sarg → St) : Prop := ∀ x, (∃ a', sgood x a') → sgood x (g x).
  Definition sg0spec (g0 : config * menv * world → St) : Prop :=
    ∀ q Ψ W, (∃ a, sinv q Ψ W a) → sinv q Ψ W (g0 (q, Ψ, W)).

  Context (g0 : config * menv * world → St) (g : sarg → St).

  Fixpoint sst (ρ : orun) (k : nat) : St :=
    match k with
    | 0 => g0 (or_q ρ 0, or_Ψ ρ 0, or_W ρ 0)
    | S k' => g (sst ρ k', or_q ρ k', or_Ψ ρ k', or_W ρ k', or_l ρ k', or_X ρ k', or_q ρ (S k'), or_Ψ ρ (S k'), or_W ρ (S k'))
    end.

  Definition sJ (k : nat) (ρ : orun) : Prop :=
    sinv (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sst ρ k) ∧
    match k with
    | 0 => True
    | S k' => ssucc (sst ρ k') (or_q ρ k') (or_Ψ ρ k') (or_W ρ k') (or_l ρ k') (or_X ρ k')
                (or_q ρ (S k')) (or_Ψ ρ (S k')) (or_W ρ (S k')) (sst ρ (S k'))
    end.

  Lemma sst_causal k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) → sst ρ k = sst ρ' k.
  Proof.
    induction k as [|k IH]; intros H1 H2.
    - simpl. destruct (H1 0 (le_n 0)) as (-> & -> & ->). done.
    - simpl. rewrite IH; [|intros j Hj; apply H1; lia|intros j Hj; apply H2; lia].
      destruct (H1 k ltac:(lia)) as (-> & -> & ->). destruct (H1 (S k) (le_n _)) as (-> & -> & ->).
      destruct (H2 k (Nat.lt_succ_diag_r k)) as [-> ->]. done.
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
      destruct (H2 k ltac:(lia)) as [El EX].
      rewrite <-E, <-E0, <-Eq0, <-EΨ0, <-EW0, <-Eq, <-EΨ, <-EW, <-El, <-EX. exact Hs.
  Qed.

  Lemma sst_oset ρ k w Ψ' : sst (oset ρ (S k) w Ψ') k = sst ρ k.
  Proof.
    apply sst_causal; [|done]. intros j Hj. simpl. split; [done|].
    destruct (decide (j = S k)) as [->|]; [lia|done].
  Qed.

  Context (Hg0 : sg0spec g0) (Hg : sgspec g).

  Lemma sJ_next k ρ a' :
    ssucc (sst ρ k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) a' →
    sinv (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) a' → sJ (S k) ρ.
  Proof.
    intros Hs Hi.
    destruct (Hg (sst ρ k, or_q ρ k, or_Ψ ρ k, or_W ρ k, or_l ρ k, or_X ρ k, or_q ρ (S k), or_Ψ ρ (S k), or_W ρ (S k)))
      as [Hs' Hi']; [exists a'; by split|].
    split; simpl; done.
  Qed.
End skel.

Section assemble.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p : proc).
  Context (St : Type) (st0 : St) (sinv : config → menv → world → St → Prop)
    (ssucc : St → config → menv → world → option event → menv → config → menv → world → St → Prop).

  Context (H0 : ∀ q, erase q = p → ∃ a, sinv q Ψ0 R a).
  Context (Hτ : ∀ q Ψ W a ev X q', sinv q Ψ W a → itstep q ev q' → q'.1 ## chans_of (mproj Ψ) →
    ∃ w Ψ', ctau (Some N) q.1 ev Ψ Ψ' ∧ wext W w ∧ (∀ n, Pm κ (Some N) n w Ψ' T (erase q')) ∧
      ∃ a', ssucc a q Ψ W (Some ev) X q' Ψ' w a' ∧ sinv q' Ψ' w a').
  (** At a send the choice reads the prefix with its states: it keeps the
      invariant and meets F2. *)
  Context (Hs : ∀ (g0 : config * menv * world → St) (g : sarg St → St) ρ k i o v,
    (∀ j, j ≤ k → sJ St sinv ssucc g0 g j ρ) →
    or_l ρ k = Some (EvOffer i (SSend o v)) → istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) →
    ∃ Ψ' X', ooffer_x κ N (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' (or_W ρ k) ∅ X' ∧
      (∀ n, Pm κ (Some N) n (or_W ρ k) Ψ' T (erase (or_q ρ (S k)))) ∧
      (∃ a', ssucc (sst St g0 g ρ k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (Some (EvOffer i (SSend o v))) X'
               (or_q ρ (S k)) Ψ' (or_W ρ k) a' ∧ sinv (or_q ρ (S k)) Ψ' (or_W ρ k) a') ∧
      f2 (osx ρ k X') k Ψ').
  Context (Hoff : ∀ q Ψ W a i σ q' K Ψ' W' X, sinv q Ψ W a → istep q (EvOffer i σ) q' →
    ooffer_x κ N q.1 σ Ψ W Ψ' W' K X → (∀ o v, σ ≠ SSend o v) →
    ∃ a', ssucc a q Ψ W (Some (EvOffer i σ)) X (q'.1 ∪ K, q'.2) Ψ' W' a' ∧ sinv (q'.1 ∪ K, q'.2) Ψ' W' a').
  Context (Hst : ∀ q Ψ W a X, sinv q Ψ W a → stuck q → ∃ a', ssucc a q Ψ W None X q Ψ W a' ∧ sinv q Ψ W a').
  Context (Hw : ∀ a q Ψ W l X q' Ψ' w W' a', ssucc a q Ψ W l X q' Ψ' w a' → sinv q' Ψ' w a' → wext w W' →
    ∃ a'', ssucc a q Ψ W l X q' Ψ' W' a'' ∧ sinv q' Ψ' W' a'').
  Context (HL : ∀ ρ, orun_of κ N (λ _ _ _ _, True) R Ψ0 p ρ → ofair ρ →
    ∀ sk : nat → St, (∀ k, sinv (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)) →
    (∀ k, ssucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))) →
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

  (** The invariant of [runs_of_inv]: the states along the prefix. *)
  Definition sJs (g0 : config * menv * world → St) (g : sarg St → St) (k : nat) (ρ : orun) : Prop :=
    ∀ j, j ≤ k → sJ St sinv ssucc g0 g j ρ.

  Lemma sJs_causal g0 g : jcausal (sJs g0 g).
  Proof.
    intros k ρ ρ' H1 H2 H j Hj. apply (sJ_causal St sinv ssucc g0 g j ρ); [| |by apply H].
    - intros j' Hj'. apply H1. lia.
    - intros j' Hj'. apply H2. lia.
  Qed.

  (** A change at position S k and of the payload environment at k leaves
      the states up to k. *)
  Lemma sJs_keep g0 g k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) →
    sJs g0 g k ρ → sJ St sinv ssucc g0 g (S k) ρ' → sJs g0 g (S k) ρ'.
  Proof.
    intros H1 H2 H HS j Hj. destruct (decide (j = S k)) as [->|Hne]; [done|].
    apply (sJs_causal g0 g k ρ ρ' H1 H2 H). lia.
  Qed.

  Theorem runs_of_seq : Runs κ N T R Ψ0 p.
  Proof.
    destruct sg0_ex as [g0 Hg0]. destruct sg_ex as [g Hg].
    set (J := sJs g0 g).
    assert (Hk1 : ∀ k ρ w Ψ', ∀ j, j ≤ k → or_q ρ j = or_q (oset ρ (S k) w Ψ') j ∧
       or_Ψ ρ j = or_Ψ (oset ρ (S k) w Ψ') j ∧ or_W ρ j = or_W (oset ρ (S k) w Ψ') j).
    { intros k ρ w Ψ' j Hj. simpl. split; [done|]. by rewrite !decide_False by lia. }
    apply (runs_of_inv EM FC κ N T R Ψ0 p J (sJs_causal g0 g)).
    - intros ρ Hp HΨ HW j Hj. assert (j = 0) as -> by lia. split; [|done]. simpl. apply Hg0. rewrite HΨ, HW. by apply H0.
    - intros k ρ ev HJ Hl Hstp Hd. destruct (HJ k (le_n k)) as [Hi _].
      destruct (Hτ _ _ _ _ _ (or_X ρ k) _ Hi Hstp Hd) as (w & Ψ' & Hc & Hww & HP & a' & Hsu & Hi').
      exists w, Ψ'. split_and!; [done|done|done|].
      apply (sJs_keep g0 g k ρ); [apply Hk1|intros j Hj; done|exact HJ|].
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl.
      + simpl. dsimp. exact Hi'.
    - intros k ρ i o v HJ Hl Hstp.
      destruct (Hs g0 g ρ k i o v HJ Hl Hstp) as (Ψ' & X' & Ho & HP & (a' & Hsu & Hi') & Hf).
      exists Ψ', X'. split_and!; [done|done| |done].
      apply (sJs_keep g0 g k ρ).
      + intros j Hj. simpl. split; [done|]. by rewrite !decide_False by lia.
      + intros j Hj. simpl. split; [done|]. by rewrite decide_False by lia.
      + exact HJ.
      + apply (sJ_next St sinv ssucc g0 g Hg k _ a').
        * rewrite sst_oset. cbn [oset or_q or_Ψ or_W OpenRun.or_l osx or_X]. dsimp.
          assert (sst St g0 g (osx ρ k X') k = sst St g0 g ρ k) as ->.
          { apply sst_causal; [intros j' _; done|]. intros j' Hj'. simpl. split; [done|]. by rewrite decide_False by lia. }
          by rewrite Hl.
        * simpl. dsimp. exact Hi'.
    - intros k ρ i σ q' Kc w HJ Hl Hstp Hq Ho Hns. destruct (HJ k (le_n k)) as [Hi _].
      destruct (Hoff _ _ _ _ _ _ _ _ _ _ _ Hi Hstp Ho Hns) as (a' & Hsu & Hi').
      apply (sJs_keep g0 g k ρ); [apply Hk1|intros j Hj; done|exact HJ|].
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl, Hq.
      + simpl. dsimp. by rewrite Hq.
    - intros k ρ HJ Hk Hq Hl HΨ. destruct (HJ k (le_n k)) as [Hi _].
      destruct (Hst _ _ _ _ (or_X ρ k) Hi Hk) as (a' & Hsu & Hi').
      apply (sJs_keep g0 g k ρ); [apply Hk1|intros j Hj; done|exact HJ|].
      apply (sJ_next St sinv ssucc g0 g Hg k _ a').
      + rewrite sst_oset. simpl. dsimp. by rewrite Hl, Hq, HΨ.
      + simpl. dsimp. by rewrite Hq, HΨ.
    - intros k ρ w HJ Hww. destruct (HJ (S k) (le_n _)) as [Hi Hsu].
      cbn [sst] in Hi, Hsu. rewrite !sst_oset in Hi, Hsu.
      cbn [oset or_q or_Ψ or_W OpenRun.or_l or_X] in Hi, Hsu. dsimp.
      destruct (Hw _ _ _ _ _ _ _ _ _ _ _ Hsu Hi Hww) as (a'' & Hsu' & Hi'').
      intros j Hj. destruct (decide (j = S k)) as [->|Hne].
      + apply (sJ_next St sinv ssucc g0 g Hg k ρ a'' Hsu' Hi'').
      + apply (sJs_causal g0 g k (oset ρ (S k) w (or_Ψ ρ (S k))) ρ); [| |intros j' Hj'; apply HJ; lia|lia].
        * intros j' Hj'. simpl. split; [done|]. by rewrite !decide_False by lia.
        * intros j' Hj'. done.
    - intros ρ Hρ Hf HJ. apply (HL ρ Hρ Hf (sst St g0 g ρ)).
      + intros k. apply (HJ k k (le_n k)).
      + intros k. apply (HJ (S k) (S k) (le_n _)).
  Qed.
End assemble.
