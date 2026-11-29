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

(** The successor at the payload environment X of the position: a receive
    adds the received ends at their entries in X (F2). *)
Definition osuccX (a : lfstate) (l : option event) (X : menv) (K' : own) : Prop :=
  osuccK a l K' ∧ ∀ i o w, l = Some (EvOffer i (SRecv o w)) → K' = koffer i (SRecv o w) X (s_K a).

Lemma osuccX_K a l X K' : osuccX a l X K' → osuccK a l K'.
Proof. by intros [H _]. Qed.

(** ** The real counter of a quiet end (F2) *)

Lemma kmod_le (f : cend → hold → hold) K e h' : (∀ o h, fle (f o h).(h_ctr) h.(h_ctr)) →
  kmod f K !! e = Some h' → ∃ h, K !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr).
Proof. intros Hf. rewrite lookup_kmod. intros (h & Hh & ->)%fmap_Some. exists h. split; [done|apply Hf]. Qed.

Lemma ktick_le i j M K e h' : ktick i j M K !! e = Some h' → ∃ h, K !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr).
Proof. apply kmod_le. intros o h. case_decide; simpl; [apply fle_ftick_le|apply fle_refl]. Qed.

Lemma khand_le M j K e h' : khand M j K !! e = Some h' → ∃ h, K !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr).
Proof. apply kmod_le. intros o h. case_decide; simpl; [apply fle_ftick_le|apply fle_refl]. Qed.

Lemma kspawn_le M j K e h' : kspawn M j K !! e = Some h' → ∃ h, K !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr).
Proof. apply kmod_le. intros o h. case_decide; simpl; apply fle_refl. Qed.

Lemma kle_trans (K1 K2 K3 : own) e h3 :
  (∀ h', K3 !! e = Some h' → ∃ h, K2 !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr)) →
  (∀ h', K2 !! e = Some h' → ∃ h, K1 !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr)) →
  K3 !! e = Some h3 → ∃ h, K1 !! e = Some h ∧ fle h3.(h_ctr) h.(h_ctr).
Proof.
  intros H32 H21 H3. destruct (H32 _ H3) as (h2 & H2 & L2). destruct (H21 _ H2) as (h1 & H1 & L1).
  exists h1. split; [done|]. by eapply fle_trans.
Qed.

Lemma kact_ne o i y K e : e ≠ o → kact o i y K !! e = K !! e.
Proof. intros Hne. unfold kact. by rewrite lookup_insert_ne. Qed.

Lemma mrem_le (Mv : gset cend) (K : own) e h' : mrem Mv K !! e = Some h' → K !! e = Some h'.
Proof. by intros [H _]%lookup_mrem_Some. Qed.

(** A step that does not act on the channel of e, restricted before it,
    does not raise the real counter of e. *)
Lemma kstep_le q ev q' K K' e h' :
  istep q ev q' →
  (ev_tau ev ∧ ∃ tc, K' = own_next tc ev K) ∨
  (∃ i σ Ψin, ev = EvOffer i σ ∧ K' = koffer i σ Ψin K ∧ ∀ o w, σ = SRecv o w → e ∉ dom Ψin) →
  ech e ∈ q.1 → ech e ∉ ev_subj ev → K' !! e = Some h' → ∃ h, K !! e = Some h ∧ fle h'.(h_ctr) h.(h_ctr).
Proof.
  intros Hst Hk HeC Hsub He.
  destruct Hk as [[Hτ (tc & ->)]|(i & σ & Ψin & -> & -> & Hin)].
  - inversion Hst; subst; cbn [own_next] in He.
    + destruct H1 as [->| ->]; cbn in He; [by exists h'; split; [|apply fle_refl]|by apply ktick_le in He].
    + unfold knew in He. simpl in HeC.
      assert (EPos c ≠ e ∧ ENeg c ≠ e) as [Hn1 Hn2] by (split; intros <-; simpl in HeC; done).
      rewrite !lookup_insert_ne in He by done. exists h'. split; [done|apply fle_refl].
    + by apply kspawn_le in He.
    + unfold ksync in He. cbn [ev_subj subjs] in Hsub.
      assert (e ≠ o ∧ e ≠ edual o) as [Hd1 Hd2].
      { split; intros ->; apply Hsub; [set_solver|rewrite ech_edual; set_solver]. }
      rewrite !kact_ne in He by done. apply (kle_trans _ _ _ e h' (λ h0 H0, khand_le _ _ _ _ _ H0) (λ h0 H0, ktick_le _ _ _ _ _ _ H0) He).
    + cbn [ev_subj subjs] in Hsub.
      assert (e ≠ o ∧ e ≠ edual o) as [Hd1 Hd2].
      { split; intros ->; apply Hsub; [set_solver|rewrite ech_edual; set_solver]. }
      apply ktick_le in He as (h & Hh & L). rewrite !lookup_delete_ne in Hh by done. by exists h.
    + unfold ksync in He. cbn [ev_subj subjs] in Hsub.
      assert (e ≠ o ∧ e ≠ edual o) as [Hd1 Hd2].
      { split; intros ->; apply Hsub; [set_solver|rewrite ech_edual; set_solver]. }
      rewrite !kact_ne in He by done. apply (kle_trans _ _ _ e h' (λ h0 H0, khand_le _ _ _ _ _ H0) (λ h0 H0, ktick_le _ _ _ _ _ _ H0) He).
    + cbn [ev_subj subjs] in Hsub.
      assert (ech e ≠ ech o1 ∧ ech e ≠ ech o2) as [Hc1 Hc2].
      { split; intros E; apply Hsub; apply elem_of_map; [exists o1|exists o2]; split; [done|set_solver|done|set_solver]. }
      apply kmapr_lookup_inv in He as (o' & Eo & Ho).
      assert (o' = e) as ->.
      { destruct (csub_cases o1 o2 o') as [(-> & E)|[(-> & E)|(_ & _ & E)]]; rewrite E in Eo.
        - subst. done.
        - subst. rewrite ech_edual in Hc2. done.
        - done. }
      apply lookup_delete_Some in Ho as [_ Ho]. apply lookup_delete_Some in Ho as [_ Ho]. exists h'. split; [done|apply fle_refl].
    + done.
  - assert (∀ o, ech o ∈ subjs σ → e ≠ o) as Hne by (intros o Ho ->; by apply Hsub).
    destruct σ as [o w|o w|o|o b|o b|os]; cbn [koffer ev_subj subjs] in He, Hsub.
    + rewrite kact_ne in He by (apply Hne; simpl; set_solver).
      apply ktick_le in He as (h & Hh & L). apply mrem_le in Hh. by exists h.
    + apply lookup_union_Some_raw in He as [He|[_ He]].
      * rewrite kact_ne in He by (apply Hne; simpl; set_solver). by apply ktick_le in He.
      * apply lookup_kin in He as (en & Hen & _). destruct (Hin o w eq_refl). by eapply elem_of_dom_2.
    + apply ktick_le in He as (h & Hh & L). apply mrem_le in Hh. by exists h.
    + rewrite kact_ne in He by (apply Hne; simpl; set_solver). by apply ktick_le in He.
    + rewrite kact_ne in He by (apply Hne; simpl; set_solver). by apply ktick_le in He.
    + apply mrem_le in He. exists h'. split; [done|apply fle_refl].
Qed.

(** A receive that does not act on e and does not bring it does not raise
    the real counter of e. *)
Lemma krecv_le K i o w X e h : X !! e = None → e ≠ o →
  koffer i (SRecv o w) X K !! e = Some h → ∃ h0, K !! e = Some h0 ∧ fle h.(h_ctr) h0.(h_ctr).
Proof.
  intros HX Ho. cbn [koffer]. intros [He|[_ He]]%lookup_union_Some_raw.
  - rewrite kact_ne in He by done. by apply ktick_le in He.
  - apply lookup_kin in He as (en & Hen & _). congruence.
Qed.

(** A receive of e that restricts its channel sets the real counter of e
    to its arriving counter. *)
Lemma krecv_eq K i o w X e en :
  e ∉ dom K → e ≠ o → X !! e = Some en →
  koffer i (SRecv o w) X K !! e = Some (Hold i en.1.2 en.2.1 en.2.2).
Proof.
  intros HK Ho Hx. cbn [koffer]. apply lookup_union_Some_raw. right. split.
  - rewrite kact_ne by done. unfold ktick. rewrite lookup_kmod. apply not_elem_of_dom in HK. by rewrite HK.
  - apply lookup_kin. by exists en.
Qed.

Definition oarg : Type := (lfstate * option event * menv * config * menv * world)%type.

Section skel.
  Context (N : nat) (T : ty) (R : world) (Ψ0 : menv) (p : proc).

  Definition gspec (g : oarg → own) : Prop :=
    ∀ a l X q' Ψ' W', (∃ K', osuccX a l X K' ∧ ∃ A U, oinv N T Ψ' W' (LFState q' K' W') A U) →
      osuccX a l X (g (a, l, X, q', Ψ', W')) ∧ ∃ A U, oinv N T Ψ' W' (LFState q' (g (a, l, X, q', Ψ', W')) W') A U.

  Definition g0spec (g0 : config * menv * world → own) : Prop :=
    ∀ q Ψ W, (∃ K A U, oinv N T Ψ W (LFState q K W) A U) → ∃ A U, oinv N T Ψ W (LFState q (g0 (q, Ψ, W)) W) A U.

  Context (g0 : config * menv * world → own) (g : oarg → own).

  Fixpoint ost (ρ : orun) (k : nat) : lfstate :=
    match k with
    | 0 => LFState (or_q ρ 0) (g0 (or_q ρ 0, or_Ψ ρ 0, or_W ρ 0)) (or_W ρ 0)
    | S k' => LFState (or_q ρ (S k')) (g (ost ρ k', or_l ρ k', or_X ρ k', or_q ρ (S k'), or_Ψ ρ (S k'), or_W ρ (S k')))
                (or_W ρ (S k'))
    end.

  Definition oJ (k : nat) (ρ : orun) : Prop :=
    (∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (ost ρ k) A U) ∧
    match k with 0 => True | S k' => osuccX (ost ρ k') (or_l ρ k') (or_X ρ k') (s_K (ost ρ k)) end.

  Lemma ost_q ρ k : s_q (ost ρ k) = or_q ρ k.
  Proof. by destruct k. Qed.

  Lemma ost_W ρ k : s_W (ost ρ k) = or_W ρ k.
  Proof. by destruct k. Qed.

  Lemma ost_causal k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) → ost ρ k = ost ρ' k.
  Proof.
    induction k as [|k IH]; intros H1 H2.
    - simpl. destruct (H1 0 (le_n 0)) as (-> & -> & ->). done.
    - simpl. rewrite IH; [|intros j Hj; apply H1; lia|intros j Hj; apply H2; lia].
      destruct (H1 (S k) (le_n _)) as (-> & -> & ->). destruct (H2 k (Nat.lt_succ_diag_r k)) as [-> ->]. done.
  Qed.

  Lemma oJ_causal : jcausal oJ.
  Proof.
    intros k ρ ρ' H1 H2 [(A & U & Hi) Hs].
    assert (ost ρ k = ost ρ' k) as E by (by apply ost_causal).
    destruct (H1 k (le_n k)) as (_ & EΨ & EW). split.
    - exists A, U. by rewrite <-E, <-EΨ, <-EW.
    - destruct k as [|k]; [done|]. destruct (H2 k ltac:(lia)) as [El EX].
      rewrite <-E, <-(ost_causal k ρ ρ'), <-El, <-EX; [done| |].
      + intros j Hj. apply H1. lia.
      + intros j Hj. apply H2. lia.
  Qed.

  Lemma ost_oset ρ k w Ψ' : ost (oset ρ (S k) w Ψ') k = ost ρ k.
  Proof.
    apply ost_causal; [|intros j _; done]. intros j Hj. simpl. split; [done|].
    destruct (decide (j = S k)) as [->|]; [lia|done].
  Qed.

  Lemma ost_osx ρ k X' : ost (osx ρ k X') k = ost ρ k.
  Proof.
    apply ost_causal; [intros j _; done|]. intros j Hj. simpl. split; [done|]. by rewrite decide_False by lia.
  Qed.

  (** F2 in the soup: the real counter of a quiet end is at most its
      counter at the start of the quiet period. *)
  Definition hinv (k : nat) (ρ : orun) : Prop :=
    ∀ e j f h, quiet ρ j k e f → s_K (ost ρ k) !! e = Some h → fle h.(h_ctr) f.

  Lemma hinv_causal : jcausal hinv.
  Proof.
    intros k ρ ρ' H1 H2 Hh e j f h Hq HK.
    rewrite <-(ost_causal k ρ ρ' H1 H2) in HK.
    apply (Hh e j f h); [|done].
    destruct (Hq) as (Hjk & _). apply (quiet_causal ρ'); [| | |done].
    - intros m Hm. symmetry. apply H1. done.
    - intros m Hm. symmetry. apply H2. lia.
    - intros m Hm. split; symmetry; [apply H1; lia|apply H2; lia].
  Qed.

  (** The facts of the position k that F2 reads: the event is a step, and
      a receive brings ends new to the soup. *)
  Definition stepfact (k : nat) (ρ : orun) : Prop :=
    (∀ ev, or_l ρ k = Some ev → ∃ q0, istep (or_q ρ k) ev q0) ∧
    (∀ i o w, or_l ρ k = Some (EvOffer i (SRecv o w)) → ∀ p, p ∈ dom (or_X ρ k) →
       ech p ∉ (or_q ρ k).1 ∧ s_K (ost ρ k) !! p = None ∧ p ≠ o) ∧
    (∀ e h en, s_K (ost ρ k) !! e = Some h → or_Ψ ρ k !! e = Some en → fle h.(h_ctr) en.2.1).

  Lemma stepfact_causal k ρ ρ' : (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j ≤ k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) → stepfact k ρ → stepfact k ρ'.
  Proof.
    intros H1 H2 (Hs & Hr & Hv). destruct (H1 k (le_n k)) as (Eq & EΨ & _). destruct (H2 k (le_n k)) as [El EX].
    assert (ost ρ k = ost ρ' k) as Eo by (apply ost_causal; [done|intros j Hj; apply H2; lia]).
    split_and!.
    - intros ev Hl. rewrite <-Eq. apply Hs. by rewrite El.
    - intros i o w Hl e0 He0. rewrite <-Eq, <-Eo. apply (Hr i o w); [by rewrite El|by rewrite EX].
    - intros e h en. rewrite <-Eo, <-EΨ. apply Hv.
  Qed.

  (** F2 in the soup across one position. *)
  Lemma hinv_next k ρ : hinv k ρ → oJ (S k) ρ → stepfact k ρ → hinv (S k) ρ.
  Proof.
    intros Hh [_ [Hsu Hrx]] (Hst & Hrc & Hv) e j f h (Hjk & Hqs & Hres & Hsub) HK.
    destruct (decide (j = k)) as [->|Hne].
    - destruct Hqs as ((i & o & w & Hl) & _ & [(en & HX & ->)|(HX & Hns & en & HΨ & ->)]);
        rewrite (Hrx i o w Hl) in HK.
      + destruct (Hrc i o w Hl e (elem_of_dom_2 _ _ _ HX)) as (_ & HK0 & Hne).
        rewrite (krecv_eq _ i o w _ e en) in HK; [|by apply not_elem_of_dom|done|done].
        injection HK as <-. simpl. apply fle_refl.
      + assert (e ≠ o) as Heo by (intros ->; apply Hns; rewrite Hl; simpl; set_solver).
        destruct (krecv_le _ i o w _ e h HX Heo HK) as (h0 & H0 & L0).
        eapply fle_trans; [exact L0|]. exact (Hv e h0 en H0 HΨ).
    - assert (quiet ρ j k e f) as Hq.
      { split; [lia|]. split; [done|]. split.
        - intros m H1 H2. apply Hres; lia.
        - intros m H1 H2. apply Hsub; lia. }
      destruct (or_l ρ k) as [ev|] eqn:El; cbn [osuccK] in Hsu.
      + destruct (Hst ev eq_refl) as [q0 Hs0].
        assert (ech e ∈ (or_q ρ k).1) as HeC by (apply Hres; lia).
        assert (ech e ∉ ev_subj ev) as Hes by (specialize (Hsub k ltac:(lia) ltac:(lia)); by rewrite El in Hsub).
        destruct (kstep_le (or_q ρ k) ev q0 (s_K (ost ρ k)) (s_K (ost ρ (S k))) e h Hs0) as (h0 & H0 & L0); [| |done|exact HK|].
        * destruct Hsu as [Hτ|(i' & σ & Ψin & -> & EK)]; [by left|right].
          assert ((∃ o' w', σ = SRecv o' w') ∨ ∀ o' w', σ ≠ SRecv o' w') as [(o' & w' & ->)|Hnr].
          { destruct σ as [a b|a b|a|a b|a b|a]; [right|left; by exists a, b|right..]; intros ? ? ?; discriminate. }
          2:{ exists i', σ, Ψin. split_and!; [done|exact EK|]. intros o' w' E. by destruct (Hnr o' w'). }
          exists i', (SRecv o' w'), (or_X ρ k). split; [reflexivity|]. split; [exact (Hrx i' o' w' eq_refl)|].
          intros o'' w'' _ Hd. by destruct (Hrc i' o' w' eq_refl e Hd) as [? _].
        * exact HeC.
        * eapply fle_trans; [exact L0|]. exact (Hh e j f h0 Hq H0).
      + rewrite Hsu in HK. exact (Hh e j f h Hq HK).
  Qed.
  Context (Hg0 : g0spec g0) (Hg : gspec g).

  (** J at the next position from a successor that keeps the invariant. *)
  Lemma oJ_next k ρ K' A' U' : osuccX (ost ρ k) (or_l ρ k) (or_X ρ k) K' →
    oinv N T (or_Ψ ρ (S k)) (or_W ρ (S k)) (LFState (or_q ρ (S k)) K' (or_W ρ (S k))) A' U' → oJ (S k) ρ.
  Proof.
    intros Hs Hi. destruct (Hg (ost ρ k) (or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)))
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
  (** A send gives its payload environment, at the real counters ticked. *)
  Context (Hsnd : ∀ Ψ W a A U i o v q', oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SSend o v)) q' →
    ∃ Ψ' K' X', ooffer_x live (Some N) (s_q a).1 (SSend o v) Ψ W Ψ' W ∅ X' ∧ osuccK a (Some (EvOffer i (SSend o v))) K' ∧
      (∃ A' U', oinv N T Ψ' W (LFState q' K' W) A' U') ∧
      (∀ e en, X' !! e = Some en → ∃ h, s_K a !! e = Some h ∧ fle en.2.1 (ftick h.(h_ctr)) ∧
         (idle en.1.1 ∨ fle (Some 1) h.(h_ctr))) ∧
      ∀ e en, ech e ∈ (s_q a).1 → Ψ' !! e = Some en → ∃ h, s_K a !! e = Some h ∧ fle en.2.1 h.(h_ctr)).
  Context (Hoff : ∀ Ψ W a A U i σ q' Kc Ψ' W' X, oinv N T Ψ W a A U → istep (s_q a) (EvOffer i σ) q' →
    ooffer_x live (Some N) (s_q a).1 σ Ψ W Ψ' W' Kc X → (∀ o v, σ ≠ SSend o v) →
    ∃ K', osuccX a (Some (EvOffer i σ)) X K' ∧ ∃ A' U', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) K' W') A' U').
  (** The received ends are new to the soup. *)
  Context (Hfresh : ∀ Ψ W a A U i o w q' Ψ' W' Kc X, oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SRecv o w)) q' →
    ooffer_x live (Some N) (s_q a).1 (SRecv o w) Ψ W Ψ' W' Kc X →
    ∀ e, e ∈ dom X → ech e ∉ (s_q a).1 ∧ s_K a !! e = None ∧ e ≠ o).
  Context (H0 : ∀ q, erase q = p → ∃ K A U, oinv N T Ψ0 R (LFState q K R) A U).
  Context (HL : ∀ ρ, orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p ρ → ofair ρ →
    ∀ sk : nat → lfstate, (∀ k, s_q (sk k) = or_q ρ k) →
    (∀ k, ∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (sk k) A U) →
    (∀ k, osuccK (sk k) (or_l ρ k) (s_K (sk (S k)))) → rl1 ρ ∧ rl2 ρ).

  Lemma g_ex : ∃ g : oarg → own, gspec N T g.
  Proof.
    destruct (FC oarg own (λ x K', (∃ K', osuccX x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 K' ∧
      ∃ A U, oinv N T x.1.2 x.2 (LFState x.1.1.2 K' x.2) A U) →
      osuccX x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 K' ∧ ∃ A U, oinv N T x.1.2 x.2 (LFState x.1.1.2 K' x.2) A U)) as [g Hg];
      [|exists g; intros a l X q' Ψ' W'; exact (Hg (a, l, X, q', Ψ', W'))].
    intros [[[[[a l] X] q'] Ψ'] W']. simpl.
    destruct (EM (∃ K', osuccX a l X K' ∧ ∃ A U, oinv N T Ψ' W' (LFState q' K' W') A U)) as [(K' & H)|Hn].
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

  Lemma oinv_kview' Ψ W a A U : oinv N T Ψ W a A U →
    ∀ e h en, s_K a !! e = Some h → Ψ !! e = Some en → fle h.(h_ctr) en.2.1.
  Proof. intros (_ & _ & Hv & _) e h en H1 H2. exact (proj1 (proj2 (Hv e) h en H1 H2)). Qed.

  Lemma ost_eta g0 g ρ k : ost g0 g ρ k = LFState (or_q ρ k) (s_K (ost g0 g ρ k)) (or_W ρ k).
  Proof. by destruct k. Qed.

  Lemma osuccX_norecv a l X K' : osuccK a l K' → (∀ i o w, l ≠ Some (EvOffer i (SRecv o w))) → osuccX a l X K'.
  Proof. intros H Hn. split; [done|]. intros i o w E. by destruct (Hn i o w). Qed.

  (** Positions up to k of a run and of its change at S k agree. *)
  Lemma oset_agree ρ k w Ψ' : (∀ j, j ≤ k → or_q ρ j = or_q (oset ρ (S k) w Ψ') j ∧
      or_Ψ ρ j = or_Ψ (oset ρ (S k) w Ψ') j ∧ or_W ρ j = or_W (oset ρ (S k) w Ψ') j) ∧
    (∀ j, j < k → or_l ρ j = or_l (oset ρ (S k) w Ψ') j ∧ or_X ρ j = or_X (oset ρ (S k) w Ψ') j).
  Proof.
    split; intros j Hj; simpl; [|done]. split; [done|]. by rewrite !decide_False by lia.
  Qed.

  Lemma osx_agree ρ k X' : (∀ j, j ≤ k → or_q ρ j = or_q (osx ρ k X') j ∧
      or_Ψ ρ j = or_Ψ (osx ρ k X') j ∧ or_W ρ j = or_W (osx ρ k X') j) ∧
    (∀ j, j < k → or_l ρ j = or_l (osx ρ k X') j ∧ or_X ρ j = or_X (osx ρ k X') j).
  Proof. split; intros j Hj; simpl; [done|]. split; [done|]. by rewrite decide_False by lia. Qed.

  (** The invariant: the soup state, F2 in the soup at every position so
      far, and the step facts of the positions before. *)
  Definition oJc g0 g (k : nat) (ρ : orun) : Prop :=
    oJ N T g0 g k ρ ∧ (∀ k', k' ≤ k → hinv g0 g k' ρ) ∧ (∀ j, j < k → stepfact g0 g j ρ).

  Lemma oJc_causal g0 g : jcausal (oJc g0 g).
  Proof.
    intros k ρ ρ' H1 H2 (Ha & Hb & Hc). split_and!.
    - exact (oJ_causal N T g0 g k ρ ρ' H1 H2 Ha).
    - intros k' Hk'. apply (hinv_causal g0 g k' ρ); [intros j Hj; apply H1; lia|intros j Hj; apply H2; lia|by apply Hb].
    - intros j Hj. apply (stepfact_causal g0 g j ρ); [intros j' Hj'; apply H1; lia|intros j' Hj'; apply H2; lia|by apply Hc].
  Qed.

  (** The next position of the invariant from the parts that F2 reads. *)
  Lemma oJc_next g0 g k ρ ρ' :
    (∀ j, j ≤ k → or_q ρ j = or_q ρ' j ∧ or_Ψ ρ j = or_Ψ ρ' j ∧ or_W ρ j = or_W ρ' j) →
    (∀ j, j < k → or_l ρ j = or_l ρ' j ∧ or_X ρ j = or_X ρ' j) →
    (∀ k', k' ≤ k → hinv g0 g k' ρ) → (∀ j, j < k → stepfact g0 g j ρ) →
    oJ N T g0 g (S k) ρ' → stepfact g0 g k ρ' → oJc g0 g (S k) ρ'.
  Proof.
    intros H1 H2 Hh Hs HJ Hk.
    assert (∀ k', k' ≤ k → hinv g0 g k' ρ') as Hh'.
    { intros k' Hk'. apply (hinv_causal g0 g k' ρ); [intros j Hj; apply H1; lia|intros j Hj; apply H2; lia|by apply Hh]. }
    split_and!; [done| |].
    - intros k' Hk'. destruct (decide (k' = S k)) as [->|Hne]; [|apply Hh'; lia].
      eapply hinv_next; [apply Hh'; lia|exact HJ|exact Hk].
    - intros j Hj. destruct (decide (j = k)) as [->|Hne]; [done|].
      apply (stepfact_causal g0 g j ρ); [intros j' Hj'; apply H1; lia|intros j' Hj'; apply H2; lia|apply Hs; lia].
  Qed.

  Theorem runs_of_oinv : Runs live (Some N) T R Ψ0 p.
  Proof.
    destruct g0_ex as [g0 Hg0]. destruct g_ex as [g Hg].
    apply (runs_of_inv EM FC live (Some N) T R Ψ0 p (oJc g0 g) (oJc_causal g0 g)).
    - intros ρ Hp HΨ HW. split_and!.
      + split; [|done]. simpl. rewrite HΨ, HW. apply Hg0. by apply H0.
      + intros k' Hk' e j f h (Hj & _). lia.
      + intros j Hj. lia.
    - intros k ρ ev [[(A & U & Hi) _] [Hh Hsf]] Hl Hst Hd. rewrite <-(ost_q g0 g ρ k) in Hst |- *.
      destruct (Hτ _ _ _ _ _ _ _ Hi Hst Hd) as (w & Ψ' & K' & Hc & Hw & Hs & A' & U' & Hi').
      exists w, Ψ'. split_and!; [done|done| |].
      + exact (oinv_pm N T _ _ _ _ _ Hi').
      + apply (oJc_next g0 g k ρ); [apply oset_agree|apply oset_agree|done|done| |].
        * apply (oJ_next N T g0 g Hg k _ K' A' U').
          -- rewrite ost_oset. simpl. rewrite Hl. apply osuccX_norecv; [exact Hs|].
             intros i o w' E. injection E as ->. destruct Hst as [_ Hτ']. inversion Hτ'.
          -- simpl. rewrite !decide_True by done. exact Hi'.
        * split_and!.
          -- intros ev' Hl'. simpl in Hl'. rewrite Hl in Hl'. injection Hl' as <-. exists (or_q ρ (S k)).
             simpl. rewrite ost_q in Hst. by destruct Hst as [Hst _].
          -- intros i o w' Hl'. simpl in Hl'. rewrite Hl in Hl'. injection Hl' as ->. destruct Hst as [_ Hτ']. inversion Hτ'.
          -- intros e0 h0 en0 H1 H2. rewrite ost_oset in H1. simpl in H2. rewrite ?decide_False in H2 by lia. exact (oinv_kview' _ _ _ _ _ Hi e0 h0 en0 H1 H2).
    - intros k ρ i o v [[(A & U & Hi) _] [Hh Hsf]] Hl Hst. rewrite <-(ost_q g0 g ρ k) in Hst |- *.
      destruct (Hsnd _ _ _ _ _ _ _ _ _ Hi Hst) as (Ψ' & K' & X' & Ho & Hs & (A' & U' & Hi') & HX' & HΨ').
      exists Ψ', X'. split_and!; [done| | |].
      + exact (oinv_pm N T _ _ _ _ _ Hi').
      + apply (oJc_next g0 g k ρ); [| |done|done| |].
        * intros j Hj. simpl. split; [done|]. by rewrite !decide_False by lia.
        * intros j Hj. simpl. split; [done|]. by rewrite decide_False by lia.
        * apply (oJ_next N T g0 g Hg k _ K' A' U').
          -- rewrite ost_oset, ost_osx. simpl. rewrite Hl. apply osuccX_norecv; [exact Hs|].
             intros i' o' w' E. discriminate.
          -- simpl. rewrite !decide_True by done. exact Hi'.
        * split_and!.
          -- intros ev' Hl'. simpl in Hl'. rewrite Hl in Hl'. injection Hl' as <-. exists (or_q ρ (S k)).
             simpl. rewrite <-(ost_q g0 g ρ k). exact Hst.
          -- intros i' o' w' Hl'. simpl in Hl'. rewrite Hl in Hl'. discriminate.
          -- intros e0 h0 en0 H1 H2. rewrite ost_oset, ost_osx in H1. simpl in H2. rewrite ?decide_False in H2 by lia. exact (oinv_kview' _ _ _ _ _ Hi e0 h0 en0 H1 H2).
      + intros i' o' v' e j f Hl' Hq. simpl in Hl'. rewrite Hl in Hl'.
        injection Hl' as <- <- <-.
        assert (quiet ρ j k e f) as Hq'.
        { apply (quiet_causal (osx ρ k X')); [intros m _; done|intros m _; done| |done].
          intros m Hm. simpl. split; [done|]. by rewrite decide_False by lia. }
        pose proof (Hh k (le_n k)) as Hk. split.
        * intros He en' HXk. simpl in HXk. rewrite decide_True in HXk by done.
          destruct (HX' e en' HXk) as (h & Hh0 & L & Hsp). pose proof (Hk e j f h Hq' Hh0) as Lf. split.
          -- eapply fle_trans; [exact L|]. apply fle_ftick. exact Lf.
          -- destruct Hsp as [Hid|Hsp]; [by left|right]. exact (fle_trans _ _ _ Hsp Lf).
        * intros He en' HΨk. pose proof Hq' as (Hjk & _ & Hres & _).
          destruct (HΨ' e en' ltac:(rewrite ost_q; apply Hres; lia) HΨk) as (h & Hh0 & L).
          eapply fle_trans; [exact L|]. exact (Hk e j f h Hq' Hh0).
    - intros k ρ i σ q' Kc w [[(A & U & Hi) _] [Hh Hsf]] Hl Hst Hq Ho Hns. rewrite <-(ost_q g0 g ρ k) in Hst, Ho.
      destruct (Hoff _ _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho Hns) as (K' & Hs & A' & U' & Hi').
      apply (oJc_next g0 g k ρ); [apply oset_agree|apply oset_agree|done|done| |].
      + apply (oJ_next N T g0 g Hg k _ K' A' U').
        * rewrite ost_oset. simpl. by rewrite Hl.
        * simpl. rewrite !decide_True by done. by rewrite Hq.
      + split_and!.
        * intros ev' Hl'. simpl in Hl'. rewrite Hl in Hl'. injection Hl' as <-. exists q'. simpl. by rewrite ost_q in Hst.
        * intros i' o' w' Hl' e He. simpl in Hl', He |- *. rewrite Hl in Hl'. injection Hl' as -> ->.
          rewrite ost_oset. rewrite <-(ost_q g0 g ρ k). exact (Hfresh _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho e He).
        * intros e0 h0 en0 H1 H2. rewrite ost_oset in H1. simpl in H2. rewrite ?decide_False in H2 by lia. exact (oinv_kview' _ _ _ _ _ Hi e0 h0 en0 H1 H2).
    - intros k ρ [[(A & U & Hi) _] [Hh Hsf]] _ Hq Hl HΨ.
      apply (oJc_next g0 g k ρ); [apply oset_agree|apply oset_agree|done|done| |].
      + apply (oJ_next N T g0 g Hg k _ (s_K (ost g0 g ρ k)) A U).
        * rewrite ost_oset. simpl. rewrite Hl. split; [done|]. intros i o w E. discriminate.
        * simpl. rewrite !decide_True by done. rewrite Hq, HΨ. by rewrite <-ost_eta.
      + split_and!.
        * intros ev' Hl'. simpl in Hl'. rewrite Hl in Hl'. discriminate.
        * intros i' o' w' Hl'. simpl in Hl'. rewrite Hl in Hl'. discriminate.
        * intros e0 h0 en0 H1 H2. rewrite ost_oset in H1. simpl in H2. rewrite ?decide_False in H2 by lia. exact (oinv_kview' _ _ _ _ _ Hi e0 h0 en0 H1 H2).
    - intros k ρ w [[(A & U & Hi) Hs] [Hh Hsf]] Hw.
      rewrite ost_eta in Hi. cbn [oset or_q or_Ψ or_W] in Hi. rewrite !decide_True in Hi by done.
      rewrite ost_oset in Hs. cbn [oset OpenRun.or_l or_X] in Hs.
      apply (oJc_next g0 g k (oset ρ (S k) w (or_Ψ ρ (S k))) ρ).
      + intros j Hj. simpl. split; [done|]. by rewrite !decide_False by lia.
      + intros j Hj. done.
      + intros k' Hk'. apply Hh. lia.
      + intros j Hj. apply Hsf. lia.
      + apply (oJ_next N T g0 g Hg k ρ _ A U Hs). exact (oinv_wext _ _ _ _ _ _ _ _ _ Hw Hi).
      + apply (stepfact_causal g0 g k (oset ρ (S k) w (or_Ψ ρ (S k)))); [| |apply Hsf; lia].
        * intros j Hj. simpl. split; [done|]. by rewrite !decide_False by lia.
        * intros j Hj. done.
    - intros ρ Hρ Hf HJ. apply (HL ρ Hρ Hf (ost g0 g ρ)).
      + apply ost_q.
      + intros k. apply HJ.
      + intros k. apply (osuccX_K _ _ (or_X ρ k)), (HJ (S k)).
  Qed.
End assemble.
