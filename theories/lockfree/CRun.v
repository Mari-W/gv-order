(** * P-Connect runs, the side histories and the run invariant (P_LF v2, stage 3, items 2c and 4)

    A side history is the list of the side's positions so far, each with
    its configuration, event, interface and world ([spos]). The side's
    open run prefix [hrun H q Ψ W] repeats the current position (q, Ψ, W)
    after the history. [hok] says the prefix is a prefix of an open run of
    the side following its policy from the world of its first position
    (the composite's world at the side's first event, so the policy
    answers at the world the composite has reached).

    One composite position appends the side records of [comp] or of
    [jinvk_env_offer] to the histories ([hpush]); [hok_chain] keeps [hok],
    the policy's choice read at the extended prefix (causality makes it
    independent of the repeated tail). The run invariant [cinv] collects
    [jinvk], the sides' P, [pfree] and [hok] of both histories, and
    [runs_of_seq] (lockfree/RunsSeq.v) turns it into [Runs] of the
    composite, given (L1) and (L2) for the fair runs that carry a state
    sequence ([plf_connect_runs_of]). *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.OpenPolicy lockfree.CPm lockfree.CKc lockfree.CComp
  relation.ExProp lockfree.RunsOf lockfree.RunsSeq.

Local Ltac tss := timeout 20 set_solver.

(** ** Side histories *)

(** A position also records the payload environment of its event (F2). *)
Inductive spos := SPos (q : config) (ev : event) (Ψ : menv) (W : world) (X : menv).
Definition sp_q (e : spos) : config := match e with SPos q _ _ _ _ => q end.
Definition sp_ev (e : spos) : event := match e with SPos _ ev _ _ _ => ev end.
Definition sp_Ψ (e : spos) : menv := match e with SPos _ _ Ψ _ _ => Ψ end.
Definition sp_W (e : spos) : world := match e with SPos _ _ _ W _ => W end.
Definition sp_X (e : spos) : menv := match e with SPos _ _ _ _ X => X end.

Definition hrun (H : list spos) (q : config) (Ψ : menv) (W : world) : orun :=
  ORun (λ i, match H !! i with Some e => sp_q e | None => q end)
       (λ i, match H !! i with Some e => Some (sp_ev e) | None => None end)
       (λ i, match H !! i with Some e => sp_Ψ e | None => Ψ end)
       (λ i, match H !! i with Some e => sp_W e | None => W end)
       (λ i, match H !! i with Some e => sp_X e | None => ∅ end).

(** The world of the first position. *)
Definition hR (H : list spos) (W : world) : world := match H with [] => W | e :: _ => sp_W e end.

Lemma hR_snoc H e W W1 : sp_W e = W → hR (H ++ [e]) W1 = hR H W.
Proof. intros <-. by destruct H. Qed.

Local Ltac hs := cbn [or_q or_Ψ or_W OpenRun.or_l or_X hrun sp_q sp_Ψ sp_W sp_ev sp_X].

Section hrun.
  Context (H : list spos) (e : spos) (q1 : config) (Ψ1 : menv) (W1 : world).

  Lemma hrun_snoc_q i : i ≤ length H → or_q (hrun (H ++ [e]) q1 Ψ1 W1) i = or_q (hrun H (sp_q e) (sp_Ψ e) (sp_W e)) i.
  Proof.
    intros Hi. hs. destruct (decide (i < length H)).
    - rewrite lookup_app_l by done. destruct (H !! i) eqn:E; [done|apply lookup_ge_None in E; lia].
    - rewrite lookup_app_r by lia. rewrite (lookup_ge_None_2 H i) by lia.
      by replace (i - length H) with 0 by lia.
  Qed.

  Lemma hrun_snoc_Ψ i : i ≤ length H → or_Ψ (hrun (H ++ [e]) q1 Ψ1 W1) i = or_Ψ (hrun H (sp_q e) (sp_Ψ e) (sp_W e)) i.
  Proof.
    intros Hi. hs. destruct (decide (i < length H)).
    - rewrite lookup_app_l by done. destruct (H !! i) eqn:E; [done|apply lookup_ge_None in E; lia].
    - rewrite lookup_app_r by lia. rewrite (lookup_ge_None_2 H i) by lia.
      by replace (i - length H) with 0 by lia.
  Qed.

  Lemma hrun_snoc_W i : i ≤ length H → or_W (hrun (H ++ [e]) q1 Ψ1 W1) i = or_W (hrun H (sp_q e) (sp_Ψ e) (sp_W e)) i.
  Proof.
    intros Hi. hs. destruct (decide (i < length H)).
    - rewrite lookup_app_l by done. destruct (H !! i) eqn:E; [done|apply lookup_ge_None in E; lia].
    - rewrite lookup_app_r by lia. rewrite (lookup_ge_None_2 H i) by lia.
      by replace (i - length H) with 0 by lia.
  Qed.

  Lemma hrun_snoc_l i : i < length H → OpenRun.or_l (hrun (H ++ [e]) q1 Ψ1 W1) i = OpenRun.or_l (hrun H (sp_q e) (sp_Ψ e) (sp_W e)) i.
  Proof. intros Hi. hs. rewrite lookup_app_l by done. destruct (H !! i) eqn:E; [done|apply lookup_ge_None in E; lia]. Qed.

  Lemma hrun_snoc_X i : i < length H → or_X (hrun (H ++ [e]) q1 Ψ1 W1) i = or_X (hrun H (sp_q e) (sp_Ψ e) (sp_W e)) i.
  Proof. intros Hi. hs. rewrite lookup_app_l by done. destruct (H !! i) eqn:E; [done|apply lookup_ge_None in E; lia]. Qed.
  Lemma hrun_len_X : or_X (hrun (H ++ [e]) q1 Ψ1 W1) (length H) = sp_X e.
  Proof. hs. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.

  Lemma hrun_len_l : OpenRun.or_l (hrun (H ++ [e]) q1 Ψ1 W1) (length H) = Some (sp_ev e).
  Proof. hs. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.
  Lemma hrun_len_q : or_q (hrun (H ++ [e]) q1 Ψ1 W1) (length H) = sp_q e.
  Proof. hs. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.
  Lemma hrun_len_Ψ : or_Ψ (hrun (H ++ [e]) q1 Ψ1 W1) (length H) = sp_Ψ e.
  Proof. hs. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.
  Lemma hrun_len_W : or_W (hrun (H ++ [e]) q1 Ψ1 W1) (length H) = sp_W e.
  Proof. hs. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.

  Lemma hrun_S_q : or_q (hrun (H ++ [e]) q1 Ψ1 W1) (S (length H)) = q1.
  Proof. hs. rewrite lookup_ge_None_2; [done|]. rewrite length_app. simpl. lia. Qed.
  Lemma hrun_S_Ψ : or_Ψ (hrun (H ++ [e]) q1 Ψ1 W1) (S (length H)) = Ψ1.
  Proof. hs. rewrite lookup_ge_None_2; [done|]. rewrite length_app. simpl. lia. Qed.
  Lemma hrun_S_W : or_W (hrun (H ++ [e]) q1 Ψ1 W1) (S (length H)) = W1.
  Proof. hs. rewrite lookup_ge_None_2; [done|]. rewrite length_app. simpl. lia. Qed.
End hrun.

(** Two prefixes with one history agree before its end. *)
Lemma hrun_oagree H q Ψ Ψ' W W' k : k < length H → oagree (hrun H q Ψ W) (hrun H q Ψ' W') k.
Proof.
  intros Hk. split_and!; intros j Hj; simpl; [done|done| | |done].
  - destruct (H !! j) eqn:E; [done|]. apply lookup_ge_None in E. lia.
  - destruct (H !! j) eqn:E; [done|]. apply lookup_ge_None in E. lia.
Qed.

(** A position of an open run depends on the prefix only, and its next
    world may grow. *)
Lemma ostep_agree κ N A ρ ρ' k : pcausal A → oagree ρ ρ' k → or_Ψ ρ (S k) = or_Ψ ρ' (S k) →
  wext (or_W ρ (S k)) (or_W ρ' (S k)) → ostep κ N A ρ k → ostep κ N A ρ' k.
Proof.
  intros Hc Hag EΨ HW Hs. pose proof Hag as (Hq & Hl & HΨ & HWa & HX).
  destruct Hs as [(ev & w & H1 & H2 & H3 & H4 & H5)|[(i & σ & q' & K & w & H1 & H2 & H3 & H4 & H5 & H6)|(H1 & H2 & H3 & H4 & H5)]].
  - left. exists ev, w. rewrite <-(Hl k), <-(Hq k), <-(Hq (S k)), <-(HΨ k), <-EΨ by lia. split_and!; try done.
    + eapply Hc; [exact Hag|exact H4].
    + eapply wext_trans; [exact H5|exact HW].
  - right. left. exists i, σ, q', K, w. rewrite <-(Hl k), <-(Hq k), <-(Hq (S k)), <-(HΨ k), <-(HWa k), <-(HX k), <-EΨ by lia.
    split_and!; try done.
    + eapply wext_trans; [exact H5|exact HW].
    + intros o v Eσ. eapply Hc; [exact Hag|exact (H6 o v Eσ)].
  - right. right. rewrite <-(Hl k), <-(Hq k), <-(Hq (S k)), <-(HΨ k), <-(HWa k), <-EΨ by lia.
    split_and!; try done. eapply wext_trans; [exact H5|exact HW].
Qed.

Section side.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p : proc) (Af : world → policy).

  (** The history is a prefix of an open run of p over Ψ0 following the
      policy of its first world; the current position sits at W. *)
  Definition hok (H : list spos) (q : config) (Ψ : menv) (W : world) : Prop :=
    wext R (hR H W) ∧ erase (or_q (hrun H q Ψ W) 0) = p ∧ or_Ψ (hrun H q Ψ W) 0 = Ψ0 ∧
    ∀ j, j < length H → wext (or_W (hrun H q Ψ W) j) (or_W (hrun H q Ψ W) (S j)) ∧
      ostep κ N (Af (hR H W)) (hrun H q Ψ W) j.

  Context (HAc : ∀ R', wext R R' → pcausal (Af R')).

  Lemma hok_mono H q Ψ W W' : hok H q Ψ W → wext W W' → hok H q Ψ W'.
  Proof.
    intros (HR & H0 & HΨ0 & Hs) HW.
    unfold hok.
    assert (∀ j, wext (or_W (hrun H q Ψ W) j) (or_W (hrun H q Ψ W') j)) as HWj.
    { intros j. simpl. destruct (H !! j); [apply wext_refl|done]. }
    assert (hR H W' = hR H W ∨ (H = [] ∧ hR H W' = W' ∧ hR H W = W)) as EhR by (destruct H; [right|left]; done).
    destruct H as [|e H'].
    - split_and!; simpl in *; [by eapply wext_trans|done|done|intros j Hj; simpl in Hj; lia].
    - split_and!; [done|done|done|]. intros j Hj. destruct (Hs j Hj) as [Hw Hst]. split.
      + eapply wext_trans; [|apply HWj]. assert (or_W (hrun (e :: H') q Ψ W') j = or_W (hrun (e :: H') q Ψ W) j) as ->.
        { simpl. destruct ((e :: H') !! j) eqn:E; [done|]. apply lookup_ge_None in E. lia. }
        done.
      + simpl hR in *. apply (ostep_agree κ N _ (hrun (e :: H') q Ψ W)); [by apply HAc|by apply hrun_oagree| |apply HWj|done].
        simpl. by destruct ((e :: H') !! S j).
  Qed.

  Lemma hok_snoc H q Ψ W ev X q1 Ψ1 W1 :
    hok H q Ψ W → wext W W1 →
    ostep κ N (Af (hR H W)) (hrun (H ++ [SPos q ev Ψ W X]) q1 Ψ1 W1) (length H) →
    hok (H ++ [SPos q ev Ψ W X]) q1 Ψ1 W1.
  Proof.
    intros (HR & H0 & HΨ0 & Hs) HW Hst.
    unfold hok.
    rewrite (hR_snoc H (SPos q ev Ψ W X) W W1 eq_refl).
    split_and!; [done| | |].
    - rewrite hrun_snoc_q by lia. exact H0.
    - rewrite hrun_snoc_Ψ by lia. exact HΨ0.
    - intros j Hj. rewrite length_app in Hj. simpl in Hj. destruct (decide (j < length H)) as [Hlt|Hge].
      + destruct (Hs j Hlt) as [Hw Hsj]. split.
        * rewrite !hrun_snoc_W by lia. exact Hw.
        * apply (ostep_agree κ N _ (hrun H q Ψ W)); [by apply HAc| | | |done].
          -- split_and!; intros i Hi; [rewrite hrun_snoc_q by lia|rewrite hrun_snoc_l by lia|rewrite hrun_snoc_Ψ by lia|rewrite hrun_snoc_W by lia|rewrite hrun_snoc_X by lia]; done.
          -- rewrite hrun_snoc_Ψ by lia. done.
          -- rewrite hrun_snoc_W by lia. apply wext_refl.
      + assert (j = length H) as -> by lia. split; [|done].
        rewrite hrun_len_W, hrun_S_W. exact HW.
  Qed.

  (** One side position from a record. *)
  Lemma ostep_rtau H q Ψ W ea X q1 w Ψ1 W1 : pcausal (Af (hR H W)) →
    istep q ea q1 → ev_tau ea → ctau (Some N) q.1 ea Ψ Ψ1 →
    Af (hR H W) (length H) (hrun (H ++ [SPos q ea Ψ W X]) q1 Ψ1 w) w Ψ1 → wext w W1 →
    ostep κ N (Af (hR H W)) (hrun (H ++ [SPos q ea Ψ W X]) q1 Ψ1 W1) (length H).
  Proof.
    intros Hc Hs Hτ Hct HA Hw. left. exists ea, w.
    rewrite hrun_len_l, hrun_len_q, hrun_S_q, hrun_len_Ψ, hrun_S_Ψ, hrun_S_W. cbn [sp_q sp_Ψ sp_W sp_ev].
    split; [done|]. split; [by split|]. split; [done|]. split; [|done].
    eapply Hc; [|exact HA]. apply hrun_oagree. rewrite length_app. simpl. lia.
  Qed.

  Lemma ostep_rsend H q Ψ W i o v X q1 Ψ1 W1 : pcausal (Af (hR H W)) →
    istep q (EvOffer i (SSend o v)) q1 → ooffer_x κ N q.1 (SSend o v) Ψ W Ψ1 W ∅ X →
    Af (hR H W) (length H) (hrun (H ++ [SPos q (EvOffer i (SSend o v)) Ψ W X]) q1 Ψ1 W) W Ψ1 → wext W W1 →
    ostep κ N (Af (hR H W)) (hrun (H ++ [SPos q (EvOffer i (SSend o v)) Ψ W X]) q1 Ψ1 W1) (length H).
  Proof.
    intros Hc Hs Ho HA Hw. right. left. exists i, (SSend o v), q1, ∅, W.
    rewrite hrun_len_l, hrun_len_q, hrun_S_q, hrun_len_Ψ, hrun_S_Ψ, hrun_len_W, hrun_S_W, hrun_len_X. cbn [sp_q sp_Ψ sp_W sp_ev sp_X].
    split; [done|]. split; [done|]. split; [by rewrite cfg_union_empty|]. split; [done|]. split; [done|]. intros o' v' _.
    eapply Hc; [|exact HA]. apply hrun_oagree. rewrite length_app. simpl. lia.
  Qed.

  Lemma ostep_roff H q Ψ W i σ X q1 Ψ1 W' W1 :
    soffer_x κ N q Ψ W i σ q1 Ψ1 W' X → (∀ o v, σ ≠ SSend o v) → wext W' W1 →
    ostep κ N (Af (hR H W)) (hrun (H ++ [SPos q (EvOffer i σ) Ψ W X]) q1 Ψ1 W1) (length H).
  Proof.
    intros (q0 & K & Hs & -> & Ho) Hns Hw. right. left. exists i, σ, q0, K, W'.
    rewrite hrun_len_l, hrun_len_q, hrun_S_q, hrun_len_Ψ, hrun_S_Ψ, hrun_len_W, hrun_S_W, hrun_len_X. cbn [sp_q sp_Ψ sp_W sp_ev sp_X].
    split; [done|]. split; [done|]. split; [done|]. split; [done|]. split; [done|]. intros o v Eσ. by destruct (Hns o v).
  Qed.

  (** ** Records into the history *)

  (** The payload environments xs go with the records. *)
  Fixpoint hpush (W : world) (H : list spos) (q : config) (Ψ : menv) (rs : list srec) (xs : list menv) : list spos :=
    match rs with
    | [] => H
    | r :: rs' => hpush W (H ++ [SPos q (rev_ev r) Ψ W (default ∅ (head xs))]) (rq r) (rΨ r) rs' (tail xs)
    end.

  (** The side's state after the records. *)
  Fixpoint hend (q : config) (Ψ : menv) (rs : list srec) : config * menv :=
    match rs with [] => (q, Ψ) | r :: rs' => hend (rq r) (rΨ r) rs' end.

  Lemma schain_end W q Ψ rs q2 Ψ2 Ct Cs : schain κ N Ct Cs W q Ψ rs q2 Ψ2 → hend q Ψ rs = (q2, Ψ2).
  Proof.
    revert q Ψ. induction rs as [|r rs IH]; intros q Ψ Hc; simpl.
    - by destruct Hc as [-> ->].
    - destruct Hc as [_ Hc]. by apply IH.
  Qed.

  (** The threads of the records are threads of the side. *)
  Lemma srec_parts W q Ψ r Ct Cs : srec_ok κ N Ct Cs W q Ψ r → ev_parts (rev_ev r) ⊆ dom q.2.
  Proof.
    destruct r as [ea q1 w Ψ1|i o v X q1 Ψ1|i σ X q1 Ψ1]; cbn [srec_ok rev_ev]; intros Hr t Ht.
    - destruct Hr as (Hs & _). destruct (istep_parts_some _ _ _ t Hs Ht) as [? H]. by eapply elem_of_dom_2.
    - destruct Hr as (Hs & _). destruct (istep_parts_some _ _ _ t Hs Ht) as [? H]. by eapply elem_of_dom_2.
    - destruct Hr as (_ & q0 & K & Hs & _ & _). destruct (istep_parts_some _ _ _ t Hs Ht) as [? H]. by eapply elem_of_dom_2.
  Qed.

  Lemma rparts_off W q Ψ rs q2 Ψ2 Ct Cs : Forall roff rs → schain κ N Ct Cs W q Ψ rs q2 Ψ2 → rparts rs ⊆ dom q.2.
  Proof.
    intros Hf. revert q Ψ. induction Hf as [|r rs Hr Hf IH]; intros q Ψ Hc; [simpl; set_solver|].
    destruct r as [| |i σ X q1 Ψ1]; try done. destruct Hc as [Hr1 Hc].
    pose proof (srec_parts W q Ψ _ Ct Cs Hr1) as H1.
    destruct Hr1 as [_ (q0 & K & Hs & -> & _)].
    pose proof (IH _ _ Hc) as H2. cbn [rq] in H2. simpl in H2. rewrite (offer_dom _ _ _ _ Hs) in H2.
    cbn [rparts foldr]. cbn [rparts] in H2. set_solver.
  Qed.

  Lemma rparts_dom W w q Ψ rs q2 Ψ2 Ct Cs : schain κ N Ct Cs W q Ψ rs q2 Ψ2 → cshape w rs → rparts rs ⊆ dom q.2.
  Proof.
    intros Hc [Hf|[(r & -> & _)|(i & o & v & X & q1 & Ψ1 & rs' & -> & Hf)]].
    - by eapply rparts_off.
    - destruct Hc as [Hr _]. pose proof (srec_parts W q Ψ _ Ct Cs Hr). cbn [rparts foldr]. set_solver.
    - destruct Hc as [Hr Hc]. pose proof (srec_parts W q Ψ _ Ct Cs Hr) as H1.
      destruct Hr as (Hs & _). pose proof (rparts_off W q1 Ψ1 rs' q2 Ψ2 Ct Cs Hf Hc) as H2.
      rewrite (offer_dom _ _ _ _ Hs) in H2. cbn [rparts foldr]. cbn [rparts] in H2. set_solver.
  Qed.

  (** The side's choices at the next position of its history. *)
  Definition ctp (H : list spos) (W : world) (q : config) (Ψ : menv) (ea : event) (q1 : config) (w : world) (Ψ1 : menv) : Prop :=
    Af (hR H W) (length H) (hrun (H ++ [SPos q ea Ψ W ∅]) q1 Ψ1 w) w Ψ1 ∧ ∀ n, Pm κ (Some N) n w Ψ1 T (erase q1).
  (** At a send the policy also chooses the payload environment X. *)
  Definition csp (H : list spos) (W : world) (q : config) (Ψ : menv) (i : nat) (o : cend) (v : expr) (X : menv) (q1 : config) (Ψ1 : menv) : Prop :=
    Af (hR H W) (length H) (hrun (H ++ [SPos q (EvOffer i (SSend o v)) Ψ W X]) q1 Ψ1 W) W Ψ1 ∧
    ∀ n, Pm κ (Some N) n W Ψ1 T (erase q1).

  Lemma hok_off H q Ψ W rs q2 Ψ2 Ct Cs :
    Forall roff rs → hok H q Ψ W → schain κ N Ct Cs W q Ψ rs q2 Ψ2 → hok (hpush W H q Ψ rs (map rX rs)) q2 Ψ2 W.
  Proof.
    intros Hf. revert H q Ψ. induction Hf as [|r rs Hr Hf IH]; intros H q Ψ Hh Hc.
    - by destruct Hc as [-> ->].
    - destruct r as [| |i σ X q1 Ψ1]; try done. destruct Hc as [[Hns HX] Hc].
      apply (IH (H ++ [SPos q (EvOffer i σ) Ψ W X]) q1 Ψ1); [|done].
      apply hok_snoc; [done|apply wext_refl|].
      apply (ostep_roff H q Ψ W i σ X q1 Ψ1 W W HX Hns (wext_refl _)).
  Qed.

  Lemma hok_chain H q Ψ W w rs q2 Ψ2 W1 :
    hok H q Ψ W → schain κ N (ctp H W) (csp H W) W q Ψ rs q2 Ψ2 → cshape w rs → wext W w → wext w W1 →
    hok (hpush W H q Ψ rs (map rX rs)) q2 Ψ2 W1.
  Proof.
    intros Hh Hc Hsh HWw Hw1. pose proof (wext_trans _ _ _ HWw Hw1) as HW1.
    assert (pcausal (Af (hR H W))) as Hca by (apply HAc, Hh).
    destruct Hsh as [Hf|[(r & -> & Hr)|(i & o & v & X & q1 & Ψ1 & rs' & -> & Hf)]].
    - eapply hok_mono; [|exact HW1]. exact (hok_off H q Ψ W rs q2 Ψ2 _ _ Hf Hh Hc).
    - destruct Hc as [Hok [-> ->]]. destruct r as [ea q1 w' Ψ1|i o v X q1 Ψ1|i σ X q1 Ψ1]; simpl in Hr |- *.
      + subst w'. destruct Hok as (Hs & Hτ & Hct & _ & HA & _). apply hok_snoc; [done|done|].
        by apply (ostep_rtau H q Ψ W ea ∅ q1 w Ψ1 W1).
      + destruct Hok as (Hs & HoX & HA & _). apply hok_snoc; [done|done|].
        by apply (ostep_rsend H q Ψ W i o v X q1 Ψ1 W1).
      + destruct Hok as (Hns & HX). apply hok_snoc; [done|done|].
        exact (ostep_roff H q Ψ W i σ X q1 Ψ1 W W1 HX Hns HW1).
    - destruct Hc as [(Hs & HoX & HA & _) Hc].
      pose proof (hok_off (H ++ [SPos q (EvOffer i (SSend o v)) Ψ W X]) q1 Ψ1 W rs' q2 Ψ2 (ctp H W) (csp H W) Hf) as Hxs.
      simpl. eapply hok_mono; [|exact HW1]. apply Hxs; [|exact Hc].
      apply hok_snoc; [done|apply wext_refl|].
      apply (ostep_rsend H q Ψ W i o v X q1 Ψ1 W); try done. apply wext_refl.
  Qed.

  (** P and pfree along the records. *)
  Lemma pm_off W q Ψ rs q2 Ψ2 Ct Cs :
    Forall roff rs → (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → schain κ N Ct Cs W q Ψ rs q2 Ψ2 →
    ∀ n, Pm κ (Some N) n W Ψ2 T (erase q2).
  Proof.
    intros Hf. revert q Ψ. induction Hf as [|r rs Hr Hf IH]; intros q Ψ HP Hc.
    - by destruct Hc as [-> ->].
    - destruct r as [| |i σ X q1 Ψ1]; try done. destruct Hc as [[Hns (q0 & K & Hs & -> & Ho)] Hc].
      apply (IH _ _ (pm_after_offer κ N T W Ψ q i σ q0 Ψ1 W K HP Hs (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ Ho) Hns) Hc).
  Qed.

  Lemma pm_chain H W w q Ψ rs q2 Ψ2 :
    (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → schain κ N (ctp H W) (csp H W) W q Ψ rs q2 Ψ2 → cshape w rs → wext W w →
    ∀ n, Pm κ (Some N) n w Ψ2 T (erase q2).
  Proof.
    intros HP Hc Hsh HWw.
    destruct Hsh as [Hf|[(r & -> & Hr)|(i & o & v & X & q1 & Ψ1 & rs' & -> & Hf)]].
    - intros n. eapply Pm_mono; [exact HWw|]. by apply (pm_off W q Ψ rs q2 Ψ2 (ctp H W) (csp H W)).
    - destruct Hc as [Hok [-> ->]]. destruct r as [ea q1 w' Ψ1|i o v X q1 Ψ1|i σ X q1 Ψ1]; simpl in Hr |- *.
      + subst w'. by destruct Hok as (_ & _ & _ & _ & _ & HP').
      + destruct Hok as (_ & _ & _ & HP'). intros n. eapply Pm_mono; [exact HWw|apply HP'].
      + destruct Hok as (Hns & (q0 & K & Hs & -> & Ho)). intros n. eapply Pm_mono; [exact HWw|].
        apply (pm_after_offer κ N T W Ψ q i σ q0 Ψ1 W K HP Hs (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ Ho) Hns).
    - destruct Hc as [(Hs & Ho & _ & HP1) Hc]. intros n. eapply Pm_mono; [exact HWw|].
      by apply (pm_off W q1 Ψ1 rs' q2 Ψ2 (ctp H W) (csp H W)).
  Qed.

  Lemma pfree_chain W q Ψ rs q2 Ψ2 Ct Cs :
    pfree (mproj Ψ) → schain κ N Ct Cs W q Ψ rs q2 Ψ2 → pfree (mproj Ψ2).
  Proof.
    revert q Ψ. induction rs as [|r rs IH]; intros q Ψ Hf Hc.
    - by destruct Hc as [_ ->].
    - destruct Hc as [Hr Hc]. apply (IH (rq r) (rΨ r)); [|exact Hc]. clear IH Hc. destruct r as [ea q1 w Ψ1|i o v X q1 Ψ1|i σ X q1 Ψ1]; cbn [srec_ok rq rΨ] in *.
      + destruct Hr as (_ & _ & Hct & _). by eapply pfree_ctau.
      + destruct Hr as (_ & Ho & _). eapply pfree_ooffer; [done|]. by eapply ooffer_x_ooffer.
      + destruct Hr as (_ & (q0 & K & _ & _ & Ho)). eapply pfree_ooffer; [done|]. by eapply ooffer_x_ooffer.
  Qed.

  (** ** The side's policy as the oracles of [comp] *)

  Context (HAt : ∀ R', wext R R' → ptotal κ N T (Af R')) (HAv : ∀ R', wext R R' → pvalid κ N T (Af R')).

  Lemma otau_of H q Ψ W : hok H q Ψ W → (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → otau N (ctp H W) W Ψ q.
  Proof.
    intros Hh HP ea q1 Hs Hτ Hfr. pose proof (proj1 Hh) as HR.
    set (ρ := hrun (H ++ [SPos q ea Ψ W ∅]) q1 Ψ W).
    assert (∀ n, Pm κ (Some N) n (or_W ρ (length H)) (or_Ψ ρ (length H)) T (erase (or_q ρ (length H)))) as HPρ.
    { unfold ρ. rewrite hrun_len_W, hrun_len_Ψ, hrun_len_q. exact HP. }
    destruct (proj1 (HAt _ HR (length H) ρ HPρ) ea) as (w & Ψ' & Hct & HA).
    { unfold ρ. by rewrite hrun_len_l. }
    { unfold ρ. rewrite hrun_len_q, hrun_S_q. by split. }
    { unfold ρ. rewrite hrun_S_q, hrun_len_Ψ. exact Hfr. }
    destruct (HAv _ HR (length H) ρ w Ψ' HPρ HA) as [Hw HP'].
    { left. exists ea. unfold ρ in *. rewrite hrun_len_l, hrun_len_q, hrun_S_q, hrun_len_Ψ in *. split; [done|]. split; [by split|done]. }
    unfold ρ in Hct, Hw, HP'. rewrite hrun_len_q, hrun_len_Ψ in Hct. rewrite hrun_len_W in Hw. rewrite hrun_S_q in HP'.
    exists w, Ψ'. split_and!; try done. split; [|done].
    eapply HAc; [done| |exact HA]. apply hrun_oagree. rewrite length_app. simpl. lia.
  Qed.

  Lemma osend_of H q Ψ W : hok H q Ψ W → (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → osend κ N T (csp H W) W Ψ q.
  Proof.
    intros Hh HP i o v q1 Hs. pose proof (proj1 Hh) as HR.
    set (ρ := hrun (H ++ [SPos q (EvOffer i (SSend o v)) Ψ W ∅]) q1 Ψ W).
    assert (∀ n, Pm κ (Some N) n (or_W ρ (length H)) (or_Ψ ρ (length H)) T (erase (or_q ρ (length H)))) as HPρ.
    { unfold ρ. rewrite hrun_len_W, hrun_len_Ψ, hrun_len_q. exact HP. }
    destruct (proj2 (HAt _ HR (length H) ρ HPρ) i o v) as (Ψ' & X' & Ho & HA).
    { unfold ρ. by rewrite hrun_len_l. }
    { unfold ρ. by rewrite hrun_len_q, hrun_S_q. }
    destruct (HAv _ HR (length H) (osx ρ (length H) X') (or_W ρ (length H)) Ψ' HPρ HA) as [_ HP'].
    { right. exists i, o, v. unfold ρ in *. cbn [osx or_q OpenRun.or_l or_Ψ or_W].
      rewrite hrun_len_l, hrun_len_q, hrun_S_q, hrun_len_Ψ, hrun_len_W in *. split_and!; try done.
      by eapply ooffer_x_ooffer. }
    unfold ρ in Ho, HP', HA. rewrite hrun_len_q, hrun_len_Ψ, hrun_len_W in Ho. cbn [osx or_q or_W] in HP'.
    rewrite hrun_S_q, hrun_len_W in HP'. rewrite hrun_len_W in HA.
    exists Ψ', X'. split; [done|]. split; [done|]. split; [|done].
    eapply HAc; [done| |exact HA]. split_and!; intros j Hj; cbn [osx or_q OpenRun.or_l or_Ψ or_W or_X].
    - destruct (decide (j = S (length H))) as [->|Hne]; [by rewrite !hrun_S_q|].
      rewrite !hrun_snoc_q by lia. done.
    - destruct (decide (j = length H)) as [->|Hne]; [by rewrite !hrun_len_l|]. rewrite !hrun_snoc_l by lia. done.
    - destruct (decide (j = length H)) as [->|Hne]; [by rewrite !hrun_len_Ψ|]. rewrite !hrun_snoc_Ψ by lia. done.
    - destruct (decide (j = length H)) as [->|Hne]; [by rewrite !hrun_len_W|]. rewrite !hrun_snoc_W by lia. done.
    - destruct (decide (j = length H)) as [->|Hne]; [rewrite hrun_len_X; repeat case_decide; try lia; done|].
      rewrite !hrun_snoc_X by lia. repeat case_decide; try lia; done.
  Qed.
End side.

(** ** The run invariant of the composite *)

Lemma ooffer_wext κ N C σ Ψ W Ψ' W' K : ooffer κ N C σ Ψ W Ψ' W' K → wext W W'.
Proof.
  destruct σ; simpl.
  - intros (-> & _). apply wext_refl.
  - by intros (Hw & _).
  - intros (-> & _). apply wext_refl.
  - intros (-> & _). apply wext_refl.
  - intros (-> & _). apply wext_refl.
  - intros (-> & _). apply wext_refl.
Qed.

(** A τ record stands alone in the records of its side. *)
Definition rtau1 (rs : list srec) : Prop := ∀ ea q1 w Ψ1, RTau ea q1 w Ψ1 ∈ rs → rs = [RTau ea q1 w Ψ1].

Lemma rtau1_of w rs : cshape w rs → rtau1 rs.
Proof.
  intros [Hf|[(r & -> & _)|(i & o & v & X & q0 & Ψ0 & rs' & -> & Hf)]] ea q1 w' Ψ1 Hin.
  - rewrite Forall_forall in Hf. apply list_elem_of_In in Hin. by apply Hf in Hin.
  - by apply list_elem_of_singleton in Hin as ->.
  - apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|]. rewrite Forall_forall in Hf. apply list_elem_of_In in Hin. by apply Hf in Hin.
Qed.

Lemma rtau1_nil : rtau1 [].
Proof. intros ? ? ? ? H. by apply elem_of_nil in H. Qed.

Lemma rtau1_roff i σ X q1 Ψ1 : rtau1 [ROff i σ X q1 Ψ1].
Proof. intros ? ? ? ? H. by apply list_elem_of_singleton in H. Qed.

Inductive cst := CSt (ha hb : cend → cend) (Ha Hb : list spos) (qa : config) (Ψa : menv) (qb : config) (Ψb : menv).
Definition c_ha (s : cst) := match s with CSt ha _ _ _ _ _ _ _ => ha end.
Definition c_hb (s : cst) := match s with CSt _ hb _ _ _ _ _ _ => hb end.
Definition c_Ha (s : cst) := match s with CSt _ _ Ha _ _ _ _ _ => Ha end.
Definition c_Hb (s : cst) := match s with CSt _ _ _ Hb _ _ _ _ => Hb end.
Definition c_qa (s : cst) := match s with CSt _ _ _ _ qa _ _ _ => qa end.
Definition c_Ψa (s : cst) := match s with CSt _ _ _ _ _ Ψa _ _ => Ψa end.
Definition c_qb (s : cst) := match s with CSt _ _ _ _ _ _ qb _ => qb end.
Definition c_Ψb (s : cst) := match s with CSt _ _ _ _ _ _ _ Ψb => Ψb end.

Section conn.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 : menv) (pa pb : proc) (Af Bf : world → policy).
  Context (HAc : ∀ R', wext R R' → pcausal (Af R')) (HAt : ∀ R', wext R R' → ptotal κ N T (Af R'))
    (HAv : ∀ R', wext R R' → pvalid κ N T (Af R')).
  Context (HBc : ∀ R', wext R R' → pcausal (Bf R')) (HBt : ∀ R', wext R R' → ptotal κ N TUnit (Bf R'))
    (HBv : ∀ R', wext R R' → pvalid κ N TUnit (Bf R')).
  Context (HT : tfree T).

  Definition cinv (q : config) (Ψ : menv) (W : world) (s : cst) : Prop :=
    wext R W ∧ jinvk N Ψ (c_ha s) (c_hb s) (c_Ψa s) (c_Ψb s) (c_qa s) (c_qb s) q ∧
    (∀ n, Pm κ (Some N) n W (c_Ψa s) T (erase (c_qa s))) ∧ (∀ n, Pm κ (Some N) n W (c_Ψb s) TUnit (erase (c_qb s))) ∧
    pfree (mproj (c_Ψa s)) ∧ pfree (mproj (c_Ψb s)) ∧
    hok κ N R Ψa0 pa Af (c_Ha s) (c_qa s) (c_Ψa s) W ∧ hok κ N R Ψb0 pb Bf (c_Hb s) (c_qb s) (c_Ψb s) W.

  (** A composite position appends the side records of the position to
      the histories, with the threads of the composite event. *)
  Definition csucc (s : cst) (q : config) (Ψ : menv) (W : world) (l : option event) (X : menv) (q' : config) (Ψ' : menv)
      (W' : world) (s' : cst) : Prop :=
    match l with
    | None => s' = s
    | Some ev => ∃ ra rb xa xb, c_Ha s' = hpush W (c_Ha s) (c_qa s) (c_Ψa s) ra xa ∧
        (c_qa s', c_Ψa s') = hend (c_qa s) (c_Ψa s) ra ∧
        c_Hb s' = hpush W (c_Hb s) (c_qb s) (c_Ψb s) rb xb ∧
        (c_qb s', c_Ψb s') = hend (c_qb s) (c_Ψb s) rb ∧ ev_parts ev = rparts ra ∪ rparts rb ∧
        rparts ra ⊆ dom (c_qa s).2 ∧ rparts rb ⊆ dom (c_qb s).2
    end.

  Lemma cinv_mono q Ψ W W' s : cinv q Ψ W s → wext W W' → cinv q Ψ W' s.
  Proof.
    intros (HR & HJ & HPa & HPb & Fa & Fb & Ha & Hb) HW. split_and!; try done.
    - by eapply wext_trans.
    - intros n. eapply Pm_mono; [exact HW|apply HPa].
    - intros n. eapply Pm_mono; [exact HW|apply HPb].
    - by eapply hok_mono.
    - by eapply hok_mono.
  Qed.

  (** F2: the records of a position carry their payload environments into
      the histories, and [cflow] relates them to the composite's. A τ
      record stands alone, and a send of the composite removes the
      channels of its payload. *)
  Definition cextra (s : cst) (q : config) (Ψ : menv) (W : world) (l : option event) (X : menv) (q' : config) (Ψ' : menv)
      (W' : world) (s' : cst) : Prop :=
    match l with
    | None => s' = s
    | Some ev => ∃ ra rb, c_Ha s' = hpush W (c_Ha s) (c_qa s) (c_Ψa s) ra (map rX ra) ∧
        (c_qa s', c_Ψa s') = hend (c_qa s) (c_Ψa s) ra ∧
        c_Hb s' = hpush W (c_Hb s) (c_qb s) (c_Ψb s) rb (map rX rb) ∧
        (c_qb s', c_Ψb s') = hend (c_qb s) (c_Ψb s) rb ∧
        cflow ev X (c_ha s) (c_hb s) (c_ha s') (c_hb s') (c_qa s) (c_Ψa s) (c_qb s) (c_Ψb s) ra rb ∧
        rtau1 ra ∧ rtau1 rb ∧ (∀ i o v, ev = EvOffer i (SSend o v) → q'.1 = q.1 ∖ fchans v)
    end.

  (** A composite τ step or send at the run invariant. At a send the
      composite's payload environment X' is the side's, renamed, and an
      end that joins the composite interface gets its side view. *)
  Lemma cinv_comp q Ψ W s ev X q' :
    cinv q Ψ W s → istep q ev q' → (ev_tau ev ∧ q'.1 ## chans_of (mproj Ψ)) ∨ (∃ i o v, ev = EvOffer i (SSend o v)) →
    ∃ w Ψ' s' X', cchoice κ N q ev Ψ W w Ψ' ∧ (∀ n, Pm κ (Some N) n w Ψ' T (erase q')) ∧
      csucc s q Ψ W (Some ev) X q' Ψ' w s' ∧ cextra s q Ψ W (Some ev) X' q' Ψ' w s' ∧ cinv q' Ψ' w s' ∧
      (ev_tau ev → cextra s q Ψ W (Some ev) X q' Ψ' w s') ∧
      (∀ i o v, ev = EvOffer i (SSend o v) → ooffer_x κ N q.1 (SSend o v) Ψ W Ψ' W ∅ X' ∧
         ∀ e en, e ∉ dom Ψ → Ψ' !! e = Some en → cU (c_ha s') (c_hb s') (c_Ψa s') (c_Ψb s') !! e = Some en).
  Proof.
    destruct s as [ha hb Ha Hb qa Ψa qb Ψb].
    intros (HR & HJ & HPa & HPb & Fa & Fb & Hha & Hhb) Hst Hk. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb] in *.
    destruct (jinv_pre κ N T TUnit W Ψ ha hb Ψa Ψb qa qb q (proj1 HJ) HPa HPb) as (HXa & HXb & HSa & HSb & HIa & HIb).
    assert (evnew ev ## set_map (gch ha) (chans_of (mproj Ψa)) ∪ set_map (gch hb) (chans_of (mproj Ψb))) as Hn.
    { destruct Hk as [[_ Hfr]|(i & o & v & ->)]; [|simpl; apply disjoint_empty_l].
      exact (jinv_evnew N Ψ ha hb Ψa Ψb qa qb q ev q' (proj1 HJ) Hst Hfr). }
    assert (evrecv ev ## q.1) as Hrc.
    { destruct Hk as [[Hτ _]|(i & o & v & ->)]; [rewrite evrecv_tau by done|]; simpl; apply disjoint_empty_l. }
    destruct (csplit_step (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb qa qb q ev q'
      (jinv_csplit _ _ _ _ _ _ _ _ _ (proj1 HJ)) HXa HXb HSa HSb HIa HIb Hn Hst Hrc) as (ha' & hb' & qa' & qb' & Hcs' & Hm).
    destruct (comp κ N T TUnit (ctp κ N T Af Ha W) (ctp κ N TUnit Bf Hb W) (csp κ N T Af Ha W) (csp κ N TUnit Bf Hb W)
      W Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' ev HJ HPa HPb Hcs' Hst
      (otau_of κ N T R Ψa0 pa Af HAc HAt HAv Ha qa Ψa W Hha HPa) (osend_of κ N T R Ψa0 pa Af HAc HAt HAv Ha qa Ψa W Hha HPa)
      (otau_of κ N TUnit R Ψb0 pb Bf HBc HBt HBv Hb qb Ψb W Hhb HPb) (osend_of κ N TUnit R Ψb0 pb Bf HBc HBt HBv Hb qb Ψb W Hhb HPb)
      Hm Hk) as (w & Ψ' & Ψa' & Ψb' & ra & rb & Za & Zb & X' & (Csa & Csb & Cp) & Hcc & Hca & Hcb & HJ' & Hfl & Hsx).
    assert (wext W w) as HWw by (destruct Hcc as [(_ & _ & H)|(? & ? & ? & _ & _ & ->)]; [done|apply wext_refl]).
    pose proof (pm_chain κ N T Af Ha W w qa Ψa ra _ _ HPa Hca Csa HWw) as HPa'.
    pose proof (pm_chain κ N TUnit Bf Hb W w qb Ψb rb _ _ HPb Hcb Csb HWw) as HPb'.
    pose proof (pfree_chain κ N W qa Ψa ra _ _ _ _ Fa Hca) as Fa'.
    pose proof (pfree_chain κ N W qb Ψb rb _ _ _ _ Fb Hcb) as Fb'.
    pose proof (hok_chain κ N T R Ψa0 pa Af HAc Ha qa Ψa W w ra _ _ w Hha Hca Csa HWw (wext_refl _)) as Hxa.
    pose proof (hok_chain κ N TUnit R Ψb0 pb Bf HBc Hb qb Ψb W w rb _ _ w Hhb Hcb Csb HWw (wext_refl _)) as Hxb.
    exists w, Ψ', (CSt ha' hb' (hpush W Ha qa Ψa ra (map rX ra)) (hpush W Hb qb Ψb rb (map rX rb)) (qa'.1 ∪ Za, qa'.2) Ψa' (qb'.1 ∪ Zb, qb'.2) Ψb'), X'.
    split_and!; [done| |exists ra, rb, (map rX ra), (map rX rb); split_and!; [done|symmetry; by eapply schain_end|done|symmetry; by eapply schain_end|done|by eapply rparts_dom|by eapply rparts_dom]
      |exists ra, rb; split_and!; [done|symmetry; by eapply schain_end|done|symmetry; by eapply schain_end|done|by eapply rtau1_of|by eapply rtau1_of|intros i o v ->; exact (proj1 (CMsg.offer_C_eq _ _ _ _ Hst))]| | |done].
    - exact (jinvk_pm κ N Ψ' ha' hb' Ψa' Ψb' _ _ q' w T HJ' HT Fa' Fb' HPa' HPb').
    - unfold cinv. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb]. split_and!; try done.
      by eapply wext_trans.
    - intros Hτ. exists ra, rb. split_and!; [done|symmetry; by eapply schain_end|done|symmetry; by eapply schain_end| |by eapply rtau1_of|by eapply rtau1_of|].
      + by eapply cflow_tau.
      + intros i o v ->. inversion Hτ.
  Qed.

  (** An offer of the composite other than a send, at its payload
      environment X. *)
  Lemma cinv_off q Ψ W s i σ X q'' K Ψ' W' :
    cinv q Ψ W s → istep q (EvOffer i σ) q'' → ooffer_x κ N q.1 σ Ψ W Ψ' W' K X → (∀ o v, σ ≠ SSend o v) →
    ∃ s', csucc s q Ψ W (Some (EvOffer i σ)) X (q''.1 ∪ K, q''.2) Ψ' W' s' ∧
      cextra s q Ψ W (Some (EvOffer i σ)) X (q''.1 ∪ K, q''.2) Ψ' W' s' ∧ cinv (q''.1 ∪ K, q''.2) Ψ' W' s'.
  Proof.
    destruct s as [ha hb Ha Hb qa Ψa qb Ψb].
    intros (HR & HJ & HPa & HPb & Fa & Fb & Hha & Hhb) Hst HoX Hns. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb] in *.
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
    pose proof (ooffer_wext _ _ _ _ _ _ _ _ _ Ho) as HWW.
    destruct (jinvk_env_offer_x κ N T TUnit Ψ Ψ' W W' K ha hb Ψa Ψb qa qb q i σ q'' X HJ HPa HPb Hst HoX Hns)
      as (ha' & hb' & qa' & qb' & qa1 & qb1 & Ψa' & Ψb' & σs & Xs & Hcs' &
          [(HXa & Eσ & -> & -> & -> & HJ' & Hxf & Hag)|(HXb & Eσ & -> & -> & -> & HJ' & Hxf & Hag)]).
    - assert (∀ o v, σs ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (ha' o) (emap ha' v))).
      pose proof (soffer_x_soffer _ _ _ _ _ _ _ _ _ _ _ HXa) as Hso.
      assert (Hcf : cflow (EvOffer i σ) X ha hb ha' hb qa Ψa qb Ψb [ROff i σs Xs qa1 Ψa'] []).
      { assert (dcomm ha') as Hha' by apply (proj1 Hcs').
        split_and!.
        - apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj]. rewrite Eσ, (subjs_smap _ _ Hha'). done.
        - apply csubj_nil.
        - by apply cag_of.
        - apply cag_refl.
        - assert ({o & {w | σs = SRecv o w}} + (∀ o w, σs ≠ SRecv o w)) as [[o [w ->]]|Hnr].
          { destruct σs as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
          + right. left. right. right. right. exists i, o, w, Xs, qa1, Ψa'. split_and!; [done|done| | |].
            * rewrite Eσ. by eexists _, _, _.
            * by destruct (Hxf o w eq_refl).
            * by destruct (Hxf o w eq_refl).
          + left. split_and!; [repeat constructor; [exact Hnr|exact Hna]|constructor| |].
            * intros i' o w [= _ E]. rewrite Eσ in E. by apply (smap_norecv ha' σs Hnr o w).
            * intros i' o w [= _ E]. by destruct (Hns o w E). }
      exists (CSt ha' hb (Ha ++ [SPos qa (EvOffer i σs) Ψa W Xs]) Hb qa1 Ψa' qb Ψb). split_and!.
      + exists [ROff i σs Xs qa1 Ψa'], [], [Xs], []. split_and!; [done|done|done|done|cbn; set_solver| |cbn; set_solver].
        destruct Hso as (q0 & K0 & Hs0 & _ & _). cbn [rparts foldr rev_ev c_qa].
        pose proof (istep_parts_some _ _ _ i Hs0 ltac:(simpl; set_solver)) as [? Hx]. apply elem_of_dom_2 in Hx. set_solver.
      + exists [ROff i σs Xs qa1 Ψa'], []. split_and!; [done..|apply rtau1_roff|apply rtau1_nil|].
        intros i' o v [= _ E]. by destruct (Hns o v E).
      + pose proof Hso as (q0 & K0 & Hs0 & Eq1 & Ho0).
        unfold cinv. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb]. split_and!; try done.
        * by eapply wext_trans.
        * rewrite Eq1. exact (pm_after_offer κ N T W Ψa qa i σs q0 Ψa' W' K0 HPa Hs0 Ho0 Hna).
        * intros n. eapply Pm_mono; [exact HWW|apply HPb].
        * exact (pfree_ooffer κ N _ _ _ _ _ _ _ Fa Ho0).
        * apply (hok_snoc κ N R Ψa0 pa Af HAc); [done|done|].
          exact (ostep_roff κ N Af Ha qa Ψa W i σs Xs qa1 Ψa' W' W' HXa Hna (wext_refl _)).
        * by eapply hok_mono.
    - assert (∀ o v, σs ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (hb' o) (emap hb' v))).
      pose proof (soffer_x_soffer _ _ _ _ _ _ _ _ _ _ _ HXb) as Hso.
      assert (Hcf : cflow (EvOffer i σ) X ha hb ha hb' qa Ψa qb Ψb [] [ROff i σs Xs qb1 Ψb']).
      { assert (dcomm hb') as Hhb' by apply (proj1 (proj2 Hcs')).
        split_and!.
        - apply csubj_nil.
        - apply csubj_cons; [|apply csubj_nil]. cbn [rev_ev ev_subj]. rewrite Eσ, (subjs_smap _ _ Hhb'). done.
        - apply cag_refl.
        - by apply cag_of.
        - assert ({o & {w | σs = SRecv o w}} + (∀ o w, σs ≠ SRecv o w)) as [[o [w ->]]|Hnr].
          { destruct σs as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
          + right. right. right. right. right. exists i, o, w, Xs, qb1, Ψb'. split_and!; [done|done| | |].
            * rewrite Eσ. by eexists _, _, _.
            * by destruct (Hxf o w eq_refl).
            * by destruct (Hxf o w eq_refl).
          + left. split_and!; [constructor|repeat constructor; [exact Hnr|exact Hna]| |].
            * intros i' o w [= _ E]. rewrite Eσ in E. by apply (smap_norecv hb' σs Hnr o w).
            * intros i' o w [= _ E]. by destruct (Hns o w E). }
      exists (CSt ha hb' Ha (Hb ++ [SPos qb (EvOffer i σs) Ψb W Xs]) qa Ψa qb1 Ψb'). split_and!.
      + exists [], [ROff i σs Xs qb1 Ψb'], [], [Xs]. split_and!; [done|done|done|done|cbn; set_solver|cbn; set_solver|].
        destruct Hso as (q0 & K0 & Hs0 & _ & _). cbn [rparts foldr rev_ev c_qb].
        pose proof (istep_parts_some _ _ _ i Hs0 ltac:(simpl; set_solver)) as [? Hx]. apply elem_of_dom_2 in Hx. set_solver.
      + exists [], [ROff i σs Xs qb1 Ψb']. split_and!; [done..|apply rtau1_nil|apply rtau1_roff|].
        intros i' o v [= _ E]. by destruct (Hns o v E).
      + pose proof Hso as (q0 & K0 & Hs0 & Eq1 & Ho0).
        unfold cinv. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb]. split_and!; try done.
        * by eapply wext_trans.
        * intros n. eapply Pm_mono; [exact HWW|apply HPa].
        * rewrite Eq1. exact (pm_after_offer κ N TUnit W Ψb qb i σs q0 Ψb' W' K0 HPb Hs0 Ho0 Hna).
        * exact (pfree_ooffer κ N _ _ _ _ _ _ _ Fb Ho0).
        * by eapply hok_mono.
        * apply (hok_snoc κ N R Ψb0 pb Bf HBc); [done|done|].
          exact (ostep_roff κ N Bf Hb qb Ψb W i σs Xs qb1 Ψb' W' W' HXb Hna (wext_refl _)).
  Qed.
End conn.

(** ** Runs of the composite from the run invariant *)

(** The sides' policies at every world above R, with their run clauses. *)
Definition rpol κ N T (R : world) (Ψ0 : menv) (p : proc) (Af : world → policy) : Prop :=
  ∀ R', wext R R' → pcausal (Af R') ∧ ptotal κ N T (Af R') ∧ pvalid κ N T (Af R') ∧ pf2 κ N (Af R') R' Ψ0 p ∧
    ∀ ρ, orun_of κ N (Af R') R' Ψ0 p ρ → ofair ρ → rl1 ρ ∧ rl2 ρ.

(** Item 5, the remaining obligation: the run clauses of a fair composite
    run that carries a state sequence of the run invariant. *)
Definition cHL κ N T (R : world) (Ψa0 Ψb0 Ψ : menv) (pa pb p : proc) : Prop :=
  ∀ Af Bf, rpol κ N T R Ψa0 pa Af → rpol κ N TUnit R Ψb0 pb Bf →
  ∀ ρ, orun_of κ N (λ _ _ _ _, True) R Ψ p ρ → ofair ρ →
  ∀ sk : nat → cst, (∀ k, cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)) →
  (∀ k, csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (OpenRun.or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))) →
  rl1 ρ ∧ rl2 ρ.

(** Item 5', F2 of the composite (open): along a composite prefix with a
    state sequence of the run invariant, a composite send has a choice of
    the composite policy that meets F2. *)
Definition cF2 κ N T (R : world) (Ψa0 Ψb0 Ψ : menv) (pa pb p : proc) : Prop :=
  ∀ Af Bf, rpol κ N T R Ψa0 pa Af → rpol κ N TUnit R Ψb0 pb Bf →
  ∀ ρ k (sk : nat → cst) i o v,
  (∀ j, j ≤ k → cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ j) (or_Ψ ρ j) (or_W ρ j) (sk j)) →
  (∀ j, j < k → csucc (sk j) (or_q ρ j) (or_Ψ ρ j) (or_W ρ j) (OpenRun.or_l ρ j) (or_X ρ j) (or_q ρ (S j)) (or_Ψ ρ (S j)) (or_W ρ (S j)) (sk (S j)) ∧
    cextra (sk j) (or_q ρ j) (or_Ψ ρ j) (or_W ρ j) (OpenRun.or_l ρ j) (or_X ρ j) (or_q ρ (S j)) (or_Ψ ρ (S j)) (or_W ρ (S j)) (sk (S j))) →
  OpenRun.or_l ρ k = Some (EvOffer i (SSend o v)) → istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) →
  ∃ Ψ' X' s', ooffer_x κ N (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' (or_W ρ k) ∅ X' ∧
    (∀ n, Pm κ (Some N) n (or_W ρ k) Ψ' T (erase (or_q ρ (S k)))) ∧
    (csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (Some (EvOffer i (SSend o v))) X' (or_q ρ (S k)) Ψ' (or_W ρ k) s' ∧
     cextra (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (Some (EvOffer i (SSend o v))) X' (or_q ρ (S k)) Ψ' (or_W ρ k) s') ∧
    cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ (S k)) Ψ' (or_W ρ k) s' ∧ f2 (osx ρ k X') k Ψ'.

Section assemble.
  Context (EM : excluded_middle) (FC : functional_choice).

  Lemma rpol_ex κ N T R Ψ0 p : (∀ R', wext R R' → Runs κ N T R' Ψ0 p) → ∃ Af, rpol κ N T R Ψ0 p Af.
  Proof.
    intros HR.
    destruct (FC world policy (λ R' A, wext R R' → pcausal A ∧ ptotal κ N T A ∧ pvalid κ N T A ∧ pf2 κ N A R' Ψ0 p ∧
      ∀ ρ, orun_of κ N A R' Ψ0 p ρ → ofair ρ → rl1 ρ ∧ rl2 ρ)) as [Af HAf]; [|by exists Af].
    intros R'. destruct (EM (wext R R')) as [Hw|Hn].
    - destruct (HR R' Hw) as (A & H1 & H2 & H3 & H4 & H5). exists A. intros _. done.
    - exists (λ _ _ _ _, True). intros Hw. by destruct Hn.
  Qed.

  Theorem plf_connect_runs_of κ N T R Ψ1 ΨC Ψ2 ΨD (C1 C2 : gset chan) E1 E2 :
    tfree T → mconn (Some N) Ψ1 ΨC C1 Ψ2 ΨD C2 → mcap N (Ψ1 ∪ Ψ2) → C1 ## C2 →
    pfree (mproj (Ψ1 ∪ ΨC)) → pfree (mproj (Ψ2 ∪ ΨD)) →
    (∀ R', wext R R' → PLF κ N T R' (Ψ1 ∪ ΨC) (C1, E1)) →
    (∀ R', wext R R' → PLF κ N TUnit R' (Ψ2 ∪ ΨD) (C2, E2)) →
    cHL κ N T R (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (Ψ1 ∪ Ψ2) (C1, E1) (C2, E2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), E1 ⊎ E2) →
    cF2 κ N T R (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (Ψ1 ∪ Ψ2) (C1, E1) (C2, E2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), E1 ⊎ E2) →
    Runs κ N T R (Ψ1 ∪ Ψ2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), E1 ⊎ E2).
  Proof.
    intros HT Hm Hcap H12 F1 F2 HP1 HP2 HL HF.
    destruct (rpol_ex κ N T R (Ψ1 ∪ ΨC) (C1, E1) (λ R' H, proj2 (HP1 R' H))) as [Af HAf].
    destruct (rpol_ex κ N TUnit R (Ψ2 ∪ ΨD) (C2, E2) (λ R' H, proj2 (HP2 R' H))) as [Bf HBf].
    pose proof (λ R' H, proj1 (HAf R' H)) as HAc. pose proof (λ R' H, proj1 (proj2 (HAf R' H))) as HAt.
    pose proof (λ R' H, proj1 (proj2 (proj2 (HAf R' H)))) as HAv.
    pose proof (λ R' H, proj1 (HBf R' H)) as HBc. pose proof (λ R' H, proj1 (proj2 (HBf R' H))) as HBt.
    pose proof (λ R' H, proj1 (proj2 (proj2 (HBf R' H)))) as HBv.
    set (I := cinv κ N T R (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (C1, E1) (C2, E2) Af Bf).
    apply (runs_of_seq EM FC κ N T R (Ψ1 ∪ Ψ2) _ cst (CSt id id [] [] (∅, ∅) ∅ (∅, ∅) ∅) I
      (λ s q Ψ W l X q' Ψ' W' s', csucc s q Ψ W l X q' Ψ' W' s' ∧ cextra s q Ψ W l X q' Ψ' W' s')).
    - intros [C M] Hq. unfold erase in Hq. simpl in Hq. injection Hq as -> HM.
      destruct (soup_split M E1 E2 HM) as (M1 & M2 & -> & Hd & HE1 & HE2).
      exists (CSt id id [] [] (C1, M1) (Ψ1 ∪ ΨC) (C2, M2) (Ψ2 ∪ ΨD)).
      unfold I, cinv, hok. cbn [c_ha c_hb c_Ha c_Hb c_qa c_Ψa c_qb c_Ψb hR or_q or_Ψ hrun].
      assert (erase (C1, M1) = (C1, E1)) as EE1 by (unfold erase; simpl; by rewrite HE1).
      assert (erase (C2, M2) = (C2, E2)) as EE2 by (unfold erase; simpl; by rewrite HE2).
      rewrite !lookup_nil. split_and!; try done; try apply wext_refl.
      + by apply jinvk_init.
      + rewrite EE1. apply (HP1 R (wext_refl _)).
      + rewrite EE2. apply (HP2 R (wext_refl _)).
      + intros j Hj. simpl in Hj. lia.
      + intros j Hj. simpl in Hj. lia.
    - intros q Ψ W a ev X q' Hi Hst Hfr.
      destruct (cinv_comp κ N T R _ _ _ _ Af Bf HAc HAt HAv HBc HBt HBv HT q Ψ W a ev X q' Hi (proj1 Hst)
        (or_introl (conj (proj2 Hst) Hfr))) as (w & Ψ' & s' & X' & Hcc & HP & Hsu & _ & Hi' & Hτx & _).
      destruct Hcc as [(_ & Hct & HWw)|(i & o & v & -> & _)]; [|destruct Hst as [_ Hτ]; inversion Hτ].
      exists w, Ψ'. split_and!; [done|done|done|]. exists s'. split; [|done]. split; [done|]. apply Hτx, (proj2 Hst).
    - intros g0 g ρ k i o v HJ Hl Hst.
      assert (∀ j, j ≤ k → sJ cst I (λ s q Ψ W l X q' Ψ' W' s', csucc s q Ψ W l X q' Ψ' W' s' ∧ cextra s q Ψ W l X q' Ψ' W' s') g0 g j ρ) as HJ' by exact HJ.
      destruct (HF Af Bf HAf HBf ρ k (sst cst g0 g ρ) i o v) as (Ψ' & X' & s' & Ho & HP & Hsu & Hi' & Hf); [| |exact Hl|exact Hst|].
      + intros j Hj. exact (proj1 (HJ' j Hj)).
      + intros j Hj. exact (proj2 (HJ' (S j) ltac:(lia))).
      + exists Ψ', X'. split_and!; [done|done| |done]. by exists s'.
    - intros q Ψ W a i σ q' K Ψ' W' X Hi Hst Ho Hns.
      destruct (cinv_off κ N T R _ _ _ _ Af Bf HAc HAt HAv HBc HBt HBv HT q Ψ W a i σ X q' K Ψ' W' Hi Hst Ho Hns) as (s' & H1 & H2 & H3).
      exists s'. split; [split|]; done.
    - intros q Ψ W a X Hi _. exists a. split; [split|]; done.
    - intros a q Ψ W l X q' Ψ' w W' a' Hsu Hi Hw. exists a'. split; [done|]. by eapply cinv_mono.
    - intros ρ Hρ Hf sk Hsk Hsu. exact (HL Af Bf HAf HBf ρ Hρ Hf sk Hsk (λ k, proj1 (Hsu k))).
  Qed.
End assemble.
