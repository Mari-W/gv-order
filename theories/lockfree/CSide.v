(** * P-Connect runs, the side runs of a composite run (P_LF v2, stage 3, item 5, first half)

    A state sequence of the run invariant ([cinv], [csucc], lockfree/CRun.v)
    grows each side's history by prefixes. The side's open run is the
    limit: when the side acts infinitely often, position j is read off any
    history longer than j; when it acts finitely often, its history is
    eventually constant and the side run stutters at the last position,
    which is stuck because a thread enabled in a side is enabled in the
    composite ([fwd_tenabled]) and the composite is fair. The side run
    follows the side's policy ([side_run]) and is open-fair. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.OpenPolicy lockfree.CPm lockfree.CKc lockfree.CComp
  relation.ExProp lockfree.RunsOf lockfree.RunsSeq lockfree.CRun.

Local Ltac tss := timeout 20 set_solver.

(** ** A thread enabled in a side is enabled in the composite *)

(** The converse of [tenabled_partner]: an action with its partner gives
    a closed step of the thread. *)
Lemma tenabled_of_need C M t e a :
  M !! t = Some e → act e = Some a → partner_need C M t a → tenabled (C, M) t.
Proof.
  intros He Ha Hn. destruct a as [| | |v|o|o v|o|o1 o2|o i|o]; simpl in Hn.
  - destruct (act_offer_sig e _ LBeta Ha I) as [e' Hs].
    exists (EvSolo t LBeta PickNone), (C, <[t := e']> M).
    split; [split; [eapply p_act_beta; [done|done|by left]|done]|simpl; set_solver].
  - destruct (act_offer_sig e _ LForce Ha I) as [e' Hs].
    exists (EvSolo t LForce PickNone), (C, <[t := e']> M).
    split; [split; [eapply p_act_beta; [done|done|by right]|done]|simpl; set_solver].
  - set (c := fresh (C ∪ echans (soup M))).
    assert (c ∉ C ∪ echans (soup M)) as Hc by apply is_fresh.
    destruct (act_offer_sig e _ (LNew c) Ha I) as [e' Hs].
    exists (EvSolo t (LNew c) PickNone), (C ∪ {[c]}, <[t := e']> M).
    split; [split; [eapply p_act_new; [done|done|set_solver|set_solver]|done]|simpl; set_solver].
  - destruct (act_offer_sig e _ (LSpawn v) Ha eq_refl) as [e' Hs].
    set (j := fresh (dom M)). assert (M !! j = None) as Hj by (apply not_elem_of_dom, is_fresh).
    exists (EvSolo t (LSpawn v) (PickChild j)), (C, <[j := App v EUnit]> (<[t := e']> M)).
    split; [split; [by eapply p_act_spawn|done]|simpl; set_solver].
  - destruct Hn as (j & f & Hjt & Hj & Hok).
    destruct (act f) as [[| | | | |o' w| | | |]|] eqn:Hf; simpl in Hok; try done. subst o'.
    destruct (act_offer_sig f _ (LSess (SSend o‾ w)) Hf (conj eq_refl eq_refl)) as [f' Hsf].
    destruct (act_offer_sig e _ (LSess (SRecv o w)) Ha (conj eq_refl (act_send_val f _ w Hf))) as [e' Hse].
    exists (EvSync j t (SSend o‾ w)), (C, <[t := e']> (<[j := f']> M)).
    split; [split; [|done]|simpl; set_solver].
    eapply p_act_msg; [done|done|done|exact Hsf|]. by rewrite edual_edual.
  - destruct Hn as (j & f & Hjt & Hj & Hok).
    destruct (act f) as [[| | | |o'| | | | |]|] eqn:Hf; simpl in Hok; try done. subst o'.
    destruct (act_offer_sig e _ (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [e' Hse].
    destruct (act_offer_sig f _ (LSess (SRecv o‾ v)) Hf (conj eq_refl (act_send_val e _ v Ha))) as [f' Hsf].
    exists (EvSync t j (SSend o v)), (C, <[j := f']> (<[t := e']> M)).
    split; [split; [|done]|simpl; set_solver].
    eapply p_act_msg; [by apply not_eq_sym|done..].
  - destruct Hn as (HC & j & f & Hjt & Hj & Hok).
    destruct (act f) as [[| | | | | |o'| | |]|] eqn:Hf; simpl in Hok; try done. subst o'.
    destruct (act_offer_sig e _ (LSess (SClose o)) Ha eq_refl) as [e' Hse].
    destruct (act_offer_sig f _ (LSess (SClose o‾)) Hf eq_refl) as [f' Hsf].
    exists (EvSync t j (SClose o)), (C ∖ {[ech o]}, <[j := f']> (<[t := e']> M)).
    split; [split; [|done]|simpl; set_solver].
    eapply p_act_close; [by apply not_eq_sym|done..].
  - destruct (act_offer_sig e _ (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' Hse].
    destruct Hn as [HC|HD].
    + exists (EvSolo t (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)), (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[t := e']> M)).
      split; [split; [by eapply p_act_link|done]|simpl; set_solver].
    + exists (EvSolo t (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1)), (C ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[t := e']> M)).
      split; [split; [|done]|simpl; set_solver]. eapply p_act_link; [done| |done].
      by rewrite upair_comm.
  - destruct Hn as (j & f & Hjt & Hj & Hok).
    destruct (act f) as [[| | | | | | | | |o']|] eqn:Hf; simpl in Hok; try done. subst o'.
    destruct (act_offer_sig e _ (LSess (SSel o i)) Ha (conj eq_refl eq_refl)) as [e' Hse].
    destruct (act_offer_sig f _ (LSess (SBra o‾ i)) Hf eq_refl) as [f' Hsf].
    exists (EvSync t j (SSel o i)), (C, <[j := f']> (<[t := e']> M)).
    split; [split; [|done]|simpl; set_solver].
    eapply p_act_choice; [by apply not_eq_sym|done..].
  - destruct Hn as (j & f & Hjt & Hj & Hok).
    destruct (act f) as [[| | | | | | | |o' i|]|] eqn:Hf; simpl in Hok; try done. subst o'.
    destruct (act_offer_sig f _ (LSess (SSel o‾ i)) Hf (conj eq_refl eq_refl)) as [f' Hsf].
    destruct (act_offer_sig e _ (LSess (SBra o i)) Ha eq_refl) as [e' Hse].
    exists (EvSync j t (SSel o‾ i)), (C, <[t := e']> (<[j := f']> M)).
    split; [split; [|done]|simpl; set_solver].
    eapply p_act_choice; [done|done|done|exact Hsf|]. by rewrite edual_edual.
Qed.

Lemma fwd_tenabled ha hb qa qb q t : csplit ha hb qa qb q → tenabled qa t → tenabled q t.
Proof.
  intros Hcs Hen. destruct qa as [Ca Ma], q as [C M].
  destruct (Ma !! t) as [e|] eqn:He.
  2:{ exfalso. destruct Hen as (ev & q' & [Hst _] & Ht). destruct (istep_parts_some _ _ _ _ Hst Ht) as [? Hx].
      simpl in Hx. congruence. }
  destruct (tenabled_act _ _ _ Hen He) as [a Ha].
  pose proof (tenabled_partner Ca Ma t e a Hen He Ha) as Hn.
  destruct Hcs as (Hda & _ & _ & _ & EM & _ & HCa & _ & _). simpl in EM, HCa.
  assert (∀ j f, Ma !! j = Some f → M !! j = Some (emap ha f)) as HMj.
  { intros j f Hj. rewrite EM. apply lookup_union_Some_l. unfold sideM. simpl. by rewrite lookup_fmap, Hj. }
  assert (∀ o, ech o ∈ Ca → ech (ha o) ∈ C) as HC.
  { intros o Ho. rewrite (ech_g ha Hda o). apply HCa. unfold cimg. simpl. by apply elem_of_map_2. }
  apply (tenabled_of_need C M t (emap ha e) (amap ha a)); [by apply HMj|by rewrite act_emap, Ha|].
  assert (∀ b, (∃ j f, j ≠ t ∧ Ma !! j = Some f ∧ partner_ok b (act f)) →
    ∃ j f, j ≠ t ∧ M !! j = Some f ∧ partner_ok (amap ha b) (act f)) as Hpart.
  { intros b (j & f & Hjt & Hj & Hok). exists j, (emap ha f). split_and!; [done|by apply HMj|].
    rewrite act_emap. destruct (act f) as [b'|]; simpl in Hok |- *; [|by destruct b].
    destruct b, b'; simpl in Hok |- *; try done; subst; by rewrite Hda. }
  destruct a as [| | |v|o|o v|o|o1 o2|o i|o]; simpl in Hn |- *; try done.
  - by apply (Hpart (ARecv o)).
  - by apply (Hpart (ASend o v)).
  - destruct Hn as [HCo Hn]. split; [by apply HC|]. by apply (Hpart (AClose o)).
  - destruct Hn as [Hn|Hn]; [left|right]; by apply HC.
  - by apply (Hpart (ASel o i)).
  - by apply (Hpart (ABra o)).
Qed.

(** ** Side histories along a composite run *)

(** ρ1 agrees with ρ2 up to n: configurations and views up to n, events
    and worlds before n, and the world at n may grow. *)
Definition hle (ρ1 ρ2 : orun) (n : nat) : Prop :=
  (∀ i, i ≤ n → or_q ρ1 i = or_q ρ2 i ∧ or_Ψ ρ1 i = or_Ψ ρ2 i) ∧
  (∀ i, i < n → OpenRun.or_l ρ1 i = OpenRun.or_l ρ2 i ∧ or_W ρ1 i = or_W ρ2 i ∧ or_X ρ1 i = or_X ρ2 i) ∧
  wext (or_W ρ1 n) (or_W ρ2 n).

Lemma hle_refl' ρ n : hle ρ ρ n.
Proof. split_and!; [done|done|apply wext_refl]. Qed.

Lemma hle_trans ρ1 ρ2 ρ3 n m : hle ρ1 ρ2 n → hle ρ2 ρ3 m → n ≤ m → hle ρ1 ρ3 n.
Proof.
  intros (A1 & B1 & C1) (A2 & B2 & C2) Hnm. split_and!.
  - intros i Hi. destruct (A1 i Hi) as [-> ->]. apply A2. lia.
  - intros i Hi. destruct (B1 i Hi) as (-> & -> & ->). apply B2. lia.
  - destruct (decide (n = m)) as [->|Hne]; [by eapply wext_trans|]. destruct (B2 n ltac:(lia)) as (_ & <- & _). done.
Qed.

Lemma hpush_len W H q Ψ rs xs : length (hpush W H q Ψ rs xs) = length H + length rs.
Proof. revert H q Ψ xs. induction rs as [|r rs IH]; intros H q Ψ xs; simpl; [lia|]. rewrite IH, length_app. simpl. lia. Qed.

Lemma hrun_ge H q Ψ W j : length H ≤ j →
  or_q (hrun H q Ψ W) j = q ∧ OpenRun.or_l (hrun H q Ψ W) j = None ∧ or_Ψ (hrun H q Ψ W) j = Ψ ∧ or_W (hrun H q Ψ W) j = W.
Proof. intros Hj. simpl. by rewrite lookup_ge_None_2. Qed.

Lemma hrun_lt_W H q Ψ W W' j : j < length H → or_W (hrun H q Ψ W) j = or_W (hrun H q Ψ W') j.
Proof. intros Hj. simpl. destruct (H !! j) eqn:E; [done|]. apply lookup_ge_None in E. lia. Qed.

Lemma hle_snoc H q Ψ W ev Y q1 Ψ1 X : hle (hrun H q Ψ W) (hrun (H ++ [SPos q ev Ψ W Y]) q1 Ψ1 X) (length H).
Proof.
  split_and!.
  - intros i Hi. rewrite hrun_snoc_q, hrun_snoc_Ψ by lia. done.
  - intros i Hi. rewrite hrun_snoc_l, hrun_snoc_W, hrun_snoc_X by lia. done.
  - rewrite hrun_len_W. destruct (hrun_ge H q Ψ W (length H) (le_n _)) as (_ & _ & _ & ->). apply wext_refl.
Qed.

Lemma hle_same H q Ψ W X : wext W X → hle (hrun H q Ψ W) (hrun H q Ψ X) (length H).
Proof.
  intros HX. split_and!.
  - intros i Hi. done.
  - intros i Hi. split_and!; [done|by apply hrun_lt_W|done].
  - destruct (hrun_ge H q Ψ W (length H) (le_n _)) as (_ & _ & _ & ->).
    by destruct (hrun_ge H q Ψ X (length H) (le_n _)) as (_ & _ & _ & ->).
Qed.

Lemma hle_push W H q Ψ rs xs X : wext W X →
  hle (hrun H q Ψ W) (hrun (hpush W H q Ψ rs xs) (hend q Ψ rs).1 (hend q Ψ rs).2 X) (length H).
Proof.
  revert H q Ψ xs. induction rs as [|r rs IH]; intros H q Ψ xs HX; simpl.
  - by apply hle_same.
  - eapply hle_trans; [apply (hle_snoc H q Ψ W (rev_ev r) (default ∅ (head xs)) (rq r) (rΨ r) W)|apply IH, HX|rewrite length_app; simpl; lia].
Qed.

Lemma hle_W0 ρ1 ρ2 n : hle ρ1 ρ2 n → 0 < n → or_W ρ1 0 = or_W ρ2 0.
Proof. intros (_ & B & _) Hn. by apply B. Qed.

(** Eventually constant, classically. *)
Lemma ev_const (EM : excluded_middle) (f : nat → nat) :
  (∀ k, f k ≤ f (S k)) → (∃ n, ∀ k, f k ≤ n) → ∃ k0, ∀ k, k0 ≤ k → f k = f k0.
Proof.
  intros Hs [n Hn].
  assert (∀ k k', k ≤ k' → f k ≤ f k') as Hm by (induction 1; [done|etrans; [done|apply Hs]]).
  assert (∀ m k, n - f k ≤ m → ∃ k0, ∀ k', k0 ≤ k' → f k' = f k0) as H.
  { induction m as [|m IH]; intros k Hk.
    - exists k. intros k' Hk'. pose proof (Hn k'). pose proof (Hm k k' Hk'). lia.
    - destruct (EM (∃ k', k ≤ k' ∧ f k' ≠ f k)) as [(k' & Hk' & Hne)|Hno].
      + apply (IH k'). pose proof (Hm k k' Hk'). pose proof (Hn k'). lia.
      + exists k. intros k' Hk'. destruct (decide (f k' = f k)) as [E|E]; [done|]. exfalso. apply Hno. by exists k'. }
  by apply (H (n - f 0) 0).
Qed.

Section limit.
  Context (κ : ctable) (N : fuel) (R : world) (Ψ0 : menv) (p : proc) (Af : world → policy).
  Context (HAc : ∀ R', wext R R' → pcausal (Af R')).
  Context (Wk : nat → world) (HW : ∀ k, wext (Wk k) (Wk (S k))).
  Context (Hs : nat → list spos) (qs : nat → config) (Ψs : nat → menv).
  Context (Hok : ∀ k, hok κ N R Ψ0 p Af (Hs k) (qs k) (Ψs k) (Wk k)).
  Context (Hstep : ∀ k, ∃ rs xs, Hs (S k) = hpush (Wk k) (Hs k) (qs k) (Ψs k) rs xs ∧
    (qs (S k), Ψs (S k)) = hend (qs k) (Ψs k) rs).

  Definition hv (k : nat) : orun := hrun (Hs k) (qs k) (Ψs k) (Wk k).
  Definition hL (k : nat) : nat := length (Hs k).

  Lemma hv_step k : hle (hv k) (hv (S k)) (hL k).
  Proof.
    destruct (Hstep k) as (rs & xs & E1 & E2). unfold hv, hL. rewrite E1.
    assert (qs (S k) = (hend (qs k) (Ψs k) rs).1 ∧ Ψs (S k) = (hend (qs k) (Ψs k) rs).2) as [-> ->] by (by rewrite <-E2).
    apply hle_push, HW.
  Qed.

  Lemma hL_step k : hL k ≤ hL (S k).
  Proof. destruct (Hstep k) as (rs & xs & E1 & _). unfold hL. rewrite E1, hpush_len. lia. Qed.

  Lemma hL_mono k k' : k ≤ k' → hL k ≤ hL k'.
  Proof. induction 1; [done|]. etrans; [done|apply hL_step]. Qed.

  Lemma hv_mono k k' : k ≤ k' → hle (hv k) (hv k') (hL k).
  Proof.
    induction 1 as [|k' Hk IH]; [apply hle_refl'|].
    eapply hle_trans; [exact IH|apply hv_step|by apply hL_mono].
  Qed.

  Lemma hv_W0 k : 0 < hL k → or_W (hv k) 0 = hR (Hs k) (Wk k).
  Proof. unfold hv, hL. destruct (Hs k) as [|e H']; simpl; [lia|done]. Qed.

  Lemma hR_const k k' : 0 < hL k → 0 < hL k' → hR (Hs k') (Wk k') = hR (Hs k) (Wk k).
  Proof.
    intros H0 H0'. rewrite <-(hv_W0 k), <-(hv_W0 k') by done.
    destruct (decide (k ≤ k')) as [Hk|Hk].
    - symmetry. by apply (hle_W0 _ _ _ (hv_mono k k' Hk)).
    - by apply (hle_W0 _ _ _ (hv_mono k' k ltac:(lia))).
  Qed.

  Lemma hv_cmp k k' j : j < hL k → j < hL k' →
    or_q (hv k) j = or_q (hv k') j ∧ OpenRun.or_l (hv k) j = OpenRun.or_l (hv k') j ∧
    or_Ψ (hv k) j = or_Ψ (hv k') j ∧ or_W (hv k) j = or_W (hv k') j ∧ or_X (hv k) j = or_X (hv k') j.
  Proof.
    intros Hj Hj'. destruct (decide (k ≤ k')) as [Hk|Hk].
    - destruct (hv_mono k k' Hk) as (A & B & _). destruct (A j ltac:(lia)), (B j Hj) as (? & ? & ?). done.
    - destruct (hv_mono k' k ltac:(lia)) as (A & B & _). destruct (A j ltac:(lia)), (B j Hj') as (? & ? & ?). done.
  Qed.

  Lemma hv_cur k : or_q (hv k) (hL k) = qs k ∧ or_Ψ (hv k) (hL k) = Ψs k.
  Proof. destruct (hrun_ge (Hs k) (qs k) (Ψs k) (Wk k) (hL k) (le_n _)) as (? & _ & ? & _). done. Qed.

  (** *** The side acts infinitely often *)
  Section unb.
    Context (kf : nat → nat) (Hkf : ∀ j, j < hL (kf j)).

    Definition ρu : orun := ORun (λ j, or_q (hv (kf j)) j) (λ j, OpenRun.or_l (hv (kf j)) j)
      (λ j, or_Ψ (hv (kf j)) j) (λ j, or_W (hv (kf j)) j) (λ j, or_X (hv (kf j)) j).

    Lemma ρu_lt k j : j < hL k →
      or_q ρu j = or_q (hv k) j ∧ OpenRun.or_l ρu j = OpenRun.or_l (hv k) j ∧
      or_Ψ ρu j = or_Ψ (hv k) j ∧ or_W ρu j = or_W (hv k) j ∧ or_X ρu j = or_X (hv k) j.
    Proof. intros Hj. apply hv_cmp; [apply Hkf|done]. Qed.

    Lemma ρu_le k j : j ≤ hL k → or_q ρu j = or_q (hv k) j ∧ or_Ψ ρu j = or_Ψ (hv k) j ∧ wext (or_W (hv k) j) (or_W ρu j).
    Proof.
      intros Hj. destruct (decide (j < hL k)) as [Hlt|Hge].
      - destruct (ρu_lt k j Hlt) as (-> & _ & -> & -> & _). split_and!; [done|done|apply wext_refl].
      - assert (j = hL k) as -> by lia. pose proof (Hkf (hL k)) as Hk.
        destruct (decide (k ≤ kf (hL k))) as [Hle|Hgt].
        + destruct (hv_mono k (kf (hL k)) Hle) as (A & _ & C). destruct (A (hL k) (le_n _)) as [E1 E2].
          cbn [ρu or_q or_Ψ or_W]. split_and!; [by rewrite E1|by rewrite E2|exact C].
        + pose proof (hL_mono (kf (hL k)) k ltac:(lia)). lia.
    Qed.

    Lemma ρu_step j : wext (or_W ρu j) (or_W ρu (S j)) ∧
      ostep κ N (Af (hR (Hs (kf 0)) (Wk (kf 0)))) ρu j.
    Proof.
      set (k := kf j). pose proof (Hkf j) as Hj. fold k in Hj.
      pose proof (Hkf 0) as Hk0'.
      destruct (Hok k) as (HR & _ & _ & Hst). destruct (Hst j Hj) as [Hw Hos].
      rewrite (hR_const (kf 0) k) in Hos; [|lia|lia].
      destruct (ρu_le k (S j) ltac:(lia)) as (Eq1 & EΨ1 & HW1).
      destruct (ρu_lt k j Hj) as (Eq0 & El0 & EΨ0 & EW0 & EX0).
      split.
      - rewrite EW0. eapply wext_trans; [exact Hw|exact HW1].
      - apply (ostep_agree κ N _ (hv k)); [apply HAc; rewrite <-(hR_const (kf 0) k); [exact HR|lia|lia]| | |exact HW1|exact Hos].
        + split_and!; intros i Hi.
          * symmetry. by apply (ρu_le k i ltac:(lia)).
          * symmetry. by apply (ρu_lt k i ltac:(lia)).
          * symmetry. by apply (ρu_lt k i ltac:(lia)).
          * symmetry. by apply (ρu_lt k i ltac:(lia)).
          * symmetry. by apply (ρu_lt k i ltac:(lia)).
        + by rewrite EΨ1.
    Qed.

    Theorem ρu_run : orun_of κ N (Af (hR (Hs (kf 0)) (Wk (kf 0)))) (hR (Hs (kf 0)) (Wk (kf 0))) Ψ0 p ρu.
    Proof.
      pose proof (Hkf 0) as H0. destruct (Hok (kf 0)) as (HR & Hp & HΨ & _).
      destruct (ρu_lt (kf 0) 0 H0) as (Eq & _ & EΨ & EW & _).
      split_and!.
      - by rewrite Eq.
      - by rewrite EΨ.
      - rewrite EW. by apply hv_W0.
      - intros j. apply ρu_step.
      - intros j. apply ρu_step.
    Qed.
  End unb.

  (** *** The side acts finitely often *)
  Section fin.
    Context (k0 : nat) (Hk0 : ∀ k, k0 ≤ k → hL k = hL k0).

    Lemma fin_const k : k0 ≤ k → Hs k = Hs k0 ∧ qs k = qs k0 ∧ Ψs k = Ψs k0.
    Proof.
      induction 1 as [|k Hk IH]; [done|]. destruct IH as (E1 & E2 & E3).
      destruct (Hstep k) as (rs & xs & F1 & F2).
      assert (rs = []) as ->.
      { pose proof (Hk0 (S k) ltac:(lia)) as H1. pose proof (Hk0 k Hk) as H2. unfold hL in H1, H2.
        rewrite F1, hpush_len in H1. destruct rs; [done|simpl in H1; lia]. }
      simpl in F1, F2. injection F2 as -> ->. by rewrite F1.
    Qed.

    Theorem ρf_run : stuck (qs k0) → orun_of κ N (Af (hR (Hs k0) (Wk k0))) (hR (Hs k0) (Wk k0)) Ψ0 p (hv k0).
    Proof.
      intros Hstk. destruct (Hok k0) as (HR & Hp & HΨ & Hst).
      assert (∀ j, wext (or_W (hv k0) j) (or_W (hv k0) (S j)) ∧ ostep κ N (Af (hR (Hs k0) (Wk k0))) (hv k0) j) as Hj.
      { intros j. destruct (decide (j < hL k0)) as [Hlt|Hge]; [by apply Hst|].
        unfold hv. destruct (hrun_ge (Hs k0) (qs k0) (Ψs k0) (Wk k0) j ltac:(unfold hL in Hge; lia)) as (E1 & E2 & E3 & E4).
        destruct (hrun_ge (Hs k0) (qs k0) (Ψs k0) (Wk k0) (S j) ltac:(unfold hL in Hge; lia)) as (F1 & _ & F3 & F4).
        rewrite E4, F4. split; [apply wext_refl|]. right. right. rewrite E1, E2, E3, F1, F3, E4, F4.
        split_and!; [done|done|done|done|apply wext_refl]. }
      split_and!; [done|done| |intros j; apply Hj|intros j; apply Hj].
      unfold hv. destruct (Hs k0) as [|e H'] eqn:E; simpl; done.
    Qed.
  End fin.

  (** *** The side run *)
  Theorem side_run (EM : excluded_middle) (FC : functional_choice) :
    (∀ k0, (∀ k, k0 ≤ k → hL k = hL k0) → stuck (qs k0)) →
    ∃ R0 ρa, wext R R0 ∧ orun_of κ N (Af R0) R0 Ψ0 p ρa ∧
      (∀ k j, j < hL k → or_q ρa j = or_q (hv k) j ∧ OpenRun.or_l ρa j = OpenRun.or_l (hv k) j ∧
         or_Ψ ρa j = or_Ψ (hv k) j ∧ or_W ρa j = or_W (hv k) j ∧ or_X ρa j = or_X (hv k) j) ∧
      (∀ k, or_q ρa (hL k) = qs k ∧ or_Ψ ρa (hL k) = Ψs k) ∧
      (∀ j, (∀ k, hL k ≤ j) → OpenRun.or_l ρa j = None ∧
         ∃ k0, ∀ k, k0 ≤ k → or_q ρa j = qs k ∧ or_Ψ ρa j = Ψs k ∧ stuck (qs k)).
  Proof.
    intros Hstk. destruct (EM (∀ j, ∃ k, j < hL k)) as [Hu|Hb].
    - destruct (FC nat nat (λ j k, j < hL k) Hu) as [kf Hkf].
      exists (hR (Hs (kf 0)) (Wk (kf 0))), (ρu kf). split_and!.
      + apply (Hok (kf 0)).
      + by apply ρu_run.
      + intros k j Hj. by apply ρu_lt.
      + intros k. destruct (ρu_le kf Hkf k (hL k) (le_n _)) as (E1 & E2 & _). rewrite E1, E2. apply hv_cur.
      + intros j Hj. exfalso. destruct (Hu j) as [k Hk]. pose proof (Hj k). lia.
    - assert (∃ n, ∀ k, hL k ≤ n) as Hn.
      { destruct (EM (∃ n, ∀ k, hL k ≤ n)) as [H|H]; [done|]. exfalso. apply Hb. intros j.
        destruct (EM (∃ k, j < hL k)) as [H'|H']; [done|]. exfalso. apply H. exists j. intros k.
        destruct (decide (j < hL k)) as [Hlt|Hge]; [|lia]. exfalso. apply H'. by exists k. }
      destruct (ev_const EM hL hL_step Hn) as [k0 Hk0].
      pose proof (Hstk k0 Hk0) as Hs0.
      exists (hR (Hs k0) (Wk k0)), (hv k0). split_and!.
      + apply (Hok k0).
      + by apply ρf_run.
      + intros k j Hj. destruct (decide (k ≤ k0)) as [Hk|Hk].
        * destruct (hv_mono k k0 Hk) as (A & B & _). destruct (A j ltac:(lia)), (B j Hj) as (? & ? & ?). done.
        * destruct (fin_const k0 Hk0 k ltac:(lia)) as (E1 & E2 & E3).
          unfold hv in *. rewrite E1, E2, E3. rewrite Hk0 in Hj by lia. split_and!; [done|done|done| |done]. apply hrun_lt_W. done.
      + intros k. destruct (decide (k ≤ k0)) as [Hk|Hk].
        * destruct (hv_mono k k0 Hk) as (A & _ & _). destruct (A (hL k) (le_n _)) as [E1 E2].
          rewrite <-E1, <-E2. apply hv_cur.
        * destruct (fin_const k0 Hk0 k ltac:(lia)) as (E1 & E2 & E3). rewrite Hk0 by lia. rewrite E2, E3. apply hv_cur.
      + intros j Hj. pose proof (Hj k0) as Hj0. unfold hv.
        destruct (hrun_ge (Hs k0) (qs k0) (Ψs k0) (Wk k0) j Hj0) as (E1 & E2 & E3 & _).
        split; [done|]. exists k0. intros k Hk. destruct (fin_const k0 Hk0 k Hk) as (_ & F2 & F3).
        rewrite E1, E3, F2, F3. done.
  Qed.
End limit.

(** ** Fairness of the side runs *)

Lemma hpush_lookup_lt W H q Ψ rs xs i : i < length H → hpush W H q Ψ rs xs !! i = H !! i.
Proof.
  revert H q Ψ xs. induction rs as [|r rs IH]; intros H q Ψ xs Hi; simpl; [done|].
  rewrite IH by (rewrite length_app; simpl; lia). by rewrite lookup_app_l.
Qed.

Lemma hpush_lookup W H q Ψ rs xs n r : rs !! n = Some r →
  ∃ e, hpush W H q Ψ rs xs !! (length H + n) = Some e ∧ sp_ev e = rev_ev r.
Proof.
  revert H q Ψ xs n. induction rs as [|r0 rs IH]; intros H q Ψ xs n Hn; [done|].
  destruct n as [|n]; simpl in Hn |- *.
  - injection Hn as ->. rewrite hpush_lookup_lt by (rewrite length_app; simpl; lia).
    rewrite Nat.add_0_r, lookup_app_r, Nat.sub_diag by lia. by eexists.
  - destruct (IH (H ++ [SPos q (rev_ev r0) Ψ W (default ∅ (head xs))]) (rq r0) (rΨ r0) (tail xs) n Hn) as (e & He & Ee).
    rewrite length_app in He. simpl in He. replace (length H + 1 + n) with (length H + S n) in He by lia.
    by exists e.
Qed.

Lemma rparts_elem rs t : t ∈ rparts rs → ∃ n r, rs !! n = Some r ∧ t ∈ ev_parts (rev_ev r).
Proof.
  induction rs as [|r rs IH]; simpl; [set_solver|]. intros Ht. apply elem_of_union in Ht as [Ht|Ht].
  - by exists 0, r.
  - destruct (IH Ht) as (n & r' & Hn & Ht'). by exists (S n), r'.
Qed.

Lemma tenabled_dom q t : tenabled q t → t ∈ dom q.2.
Proof. intros (ev & q' & [Hst _] & Ht). destruct (istep_parts_some _ _ _ _ Hst Ht) as [? H]. by eapply elem_of_dom_2. Qed.

Section fairproj.
  Context (EM : excluded_middle).
  Context (ρ : orun) (HW : ∀ k, wext (or_W ρ k) (or_W ρ (S k))) (Hfair : ofair ρ).
  Context (Hs : nat → list spos) (qs : nat → config) (Ψs : nat → menv) (qo : nat → config).
  Context (Hstep : ∀ k, ∃ rs xs, Hs (S k) = hpush (or_W ρ k) (Hs k) (qs k) (Ψs k) rs xs ∧
    (qs (S k), Ψs (S k)) = hend (qs k) (Ψs k) rs).
  Context (Hdis : ∀ k, dom (qs k).2 ## dom (qo k).2).
  Context (Hfwd : ∀ k t, tenabled (qs k) t → tenabled (or_q ρ k) t).
  Context (Hpart : ∀ k ev, OpenRun.or_l ρ k = Some ev → ∃ rs xs rs',
    Hs (S k) = hpush (or_W ρ k) (Hs k) (qs k) (Ψs k) rs xs ∧ ev_parts ev ⊆ rparts rs ∪ rparts rs' ∧
    rparts rs' ⊆ dom (qo k).2).

  Lemma side_stuck k0 : (∀ k, k0 ≤ k → hL Hs k = hL Hs k0) → stuck (qs k0).
  Proof.
    intros Hk0 ev q' Hst. destruct (istep_parts_nonempty _ _ _ (proj1 Hst)) as [t Ht].
    assert (tenabled (qs k0) t) as Hen by (by exists ev, q').
    assert (∀ k, k0 ≤ k → qs k = qs k0) as Hc by (intros k Hk; by destruct (fin_const _ _ _ _ Hstep k0 Hk0 k Hk) as (_ & ? & _)).
    destruct (Hfair t k0) as (j & Hj & [Hl|Hn]).
    - destruct (OpenRun.or_l ρ j) as [ev'|] eqn:El; simpl in Hl; [|set_solver].
      destruct (Hpart j ev' El) as (rs & xs & rs' & E1 & E2 & E3).
      assert (rs = []) as ->.
      { pose proof (Hk0 (S j) ltac:(lia)) as H1. pose proof (Hk0 j Hj) as H2. unfold hL in H1, H2.
        rewrite E1, hpush_len in H1. destruct rs; [done|simpl in H1; lia]. }
      assert (t ∈ dom (qo j).2) as Ho by (simpl in E2; set_solver).
      pose proof (tenabled_dom _ _ Hen) as Ha. rewrite <-(Hc j Hj) in Ha. by apply (Hdis j t).
    - apply Hn, Hfwd. by rewrite (Hc j Hj).
  Qed.

  Lemma side_fair ρa :
    (∀ k j, j < hL Hs k → or_q ρa j = or_q (hv (or_W ρ) Hs qs Ψs k) j ∧ OpenRun.or_l ρa j = OpenRun.or_l (hv (or_W ρ) Hs qs Ψs k) j ∧
       or_Ψ ρa j = or_Ψ (hv (or_W ρ) Hs qs Ψs k) j ∧ or_W ρa j = or_W (hv (or_W ρ) Hs qs Ψs k) j ∧
       or_X ρa j = or_X (hv (or_W ρ) Hs qs Ψs k) j) →
    (∀ k, or_q ρa (hL Hs k) = qs k ∧ or_Ψ ρa (hL Hs k) = Ψs k) →
    (∀ j, (∀ k, hL Hs k ≤ j) → OpenRun.or_l ρa j = None ∧
       ∃ k0, ∀ k, k0 ≤ k → or_q ρa j = qs k ∧ or_Ψ ρa j = Ψs k ∧ stuck (qs k)) →
    ofair ρa.
  Proof.
    intros A1 A2 A3 t i.
    destruct (EM (∃ j, i ≤ j ∧ (t ∈ lparts (OpenRun.or_l ρa j) ∨ ¬ tenabled (or_q ρa j) t))) as [H|Hno]; [done|].
    assert (∀ j, i ≤ j → t ∉ lparts (OpenRun.or_l ρa j) ∧ tenabled (or_q ρa j) t) as Hj.
    { intros j Hij. split; [intros Hl; apply Hno; exists j; by split; [|left]|].
      destruct (EM (tenabled (or_q ρa j) t)) as [He|He]; [done|]. exfalso. apply Hno. exists j. by split; [|right]. }
    exfalso.
    destruct (EM (∃ k1, i ≤ hL Hs k1)) as [(k1 & Hk1)|Hb].
    - assert (∀ k, k1 ≤ k → tenabled (qs k) t) as Hen.
      { intros k Hk. destruct (A2 k) as [<- _]. apply Hj. pose proof (hL_mono _ _ _ _ Hstep k1 k Hk) as Hm. lia. }
      destruct (Hfair t k1) as (j & Hj1 & [Hl|Hn]).
      + destruct (OpenRun.or_l ρ j) as [ev'|] eqn:El; simpl in Hl; [|set_solver].
        destruct (Hpart j ev' El) as (rs & xs & rs' & E1 & E2 & E3).
        pose proof (E2 t Hl) as Hl2. apply elem_of_union in Hl2. destruct Hl2 as [Hl2|Hl2].
        * destruct (rparts_elem rs t Hl2) as (n & r & Hn & Ht).
          destruct (hpush_lookup (or_W ρ j) (Hs j) (qs j) (Ψs j) rs xs n r Hn) as (e & He & Ee).
          rewrite <-E1 in He.
          assert (hL Hs j + n < hL Hs (S j)) as Hlt.
          { unfold hL. rewrite E1, hpush_len. apply lookup_lt_Some in Hn. lia. }
          destruct (A1 (S j) (hL Hs j + n) Hlt) as (_ & El' & _ & _).
          unfold hv, hL in El'. simpl in El'. rewrite He in El'.
          pose proof (hL_mono _ _ _ _ Hstep k1 j Hj1) as Hm1.
          apply (proj1 (Hj (hL Hs j + n) ltac:(lia))).
          unfold hL. rewrite El'. simpl. by rewrite Ee.
        * pose proof (tenabled_dom _ _ (Hen j Hj1)) as Ha. apply (Hdis j t Ha). by apply E3.
      + apply Hn, Hfwd, Hen, Hj1.
    - assert (∀ k, hL Hs k ≤ i) as Hle.
      { intros k. destruct (decide (hL Hs k ≤ i)) as [?|Hgt]; [done|]. exfalso. apply Hb. exists k. lia. }
      destruct (A3 i Hle) as (_ & k0 & Hk0). destruct (Hk0 k0 (le_n _)) as (Eq & _ & Hstk).
      destruct (Hj i (le_n _)) as [_ (ev & q' & Hst & _)]. rewrite Eq in Hst. by apply (Hstk ev q').
  Qed.
End fairproj.

(** ** The two side runs of a fair composite run *)

Section sides.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 Ψ : menv) (pa pb p : proc) (Af Bf : world → policy).
  Context (HAf : rpol κ N T R Ψa0 pa Af) (HBf : rpol κ N TUnit R Ψb0 pb Bf).
  Context (ρ : orun) (Hρ : orun_of κ N (λ _ _ _ _, True) R Ψ p ρ) (Hfair : ofair ρ).
  Context (sk : nat → cst).
  Context (Hsk : ∀ k, cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)).
  Context (Hsu : ∀ k, csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (OpenRun.or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))).

  Definition sHa k := c_Ha (sk k). Definition sqa k := c_qa (sk k). Definition sΨa k := c_Ψa (sk k).
  Definition sHb k := c_Hb (sk k). Definition sqb k := c_qb (sk k). Definition sΨb k := c_Ψb (sk k).

  Lemma sk_csplit k : csplit (c_ha (sk k)) (c_hb (sk k)) (sqa k) (sqb k) (or_q ρ k).
  Proof. destruct (Hsk k) as (_ & HJ & _). exact (jinv_csplit _ _ _ _ _ _ _ _ _ (proj1 HJ)). Qed.

  Lemma sk_step_a k : ∃ rs xs, sHa (S k) = hpush (or_W ρ k) (sHa k) (sqa k) (sΨa k) rs xs ∧
    (sqa (S k), sΨa (S k)) = hend (sqa k) (sΨa k) rs.
  Proof.
    pose proof (Hsu k) as H. unfold csucc in H. unfold sHa, sqa, sΨa.
    destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & E1 & E2 & _). by exists ra, xa.
    - rewrite H. by exists [], [].
  Qed.

  Lemma sk_step_b k : ∃ rs xs, sHb (S k) = hpush (or_W ρ k) (sHb k) (sqb k) (sΨb k) rs xs ∧
    (sqb (S k), sΨb (S k)) = hend (sqb k) (sΨb k) rs.
  Proof.
    pose proof (Hsu k) as H. unfold csucc in H. unfold sHb, sqb, sΨb.
    destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & _ & _ & E1 & E2 & _). by exists rb, xb.
    - rewrite H. by exists [], [].
  Qed.

  Lemma sk_part_a k ev : OpenRun.or_l ρ k = Some ev → ∃ rs xs rs',
    sHa (S k) = hpush (or_W ρ k) (sHa k) (sqa k) (sΨa k) rs xs ∧ ev_parts ev ⊆ rparts rs ∪ rparts rs' ∧
    rparts rs' ⊆ dom (sqb k).2.
  Proof.
    intros El. pose proof (Hsu k) as H. rewrite El in H.
    destruct H as (ra & rb & xa & xb & E1 & _ & _ & _ & Ep & _ & Db). exists ra, xa, rb. split_and!; [done|by rewrite Ep|done].
  Qed.

  Lemma sk_part_b k ev : OpenRun.or_l ρ k = Some ev → ∃ rs xs rs',
    sHb (S k) = hpush (or_W ρ k) (sHb k) (sqb k) (sΨb k) rs xs ∧ ev_parts ev ⊆ rparts rs ∪ rparts rs' ∧
    rparts rs' ⊆ dom (sqa k).2.
  Proof.
    intros El. pose proof (Hsu k) as H. rewrite El in H.
    destruct H as (ra & rb & xa & xb & _ & _ & E1 & _ & Ep & Da & _). exists rb, xb, ra. split_and!; [done|rewrite Ep; set_solver|done].
  Qed.

  Lemma HWρ k : wext (or_W ρ k) (or_W ρ (S k)).
  Proof. destruct Hρ as (_ & _ & _ & H & _). apply H. Qed.

  Theorem side_runs :
    (∃ Ra ρa, wext R Ra ∧ orun_of κ N (Af Ra) Ra Ψa0 pa ρa ∧ ofair ρa ∧ rl1 ρa ∧ rl2 ρa ∧
      (∀ k j, j < hL sHa k → or_q ρa j = or_q (hv (or_W ρ) sHa sqa sΨa k) j ∧
         OpenRun.or_l ρa j = OpenRun.or_l (hv (or_W ρ) sHa sqa sΨa k) j ∧
         or_Ψ ρa j = or_Ψ (hv (or_W ρ) sHa sqa sΨa k) j ∧ or_W ρa j = or_W (hv (or_W ρ) sHa sqa sΨa k) j ∧
         or_X ρa j = or_X (hv (or_W ρ) sHa sqa sΨa k) j) ∧
      (∀ k, or_q ρa (hL sHa k) = sqa k ∧ or_Ψ ρa (hL sHa k) = sΨa k) ∧
      (∀ j, (∀ k, hL sHa k ≤ j) → OpenRun.or_l ρa j = None ∧
         ∃ k0, ∀ k, k0 ≤ k → or_q ρa j = sqa k ∧ or_Ψ ρa j = sΨa k ∧ stuck (sqa k)) ∧
      pf2 κ N (Af Ra) Ra Ψa0 pa) ∧
    (∃ Rb ρb, wext R Rb ∧ orun_of κ N (Bf Rb) Rb Ψb0 pb ρb ∧ ofair ρb ∧ rl1 ρb ∧ rl2 ρb ∧
      (∀ k j, j < hL sHb k → or_q ρb j = or_q (hv (or_W ρ) sHb sqb sΨb k) j ∧
         OpenRun.or_l ρb j = OpenRun.or_l (hv (or_W ρ) sHb sqb sΨb k) j ∧
         or_Ψ ρb j = or_Ψ (hv (or_W ρ) sHb sqb sΨb k) j ∧ or_W ρb j = or_W (hv (or_W ρ) sHb sqb sΨb k) j ∧
         or_X ρb j = or_X (hv (or_W ρ) sHb sqb sΨb k) j) ∧
      (∀ k, or_q ρb (hL sHb k) = sqb k ∧ or_Ψ ρb (hL sHb k) = sΨb k) ∧
      (∀ j, (∀ k, hL sHb k ≤ j) → OpenRun.or_l ρb j = None ∧
         ∃ k0, ∀ k, k0 ≤ k → or_q ρb j = sqb k ∧ or_Ψ ρb j = sΨb k ∧ stuck (sqb k)) ∧
      pf2 κ N (Bf Rb) Rb Ψb0 pb).
  Proof.
    split.
    - assert (∀ k, dom (sqa k).2 ## dom (sqb k).2) as Hdis by (intros k; by destruct (sk_csplit k) as (_ & _ & _ & _ & _ & ? & _)).
      assert (∀ k t, tenabled (sqa k) t → tenabled (or_q ρ k) t) as Hfwd by (intros k t; apply (fwd_tenabled _ _ _ _ _ t (sk_csplit k))).
      destruct (side_run κ N R Ψa0 pa Af (λ R' H, proj1 (HAf R' H)) (or_W ρ) HWρ sHa sqa sΨa
        (λ k, proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hsk k)))))))) sk_step_a EM FC
        (side_stuck EM ρ HWρ Hfair sHa sqa sΨa sqb sk_step_a Hdis Hfwd sk_part_a))
        as (Ra & ρa & HRa & Hrun & A1 & A2 & A3).
      destruct (HAf Ra HRa) as (_ & _ & _ & HF2 & HL).
      pose proof (side_fair EM ρ HWρ Hfair sHa sqa sΨa sqb sk_step_a Hdis Hfwd sk_part_a ρa A1 A2 A3) as Hf.
      destruct (HL ρa Hrun Hf) as [L1 L2].
      exists Ra, ρa. done.
    - assert (∀ k, dom (sqb k).2 ## dom (sqa k).2) as Hdis by (intros k; destruct (sk_csplit k) as (_ & _ & _ & _ & _ & ? & _); by symmetry).
      assert (∀ k t, tenabled (sqb k) t → tenabled (or_q ρ k) t) as Hfwd
        by (intros k t; apply (fwd_tenabled _ _ _ _ _ t (csplit_sym _ _ _ _ _ (sk_csplit k)))).
      destruct (side_run κ N R Ψb0 pb Bf (λ R' H, proj1 (HBf R' H)) (or_W ρ) HWρ sHb sqb sΨb
        (λ k, proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hsk k)))))))) sk_step_b EM FC
        (side_stuck EM ρ HWρ Hfair sHb sqb sΨb sqa sk_step_b Hdis Hfwd sk_part_b))
        as (Rb & ρb & HRb & Hrun & A1 & A2 & A3).
      destruct (HBf Rb HRb) as (_ & _ & _ & HF2 & HL).
      pose proof (side_fair EM ρ HWρ Hfair sHb sqb sΨb sqa sk_step_b Hdis Hfwd sk_part_b ρb A1 A2 A3) as Hf.
      destruct (HL ρb Hrun Hf) as [L1 L2].
      exists Rb, ρb. done.
  Qed.
End sides.

(** ** Events of a side run are events of the composite *)

Lemma hpush_lookup_ge W H q Ψ rs xs n e : hpush W H q Ψ rs xs !! (length H + n) = Some e →
  ∃ r, rs !! n = Some r ∧ sp_ev e = rev_ev r.
Proof.
  revert H q Ψ xs n. induction rs as [|r0 rs IH]; intros H q Ψ xs n He; simpl in He.
  - rewrite lookup_ge_None_2 in He by lia. done.
  - destruct n as [|n].
    + rewrite hpush_lookup_lt in He by (rewrite length_app; simpl; lia).
      rewrite Nat.add_0_r, lookup_app_r, Nat.sub_diag in He by lia. simpl in He. injection He as <-. by exists r0.
    + replace (length H + S n) with (length (H ++ [SPos q (rev_ev r0) Ψ W (default ∅ (head xs))]) + n) in He by (rewrite length_app; simpl; lia).
      destruct (IH _ _ _ _ n He) as (r & Hr & Er). by exists r.
Qed.

Lemma rparts_lookup rs n r : rs !! n = Some r → ev_parts (rev_ev r) ⊆ rparts rs.
Proof.
  revert n. induction rs as [|r0 rs IH]; intros n Hn; [done|]. destruct n as [|n]; simpl in Hn |- *.
  - injection Hn as ->. set_solver.
  - pose proof (IH n Hn). set_solver.
Qed.

(** A position between two histories. *)
Lemma find_seg (f : nat → nat) (Hm : ∀ k, f k ≤ f (S k)) i j k' :
  f i ≤ j → j < f k' → ∃ k, i ≤ k ∧ f k ≤ j ∧ j < f (S k).
Proof.
  intros Hi Hk'. assert (i < k') as Hik.
  { destruct (decide (i < k')) as [?|Hge]; [done|].
    assert (∀ a b, a ≤ b → f a ≤ f b) as Hmono by (induction 1; [done|etrans; [done|apply Hm]]).
    pose proof (Hmono k' i ltac:(lia)). lia. }
  induction k' as [|k' IH]; [lia|].
  destruct (decide (j < f k')) as [Hlt|Hge].
  - destruct (decide (i < k')) as [Hik'|Hik']; [by apply IH|].
    assert (i = k') as -> by lia. lia.
  - exists k'. split_and!; [lia|lia|done].
Qed.

Section lift.
  Context (EM : excluded_middle).
  Context (ρ : orun) (Hs : nat → list spos) (qs : nat → config) (Ψs : nat → menv).
  Context (Hstep : ∀ k, ∃ rs xs, Hs (S k) = hpush (or_W ρ k) (Hs k) (qs k) (Ψs k) rs xs ∧
    (qs (S k), Ψs (S k)) = hend (qs k) (Ψs k) rs).
  Context (Hev : ∀ k e n, Hs (S k) !! (hL Hs k + n) = Some e → hL Hs k + n < hL Hs (S k) →
    ∃ ev, OpenRun.or_l ρ k = Some ev ∧ ev_parts (sp_ev e) ⊆ ev_parts ev).

  Lemma side_event_lift ρa i j t :
    (∀ k j, j < hL Hs k → OpenRun.or_l ρa j = OpenRun.or_l (hv (or_W ρ) Hs qs Ψs k) j) →
    (∀ j, (∀ k, hL Hs k ≤ j) → OpenRun.or_l ρa j = None) →
    hL Hs i ≤ j → t ∈ lparts (OpenRun.or_l ρa j) → ∃ k, i ≤ k ∧ t ∈ lparts (OpenRun.or_l ρ k).
  Proof.
    intros A1 A3 Hij Ht.
    destruct (EM (∃ k', j < hL Hs k')) as [(k' & Hk')|Hn].
    2:{ rewrite A3 in Ht; [simpl in Ht; set_solver|]. intros k. destruct (decide (hL Hs k ≤ j)); [done|].
        exfalso. apply Hn. exists k. lia. }
    destruct (find_seg (hL Hs) (hL_step _ _ _ _ Hstep) i j k' Hij Hk') as (k & Hik & H1 & H2).
    rewrite (A1 (S k) j H2) in Ht. unfold hv in Ht. simpl in Ht.
    destruct (Hs (S k) !! j) as [e|] eqn:He; [|simpl in Ht; set_solver].
    replace j with (hL Hs k + (j - hL Hs k)) in He, H2 by lia.
    destruct (Hev k e (j - hL Hs k) He H2) as (ev & El & Hsub).
    exists k. split; [done|]. rewrite El. simpl in Ht |- *. by apply Hsub.
  Qed.
End lift.

Lemma pend_split ha hb qa qb q t : csplit ha hb qa qb q → pend q t → pend qa t ∨ pend qb t.
Proof.
  intros (_ & _ & _ & _ & EM & _) (e' & a' & He & Ha & Hs). rewrite EM in He.
  apply lookup_union_Some_raw in He as [He|[_ He]]; unfold sideM in He; rewrite lookup_fmap in He;
    destruct (_ !! t) as [e|] eqn:E; simpl in He; try done; injection He as <-;
    rewrite act_emap in Ha; destruct (act e) as [a|] eqn:Ea; simpl in Ha; try done; injection Ha as <-;
    apply amap_sess in Hs; [left|right]; by exists e, a.
Qed.

Section lift2.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 Ψ : menv) (pa pb p : proc) (Af Bf : world → policy).
  Context (ρ : orun) (sk : nat → cst).
  Context (Hsk : ∀ k, cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)).
  Context (Hsu : ∀ k, csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (OpenRun.or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))).

  Lemma sk_ev_a k e n : sHa sk (S k) !! (hL (sHa sk) k + n) = Some e → hL (sHa sk) k + n < hL (sHa sk) (S k) →
    ∃ ev, OpenRun.or_l ρ k = Some ev ∧ ev_parts (sp_ev e) ⊆ ev_parts ev.
  Proof.
    intros He Hlt. pose proof (Hsu k) as H. unfold csucc in H. destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & E1 & _ & _ & _ & Ep & _). exists ev. split; [done|].
      unfold sHa, hL in He. rewrite E1 in He. destruct (hpush_lookup_ge _ _ _ _ _ _ _ _ He) as (r & Hr & Er).
      rewrite Er, Ep. pose proof (rparts_lookup ra n r Hr). set_solver.
    - exfalso. unfold sHa, hL in Hlt. rewrite H in Hlt. lia.
  Qed.

  Lemma sk_ev_b k e n : sHb sk (S k) !! (hL (sHb sk) k + n) = Some e → hL (sHb sk) k + n < hL (sHb sk) (S k) →
    ∃ ev, OpenRun.or_l ρ k = Some ev ∧ ev_parts (sp_ev e) ⊆ ev_parts ev.
  Proof.
    intros He Hlt. pose proof (Hsu k) as H. unfold csucc in H. destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & _ & _ & E1 & _ & Ep & _). exists ev. split; [done|].
      unfold sHb, hL in He. rewrite E1 in He. destruct (hpush_lookup_ge _ _ _ _ _ _ _ _ He) as (r & Hr & Er).
      rewrite Er, Ep. pose proof (rparts_lookup rb n r Hr). set_solver.
    - exfalso. unfold sHb, hL in Hlt. rewrite H in Hlt. lia.
  Qed.

  Lemma sk_step_a' k : ∃ rs xs, sHa sk (S k) = hpush (or_W ρ k) (sHa sk k) (sqa sk k) (sΨa sk k) rs xs ∧
    (sqa sk (S k), sΨa sk (S k)) = hend (sqa sk k) (sΨa sk k) rs.
  Proof.
    pose proof (Hsu k) as H. unfold csucc in H. unfold sHa, sqa, sΨa.
    destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & E1 & E2 & _). by exists ra, xa.
    - rewrite H. by exists [], [].
  Qed.

  Lemma sk_step_b' k : ∃ rs xs, sHb sk (S k) = hpush (or_W ρ k) (sHb sk k) (sqb sk k) (sΨb sk k) rs xs ∧
    (sqb sk (S k), sΨb sk (S k)) = hend (sqb sk k) (sΨb sk k) rs.
  Proof.
    pose proof (Hsu k) as H. unfold csucc in H. unfold sHb, sqb, sΨb.
    destruct (OpenRun.or_l ρ k) as [ev|].
    - destruct H as (ra & rb & xa & xb & _ & _ & E1 & E2 & _). by exists rb, xb.
    - rewrite H. by exists [], [].
  Qed.

  Lemma sk_csplit' k : csplit (c_ha (sk k)) (c_hb (sk k)) (sqa sk k) (sqb sk k) (or_q ρ k).
  Proof. destruct (Hsk k) as (_ & HJ & _). exact (jinv_csplit _ _ _ _ _ _ _ _ _ (proj1 HJ)). Qed.

  (** (L1) of the composite from (L1) of the sides, once no side thread is
      starved. *)
  Theorem rl1_lift ρa ρb :
    (∀ k j, j < hL (sHa sk) k → OpenRun.or_l ρa j = OpenRun.or_l (hv (or_W ρ) (sHa sk) (sqa sk) (sΨa sk) k) j) →
    (∀ k, or_q ρa (hL (sHa sk) k) = sqa sk k) →
    (∀ j, (∀ k, hL (sHa sk) k ≤ j) → OpenRun.or_l ρa j = None) →
    (∀ k j, j < hL (sHb sk) k → OpenRun.or_l ρb j = OpenRun.or_l (hv (or_W ρ) (sHb sk) (sqb sk) (sΨb sk) k) j) →
    (∀ k, or_q ρb (hL (sHb sk) k) = sqb sk k) →
    (∀ j, (∀ k, hL (sHb sk) k ≤ j) → OpenRun.or_l ρb j = None) →
    (∀ t k, ¬ tstarve ρa t k) → (∀ t k, ¬ tstarve ρb t k) → rl1 ρa → rl1 ρb →
    ∀ i t, pend (or_q ρ i) t → ∃ j, i ≤ j ∧ t ∈ lparts (OpenRun.or_l ρ j).
  Proof.
    intros A1 A2 A3 B1 B2 B3 Na Nb La Lb i t Hp.
    destruct (pend_split _ _ _ _ _ t (sk_csplit' i) Hp) as [Hpa|Hpb].
    - rewrite <-A2 in Hpa. destruct (La Na _ _ Hpa) as (j & Hj & Ht).
      destruct (side_event_lift EM ρ (sHa sk) (sqa sk) (sΨa sk) sk_step_a' sk_ev_a ρa i j t A1 A3 Hj Ht)
        as (k & Hk & Hkt). by exists k.
    - rewrite <-B2 in Hpb. destruct (Lb Nb _ _ Hpb) as (j & Hj & Ht).
      destruct (side_event_lift EM ρ (sHb sk) (sqb sk) (sΨb sk) sk_step_b' sk_ev_b ρb i j t B1 B3 Hj Ht)
        as (k & Hk & Hkt). by exists k.
  Qed.
End lift2.

(** ** What remains of item 5: the descents *)

(** The facts [side_runs] gives about one side run. *)
Definition sfacts κ N R (Ψ0 : menv) (p : proc) (Af : world → policy) (ρ : orun)
    (Hs : nat → list spos) (qs : nat → config) (Ψs : nat → menv) (Ra : world) (ρa : orun) : Prop :=
  wext R Ra ∧ orun_of κ N (Af Ra) Ra Ψ0 p ρa ∧ ofair ρa ∧ rl1 ρa ∧ rl2 ρa ∧
  (∀ k j, j < hL Hs k → or_q ρa j = or_q (hv (or_W ρ) Hs qs Ψs k) j ∧
     OpenRun.or_l ρa j = OpenRun.or_l (hv (or_W ρ) Hs qs Ψs k) j ∧
     or_Ψ ρa j = or_Ψ (hv (or_W ρ) Hs qs Ψs k) j ∧ or_W ρa j = or_W (hv (or_W ρ) Hs qs Ψs k) j ∧
     or_X ρa j = or_X (hv (or_W ρ) Hs qs Ψs k) j) ∧
  (∀ k, or_q ρa (hL Hs k) = qs k ∧ or_Ψ ρa (hL Hs k) = Ψs k) ∧
  (∀ j, (∀ k, hL Hs k ≤ j) → OpenRun.or_l ρa j = None ∧
     ∃ k0, ∀ k, k0 ≤ k → or_q ρa j = qs k ∧ or_Ψ ρa j = Ψs k ∧ stuck (qs k)) ∧
  pf2 κ N (Af Ra) Ra Ψ0 p.

(** The descents (item 5, open): along a fair composite run with a state
    sequence and its two side runs, (i) a thread starved in a side gives a
    thread starved in the composite, (ii) (L2) of the composite. *)
Definition cDesc κ N T (R : world) (Ψa0 Ψb0 Ψ : menv) (pa pb p : proc) : Prop :=
  ∀ Af Bf, rpol κ N T R Ψa0 pa Af → rpol κ N TUnit R Ψb0 pb Bf →
  ∀ ρ, orun_of κ N (λ _ _ _ _, True) R Ψ p ρ → ofair ρ →
  ∀ sk : nat → cst, (∀ k, cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)) →
  (∀ k, csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (OpenRun.or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))) →
  ∀ Ra ρa Rb ρb, sfacts κ N R Ψa0 pa Af ρ (sHa sk) (sqa sk) (sΨa sk) Ra ρa →
    sfacts κ N R Ψb0 pb Bf ρ (sHb sk) (sqb sk) (sΨb sk) Rb ρb →
  ((∀ t k, ¬ tstarve ρ t k) → (∀ t k, ¬ tstarve ρa t k) ∧ (∀ t k, ¬ tstarve ρb t k)) ∧ rl2 ρ.

Theorem cHL_of_desc (EM : excluded_middle) (FC : functional_choice) κ N T R Ψa0 Ψb0 Ψ pa pb p :
  cDesc κ N T R Ψa0 Ψb0 Ψ pa pb p → cHL κ N T R Ψa0 Ψb0 Ψ pa pb p.
Proof.
  intros HD Af Bf HAf HBf ρ Hρ Hfair sk Hsk Hsu.
  destruct (side_runs EM FC κ N T R Ψa0 Ψb0 Ψ pa pb p Af Bf HAf HBf ρ Hρ Hfair sk Hsk Hsu)
    as [(Ra & ρa & Fa) (Rb & ρb & Fb)].
  destruct (HD Af Bf HAf HBf ρ Hρ Hfair sk Hsk Hsu Ra ρa Rb ρb Fa Fb) as [HS HL2].
  split; [|done].
  intros Hn. destruct (HS Hn) as [Na Nb].
  destruct Fa as (_ & _ & _ & La & _ & A1 & A2 & A3 & _). destruct Fb as (_ & _ & _ & Lb & _ & B1 & B2 & B3 & _).
  eapply (rl1_lift EM FC κ N T R Ψa0 Ψb0 pa pb Af Bf ρ sk Hsk Hsu ρa ρb); [| | | | | |exact Na|exact Nb|exact La|exact Lb].
  - intros k j Hj. apply (A1 k j Hj).
  - intros k. apply (A2 k).
  - intros j Hj. apply (A3 j Hj).
  - intros k j Hj. apply (B1 k j Hj).
  - intros k. apply (B2 k).
  - intros j Hj. apply (B3 j Hj).
Qed.
