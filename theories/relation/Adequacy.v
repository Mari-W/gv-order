(** * Semantic process typing and adequacy (stage S3, Appendix A.3)

      Σ ⊨_W p : T    [sem_ptyped κ_DF W Σ p T]    deadlock freedom
      Σ ⊫_W p : T    [sem_ptyped κ_L W Σ p T]     liveness

    A closed process in P at every level is deadlock free, for every
    cost table ([adequacy_gen]). The finite levels suffice. A τ step
    lowers the level by at most [cmax κ], so the finite level reaches
    every state of a run, and an
    irreducible state is terminated, because P-Stop asks a value of the
    main thread and no session step is open to an empty interface. In
    κ_L the administrative steps cost nothing, so they are read inside
    the least fixpoint of one level, and no state reached admits an
    infinite sequence of them ([live_adequacy]). *)

From GV Require Export lockfree.TauThread lang.ChannelSwap relation.Closure.

Definition sem_ptyped (κ : ctable) (W : world) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∀ n, Prel κ n W Σ T p.

Notation "Σ ⊨_ W p : T" := (sem_ptyped κ_DF W Σ p T)
  (at level 74, W at level 0, p at level 60, T at level 60,
   format "Σ  ⊨_ W  p  :  T").
Notation "Σ ⊫_ W p : T" := (sem_ptyped κ_L W Σ p T)
  (at level 74, W at level 0, p at level 60, T at level 60,
   format "Σ  ⊫_ W  p  :  T").

Lemma chans_of_empty : chans_of ∅ = ∅.
Proof. unfold chans_of. by rewrite dom_empty_L, set_map_empty. Qed.

(** ** Released ends

    A discard releases a restricted channel, and the end that remains, if
    some thread holds it, joins the interface at Skip (Q-Discard). Along a
    run the interface is the interface K of the start, minus the ends
    discarded, plus such ends at Skip. A creation may pick the name of a
    released channel: it is fresh for the process, though some thread may
    hold an end of it in P. Such a run is the image of a run that picks a
    fresh name under a transposition of two names ([istep_swap]), and
    deadlock freedom is invariant under transpositions ([safe_swap]). *)

Definition oinv (K : gset chan) (Σ : senv) (p : proc) : Prop :=
  (∀ c, c ∈ chans_of Σ → c ∈ K ∨ c ∉ p.1) ∧ (K = ∅ → ∀ o S x, Σ !! o = Some (S, x) → idle S).

(** The channel a creation names. *)
Definition ev_newc (ev : event) : option chan :=
  match ev with EvSolo _ (LNew c) _ => Some c | _ => None end.

Lemma istep_tau_chans q ev q' : istep q ev q' → ev_tau ev → ¬ ev_dis ev →
  ∀ c, c ∈ q'.1 → c ∈ q.1 ∨ ev_newc ev = Some c.
Proof.
  destruct 1 as [C M i α e e' Hi Hst Hα|C M i e c0 e' Hi Hst HC Hc0| | | | | | |];
    simpl; intros Hτ Hnd x Hx; try (left; set_solver).
  apply elem_of_union in Hx as [Hx|Hx]; [by left|right]. apply elem_of_singleton in Hx. by subst.
Qed.

Lemma istep_newc q ev q' c : istep q ev q' → ev_newc ev = Some c →
  c ∉ q.1 ∧ c ∉ echans (soup q.2) ∧ q'.1 = q.1 ∪ {[c]}.
Proof.
  destruct 1 as [C M i α e e' Hi Hst Hα| | | | | | | |]; simpl; intros E; try discriminate.
  - destruct Hα as [->| ->]; discriminate.
  - injection E as <-. done.
Qed.

Lemma istep_dis_inv q ev q' : istep q ev q' → ev_dis ev →
  ∃ i o, ev = EvSolo i (LDiscard o) PickNone ∧ q'.1 = q.1 ∖ {[ech o]}.
Proof.
  destruct 1 as [C M i α e e' Hi Hst Hα| | | | | | | |C M i e o e' Hi Hst]; simpl; intros Hd; try done.
  - by destruct Hα as [->| ->].
  - eauto.
Qed.

Lemma ev_newc_swap a b ev : ev_newc (evsw a b ev) = ChannelSwap.cswap a b <$> ev_newc ev.
Proof. destruct ev as [i [] k| |]; done. Qed.

Lemma ev_tau_swap a b ev : ev_tau (evsw a b ev) ↔ ev_tau ev.
Proof. by destruct ev. Qed.

Lemma ev_cls_swap a b c ev : ev_cls c (evsw a b ev) ↔ ev_cls c ev.
Proof. destruct c, ev as [i [] k| |]; simpl; try done; split; intros H; congruence. Qed.

Lemma gswap_disj_fresh a b (X K : gset chan) : a ∉ K → b ∉ K → X ## K → (set_map (ChannelSwap.cswap a b) X : gset chan) ## K.
Proof.
  intros Ha Hb HX c Hc HcK. apply elem_of_map in Hc as (c0 & -> & Hc0).
  unfold ChannelSwap.cswap in HcK. repeat case_decide; subst; try done. exact (HX c0 Hc0 HcK).
Qed.

Lemma pred_out_swap a b K p p' : a ∉ K → b ∉ K →
  pred_out K p p' → pred_out K (psw a b p) (psw a b p').
Proof.
  intros Ha Hb [Hp HK]. split; [by apply preduction_swap|]. by apply gswap_disj_fresh.
Qed.

Lemma nsteps_swap a b K m p p' : a ∉ K → b ∉ K →
  nsteps (pred_out K) m p p' → nsteps (pred_out K) m (psw a b p) (psw a b p').
Proof.
  intros Ha Hb. induction 1 as [|m p1 p2 p3 H _ IH]; [constructor|].
  econstructor; [by apply pred_out_swap|exact IH].
Qed.

Lemma padm_swap a b c p p' : padm c p p' → padm c (psw a b p) (psw a b p').
Proof.
  intros (q & ev & q' & <- & Hst & <- & Hc). exists (qsw a b q), (evsw a b ev), (qsw a b q').
  split_and!; [apply erase_qsw|by apply istep_swap|apply erase_qsw|by apply ev_cls_swap].
Qed.

Lemma acc_swap a b c p : Acc (λ y x, padm c x y) p → Acc (λ y x, padm c x y) (psw a b p).
Proof.
  induction 1 as [p _ IH]. constructor. intros y Hy.
  rewrite <-(psw_invol a b y). apply IH. apply (padm_swap a b) in Hy. by rewrite psw_invol in Hy.
Qed.

Section adequacy.
  Context (κ : ctable).

  (** One τ step, with a name of a creation fresh for the interface. *)
  Lemma Prel_tau_o K n W Σ T q ev q' :
    Prel κ (onat (n + S (cmax κ))) W Σ T (erase q) → oinv K Σ (erase q) → istep q ev q' → ev_tau ev →
    (erase q').1 ## K → (∀ c, ev_newc ev = Some c → c ∉ chans_of Σ) →
    ∃ W' Σ', Prel κ (onat n) W' Σ' T (erase q') ∧ oinv K Σ' (erase q').
  Proof.
    intros HP [Hi Hid] Hst Hτ HK Hnew. unfold erase in Hi, HK; simpl in Hi, HK.
    destruct (Prel_clauses κ _ _ _ _ _ (onat_lt 0 (n + S (cmax κ)) ltac:(lia)) HP W (wext_refl W))
      as (_ & _ & H1 & _ & _ & _ & _ & _ & _ & H8).
    pose proof (ev_cost_le κ ev Hτ) as Hcm.
    assert (∀ W' Σ', at_cost_P (onat (n + S (cmax κ))) (ev_cost κ ev) (Prel κ)
              (Prel κ (onat (n + S (cmax κ)))) W' Σ' T (erase q') → Prel κ (onat n) W' Σ' T (erase q')) as Hac.
    { intros W' Σ' [A1 A2]. destruct (decide (ev_cost κ ev = 0)) as [Hc|Hc].
      - eapply Prel_down; [|exact (A1 Hc)]. apply onat_le. lia.
      - apply (A2 Hc). rewrite oadd_onat. apply onat_le. lia. }
    destruct (decide (ev_dis ev)) as [Hd|Hnd].
    - destruct (istep_dis_inv _ _ _ Hst Hd) as (i & o & -> & Hq1).
      destruct (H8 q i o q' eq_refl Hst) as (_ & Σ' & A2 & A3).
      exists W, Σ'. split; [by apply Hac|].
      destruct A2 as (Σo & Hdo & Hno & Hidl & ->). unfold oinv, erase in *. simpl in *. rewrite Hq1. split.
      + intros c Hc. unfold chans_of in Hc. rewrite dom_union_L, set_map_union_L in Hc.
        apply elem_of_union in Hc as [Hc|Hc].
        * right. apply elem_of_map in Hc as (o' & -> & Ho'). apply Hdo, elem_of_singleton in Ho' as ->.
          rewrite ech_edual. set_solver.
        * apply elem_of_map in Hc as (o' & -> & Ho'). rewrite dom_delete_L in Ho'.
          assert (ech o' ∈ chans_of Σ) as Hc' by (unfold chans_of; apply elem_of_map_2; set_solver).
          destruct (Hi _ Hc') as [HK'|Hn]; [by left|right; set_solver].
      + intros HK0 o' S x Ho'. apply lookup_union_Some_raw in Ho' as [Ho'|[_ Ho']].
        * exact (Hidl _ _ Ho').
        * apply lookup_delete_Some in Ho' as [_ Ho']. exact (Hid HK0 _ _ _ Ho').
    - destruct (H1 q ev q' eq_refl Hst Hτ Hnd) as (W' & _ & A).
      { intros c Hc Hc'. destruct (istep_tau_chans _ _ _ Hst Hτ Hnd c Hc) as [Hc0|Hn].
        - destruct (Hi c Hc') as [HcK|Hn']; [exact (HK c Hc HcK)|done].
        - exact (Hnew c Hn Hc'). }
      exists W', Σ. split; [by apply Hac|]. split; [|done].
      intros c Hc. destruct (Hi c Hc) as [HcK|Hn]; [by left|right]. intros Hc'.
      destruct (istep_tau_chans _ _ _ Hst Hτ Hnd c Hc') as [Hc0|Hn']; [done|].
      exact (Hnew c Hn' Hc).
  Qed.

  (** Along a run, at the level the run has not used up. A property Φ of
      the last state, invariant under transpositions apart from K, follows
      from P at level 1. *)
  Lemma Prel_run K (Φ : proc → Prop) T :
    (∀ W Σ p, Prel κ (onat 1) W Σ T p → oinv K Σ p → Φ p) →
    (∀ a b p, a ∉ K → b ∉ K → Φ (psw a b p) → Φ p) →
    ∀ m W Σ p p', nsteps (pred_out K) m p p' → Prel κ (onat (m * S (cmax κ) + 1)) W Σ T p →
      oinv K Σ p → Φ p'.
  Proof.
    intros HΦ Hsw m. induction m as [|m IH]; intros W Σ p p' Hrun HP Hinv.
    { inversion Hrun; subst. by eapply HΦ. }
    inversion Hrun as [|? ? p1 ? [(q & ev & q' & Eq & Hst & Eq' & Hl) HK1] Hrest]; subst.
    assert (ev_tau ev) as Hτ by done.
    replace (S m * S (cmax κ) + 1) with ((m * S (cmax κ) + 1) + S (cmax κ)) in HP by lia.
    destruct (ev_newc ev) as [c|] eqn:Ec; [destruct (decide (c ∈ chans_of Σ)) as [Hc|Hc]|].
    - (* a creation at a name of the interface: rename the rest of the run *)
      destruct (istep_newc _ _ _ c Hst Ec) as (HcC & HcE & Hq1).
      set (X := (erase q).1 ∪ echans (erase q).2 ∪ chans_of Σ ∪ K ∪ {[c]}).
      set (d := fresh X). assert (d ∉ X) as Hd by apply is_fresh.
      assert (c ∉ K) as HcK by (intros HcK; apply (HK1 c); [simpl; rewrite Hq1; set_solver|done]).
      assert (psw c d (erase q) = erase q) as Ep by (apply psw_fresh; unfold X in Hd; simpl in *; set_solver).
      pose proof (istep_swap c d _ _ _ Hst) as Hst'.
      assert (erase (qsw c d q) = erase q) as Eq0 by (by rewrite erase_qsw, Ep).
      destruct (Prel_tau_o K (m * S (cmax κ) + 1) W Σ T (qsw c d q) (evsw c d ev) (qsw c d q'))
        as (W1 & Σ1 & HP1 & Hinv1).
      + by rewrite Eq0.
      + by rewrite Eq0.
      + exact Hst'.
      + by apply ev_tau_swap.
      + rewrite erase_qsw. simpl. apply gswap_disj_fresh; [done|unfold X in Hd; set_solver|exact HK1].
      + intros c' Hc'. rewrite ev_newc_swap, Ec in Hc'. simpl in Hc'. injection Hc' as <-.
        unfold ChannelSwap.cswap. rewrite decide_True by done. unfold X in Hd. set_solver.
      + rewrite erase_qsw in HP1, Hinv1.
        apply (Hsw c d p'); [done|unfold X in Hd; set_solver|].
        eapply (IH W1 Σ1 _ _); [|exact HP1|exact Hinv1].
        apply nsteps_swap; [done|unfold X in Hd; set_solver|exact Hrest].
    - destruct (Prel_tau_o K (m * S (cmax κ) + 1) W Σ T q ev q') as (W1 & Σ1 & HP1 & Hinv1);
        [done|done|done|done|exact HK1| |].
      + intros c' Hc'. rewrite Ec in Hc'. by injection Hc' as <-.
      + exact (IH W1 Σ1 _ _ Hrest HP1 Hinv1).
    - destruct (Prel_tau_o K (m * S (cmax κ) + 1) W Σ T q ev q') as (W1 & Σ1 & HP1 & Hinv1);
        [done|done|done|done|exact HK1| |].
      + intros c' Hc'. by rewrite Ec in Hc'.
      + exact (IH W1 Σ1 _ _ Hrest HP1 Hinv1).
  Qed.

  (** An irreducible process in P over ends at Skip is terminated: no
      session step is open to such an interface. *)
  Lemma Prel_safe n W Σ T p : olt ozero n → Prel κ n W Σ T p →
    (∀ o S x, Σ !! o = Some (S, x) → idle S) → safe p.
  Proof.
    intros Hn HP Hid. destruct (Prel_clauses κ _ _ _ _ _ Hn HP W (wext_refl W)) as (Hs & _ & Hst).
    destruct (proc_progress p) as [Hirr|(π & p' & Hπ)].
    - left. destruct (Hs Hirr) as (v & E & -> & Hv & HE). exists v, E.
      split_and!; [done|by eapply Vrel_val|done].
    - right. destruct π as [|σ]; [by exists p'|exfalso].
      destruct Hπ as (q & ev & q' & Hq & Hi & Hq' & Hl).
      destruct ev as [| |i σ']; simpl in Hl; try discriminate. injection Hl as ->.
      destruct Hst as (_ & H2 & H3 & H4 & H5 & H6 & H7 & _).
      destruct σ as [o w|o w|o|o b|o b|os].
      + destruct (H2 q i o w q' Hq Hi) as (S0 & ? & ? & ? & ? & ? & ? & ? & ? & A & U & _).
        apply Hid in A. unfold idle in A. by rewrite A in U.
      + destruct (H3 q i o w q' Hq Hi) as (S0 & ? & ? & ? & ? & A & U & _).
        apply Hid in A. unfold idle in A. by rewrite A in U.
      + destruct (H4 q i o q' Hq Hi) as (S0 & ? & A & U & _).
        apply Hid in A. unfold idle in A. by rewrite A in U.
      + destruct (H5 q i o b q' Hq Hi) as (S0 & ? & ? & ? & A & U & _).
        apply Hid in A. unfold idle in A. by rewrite A in U.
      + destruct (H6 q i o b q' Hq Hi) as (S0 & ? & ? & ? & A & U & _).
        apply Hid in A. unfold idle in A. by rewrite A in U.
      + destruct (H7 q i os q' Hq Hi) as (? & ? & S1 & ? & ? & _ & _ & A & _ & [_ U] & _).
        apply Hid in A. by apply U.
  Qed.

  Lemma oinv_empty p : oinv ∅ ∅ p.
  Proof. split; [intros c; rewrite chans_of_empty; set_solver|intros _ o S x; by rewrite lookup_empty]. Qed.

  Lemma rtc_pred_out_empty p p' : pred_star p p' → ∃ m, nsteps (pred_out ∅) m p p'.
  Proof.
    intros H. apply rtc_nsteps_1 in H as [m Hm]. exists m.
    induction Hm as [|m p1 p2 p3 H _ IH]; [constructor|]. econstructor; [|exact IH].
    split; [done|apply disjoint_empty_r].
  Qed.

  Theorem adequacy_gen W T p : sem_ptyped κ W ∅ p T → deadlock_free p.
  Proof.
    intros HP p' Hsteps. destruct (rtc_pred_out_empty _ _ Hsteps) as [m Hm].
    refine (Prel_run ∅ safe T _ _ m W ∅ p p' Hm (HP _) (oinv_empty p)).
    - intros W' Σ q HP' [_ Hid]. exact (Prel_safe (onat 1) W' Σ T q (onat_lt 0 1 ltac:(lia)) HP' (Hid eq_refl)).
    - intros a b q _ _ Hs. rewrite <-(psw_invol a b q). by apply safe_swap.
  Qed.

  (** ** At an interface

      The same argument at an interface Σ, along runs that create no
      channel of Σ. An irreducible state is terminated by P-Stop, and a
      state with a step offers it. *)
  Lemma Prel_progress_ifc n W Σ T p :
    olt ozero n → Prel κ n W Σ T p → terminated p ∨ ∃ π p', pstep p π p'.
  Proof.
    intros Hn HP. destruct (proc_progress p) as [Hirr|Hs]; [left|by right].
    destruct (Prel_clauses κ _ _ _ _ _ Hn HP W (wext_refl W)) as (Hs & _ & _).
    destruct (Hs Hirr) as (v & E & -> & Hv & HE). exists v, E.
    split_and!; [done|by eapply Vrel_val|done].
  Qed.

  Lemma progress_swap a b p : (terminated (psw a b p) ∨ ∃ π p', pstep (psw a b p) π p') →
    terminated p ∨ ∃ π p', pstep p π p'.
  Proof.
    intros [Ht|(π & p' & (q & ev & q' & Eq & Hst & Eq' & Hl))].
    - left. rewrite <-(psw_invol a b p). by apply terminated_swap.
    - right. exists (ev_plabel (evsw a b ev)), (psw a b p'). rewrite <-(psw_invol a b p).
      exists (qsw a b q), (evsw a b ev), (qsw a b q'). rewrite !erase_qsw, Eq, Eq'.
      split_and!; [done|by apply istep_swap|done|done].
  Qed.

  Theorem adequacy_ifc_gen W Σ T p : sem_ptyped κ W Σ p T → deadlock_free_ifc (chans_of Σ) p.
  Proof.
    intros HP p' Hsteps. apply rtc_nsteps_1 in Hsteps as [m Hm].
    refine (Prel_run (chans_of Σ) (λ q, terminated q ∨ ∃ π q', pstep q π q') T _ _ m W Σ p p' Hm (HP _) _).
    - intros W' Σ' q HP' _. exact (Prel_progress_ifc (onat 1) W' Σ' T q (onat_lt 0 1 ltac:(lia)) HP').
    - intros a b q _ _. apply progress_swap.
    - split; [intros c Hc; by left|]. intros HK o S x Ho. exfalso.
      assert (ech o ∈ chans_of Σ) as Hc by (unfold chans_of; apply elem_of_map_2; by eapply elem_of_dom_2).
      by rewrite HK in Hc.
  Qed.
End adequacy.

(** ∅ ⊨_W p : T ⟹ deadlock_free p. *)
Theorem adequacy W T p : ∅ ⊨_W p : T → deadlock_free p.
Proof. apply adequacy_gen. Qed.

(** In κ_L an administrative step costs nothing, so a process in P at any
    level, over ends at Skip, admits no infinite sequence of them. A
    creation at the name of an interface end is the image under a
    transposition of a creation at a fresh name ([acc_swap]). *)
Lemma Prel_acc_live n W Σ T p : olt ozero n → Prel κ_L n W Σ T p → oinv ∅ Σ p →
  Acc (λ y x, pfstep x y) p.
Proof.
  intros Hn HP.
  revert W Σ T p HP. refine (Prel_ind κ_L n (λ W Σ T p, oinv ∅ Σ p → Acc (λ y x, pfstep x y) p) Hn _).
  intros W Σ T p H [Hi Hid]. specialize (Hid eq_refl).
  destruct (Prel_body_elim κ_L _ _ _ _ _ _ _ _ _ H (wext_refl W))
    as (_ & _ & H1 & _ & _ & _ & _ & _ & _ & H8).
  (* a free step that creates no name of Σ *)
  assert (∀ q ev q', erase q = p → istep q ev q' → ev_free ev →
            (∀ c, ev_newc ev = Some c → c ∉ chans_of Σ) → Acc (λ y x, pfstep x y) (erase q')) as Hstep.
  { intros q ev q' Hq Hst Had Hnew. subst p.
    assert (ev_tau ev ∧ ev_cost κ_L ev = 0) as [Hτ Hc] by exact (istep_admin_live _ _ _ Hst Had).
    destruct (decide (ev_dis ev)) as [Hd|Hnd].
    - destruct (istep_dis_inv _ _ _ Hst Hd) as (i & o & -> & Hq1).
      destruct (H8 q i o q' eq_refl Hst) as (_ & Σ' & A2 & [A1 _]).
      apply (proj2 (A1 Hc)). destruct A2 as (Σo & Hdo & Hno & Hidl & ->). unfold oinv, erase in *. simpl in *. rewrite Hq1. split.
      + intros c Hc'. right. unfold chans_of in Hc'. rewrite dom_union_L, set_map_union_L in Hc'.
        apply elem_of_union in Hc' as [Hc'|Hc'].
        * apply elem_of_map in Hc' as (o' & -> & Ho'). apply Hdo, elem_of_singleton in Ho' as ->.
          rewrite ech_edual. set_solver.
        * apply elem_of_map in Hc' as (o' & -> & Ho'). rewrite dom_delete_L in Ho'.
          assert (ech o' ∈ chans_of Σ) as Hc'' by (unfold chans_of; apply elem_of_map_2; set_solver).
          destruct (Hi _ Hc'') as [HK'|Hn']; set_solver.
      + intros _ o' S x Ho'. apply lookup_union_Some_raw in Ho' as [Ho'|[_ Ho']].
        * exact (Hidl _ _ Ho').
        * apply lookup_delete_Some in Ho' as [_ Ho']. exact (Hid _ _ _ Ho').
    - destruct (H1 q ev q' eq_refl Hst Hτ Hnd) as (W' & _ & A1 & _).
      { intros c Hc' Hc''. destruct (istep_tau_chans _ _ _ Hst Hτ Hnd c Hc') as [Hc0|Hn'].
        - destruct (Hi c Hc'') as [HcK|Hn'']; [set_solver|done].
        - exact (Hnew c Hn' Hc''). }
      apply (proj2 (A1 Hc)). split; [|done].
      intros c Hc'. destruct (Hi c Hc') as [HcK|Hn']; [set_solver|right]. intros Hc''.
      destruct (istep_tau_chans _ _ _ Hst Hτ Hnd c Hc'') as [Hc0|Hn'']; [done|].
      exact (Hnew c Hn'' Hc'). }
  constructor. intros p' (q & ev & q' & Hq & Hst & <- & Had).
  destruct (ev_newc ev) as [c|] eqn:Ec; [destruct (decide (c ∈ chans_of Σ)) as [Hc|Hc]|].
  - destruct (istep_newc _ _ _ c Hst Ec) as (HcC & HcE & Hq1).
    set (X := (erase q).1 ∪ echans (erase q).2 ∪ chans_of Σ ∪ {[c]}).
    set (d := fresh X). assert (d ∉ X) as Hd by apply is_fresh.
    assert (psw c d (erase q) = erase q) as Ep by (apply psw_fresh; unfold X in Hd; simpl in *; set_solver).
    rewrite <-(psw_invol c d (erase q')). apply acc_swap.
    rewrite <-erase_qsw. apply (Hstep (qsw c d q) (evsw c d ev) (qsw c d q')).
    + by rewrite erase_qsw, Ep.
    + by apply istep_swap.
    + exact (proj2 (ev_cls_swap c d false ev) Had).
    + intros c' Hc'. rewrite ev_newc_swap, Ec in Hc'. simpl in Hc'. injection Hc' as <-.
      unfold ChannelSwap.cswap. rewrite decide_True by done. unfold X in Hd. set_solver.
  - apply (Hstep q ev q' Hq Hst Had). intros c' Hc'. rewrite Ec in Hc'. by injection Hc' as <-.
  - apply (Hstep q ev q' Hq Hst Had). intros c' Hc'. by rewrite Ec in Hc'.
Qed.

(** ∅ ⊫_W p : T ⟹ deadlock_free p ∧ no_free_divergence p. A force
    costs one unit in κ_L, so only the free steps are read inside one
    level (F3 of .claude/notes/redesign/fable-findings.md). *)
Theorem live_adequacy W T p : ∅ ⊫_W p : T → deadlock_free p ∧ no_free_divergence p.
Proof.
  intros HP. split; [by eapply adequacy_gen|].
  intros q Hq. destruct (rtc_pred_out_empty _ _ Hq) as [m Hm].
  refine (Prel_run κ_L ∅ (λ q, Acc (λ y x, pfstep x y) q) T _ _ m W ∅ p q Hm (HP _) (oinv_empty p)).
  - intros W' Σ q' HP' Hinv. exact (Prel_acc_live (onat 1) W' Σ T q' (onat_lt 0 1 ltac:(lia)) HP' Hinv).
  - intros a b q' _ _ H. rewrite <-(psw_invol a b q'). by apply acc_swap.
Qed.

(** ** Sanity checks

    The terminated process is in P at every level. *)

