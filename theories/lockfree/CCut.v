(** * P-Connect runs, the cut invariant (P_LF v2, stage 3, item 3)

    Along a composite run projected to the two components (lockfree/CSplit.v)
    the interfaces of the components and of the composite stay related by
    [cutinv]. The two side interfaces Ψa, Ψb are renamed into the composite
    names by the side maps ha, hb; their union U holds every end that some
    side offers to its environment. An end of U whose dual end is in U too
    is paired: its channel is restricted in the composite (a cut channel,
    or a fused channel whose two ends one side holds), the two entries make
    a pair within N ([mpair]) at dual points. The other ends of U are the
    composite interface ([ifilt]).

    The invariant does not split U into the side of the cut and the fused
    part: a fused pair (both ends with one side, after a link of two cut
    ends or a message that returns an end to its sender's side) and a cut
    pair obey the same clauses, so a step that moves an end across the cut
    or fuses two pairs keeps U's shape.

    One lemma per kind of composite step at the projection ([cmove]): the
    start ([cutinv_init]), a τ step of one side ([cut_tau_a]), an offer of
    one side to the environment other than a message ([cut_offer_a]), a
    select or a close across the cut ([cut_cross_choice], [cut_cross_close]),
    a select or a close on a fused pair ([cut_two_choice], [cut_two_close]),
    a link of a cut end with a restricted end or an interface end of the
    linking side ([cut_linkx_pick], [cut_linkx_offer]). Side b acting is
    the same lemma after [cutinv_sym] and [csplit_sym]. The messages are
    not done yet. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit.

Local Ltac tss := timeout 20 set_solver.

(** ** The invariant *)

Definition ifilt (U : menv) : menv := filter (λ oe : cend * mentry, edual oe.1 ∉ dom U) U.

Definition upair (N : fuel) (U : menv) : Prop :=
  ∀ o en en', U !! o = Some en → U !! edual o = Some en' → mpair N en en' ∧ en'.1.2 = pt_dual en.1.2.

Definition mcap (N : fuel) (U : menv) : Prop := ∀ o en, U !! o = Some en → fle en.2.2 N.

Definition cU (ha hb : cend → cend) (Ψa Ψb : menv) : menv := mren ha Ψa ∪ mren hb Ψb.

Inductive cutinv (N : fuel) (ha hb : cend → cend) (Ψa Ψb Ψ : menv) (qa qb q : config) : Prop :=
  | CutInv (ci_ka : kinj ha Ψa) (ci_kb : kinj hb Ψb) (ci_disj : mren ha Ψa ##ₘ mren hb Ψb)
      (ci_iface : Ψ = ifilt (cU ha hb Ψa Ψb))
      (ci_pair : upair N (cU ha hb Ψa Ψb)) (ci_cap : mcap N (cU ha hb Ψa Ψb)) (ci_wf : mwf (cU ha hb Ψa Ψb))
      (ci_cut : ∀ o, o ∈ dom (cU ha hb Ψa Ψb) → edual o ∈ dom (cU ha hb Ψa Ψb) →
         ech o ∈ q.1 ∧ ech o ∉ cimg ha qa ∧ ech o ∉ cimg hb qb)
      (ci_free : ∀ o, o ∈ dom Ψ → ech o ∉ q.1).

(** ** Small facts *)

Lemma ifilt_lookup U o en : ifilt U !! o = Some en ↔ U !! o = Some en ∧ edual o ∉ dom U.
Proof. unfold ifilt. rewrite map_lookup_filter_Some. done. Qed.

Lemma ifilt_dom U o : o ∈ dom (ifilt U) ↔ o ∈ dom U ∧ edual o ∉ dom U.
Proof.
  split.
  - intros Hd. apply elem_of_dom in Hd as [en Hen]. apply ifilt_lookup in Hen as [H1 H2]. split; [by eapply elem_of_dom_2|done].
  - intros [Hd H]. apply elem_of_dom in Hd as [en Hen]. apply (elem_of_dom_2 _ _ en). by apply ifilt_lookup.
Qed.

Lemma ifilt_insert_unp U o en : edual o ∉ dom U → o ∈ dom U → ifilt (<[o := en]> U) = <[o := en]> (ifilt U).
Proof.
  intros Hu Ho. apply map_eq. intros o'. apply option_eq. intros en'.
  rewrite ifilt_lookup, dom_insert_L. destruct (decide (o' = o)) as [->|Hne].
  - rewrite !lookup_insert_eq. split; [by intros [? _]|intros ->; split; [done|]]. intros [E|E]%elem_of_union.
    + apply elem_of_singleton in E. by apply (edual_ne o).
    + done.
  - rewrite !lookup_insert_ne by done. rewrite ifilt_lookup. split; intros [H1 H2]; split; try done.
    + intros H. apply H2. apply elem_of_union_r, H.
    + intros [E|E]%elem_of_union; [|done]. apply elem_of_singleton in E. apply Hu. rewrite <-E. apply elem_of_dom_2 in H1. by rewrite edual_edual.
Qed.

Lemma ifilt_insert_pair U o en : edual o ∈ dom U → o ∈ dom U → ifilt (<[o := en]> U) = ifilt U.
Proof.
  intros Hp Ho. apply map_eq. intros o'. apply option_eq. intros en'.
  rewrite !ifilt_lookup, dom_insert_L. destruct (decide (o' = o)) as [->|Hne].
  - rewrite lookup_insert_eq. split; intros [_ H]; exfalso; apply H; [apply elem_of_union_r|]; done.
  - rewrite lookup_insert_ne by done. split; intros [H1 H2]; split; try done.
    + intros H. apply H2. apply elem_of_union_r, H.
    + intros [E|E]%elem_of_union; [|done]. apply elem_of_singleton in E. apply H2. rewrite E. done.
Qed.

Lemma tsum_ok_fle_r N m1 m2 : tsum_ok N m1 m2 → fle m2 N.
Proof. unfold tsum_ok. destruct N, m1, m2; simpl; lia. Qed.

Lemma tsum_ok_fle_l N m1 m2 : tsum_ok N m1 m2 → fle m1 N.
Proof. unfold tsum_ok. destruct N, m1, m2; simpl; lia. Qed.

(** A mixed link keeps the pair in the other order too. *)
Lemma mpair_mixfit_r N en en' ep : mixfit N en en' → mpair N ep en → mpair N ep en'.
Proof.
  intros Hfit [P1 P2]. destruct Hfit as (_ & Hs & Hw & mc & fc & H1 & H2 & H3 & H4). split.
  - unfold tsum_ok, lgt in *. destruct N as [k|]; [|apply fle_inf].
    destruct en as [sx [f m]], en' as [sx' [f' m']], ep as [sp [fp mp]]; simpl in *.
    destruct f, m, m', f', mp, mc, fc; simpl in *; try done; lia.
  - eapply ssub_trans; [exact P2|exact Hs].
Qed.

Lemma mixfit_cap N en en' : mixfit N en en' → fle en'.2.2 N.
Proof. intros (_ & _ & _ & mc & fc & H1 & _). by eapply tsum_ok_fle_r. Qed.

(** The lookups of U. *)
Lemma cU_lookup ha hb Ψa Ψb o en : mren ha Ψa ##ₘ mren hb Ψb →
  cU ha hb Ψa Ψb !! o = Some en ↔ mren ha Ψa !! o = Some en ∨ mren hb Ψb !! o = Some en.
Proof.
  intros Hd. unfold cU. split.
  - intros H. apply lookup_union_Some_raw in H as [H|[_ H]]; tauto.
  - intros [H|H]; [by apply lookup_union_Some_l|by apply lookup_union_Some_r].
Qed.

Lemma cU_dom ha hb Ψa Ψb : dom (cU ha hb Ψa Ψb) = dom (mren ha Ψa) ∪ dom (mren hb Ψb).
Proof. unfold cU. apply dom_union_L. Qed.

Lemma cU_sym ha hb Ψa Ψb : mren ha Ψa ##ₘ mren hb Ψb → cU ha hb Ψa Ψb = cU hb ha Ψb Ψa.
Proof. intros Hd. unfold cU. by apply map_union_comm. Qed.

Lemma cutinv_sym N ha hb Ψa Ψb Ψ qa qb q : cutinv N ha hb Ψa Ψb Ψ qa qb q → cutinv N hb ha Ψb Ψa Ψ qb qa q.
Proof.
  intros [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf]. rewrite (cU_sym _ _ _ _ Hd) in Hi, Hp, Hc, Hw, Hcut.
  constructor; try done; try (by apply map_disjoint_sym).
  intros o H1 H2. destruct (Hcut o H1 H2) as (? & ? & ?). done.
Qed.

Lemma chans_mproj (Ψ : menv) o : o ∈ dom Ψ → ech o ∈ chans_of (mproj Ψ).
Proof. intros H. apply elem_of_chans_of. by rewrite dom_mproj. Qed.

Lemma chans_mproj_inv (Ψ : menv) c : c ∈ chans_of (mproj Ψ) → ∃ o, c = ech o ∧ o ∈ dom Ψ.
Proof. unfold chans_of. intros (o & -> & Ho)%elem_of_map. rewrite dom_mproj in Ho. eauto. Qed.

(** The renaming of an interface depends on the map on its ends only. *)
Lemma mren_ag (h h' : cend → cend) (Ψ : menv) (X : gset chan) :
  (∀ o, ech o ∈ X → h' o = h o) → chans_of (mproj Ψ) ⊆ X → mren h' Ψ = mren h Ψ.
Proof.
  intros Hag HX. apply gren_ext. intros o Ho. rewrite Hag; [done|]. apply HX. by apply chans_mproj.
Qed.

Lemma kinj_ag (h h' : cend → cend) (Ψ : menv) (X : gset chan) :
  (∀ o, ech o ∈ X → h' o = h o) → chans_of (mproj Ψ) ⊆ X → kinj h Ψ → kinj h' Ψ.
Proof.
  intros Hag HX Hk o1 o2 v1 v2 H1 H2 E.
  assert (∀ o v, Ψ !! o = Some v → h' o = h o) as A.
  { intros o v Ho. apply Hag, HX, chans_mproj. by eapply elem_of_dom_2. }
  rewrite (A _ _ H1), (A _ _ H2) in E. by apply (Hk o1 o2 v1 v2).
Qed.

(** The channels an event removes from the restricted ones. *)
Definition evrm (ev : event) : gset chan :=
  match ev with
  | EvSync _ _ (SClose o) => {[ech o]}
  | EvSolo _ _ (PickLink o1 _) => {[ech o1]}
  | EvOffer _ σ => sentc σ
  | _ => ∅
  end.

Lemma istep_C_keep q ev q' : istep q ev q' → q.1 ∖ evrm ev ⊆ q'.1.
Proof. inversion 1; subst; simpl; tss. Qed.

Lemma evnew_evmap g ev : evnew (evmap g ev) = set_map (gch g) (evnew ev).
Proof. destruct ev as [i [| |c| |] k| |]; simpl; try by rewrite set_map_empty. by rewrite set_map_singleton_L. Qed.

Lemma cimg_step' ha ha' qa qa' ea (X : gset chan) :
  istep qa ea qa' → (∀ o, ech o ∈ qa.1 ∪ X → ha' o = ha o) →
  cimg ha' qa' ⊆ cimg ha qa ∪ evnew (evmap ha' ea).
Proof.
  intros Hst Hag c (c0 & -> & Hc0)%elem_of_map. apply (istep_C_sub _ _ _ Hst) in Hc0.
  apply elem_of_union in Hc0 as [Hc0|Hc0].
  - apply elem_of_union_l. assert (gch ha' c0 = gch ha c0) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. by apply elem_of_union_l. }
    by apply elem_of_map_2.
  - apply elem_of_union_r. rewrite evnew_evmap. by apply elem_of_map_2.
Qed.

(** The restricted channels of a side after one of its steps. *)
Lemma cimg_step ha ha' qa qa' ea (X : gset chan) :
  istep qa ea qa' → (∀ o, ech o ∈ live qa ∪ X → ha' o = ha o) →
  cimg ha' qa' ⊆ cimg ha qa ∪ evnew (evmap ha' ea).
Proof.
  intros Hst Hag c (c0 & -> & Hc0)%elem_of_map. apply (istep_C_sub _ _ _ Hst) in Hc0.
  apply elem_of_union in Hc0 as [Hc0|Hc0].
  - apply elem_of_union_l. assert (gch ha' c0 = gch ha c0) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l. by apply live_l. }
    by apply elem_of_map_2.
  - apply elem_of_union_r. rewrite evnew_evmap. by apply elem_of_map_2.
Qed.

(** The channels of the side interface are apart from its restricted ones,
    and from them in the composite names. *)
Lemma cutinv_rinjX N ha hb Ψa Ψb Ψ qa qb q :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → rinjX ha qa (chans_of (mproj Ψa)).
Proof.
  intros [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf] Hcs c c' Hc0 Hc' E. exfalso.
  pose proof Hcs as (Hha & _ & _ & _ & _ & _ & HCa & _).
  apply chans_mproj_inv in Hc' as (o & -> & Ho).
  apply elem_of_dom in Ho as [en Hen].
  assert (gch ha c ∈ cimg ha qa) as Hin by (by apply elem_of_map_2).
  rewrite E, <-(ech_gch ha o Hha) in Hin.
  assert (cU ha hb Ψa Ψb !! ha o = Some en) as HU.
  { apply cU_lookup; [done|]. left. by apply gren_lookup. }
  destruct (decide (edual (ha o) ∈ dom (cU ha hb Ψa Ψb))) as [Hpr|Hun].
  - destruct (Hcut (ha o) ltac:(by eapply elem_of_dom_2) Hpr) as (_ & N1 & _). done.
  - apply (Hf (ha o)); [rewrite Hi; apply ifilt_dom; split; [by eapply elem_of_dom_2|done]|]. by apply HCa.
Qed.

Lemma cutinv_rinjX_b N ha hb Ψa Ψb Ψ qa qb q :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → rinjX hb qb (chans_of (mproj Ψb)).
Proof. intros Hc Hs. eapply cutinv_rinjX; [by apply cutinv_sym|by apply csplit_sym]. Qed.

Lemma cutinv_side_free N ha hb Ψa Ψb Ψ qa qb q :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → chans_of (mproj Ψa) ## qa.1.
Proof.
  intros Hc Hcs c Hc1 Hc2. pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hc Hcs c c Hc2 Hc1 eq_refl).
  destruct Hc as [Hka Hkb Hd Hi Hp Hcp Hw Hcut Hf].
  pose proof Hcs as (Hha & _ & _ & _ & _ & _ & HCa & _).
  apply chans_mproj_inv in Hc1 as (o & -> & Ho). apply elem_of_dom in Ho as [en Hen].
  assert (cU ha hb Ψa Ψb !! ha o = Some en) as HU.
  { apply cU_lookup; [done|]. left. by apply gren_lookup. }
  assert (ech (ha o) ∈ cimg ha qa) as Hin by (rewrite (ech_gch ha o Hha); by apply elem_of_map_2).
  destruct (decide (edual (ha o) ∈ dom (cU ha hb Ψa Ψb))) as [Hpr|Hun].
  - destruct (Hcut (ha o) ltac:(by eapply elem_of_dom_2) Hpr) as (_ & N1 & _). done.
  - apply (Hf (ha o)); [rewrite Hi; apply ifilt_dom; split; [by eapply elem_of_dom_2|done]|]. by apply HCa.
Qed.

(** ** Facts on the events of a side *)

Lemma evmap_picklink g q ea q' i c'' o'' :
  evmap g ea = EvSolo i (LSess (SLink ({[c'']} ∪ {[o'']}))) (PickLink c'' o'') → istep q ea q' →
  ∃ c0 o0, ea = EvSolo i (LSess (SLink ({[c0]} ∪ {[o0]}))) (PickLink c0 o0) ∧ g c0 = c'' ∧ g o0 = o'' ∧ ech c0 ∈ q.1.
Proof.
  intros E Hst. destruct ea as [i0 α k| |]; simpl in E; try discriminate.
  destruct k as [| |c0 o0]; simpl in E; try discriminate. injection E as -> Eα <- <-.
  inversion Hst; subst. exists c0, o0. split_and!; [done|done|done|done].
Qed.

Lemma kinj_insert_in {Y : Type} h (m : gmap cend Y) o v : o ∈ dom m → kinj h m → kinj h (<[o := v]> m).
Proof. intros Ho. apply kinj_mono. rewrite dom_insert_L. tss. Qed.

Lemma evrm_side' ha ha' qa ea qa' (X : gset chan) :
  dcomm ha' → istep qa ea qa' → ev_tau ea → (∀ o, ech o ∈ qa.1 ∪ X → ha' o = ha o) →
  evrm (evmap ha' ea) ⊆ cimg ha qa.
Proof.
  intros Hd Hst Hτ Hag. inversion Hst; subst; simpl; try apply empty_subseteq; try done.
  - intros c ->%elem_of_singleton. rewrite (ech_gch ha' o Hd). unfold cimg. simpl.
    assert (gch ha' (ech o) = gch ha (ech o)) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l. simpl. done. }
    by apply elem_of_map_2.
  - intros c ->%elem_of_singleton. rewrite (ech_gch ha' o1 Hd). unfold cimg. simpl.
    assert (gch ha' (ech o1) = gch ha (ech o1)) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l. simpl. done. }
    by apply elem_of_map_2.
Qed.

(** The channels a τ step of a side removes are restricted channels of the side. *)
Lemma evrm_side ha ha' qa ea qa' (X : gset chan) :
  dcomm ha' → istep qa ea qa' → ev_tau ea → (∀ o, ech o ∈ live qa ∪ X → ha' o = ha o) →
  evrm (evmap ha' ea) ⊆ cimg ha qa.
Proof.
  intros Hd Hst Hτ Hag. inversion Hst; subst; simpl; try apply empty_subseteq; try done.
  - intros c ->%elem_of_singleton. rewrite (ech_gch ha' o Hd). unfold cimg. simpl.
    assert (gch ha' (ech o) = gch ha (ech o)) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l, live_l. simpl. done. }
    by apply elem_of_map_2.
  - intros c ->%elem_of_singleton. rewrite (ech_gch ha' o1 Hd). unfold cimg. simpl.
    assert (gch ha' (ech o1) = gch ha (ech o1)) as ->.
    { unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l, live_l. simpl. done. }
    by apply elem_of_map_2.
Qed.

(** ** A τ step of side a *)

Theorem cut_tau_a N ha hb ha' Ψa Ψa' Ψb Ψ qa qb q qa' q' ea :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa ea qa' → ev_tau ea →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  istep q (evmap ha' ea) q' → q'.1 ## chans_of (mproj Ψ) →
  ctau (Some N) qa.1 ea Ψa Ψa' →
  ∃ Ψ', ctau (Some N) q.1 (evmap ha' ea) Ψ Ψ' ∧ cutinv N ha' hb Ψa' Ψb Ψ' qa' qb q'.
Proof.
  intros [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf] Hcs Hha' Hst Hτ Hag Hst' Hfr [[Hm1 Hm2] Hh].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & HCa & _).
  set (X := qa.1 ∪ chans_of (mproj Ψa)) in *.
  assert (mren ha' Ψa = mren ha Ψa) as EA by (apply (mren_ag ha ha' Ψa X Hag); unfold X; tss).
  assert (kinj ha' Ψa) as Hka' by (apply (kinj_ag ha ha' Ψa X Hag); [unfold X; tss|done]).
  assert (∀ o, o ∈ dom Ψa → ha' o = ha o) as Hago.
  { intros o Ho. apply Hag. unfold X. apply elem_of_union_r. by apply chans_mproj. }
  set (U := cU ha hb Ψa Ψb) in *.
  pose proof (evrm_side' ha ha' qa ea qa' (chans_of (mproj Ψa)) Hha' Hst Hτ Hag) as Hrm.
  pose proof (cimg_step' ha ha' qa qa' ea (chans_of (mproj Ψa)) Hst Hag) as Hcimg'.
  destruct (istep_evnew _ _ _ Hst') as [Hnew _].
  pose proof (istep_C_keep _ _ _ Hst') as HCk.
  assert (∀ o, o ∈ dom U → edual o ∈ dom U → ech o ∈ q'.1 ∧ ech o ∉ cimg ha' qa' ∧ ech o ∉ cimg hb qb) as Hcut'.
  { intros o H1 H2. destruct (Hcut o H1 H2) as (Q & N1 & N2). split_and!.
    - apply HCk. apply elem_of_difference. split; [done|]. intros Y. apply N1, Hrm, Y.
    - intros Y. apply Hcimg' in Y. apply elem_of_union in Y as [Y|Y]; [done|]. by apply (Hnew _ Y).
    - done. }
  assert (∀ o, o ∈ dom Ψ → ech o ∉ q'.1) as Hfr'.
  { intros o Ho Hq. apply (Hfr (ech o) Hq). by apply chans_mproj. }
  assert (∀ c, ech c ∈ qa.1 → ech (ha' c) ∈ q.1) as Hcq.
  { intros c Hc0. rewrite (ech_gch ha' c Hha'). assert (gch ha' (ech c) = gch ha (ech c)) as ->.
    { unfold gch. rewrite Hag; [done|]. unfold X. apply elem_of_union_l. simpl. done. }
    apply HCa. by apply elem_of_map_2. }
  destruct (mlinked_dec qa.1 Ψa ea) as [[o Hml]|Hno].
  - (* a mixed link of the side *)
    destruct (Hm1 o Hml) as (en & en' & Eo & Hfit & ->). destruct Hml as (i & c & Eea & Hc0 & Ho).
    assert (evmap ha' ea = EvSolo i (LSess (SLink ({[ha' c]} ∪ {[ha o]}))) (PickLink (ha' c) (ha o))) as Eev.
    { subst ea. simpl. rewrite set_map_union_L, !set_map_singleton_L, (Hago o Ho). done. }
    assert (U !! ha o = Some en) as HU by (apply cU_lookup; [done|]; left; by apply gren_lookup).
    assert (kinj ha' (<[o := en']> Ψa)) as Hka''.
    { apply kinj_insert_in; [done|done]. }
    assert (mren ha' (<[o := en']> Ψa) = <[ha o := en']> (mren ha Ψa)) as EA'.
    { rewrite gren_insert by done. by rewrite EA, Hago. }
    assert (cU ha' hb (<[o := en']> Ψa) Ψb = <[ha o := en']> U) as EU.
    { unfold cU at 1. rewrite EA'. unfold U, cU. by rewrite insert_union_l. }
    assert (ha o ∈ dom (mren ha Ψa)) as HoA.
    { apply elem_of_dom_2 with en. by apply gren_lookup. }
    assert (<[ha o := en']> (mren ha Ψa) ##ₘ mren hb Ψb) as Hd'.
    { apply map_disjoint_insert_l. split; [|done]. apply eq_None_not_Some. intros [v Hv].
      apply elem_of_dom in HoA as [v' Hv']. eapply map_disjoint_spec; [exact Hd|exact Hv'|exact Hv]. }
    assert (dom (<[ha o := en']> U) = dom U) as Edom.
    { rewrite dom_insert_L. apply elem_of_dom_2 in HU. tss. }
    assert (ech (ha' c) ∈ q.1) as Hcq' by (apply Hcq, Hc0).
    destruct (decide (edual (ha o) ∈ dom U)) as [Hpr|Hun].
    + (* a cut end or a fused end: the composite sees two restricted ends *)
      assert (ha o ∉ dom Ψ) as Hon by (rewrite Hi; intros [_ ?]%ifilt_dom; done).
      exists Ψ. split.
      * split; [split|].
        -- intros o'' (i'' & c'' & E'' & _ & Ho''). rewrite Eev in E''. injection E'' as <- _ <- <-. done.
        -- intros _. done.
        -- intros i'' c'' o'' E'' _. rewrite Eev in E''. injection E'' as <- _ <- <-. right.
           by destruct (Hcut (ha o) ltac:(by eapply elem_of_dom_2) Hpr) as (? & _).
      * constructor.
        -- done.
        -- done.
        -- rewrite EA'. done.
        -- rewrite EU. rewrite ifilt_insert_pair; [done|done|by eapply elem_of_dom_2].
        -- rewrite EU. intros p e1 e2 L1 L2.
           assert (fle en.2.1 en.2.2) as Hwe by (by apply (Hw (ha o))).
           destruct (decide (p = ha o)) as [->|Hne1].
           ++ rewrite lookup_insert_eq in L1. injection L1 as <-.
              rewrite lookup_insert_ne in L2 by (apply not_eq_sym, edual_ne). destruct (Hp _ _ _ HU L2) as [P1 P2].
              split; [by eapply mpair_mixfit|]. destruct Hfit as (Ex & _). by rewrite Ex.
           ++ rewrite lookup_insert_ne in L1 by done. destruct (decide (edual p = ha o)) as [E|Hne2].
              ** rewrite E, lookup_insert_eq in L2. injection L2 as <-.
                 assert (U !! edual p = Some en) as HU' by (by rewrite E).
                 destruct (Hp _ _ _ L1 HU') as [P1 P2]. split; [by eapply mpair_mixfit_r|].
                 destruct Hfit as (Ex & _). by rewrite Ex.
              ** rewrite lookup_insert_ne in L2 by done. by apply (Hp p).
        -- rewrite EU. intros p e Lp. destruct (decide (p = ha o)) as [->|Hne].
           ++ rewrite lookup_insert_eq in Lp. injection Lp as <-. by eapply mixfit_cap.
           ++ rewrite lookup_insert_ne in Lp by done. by apply (Hc p).
        -- rewrite EU. apply mwf_insert; [done|by eapply mixfit_mwf].
        -- rewrite EU, Edom. done.
        -- intros p Hp'. by apply Hfr'.
    + (* an interface end of the composite: a mixed link there too *)
      assert (Ψ !! ha o = Some en) as HΨ by (rewrite Hi; by apply ifilt_lookup).
      exists (<[ha o := en']> Ψ). split.
      * split; [split|].
        -- intros o'' (i'' & c'' & E'' & _ & Ho''). rewrite Eev in E''. injection E'' as <- _ <- <-.
           exists en, en'. done.
        -- intros Hn. exfalso. apply (Hn (ha o)). exists i, (ha' c). split_and!; [done|done|by eapply elem_of_dom_2].
        -- intros i'' c'' o'' E'' _. rewrite Eev in E''. injection E'' as <- _ <- <-. left. by eapply elem_of_dom_2.
      * constructor.
        -- done.
        -- done.
        -- rewrite EA'. done.
        -- rewrite EU, Hi. symmetry. apply ifilt_insert_unp; [done|by eapply elem_of_dom_2].
        -- rewrite EU. intros p e1 e2 L1 L2.
           destruct (decide (p = ha o)) as [->|Hne1].
           ++ exfalso. apply Hun. rewrite <-Edom. by eapply elem_of_dom_2.
           ++ rewrite lookup_insert_ne in L1 by done. destruct (decide (edual p = ha o)) as [E|Hne2].
              ** exfalso. apply Hun. rewrite <-E, edual_edual. by eapply elem_of_dom_2.
              ** rewrite lookup_insert_ne in L2 by done. by apply (Hp p).
        -- rewrite EU. intros p e Lp. destruct (decide (p = ha o)) as [->|Hne].
           ++ rewrite lookup_insert_eq in Lp. injection Lp as <-. by eapply mixfit_cap.
           ++ rewrite lookup_insert_ne in Lp by done. by apply (Hc p).
        -- rewrite EU. apply mwf_insert; [done|by eapply mixfit_mwf].
        -- rewrite EU, Edom. done.
        -- intros p Hp'. rewrite dom_insert_L in Hp'. apply Hfr'. apply elem_of_dom_2 in HΨ. tss.
  - (* no mixed link of the side, none of the composite *)
    rewrite (Hm2 Hno).
    assert (∀ i c'' o'', evmap ha' ea = EvSolo i (LSess (SLink ({[c'']} ∪ {[o'']}))) (PickLink c'' o'') →
      ech c'' ∈ q.1 → (o'' ∈ dom Ψ → False) ∧ (o'' ∈ dom Ψ ∨ ech o'' ∈ q.1)) as Hlk.
    { intros i c'' o'' E'' Hc''. destruct (evmap_picklink _ _ _ _ _ _ _ E'' Hst) as (c0 & o0 & Eea & <- & <- & Hc0).
      destruct (Hh i c0 o0 Eea Hc0) as [Ho0|Ho0].
      - destruct (Hno o0). exists i, c0. done.
      - assert (ech (ha' o0) ∈ q.1) as Hq by (by apply Hcq). split; [|by right].
        intros Hin. apply (Hf _ Hin Hq). }
    exists Ψ. split.
    + apply ctau_keep.
      * intros o'' (i'' & c'' & E'' & Hc'' & Ho''). by apply (Hlk i'' c'' o'' E'' Hc'').
      * intros i'' c'' o'' E'' Hc''. by apply (Hlk i'' c'' o'' E'' Hc'').
    + assert (cU ha' hb Ψa Ψb = U) as EU by (unfold cU, U; by rewrite EA).
      constructor; try rewrite EU; try done; try (by rewrite EA); try (intros p Hp'; by apply Hfr').
Qed.

(** ** Updates of U at one unpaired end *)

Lemma ifilt_delete_unp U o : edual o ∉ dom U → ifilt (delete o U) = delete o (ifilt U).
Proof.
  intros Hu. apply map_eq. intros o'. apply option_eq. intros en'.
  rewrite ifilt_lookup, dom_delete_L. destruct (decide (o' = o)) as [->|Hne].
  - rewrite !lookup_delete_eq. split; [by intros [? _]|done].
  - rewrite !lookup_delete_ne by done. rewrite ifilt_lookup. split; intros [H1 H2]; split; try done.
    + intros H. apply H2. apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
      apply Hu. rewrite <-E, edual_edual. by eapply elem_of_dom_2.
    + intros H. apply H2. by apply elem_of_difference in H as [H _].
Qed.

Lemma upair_delete N U o : upair N U → upair N (delete o U).
Proof. intros H p e1 e2 L1 L2. apply lookup_delete_Some in L1 as [_ L1], L2 as [_ L2]. by apply (H p). Qed.

Lemma mcap_delete N U o : mcap N U → mcap N (delete o U).
Proof. intros H p e L. apply lookup_delete_Some in L as [_ L]. by apply (H p). Qed.

Lemma upair_insert_unp N U o e : edual o ∉ dom U → upair N U → upair N (<[o := e]> U).
Proof.
  intros Hu H p e1 e2 L1 L2. destruct (decide (p = o)) as [->|Hne1].
  - rewrite lookup_insert_ne in L2 by (apply not_eq_sym, edual_ne). exfalso. apply Hu. by eapply elem_of_dom_2.
  - rewrite lookup_insert_ne in L1 by done. destruct (decide (edual p = o)) as [E|Hne2].
    + exfalso. apply Hu. rewrite <-E, edual_edual. by eapply elem_of_dom_2.
    + rewrite lookup_insert_ne in L2 by done. by apply (H p).
Qed.

Lemma mcap_insert N U o e : fle e.2.2 N → mcap N U → mcap N (<[o := e]> U).
Proof.
  intros He H p e' L. destruct (decide (p = o)) as [->|Hne].
  - rewrite lookup_insert_eq in L. by injection L as <-.
  - rewrite lookup_insert_ne in L by done. by apply (H p).
Qed.

(** Updates of a side interface, seen in U. *)
Lemma cU_insert_a ha hb Ψa Ψb oa e : kinj ha Ψa → oa ∈ dom Ψa → mren ha Ψa ##ₘ mren hb Ψb →
  cU ha hb (<[oa := e]> Ψa) Ψb = <[ha oa := e]> (cU ha hb Ψa Ψb) ∧ mren ha (<[oa := e]> Ψa) ##ₘ mren hb Ψb ∧
  kinj ha (<[oa := e]> Ψa).
Proof.
  intros Hk Ho Hd. assert (kinj ha (<[oa := e]> Ψa)) as Hk' by (by apply kinj_insert_in).
  assert (mren ha (<[oa := e]> Ψa) = <[ha oa := e]> (mren ha Ψa)) as E by (by rewrite gren_insert).
  assert (ha oa ∈ dom (mren ha Ψa)) as HoA.
  { apply elem_of_dom in Ho as [v Hv]. apply elem_of_dom_2 with v. by apply gren_lookup. }
  split_and!; [unfold cU; rewrite E; by rewrite insert_union_l| |done].
  rewrite E. apply map_disjoint_insert_l. split; [|done]. apply eq_None_not_Some. intros [v Hv].
  apply elem_of_dom in HoA as [v' Hv']. eapply map_disjoint_spec; [exact Hd|exact Hv'|exact Hv].
Qed.

Lemma cU_delete_a ha hb Ψa Ψb oa : kinj ha Ψa → oa ∈ dom Ψa → mren ha Ψa ##ₘ mren hb Ψb →
  cU ha hb (delete oa Ψa) Ψb = delete (ha oa) (cU ha hb Ψa Ψb) ∧ mren ha (delete oa Ψa) ##ₘ mren hb Ψb ∧
  kinj ha (delete oa Ψa).
Proof.
  intros Hk Ho Hd. assert (kinj ha (delete oa Ψa)) as Hk' by (apply (kinj_mono _ Ψa); [rewrite dom_delete_L; tss|done]).
  assert (mren ha (delete oa Ψa) = delete (ha oa) (mren ha Ψa)) as E by (by rewrite gren_delete).
  assert (ha oa ∈ dom (mren ha Ψa)) as HoA.
  { apply elem_of_dom in Ho as [v Hv]. apply elem_of_dom_2 with v. by apply gren_lookup. }
  split_and!; [|rewrite E; by apply map_disjoint_delete_l|done].
  unfold cU. rewrite E, delete_union. f_equal. symmetry. apply delete_id.
  apply eq_None_not_Some. intros [v Hv]. apply elem_of_dom in HoA as [v' Hv'].
  eapply map_disjoint_spec; [exact Hd|exact Hv'|exact Hv].
Qed.

(** A two-element set of ends seen through a map injective on it. *)
Lemma set_map_pair (h : cend → cend) (os : gset cend) o1 o2 :
  set_map h os = ({[o1]} ∪ {[o2]} : gset cend) → o1 ≠ o2 →
  (∀ a b, a ∈ os → b ∈ os → h a = h b → a = b) →
  ∃ a b, os = {[a]} ∪ {[b]} ∧ h a = o1 ∧ h b = o2 ∧ a ≠ b.
Proof.
  intros E Hne Hi.
  assert (o1 ∈ (set_map h os : gset cend)) as (a & Ea & Ha)%elem_of_map by (rewrite E; tss).
  assert (o2 ∈ (set_map h os : gset cend)) as (b & Eb & Hb)%elem_of_map by (rewrite E; tss).
  exists a, b. split_and!; [|done|done|intros ->; congruence].
  apply set_eq. intros x. split; [|tss]. intros Hx.
  assert (h x ∈ (set_map h os : gset cend)) as Hhx by (by apply elem_of_map_2).
  rewrite E in Hhx. apply elem_of_union in Hhx as [Hhx|Hhx]; apply elem_of_singleton in Hhx.
  - rewrite (Hi x a Hx Ha) by congruence. tss.
  - rewrite (Hi x b Hx Hb) by congruence. tss.
Qed.

(** An unpaired end of U whose holder is side a is an interface end of
    the composite, at its side a entry. *)
Lemma cutinv_lookup_a N ha hb Ψa Ψb Ψ qa qb q oa en :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → Ψa !! oa = Some en →
  cU ha hb Ψa Ψb !! ha oa = Some en.
Proof. intros [Hka _ Hd _ _ _ _ _ _] H. apply cU_lookup; [done|]. left. by apply gren_lookup. Qed.

Lemma cutinv_iface_a N ha hb Ψa Ψb Ψ qa qb q oa en en' :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → Ψa !! oa = Some en → Ψ !! ha oa = Some en' →
  en' = en ∧ edual (ha oa) ∉ dom (cU ha hb Ψa Ψb).
Proof.
  intros Hc Ha HΨ. pose proof (cutinv_lookup_a _ _ _ _ _ _ _ _ _ _ _ Hc Ha) as HU.
  destruct Hc as [_ _ _ Hi _ _ _ _ _]. rewrite Hi in HΨ. apply ifilt_lookup in HΨ as [HΨ Hn].
  rewrite HU in HΨ. by injection HΨ as ->.
Qed.

(** ** An offer of side a to the environment of the composite: close,
    select, branch, link

    The environment of the composite chose Ψ'. The side offers the same
    label in its own names, on ends of its interface (the side's Q
    clauses name them, [sends σa ⊆ dom Ψa]); the entries agree, so the
    side's interface follows the same Q clause and U changes at unpaired
    ends only. *)

Theorem cut_offer_a κ N ha hb ha' Ψa Ψb Ψ Ψ' W W' K qa qb q qa' q'' i σa :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa (EvOffer i σa) qa' → (∀ o v, σa ≠ SSend o v) → (∀ o v, σa ≠ SRecv o v) →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  sends σa ⊆ dom Ψa →
  istep q (EvOffer i (smap ha' σa)) q'' →
  ooffer κ N q.1 (smap ha' σa) Ψ W Ψ' W' K →
  ∃ Ψa', ooffer κ N qa.1 σa Ψa W Ψa' W' ∅ ∧ cutinv N ha' hb Ψa' Ψb Ψ' qa' qb (q''.1 ∪ K, q''.2).
Proof.
  intros Hci Hcs Hha' Hst Hns Hnr Hag Hsd Hst' Ho.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & HCa & _).
  set (X := live qa ∪ chans_of (mproj Ψa)) in *.
  assert (mren ha' Ψa = mren ha Ψa) as EA by (apply (mren_ag ha ha' Ψa X Hag); unfold X; tss).
  assert (kinj ha' Ψa) as Hka' by (apply (kinj_ag ha ha' Ψa X Hag); [unfold X; tss|done]).
  assert (∀ o, o ∈ dom Ψa → ha' o = ha o) as Hago.
  { intros o Ho'. apply Hag. unfold X. apply elem_of_union_r. by apply chans_mproj. }
  assert (cU ha' hb Ψa Ψb = cU ha hb Ψa Ψb) as EU by (unfold cU; by rewrite EA).
  assert (mren ha' Ψa ##ₘ mren hb Ψb) as Hd' by (by rewrite EA).
  set (U := cU ha hb Ψa Ψb) in *.
  (* the channels *)
  assert (q''.1 = q.1) as Eq''.
  { pose proof (offer_C _ _ _ _ Hst') as H1.
    pose proof (istep_C_keep _ _ _ Hst') as Hk. simpl in Hk.
    destruct σa as [o0 v0|o0 v0| | | |]; [by destruct (Hns o0 v0)|by destruct (Hnr o0 v0)|..]; simpl in Hk; apply set_eq; intros c0; split; intros Hc0; tss. }
  assert (cimg ha' qa' ⊆ cimg ha qa) as Hcimg'.
  { pose proof (cimg_step ha ha' qa qa' _ (chans_of (mproj Ψa)) Hst Hag) as H. simpl in H. tss. }
  assert (∀ U' Ψ'' : menv, dom U' ⊆ dom U → dom Ψ'' ⊆ dom Ψ → K = ∅ →
    (∀ o, o ∈ dom U' → edual o ∈ dom U' → ech o ∈ (q''.1 ∪ K, q''.2).1 ∧ ech o ∉ cimg ha' qa' ∧ ech o ∉ cimg hb qb) ∧
    (∀ o, o ∈ dom Ψ'' → ech o ∉ (q''.1 ∪ K, q''.2).1)) as Hfin.
  { intros U' Ψ'' HU HΨ ->. simpl. rewrite Eq'', union_empty_r_L. split.
    - intros o H1 H2. destruct (Hcut o (HU _ H1) (HU _ H2)) as (? & ? & ?). split_and!; [done| |done].
      intros Y. by apply Hcimg' in Y.
    - intros o H. by apply Hf, HΨ. }
  destruct σa as [oa v|oa v|oa|oa b|oa b|os]; [by destruct (Hns oa v)|by destruct (Hnr oa v)| | | |].
  - (* close *)
    simpl in Ho. destruct Ho as (-> & -> & S0 & x & fm & HΨ & HS & ->).
    assert (oa ∈ dom Ψa) as Hoa by (apply Hsd; simpl; tss).
    apply elem_of_dom in Hoa as [ena Hena].
    rewrite (Hago oa) in HΨ |- * by (by eapply elem_of_dom_2).
    destruct (cutinv_iface_a _ _ _ _ _ _ _ _ _ _ _ _ Hci Hena HΨ) as [<- Hun].
    exists (delete oa Ψa). split.
    { split; [done|]. split; [done|]. exists S0, x, fm. done. }
    destruct (cU_delete_a ha' hb Ψa Ψb oa Hka' ltac:(by eapply elem_of_dom_2) Hd') as (EU' & Hd'' & Hk'').
    rewrite EU, (Hago oa) in EU' by (by eapply elem_of_dom_2). fold U in EU'.
    destruct (Hfin (delete (ha oa) U) (delete (ha oa) Ψ)) as [Hc1 Hc2]; [rewrite dom_delete_L; tss|rewrite dom_delete_L; tss|done|].
    constructor; try rewrite EU'; try done.
    + rewrite Hi. rewrite ifilt_delete_unp; [done|exact Hun].
    + by apply upair_delete.
    + by apply mcap_delete.
    + by apply mwf_delete.
  - (* select *)
    simpl in Ho. destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨ & HS & ->).
    assert (oa ∈ dom Ψa) as Hoa by (apply Hsd; simpl; tss).
    apply elem_of_dom in Hoa as [ena Hena].
    rewrite (Hago oa) in HΨ |- * by (by eapply elem_of_dom_2).
    destruct (cutinv_iface_a _ _ _ _ _ _ _ _ _ _ _ _ Hci Hena HΨ) as [<- Hun].
    exists (<[oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψa). split.
    { split; [done|]. split; [done|]. exists S0, x, fm, S1, S2. done. }
    destruct (cU_insert_a ha' hb Ψa Ψb oa ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) Hka' ltac:(by eapply elem_of_dom_2) Hd')
      as (EU' & Hd'' & Hk'').
    rewrite EU, (Hago oa) in EU' by (by eapply elem_of_dom_2). fold U in EU'.
    assert (U !! ha oa = Some ((S0, x), fm)) as HU by (by eapply cutinv_lookup_a).
    destruct (Hfin (<[ha oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> U)
      (<[ha oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψ)) as [Hc1 Hc2];
      [rewrite dom_insert_L; apply elem_of_dom_2 in HU; tss|rewrite dom_insert_L; apply elem_of_dom_2 in HΨ; tss|done|].
    constructor; try rewrite EU'; try done.
    + rewrite Hi. symmetry. apply ifilt_insert_unp; [done|by eapply elem_of_dom_2].
    + by apply upair_insert_unp.
    + apply mcap_insert; [simpl; apply (Hc _ _ HU)|done].
    + apply mwf_insert; [done|apply fle_refl].
  - (* branch *)
    simpl in Ho. destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨ & HS & ->).
    assert (oa ∈ dom Ψa) as Hoa by (apply Hsd; simpl; tss).
    apply elem_of_dom in Hoa as [ena Hena].
    rewrite (Hago oa) in HΨ |- * by (by eapply elem_of_dom_2).
    destruct (cutinv_iface_a _ _ _ _ _ _ _ _ _ _ _ _ Hci Hena HΨ) as [<- Hun].
    exists (<[oa := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> Ψa). split.
    { split; [done|]. split; [done|]. exists S0, x, fm, S1, S2. done. }
    destruct (cU_insert_a ha' hb Ψa Ψb oa ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2)) Hka' ltac:(by eapply elem_of_dom_2) Hd')
      as (EU' & Hd'' & Hk'').
    rewrite EU, (Hago oa) in EU' by (by eapply elem_of_dom_2). fold U in EU'.
    assert (U !! ha oa = Some ((S0, x), fm)) as HU by (by eapply cutinv_lookup_a).
    destruct (Hfin (<[ha oa := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> U)
      (<[ha oa := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2))]> Ψ)) as [Hc1 Hc2];
      [rewrite dom_insert_L; apply elem_of_dom_2 in HU; tss|rewrite dom_insert_L; apply elem_of_dom_2 in HΨ; tss|done|].
    constructor; try rewrite EU'; try done.
    + rewrite Hi. symmetry. apply ifilt_insert_unp; [done|by eapply elem_of_dom_2].
    + by apply upair_insert_unp.
    + apply mcap_insert; [simpl; apply (Hc _ _ HU)|done].
    + apply mwf_insert; [done|apply fle_refl].
  - (* link of two interface ends *)
    simpl in Ho. destruct Ho as (-> & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & Eos & Hne & H1 & H2 & ->).
    destruct (set_map_pair ha' os o1 o2 Eos Hne) as (a & b & -> & Ea & Eb & Hab).
    { intros a b Ha Hb E. apply Hsd in Ha, Hb. simpl in Ha, Hb.
      apply elem_of_dom in Ha as [va Hva]. apply elem_of_dom in Hb as [vb Hvb]. by apply (Hka' a b va vb). }
    assert (a ∈ dom Ψa) as Ha by (apply Hsd; simpl; tss).
    assert (b ∈ dom Ψa) as Hb by (apply Hsd; simpl; tss).
    rewrite (Hago a Ha) in Ea. rewrite (Hago b Hb) in Eb. subst o1 o2.
    apply elem_of_dom in Ha as [ena Hena]. apply elem_of_dom in Hb as [enb Henb].
    destruct (cutinv_iface_a _ _ _ _ _ _ _ _ _ _ _ _ Hci Hena H1) as [<- Hun1].
    destruct (cutinv_iface_a _ _ _ _ _ _ _ _ _ _ _ _ Hci Henb H2) as [<- Hun2].
    exists (delete a (delete b Ψa)). split.
    { split; [done|]. split; [done|]. exists a, b, S1, S2, x, fm1, fm2. done. }
    destruct (cU_delete_a ha' hb Ψa Ψb b Hka' ltac:(by eapply elem_of_dom_2) Hd') as (EU1 & Hd1 & Hk1).
    destruct (cU_delete_a ha' hb (delete b Ψa) Ψb a Hk1 ltac:(rewrite dom_delete_L; apply elem_of_dom_2 in Hena; tss) Hd1)
      as (EU2 & Hd2 & Hk2).
    rewrite EU1, EU, (Hago b) in EU2 by (by eapply elem_of_dom_2).
    rewrite (Hago a) in EU2 by (by eapply elem_of_dom_2). fold U in EU2.
    assert (ha a ≠ ha b) as Hne' by done.
    destruct (Hfin (delete (ha a) (delete (ha b) U)) (delete (ha a) (delete (ha b) Ψ))) as [Hc1 Hc2];
      [rewrite !dom_delete_L; tss|rewrite !dom_delete_L; tss|done|].
    constructor; try rewrite EU2; try done.
    + rewrite Hi. rewrite ifilt_delete_unp; [by rewrite (ifilt_delete_unp U (ha b) Hun2)|].
      rewrite dom_delete_L. tss.
    + by apply upair_delete, upair_delete.
    + by apply mcap_delete, mcap_delete.
    + by apply mwf_delete, mwf_delete.
Qed.

(** ** Updates of U at a pair *)

Lemma upair_pair_update N U o e1 e2 : o ∈ dom U → edual o ∈ dom U → upair N U →
  mpair N e1 e2 → mpair N e2 e1 → e2.1.2 = pt_dual e1.1.2 →
  upair N (<[o := e1]> (<[edual o := e2]> U)) ∧ ifilt (<[o := e1]> (<[edual o := e2]> U)) = ifilt U.
Proof.
  intros Ho Ho' H P12 P21 Ep. assert (o ≠ edual o) as Hne by (apply not_eq_sym, edual_ne). split.
  - intros p f1 f2 L1 L2. destruct (decide (p = o)) as [->|Hn1].
    + rewrite lookup_insert_eq in L1. injection L1 as <-.
      rewrite lookup_insert_ne, lookup_insert_eq in L2 by done. injection L2 as <-. done.
    + rewrite lookup_insert_ne in L1 by done. destruct (decide (p = edual o)) as [->|Hn2].
      * rewrite lookup_insert_eq in L1. injection L1 as <-. rewrite edual_edual, lookup_insert_eq in L2.
        injection L2 as <-. split; [done|]. by rewrite Ep, pt_dual_dual.
      * rewrite lookup_insert_ne in L1 by done.
        rewrite !lookup_insert_ne in L2 by (intros E; first [apply Hn2; rewrite E, edual_edual; done|apply Hn1; symmetry; by apply edual_inj]).
        by apply (H p).
  - rewrite ifilt_insert_pair; [|rewrite dom_insert_L; tss|rewrite dom_insert_L; tss].
    rewrite ifilt_insert_pair; [done|rewrite edual_edual; done|done].
Qed.

Lemma ifilt_delete_pair U o : o ∈ dom U → edual o ∈ dom U → ifilt (delete o (delete (edual o) U)) = ifilt U.
Proof.
  intros Ho Ho'. apply map_eq. intros p. apply option_eq. intros f.
  rewrite !ifilt_lookup, !dom_delete_L.
  destruct (decide (p = o)) as [->|Hn1]; [rewrite lookup_delete_eq; split; [by intros [? _]|by intros [_ ?]]|].
  destruct (decide (p = edual o)) as [->|Hn2].
  { rewrite lookup_delete_ne, lookup_delete_eq by done. split; [by intros [? _]|]. intros [_ Hn]. by rewrite edual_edual in Hn. }
  rewrite !lookup_delete_ne by done. split; intros [H1 H2]; split; try done.
  - intros H. apply H2. apply elem_of_difference. split; [apply elem_of_difference; split; [done|]|].
    + intros E%elem_of_singleton. apply Hn1. by apply edual_inj.
    + intros E%elem_of_singleton. apply Hn2. rewrite <-E. by rewrite edual_edual.
  - intros H. apply H2. by apply elem_of_difference in H as [[H _]%elem_of_difference _].
Qed.

(** The side maps change on the interface ends only as the old ones. *)
Lemma cU_ag ha hb ha' hb' Ψa Ψb (Xa Xb : gset chan) :
  (∀ o, ech o ∈ Xa → ha' o = ha o) → chans_of (mproj Ψa) ⊆ Xa →
  (∀ o, ech o ∈ Xb → hb' o = hb o) → chans_of (mproj Ψb) ⊆ Xb →
  kinj ha Ψa → kinj hb Ψb →
  mren ha' Ψa = mren ha Ψa ∧ mren hb' Ψb = mren hb Ψb ∧ kinj ha' Ψa ∧ kinj hb' Ψb ∧
  cU ha' hb' Ψa Ψb = cU ha hb Ψa Ψb ∧ (∀ o, o ∈ dom Ψa → ha' o = ha o) ∧ (∀ o, o ∈ dom Ψb → hb' o = hb o).
Proof.
  intros Ha HXa Hb HXb Hka Hkb.
  pose proof (mren_ag ha ha' Ψa Xa Ha HXa) as EA. pose proof (mren_ag hb hb' Ψb Xb Hb HXb) as EB.
  split_and!; try done.
  - by apply (kinj_ag ha ha' Ψa Xa).
  - by apply (kinj_ag hb hb' Ψb Xb).
  - unfold cU. by rewrite EA, EB.
  - intros o Ho. apply Ha, HXa. by apply chans_mproj.
  - intros o Ho. apply Hb, HXb. by apply chans_mproj.
Qed.

Lemma cU_insert_b ha hb Ψa Ψb ob e : kinj hb Ψb → ob ∈ dom Ψb → mren ha Ψa ##ₘ mren hb Ψb →
  cU ha hb Ψa (<[ob := e]> Ψb) = <[hb ob := e]> (cU ha hb Ψa Ψb) ∧ mren ha Ψa ##ₘ mren hb (<[ob := e]> Ψb) ∧
  kinj hb (<[ob := e]> Ψb).
Proof.
  intros Hk Ho Hd. destruct (cU_insert_a hb ha Ψb Ψa ob e Hk Ho (map_disjoint_sym _ _ Hd)) as (E & Hd' & Hk').
  split_and!; [|by apply map_disjoint_sym|done].
  rewrite cU_sym by (by apply map_disjoint_sym). rewrite E. f_equal. rewrite cU_sym; [done|by apply map_disjoint_sym].
Qed.

Lemma cU_delete_b ha hb Ψa Ψb ob : kinj hb Ψb → ob ∈ dom Ψb → mren ha Ψa ##ₘ mren hb Ψb →
  cU ha hb Ψa (delete ob Ψb) = delete (hb ob) (cU ha hb Ψa Ψb) ∧ mren ha Ψa ##ₘ mren hb (delete ob Ψb) ∧
  kinj hb (delete ob Ψb).
Proof.
  intros Hk Ho Hd. destruct (cU_delete_a hb ha Ψb Ψa ob Hk Ho (map_disjoint_sym _ _ Hd)) as (E & Hd' & Hk').
  split_and!; [|by apply map_disjoint_sym|done].
  rewrite cU_sym by (by apply map_disjoint_sym). rewrite E. f_equal. rewrite cU_sym; [done|by apply map_disjoint_sym].
Qed.

(** The entries after a choice on a pair. *)
Lemma choice_pair N S0 x fm S1 S2 S0' x' fm' S1' S2' b :
  mpair N ((S0, x), fm) ((S0', x'), fm') → x' = pt_dual x →
  unfoldS S0 = SPlus S1 S2 → unfoldS S0' = SWith S1' S2' →
  let e1 : mentry := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) in
  let e2 : mentry := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2)) in
  mpair N e1 e2 ∧ mpair N e2 e1 ∧ e2.1.2 = pt_dual e1.1.2.
Proof.
  intros [Ht Hs] Ex U1 U2 e1 e2. simpl in Ht, Hs.
  destruct (pdual_plus _ _ _ _ _ _ Hs U1 U2) as [P1 P2].
  assert (ssub (dual (bsel b S1 S2)) (bsel b S1' S2')) as Pb by (by destruct b).
  split_and!.
  - split; [done|done].
  - split; [by apply tsum_ok_comm|by apply pdual_sym].
  - simpl. by rewrite Ex, sel_bra_pt.
Qed.

(** The channels of a cut that a composite step keeps. *)
Lemma ech_pair_eq o p : ech p = ech o → p = o ∨ p = edual o.
Proof. destruct o as [c|c], p as [c'|c']; simpl; intros ->; auto. Qed.

(** ** A select across the cut: side a selects, side b branches *)

Theorem cut_cross_choice N ha hb ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob b S0 x fm S1 S2 S0' x' fm' S1' S2' :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q →
  istep qa (EvOffer i (SSel oa b)) qa' → istep qb (EvOffer j (SBra ob b)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  hb' ob = edual (ha' oa) →
  Ψa !! oa = Some ((S0, x), fm) → unfoldS S0 = SPlus S1 S2 →
  Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SWith S1' S2' →
  istep q (EvSync i j (SSel (ha' oa) b)) q' →
  cutinv N ha' hb' (<[oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψa)
    (<[ob := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> Ψb) Ψ qa' qb' q'.
Proof.
  intros Hci Hcs Hsa Hsb Haga Hagb Eob La U1 Lb U2 Hst.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct (cU_ag ha hb ha' hb' Ψa Ψb _ _ Haga ltac:(tss) Hagb ltac:(tss) Hka Hkb)
    as (EA & EB & Hka' & Hkb' & EU & Hao & Hbo).
  assert (oa ∈ dom Ψa) as Hoa by (by eapply elem_of_dom_2).
  assert (ob ∈ dom Ψb) as Hob by (by eapply elem_of_dom_2).
  rewrite (Hao oa Hoa) in Eob, Hst. rewrite (Hbo ob Hob) in Eob.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o := ha oa) in *.
  assert (U !! o = Some ((S0, x), fm)) as HUa by (by eapply cutinv_lookup_a).
  assert (U !! edual o = Some ((S0', x'), fm')) as HUb.
  { rewrite <-Eob. apply cU_lookup; [done|]. right. by apply gren_lookup. }
  destruct (Hp o _ _ HUa HUb) as [Hpr Ex]. simpl in Ex.
  destruct (choice_pair N S0 x fm S1 S2 S0' x' fm' S1' S2' b Hpr Ex U1 U2) as (P12 & P21 & Ep).
  set (e1 := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) : mentry) in *.
  set (e2 := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2)) : mentry) in *.
  assert (mren ha' Ψa ##ₘ mren hb' Ψb) as Hd' by (by rewrite EA, EB).
  destruct (cU_insert_a ha' hb' Ψa Ψb oa e1 Hka' Hoa Hd') as (E1 & Hd1 & Hk1).
  destruct (cU_insert_b ha' hb' (<[oa := e1]> Ψa) Ψb ob e2 Hkb' Hob Hd1) as (E2 & Hd2 & Hk2).
  rewrite E1, EU, (Hao oa Hoa), (Hbo ob Hob), Eob in E2. fold U o in E2.
  assert (o ≠ edual o) as Hne by (apply not_eq_sym, edual_ne).
  rewrite insert_insert_ne in E2 by (apply not_eq_sym; done).
  destruct (upair_pair_update N U o e1 e2 ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hp P12 P21 Ep)
    as [Hp' Hi'].
  (* the channels *)
  assert (q'.1 = q.1) as Eq' by (inversion Hst; done).
  assert (cimg ha' qa' ⊆ cimg ha qa) as Hca.
  { pose proof (cimg_step ha ha' qa qa' _ (chans_of (mproj Ψa)) Hsa Haga) as H. simpl in H. tss. }
  assert (cimg hb' qb' ⊆ cimg hb qb) as Hcb.
  { pose proof (cimg_step hb hb' qb qb' _ (chans_of (mproj Ψb)) Hsb Hagb) as H. simpl in H. tss. }
  assert (dom (<[o := e1]> (<[edual o := e2]> U)) = dom U) as Edom.
  { rewrite !dom_insert_L. apply elem_of_dom_2 in HUa, HUb. tss. }
  constructor; try rewrite E2; try done.
  - by rewrite Hi'.
  - apply mcap_insert; [simpl; apply (Hc _ _ HUa)|]. apply mcap_insert; [simpl; apply (Hc _ _ HUb)|done].
  - apply mwf_insert; [|apply fle_refl]. apply mwf_insert; [done|apply fle_refl].
  - rewrite Edom. intros p H1 H2. destruct (Hcut p H1 H2) as (? & ? & ?). rewrite Eq'. split_and!; [done| |].
    + intros Y. by apply Hca in Y.
    + intros Y. by apply Hcb in Y.
  - rewrite Eq'. done.
Qed.

(** ** A close across the cut *)

Theorem cut_cross_close N ha hb ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q →
  istep qa (EvOffer i (SClose oa)) qa' → istep qb (EvOffer j (SClose ob)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  hb' ob = edual (ha' oa) → oa ∈ dom Ψa → ob ∈ dom Ψb →
  istep q (EvSync i j (SClose (ha' oa))) q' →
  cutinv N ha' hb' (delete oa Ψa) (delete ob Ψb) Ψ qa' qb' q'.
Proof.
  intros Hci Hcs Hsa Hsb Haga Hagb Eob Hoa Hob Hst.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct (cU_ag ha hb ha' hb' Ψa Ψb _ _ Haga ltac:(tss) Hagb ltac:(tss) Hka Hkb)
    as (EA & EB & Hka' & Hkb' & EU & Hao & Hbo).
  rewrite (Hao oa Hoa) in Eob, Hst. rewrite (Hbo ob Hob) in Eob.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o := ha oa) in *.
  assert (o ∈ dom U) as HUa.
  { apply elem_of_dom in Hoa as [v Hv]. apply elem_of_dom_2 with v. by eapply cutinv_lookup_a. }
  assert (edual o ∈ dom U) as HUb.
  { rewrite <-Eob. apply elem_of_dom in Hob as [v Hv]. apply elem_of_dom_2 with v.
    apply cU_lookup; [done|]. right. by apply gren_lookup. }
  assert (mren ha' Ψa ##ₘ mren hb' Ψb) as Hd' by (by rewrite EA, EB).
  destruct (cU_delete_a ha' hb' Ψa Ψb oa Hka' Hoa Hd') as (E1 & Hd1 & Hk1).
  destruct (cU_delete_b ha' hb' (delete oa Ψa) Ψb ob Hkb' Hob Hd1) as (E2 & Hd2 & Hk2).
  rewrite E1, EU, (Hao oa Hoa), (Hbo ob Hob), Eob in E2. fold U o in E2.
  rewrite delete_delete in E2.
  (* the channels *)
  assert (q'.1 = q.1 ∖ {[ech o]}) as Eq' by (inversion Hst; done).
  assert (cimg ha' qa' ⊆ cimg ha qa) as Hca.
  { pose proof (cimg_step ha ha' qa qa' _ (chans_of (mproj Ψa)) Hsa Haga) as H. simpl in H. tss. }
  assert (cimg hb' qb' ⊆ cimg hb qb) as Hcb.
  { pose proof (cimg_step hb hb' qb qb' _ (chans_of (mproj Ψb)) Hsb Hagb) as H. simpl in H. tss. }
  constructor; try rewrite E2; try done.
  - rewrite Hi. symmetry. by apply ifilt_delete_pair.
  - by apply upair_delete, upair_delete.
  - by apply mcap_delete, mcap_delete.
  - by apply mwf_delete, mwf_delete.
  - intros p H1 H2. rewrite !dom_delete_L in H1, H2.
    assert (p ≠ o ∧ p ≠ edual o) as [Hn1 Hn2] by (split; intros ->; tss).
    destruct (Hcut p ltac:(tss) ltac:(tss)) as (? & ? & ?). rewrite Eq'. split_and!.
    + apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
      destruct (ech_pair_eq o p E) as [E'|E']; [by apply Hn1|by apply Hn2].
    + intros Y. by apply Hca in Y.
    + intros Y. by apply Hcb in Y.
  - rewrite Eq'. intros p Hp' Hq. apply (Hf p Hp'). tss.
Qed.

(** ** A sync on a fused pair: two offers of side a (cmove MTwo) *)

Lemma ag_two (ha g ha' : cend → cend) qa qm (X : gset chan) :
  (∀ o, ech o ∈ live qa ∪ X → g o = ha o) → (∀ o, ech o ∈ live qm ∪ X → ha' o = g o) →
  ∀ o, ech o ∈ X → ha' o = ha o.
Proof. intros H1 H2 o Ho. rewrite H2 by tss. apply H1. tss. Qed.

Lemma cimg_two ha g ha' qa qm qa' i j σ1 σ2 (X : gset chan) :
  istep qa (EvOffer i σ1) qm → istep qm (EvOffer j σ2) qa' →
  (∀ o, ech o ∈ live qa ∪ X → g o = ha o) → (∀ o, ech o ∈ live qm ∪ X → ha' o = g o) →
  cimg ha' qa' ⊆ cimg ha qa.
Proof.
  intros H1 H2 A1 A2. pose proof (cimg_step ha g qa qm _ X H1 A1) as C1. pose proof (cimg_step g ha' qm qa' _ X H2 A2) as C2.
  simpl in C1, C2. tss.
Qed.

Theorem cut_two_choice N ha hb g ha' Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob b S0 x fm S1 S2 S0' x' fm' S1' S2' :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q →
  istep qa (EvOffer i (SSel oa b)) qm → istep qm (EvOffer j (SBra ob b)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  ha' ob = edual (g oa) →
  Ψa !! oa = Some ((S0, x), fm) → unfoldS S0 = SPlus S1 S2 →
  Ψa !! ob = Some ((S0', x'), fm') → unfoldS S0' = SWith S1' S2' →
  istep q (EvSync i j (SSel (g oa) b)) q' →
  cutinv N ha' hb (<[ob := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> (<[oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψa))
    Ψb Ψ qa' qb q'.
Proof.
  intros Hci Hcs Hs1 Hs2 A1 A2 Eob La U1 Lb U2 Hst.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  pose proof (ag_two ha g ha' qa qm _ A1 A2) as Ag.
  destruct (cU_ag ha hb ha' hb Ψa Ψb _ _ Ag ltac:(tss) (λ o _, eq_refl) (reflexivity (chans_of (mproj Ψb))) Hka Hkb)
    as (EA & _ & Hka' & _ & EU & Hao & _).
  assert (oa ∈ dom Ψa) as Hoa by (by eapply elem_of_dom_2).
  assert (ob ∈ dom Ψa) as Hob by (by eapply elem_of_dom_2).
  assert (g oa = ha oa) as Ego by (apply A1; apply elem_of_union_r; by apply chans_mproj).
  rewrite Ego in Eob, Hst. rewrite (Hao ob Hob) in Eob.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o := ha oa) in *.
  assert (U !! o = Some ((S0, x), fm)) as HUa by (by eapply cutinv_lookup_a).
  assert (U !! edual o = Some ((S0', x'), fm')) as HUb by (rewrite <-Eob; by eapply cutinv_lookup_a).
  assert (oa ≠ ob) as Hab.
  { intros <-. apply (edual_ne o). symmetry. exact Eob. }
  destruct (Hp o _ _ HUa HUb) as [Hpr Ex]. simpl in Ex.
  destruct (choice_pair N S0 x fm S1 S2 S0' x' fm' S1' S2' b Hpr Ex U1 U2) as (P12 & P21 & Ep).
  set (e1 := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) : mentry) in *.
  set (e2 := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2)) : mentry) in *.
  assert (mren ha' Ψa ##ₘ mren hb Ψb) as Hd' by (by rewrite EA).
  destruct (cU_insert_a ha' hb Ψa Ψb oa e1 Hka' Hoa Hd') as (E1 & Hd1 & Hk1).
  destruct (cU_insert_a ha' hb (<[oa := e1]> Ψa) Ψb ob e2 Hk1 ltac:(rewrite dom_insert_L; tss) Hd1) as (E2 & Hd2 & Hk2).
  rewrite E1, EU, (Hao oa Hoa), (Hao ob Hob), Eob in E2. fold U o in E2.
  assert (o ≠ edual o) as Hne by (apply not_eq_sym, edual_ne).
  rewrite (insert_insert_ne U (edual o) o e2 e1) in E2 by apply edual_ne.
  destruct (upair_pair_update N U o e1 e2 ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) Hp P12 P21 Ep)
    as [Hp' Hi'].
  assert (q'.1 = q.1) as Eq' by (inversion Hst; done).
  pose proof (cimg_two ha g ha' qa qm qa' i j _ _ _ Hs1 Hs2 A1 A2) as Hca.
  assert (dom (<[o := e1]> (<[edual o := e2]> U)) = dom U) as Edom.
  { rewrite !dom_insert_L. apply elem_of_dom_2 in HUa, HUb. tss. }
  constructor; try rewrite E2; try done.
  - by rewrite Hi'.
  - apply mcap_insert; [simpl; apply (Hc _ _ HUa)|]. apply mcap_insert; [simpl; apply (Hc _ _ HUb)|done].
  - apply mwf_insert; [|apply fle_refl]. apply mwf_insert; [done|apply fle_refl].
  - rewrite Edom. intros p H1 H2. destruct (Hcut p H1 H2) as (? & ? & ?). rewrite Eq'. split_and!; [done| |done].
    intros Y. by apply Hca in Y.
  - rewrite Eq'. done.
Qed.

Theorem cut_two_close N ha hb g ha' Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q →
  istep qa (EvOffer i (SClose oa)) qm → istep qm (EvOffer j (SClose ob)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  ha' ob = edual (g oa) → oa ∈ dom Ψa → ob ∈ dom Ψa →
  istep q (EvSync i j (SClose (g oa))) q' →
  cutinv N ha' hb (delete ob (delete oa Ψa)) Ψb Ψ qa' qb q'.
Proof.
  intros Hci Hcs Hs1 Hs2 A1 A2 Eob Hoa Hob Hst.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  pose proof (ag_two ha g ha' qa qm _ A1 A2) as Ag.
  destruct (cU_ag ha hb ha' hb Ψa Ψb _ _ Ag ltac:(tss) (λ o _, eq_refl) (reflexivity (chans_of (mproj Ψb))) Hka Hkb)
    as (EA & _ & Hka' & _ & EU & Hao & _).
  assert (g oa = ha oa) as Ego by (apply A1; apply elem_of_union_r; by apply chans_mproj).
  rewrite Ego in Eob, Hst. rewrite (Hao ob Hob) in Eob.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o := ha oa) in *.
  assert (o ∈ dom U) as HUa.
  { apply elem_of_dom in Hoa as [v Hv]. apply elem_of_dom_2 with v. by eapply cutinv_lookup_a. }
  assert (edual o ∈ dom U) as HUb.
  { rewrite <-Eob. apply elem_of_dom in Hob as [v Hv]. apply elem_of_dom_2 with v. by eapply cutinv_lookup_a. }
  assert (oa ≠ ob) as Hab.
  { intros <-. apply (edual_ne o). symmetry. exact Eob. }
  assert (mren ha' Ψa ##ₘ mren hb Ψb) as Hd' by (by rewrite EA).
  destruct (cU_delete_a ha' hb Ψa Ψb oa Hka' Hoa Hd') as (E1 & Hd1 & Hk1).
  destruct (cU_delete_a ha' hb (delete oa Ψa) Ψb ob Hk1 ltac:(rewrite dom_delete_L; tss) Hd1) as (E2 & Hd2 & Hk2).
  rewrite E1, EU, (Hao oa Hoa), (Hao ob Hob), Eob in E2. fold U o in E2.
  rewrite (delete_delete U (edual o) o) in E2.
  assert (q'.1 = q.1 ∖ {[ech o]}) as Eq' by (inversion Hst; done).
  pose proof (cimg_two ha g ha' qa qm qa' i j _ _ _ Hs1 Hs2 A1 A2) as Hca.
  constructor; try rewrite E2; try done.
  - rewrite Hi. symmetry. by apply ifilt_delete_pair.
  - by apply upair_delete, upair_delete.
  - by apply mcap_delete, mcap_delete.
  - by apply mwf_delete, mwf_delete.
  - intros p H1 H2. rewrite !dom_delete_L in H1, H2.
    assert (p ≠ o ∧ p ≠ edual o) as [Hn1 Hn2] by (split; intros ->; tss).
    destruct (Hcut p ltac:(tss) ltac:(tss)) as (? & ? & ?). rewrite Eq'. split_and!; [|intros Y; by apply Hca in Y|done].
    apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
    destruct (ech_pair_eq o p E) as [E'|E']; [by apply Hn1|by apply Hn2].
  - rewrite Eq'. intros p Hp' Hq. apply (Hf p Hp'). tss.
Qed.

(** ** A link of a cut end (cmove MLinkX) *)

(** U after the link of the paired end o1 with o2: the pair of o1 goes, o2
    takes the entry v of o1‾ (the end the holder of o1‾ now holds under
    the name o2), and o2‾ the entry e (side a's view after the link). *)
Lemma lookup_relink (U : menv) o1 o2 e v p :
  <[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U))) !! p =
  if decide (p = edual o2) then Some e else if decide (p = o2) then Some v else
  if decide (p = o1) then None else if decide (p = edual o1) then None else U !! p.
Proof.
  destruct (decide (p = edual o2)) as [->|N1]; [by rewrite lookup_insert_eq|rewrite lookup_insert_ne by done].
  destruct (decide (p = o2)) as [->|N2]; [by rewrite lookup_insert_eq|rewrite lookup_insert_ne by done].
  destruct (decide (p = o1)) as [->|N3]; [by rewrite lookup_delete_eq|rewrite lookup_delete_ne by done].
  destruct (decide (p = edual o1)) as [->|N4]; [by rewrite lookup_delete_eq|by rewrite lookup_delete_ne by done].
Qed.

Lemma lookup_relink2 (U : menv) o1 o2 v p :
  <[o2 := v]> (delete o1 (delete (edual o1) U)) !! p =
  if decide (p = o2) then Some v else if decide (p = o1) then None else if decide (p = edual o1) then None else U !! p.
Proof.
  destruct (decide (p = o2)) as [->|N2]; [by rewrite lookup_insert_eq|rewrite lookup_insert_ne by done].
  destruct (decide (p = o1)) as [->|N3]; [by rewrite lookup_delete_eq|rewrite lookup_delete_ne by done].
  destruct (decide (p = edual o1)) as [->|N4]; [by rewrite lookup_delete_eq|by rewrite lookup_delete_ne by done].
Qed.

Lemma ne_ech o p : ech o ≠ ech p → o ≠ p ∧ o ≠ edual p.
Proof. intros H. split; intros ->; apply H; [done|by rewrite ech_edual]. Qed.

Lemma relink_props N (U : menv) o1 o2 e v :
  ech o1 ≠ ech o2 → o1 ∈ dom U → edual o1 ∈ dom U → o2 ∉ dom U → edual o2 ∉ dom U → upair N U →
  mpair N e v → mpair N v e → v.1.2 = pt_dual e.1.2 →
  upair N (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))) ∧
  ifilt (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))) = ifilt U.
Proof.
  intros Hne H1 H1' H2 H2' Hp Pev Pve Ep.
  destruct (ne_ech o1 o2 Hne) as [D1 D2].
  assert (o1 ≠ edual o1) as D0 by (apply not_eq_sym, edual_ne).
  assert (o2 ≠ edual o2) as D3 by (apply not_eq_sym, edual_ne).
  assert (edual o1 ≠ o2) as D4 by (intros E; apply D2; rewrite <-E, edual_edual; done).
  assert (edual o1 ≠ edual o2) as D5 by (intros E; apply D1; by apply edual_inj).
  split.
  - intros p f1 f2 L1 L2. rewrite lookup_relink in L1, L2.
    destruct (decide (p = edual o2)) as [->|N1].
    + injection L1 as <-. rewrite edual_edual in L2. rewrite decide_False, decide_True in L2 by done. injection L2 as <-. done.
    + destruct (decide (p = o2)) as [->|N2].
      * injection L1 as <-. rewrite decide_True in L2 by done. injection L2 as <-. split; [done|].
        by rewrite Ep, pt_dual_dual.
      * destruct (decide (p = o1)) as [->|N3]; [done|]. destruct (decide (p = edual o1)) as [->|N4]; [done|].
        rewrite decide_False in L2 by (intros E; apply N2; by apply edual_inj).
        rewrite decide_False in L2 by (intros E; apply N1; by rewrite <-E, edual_edual).
        rewrite decide_False in L2 by (intros E; apply N4; by rewrite <-E, edual_edual).
        rewrite decide_False in L2 by (intros E; apply N3; by apply edual_inj).
        by apply (Hp p).
  - apply map_eq. intros p. apply option_eq. intros f. rewrite !ifilt_lookup, lookup_relink.
    assert (∀ q, q ∈ dom (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))) ↔
      q = edual o2 ∨ q = o2 ∨ (q ≠ o1 ∧ q ≠ edual o1 ∧ q ∈ dom U)) as Hd.
    { intros q. rewrite !elem_of_dom, lookup_relink.
      destruct (decide (q = edual o2)); [split; [tauto|by eauto]|].
      destruct (decide (q = o2)); [split; [tauto|by eauto]|].
      destruct (decide (q = o1)); [split; [by intros []|intros [?|[?|(? & _)]]; done]|].
      destruct (decide (q = edual o1)); [split; [by intros []|intros [?|[?|(_ & ? & _)]]; done]|].
      rewrite <-elem_of_dom. tauto. }
    rewrite Hd. destruct (decide (p = edual o2)) as [->|N1].
    { split; [intros [_ Hn]; exfalso; apply Hn; rewrite edual_edual; tauto|]. intros [Hl _]. apply elem_of_dom_2 in Hl. done. }
    destruct (decide (p = o2)) as [->|N2].
    { split; [intros [_ Hn]; exfalso; apply Hn; tauto|]. intros [Hl _]. apply elem_of_dom_2 in Hl. done. }
    destruct (decide (p = o1)) as [->|N3].
    { split; [by intros []|]. intros [_ Hn]. done. }
    destruct (decide (p = edual o1)) as [->|N4].
    { split; [by intros []|]. intros [_ Hn]. by rewrite edual_edual in Hn. }
    split; intros [Hl Hn]; split; try done.
    + intros Hu. apply Hn. right. right. split_and!; [| |done].
      * intros E. apply N4. by rewrite <-E, edual_edual.
      * intros E. apply N3. by apply edual_inj.
    + intros [E|[E|(_ & _ & Hu)]]; [apply N2; by apply edual_inj|apply N1; by rewrite <-E, edual_edual|done].
Qed.

Lemma relink2_props N (U : menv) o1 o2 v :
  ech o1 ≠ ech o2 → o1 ∈ dom U → edual o1 ∈ dom U → o2 ∈ dom U → upair N U →
  (∀ e, U !! edual o2 = Some e → mpair N v e ∧ mpair N e v ∧ e.1.2 = pt_dual v.1.2) →
  upair N (<[o2 := v]> (delete o1 (delete (edual o1) U))) ∧
  (edual o2 ∈ dom U → ifilt (<[o2 := v]> (delete o1 (delete (edual o1) U))) = ifilt U) ∧
  (edual o2 ∉ dom U → ifilt (<[o2 := v]> (delete o1 (delete (edual o1) U))) = <[o2 := v]> (ifilt U)).
Proof.
  intros Hne H1 H1' H2 Hp Pv.
  destruct (ne_ech o1 o2 Hne) as [D1 D2].
  assert (o1 ≠ edual o1) as D0 by (apply not_eq_sym, edual_ne).
  assert (o2 ≠ edual o2) as D3 by (apply not_eq_sym, edual_ne).
  assert (edual o1 ≠ o2) as D4 by (intros E; apply D2; rewrite <-E, edual_edual; done).
  assert (edual o1 ≠ edual o2) as D5 by (intros E; apply D1; by apply edual_inj).
  assert (∀ q, q ∈ dom (<[o2 := v]> (delete o1 (delete (edual o1) U))) ↔
      q = o2 ∨ (q ≠ o1 ∧ q ≠ edual o1 ∧ q ∈ dom U)) as Hd.
  { intros q. rewrite !elem_of_dom, lookup_relink2.
    destruct (decide (q = o2)); [split; [tauto|by eauto]|].
    destruct (decide (q = o1)); [split; [by intros []|intros [?|(? & _)]; done]|].
    destruct (decide (q = edual o1)); [split; [by intros []|intros [?|(_ & ? & _)]; done]|].
    rewrite <-elem_of_dom. tauto. }
  split; [|split].
  - intros p f1 f2 L1 L2. rewrite lookup_relink2 in L1, L2.
    destruct (decide (p = o2)) as [->|N2].
    + injection L1 as <-. rewrite decide_False in L2 by done. rewrite decide_False in L2 by (intros E; apply D2; by rewrite E).
      rewrite decide_False in L2 by (intros E; apply D1; by apply edual_inj).
      by destruct (Pv f2 L2) as (? & _ & ?).
    + destruct (decide (p = o1)) as [->|N3]; [done|]. destruct (decide (p = edual o1)) as [->|N4]; [done|].
      destruct (decide (edual p = o2)) as [E|N5].
      * injection L2 as <-. assert (p = edual o2) as -> by (by rewrite <-E, edual_edual).
        destruct (Pv f1 L1) as (_ & P & Ex). split; [done|]. by rewrite Ex, pt_dual_dual.
      * rewrite decide_False in L2 by (intros E; apply N4; by rewrite <-E, edual_edual).
        rewrite decide_False in L2 by (intros E; apply N3; by apply edual_inj).
        by apply (Hp p).
  - intros Hu2. apply map_eq. intros p. apply option_eq. intros f. rewrite !ifilt_lookup, lookup_relink2, Hd.
    destruct (decide (p = o2)) as [->|N2].
    { split; [intros [_ Hn]; exfalso; apply Hn; right; split_and!; [|done|done]; intros E; apply D2; by rewrite E|].
      intros [_ Hn]. done. }
    destruct (decide (p = o1)) as [->|N3]; [split; [by intros []|intros [_ Hn]; done]|].
    destruct (decide (p = edual o1)) as [->|N4]; [split; [by intros []|intros [_ Hn]; by rewrite edual_edual in Hn]|].
    split; intros [Hl Hn]; split; try done.
    + intros Hu. apply Hn. right. split_and!; [| |done].
      * intros E. apply N4. by rewrite <-E, edual_edual.
      * intros E. apply N3. by apply edual_inj.
    + intros [E|(_ & _ & Hu)]; [|done]. apply Hn. rewrite E. done.
  - intros Hu2. apply map_eq. intros p. apply option_eq. intros f. rewrite !ifilt_lookup, lookup_relink2, Hd.
    destruct (decide (p = o2)) as [->|N2].
    { rewrite lookup_insert_eq. split; [intros [? _]; done|]. intros Ef. split; [done|].
      intros [E|(_ & _ & Hu)]; [by apply D3|done]. }
    rewrite lookup_insert_ne by done. rewrite ifilt_lookup.
    destruct (decide (p = o1)) as [->|N3]; [split; [by intros []|intros [_ Hn]; done]|].
    destruct (decide (p = edual o1)) as [->|N4]; [split; [by intros []|intros [_ Hn]; by rewrite edual_edual in Hn]|].
    split; intros [Hl Hn]; split; try done.
    + intros Hu. apply Hn. right. split_and!; [| |done].
      * intros E. apply N4. by rewrite <-E, edual_edual.
      * intros E. apply N3. by apply edual_inj.
    + intros [E|(_ & _ & Hu)]; [|done]. apply Hu2. rewrite <-E. apply elem_of_dom_2 in Hl. by rewrite edual_edual.
Qed.

(** The renaming csub o1 o2 is injective unless it meets both o1‾ and o2,
    or both o1 and o2‾. *)
Lemma kinj_csub_gen {Y : Type} (V : gmap cend Y) o1 o2 : ech o1 ≠ ech o2 →
  ¬ (edual o1 ∈ dom V ∧ o2 ∈ dom V) → ¬ (o1 ∈ dom V ∧ edual o2 ∈ dom V) → kinj (csub o1 o2) V.
Proof.
  intros Hne N1 N2 a b va vb Ha Hb E. apply elem_of_dom_2 in Ha, Hb.
  destruct (ne_ech o1 o2 Hne) as [D1 D2].
  destruct (csub_cases o1 o2 a) as [(-> & Ra)|[(-> & Ra)|(Na1 & Na2 & Ra)]];
  destruct (csub_cases o1 o2 b) as [(-> & Rb)|[(-> & Rb)|(Nb1 & Nb2 & Rb)]];
  rewrite ?Ra, ?Rb in E; try subst; try done; exfalso;
  first [apply (edual_ne o2); by symmetry|by apply (edual_ne o2)|apply N1; tauto|apply N2; tauto].
Qed.

Lemma kinj_comp {Y : Type} (f g : cend → cend) (V : gmap cend Y) : kinj g V → kinj f (gren g V) → kinj (f ∘ g) V.
Proof.
  intros Hg Hf a b va vb Ha Hb E. simpl in E.
  apply (Hg a b va vb Ha Hb). apply (Hf (g a) (g b) va vb); [by apply gren_lookup|by apply gren_lookup|done].
Qed.

Lemma mren_csub_two o1 o2 (V : menv) e v : ech o1 ≠ ech o2 →
  V !! o1 = Some e → V !! edual o1 = Some v → o2 ∉ dom V → edual o2 ∉ dom V →
  mren (csub o1 o2) V = <[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) V))).
Proof.
  intros Hne H1 H2 N2 N2'. destruct (ne_ech o1 o2 Hne) as [D1 D2].
  assert (kinj (csub o1 o2) V) as Hk by (apply kinj_csub_gen; tss).
  rewrite <-(insert_delete_id V o1 e) at 1 by done.
  rewrite gren_insert by (by rewrite insert_delete_id).
  assert (csub o1 o2 o1 = edual o2) as ->.
  { unfold csub. rewrite decide_False; [by rewrite decide_True|]. apply not_eq_sym, edual_ne. }
  f_equal. rewrite (mren_csub_eq o1 o2 (delete o1 V) v).
  - by rewrite delete_delete.
  - rewrite lookup_delete_ne; [done|apply not_eq_sym, edual_ne].
  - rewrite dom_delete_L. tss.
  - rewrite dom_delete_L. tss.
  - by apply not_eq_sym.
Qed.

Lemma relink_mcap N (U : menv) o1 o2 e v : mcap N U → fle e.2.2 N → fle v.2.2 N →
  mcap N (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))).
Proof.
  intros H He Hv p f L. rewrite lookup_relink in L.
  repeat case_decide; try (injection L as <-; done); try done. by apply (H p).
Qed.

Lemma relink_mwf (U : menv) o1 o2 e v : mwf U → fle e.2.1 e.2.2 → fle v.2.1 v.2.2 →
  mwf (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))).
Proof.
  intros H He Hv p f L. rewrite lookup_relink in L.
  repeat case_decide; try (injection L as <-; done); try done. by apply (H p).
Qed.

Lemma relink_dom (U : menv) o1 o2 e v p :
  p ∈ dom (<[edual o2 := e]> (<[o2 := v]> (delete o1 (delete (edual o1) U)))) →
  p = edual o2 ∨ p = o2 ∨ (p ≠ o1 ∧ p ≠ edual o1 ∧ p ∈ dom U).
Proof.
  rewrite elem_of_dom, lookup_relink. intros Hp.
  repeat case_decide; try tauto; try (by destruct Hp as [? ?]). right. right. split_and!; [done|done|by apply elem_of_dom].
Qed.

Lemma relink2_dom (U : menv) o1 o2 v p :
  p ∈ dom (<[o2 := v]> (delete o1 (delete (edual o1) U))) → p = o2 ∨ (p ≠ o1 ∧ p ≠ edual o1 ∧ p ∈ dom U).
Proof.
  rewrite elem_of_dom, lookup_relink2. intros Hp.
  repeat case_decide; try tauto; try (by destruct Hp as [? ?]). right. split_and!; [done|done|by apply elem_of_dom].
Qed.

(** The restricted channels of a side, renamed by csub o1 o2 when the
    channel of o1 is not one of them. *)
Lemma cimg_csub o1 o2 h q : dcomm h → ech o1 ∉ cimg h q → cimg (csub o1 o2 ∘ h) q = cimg h q.
Proof. intros Hh Hn. rewrite cimg_compose by apply csub_dcomm_all. by apply set_map_csub_id. Qed.

(** ** The link of a cut end o1 by side a with one of its own restricted ends *)

Theorem cut_linkx_pick N ha hb g Ψa Ψa' Ψb Ψ qa qb q qa' q' i o1 o2 ea :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm g →
  istep qa ea qa' → (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → g o = ha o) →
  ech o1 ∉ cimg ha qa →
  evmap g ea = EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1) →
  ctau (Some N) qa.1 ea Ψa Ψa' →
  istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
  ctau (Some N) q.1 (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ ∧
  cutinv N (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb Ψ qa' qb q'.
Proof.
  intros Hci Hcs Hg Hst Hag Hn1 Eev [[Hm1 Hm2] Hh] Hst'.
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  pose proof Hcs as (Hha & Hhb & Hra & _ & _ & _ & HCa & HCb & Hab).
  destruct (evmap_picklink _ _ _ _ _ _ _ Eev Hst) as (c0 & o0 & Eea & Ec0 & Eo0 & Hc0).
  assert (∀ c, c ∈ qa.1 → gch g c = gch ha c) as Hgc.
  { intros c Hc1. unfold gch. rewrite Hag; [done|]. apply elem_of_union_l. done. }
  assert (ech o2 ∈ cimg ha qa) as Ho2.
  { rewrite <-Ec0, (ech_gch g c0 Hg), Hgc by done. by apply elem_of_map_2. }
  assert (o0 ∈ dom Ψa) as Ho0.
  { destruct (Hh i c0 o0 Eea Hc0) as [?|Hc']; [done|]. exfalso. apply Hn1.
    rewrite <-Eo0, (ech_gch g o0 Hg), Hgc by done. by apply elem_of_map_2. }
  destruct (Hm1 o0 ltac:(by exists i, c0)) as (en & en' & Len & Hfit & ->).
  assert (g o0 = ha o0) as Ego by (apply Hag; apply elem_of_union_r; by apply chans_mproj).
  rewrite Ego in Eo0. subst o1.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o1 := ha o0) in *.
  assert (U !! o1 = Some en) as HU1 by (by eapply cutinv_lookup_a).
  assert (ech o1 ∈ q.1) as Hq1 by (inversion Hst'; done).
  assert (edual o1 ∈ dom U) as HU1'.
  { destruct (decide (edual o1 ∈ dom U)) as [?|Hun]; [done|]. exfalso.
    apply (Hf o1); [rewrite Hi; apply ifilt_dom; split; [by eapply elem_of_dom_2|done]|done]. }
  apply elem_of_dom in HU1' as [v1 HV1].
  assert (∀ p, ech p = ech o2 → p ∉ dom U) as Hno2.
  { intros p Ep Hp'. destruct (decide (edual p ∈ dom U)) as [Hpr|Hun].
    - destruct (Hcut p Hp' Hpr) as (_ & N1 & _). by rewrite Ep in N1.
    - apply (Hf p); [rewrite Hi; by apply ifilt_dom|]. rewrite Ep. by apply HCa. }
  assert (o2 ∉ dom U) as N2 by (by apply Hno2).
  assert (edual o2 ∉ dom U) as N2' by (apply Hno2; by rewrite ech_edual).
  assert (ech o1 ≠ ech o2) as Hne by (intros E; apply Hn1; by rewrite E).
  destruct (ne_ech o1 o2 Hne) as [D1 D2].
  (* the composite keeps its interface *)
  split.
  { apply ctau_keep.
    - intros o'' (i'' & c'' & E'' & _ & Ho''). injection E'' as <- _ <- <-. apply N2. rewrite Hi in Ho''.
      by apply ifilt_dom in Ho'' as [? _].
    - intros i'' c'' o'' E'' _. injection E'' as <- _ <- <-. right. by apply HCa. }
  (* the new U *)
  set (X := qa.1 ∪ chans_of (mproj Ψa)) in *.
  assert (chans_of (mproj (<[o0 := en']> Ψa)) ⊆ X) as HX.
  { intros c (o & -> & Ho)%chans_mproj_inv. rewrite dom_insert_L in Ho. apply elem_of_union_r, chans_mproj.
    apply elem_of_dom_2 in Len. tss. }
  assert (kinj ha (<[o0 := en']> Ψa)) as Hka1 by (apply kinj_insert_in; [by eapply elem_of_dom_2|done]).
  assert (kinj g (<[o0 := en']> Ψa)) as Hkg by (apply (kinj_ag ha g _ X Hag HX Hka1)).
  assert (mren g (<[o0 := en']> Ψa) = mren ha (<[o0 := en']> Ψa)) as Eg by (apply (mren_ag ha g _ X Hag HX)).
  destruct (cU_insert_a ha hb Ψa Ψb o0 en' Hka ltac:(by eapply elem_of_dom_2) Hd) as (EV & HdV & _).
  fold U o1 in EV.
  set (V := <[o1 := en']> U) in *.
  assert (dom V = dom U) as EdV by (unfold V; rewrite dom_insert_L; apply elem_of_dom_2 in HU1; tss).
  assert (kinj (csub o1 o2) V) as HkV by (apply kinj_csub_gen; [done|rewrite EdV; tss|rewrite EdV; tss]).
  assert (V = mren ha (<[o0 := en']> Ψa) ∪ mren hb Ψb) as EV' by (rewrite <-EV; done).
  assert (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) (<[o0 := en']> Ψa) Ψb = mren (csub o1 o2) V) as EU'.
  { unfold cU. rewrite EV', gren_union by (by rewrite <-EV').
    rewrite <-(gren_gren (csub o1 o2) g) by first [done|(rewrite Eg; eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
    rewrite <-(gren_gren (csub o1 o2) hb) by first [done|(eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
    by rewrite Eg. }
  rewrite (mren_csub_two o1 o2 V en' v1 Hne) in EU'; [|by unfold V; rewrite lookup_insert_eq
    |unfold V; rewrite lookup_insert_ne; [done|apply not_eq_sym, edual_ne]|by rewrite EdV|by rewrite EdV].
  assert (delete o1 (delete (edual o1) V) = delete o1 (delete (edual o1) U)) as Edel.
  { unfold V. rewrite delete_delete, delete_insert_eq. by rewrite delete_delete. }
  rewrite Edel in EU'.
  assert (fle en.2.1 en.2.2) as Hwe by (by apply (Hw o1)).
  destruct (Hp o1 _ _ HU1 HV1) as [P1 Ex1].
  destruct (Hp (edual o1) v1 en HV1 ltac:(by rewrite edual_edual)) as [P1' _].
  assert (mpair N en' v1) as Pev by (by eapply mpair_mixfit).
  assert (mpair N v1 en') as Pve by (by eapply mpair_mixfit_r).
  assert (v1.1.2 = pt_dual en'.1.2) as Ep by (destruct Hfit as (Ex & _); by rewrite Ex).
  destruct (relink_props N U o1 o2 en' v1 Hne ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2) N2 N2' Hp Pev Pve Ep)
    as [Hp' Hi'].
  (* the channels *)
  assert (q'.1 = q.1 ∖ {[ech o1]}) as Eq' by (inversion Hst'; done).
  assert (qa'.1 = qa.1 ∖ {[ech c0]}) as Eqa' by (rewrite Eea in Hst; inversion Hst; done).
  assert (ech o1 ∉ cimg hb qb) as Hn1b.
  { destruct (Hcut o1 ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2)) as (_ & _ & ?). done. }
  assert (cimg (csub o1 o2 ∘ g) qa' ⊆ cimg ha qa ∖ {[ech o2]}) as Hca.
  { intros c (c' & -> & Hc')%elem_of_map. rewrite Eqa' in Hc'. apply elem_of_difference in Hc' as [Hc' Hn'].
    rewrite <-(gch_compose (csub o1 o2) g c' (csub_dcomm_all o1 o2)), Hgc by done.
    assert (gch ha c' ∈ cimg ha qa) as Hin by (by apply elem_of_map_2).
    rewrite gch_csub, decide_False by (intros E; apply Hn1; by rewrite <-E).
    apply elem_of_difference. split; [done|]. intros E%elem_of_singleton. apply Hn'. apply elem_of_singleton.
    apply (Hra c' (ech c0)); [done|done|]. rewrite E, <-Ec0, (ech_gch g c0 Hg), Hgc by done. done. }
  assert (cimg (csub o1 o2 ∘ hb) qb = cimg hb qb) as Hcb by (by apply cimg_csub).
  constructor.
  - apply kinj_comp; [done|]. rewrite Eg. eapply kinj_mono; [|exact HkV]. rewrite EV', dom_union_L. tss.
  - apply kinj_comp; [done|]. eapply kinj_mono; [|exact HkV]. rewrite EV', dom_union_L. tss.
  - rewrite <-(gren_gren (csub o1 o2) g) by first [done|(rewrite Eg; eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
    rewrite <-(gren_gren (csub o1 o2) hb) by first [done|(eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
    rewrite Eg. apply gren_disjoint; [by rewrite <-EV'|done].
  - rewrite EU', Hi'. done.
  - by rewrite EU'.
  - rewrite EU'. apply relink_mcap; [done|by eapply mixfit_cap|by apply (Hc (edual o1))].
  - rewrite EU'. apply relink_mwf; [done|by eapply mixfit_mwf|by apply (Hw (edual o1))].
  - rewrite EU', Hcb. intros p H1 H2. rewrite Eq'.
    destruct (relink_dom _ _ _ _ _ _ H1) as [->|[->|(Np1 & Np2 & Hp1)]].
    + rewrite ech_edual. split_and!; [apply elem_of_difference; split; [by apply HCa|tss]| |].
      * intros Y. apply Hca in Y. tss.
      * intros Y. apply (Hab (ech o2)); done.
    + split_and!; [apply elem_of_difference; split; [by apply HCa|tss]| |].
      * intros Y. apply Hca in Y. tss.
      * intros Y. apply (Hab (ech o2)); done.
    + destruct (relink_dom _ _ _ _ _ _ H2) as [E|[E|(Nq1 & Nq2 & Hq2)]].
      * exfalso. apply N2. by rewrite <-(edual_inj _ _ E).
      * exfalso. apply N2'. by rewrite <-E, edual_edual.
      * destruct (Hcut p Hp1 Hq2) as (Q1 & Q2 & Q3). split_and!; [| |done].
        -- apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
           destruct (ech_pair_eq o1 p E) as [E'|E']; [by apply Np1|by apply Np2].
        -- intros Y. apply Hca, elem_of_difference in Y as [Y _]. done.
  - intros p Hpd Hq. rewrite Eq' in Hq. apply (Hf p Hpd). tss.
Qed.

Lemma relink2_mcap N (U : menv) o1 o2 v : mcap N U → fle v.2.2 N →
  mcap N (<[o2 := v]> (delete o1 (delete (edual o1) U))).
Proof. intros H Hv p f L. rewrite lookup_relink2 in L. repeat case_decide; try (injection L as <-; done); try done. by apply (H p). Qed.

Lemma relink2_mwf (U : menv) o1 o2 v : mwf U → fle v.2.1 v.2.2 →
  mwf (<[o2 := v]> (delete o1 (delete (edual o1) U))).
Proof. intros H Hv p f L. rewrite lookup_relink2 in L. repeat case_decide; try (injection L as <-; done); try done. by apply (H p). Qed.

(** The invariant reads the side maps pointwise. *)
Lemma cutinv_ext N ha hb ha' hb' Ψa Ψb Ψ qa qb q :
  (∀ o, ha' o = ha o) → (∀ o, hb' o = hb o) → cutinv N ha hb Ψa Ψb Ψ qa qb q → cutinv N ha' hb' Ψa Ψb Ψ qa qb q.
Proof.
  intros Ea Eb [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  assert (mren ha' Ψa = mren ha Ψa) as EA by (apply gren_ext; intros o _; by rewrite Ea).
  assert (mren hb' Ψb = mren hb Ψb) as EB by (apply gren_ext; intros o _; by rewrite Eb).
  assert (cU ha' hb' Ψa Ψb = cU ha hb Ψa Ψb) as EU by (unfold cU; by rewrite EA, EB).
  assert (∀ (h h' : cend → cend) q0, (∀ o, h' o = h o) → cimg h' q0 = cimg h q0) as Ec.
  { intros h h' q0 E. unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. unfold gch.
    split; intros (c' & -> & Hc'); exists c'; by rewrite E. }
  constructor; try rewrite EU; try rewrite EA; try rewrite EB; try done.
  - intros o1 o2 v1 v2 H1 H2 E. rewrite !Ea in E. by apply (Hka o1 o2 v1 v2).
  - intros o1 o2 v1 v2 H1 H2 E. rewrite !Eb in E. by apply (Hkb o1 o2 v1 v2).
  - rewrite (Ec ha ha' qa Ea), (Ec hb hb' qb Eb). done.
Qed.

Lemma csub_self o1 o : csub o1 (edual o1) o = o.
Proof. unfold csub. case_decide as E1; [by rewrite E1|]. case_decide as E2; [by rewrite E2, edual_edual|done]. Qed.

(** ** The link of a cut end o1 with another end o2 of side a's interface,
    offered by side a: the holder of o1‾ takes o2 *)

Theorem cut_linkx_offer κ N ha hb g Ψa Ψb Ψ W qa qb q qa' q' i o1 o2 oa1 oa2 S1 S2 x fm1 fm2 :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm g →
  istep qa (EvOffer i (SLink ({[oa1]} ∪ {[oa2]}))) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  g oa1 = o1 → g oa2 = o2 → oa1 ≠ oa2 →
  Ψa !! oa1 = Some ((S1, x), fm1) → Ψa !! oa2 = Some ((S2, pt_dual x), fm2) →
  lok N (mctr Ψa) ({[oa1]} ∪ {[oa2]}) → plink (mpen Ψa) ({[oa1]} ∪ {[oa2]}) →
  istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
  ooffer κ N qa.1 (SLink ({[oa1]} ∪ {[oa2]})) Ψa W (delete oa1 (delete oa2 Ψa)) W ∅ ∧
  ∃ Ψ', ctau (Some N) q.1 (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ' ∧
    cutinv N (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) (delete oa1 (delete oa2 Ψa)) Ψb Ψ' qa' qb q'.
Proof.
  intros Hci Hcs Hg Hst Hag Eo1 Eo2 Hab12 L1 L2 Hlok Hpl Hst'.
  split. { split; [done|]. split; [done|]. exists oa1, oa2, S1, S2, x, fm1, fm2. done. }
  pose proof Hci as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  pose proof Hcs as (Hha & Hhb & Hra & _ & _ & _ & HCa & HCb & Hab).
  assert (∀ o, o ∈ dom Ψa → g o = ha o) as Hgo.
  { intros o Ho. apply Hag. apply elem_of_union_r. by apply chans_mproj. }
  rewrite (Hgo oa1) in Eo1 by (by eapply elem_of_dom_2). rewrite (Hgo oa2) in Eo2 by (by eapply elem_of_dom_2).
  subst o1 o2.
  set (U := cU ha hb Ψa Ψb) in *.
  set (o1 := ha oa1) in *. set (o2 := ha oa2) in *.
  set (e1 := ((S1, x), fm1) : mentry) in *. set (e2 := ((S2, pt_dual x), fm2) : mentry) in *.
  assert (U !! o1 = Some e1) as HU1 by (by eapply cutinv_lookup_a).
  assert (U !! o2 = Some e2) as HU2 by (by eapply cutinv_lookup_a).
  assert (o1 ≠ o2) as Hne12 by (intros E; apply Hab12; by apply (Hka oa1 oa2 e1 e2)).
  assert (ech o1 ∈ q.1) as Hq1 by (inversion Hst'; done).
  assert (edual o1 ∈ dom U) as HU1'.
  { destruct (decide (edual o1 ∈ dom U)) as [?|Hun]; [done|]. exfalso.
    apply (Hf o1); [rewrite Hi; apply ifilt_dom; split; [by eapply elem_of_dom_2|done]|done]. }
  destruct (Hcut o1 ltac:(by eapply elem_of_dom_2) HU1') as (_ & Hn1a & Hn1b).
  apply elem_of_dom in HU1' as [v1 HV1].
  destruct (lok_get N Ψa oa1 oa2 e1 e2 Hlok Hab12 L1 L2) as [Lg1 Lg2].
  pose proof (plink_get Ψa oa1 oa2 e1 e2 Hpl Hab12 L1 L2) as Hss.
  destruct (Hp o1 _ _ HU1 HV1) as [P1 Ex1].
  assert (fle e1.2.1 e1.2.2) as Hw1 by (by apply (Hw o1)).
  assert (fle e2.2.1 e2.2.2) as Hw2 by (by apply (Hw o2)).
  assert (fle v1.2.1 v1.2.2) as Hwv by (by apply (Hw (edual o1))).
  (* the agreement of g with ha *)
  set (Ψa'' := delete oa1 (delete oa2 Ψa)).
  set (X := live qa ∪ chans_of (mproj Ψa)) in *.
  assert (chans_of (mproj Ψa'') ⊆ X) as HX.
  { intros c (o & -> & Ho)%chans_mproj_inv. unfold Ψa'' in Ho. rewrite !dom_delete_L in Ho.
    apply elem_of_union_r, chans_mproj. tss. }
  assert (kinj ha (delete oa2 Ψa)) as Hka2 by (eapply kinj_mono; [|exact Hka]; rewrite dom_delete_L; tss).
  assert (kinj ha Ψa'') as Hka1 by (eapply kinj_mono; [|exact Hka]; unfold Ψa''; rewrite !dom_delete_L; tss).
  assert (kinj g Ψa'') as Hkg by (apply (kinj_ag ha g _ X Hag HX Hka1)).
  assert (mren g Ψa'' = mren ha Ψa'') as Eg by (apply (mren_ag ha g _ X Hag HX)).
  destruct (cU_delete_a ha hb Ψa Ψb oa2 Hka ltac:(by eapply elem_of_dom_2) Hd) as (EV1 & Hd1 & _).
  destruct (cU_delete_a ha hb (delete oa2 Ψa) Ψb oa1 Hka2 ltac:(rewrite dom_delete_L; apply elem_of_dom_2 in L1; tss) Hd1)
    as (EV & HdV & _).
  rewrite EV1 in EV. fold U o1 o2 Ψa'' in EV.
  set (V := delete o1 (delete o2 U)) in *.
  assert (q'.1 = q.1 ∖ {[ech o1]}) as Eq' by (inversion Hst'; done).
  assert (qa'.1 = qa.1) as Eqa' by (inversion Hst; simpl; tss).
  assert (cimg g qa' ⊆ cimg ha qa) as Hcg.
  { pose proof (cimg_step ha g qa qa' _ (chans_of (mproj Ψa)) Hst Hag) as H. simpl in H. tss. }
  assert (cimg (csub o1 o2 ∘ g) qa' ⊆ cimg ha qa) as Hca.
  { rewrite cimg_csub; [done|done|]. intros Y. by apply Hcg in Y. }
  assert (cimg (csub o1 o2 ∘ hb) qb = cimg hb qb) as Hcb by (by apply cimg_csub).
  destruct (decide (ech o1 = ech o2)) as [Ech|Hne].
  - (* o2 = o1‾: a link of the two ends of one channel, csub o1 o2 is the identity *)
    assert (o2 = edual o1) as Eo2 by (destruct (ech_pair_eq o1 o2 (eq_sym Ech)) as [E|E]; [by destruct Hne12|done]).
    assert (∀ (h : cend → cend) o, (csub o1 o2 ∘ h) o = h o) as Eid.
    { intros h o. simpl. rewrite Eo2. apply csub_self. }
    assert (cimg (csub o1 o2 ∘ g) qa' = cimg g qa') as Ecg.
    { unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. unfold gch.
      split; intros (c' & -> & Hc'); exists c'; by rewrite Eid. }
    rewrite Ecg in Hca. rewrite cimg_csub in Hcb by done.
    cut (∃ Ψ', ctau (Some N) q.1 (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ' ∧
      cutinv N g hb Ψa'' Ψb Ψ' qa' qb q').
    { intros (Ψ' & H1 & H2). exists Ψ'. split; [done|]. by apply (cutinv_ext N g hb). }
    assert (cU g hb Ψa'' Ψb = delete o1 (delete (edual o1) U)) as EU'.
    { unfold cU. rewrite Eg. fold (cU ha hb Ψa'' Ψb). rewrite EV. unfold V. by rewrite Eo2. }
    exists Ψ. split.
    + apply ctau_keep.
      * intros o'' (i'' & c'' & E'' & _ & Ho''). injection E'' as <- _ <- <-. rewrite Hi in Ho''.
        apply ifilt_dom in Ho'' as [_ Hn]. apply Hn. rewrite Eo2, edual_edual. by eapply elem_of_dom_2.
      * intros i'' c'' o'' E'' _. injection E'' as <- _ <- <-. right. by rewrite <-Ech.
    + constructor.
      * done.
      * done.
      * by rewrite Eg.
      * rewrite EU', Hi. symmetry. apply ifilt_delete_pair; [by eapply elem_of_dom_2|by eapply elem_of_dom_2].
      * rewrite EU'. by apply upair_delete, upair_delete.
      * rewrite EU'. by apply mcap_delete, mcap_delete.
      * rewrite EU'. by apply mwf_delete, mwf_delete.
      * rewrite EU'. intros p H1 H2. rewrite !dom_delete_L in H1, H2.
        assert (p ≠ o1 ∧ p ≠ edual o1) as [Np1 Np2] by (split; intros ->; tss).
        destruct (Hcut p ltac:(tss) ltac:(tss)) as (Q1 & Q2 & Q3). rewrite Eq'. split_and!.
        -- apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
           destruct (ech_pair_eq o1 p E) as [E'|E']; [by apply Np1|by apply Np2].
        -- intros Y. by apply Hca in Y.
        -- done.
      * intros p Hpd Hq. rewrite Eq' in Hq. apply (Hf p Hpd). tss.
  - destruct (ne_ech o1 o2 Hne) as [D1 D2].
    assert (edual o1 ≠ o2) as D4 by (intros E; apply D2; by rewrite <-E, edual_edual).
    assert (dom V = dom U ∖ {[o2]} ∖ {[o1]}) as EdV by (unfold V; by rewrite !dom_delete_L).
    assert (kinj (csub o1 o2) V) as HkV by (apply kinj_csub_gen; [done|rewrite EdV; tss|rewrite EdV; tss]).
    assert (V = mren ha Ψa'' ∪ mren hb Ψb) as EV' by (rewrite <-EV; done).
    assert (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa'' Ψb = mren (csub o1 o2) V) as EU'.
    { unfold cU. rewrite EV', gren_union by (by rewrite <-EV').
      rewrite <-(gren_gren (csub o1 o2) g) by first [done|(rewrite Eg; eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
      rewrite <-(gren_gren (csub o1 o2) hb) by first [done|(eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
      by rewrite Eg. }
    rewrite (mren_csub_eq o1 o2 V v1) in EU';
      [|unfold V; rewrite !lookup_delete_ne; [done|done|apply not_eq_sym, edual_ne]|rewrite EdV; tss|rewrite EdV; tss|by apply not_eq_sym].
    assert (<[o2 := v1]> (delete (edual o1) V) = <[o2 := v1]> (delete o1 (delete (edual o1) U))) as Edel.
    { unfold V. rewrite (delete_delete (delete o2 U) (edual o1) o1), (delete_delete U (edual o1) o2).
      rewrite (delete_delete (delete (edual o1) U) o1 o2). apply insert_delete_eq. }
    rewrite Edel in EU'.
    assert (∀ e, U !! edual o2 = Some e → mpair N v1 e ∧ mpair N e v1 ∧ e.1.2 = pt_dual v1.1.2) as Pv.
    { intros e He. destruct (Hp o2 _ _ HU2 He) as [P2 Ex2]. simpl in Ex1, Ex2. split_and!.
      - by apply (mpair_link N e1 e2 v1 e).
      - apply (mpair_link N e2 e1 e v1); try done. by apply plink_sym.
      - rewrite Ex2, Ex1. done. }
    destruct (relink2_props N U o1 o2 v1 Hne ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2)
      ltac:(by eapply elem_of_dom_2) Hp Pv) as (Hp' & Hi1 & Hi2).
    assert (∀ Ψ' : menv, Ψ' = ifilt (<[o2 := v1]> (delete o1 (delete (edual o1) U))) → dom Ψ' = dom Ψ →
      cutinv N (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa'' Ψb Ψ' qa' qb q') as Hfin.
    { intros Ψ' EΨ' Edom'. constructor.
      - apply kinj_comp; [done|]. rewrite Eg. eapply kinj_mono; [|exact HkV]. rewrite EV', dom_union_L. tss.
      - apply kinj_comp; [done|]. eapply kinj_mono; [|exact HkV]. rewrite EV', dom_union_L. tss.
      - rewrite <-(gren_gren (csub o1 o2) g) by first [done|(rewrite Eg; eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
        rewrite <-(gren_gren (csub o1 o2) hb) by first [done|(eapply kinj_mono; [|exact HkV]; rewrite EV', dom_union_L; tss)].
        rewrite Eg. apply gren_disjoint; [by rewrite <-EV'|done].
      - by rewrite EU'.
      - by rewrite EU'.
      - rewrite EU'. apply relink2_mcap; [done|by apply (Hc (edual o1))].
      - rewrite EU'. by apply relink2_mwf.
      - rewrite EU', Hcb. intros p H1 H2. rewrite Eq'.
        assert (p ≠ o1 ∧ p ≠ edual o1 ∧ p ∈ dom U ∧ edual p ∈ dom U) as (Np1 & Np2 & Hp1 & Hq2).
        { destruct (relink2_dom _ _ _ _ _ H1) as [->|(Np1 & Np2 & Hp1)];
            destruct (relink2_dom _ _ _ _ _ H2) as [E|(Nq1 & Nq2 & Hq2)].
          - exfalso. by apply (edual_ne o2).
          - split_and!; [done|done|by eapply elem_of_dom_2|done].
          - split_and!; [done|done|done|]. rewrite E. by eapply elem_of_dom_2.
          - done. }
        destruct (Hcut p Hp1 Hq2) as (Q1 & Q2 & Q3). split_and!; [| |done].
        + apply elem_of_difference. split; [done|]. intros E%elem_of_singleton.
          destruct (ech_pair_eq o1 p E) as [E'|E']; [by apply Np1|by apply Np2].
        + intros Y. by apply Hca in Y.
      - intros p Hpd Hq. rewrite Edom' in Hpd. rewrite Eq' in Hq. apply (Hf p Hpd). tss. }
    destruct (decide (edual o2 ∈ dom U)) as [Hpr2|Hun2].
    + (* o2 is paired: the holder of o1‾ and the holder of o2‾ now make a pair *)
      exists Ψ. split.
      * apply ctau_keep.
        -- intros o'' (i'' & c'' & E'' & _ & Ho''). injection E'' as <- _ <- <-. rewrite Hi in Ho''.
           by apply ifilt_dom in Ho'' as [_ Hn].
        -- intros i'' c'' o'' E'' _. injection E'' as <- _ <- <-. right.
           by destruct (Hcut o2 ltac:(by eapply elem_of_dom_2) Hpr2) as (? & _).
      * apply Hfin; [by rewrite Hi1, Hi|done].
    + (* o2 is an interface end of the composite: a mixed link there *)
      assert (Ψ !! o2 = Some e2) as HΨ2 by (rewrite Hi; by apply ifilt_lookup).
      assert (mixfit N e2 v1) as Hfit.
      { apply (mixfit_link N e1 e2 v1); try done. }
      exists (<[o2 := v1]> Ψ). split.
      * split; [split|].
        -- intros o'' (i'' & c'' & E'' & _ & Ho''). injection E'' as <- _ <- <-. exists e2, v1. done.
        -- intros Hn. exfalso. apply (Hn o2). exists i, o1. split_and!; [done|done|by eapply elem_of_dom_2].
        -- intros i'' c'' o'' E'' _. injection E'' as <- _ <- <-. left. by eapply elem_of_dom_2.
      * apply Hfin; [by rewrite Hi2, Hi|]. rewrite dom_insert_L. apply elem_of_dom_2 in HΨ2. tss.
Qed.

(** ** The invariant at the start of a composite run *)

Theorem cutinv_init N Ψ1 ΨC Ψ2 ΨD (C1 C2 : gset chan) (M1 M2 : gmap nat expr) :
  mconn (Some N) Ψ1 ΨC C1 Ψ2 ΨD C2 → mcap N (Ψ1 ∪ Ψ2) →
  cutinv N id id (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (Ψ1 ∪ Ψ2) (C1, M1) (C2, M2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), M1 ∪ M2).
Proof.
  intros Hm Hcap. pose proof (mconn_dom_disj _ _ _ _ _ _ _ Hm) as Hdisj.
  destruct Hm as [[Hd1 Hd2 [Hcd Hct] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2] (Hcut & W1 & WC & W2 & WD)].
  assert (Ψ1 ##ₘ ΨC) as D1C by (apply map_disjoint_dom; rewrite <-!dom_mproj; by apply map_disjoint_dom).
  assert (Ψ2 ##ₘ ΨD) as D2D by (apply map_disjoint_dom; rewrite <-!dom_mproj; by apply map_disjoint_dom).
  assert (∀ o, o ∈ dom ΨD ↔ edual o ∈ dom ΨC) as Hcd' by (intros o; rewrite <-!dom_mproj; apply Hcd).
  assert (∀ o, o ∈ dom ΨC → edual o ∈ dom ΨD) as HCD by (intros o Ho; apply Hcd'; by rewrite edual_edual).
  assert (∀ X : menv, chans_of (mproj X) = set_map ech (dom X)) as Ech by (intros X; unfold chans_of; by rewrite dom_mproj).
  assert (chans_of (mproj ΨD) = chans_of (mproj ΨC)) as EDC.
  { apply set_eq. intros c. split; intros (o & -> & Ho)%chans_mproj_inv.
    - rewrite <-(ech_edual o). apply chans_mproj. by apply Hcd'.
    - rewrite <-(ech_edual o). apply chans_mproj. by apply HCD. }
  assert (∀ o, o ∈ dom (Ψ1 ∪ Ψ2) → edual o ∉ dom (Ψ1 ∪ ΨC ∪ (Ψ2 ∪ ΨD))) as Hun.
  { intros o Ho Hd.
    assert (∀ X Y : menv, o ∈ dom X → edual o ∈ dom Y → ech o ∈ chans_of (mproj X) ∩ chans_of (mproj Y)) as Hch.
    { intros X Y H1 H2. apply elem_of_intersection. split; [by apply chans_mproj|]. rewrite <-ech_edual. by apply chans_mproj. }
    rewrite dom_union_L in Ho. rewrite !dom_union_L in Hd.
    apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_union in Hd as [Hd|Hd]; apply elem_of_union in Hd as [Hd|Hd].
    - apply (Hf1 o); rewrite dom_mproj; done.
    - pose proof (Hch _ _ Ho Hd). tss.
    - pose proof (Hch _ _ Ho Hd). tss.
    - pose proof (Hch _ _ Ho Hd). rewrite EDC in *. tss.
    - pose proof (Hch _ _ Ho Hd). tss.
    - pose proof (Hch _ _ Ho Hd). tss.
    - apply (Hf2 o); rewrite dom_mproj; done.
    - pose proof (Hch _ _ Ho Hd). rewrite EDC in *. tss. }
  assert (∀ o, o ∈ dom (Ψ1 ∪ ΨC ∪ (Ψ2 ∪ ΨD)) → edual o ∈ dom (Ψ1 ∪ ΨC ∪ (Ψ2 ∪ ΨD)) → o ∈ dom ΨC ∨ o ∈ dom ΨD) as Hpr.
  { intros o H1 H2. assert (o ∉ dom (Ψ1 ∪ Ψ2)) as Hn by (intros Ho; by apply (Hun o)).
    rewrite !dom_union_L in H1, Hn. destruct (decide (o ∈ dom ΨC)); [by left|right]. tss. }
  assert (cU id id (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) = Ψ1 ∪ ΨC ∪ (Ψ2 ∪ ΨD)) as EU by (unfold cU; by rewrite !mren_id_map).
  constructor; try rewrite EU; try apply kinj_id.
  - by rewrite !mren_id_map.
  - apply map_eq. intros o. apply option_eq. intros en. rewrite ifilt_lookup. split.
    + intros Ho. split.
      * apply lookup_union_Some_raw in Ho as [Ho|[Hn Ho]].
        -- by do 2 apply lookup_union_Some_l.
        -- apply lookup_union_Some_r; [exact Hdisj|].
           by apply lookup_union_Some_l.
      * apply Hun. by eapply elem_of_dom_2.
    + intros [Ho Hn]. apply lookup_union_Some_raw in Ho as [Ho|[N1 Ho]].
      * apply lookup_union_Some_raw in Ho as [Ho|[N2 Ho]]; [by apply lookup_union_Some_l|].
        exfalso. apply Hn. rewrite !dom_union_L, !elem_of_union. right. right. apply HCD. by eapply elem_of_dom_2.
      * apply lookup_union_Some_raw in Ho as [Ho|[N2 Ho]].
        -- apply lookup_union_Some_raw. right. split; [|done]. rewrite lookup_union_None in N1. by destruct N1.
        -- exfalso. apply Hn. rewrite !dom_union_L, !elem_of_union. left. right. apply Hcd'. by eapply elem_of_dom_2.
  - intros o e1 e2 L1 L2.
    destruct (Hpr o ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2)) as [HoC|HoD].
    + pose proof (HCD o HoC) as HoD'. apply elem_of_dom in HoC as [c1 Hc1]. apply elem_of_dom in HoD' as [c2 Hc2].
      assert (e1 = c1) as -> by (rewrite (lookup_union_Some_l _ _ _ _ (lookup_union_Some_r _ _ _ _ D1C Hc1)) in L1; congruence).
      rewrite (lookup_union_Some_r _ _ _ _ Hdisj (lookup_union_Some_r _ _ _ _ D2D Hc2)) in L2. injection L2 as <-.
      assert (mproj ΨC !! o = Some c1.1) as Hp1 by (rewrite lookup_mproj, Hc1; done).
      destruct (Hct o c1.1.1 c1.1.2 ltac:(by destruct c1 as [[??]?])) as (S' & Hp2 & _).
      rewrite lookup_mproj, Hc2 in Hp2. injection Hp2 as Hp2. split; [by apply (Hcut o)|]. by rewrite Hp2.
    + apply elem_of_dom in HoD as [d1 Hd1']. assert (edual o ∈ dom ΨC) as HoC' by (apply Hcd'; by eapply elem_of_dom_2).
      apply elem_of_dom in HoC' as [c2 Hc2].
      assert (e1 = d1) as -> by (rewrite (lookup_union_Some_r _ _ _ _ Hdisj (lookup_union_Some_r _ _ _ _ D2D Hd1')) in L1; congruence).
      rewrite (lookup_union_Some_l _ _ _ _ (lookup_union_Some_r _ _ _ _ D1C Hc2)) in L2. injection L2 as <-.
      assert (mproj ΨC !! edual o = Some c2.1) as Hp1 by (rewrite lookup_mproj, Hc2; done).
      destruct (Hct (edual o) c2.1.1 c2.1.2 ltac:(by destruct c2 as [[??]?])) as (S' & Hp2 & _).
      rewrite edual_edual, lookup_mproj, Hd1' in Hp2. injection Hp2 as Hp2.
      destruct (Hcut (edual o) c2 d1 Hc2 ltac:(by rewrite edual_edual)) as [Pt Ps]. split.
      * split; [by apply tsum_ok_comm|by apply pdual_sym].
      * rewrite Hp2. simpl. by rewrite pt_dual_dual.
  - intros o en Ho. apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]];
      apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]].
    + apply (Hcap o). by apply lookup_union_Some_l.
    + destruct (proj1 (elem_of_dom ΨD (edual o)) (HCD o ltac:(by eapply elem_of_dom_2))) as [d Hd].
      destruct (Hcut o en d Ho Hd) as [Ht _]. by eapply tsum_ok_fle_l.
    + apply (Hcap o). apply lookup_union_Some_r; [|done]. apply map_disjoint_dom.
      intros k A B. apply (H12 (ech k)); by apply chans_mproj.
    + assert (edual o ∈ dom ΨC) as Hc by (apply Hcd'; by eapply elem_of_dom_2). apply elem_of_dom in Hc as [c Hc].
      destruct (Hcut (edual o) c en Hc ltac:(by rewrite edual_edual)) as [Ht _]. by eapply tsum_ok_fle_r.
  - apply mwf_union; apply mwf_union; done.
  - intros o H1 H2. rewrite !cimg_id. simpl.
    assert (ech o ∈ chans_of (mproj ΨC)) as HK.
    { destruct (Hpr o H1 H2) as [Ho|Ho]; [by apply chans_mproj|]. rewrite <-EDC. by apply chans_mproj. }
    split_and!; [tss|intros Y; apply (HC1 (ech o)); tss|intros Y; apply (HC2 (ech o)); tss].
  - intros o Ho. simpl. rewrite dom_union_L, elem_of_union in Ho.
    assert (ech o ∈ chans_of (mproj Ψ1) ∪ chans_of (mproj Ψ2)) as Hch by (destruct Ho; [apply elem_of_union_l|apply elem_of_union_r]; by apply chans_mproj).
    intros Hq. apply elem_of_union in Hq as [[Hq|Hq]%elem_of_union|Hq].
    + apply (HC1 (ech o)); tss.
    + apply (HC2 (ech o)); tss.
    + apply elem_of_union in Hch as [Hch|Hch]; [apply (H1C (ech o)); tss|apply (H2C (ech o)); tss].
Qed.
