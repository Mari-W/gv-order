(** * P-Connect runs, toward the descents (P_LF v2, stage 3, item 5, cDesc)

    The parts of [cDesc] (lockfree/CSide.v) that read only the run
    invariant at single positions and the side runs:

    - a composite event a side thread takes part in is an event of that
      side within the composite position's segment of the side run
      ([part_back_a]);
    - a thread waiting in a side waits in the composite on the image of
      the end ([waits_lift], [waits_comp_a]);
    - a thread starved in side a takes part in no composite event from
      some position on ([side_starved_quiet]);
    - if no composite thread is starved, such a thread eventually waits
      at every composite position only on side ends whose image is a cut
      or fused end, restricted in the composite ([starved_side_cut]).

    - case A of the descent: a thread starved in side a whose waited end
      maps to a composite interface end infinitely often is starved in
      the composite ([side_starved_comp], [side_starved_cases]).

    The rest of the descent is blocked: [cDesc] is false for the run
    clauses as they stand, even with F2's spare unit (RC/STATE.md, run
    11: a side may move an interface end between its own threads
    forever, [neglect] counts every move, and the partner of a starved
    thread in the other side is then never neglected). *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.OpenPolicy lockfree.CPm lockfree.CKc lockfree.CComp
  relation.ExProp lockfree.RunsOf lockfree.RunsSeq lockfree.CRun lockfree.CSide.

Local Ltac tss := timeout 20 set_solver.

(** ** Waiting under the side map *)

Lemma waits_lift ha hb qa qb q t o : csplit ha hb qa qb q → waits qa t o → waits q t (ha o).
Proof.
  intros (_ & _ & _ & _ & EM & Hd & _) (e & σ & e' & He & Hs & Ho).
  exists (emap ha e), (smap ha σ), (emap ha e'). split_and!.
  - rewrite EM. apply lookup_union_Some_l. unfold sideM. by rewrite lookup_fmap, He.
  - exact (tstep_emap ha e (LSess σ) e' Hs I).
  - rewrite sends_smap. by apply elem_of_map_2.
Qed.

Lemma waits_lift_b ha hb qa qb q t o : csplit ha hb qa qb q → waits qb t o → waits q t (hb o).
Proof. intros Hc. apply waits_lift with ha qa. by apply csplit_sym. Qed.

Lemma waits_dom q t o : waits q t o → t ∈ dom q.2.
Proof. intros (e & _ & _ & He & _). by eapply elem_of_dom_2. Qed.

Lemma waits_pend q t o : waits q t o → pend q t.
Proof.
  intros (e & σ & e' & He & Hs & _). destruct (act_step e (LSess σ) e' Hs) as (a & Ha & Ho).
  exists e, a. split_and!; [done|done|]. destruct a, σ; simpl in Ho; try done; unfold is_sess; simpl; by eexists.
Qed.


(** ** A side interface end whose image is no composite interface end *)

Lemma cut_of_iface N ha hb Ψa Ψb Ψs qa qb q Ψ o : cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  mle Ψs Ψ → o ∈ dom Ψa → ha o ∉ dom Ψ →
  edual (ha o) ∈ dom (cU ha hb Ψa Ψb) ∧ ech (ha o) ∈ q.1 ∧ ech (ha o) ∉ cimg ha qa ∧ ech (ha o) ∉ cimg hb qb.
Proof.
  intros Hc Hcs Hle Ho Hn.
  assert (ha o ∈ dom (cU ha hb Ψa Ψb)) as HU.
  { rewrite cU_dom. apply elem_of_union_l. pose proof Hc as [Hka _ _ _ _ _ _ _ _].
    apply elem_of_dom in Ho as [en Hen]. apply elem_of_dom_2 with en. by apply gren_lookup. }
  assert (edual (ha o) ∈ dom (cU ha hb Ψa Ψb)) as Hp.
  { destruct (decide (edual (ha o) ∈ dom (cU ha hb Ψa Ψb))) as [?|Hnp]; [done|]. exfalso. apply Hn.
    rewrite <-(mle_dom _ _ Hle). destruct Hc as [_ _ _ Hi _ _ _ _ _]. rewrite Hi. by apply ifilt_dom. }
  split; [done|]. destruct Hc as [_ _ _ _ _ _ _ Hcut _]. exact (Hcut _ HU Hp).
Qed.

(** ** A link redex on a restricted end is enabled *)

Lemma link_enabled q t e os e' o : q.2 !! t = Some e → tstep e (LSess (SLink os)) e' → o ∈ os → ech o ∈ q.1 →
  tenabled q t.
Proof.
  destruct q as [C M]. simpl. intros He Hs Ho Hc.
  destruct (act_step e _ e' Hs) as (a & Ha & Hof).
  destruct a as [| | |v|o0|o0 v|o0|o1 o2|o0 i|o0]; simpl in Hof; try done. subst os.
  apply (tenabled_of_need C M t e (ALink o1 o2) He Ha). simpl.
  apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho; subst o; [by left|by right].
Qed.

(** A side thread whose link redex names an end with a restricted image
    is enabled in the composite. *)
Lemma link_lift_enabled ha hb qa qb q t e os e' o : csplit ha hb qa qb q →
  qa.2 !! t = Some e → tstep e (LSess (SLink os)) e' → o ∈ os → ech (ha o) ∈ q.1 → tenabled q t.
Proof.
  intros (_ & _ & _ & _ & EM & _) He Hs Ho Hc.
  apply (link_enabled q t (emap ha e) (set_map ha os) (emap ha e') (ha o)).
  - rewrite EM. apply lookup_union_Some_l. unfold sideM. by rewrite lookup_fmap, He.
  - exact (tstep_emap ha e (LSess (SLink os)) e' Hs I).
  - by apply elem_of_map_2.
  - done.
Qed.

(** A thread of a fair run that never takes part again is not enabled
    forever. *)
Lemma fair_not_enabled ρ t K : ofair ρ → (∀ k, K ≤ k → t ∉ lparts (OpenRun.or_l ρ k)) →
  ¬ (∀ k, K ≤ k → tenabled (or_q ρ k) t).
Proof.
  intros Hf Hn He. destruct (Hf t K) as (j & Hj & [Ht|Hne]); [exact (Hn j Hj Ht)|exact (Hne (He j Hj))].
Qed.

Section desc.
  Context (EM : excluded_middle).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 Ψ0 : menv) (pa pb p : proc) (Af Bf : world → policy).
  Context (ρ : orun) (Hρ : orun_of κ N (λ _ _ _ _, True) R Ψ0 p ρ).
  Context (sk : nat → cst).
  Context (Hsk : ∀ k, cinv κ N T R Ψa0 Ψb0 pa pb Af Bf (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)).
  Context (Hsu : ∀ k, csucc (sk k) (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (OpenRun.or_l ρ k) (or_X ρ k) (or_q ρ (S k)) (or_Ψ ρ (S k)) (or_W ρ (S k)) (sk (S k))).
  Context (Ra Rb : world) (ρa ρb : orun).
  Context (Fa : sfacts κ N R Ψa0 pa Af ρ (sHa sk) (sqa sk) (sΨa sk) Ra ρa).
  Context (Fb : sfacts κ N R Ψb0 pb Bf ρ (sHb sk) (sqb sk) (sΨb sk) Rb ρb).

  Local Abbreviation q := (or_q ρ).
  Local Abbreviation l := (OpenRun.or_l ρ).
  Local Abbreviation Ψ := (or_Ψ ρ).
  Local Abbreviation La := (hL (sHa sk)).
  Local Abbreviation Lb := (hL (sHb sk)).

  Lemma csplit_k k : csplit (c_ha (sk k)) (c_hb (sk k)) (sqa sk k) (sqb sk k) (q k).
  Proof. exact (sk_csplit' κ N T R Ψa0 Ψb0 pa pb Af Bf ρ sk Hsk k). Qed.

  Lemma La_step k : La k ≤ La (S k).
  Proof. exact (hL_step _ _ _ _ (sk_step_a' ρ sk Hsu) k). Qed.

  Lemma La_mono k k' : k ≤ k' → La k ≤ La k'.
  Proof. induction 1; [done|]. etrans; [done|apply La_step]. Qed.

  (** A composite event that a thread of side a takes part in is a side-a
      event in the segment of the composite position. *)
  Lemma part_back_a k t : t ∈ dom (sqa sk k).2 → t ∈ lparts (l k) →
    ∃ j, La k ≤ j ∧ j < La (S k) ∧ t ∈ lparts (OpenRun.or_l ρa j).
  Proof.
    intros Hd Ht. pose proof (Hsu k) as H. unfold csucc in H.
    destruct (l k) as [ev|] eqn:El; [|simpl in Ht; set_solver]. simpl in Ht.
    destruct H as (ra & rb & xa & xb & E1 & _ & _ & _ & Ep & _ & Db).
    assert (t ∈ rparts ra) as Hra.
    { rewrite Ep in Ht. apply elem_of_union in Ht as [Ht|Ht]; [done|]. exfalso.
      destruct (csplit_k k) as (_ & _ & _ & _ & _ & Hdis & _). apply Db in Ht. unfold sqa in Hd. set_solver. }
    destruct (rparts_elem ra t Hra) as (n & r & Hn & Htr).
    destruct (hpush_lookup (or_W ρ k) (c_Ha (sk k)) (c_qa (sk k)) (c_Ψa (sk k)) ra xa n r Hn) as (e & He & Ee).
    assert (n < length ra) as Hnl by (apply lookup_lt_is_Some; eauto).
    assert (La (S k) = La k + length ra) as EL.
    { unfold hL, sHa. rewrite E1, hpush_len. done. }
    exists (La k + n). split_and!; [lia|lia|].
    destruct Fa as (_ & _ & _ & _ & _ & A1 & _).
    destruct (A1 (S k) (La k + n) ltac:(lia)) as (_ & El' & _). rewrite El'.
    unfold hv, hrun, hL, sHa. simpl. rewrite E1. unfold hL, sHa in He. rewrite He. simpl. by rewrite Ee.
  Qed.

  (** A thread waiting in side a at a composite position waits in the
      composite on the image of the end. *)
  Lemma waits_comp_a k t o : waits (or_q ρa (La k)) t o → waits (q k) t (c_ha (sk k) o).
  Proof.
    destruct Fa as (_ & _ & _ & _ & _ & _ & A2 & _). rewrite (proj1 (A2 k)). apply waits_lift with (c_hb (sk k)) (sqb sk k).
    apply csplit_k.
  Qed.

  (** A thread starved in side a takes part in no composite event from
      some composite position on, and it is a thread of side a there. *)
  Lemma side_starved_quiet t k0 : tstarve ρa t k0 →
    ∃ K, ∀ k, K ≤ k → t ∉ lparts (l k) ∧ t ∈ dom (sqa sk k).2.
  Proof.
    intros [Hn _]. destruct Fa as (_ & _ & _ & _ & _ & A1 & A2 & A3 & _).
    destruct (EM (∃ K, k0 ≤ La K)) as [(K & HK)|Hb].
    - exists K. intros k Hk.
      assert (k0 ≤ La k) as Hk0 by (etrans; [exact HK|by apply La_mono]).
      assert (t ∈ dom (sqa sk k).2) as Hd.
      { destruct (Hn (La k) Hk0) as [_ [o Hw]]. rewrite (proj1 (A2 k)) in Hw. by apply waits_dom in Hw. }
      split; [|done]. intros Ht. destruct (part_back_a k t Hd Ht) as (j & Hj1 & _ & Htj).
      exact (proj1 (Hn j ltac:(lia)) Htj).
    - assert (∀ k, La k < k0) as Hlt by (intros k; destruct (decide (k0 ≤ La k)); [exfalso; eauto|lia]).
      destruct (ev_const EM La La_step (ex_intro _ k0 (λ k, Nat.lt_le_incl _ _ (Hlt k)))) as [K1 HK1].
      destruct (A3 k0 ltac:(intros k; specialize (Hlt k); lia)) as [_ [K HK]].
      exists (K + K1). intros k Hk. destruct (HK k ltac:(lia)) as (Eq & _ & _).
      assert (t ∈ dom (sqa sk k).2) as Hd.
      { destruct (Hn k0 (Nat.le_refl _)) as [_ [o Hw]]. rewrite Eq in Hw. by apply waits_dom in Hw. }
      split; [|done]. intros Ht. destruct (part_back_a k t Hd Ht) as (j & Hj1 & Hj2 & _).
      pose proof (HK1 k ltac:(lia)). pose proof (HK1 (S k) ltac:(lia)). lia.
  Qed.

  Lemma jinv_k k : ∃ Ψs, cutinv N (c_ha (sk k)) (c_hb (sk k)) (sΨa sk k) (sΨb sk k) Ψs (sqa sk k) (sqb sk k) (q k) ∧
    csplit (c_ha (sk k)) (c_hb (sk k)) (sqa sk k) (sqb sk k) (q k) ∧ mle Ψs (Ψ k).
  Proof. destruct (Hsk k) as (_ & [HJ _] & _). exact HJ. Qed.

  (** A thread starved in side a waits in side a at every composite
      position from some point on. *)
  Lemma side_starved_waits t k0 : tstarve ρa t k0 → ∃ K, ∀ k, K ≤ k → ∃ o, waits (sqa sk k) t o.
  Proof.
    intros [Hn _]. destruct Fa as (_ & _ & _ & _ & _ & _ & A2 & A3 & _).
    destruct (EM (∃ K, k0 ≤ La K)) as [(K & HK)|Hb].
    - exists K. intros k Hk.
      assert (k0 ≤ La k) as Hk0 by (etrans; [exact HK|by apply La_mono]).
      destruct (Hn (La k) Hk0) as [_ [o Hw]]. rewrite (proj1 (A2 k)) in Hw. by exists o.
    - assert (∀ k, La k < k0) as Hlt by (intros k; destruct (decide (k0 ≤ La k)); [exfalso; eauto|lia]).
      destruct (A3 k0 ltac:(intros k; specialize (Hlt k); lia)) as [_ [K HK]].
      exists K. intros k Hk. destruct (HK k Hk) as (Eq & _ & _).
      destruct (Hn k0 (Nat.le_refl _)) as [_ [o Hw]]. rewrite Eq in Hw. by exists o.
  Qed.

  (** If no composite thread is starved, a thread starved in side a waits,
      from some composite position on, only on side ends whose images are
      no composite interface ends: an interface end of a then has its
      image paired in U (a cut end or a fused end), restricted in the
      composite. *)
  Lemma starved_side_cut t k0 : (∀ t k, ¬ tstarve ρ t k) → tstarve ρa t k0 →
    ∃ K, ∀ k, K ≤ k → t ∉ lparts (l k) ∧ (∃ o, waits (sqa sk k) t o) ∧
      ∀ o, waits (sqa sk k) t o → c_ha (sk k) o ∉ dom (Ψ k) ∧
        (o ∈ dom (sΨa sk k) → edual (c_ha (sk k) o) ∈ dom (cU (c_ha (sk k)) (c_hb (sk k)) (sΨa sk k) (sΨb sk k)) ∧
          ech (c_ha (sk k) o) ∈ (q k).1).
  Proof.
    intros Hns Hst.
    destruct (side_starved_quiet t k0 Hst) as [K0 HK0]. destruct (side_starved_waits t k0 Hst) as [K1 HK1].
    assert (∀ k, K0 + K1 ≤ k → ∃ o, waits (q k) t o) as Hwc.
    { intros k Hk. destruct (HK1 k ltac:(lia)) as [o Ho]. exists (c_ha (sk k) o).
      exact (waits_lift _ _ _ _ _ t o (csplit_k k) Ho). }
    destruct (EM (∃ j, K0 + K1 ≤ j ∧ ∀ j' o, j ≤ j' → waits (q j') t o → o ∉ dom (Ψ j'))) as [(j & Hj & Hno)|Hn].
    2:{ exfalso. apply (Hns t (K0 + K1)). split.
        - intros j' Hj'. split; [apply (HK0 j' ltac:(lia))|by apply Hwc].
        - intros j1 Hj1. destruct (EM (∃ j' o, j1 ≤ j' ∧ waits (q j') t o ∧ o ∈ dom (Ψ j'))) as [?|Hn']; [done|].
          exfalso. apply Hn. exists j1. split; [done|]. intros j' o Hj' Hw Hd. apply Hn'. eauto. }
    exists j. intros k Hk. split; [apply (HK0 k ltac:(lia))|]. split; [apply (HK1 k ltac:(lia))|].
    intros o Hw. pose proof (waits_lift _ _ _ _ _ t o (csplit_k k) Hw) as Hwq.
    pose proof (Hno k _ Hk Hwq) as Hnd. split; [done|]. intros Hd.
    destruct (jinv_k k) as (Ψs & Hc & Hcs & Hle).
    destruct (cut_of_iface _ _ _ _ _ _ _ _ _ _ o Hc Hcs Hle Hd Hnd) as (H1 & H2 & _). done.
  Qed.

  (** The link disjunct (Fix L, D18): a thread starved in side a whose
      redex is, from some composite position on, a link naming an
      interface end or a restricted end of a cannot exist when no
      composite thread is starved: the image of that end is restricted in
      the composite, so the link is a composite τ redex, which fairness
      fires. *)
  Lemma starved_link_false t k0 K : ofair ρ → (∀ t k, ¬ tstarve ρ t k) → tstarve ρa t k0 →
    (∀ k, K ≤ k → ∃ e os e' o, (sqa sk k).2 !! t = Some e ∧ tstep e (LSess (SLink os)) e' ∧ o ∈ os ∧
       (o ∈ dom (sΨa sk k) ∨ ech o ∈ (sqa sk k).1)) → False.
  Proof.
    intros Hf Hns Hst Hl. destruct (starved_side_cut t k0 Hns Hst) as [K1 HK1].
    apply (fair_not_enabled ρ t (K + K1) Hf); [intros k Hk; apply (HK1 k ltac:(lia))|].
    intros k Hk. destruct (Hl k ltac:(lia)) as (e & os & e' & o & He & Hs & Ho & Hd).
    pose proof (csplit_k k) as Hcs.
    apply (link_lift_enabled _ _ _ _ _ t e os e' o Hcs He Hs Ho).
    destruct Hd as [Hd|Hd].
    - destruct (HK1 k ltac:(lia)) as (_ & _ & Hw).
      assert (waits (sqa sk k) t o) as Hwo.
      { exists e, (SLink os), e'. split_and!; [done|done|]. simpl. done. }
      by destruct (Hw o Hwo) as [_ H2]; destruct (H2 Hd).
    - destruct Hcs as (Hd1 & _ & _ & _ & _ & _ & HCa & _). apply HCa. unfold cimg.
      rewrite (ech_gch _ o Hd1). by apply elem_of_map_2.
  Qed.

  (** Case A of the descent: a thread starved in side a whose waited end
      maps to a composite interface end at infinitely many composite
      positions is starved in the composite. *)
  Lemma side_starved_comp t k0 : tstarve ρa t k0 →
    (∀ K, ∃ k o, K ≤ k ∧ waits (sqa sk k) t o ∧ c_ha (sk k) o ∈ dom (Ψ k)) → ∃ K, tstarve ρ t K.
  Proof.
    intros Hst Hio. destruct (side_starved_quiet t k0 Hst) as [K0 HK0]. destruct (side_starved_waits t k0 Hst) as [K1 HK1].
    exists (K0 + K1). split.
    - intros j Hj. split; [apply (HK0 j ltac:(lia))|]. destruct (HK1 j ltac:(lia)) as [o Ho].
      exists (c_ha (sk j) o). exact (waits_lift _ _ _ _ _ t o (csplit_k j) Ho).
    - intros j Hj. destruct (Hio j) as (k & o & Hk & Hw & Hd). exists k, (c_ha (sk k) o). split_and!; [done| |done].
      exact (waits_lift _ _ _ _ _ t o (csplit_k k) Hw).
  Qed.

  (** The dichotomy of the descent: either case A, or from some position
      on the waited end of the starved thread never maps to a composite
      interface end. *)
  Lemma side_starved_cases t k0 : tstarve ρa t k0 →
    (∃ K, tstarve ρ t K) ∨ (∃ K, ∀ k o, K ≤ k → waits (sqa sk k) t o → c_ha (sk k) o ∉ dom (Ψ k)).
  Proof.
    intros Hst.
    destruct (EM (∀ K, ∃ k o, K ≤ k ∧ waits (sqa sk k) t o ∧ c_ha (sk k) o ∈ dom (Ψ k))) as [Hio|Hn].
    - left. exact (side_starved_comp t k0 Hst Hio).
    - right. destruct (EM (∃ K, ∀ k o, K ≤ k → waits (sqa sk k) t o → c_ha (sk k) o ∉ dom (Ψ k))) as [?|Hn']; [done|].
      exfalso. apply Hn. intros K.
      destruct (EM (∃ k o, K ≤ k ∧ waits (sqa sk k) t o ∧ c_ha (sk k) o ∈ dom (Ψ k))) as [?|Hn'']; [done|].
      exfalso. apply Hn'. exists K. intros k o Hk Hw Hd. apply Hn''. by exists k, o.
  Qed.
End desc.
