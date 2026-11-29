(** * P-Connect runs, the composite's restricted channels (P_LF v2, stage 3)

    [cut_pm] (lockfree/CPm.v) asks that every restricted channel of the
    composite is the image of a restricted channel of a side or a channel
    with both ends in U ([kcover]). It holds at the start and after every
    kind of composite move ([cmove]); one lemma per kind, at the level of
    the domains of U. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.CPm.

Local Ltac tss := timeout 20 set_solver.

(** ** Helpers *)

Lemma dom_cU_iff ha hb Ψa Ψb o : kinj ha Ψa → kinj hb Ψb →
  o ∈ dom (cU ha hb Ψa Ψb) ↔ (∃ a, o = ha a ∧ a ∈ dom Ψa) ∨ (∃ b, o = hb b ∧ b ∈ dom Ψb).
Proof.
  intros Hka Hkb. rewrite cU_dom, (gren_dom ha Ψa Hka), (gren_dom hb Ψb Hkb), elem_of_union, !elem_of_map. done.
Qed.

Lemma kc_intro ha hb Ψa Ψb qa qb q :
  (∀ c, c ∈ q.1 → c ∈ cimg ha qa ∨ c ∈ cimg hb qb ∨
     ∃ o, c = ech o ∧ o ∈ dom (cU ha hb Ψa Ψb) ∧ edual o ∈ dom (cU ha hb Ψa Ψb)) →
  kcover ha hb Ψa Ψb qa qb q.
Proof.
  intros H c Hc. destruct (H c Hc) as [H1|[H1|(o & -> & H1 & H2)]].
  - by apply elem_of_union_l, elem_of_union_l.
  - by apply elem_of_union_l, elem_of_union_r.
  - apply elem_of_union_r. by apply fch_in.
Qed.

Lemma kc_elim ha hb Ψa Ψb qa qb q c : kcover ha hb Ψa Ψb qa qb q → c ∈ q.1 →
  c ∈ cimg ha qa ∨ c ∈ cimg hb qb ∨
  ∃ o, c = ech o ∧ o ∈ dom (cU ha hb Ψa Ψb) ∧ edual o ∈ dom (cU ha hb Ψa Ψb).
Proof.
  intros H Hc. apply H in Hc. apply elem_of_union in Hc as [[Hc|Hc]%elem_of_union|Hc]; [by left|by right; left|].
  right; right. apply elem_fch in Hc as (o & -> & H1 & H2). eauto.
Qed.

Lemma istep_C_eq q ev q' : istep q ev q' → q'.1 ⊆ (q.1 ∖ evrm ev) ∪ evnew ev.
Proof. inversion 1; subst; simpl; try (match goal with H : beta_lbl _ |- _ => destruct H as [-> | ->] end); simpl; tss. Qed.

Lemma evrm_evmap g ev : dcomm g → evrm (evmap g ev) = set_map (gch g) (evrm ev).
Proof.
  intros Hg. destruct ev as [i α [| |o1 o2]|i j [| |o| | |]|i σ]; simpl; try by rewrite set_map_empty.
  - by rewrite set_map_singleton_L, (ech_gch g o1 Hg).
  - by rewrite set_map_singleton_L, (ech_gch g o Hg).
  - destruct σ; simpl; try by rewrite set_map_empty. apply (fchans_emap g Hg).
Qed.

Lemma cimg_ag' (g h : cend → cend) (q : config) :
  (∀ c, c ∈ q.1 → gch g c = gch h c) → cimg g q = cimg h q.
Proof.
  intros E. unfold cimg. apply set_eq. intros c. rewrite !elem_of_map.
  split; intros (c0 & -> & Hc0); exists c0; (split; [|done]); by rewrite E.
Qed.

Lemma gch_ag (g h : cend → cend) (X : gset chan) c : (∀ o, ech o ∈ X → g o = h o) → c ∈ X → gch g c = gch h c.
Proof. intros E Hc. unfold gch. rewrite E; [done|]. done. Qed.

(** The domain of U after a step that keeps the domains of both sides and
    their maps on them. *)
Lemma dom_cU_ag ha hb ha' hb' Ψa Ψb Ψa' Ψb' :
  kinj ha Ψa → kinj hb Ψb → kinj ha' Ψa' → kinj hb' Ψb' → dom Ψa' = dom Ψa → dom Ψb' = dom Ψb →
  (∀ a, a ∈ dom Ψa → ha' a = ha a) → (∀ b, b ∈ dom Ψb → hb' b = hb b) →
  dom (cU ha' hb' Ψa' Ψb') = dom (cU ha hb Ψa Ψb).
Proof.
  intros H1 H2 H3 H4 Ea Eb Ga Gb. apply set_eq. intros o. rewrite !dom_cU_iff by done. rewrite Ea, Eb.
  split; intros [(a & -> & Ha)|(b & -> & Hb)].
  - left. exists a. by rewrite Ga.
  - right. exists b. by rewrite Gb.
  - left. exists a. by rewrite Ga.
  - right. exists b. by rewrite Gb.
Qed.

Lemma cutinv_kinj N ha hb Ψa Ψb Ψ qa qb q : cutinv N ha hb Ψa Ψb Ψ qa qb q → kinj ha Ψa ∧ kinj hb Ψb.
Proof. intros H. destruct H as [Hka Hkb _ _ _ _ _ _ _]. by split. Qed.

(** ** A τ step of side a *)

Lemma kc_tau_a N ha hb ha' hb' Ψa Ψa' Ψb Ψs Ψs' qa qb q qa' q' ea :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb' Ψa' Ψb Ψs' qa' qb q' → dcomm ha' →
  istep qa ea qa' →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ qb.1 ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  istep q (evmap ha' ea) q' → dom Ψa' = dom Ψa →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb' Ψa' Ψb qa' qb q'.
Proof.
  intros Hc Hc' Hha' Hst Hag Hagb Hst' Ed Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' Hkb'].
  assert (dom (cU ha' hb' Ψa' Ψb) = dom (cU ha hb Ψa Ψb)) as EU.
  { apply dom_cU_ag; try done.
    - intros a Ha. apply Hag. apply elem_of_union_r. by apply chans_mproj.
    - intros b Hb. apply Hagb. apply elem_of_union_r. by apply chans_mproj. }
  assert (cimg hb' qb = cimg hb qb) as EB.
  { apply cimg_ag'. intros c Hc0. apply (gch_ag _ _ (qb.1 ∪ chans_of (mproj Ψb))); [done|tss]. }
  apply kc_intro. intros c Hcq. rewrite EU, EB.
  pose proof (istep_C_eq _ _ _ Hst' c Hcq) as Hcq'.
  apply elem_of_union in Hcq' as [[Hq Hnr]%elem_of_difference|Hn].
  - destruct (kc_elim _ _ _ _ _ _ _ c Hk Hq) as [Hca|[Hcb|Hf]]; [|by right; left|by right; right].
    left. apply elem_of_map in Hca as (c0 & -> & Hc0).
    assert (gch ha' c0 = gch ha c0) as Eg by (apply (gch_ag _ _ (qa.1 ∪ chans_of (mproj Ψa))); [done|tss]).
    destruct (decide (c0 ∈ qa'.1)) as [H1|H1].
    + apply elem_of_map. exists c0. by rewrite Eg.
    + exfalso. apply Hnr. rewrite (evrm_evmap ha' ea Hha'). rewrite <-Eg. apply elem_of_map_2.
      destruct (decide (c0 ∈ evrm ea)) as [|Hn']; [done|]. exfalso. apply H1.
      apply (istep_C_keep _ _ _ Hst). tss.
  - left. rewrite evnew_evmap in Hn. apply elem_of_map in Hn as (c0 & -> & Hc0).
    apply elem_of_map_2. by apply (istep_evnew_in _ _ _ Hst).
Qed.

(** ** An offer of side a to the outside other than a message *)

Lemma kc_offer_a N ha hb ha' Ψa Ψa' Ψb Ψs Ψs' Ψ qa qb q qa' q'' K i σa :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb Ψa' Ψb Ψs' qa' qb (q''.1 ∪ K, q''.2) → mle Ψs Ψ →
  istep qa (EvOffer i σa) qa' → (∀ o v, σa ≠ SSend o v) → K = ∅ →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  istep q (EvOffer i (smap ha' σa)) q'' →
  set_map ha' (sends σa) ⊆ dom Ψ → (∀ a, a ∈ dom Ψa → a ∈ dom Ψa' ∨ a ∈ sends σa) →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb Ψa' Ψb qa' qb (q''.1 ∪ K, q''.2).
Proof.
  intros Hc Hc' Hle Hst Hns -> Hag Hst' Hsd Hdom Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' _].
  pose proof Hc as [_ _ _ Hi _ _ _ _ _].
  assert (qa'.1 = qa.1) as Eqa.
  { destruct qa as [C M]. destruct (offer_inv _ _ _ _ _ Hst) as (? & ? & _ & _ & _ & ->). simpl.
    destruct σa as [o v| | | | |]; [exfalso; by apply (Hns o v)|simpl; tss..]. }
  assert (q''.1 = q.1) as Eq.
  { destruct q as [C M]. destruct (offer_inv _ _ _ _ _ Hst') as (? & ? & _ & _ & _ & ->). simpl.
    destruct σa as [o v| | | | |]; [exfalso; by apply (Hns o v)|simpl; tss..]. }
  assert (cimg ha' qa' = cimg ha qa) as EA.
  { assert (cimg ha' qa' = cimg ha' qa) as -> by (unfold cimg; by rewrite Eqa).
    apply cimg_ag'. intros c Hc0. apply (gch_ag _ _ (qa.1 ∪ chans_of (mproj Ψa))); [done|tss]. }
  apply kc_intro. intros c Hcq. simpl in Hcq. rewrite union_empty_r_L, Eq in Hcq. rewrite EA.
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hcq) as [Hca|[Hcb|(o & -> & H1 & H2)]]; [by left|by right; left|right; right].
  assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → edual p ∈ dom (cU ha hb Ψa Ψb) → p ∈ dom (cU ha' hb Ψa' Ψb)) as Hkeep.
  { intros p Hp Hp'. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done; apply dom_cU_iff; try done.
    - destruct (Hdom a Ha) as [Ha'|Has].
      + left. exists a. split; [|done]. symmetry. apply Hag. apply elem_of_union_r. by apply chans_mproj.
      + exfalso. assert (ha' a ∈ dom Ψ) as HΨ by (apply Hsd; by apply elem_of_map_2).
        rewrite <-(mle_dom _ _ Hle), Hi in HΨ. apply ifilt_dom in HΨ as [_ Hn].
        rewrite (Hag a) in Hn by (apply elem_of_union_r; by apply chans_mproj). done.
    - right. by exists b. }
  exists o. split_and!; [done|by apply Hkeep|apply Hkeep; [done|by rewrite edual_edual]].
Qed.

(** ** The interfaces after a send and a receive *)

Lemma send_keep κ N C o w Ψ W Ψ' a : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → a ∈ dom Ψ → a ∈ dom Ψ' ∨ a ∈ fends w.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho & _ & Hvr & Hdel & HΘ & Hss & Hpo & Hpe & _ & HV & ->) Ha.
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
  destruct (decide (a = o)) as [->|Hne]; [left; rewrite dom_insert_L; tss|].
  assert (a ∈ dom (delete o Ψ)) as Ha' by (rewrite dom_delete_L; tss).
  rewrite Hdel, dom_union_L in Ha'. apply elem_of_union in Ha' as [Hv|Hr].
  - right. rewrite <-Ed, <-dom_mproj, Hpo, dom_union_L, dom_mproj. tss.
  - left. rewrite dom_insert_L, dom_union_L. tss.
Qed.

Lemma send_dual κ N C o w Ψ W Ψ' y : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → y ∈ fends w → ech y ∈ C →
  edual y ∉ fends w → edual y ∈ dom Ψ'.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho & _ & Hvr & Hdel & HΘ & Hss & Hpo & Hpe & _ & HV & ->) Hy HyC Hny.
  rewrite dom_insert_L, dom_union_L. apply elem_of_union_r, elem_of_union_r.
  rewrite <-dom_mproj, Hpe. destruct Hss as (_ & Hs2 & _). apply Hs2. rewrite edual_edual. split.
  - apply HΘ. done.
  - intros Hd. apply HΘ in Hd as [Hd _]. done.
Qed.

Lemma dom_mrecv (Ψ Ψin : menv) p : p ∈ dom (mrecv_env Ψ Ψin) ↔
  (p ∈ dom Ψ ∧ edual p ∉ dom Ψin) ∨ (p ∈ dom Ψin ∧ edual p ∉ dom Ψ ∧ edual p ∉ dom Ψin).
Proof.
  unfold mrecv_env. rewrite dom_union_L, elem_of_union.
  split.
  - intros [Hp|Hp]; apply elem_of_dom in Hp as [en Hen]; apply map_lookup_filter_Some in Hen as [Hen Hq]; simpl in Hq;
      [left|right]; (split; [by eapply elem_of_dom_2|done]).
  - intros [[Hp Hq]|[Hp Hq]]; apply elem_of_dom in Hp as [en Hen]; [left|right]; apply elem_of_dom; exists en;
      apply map_lookup_filter_Some; by split.
Qed.

Lemma recv_facts κ N C o w Ψ W Ψ' W' K : ooffer κ N C (SRecv o w) Ψ W Ψ' W' K →
  (∀ a, a ∈ dom Ψ → a ∈ dom Ψ' ∨ ech a ∈ K) ∧ (∀ u, u ∈ fends w → u ∈ dom Ψ' ∨ ech u ∈ K) ∧
  (∀ u, u ∈ fends w → edual u ∈ dom Ψ → ech u ∈ K) ∧ (∀ u, u ∈ fends w → edual u ∈ fends w → ech u ∈ K) ∧
  (∀ p, p ∈ dom Ψ' → p ∈ dom Ψ ∨ p ∈ fends w) ∧
  (∀ c, c ∈ K → ∃ u, u ∈ fends w ∧ c = ech u ∧ (edual u ∈ dom Ψ ∨ edual u ∈ fends w)) ∧
  fends w ## dom Ψ.
Proof.
  intros (_ & S0 & x & fm & m & U & S & Ψin & HΨo & _ & _ & Hrok & _ & HV & -> & ->).
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
  assert (dom (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) = dom Ψ) as EdΨ.
  { rewrite dom_insert_L. apply elem_of_dom_2 in HΨo. tss. }
  assert (∀ u, u ∈ fends w → edual u ∈ dom Ψ ∨ edual u ∈ fends w →
    ech u ∈ recv_back (mproj (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj Ψin)) as Hrb.
  { intros u Hu Hd. unfold recv_back. apply elem_of_map_2. apply elem_of_filter. rewrite !dom_mproj, EdΨ, Ed. done. }
  split_and!.
  - intros a Ha. destruct (decide (edual a ∈ dom Ψin)) as [Hd|Hd].
    + right. rewrite <-(ech_edual a). apply Hrb; [by rewrite <-Ed|left; by rewrite edual_edual].
    + left. apply dom_mrecv. left. by rewrite EdΨ.
  - intros u Hu. destruct (decide (edual u ∈ dom Ψ ∨ edual u ∈ fends w)) as [Hd|Hd].
    + right. by apply Hrb.
    + left. apply dom_mrecv. right. rewrite EdΨ, Ed. tauto.
  - intros u Hu Hd. apply Hrb; tauto.
  - intros u Hu Hd. apply Hrb; tauto.
  - intros p Hp. apply dom_mrecv in Hp as [[Hp _]|[Hp _]]; [left; by rewrite <-EdΨ|right; by rewrite <-Ed].
  - intros c Hc. unfold recv_back in Hc. apply elem_of_map in Hc as (u & -> & Hu). apply elem_of_filter in Hu as [Hu1 Hu2].
    rewrite !dom_mproj, Ed in Hu2. rewrite !dom_mproj, EdΨ, Ed in Hu1. eauto.
  - intros u Hu Hd. destruct Hrok as [Hr _]. apply (Hr u); [by rewrite dom_mproj, Ed|]. by rewrite dom_mproj, EdΨ.
Qed.

(** ** A send of side a to the outside *)

Lemma kc_send_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψs Ψs' W qa qb q qa' q'' i oa wa :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb Ψa' Ψb Ψs' qa' qb q'' → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
  istep q (EvOffer i (SSend (ha' oa) (emap ha' wa))) q'' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb Ψa' Ψb qa' qb q''.
Proof.
  intros Hc Hc' Hha' Hst Hag Ho Hst' Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' _].
  assert (qa'.1 = qa.1 ∖ fchans wa) as Eqa.
  { destruct qa as [C M]. by destruct (offer_inv _ _ _ _ _ Hst) as (? & ? & _ & _ & _ & ->). }
  assert (q''.1 = q.1 ∖ fchans (emap ha' wa)) as Eq.
  { destruct q as [C M]. by destruct (offer_inv _ _ _ _ _ Hst') as (? & ? & _ & _ & _ & ->). }
  assert (∀ c, c ∈ fchans wa → gch ha' c ∈ fchans (emap ha' wa)) as Hsent.
  { intros c Hc0. rewrite (fchans_emap ha' Hha'). by apply elem_of_map_2. }
  apply kc_intro. intros c Hcq. rewrite Eq in Hcq. apply elem_of_difference in Hcq as [Hq Hns].
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hq) as [Hca|[Hcb|(o & -> & H1 & H2)]]; [|by right; left|].
  - left. apply elem_of_map in Hca as (c0 & -> & Hc0).
    assert (gch ha' c0 = gch ha c0) as Eg by (apply (gch_ag _ _ (live qa ∪ chans_of (mproj Ψa))); [done|apply elem_of_union_l, live_l, Hc0]).
    destruct (decide (c0 ∈ fchans wa)) as [Hw|Hw].
    + exfalso. apply Hns. rewrite <-Eg. by apply Hsent.
    + apply elem_of_map. exists c0. rewrite Eg. split; [done|]. rewrite Eqa. tss.
  - right; right. exists o.
    assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → ech p ∉ fchans (emap ha' wa) → p ∈ dom (cU ha' hb Ψa' Ψb)) as Hkeep.
    { intros p Hp Hpn. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done; apply dom_cU_iff; try done; [|right; by exists b].
      assert (ha' a = ha a) as Ea by (apply Hag; apply elem_of_union_r; by apply chans_mproj).
      destruct (send_keep κ N _ _ _ _ _ _ a Ho Ha) as [Ha'|Haw].
      - left. by exists a.
      - exfalso. apply Hpn. rewrite <-Ea, (ech_gch ha' a Hha'). apply Hsent, elem_of_fchans. eauto. }
    split_and!; [done|by apply Hkeep|apply Hkeep; [done|by rewrite ech_edual]].
Qed.

(** ** A receive of side a from the outside *)

Lemma kc_recv_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψs Ψs' Ψ Ψ' W W' K Ka qa qb q qa' q'' i oa wa :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → mle Ψs Ψ →
  cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2) → dcomm ha' →
  istep qa (EvOffer i (SRecv oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  recvx (chans_of (mproj Ψa)) ha ha' (EvOffer i (SRecv oa wa)) →
  istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
  ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka →
  ooffer κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2).
Proof.
  intros Hc Hcs Hle Hc' Hha' Hst Hag Hrx Hst' Hoa Ho Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' _].
  pose proof Hc as [_ _ Hd Hi _ _ _ _ _].
  pose proof Hcs as (Hha & _ & _ & _ & _ & _ & HCa & HCb & _).
  assert (qa'.1 = qa.1) as Eqa.
  { destruct qa as [C M]. destruct (offer_inv _ _ _ _ _ Hst) as (? & ? & _ & _ & _ & ->). simpl. tss. }
  assert (q''.1 = q.1) as Eq.
  { destruct q as [C M]. destruct (offer_inv _ _ _ _ _ Hst') as (? & ? & _ & _ & _ & ->). simpl. tss. }
  destruct (recv_facts κ N _ _ _ _ _ _ _ _ Hoa) as (Ra1 & Ra2 & Ra3 & Ra4 & _ & _ & _).
  destruct (recv_facts κ N _ _ _ _ _ _ _ _ Ho) as (_ & _ & _ & _ & _ & Rc6 & Rc7).
  pose proof (recv_fresh κ N q.1 _ ha' wa Ψ W Ψ' W' K Ho) as Hfr.
  pose proof (recv_R2 N ha hb ha' Ψa Ψb Ψs qa qb q i oa wa Hc Hcs Hrx Hag Hfr) as HR2.
  destruct (Hrx i oa wa eq_refl) as [HR1 _].
  assert (∀ a, a ∈ dom Ψa → ha' a = ha a) as HaX by (intros a Ha; apply Hag; apply elem_of_union_r; by apply chans_mproj).
  assert (∀ u, ech u ∈ Ka → ech (ha' u) ∈ cimg ha' (qa'.1 ∪ Ka, qa'.2)) as HKa.
  { intros u Hu. rewrite (ech_gch ha' u Hha'). apply elem_of_map_2. simpl. tss. }
  apply kc_intro. intros c Hcq. simpl in Hcq. rewrite Eq in Hcq. apply elem_of_union in Hcq as [Hq|HK].
  - destruct (kc_elim _ _ _ _ _ _ _ c Hk Hq) as [Hca|[Hcb|(o & -> & H1 & H2)]]; [|by right; left|].
    + left. apply elem_of_map in Hca as (c0 & -> & Hc0). apply elem_of_map. exists c0. split; [|simpl; rewrite Eqa; tss].
      symmetry. apply (gch_ag _ _ (live qa ∪ chans_of (mproj Ψa))); [done|apply elem_of_union_l, live_l, Hc0].
    + assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → p ∈ dom (cU ha' hb Ψa' Ψb) ∨ ech p ∈ cimg ha' (qa'.1 ∪ Ka, qa'.2)) as Hkeep.
      { intros p Hp. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done.
        - destruct (Ra1 a Ha) as [Ha'|HaK].
          + left. apply dom_cU_iff; try done. left. exists a. by rewrite HaX.
          + right. rewrite <-HaX by done. by apply HKa.
        - left. apply dom_cU_iff; try done. right. by exists b. }
      destruct (Hkeep o H1) as [K1|K1]; [|by left].
      destruct (Hkeep (edual o) H2) as [K2|K2]; [|left; by rewrite ech_edual in K2].
      right; right. by exists o.
  - destruct (Rc6 c HK) as (uc & Huc & -> & Hduc). rewrite fends_emap in Huc. apply elem_of_map in Huc as (u & -> & Hu).
    destruct Hduc as [Hdu|Hdu].
    + rewrite <-(mle_dom _ _ Hle), Hi in Hdu. apply ifilt_dom in Hdu as [Hdu _].
      apply dom_cU_iff in Hdu as [(a & Ea & Ha)|(b & Eb & Hb)]; try done.
      * left. assert (u = edual a) as -> by (apply HR2; [done|done|by rewrite (HaX a Ha), <-Ea, edual_edual]).
        apply HKa. apply Ra3; [done|by rewrite edual_edual].
      * destruct (Ra2 u Hu) as [Hu'|HuK]; [|left; by apply HKa].
        right; right. exists (ha' u). split; [done|]. split.
        -- apply dom_cU_iff; try done. left. by exists u.
        -- apply dom_cU_iff; try done. right. by exists b.
    + rewrite fends_emap in Hdu. apply elem_of_map in Hdu as (u' & Eu' & Hu').
      assert (ech u' = ech u) as Ec.
      { apply HR1; [apply elem_of_fchans; eauto|apply elem_of_fchans; eauto|]. by rewrite <-!(ech_gch ha' _ Hha'), <-Eu', ech_edual. }
      destruct (ech_eq u u' (eq_sym Ec)) as [E1|E1]; subst u'.
      * exfalso. apply (edual_ne (ha' u)). done.
      * left. apply HKa. by apply Ra4.
Qed.

(** ** Steps that only drop ends of removed channels: selects, closes *)

Lemma kc_shrink N ha hb ha' hb' Ψa Ψb Ψa' Ψb' Ψs Ψs' qa qb q qa' qb' q' (R : gset chan) :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb' Ψa' Ψb' Ψs' qa' qb' q' →
  q'.1 ⊆ q.1 ∖ R → qa'.1 = qa.1 → qb'.1 = qb.1 →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ qb.1 ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  (∀ a, a ∈ dom Ψa → a ∈ dom Ψa' ∨ ech (ha a) ∈ R) → (∀ b, b ∈ dom Ψb → b ∈ dom Ψb' ∨ ech (hb b) ∈ R) →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb' Ψa' Ψb' qa' qb' q'.
Proof.
  intros Hc Hc' Hq Ea Eb Hag Hagb Hda Hdb Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' Hkb'].
  assert (cimg ha' qa' = cimg ha qa) as EA.
  { assert (cimg ha' qa' = cimg ha' qa) as -> by (unfold cimg; by rewrite Ea).
    apply cimg_ag'. intros c Hc0. apply (gch_ag _ _ (qa.1 ∪ chans_of (mproj Ψa))); [done|tss]. }
  assert (cimg hb' qb' = cimg hb qb) as EB.
  { assert (cimg hb' qb' = cimg hb' qb) as -> by (unfold cimg; by rewrite Eb).
    apply cimg_ag'. intros c Hc0. apply (gch_ag _ _ (qb.1 ∪ chans_of (mproj Ψb))); [done|tss]. }
  apply kc_intro. intros c Hcq. rewrite EA, EB. apply Hq in Hcq. apply elem_of_difference in Hcq as [Hcq HR].
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hcq) as [Hca|[Hcb|(o & -> & H1 & H2)]]; [by left|by right; left|right; right].
  assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → ech p ∉ R → p ∈ dom (cU ha' hb' Ψa' Ψb')) as Hkeep.
  { intros p Hp Hpn. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done; apply dom_cU_iff; try done.
    - destruct (Hda a Ha) as [Ha'|HR']; [|done]. left. exists a. split; [|done].
      symmetry. apply Hag. apply elem_of_union_r. by apply chans_mproj.
    - destruct (Hdb b Hb) as [Hb'|HR']; [|done]. right. exists b. split; [|done].
      symmetry. apply Hagb. apply elem_of_union_r. by apply chans_mproj. }
  exists o. split_and!; [done|by apply Hkeep|apply Hkeep; [done|by rewrite ech_edual]].
Qed.

(** ** A message across the cut *)

Lemma kc_cross_msg κ N ha hb ha' hb' Ψa Ψb Ψa' Ψb' Ψs Ψs' W Kb qa qb q qa' qb' q' i j oa ob wa wb :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  cutinv N ha' hb' Ψa' Ψb' Ψs' qa' (qb'.1 ∪ Kb, qb'.2) q' → dcomm ha' → dcomm hb' →
  istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  emap hb' wb = emap ha' wa → cinj hb' (fchans wb) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
  ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb →
  istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb' Ψa' Ψb' qa' (qb'.1 ∪ Kb, qb'.2) q'.
Proof.
  intros Hc Hcs Hc' Hha' Hhb' Hsta Hstb Haga Hagb Ew Hinj Ho Hob Hst Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' Hkb'].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & _ & _ & _).
  assert (q'.1 = q.1) as Eq1 by (destruct q as [C M]; inversion Hst; subst; done).
  assert (qa'.1 = qa.1 ∖ fchans wa) as Eqa.
  { destruct qa as [C M]. by destruct (offer_inv _ _ _ _ _ Hsta) as (? & ? & _ & _ & _ & ->). }
  assert (qb'.1 = qb.1) as Eqb.
  { destruct qb as [C M]. destruct (offer_inv _ _ _ _ _ Hstb) as (? & ? & _ & _ & _ & ->). simpl. tss. }
  destruct (recv_facts κ N _ _ _ _ _ _ _ _ Hob) as (Rb1 & Rb2 & Rb3 & Rb4 & _ & _ & _).
  assert (∀ y, y ∈ fends wa → ha' y = ha y) as Hwa.
  { intros y Hy. apply Haga. apply elem_of_union_l. apply (offer_send_live _ _ _ _ _ Hsta). apply elem_of_fchans. eauto. }
  assert (∀ y, y ∈ fends wa → ∃ u, u ∈ fends wb ∧ hb' u = ha y) as Hpost.
  { intros y Hy. assert (ha' y ∈ fends (emap hb' wb)) as H by (rewrite Ew, fends_emap; by apply elem_of_map_2).
    rewrite fends_emap in H. apply elem_of_map in H as (u & Eu & Hu). exists u. split; [done|]. by rewrite <-Hwa. }
  assert (∀ u, ech u ∈ Kb → ech (hb' u) ∈ cimg hb' (qb'.1 ∪ Kb, qb'.2)) as HKb.
  { intros u Hu. rewrite (ech_gch hb' u Hhb'). apply elem_of_map_2. simpl. tss. }
  assert (∀ u, u ∈ fends wb → hb' u ∈ dom (cU ha' hb' Ψa' Ψb') ∨ ech (hb' u) ∈ cimg hb' (qb'.1 ∪ Kb, qb'.2)) as Hrecv.
  { intros u Hu. destruct (Rb2 u Hu) as [Hu'|HuK]; [left|right; by apply HKb].
    apply dom_cU_iff; try done. right. by exists u. }
  apply kc_intro. intros c Hcq. rewrite Eq1 in Hcq.
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hcq) as [Hca|[Hcb|(o & -> & H1 & H2)]].
  - apply elem_of_map in Hca as (c0 & -> & Hc0).
    destruct (decide (c0 ∈ fchans wa)) as [Hw|Hw].
    + apply elem_of_fchans in Hw as (y & Hy & <-). destruct (Hpost y Hy) as (u & Hu & Eu).
      rewrite <-(ech_gch ha y Hha), <-Eu.
      destruct (decide (edual y ∈ fends wa)) as [Hy'|Hy'].
      * destruct (Hpost (edual y) Hy') as (u' & Hu' & Eu'). rewrite Hha, <-Eu, <-Hhb' in Eu'.
        assert (ech u' = ech (edual u)) as Ec.
        { apply Hinj; [apply elem_of_fchans; eauto|rewrite ech_edual; apply elem_of_fchans; eauto|].
          by rewrite <-!(ech_gch hb' _ Hhb'), Eu'. }
        destruct (ech_eq (edual u) u' (eq_sym Ec)) as [E1|E1]; subst u'.
        -- right; left. apply HKb. by apply Rb4.
        -- rewrite edual_edual, Hhb' in Eu'. exfalso. apply (edual_ne (hb' u)). by rewrite <-Eu'.
      * pose proof (send_dual κ N _ _ _ _ _ _ y Ho Hy Hc0 Hy') as Hd'.
        destruct (Hrecv u Hu) as [Hu'|HuC]; [right; right|by right; left].
        exists (hb' u). split; [done|]. split; [done|]. apply dom_cU_iff; try done. left. exists (edual y). split; [|done].
        rewrite Eu, Haga; [by rewrite Hha|]. apply elem_of_union_l, live_l. by rewrite ech_edual.
    + left. apply elem_of_map. exists c0. split; [|rewrite Eqa; tss].
      symmetry. apply (gch_ag _ _ (live qa ∪ chans_of (mproj Ψa))); [done|apply elem_of_union_l, live_l, Hc0].
  - right; left. apply elem_of_map in Hcb as (c0 & -> & Hc0). apply elem_of_map. exists c0. split; [|simpl; rewrite Eqb; tss].
    symmetry. apply (gch_ag _ _ (live qb ∪ chans_of (mproj Ψb))); [done|apply elem_of_union_l, live_l, Hc0].
  - assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → p ∈ dom (cU ha' hb' Ψa' Ψb') ∨ ech p ∈ cimg hb' (qb'.1 ∪ Kb, qb'.2)) as Hkeep.
    { intros p Hp. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done.
      - destruct (send_keep κ N _ _ _ _ _ _ a Ho Ha) as [Ha'|Haw].
        + left. apply dom_cU_iff; try done. left. exists a. split; [|done]. symmetry. apply Haga. apply elem_of_union_r. by apply chans_mproj.
        + destruct (Hpost a Haw) as (u & Hu & Eu). rewrite <-Eu. by apply Hrecv.
      - assert (hb' b = hb b) as Eb by (apply Hagb; apply elem_of_union_r; by apply chans_mproj).
        destruct (Rb1 b Hb) as [Hb'|HbK].
        + left. apply dom_cU_iff; try done. right. by exists b.
        + right. rewrite <-Eb. by apply HKb. }
    destruct (Hkeep o H1) as [K1|K1]; [|by right; left].
    destruct (Hkeep (edual o) H2) as [K2|K2]; [|right; left; by rewrite ech_edual in K2].
    right; right. by exists o.
Qed.

(** ** A message on a fused pair *)

Lemma kc_two_msg κ N ha hb g ha' Ψa Ψb Ψm Ψa' Ψs Ψs' W Ka qa qb q qm qa' q' i j oa ob wa wb :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb q' → dcomm g → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
  emap ha' wb = emap g wa →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  (∀ u, ech u ∈ fchans wa → ha' u = g u) →
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
     ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
  ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka →
  istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb q'.
Proof.
  intros Hc Hcs Hc' Hg Hha' Hst1 Hst2 Ew Hag1 Hag2 Hagw HB Ho Hom Hst Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' _].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & _ & _ & _).
  assert (q'.1 = q.1) as Eq1 by (destruct q as [C M]; inversion Hst; subst; done).
  assert (qm.1 = qa.1 ∖ fchans wa) as Eqm.
  { destruct qa as [C M]. by destruct (offer_inv _ _ _ _ _ Hst1) as (? & ? & _ & _ & _ & ->). }
  assert (qa'.1 = qm.1) as Eqa.
  { destruct qm as [C M]. destruct (offer_inv _ _ _ _ _ Hst2) as (? & ? & _ & _ & _ & ->). simpl. tss. }
  destruct (recv_facts κ N _ _ _ _ _ _ _ _ Hom) as (Ra1 & Ra2 & Ra3 & Ra4 & _ & _ & _).
  assert (∀ y, y ∈ fends wa → ech y ∈ live qa) as Hlv.
  { intros y Hy. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. eauto. }
  assert (∀ y, y ∈ fends wa → ha' y = ha y) as Hwa.
  { intros y Hy. rewrite Hagw by (apply elem_of_fchans; eauto). apply Hag1. apply elem_of_union_l. by apply Hlv. }
  assert (∀ y, y ∈ fends wa → ∃ u, u ∈ fends wb ∧ ha' u = ha y) as Hpost.
  { intros y Hy. assert (g y ∈ fends (emap ha' wb)) as H by (rewrite Ew, fends_emap; by apply elem_of_map_2).
    rewrite fends_emap in H. apply elem_of_map in H as (u & Eu & Hu). exists u. split; [done|].
    rewrite <-Eu. apply Hag1. apply elem_of_union_l. by apply Hlv. }
  assert (∀ a, ech a ∈ chans_of (mproj Ψa) → ha' a = ha a) as HXa.
  { intros a Ha. rewrite Hag2 by (by apply elem_of_union_r). apply Hag1. by apply elem_of_union_r. }
  assert (∀ u, ech u ∈ Ka → ech (ha' u) ∈ cimg ha' (qa'.1 ∪ Ka, qa'.2)) as HKa.
  { intros u Hu. rewrite (ech_gch ha' u Hha'). apply elem_of_map_2. simpl. tss. }
  apply kc_intro. intros c Hcq. rewrite Eq1 in Hcq.
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hcq) as [Hca|[Hcb|(o & -> & H1 & H2)]].
  - apply elem_of_map in Hca as (c0 & -> & Hc0). left.
    destruct (decide (c0 ∈ fchans wa)) as [Hw|Hw].
    + apply elem_of_fchans in Hw as (y & Hy & <-). destruct (Hpost y Hy) as (u & Hu & Eu).
      rewrite <-(ech_gch ha y Hha), <-Eu. apply HKa.
      assert (ech (ha' u) ∈ cimg ha qa) as Hci by (rewrite Eu, (ech_gch ha y Hha); by apply elem_of_map_2).
      destruct (decide (edual y ∈ fends wa)) as [Hy'|Hy'].
      * destruct (Hpost (edual y) Hy') as (u' & Hu' & Eu'). rewrite Hha, <-Eu, <-Hha' in Eu'.
        assert (u' = edual u) as -> by (apply (HB u' u Hu' (or_introl Hu) Hci); by rewrite Eu', Hha').
        by apply Ra4.
      * pose proof (send_dual κ N _ _ _ _ _ _ y Ho Hy Hc0 Hy') as Hd'.
        assert (u = y) as ->.
        { rewrite <-(edual_edual y). apply (HB u (edual y) Hu).
          - right. apply elem_of_union_l. by rewrite ech_edual.
          - rewrite (Hagw (edual y)) by (rewrite ech_edual; apply elem_of_fchans; eauto). rewrite (Hag1 (edual y)) by (apply elem_of_union_l; rewrite ech_edual; by apply Hlv).
            rewrite (ech_gch ha _ Hha), ech_edual. by apply elem_of_map_2.
          - rewrite (Hagw (edual y)) by (rewrite ech_edual; apply elem_of_fchans; eauto). rewrite (Hag1 (edual y)) by (apply elem_of_union_l; rewrite ech_edual; by apply Hlv).
            by rewrite Hha, edual_edual. }
        apply Ra3; [done|done].
    + apply elem_of_map. exists c0. split; [|simpl; rewrite Eqa, Eqm; tss].
      unfold gch. rewrite Hag2, Hag1; [done| |].
      * apply elem_of_union_l, live_l. done.
      * apply elem_of_union_l, live_l. rewrite Eqm. simpl. tss.
  - right; left. done.
  - assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → p ∈ dom (cU ha' hb Ψa' Ψb) ∨ ech p ∈ cimg ha' (qa'.1 ∪ Ka, qa'.2)) as Hkeep.
    { intros p Hp. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done.
      - assert (ha' a = ha a) as Ea by (apply HXa; by apply chans_mproj).
        destruct (send_keep κ N _ _ _ _ _ _ a Ho Ha) as [Ham|Haw].
        + destruct (Ra1 a Ham) as [Ha'|HaK].
          * left. apply dom_cU_iff; try done. left. by exists a.
          * right. rewrite <-Ea. by apply HKa.
        + destruct (Hpost a Haw) as (u & Hu & Eu). rewrite <-Eu.
          destruct (Ra2 u Hu) as [Hu'|HuK]; [left|right; by apply HKa].
          apply dom_cU_iff; try done. left. by exists u.
      - left. apply dom_cU_iff; try done. right. by exists b. }
    destruct (Hkeep o H1) as [K1|K1]; [|by left].
    destruct (Hkeep (edual o) H2) as [K2|K2]; [|left; by rewrite ech_edual in K2].
    right; right. by exists o.
Qed.

(** ** A link of a cut end *)

Lemma ctau_dom N C ev (Ψ Ψ' : menv) : ctau (Some N) C ev Ψ Ψ' → dom Ψ' = dom Ψ.
Proof.
  intros [Ht _]. rewrite <-(dom_mproj Ψ'), <-(dom_mproj Ψ). apply compat.Conv.senv_eqv_dom.
  by apply (compat.Fusion.mtau_env_eqv N C ev).
Qed.

Lemma csub_at1 o1 o2 : csub o1 o2 o1 = edual o2.
Proof. unfold csub. rewrite decide_False; [by rewrite decide_True|]. apply not_eq_sym, edual_ne. Qed.

Lemma csub_at2 o1 o2 : csub o1 o2 (edual o1) = o2.
Proof. unfold csub. by rewrite decide_True. Qed.

(** The domain of U after a link renames every end by [csub]. *)
Lemma dU_csub ha hb g Ψa Ψb Ψa' o1 o2 p :
  kinj ha Ψa → kinj hb Ψb → kinj (csub o1 o2 ∘ g) Ψa' → kinj (csub o1 o2 ∘ hb) Ψb →
  (∀ a, a ∈ dom Ψa → g a = ha a) →
  p ∈ dom (cU ha hb Ψa Ψb) →
  (∀ a, p = ha a → a ∈ dom Ψa → a ∈ dom Ψa') →
  csub o1 o2 p ∈ dom (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb).
Proof.
  intros Hka Hkb Hka' Hkb' Hg Hp Hkeep. apply dom_cU_iff in Hp as [(a & -> & Ha)|(b & -> & Hb)]; try done;
    apply dom_cU_iff; try done.
  - left. exists a. split; [simpl; by rewrite Hg|by apply Hkeep].
  - right. by exists b.
Qed.

Lemma kc_linkx_pick N ha hb g Ψa Ψa' Ψb Ψs Ψs' qa qb q qa' q' i o1 o2 ea :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  cutinv N (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb Ψs' qa' qb q' → dcomm g →
  istep qa ea qa' → (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → g o = ha o) →
  ech o1 ∉ cimg ha qa → ech o1 ∉ cimg hb qb →
  evmap g ea = EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1) →
  ctau (Some N) qa.1 ea Ψa Ψa' →
  istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb qa' qb q'.
Proof.
  intros Hc Hcs Hc' Hg Hst Hag Ho1a Ho1b Hev Hct Hst' Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' Hkb'].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & _ & _ & _).
  destruct (evmap_picklink g qa ea qa' i o2 o1 Hev Hst) as (c0 & o0 & -> & Ec0 & Eo0 & Hc0).
  assert (qa'.1 = qa.1 ∖ {[ech c0]}) as Eqa by (destruct qa as [C M]; inversion Hst; subst; done).
  assert (q'.1 = q.1 ∖ {[ech o1]} ∧ ech o1 ∈ q.1) as [Eq Ho1q] by (destruct q as [C M]; inversion Hst'; subst; done).
  pose proof (ctau_dom _ _ _ _ _ Hct) as Ed.
  destruct Hct as [_ Hmh].
  assert (∀ a, a ∈ dom Ψa → g a = ha a) as HgX by (intros a Ha; apply Hag; apply elem_of_union_r; by apply chans_mproj).
  assert (∀ c, c ∈ qa.1 → gch g c = gch ha c) as Hgq.
  { intros c Hc1. apply (gch_ag _ _ (qa.1 ∪ chans_of (mproj Ψa))); [done|tss]. }
  assert (o0 ∈ dom Ψa) as Ho0.
  { destruct (Hmh i c0 o0 eq_refl Hc0) as [H|H]; [done|]. exfalso. apply Ho1a.
    rewrite <-Eo0, (ech_gch g o0 Hg), Hgq by done. by apply elem_of_map_2. }
  assert (o1 ∈ dom (cU ha hb Ψa Ψb) ∧ edual o1 ∈ dom (cU ha hb Ψa Ψb)) as [Hu1 Hu1'].
  { destruct (kc_elim _ _ _ _ _ _ _ _ Hk Ho1q) as [H|[H|(p & Ep & Hp & Hp')]]; [done|done|].
    destruct (ech_eq o1 p Ep) as [<-| ->]; [done|]. rewrite edual_edual in Hp'. done. }
  assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → csub o1 o2 p ∈ dom (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb)) as Hmove.
  { intros p Hp. apply (dU_csub ha hb g Ψa Ψb Ψa' o1 o2 p); try done. intros a _ Ha. by rewrite Ed. }
  assert (∀ c, c ≠ ech o1 → gch (csub o1 o2) c = c) as Hfix.
  { intros c Hne. rewrite gch_csub. by rewrite decide_False. }
  apply kc_intro. intros c Hcq. rewrite Eq in Hcq. apply elem_of_difference in Hcq as [Hq Hne].
  assert (c ≠ ech o1) as Hne' by (intros ->; apply Hne; tss).
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hq) as [Hca|[Hcb|(o & -> & H1 & H2)]].
  - apply elem_of_map in Hca as (c1 & -> & Hc1). destruct (decide (c1 = ech c0)) as [->|Hn1].
    + right; right. exists o2.
      assert (gch ha (ech c0) = ech o2) as Ec2 by (rewrite <-Ec0, <-Hgq, <-(ech_gch g c0 Hg) by done; done).
      split; [done|]. split.
      * pose proof (Hmove (edual o1) Hu1') as Hx. by rewrite csub_at2 in Hx.
      * pose proof (Hmove o1 Hu1) as Hx. by rewrite csub_at1 in Hx.
    + left. apply elem_of_map. exists c1. split; [|rewrite Eqa; tss].
      rewrite <-(gch_compose _ _ _ (csub_dcomm_all o1 o2)), Hgq, Hfix by done. done.
  - right; left. apply elem_of_map in Hcb as (c1 & -> & Hc1). apply elem_of_map. exists c1. split; [|done].
    rewrite <-(gch_compose _ _ _ (csub_dcomm_all o1 o2)), Hfix by done. done.
  - right; right. exists o. split; [done|]. split.
    + rewrite <-(csub_ne o1 o2 o) by done. by apply Hmove.
    + rewrite <-(csub_ne o1 o2 (edual o)) by (by rewrite ech_edual). by apply Hmove.
Qed.

Lemma kc_linkx_offer N ha hb g Ψa Ψb Ψs Ψs' qa qb q qa' q' i o1 o2 oa1 oa2 :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  cutinv N (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) (delete oa1 (delete oa2 Ψa)) Ψb Ψs' qa' qb q' → dcomm g →
  istep qa (EvOffer i (SLink ({[oa1]} ∪ {[oa2]}))) qa' →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → g o = ha o) →
  g oa1 = o1 → g oa2 = o2 → oa1 ∈ dom Ψa → oa2 ∈ dom Ψa →
  ech o1 ∉ cimg ha qa → ech o1 ∉ cimg hb qb →
  istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) (delete oa1 (delete oa2 Ψa)) Ψb qa' qb q'.
Proof.
  intros Hc Hcs Hc' Hg Hst Hag E1 E2 H1a H2a Ho1a Ho1b Hst' Hk.
  destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc) as [Hka Hkb]. destruct (cutinv_kinj _ _ _ _ _ _ _ _ _ Hc') as [Hka' Hkb'].
  pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & _ & _ & _).
  assert (qa'.1 = qa.1) as Eqa.
  { destruct qa as [C M]. destruct (offer_inv _ _ _ _ _ Hst) as (? & ? & _ & _ & _ & ->). simpl. tss. }
  assert (q'.1 = q.1 ∖ {[ech o1]} ∧ ech o1 ∈ q.1) as [Eq Ho1q] by (destruct q as [C M]; inversion Hst'; subst; done).
  assert (∀ a, a ∈ dom Ψa → g a = ha a) as HgX by (intros a Ha; apply Hag; apply elem_of_union_r; by apply chans_mproj).
  assert (ha oa1 = o1 ∧ ha oa2 = o2) as [F1 F2] by (rewrite <-!HgX by done; done).
  assert (∀ c, c ∈ qa.1 → gch g c = gch ha c) as Hgq.
  { intros c Hc1. apply (gch_ag _ _ (qa.1 ∪ chans_of (mproj Ψa))); [done|tss]. }
  assert (edual o1 ∈ dom (cU ha hb Ψa Ψb)) as Hu1'.
  { destruct (kc_elim _ _ _ _ _ _ _ _ Hk Ho1q) as [H|[H|(p & Ep & Hp & Hp')]]; [done|done|].
    destruct (ech_eq o1 p Ep) as [<-| ->]; [done|]. rewrite edual_edual in Hp'. done. }
  set (Ψa' := delete oa1 (delete oa2 Ψa)).
  assert (∀ p, p ∈ dom (cU ha hb Ψa Ψb) → p ≠ o1 → p ≠ o2 →
    csub o1 o2 p ∈ dom (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb)) as Hmove.
  { intros p Hp N1 N2. apply (dU_csub ha hb g Ψa Ψb Ψa' o1 o2 p); try done.
    intros a -> Ha. unfold Ψa'. rewrite !dom_delete_L. apply elem_of_difference. split; [apply elem_of_difference; split; [done|]|].
    - intros ->%elem_of_singleton. by apply N2.
    - intros ->%elem_of_singleton. by apply N1. }
  assert (∀ c, c ≠ ech o1 → gch (csub o1 o2) c = c) as Hfix.
  { intros c Hne. rewrite gch_csub. by rewrite decide_False. }
  apply kc_intro. intros c Hcq. rewrite Eq in Hcq. apply elem_of_difference in Hcq as [Hq Hne].
  assert (c ≠ ech o1) as Hne' by (intros ->; apply Hne; tss).
  destruct (kc_elim _ _ _ _ _ _ _ c Hk Hq) as [Hca|[Hcb|(o & -> & H1 & H2)]].
  - left. apply elem_of_map in Hca as (c1 & -> & Hc1). apply elem_of_map. exists c1. split; [|by rewrite Eqa].
    rewrite <-(gch_compose _ _ _ (csub_dcomm_all o1 o2)), Hgq, Hfix by done. done.
  - right; left. apply elem_of_map in Hcb as (c1 & -> & Hc1). apply elem_of_map. exists c1. split; [|done].
    rewrite <-(gch_compose _ _ _ (csub_dcomm_all o1 o2)), Hfix by done. done.
  - right; right. exists o. split; [done|].
    assert (∀ p, ech p = ech o → p ∈ dom (cU ha hb Ψa Ψb) → p ∈ dom (cU (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb)) as Hp.
    { intros p Ep Hp. assert (p ≠ o1) as N1 by (intros ->; by apply Hne').
      assert (csub o1 o2 p = p) as Ecs by (apply csub_ne; by rewrite Ep).
      destruct (decide (p = o2)) as [->|N2]; [|rewrite <-Ecs; by apply Hmove].
      assert (edual o1 ≠ o2) as N3 by (intros E; apply Hne'; rewrite <-Ep, <-E; by rewrite ech_edual).
      pose proof (Hmove (edual o1) Hu1' (edual_ne o1) N3) as Hx. by rewrite csub_at2 in Hx. }
    split; [by apply Hp|apply Hp; [by rewrite ech_edual|done]].
Qed.

(** ** The start *)

Lemma kinj_id {Y : Type} (m : gmap cend Y) : kinj id m.
Proof. intros o1 o2 v1 v2 _ _ E. done. Qed.

Lemma dom_mren_id (Ψ : menv) : dom (mren id Ψ) = dom Ψ.
Proof. rewrite (gren_dom id Ψ (kinj_id Ψ)). apply set_map_id_L. Qed.

Lemma kc_init N Ψ1 ΨC Ψ2 ΨD (C1 C2 : gset chan) (M1 M2 : gmap nat expr) :
  mconn (Some N) Ψ1 ΨC C1 Ψ2 ΨD C2 →
  kcover id id (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (C1, M1) (C2, M2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), M1 ∪ M2).
Proof.
  intros [Hc _]. destruct Hc as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _].
  intros c Hcq. simpl in Hcq. rewrite !cimg_id. simpl.
  apply elem_of_union in Hcq as [[H|H]%elem_of_union|H]; [tss|tss|].
  apply elem_of_union_r. apply chans_mproj_inv in H as (o & -> & Ho). apply fch_in.
  - rewrite cU_dom, !dom_mren_id, dom_union_L. tss.
  - rewrite cU_dom, !dom_mren_id, !dom_union_L. apply elem_of_union_r, elem_of_union_r.
    rewrite <-dom_mproj. apply Hcd. rewrite edual_edual, dom_mproj. done.
Qed.

(** ** The run invariant with the composite's restricted channels covered *)

Definition jinvk (N : fuel) (Ψ : menv) (ha hb : cend → cend) (Ψa Ψb : menv) (qa qb q : config) : Prop :=
  jinv N Ψ ha hb Ψa Ψb qa qb q ∧ kcover ha hb Ψa Ψb qa qb q.

Lemma kcover_sym ha hb Ψa Ψb qa qb q : mren ha Ψa ##ₘ mren hb Ψb →
  kcover ha hb Ψa Ψb qa qb q → kcover hb ha Ψb Ψa qb qa q.
Proof. intros Hd H c Hc. apply H in Hc. rewrite (cU_sym _ _ _ _ Hd) in Hc. tss. Qed.

Lemma jinvk_sym N Ψ ha hb Ψa Ψb qa qb q : jinvk N Ψ ha hb Ψa Ψb qa qb q → jinvk N Ψ hb ha Ψb Ψa qb qa q.
Proof.
  intros [HJ Hk]. split; [by apply jinv_sym|]. destruct HJ as (Ψs & Hc & _ & _).
  apply kcover_sym; [|done]. by destruct Hc.
Qed.

(** At the start of the run. *)
Lemma jinvk_init N Ψ1 ΨC Ψ2 ΨD (C1 C2 : gset chan) (M1 M2 : gmap nat expr) :
  mconn (Some N) Ψ1 ΨC C1 Ψ2 ΨD C2 → mcap N (Ψ1 ∪ Ψ2) → M1 ##ₘ M2 → C1 ## C2 →
  jinvk N (Ψ1 ∪ Ψ2) id id (Ψ1 ∪ ΨC) (Ψ2 ∪ ΨD) (C1, M1) (C2, M2) (C1 ∪ C2 ∪ chans_of (mproj ΨC), M1 ∪ M2).
Proof.
  intros Hm Hcap Hd H12. split; [|by apply (kc_init N)].
  exists (Ψ1 ∪ Ψ2). split_and!; [by apply cutinv_init|by apply csplit_init|apply mle_refl].
Qed.

(** ** Selects and closes, at the data of [cmove] *)

Lemma offer_C_eq q i σ q' : istep q (EvOffer i σ) q' → sentc σ = ∅ → q'.1 = q.1.
Proof. destruct q as [C M]. intros H Hs. destruct (offer_inv _ _ _ _ _ H) as (? & ? & _ & _ & _ & ->). simpl. rewrite Hs. tss. Qed.

Lemma sync_C q i j σ q' : istep q (EvSync i j σ) q' → q'.1 ⊆ q.1 ∖ (match σ with SClose o => {[ech o]} | _ => ∅ end).
Proof. destruct q as [C M]. inversion 1; subst; simpl; tss. Qed.

Lemma kc_cross_choice N ha hb ha' hb' Ψa Ψb Ψs Ψs' qa qb q qa' qb' q' i j oa ob b en en' :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb' (<[oa := en]> Ψa) (<[ob := en']> Ψb) Ψs' qa' qb' q' →
  istep qa (EvOffer i (SSel oa b)) qa' → istep qb (EvOffer j (SBra ob b)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  istep q (EvSync i j (SSel (ha' oa) b)) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb' (<[oa := en]> Ψa) (<[ob := en']> Ψb) qa' qb' q'.
Proof.
  intros Hc Hc' Hsa Hsb Haga Hagb Hst Hk. apply (kc_shrink N ha hb ha' hb' Ψa Ψb _ _ Ψs Ψs' qa qb q qa' qb' q' ∅ Hc Hc'); try done.
  - pose proof (sync_C _ _ _ _ _ Hst). tss.
  - by apply (offer_C_eq _ _ _ _ Hsa).
  - by apply (offer_C_eq _ _ _ _ Hsb).
  - intros o Ho. apply Haga. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
  - intros o Ho. apply Hagb. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
  - intros a Ha. left. rewrite dom_insert_L. tss.
  - intros b' Hb. left. rewrite dom_insert_L. tss.
Qed.

Lemma kc_cross_close N ha hb ha' hb' Ψa Ψb Ψs Ψs' qa qb q qa' qb' q' i j oa ob :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb' (delete oa Ψa) (delete ob Ψb) Ψs' qa' qb' q' →
  istep qa (EvOffer i (SClose oa)) qa' → istep qb (EvOffer j (SClose ob)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  hb' ob = edual (ha' oa) → oa ∈ dom Ψa → ob ∈ dom Ψb →
  istep q (EvSync i j (SClose (ha' oa))) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb' (delete oa Ψa) (delete ob Ψb) qa' qb' q'.
Proof.
  intros Hc Hc' Hsa Hsb Haga Hagb Eob Hoa Hob Hst Hk.
  assert (ha oa = ha' oa) as E1 by (symmetry; apply Haga; apply elem_of_union_r; by apply chans_mproj).
  assert (hb ob = hb' ob) as E2 by (symmetry; apply Hagb; apply elem_of_union_r; by apply chans_mproj).
  apply (kc_shrink N ha hb ha' hb' Ψa Ψb _ _ Ψs Ψs' qa qb q qa' qb' q' {[ech (ha' oa)]} Hc Hc'); try done.
  - apply (sync_C _ _ _ _ _ Hst).
  - by apply (offer_C_eq _ _ _ _ Hsa).
  - by apply (offer_C_eq _ _ _ _ Hsb).
  - intros o Ho. apply Haga. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
  - intros o Ho. apply Hagb. apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
  - intros a Ha. destruct (decide (a = oa)) as [->|Hne]; [right; rewrite E1; tss|left; rewrite dom_delete_L; tss].
  - intros b' Hb. destruct (decide (b' = ob)) as [->|Hne]; [right; rewrite E2, Eob, ech_edual; tss|left; rewrite dom_delete_L; tss].
Qed.

Lemma kc_two_choice N ha hb g ha' Ψa Ψb Ψs Ψs' qa qb q qm qa' q' i j oa ob b en en' :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb (<[ob := en']> (<[oa := en]> Ψa)) Ψb Ψs' qa' qb q' →
  istep qa (EvOffer i (SSel oa b)) qm → istep qm (EvOffer j (SBra ob b)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  istep q (EvSync i j (SSel (g oa) b)) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb (<[ob := en']> (<[oa := en]> Ψa)) Ψb qa' qb q'.
Proof.
  intros Hc Hc' Hs1 Hs2 Hag1 Hag2 Hst Hk.
  pose proof (offer_C_eq _ _ _ _ Hs1 eq_refl) as Em. pose proof (offer_C_eq _ _ _ _ Hs2 eq_refl) as Ea.
  apply (kc_shrink N ha hb ha' hb Ψa Ψb _ _ Ψs Ψs' qa qb q qa' qb q' ∅ Hc Hc'); try done.
  - pose proof (sync_C _ _ _ _ _ Hst). tss.
  - by rewrite Ea, Em.
  - intros o Ho. rewrite Hag2, Hag1; [done| |].
    + apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
    + apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l; by rewrite Em|tss].
  - intros a Ha. left. rewrite !dom_insert_L. tss.
  - intros b' Hb. by left.
Qed.

Lemma kc_two_close N ha hb g ha' Ψa Ψb Ψs Ψs' qa qb q qm qa' q' i j oa ob :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → cutinv N ha' hb (delete ob (delete oa Ψa)) Ψb Ψs' qa' qb q' →
  istep qa (EvOffer i (SClose oa)) qm → istep qm (EvOffer j (SClose ob)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  ha' ob = edual (g oa) → oa ∈ dom Ψa → ob ∈ dom Ψa →
  istep q (EvSync i j (SClose (g oa))) q' →
  kcover ha hb Ψa Ψb qa qb q → kcover ha' hb (delete ob (delete oa Ψa)) Ψb qa' qb q'.
Proof.
  intros Hc Hc' Hs1 Hs2 Hag1 Hag2 Eob Hoa Hob Hst Hk.
  pose proof (offer_C_eq _ _ _ _ Hs1 eq_refl) as Em. pose proof (offer_C_eq _ _ _ _ Hs2 eq_refl) as Ea.
  assert (∀ a, a ∈ dom Ψa → ha a = g a) as HX by (intros a Ha; symmetry; apply Hag1; apply elem_of_union_r; by apply chans_mproj).
  assert (∀ a, a ∈ dom Ψa → ha' a = g a) as HX' by (intros a Ha; apply Hag2; apply elem_of_union_r; by apply chans_mproj).
  apply (kc_shrink N ha hb ha' hb Ψa Ψb _ _ Ψs Ψs' qa qb q qa' qb q' {[ech (g oa)]} Hc Hc'); try done.
  - apply (sync_C _ _ _ _ _ Hst).
  - by rewrite Ea, Em.
  - intros o Ho. rewrite Hag2, Hag1; [done| |].
    + apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l, Ho|tss].
    + apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union_l, live_l; by rewrite Em|tss].
  - intros a Ha. destruct (decide (a = oa)) as [->|N1]; [right; rewrite HX by done; tss|].
    destruct (decide (a = ob)) as [->|N2]; [right; rewrite HX, <-HX', Eob, ech_edual by done; tss|].
    left. rewrite !dom_delete_L. tss.
  - intros b' Hb. by left.
Qed.

(** ** An offer of the environment *)

Lemma ooffer_K0 κ N C σ Ψ W Ψ' W' K : ooffer κ N C σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SRecv o v) → K = ∅.
Proof.
  intros Ho Hnr. destruct σ as [o v|o v|o|o b|o b|os]; simpl in Ho;
    [by destruct Ho as (_ & -> & _)|exfalso; by apply (Hnr o v)|by destruct Ho as (_ & -> & _)..].
Qed.

Lemma ooffer_sends κ N C σ Ψ W Ψ' W' K : ooffer κ N C σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SRecv o v) → (∀ o v, σ ≠ SSend o v) →
  sends σ ⊆ dom Ψ ∧ (∀ a, a ∈ dom Ψ → a ∈ dom Ψ' ∨ a ∈ sends σ).
Proof.
  intros Ho Hnr Hns. destruct σ as [o v|o v|o|o b|o b|os]; simpl in Ho.
  - exfalso. by apply (Hns o v).
  - exfalso. by apply (Hnr o v).
  - destruct Ho as (_ & _ & S0 & x & fm & Hl & _ & ->). simpl. split.
    + apply singleton_subseteq_l. by eapply elem_of_dom_2.
    + intros a Ha. destruct (decide (a = o)) as [->|Hne]; [right; tss|left; rewrite dom_delete_L; tss].
  - destruct Ho as (_ & _ & S0 & x & fm & S1 & S2 & Hl & _ & ->). simpl. split.
    + apply singleton_subseteq_l. by eapply elem_of_dom_2.
    + intros a Ha. left. rewrite dom_insert_L. tss.
  - destruct Ho as (_ & _ & S0 & x & fm & S1 & S2 & Hl & _ & ->). simpl. split.
    + apply singleton_subseteq_l. by eapply elem_of_dom_2.
    + intros a Ha. left. rewrite dom_insert_L. tss.
  - destruct Ho as (_ & _ & o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & _ & H1 & H2 & ->). simpl. split.
    + apply union_subseteq. split; apply singleton_subseteq_l; by eapply elem_of_dom_2.
    + intros a Ha. destruct (decide (a = o1)) as [->|N1]; [right; tss|].
      destruct (decide (a = o2)) as [->|N2]; [right; tss|]. left. rewrite !dom_delete_L. tss.
Qed.

Lemma env_offer_ak κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' :
  dcomm hb' →
  jinvk N Ψ ha hb Ψa Ψb qa qb q → (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) →
  csplit ha' hb' qa' qb' q'' →
  cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' (EvOffer i σ) →
  istep q (EvOffer i σ) q'' → ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
  ∃ qa1 Ψa' σs, soffer κ N qa Ψa W i σs qa1 Ψa' W' ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb' = qb ∧
    jinvk N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2).
Proof.
  intros _ [HJ Hk] HPa Hcs' Hm Hst Ho Hns.
  pose proof HJ as (Ψs0 & Hc0 & Hcs0 & Hle0).
  destruct Hm as [ea Hsta Hev Ehb -> _ Hagl _ Hrx|? ? ? ? ? ? Hev|? ? ? ? ? Hev|? ? ? ? ? Hev]; try discriminate.
  destruct (evmap_offer_inv _ _ _ _ (eq_sym Hev)) as (σa & -> & ->).
  rewrite (Ehb ltac:(intros ? ? ? ? [=])) in Hcs' |- *.
  pose proof (Hagl ltac:(intros ? ? ? ? [=])) as Hag.
  assert (∀ o v, σa ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (ha' o) (emap ha' v))).
  pose proof (csplit_grow_q _ _ _ _ _ K Hcs') as Hcs''.
  pose proof (pm_offer_dom κ N W Ψa Ta qa i σa qa' HPa Hsta) as Hd.
  assert (dcomm ha') as Hha' by apply (proj1 Hcs').
  assert ({oa & {wa | σa = SRecv oa wa}} + (∀ o v, σa ≠ SRecv o v)) as [[oa [wa ->]]|Hnr'].
  { destruct σa as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
  - destruct (jinv_recv_out_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa HJ Hcs'' Hha' Hsta Hag)
      as (Ψa' & Ka & Hoa & HJ'); [simpl in Hd; set_solver|done|done|done|].
    exists (qa'.1 ∪ Ka, qa'.2), Ψa', (SRecv oa wa). split_and!; [by exists qa', Ka|done|done|done|].
    split; [exact HJ'|]. pose proof HJ' as (Ψs1 & Hc1 & _ & _).
    by apply (kc_recv_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψs0 Ψs1 Ψ Ψ' W W' K Ka qa qb q qa' q'' i oa wa Hc0 Hcs0 Hle0 Hc1 Hha' Hsta Hag Hrx Hst Hoa Ho).
  - destruct (jinv_offer_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i σa HJ Hcs'' Hha' Hsta Hna Hnr'
      Hag Hd Hst Ho) as (Ψa' & Hoa & HJ').
    exists qa', Ψa', σa. split_and!; [|done|done|done|].
    { exists qa', ∅. by rewrite cfg_union_empty. }
    split; [exact HJ'|]. pose proof HJ' as (Ψs1 & Hc1 & _ & _).
    assert (∀ o v, smap ha' σa ≠ SRecv o v) as Hnrc.
    { intros o v E. destruct σa as [o' v'|o' v'|o'|o' b|o' b|os]; simpl in E; try discriminate. exact (Hnr' o' v' eq_refl). }
    destruct (ooffer_sends κ N _ _ _ _ _ _ _ Ho Hnrc (smap_nosend ha' σa Hna)) as [Hsc _].
    destruct (ooffer_sends κ N _ _ _ _ _ _ _ Hoa Hnr' Hna) as [_ Hka].
    rewrite sends_smap in Hsc.
    apply (kc_offer_a N ha hb ha' Ψa Ψa' Ψb Ψs0 Ψs1 Ψ qa qb q qa' q'' K i σa Hc0 Hc1 Hle0 Hsta Hna
      (ooffer_K0 κ N _ _ _ _ _ _ _ Ho Hnrc)); try done.
    intros o Ho'. apply Hag. apply elem_of_union in Ho' as [Ho'|Ho']; [apply elem_of_union_l, live_l, Ho'|by apply elem_of_union_r].
Qed.

(** An offer of the composite to its environment other than a send, with
    the restricted channels covered. *)
Theorem jinvk_env_offer κ N Ta Tb Ψ Ψ' W W' K ha hb Ψa Ψb qa qb q i σ q'' :
  jinvk N Ψ ha hb Ψa Ψb qa qb q →
  (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
  istep q (EvOffer i σ) q'' → ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
  ∃ ha' hb' qa' qb' qa1 qb1 Ψa' Ψb' σs, csplit ha' hb' qa' qb' q'' ∧
    ((soffer κ N qa Ψa W i σs qa1 Ψa' W' ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb1 = qb ∧ Ψb' = Ψb ∧
       jinvk N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2)) ∨
     (soffer κ N qb Ψb W i σs qb1 Ψb' W' ∧ σ = smap hb' σs ∧ ha' = ha ∧ qa1 = qa ∧ Ψa' = Ψa ∧
       jinvk N Ψ' ha hb' Ψa Ψb' qa qb1 (q''.1 ∪ K, q''.2))).
Proof.
  intros HJ HPa HPb Hst Ho Hns.
  destruct (jinv_pre κ N Ta Tb W Ψ ha hb Ψa Ψb qa qb q (proj1 HJ) HPa HPb) as (HXa & HXb & HSa & HSb & HIa & HIb).
  destruct (csplit_step (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb qa qb q (EvOffer i σ) q''
    (jinv_csplit _ _ _ _ _ _ _ _ _ (proj1 HJ)) HXa HXb HSa HSb HIa HIb ltac:(simpl; apply disjoint_empty_l) Hst (evrecv_ooffer _ _ _ _ _ _ _ _ _ _ Ho))
    as (ha' & hb' & qa' & qb' & Hcs' & [Hm|Hm]).
  - destruct (env_offer_ak κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' (proj1 (proj2 Hcs')) HJ HPa Hcs' Hm Hst Ho Hns)
      as (qa1 & Ψa' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha', hb, qa', qb, qa1, qb, Ψa', Ψb, σs. split; [done|]. left. split_and!; done.
  - destruct (env_offer_ak κ N Tb Ψ Ψ' W W' K hb ha hb' ha' Ψb Ψa qb qa q qb' qa' i σ q'' (proj1 Hcs') (jinvk_sym _ _ _ _ _ _ _ _ _ HJ) HPb
      (csplit_sym _ _ _ _ _ Hcs') Hm Hst Ho Hns) as (qb1 & Ψb' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha, hb', qa, qb', qa, qb1, Ψa, Ψb', σs. split; [done|]. right. split_and!; [done..|].
    by apply jinvk_sym.
Qed.

(** ** P of the composite at a position of the run invariant *)

Lemma jinvk_pm κ N Ψ ha hb Ψa Ψb qa qb q W T :
  jinvk N Ψ ha hb Ψa Ψb qa qb q → tfree T → pfree (mproj Ψa) → pfree (mproj Ψb) →
  (∀ n, Pm κ (Some N) n W Ψa T (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb TUnit (erase qb)) →
  ∀ n, Pm κ (Some N) n W Ψ T (erase q).
Proof.
  intros [(Ψs & Hc & Hcs & Hle) Hk] HT Ha Hb HPa HPb n.
  apply (Pm_cle κ (Some N) n W Ψs Ψ T _ HT Hle).
  by apply (cut_pm κ N ha hb Ψa Ψb Ψs qa qb q Hc Hcs Hk n W T).
Qed.

(** ** F2: an offer of the environment at its payload environment *)

(** At a receive, the side's arriving entries are the composite's, renamed. *)
Definition xflow (h : cend → cend) (Xs X : menv) (σs : slabel) : Prop :=
  ∀ o w, σs = SRecv o w → (∀ u en, Xs !! u = Some en → X !! h u = Some en) ∧
    (∀ o' en, X !! o' = Some en → ∃ u, h u = o' ∧ Xs !! u = Some en).

Lemma env_offer_ak_x κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' X :
  dcomm hb' →
  jinvk N Ψ ha hb Ψa Ψb qa qb q → (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) →
  csplit ha' hb' qa' qb' q'' →
  cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' (EvOffer i σ) →
  istep q (EvOffer i σ) q'' → ooffer_x κ N q.1 σ Ψ W Ψ' W' K X → (∀ o v, σ ≠ SSend o v) →
  ∃ qa1 Ψa' σs Xs, soffer_x κ N qa Ψa W i σs qa1 Ψa' W' Xs ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb' = qb ∧
    jinvk N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2) ∧ xflow ha' Xs X σs ∧
    (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o).
Proof.
  intros _ [HJ Hk] HPa Hcs' Hm Hst HoX Hns.
  pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
  pose proof HJ as (Ψs0 & Hc0 & Hcs0 & Hle0).
  destruct Hm as [ea Hsta Hev Ehb -> Hag0 Hagl _ Hrx|? ? ? ? ? ? Hev|? ? ? ? ? Hev|? ? ? ? ? Hev]; try discriminate.
  destruct (evmap_offer_inv _ _ _ _ (eq_sym Hev)) as (σa & -> & ->).
  rewrite (Ehb ltac:(intros ? ? ? ? [=])) in Hcs' |- *.
  pose proof (Hagl ltac:(intros ? ? ? ? [=])) as Hag.
  assert (∀ o v, σa ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (ha' o) (emap ha' v))).
  pose proof (csplit_grow_q _ _ _ _ _ K Hcs') as Hcs''.
  pose proof (pm_offer_dom κ N W Ψa Ta qa i σa qa' HPa Hsta) as Hd.
  assert (dcomm ha') as Hha' by apply (proj1 Hcs').
  assert ({oa & {wa | σa = SRecv oa wa}} + (∀ o v, σa ≠ SRecv o v)) as [[oa [wa ->]]|Hnr'].
  { destruct σa as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
  - destruct (jinv_recv_out_a_x κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa X HJ Hcs'' Hha' Hsta Hag)
      as (Ψa' & Ka & Xa & HoaX & HJ' & Hf1 & Hf2); [simpl in Hd; set_solver|done|done|done|].
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoaX) as Hoa.
    exists (qa'.1 ∪ Ka, qa'.2), Ψa', (SRecv oa wa), Xa. split_and!; [by exists qa', Ka|done|done|done| | |done].
    + split; [exact HJ'|]. pose proof HJ' as (Ψs1 & Hc1 & _ & _).
      by apply (kc_recv_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψs0 Ψs1 Ψ Ψ' W W' K Ka qa qb q qa' q'' i oa wa Hc0 Hcs0 Hle0 Hc1 Hha' Hsta Hag Hrx Hst Hoa Ho).
    + intros o w [= <- <-]. done.
  - destruct (jinv_offer_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i σa HJ Hcs'' Hha' Hsta Hna Hnr'
      Hag Hd Hst Ho) as (Ψa' & Hoa & HJ').
    exists qa', Ψa', σa, ∅. split_and!; [|done|done|done| | |done].
    { exists qa', ∅. rewrite cfg_union_empty. split_and!; [done|done|]. by apply ooffer_x_other. }
    + split; [exact HJ'|]. pose proof HJ' as (Ψs1 & Hc1 & _ & _).
      assert (∀ o v, smap ha' σa ≠ SRecv o v) as Hnrc.
      { intros o v E. destruct σa as [o' v'|o' v'|o'|o' b|o' b|os]; simpl in E; try discriminate. exact (Hnr' o' v' eq_refl). }
      destruct (ooffer_sends κ N _ _ _ _ _ _ _ Ho Hnrc (smap_nosend ha' σa Hna)) as [Hsc _].
      destruct (ooffer_sends κ N _ _ _ _ _ _ _ Hoa Hnr' Hna) as [_ Hka].
      rewrite sends_smap in Hsc.
      apply (kc_offer_a N ha hb ha' Ψa Ψa' Ψb Ψs0 Ψs1 Ψ qa qb q qa' q'' K i σa Hc0 Hc1 Hle0 Hsta Hna
        (ooffer_K0 κ N _ _ _ _ _ _ _ Ho Hnrc)); try done.
    + intros o w ->. by destruct (Hnr' o w).
Qed.

Theorem jinvk_env_offer_x κ N Ta Tb Ψ Ψ' W W' K ha hb Ψa Ψb qa qb q i σ q'' X :
  jinvk N Ψ ha hb Ψa Ψb qa qb q →
  (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
  istep q (EvOffer i σ) q'' → ooffer_x κ N q.1 σ Ψ W Ψ' W' K X → (∀ o v, σ ≠ SSend o v) →
  ∃ ha' hb' qa' qb' qa1 qb1 Ψa' Ψb' σs Xs, csplit ha' hb' qa' qb' q'' ∧
    ((soffer_x κ N qa Ψa W i σs qa1 Ψa' W' Xs ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb1 = qb ∧ Ψb' = Ψb ∧
       jinvk N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2) ∧ xflow ha' Xs X σs ∧
       (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o)) ∨
     (soffer_x κ N qb Ψb W i σs qb1 Ψb' W' Xs ∧ σ = smap hb' σs ∧ ha' = ha ∧ qa1 = qa ∧ Ψa' = Ψa ∧
       jinvk N Ψ' ha hb' Ψa Ψb' qa qb1 (q''.1 ∪ K, q''.2) ∧ xflow hb' Xs X σs ∧
       (∀ o, ech o ∈ qb.1 ∪ chans_of (mproj Ψb) → hb' o = hb o))).
Proof.
  intros HJ HPa HPb Hst HoX Hns.
  pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
  destruct (jinv_pre κ N Ta Tb W Ψ ha hb Ψa Ψb qa qb q (proj1 HJ) HPa HPb) as (HXa & HXb & HSa & HSb & HIa & HIb).
  destruct (csplit_step (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb qa qb q (EvOffer i σ) q''
    (jinv_csplit _ _ _ _ _ _ _ _ _ (proj1 HJ)) HXa HXb HSa HSb HIa HIb ltac:(simpl; apply disjoint_empty_l) Hst (evrecv_ooffer _ _ _ _ _ _ _ _ _ _ Ho))
    as (ha' & hb' & qa' & qb' & Hcs' & [Hm|Hm]).
  - destruct (env_offer_ak_x κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' X (proj1 (proj2 Hcs')) HJ HPa Hcs' Hm Hst HoX Hns)
      as (qa1 & Ψa' & σs & Xs & Hso & Eσ & -> & -> & HJ' & Hfl & Hag).
    exists ha', hb, qa', qb, qa1, qb, Ψa', Ψb, σs, Xs. split; [done|]. left. split_and!; done.
  - destruct (env_offer_ak_x κ N Tb Ψ Ψ' W W' K hb ha hb' ha' Ψb Ψa qb qa q qb' qa' i σ q'' X (proj1 Hcs') (jinvk_sym _ _ _ _ _ _ _ _ _ HJ) HPb
      (csplit_sym _ _ _ _ _ Hcs') Hm Hst HoX Hns) as (qb1 & Ψb' & σs & Xs & Hso & Eσ & -> & -> & HJ' & Hfl & Hag).
    exists ha, hb', qa, qb', qa, qb1, Ψa, Ψb', σs, Xs. split; [done|]. right. split_and!; [done..| |done|done].
    by apply jinvk_sym.
Qed.
