(** * The run invariant of P-Connect at one composite position (P_LF v2, stage 3)

    The consumer side of the side pull-back (lockfree/CSplit.v, [cmove])
    meets the hypotheses of the message lemmas of lockfree/CMsg.v and
    lockfree/CMsg2.v. The run invariant

      jinv N Ψ ha hb Ψa Ψb qa qb q := ∃ Ψs, cutinv … Ψs … ∧ csplit ha hb qa qb q ∧ mle Ψs Ψ

    holds across one composite position, case by case of [cmove]. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2.

(** ** Facts of the Q clauses *)

(** A received end is not restricted in the receiver ([Vm_exact]). *)
Lemma ooffer_recv_fends κ N C o w Ψ W Ψ' W' K : ooffer κ N C (SRecv o w) Ψ W Ψ' W' K →
  ∀ u, u ∈ fends w → ech u ∉ C.
Proof.
  intros (_ & S0 & x & fm & m & U & S & Ψin & _ & _ & Hd & _ & _ & HV & _) u Hu Hc.
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
  rewrite <-Ed in Hu. apply (Hd (ech u)); [by apply elem_of_map_2|done].
Qed.

(** A sent end is an interface end other than the subject, or an end of a
    restricted channel. *)
Lemma send_fends κ N C o w Ψ W Ψ' y : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → y ∈ fends w →
  (y ∈ dom Ψ ∧ y ≠ o) ∨ ech y ∈ C.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & _ & _ & _ & Hdel & HΘ & _ & Hpo & _ & _ & HV & _) Hy.
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
  rewrite <-Ed, <-dom_mproj, Hpo, dom_union_L, dom_mproj in Hy.
  apply elem_of_union in Hy as [Hy|Hy].
  - left. assert (y ∈ dom (delete o Ψ)) as Hy' by (rewrite Hdel, dom_union_L; set_solver).
    rewrite dom_delete_L in Hy'. set_solver.
  - right. apply HΘ in Hy. tauto.
Qed.

(** The interface after a send: old ends and dual ends of sent ones. *)
Lemma send_dom κ N C o w Ψ W Ψ' y : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → y ∈ dom Ψ' →
  y ∈ dom Ψ ∨ ech y ∈ fchans w.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho & _ & _ & Hdel & HΘ & Hss & _ & Hpe & _ & _ & ->) Hy.
  rewrite dom_insert_L, dom_union_L in Hy. apply elem_of_union in Hy as [Hy|[Hy|Hy]%elem_of_union].
  - left. apply elem_of_singleton in Hy as ->. by eapply elem_of_dom_2.
  - left. assert (y ∈ dom (delete o Ψ)) as Hy' by (rewrite Hdel, dom_union_L; set_solver).
    rewrite dom_delete_L in Hy'. set_solver.
  - right. rewrite <-dom_mproj, Hpe in Hy. destruct Hss as (_ & Hs2 & _). apply Hs2 in Hy as [Hy _].
    apply HΘ in Hy as [Hy _]. apply elem_of_fchans. exists (edual y). by rewrite ech_edual.
Qed.

(** The new ends of the interface after a send are duals of sent ends of
    restricted channels. *)
Lemma send_dom' κ N C o w Ψ W Ψ' y : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → y ∈ dom Ψ' →
  y ∈ dom Ψ ∨ (edual y ∈ fends w ∧ ech y ∈ C).
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho & _ & _ & Hdel & HΘ & Hss & _ & Hpe & _ & _ & ->) Hy.
  rewrite dom_insert_L, dom_union_L in Hy. apply elem_of_union in Hy as [Hy|[Hy|Hy]%elem_of_union].
  - left. apply elem_of_singleton in Hy as ->. by eapply elem_of_dom_2.
  - left. assert (y ∈ dom (delete o Ψ)) as Hy' by (rewrite Hdel, dom_union_L; set_solver).
    rewrite dom_delete_L in Hy'. set_solver.
  - right. rewrite <-dom_mproj, Hpe in Hy. destruct Hss as (_ & Hs2 & _). apply Hs2 in Hy as [Hy _].
    apply HΘ in Hy as [Hy1 Hy2]. rewrite ech_edual in Hy2. done.
Qed.

(** A sent end of a free channel leaves the interface. *)
Lemma send_gone κ N C o w Ψ W Ψ' y : ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ → y ∈ fends w → ech y ∉ C → y ∉ dom Ψ'.
Proof.
  intros (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho & _ & Hvr & Hdel & HΘ & Hss & Hpo & Hpe & _ & HV & ->) Hy HyC Hd.
  pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
  assert (y ∈ dom Ψv) as Hyv.
  { rewrite <-Ed, <-dom_mproj, Hpo, dom_union_L, dom_mproj in Hy. apply elem_of_union in Hy as [Hy|Hy]; [done|].
    exfalso. apply HΘ in Hy as [_ Hy]. done. }
  assert (y ∈ dom (delete o Ψ)) as Hyd by (rewrite Hdel, dom_union_L; set_solver).
  rewrite dom_delete_L in Hyd.
  rewrite dom_insert_L, dom_union_L in Hd. apply elem_of_union in Hd as [Hd|[Hd|Hd]%elem_of_union].
  - apply elem_of_singleton in Hd as ->. set_solver.
  - apply elem_of_dom in Hyv as [v1 Hv1]. apply elem_of_dom in Hd as [v2 Hv2].
    exact (proj1 (map_disjoint_spec _ _) Hvr y v1 v2 Hv1 Hv2).
  - rewrite <-dom_mproj, Hpe in Hd. destruct Hss as (_ & Hs2 & _). apply Hs2 in Hd as [Hd _].
    apply HΘ in Hd as [_ Hd]. rewrite ech_edual in Hd. done.
Qed.

(** ** The fibre of an interface end *)

(** Another interface end of side a on the same composite channel is the
    end itself or its partner in U. *)
Lemma fibre_a N ha hb Ψa Ψb Ψs qa qb q a c' :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → a ∈ dom Ψa →
  c' ∈ chans_of (mproj Ψa) → gch ha c' = gch ha (ech a) →
  c' = ech a ∨ (∃ a', a' ∈ dom Ψa ∧ ha a' = edual (ha a)).
Proof.
  intros Hc Hcs Ha Hc' E. pose proof Hcs as (Hha & _).
  apply chans_mproj_inv in Hc' as (a' & -> & Ha').
  rewrite <-!(ech_gch ha _ Hha) in E.
  destruct (ech_pair_eq (ha a) (ha a') E) as [E'|E'].
  - left. destruct Hc as [Hka _ _ _ _ _ _ _ _].
    apply elem_of_dom in Ha as [v Hv]. apply elem_of_dom in Ha' as [v' Hv'].
    by rewrite (Hka a' a v' v Hv' Hv E').
  - right. by exists a'.
Qed.

(** Two ends of side a that are partners in U lie on a restricted channel
    of the composite, apart from both sides' restricted channels. *)
Lemma pair_a_cut N ha hb Ψa Ψb Ψs qa qb q a a' :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → a ∈ dom Ψa → a' ∈ dom Ψa → ha a' = edual (ha a) →
  ech (ha a) ∈ q.1 ∧ ech (ha a) ∉ cimg ha qa ∧ ech (ha a) ∉ cimg hb qb.
Proof.
  intros [Hka _ Hd _ _ _ _ Hcut _] Ha Ha' E.
  apply elem_of_dom in Ha as [v Hv]. apply elem_of_dom in Ha' as [v' Hv'].
  apply Hcut.
  - rewrite cU_dom. apply elem_of_union_l. apply elem_of_dom_2 with v. by apply gren_lookup.
  - rewrite cU_dom, <-E. apply elem_of_union_l. apply elem_of_dom_2 with v'. by apply gren_lookup.
Qed.

(** ** (R2) at a receive from the outside *)

Lemma recv_R2 N ha hb ha' Ψa Ψb Ψs qa qb q i oa wa :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  recvx (chans_of (mproj Ψa)) ha ha' (EvOffer i (SRecv oa wa)) →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ u, u ∈ fends wa → ech (ha' u) ∉ q.1) →
  ∀ u a, u ∈ fends wa → a ∈ dom Ψa → ha' u = edual (ha' a) → u = edual a.
Proof.
  intros Hc Hcs Hrx Hag Hfr u a Hu Ha E.
  assert (ha' a = ha a) as Ea by (apply Hag; apply elem_of_union_r; by apply chans_mproj).
  apply (proj2 (Hrx i oa wa eq_refl) u a Hu (chans_mproj _ _ Ha)); [|done].
  intros c' Hc' Ec. destruct (fibre_a N ha hb Ψa Ψb Ψs qa qb q a c' Hc Hcs Ha Hc' Ec) as [?|(a' & Ha' & E')]; [done|].
  exfalso. apply (Hfr u Hu). rewrite E, ech_edual, Ea.
  exact (proj1 (pair_a_cut N ha hb Ψa Ψb Ψs qa qb q a a' Hc Ha Ha' E')).
Qed.

(** The received ends at the composite are not restricted there. *)
Lemma recv_fresh κ N C o (ha' : cend → cend) wa Ψ W Ψ' W' K :
  ooffer κ N C (SRecv o (emap ha' wa)) Ψ W Ψ' W' K → ∀ u, u ∈ fends wa → ech (ha' u) ∉ C.
Proof.
  intros Ho u Hu. apply (ooffer_recv_fends κ N C o _ Ψ W Ψ' W' K Ho). rewrite fends_emap. by apply elem_of_map_2.
Qed.

(** ** (R2) at a receive of side b from side a *)

Lemma cross_R2 κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q j oa wa ob wb :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  (∀ y, y ∈ fends wa → ech y ∈ live qa) →
  emap hb' wb = emap ha' wa →
  recvx (chans_of (mproj Ψb)) hb hb' (EvOffer j (SRecv ob wb)) →
  ∀ u b, u ∈ fends wb → b ∈ dom Ψb → hb' u = edual (hb' b) → u = edual b.
Proof.
  intros Hc Hcs Ho Haga Hagb Hlv Ew Hrx u b Hu Hb E.
  assert (hb' b = hb b) as Eb by (apply Hagb; apply elem_of_union_r; by apply chans_mproj).
  apply (proj2 (Hrx j ob wb eq_refl) u b Hu (chans_mproj _ _ Hb)); [|done].
  intros c' Hc' Ec.
  destruct (fibre_a N hb ha Ψb Ψa Ψs qb qa q b c' (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs) Hb Hc' Ec)
    as [?|(b' & Hb' & E')]; [done|].
  exfalso.
  assert (hb' u ∈ fends (emap ha' wa)) as Hu' by (rewrite <-Ew, fends_emap; by apply elem_of_map_2).
  rewrite fends_emap in Hu'. apply elem_of_map in Hu' as (y & Ey & Hy).
  assert (ha' y = ha y) as Ey' by (apply Haga; apply elem_of_union_l; by apply Hlv).
  rewrite E, Eb, Ey' in Ey. rewrite <-E' in Ey.
  destruct (send_fends κ N qa.1 oa wa Ψa W Ψa' y Ho Hy) as [[Hya _]|Hyq].
  - destruct Hc as [Hka Hkb Hd _ _ _ _ _ _].
    apply elem_of_dom in Hya as [v Hv]. apply elem_of_dom in Hb' as [v' Hv'].
    pose proof (gren_lookup ha Ψa y v Hka Hv) as H1. pose proof (gren_lookup hb Ψb b' v' Hkb Hv') as H2.
    rewrite Ey in H2. exact (proj1 (map_disjoint_spec _ _) Hd (ha y) v v' H1 H2).
  - pose proof (pair_a_cut N hb ha Ψb Ψa Ψs qb qa q b b' (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) Hb Hb' E') as (_ & _ & Hn).
    apply Hn. pose proof Hcs as (Hha & _).
    assert (ech (hb b) = ech (ha y)) as Ec'.
    { transitivity (ech (edual (hb b))); [by rewrite ech_edual|]. by rewrite <-E', Ey. }
    rewrite Ec', (ech_gch ha y Hha). by apply elem_of_map_2.
Qed.

(** ** The fused message: the hypotheses of [cut_two_msg] from [MTwo] *)

(** The map of side a is injective on the ends of a sent value. *)
Lemma send_inj κ N ha hb Ψa Ψb Ψs Ψm W qa qb q qm i oa wa :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  istep qa (EvOffer i (SSend oa wa)) qm → ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
  ∀ y y', y ∈ fends wa → y' ∈ fends wa → ha y = ha y' → y = y'.
Proof.
  intros Hc Hcs Hst Ho y y' Hy Hy' E.
  pose proof Hcs as (Hha & _ & Hrj & _).
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hc Hcs) as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs) as Hsf.
  assert (∀ u, u ∈ fends wa → ech u ∈ live qa) as Hlv.
  { intros u Hu. apply (offer_send_live _ _ _ _ _ Hst). apply elem_of_fchans. by exists u. }
  assert (∀ u u', ech u ∈ qa.1 → ech u' ∈ qa.1 → ha u = ha u' → u = u') as Iq.
  { intros u u' H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply Hrj; [done|done|]. by rewrite <-!(ech_gch ha _ Hha), E'. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hha in E'. by apply (edual_ne (ha u)). }
  assert (∀ u u', ech u ∈ qa.1 → u' ∈ dom Ψa → ha u ≠ ha u') as Iqa.
  { intros u u' H1 H2 E'. assert (ech u' ∈ chans_of (mproj Ψa)) as H3 by (by apply chans_mproj).
    assert (ech u = ech u') as Ec by (apply HrX; [done|done|]; by rewrite <-!(ech_gch ha _ Hha), E').
    rewrite Ec in H1. set_solver. }
  destruct (send_fends κ N _ _ _ _ _ _ y Ho Hy) as [[H1 _]|H1], (send_fends κ N _ _ _ _ _ _ y' Ho Hy') as [[H2 _]|H2].
  - destruct Hc as [Hka _ _ _ _ _ _ _ _].
    apply elem_of_dom in H1 as [v1 Hv1]. apply elem_of_dom in H2 as [v2 Hv2]. by apply (Hka y y' v1 v2).
  - exfalso. by apply (Iqa y' y H2 H1).
  - exfalso. by apply (Iqa y y' H1 H2).
  - apply Iq; [done|done|done].
Qed.

(** The restricted channels in the composite names depend on the map on
    the live channels only. *)
Lemma cimg_ag (g h : cend → cend) (q : config) (X : gset chan) :
  (∀ o, ech o ∈ live q ∪ X → g o = h o) → cimg g q = cimg h q.
Proof.
  intros Hag. unfold cimg. apply set_eq. intros c. rewrite !elem_of_map.
  assert (∀ c0, c0 ∈ q.1 → gch g c0 = gch h c0) as E.
  { intros c0 Hc0. unfold gch. rewrite Hag; [done|]. simpl. apply elem_of_union_l. by apply live_l. }
  split; intros (c0 & -> & Hc0); exists c0; (split; [|done]); by rewrite E.
Qed.

(** [cut_two_msg] at the data of [MTwo] with σ1 a send. *)
Theorem two_msg_of κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → dcomm g → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
  smap ha' (SRecv ob wb) = sdual_lbl (smap g (SSend oa wa)) →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  (∀ u, ech u ∈ fchans wa → ha' u = g u) →
  ((∀ y y', y ∈ fends wa → y' ∈ fends wa → g y = g y' → y = y') →
     ∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
     ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
  Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
  ∃ Ψa' Ka Ψs', ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka ∧
    cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb q' ∧ mle Ψs' Ψs.
Proof.
  intros Hc Hcs Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB Ho Hob HS Hst.
  simpl in Hsm. injection Hsm as Eob Ew.
  assert (∀ u, u ∈ fends wa → ech u ∈ live qa) as Hlv.
  { intros u Hu. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. by exists u. }
  apply (cut_two_msg κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S'
    Hc Hcs Hg Hha' Hst1 Hst2 Hag1); [|done|done| | |done|done|done|done].
  - intros o Ho'. apply elem_of_union in Ho' as [Ho'|Ho']; [by apply Hag2|by apply Hagw].
  - apply HA. intros y y' Hy Hy' E. apply (send_inj κ N ha hb Ψa Ψb Ψs Ψm W qa qb q qm i oa wa Hc Hcs Hst1 Ho y y' Hy Hy').
    rewrite <-!Hag1; [done| |]; apply elem_of_union_l; by apply Hlv.
  - intros u y Hu Hy Hcy E. apply HB; [done| |by rewrite <-(cimg_ag g ha qa (chans_of (mproj Ψa)) Hag1)|done].
    destruct Hy as [Hy|Hy]; [by left|right].
    destruct (send_dom κ N _ _ _ _ _ _ y Ho Hy) as [Hy'|Hy'].
    + apply elem_of_union_r. by apply chans_mproj.
    + apply elem_of_fchans in Hy' as (y0 & Hy0 & Ey0). rewrite <-Ey0.
      destruct (send_fends κ N _ _ _ _ _ _ y0 Ho Hy0) as [[H0 _]|H0].
      * apply elem_of_union_r. by apply chans_mproj.
      * by apply elem_of_union_l.
Qed.

Theorem two_msg_of_x κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → dcomm g → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
  smap ha' (SRecv ob wb) = sdual_lbl (smap g (SSend oa wa)) →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
  (∀ u, ech u ∈ fchans wa → ha' u = g u) →
  ((∀ y y', y ∈ fends wa → y' ∈ fends wa → g y = g y' → y = y') →
     ∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
     ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
  ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ Xs →
  Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
  ∃ Ψa' Ka Ψs' Xr, ooffer_x κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka Xr ∧
    cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb q' ∧ mle Ψs' Ψs ∧
    ∀ u en, Xs !! u = Some en → ∃ y, ha' y = g u ∧ Xr !! y = Some en.
Proof.
  intros Hc Hcs Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB HoX Hob HS Hst.
  pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
  simpl in Hsm. injection Hsm as Eob Ew.
  assert (∀ u, u ∈ fends wa → ech u ∈ live qa) as Hlv.
  { intros u Hu. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. by exists u. }
  apply (cut_two_msg_x κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs
    Hc Hcs Hg Hha' Hst1 Hst2 Hag1); [|done|done| | |done|done|done|done].
  - intros o Ho'. apply elem_of_union in Ho' as [Ho'|Ho']; [by apply Hag2|by apply Hagw].
  - apply HA. intros y y' Hy Hy' E. apply (send_inj κ N ha hb Ψa Ψb Ψs Ψm W qa qb q qm i oa wa Hc Hcs Hst1 Ho y y' Hy Hy').
    rewrite <-!Hag1; [done| |]; apply elem_of_union_l; by apply Hlv.
  - intros u y Hu Hy Hcy E. apply HB; [done| |by rewrite <-(cimg_ag g ha qa (chans_of (mproj Ψa)) Hag1)|done].
    destruct Hy as [Hy|Hy]; [by left|right].
    destruct (send_dom κ N _ _ _ _ _ _ y Ho Hy) as [Hy'|Hy'].
    + apply elem_of_union_r. by apply chans_mproj.
    + apply elem_of_fchans in Hy' as (y0 & Hy0 & Ey0). rewrite <-Ey0.
      destruct (send_fends κ N _ _ _ _ _ _ y0 Ho Hy0) as [[H0 _]|H0].
      * apply elem_of_union_r. by apply chans_mproj.
      * by apply elem_of_union_l.
Qed.

(** The cut invariant reads a side map on the restricted channels and the
    interface channels of its side only. *)
Lemma cutinv_ag' N ha ha' hb Ψa Ψb Ψ qa qb q :
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  cutinv N ha hb Ψa Ψb Ψ qa qb q → cutinv N ha' hb Ψa Ψb Ψ qa qb q.
Proof.
  intros Hag [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  set (X := qa.1 ∪ chans_of (mproj Ψa)) in *.
  assert (mren ha' Ψa = mren ha Ψa) as EA by (apply (mren_ag ha ha' Ψa X Hag); unfold X; set_solver).
  assert (kinj ha' Ψa) as Hka' by (apply (kinj_ag ha ha' Ψa X Hag); [unfold X; set_solver|done]).
  assert (cimg ha' qa = cimg ha qa) as EC.
  { unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. split; intros (c0 & -> & H0); exists c0;
      (split; [|done]); unfold gch; rewrite Hag; [done| |done|]; unfold X; apply elem_of_union_l; done. }
  assert (cU ha' hb Ψa Ψb = cU ha hb Ψa Ψb) as EU by (unfold cU; by rewrite EA).
  constructor; rewrite ?EU, ?EC, ?EA; done.
Qed.

Lemma cutinv_ag_b N ha hb hb' Ψa Ψb Ψ qa qb q :
  (∀ o, ech o ∈ qb.1 ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  cutinv N ha hb Ψa Ψb Ψ qa qb q → cutinv N ha hb' Ψa Ψb Ψ qa qb q.
Proof. intros Hag Hc. apply cutinv_sym. apply (cutinv_ag' N hb hb' ha); [done|by apply cutinv_sym]. Qed.

(** ** The run invariant *)

Definition jinv (N : fuel) (Ψ : menv) (ha hb : cend → cend) (Ψa Ψb : menv) (qa qb q : config) : Prop :=
  ∃ Ψs, cutinv N ha hb Ψa Ψb Ψs qa qb q ∧ csplit ha hb qa qb q ∧ mle Ψs Ψ.

Lemma jinv_sym N Ψ ha hb Ψa Ψb qa qb q : jinv N Ψ ha hb Ψa Ψb qa qb q → jinv N Ψ hb ha Ψb Ψa qb qa q.
Proof. intros (Ψs & Hc & Hcs & Hle). exists Ψs. split_and!; [by apply cutinv_sym|by apply csplit_sym|done]. Qed.

Lemma jinv_csplit N Ψ ha hb Ψa Ψb qa qb q : jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha hb qa qb q.
Proof. by intros (Ψs & _ & Hcs & _). Qed.

Lemma jinv_rinjX N Ψ ha hb Ψa Ψb qa qb q : jinv N Ψ ha hb Ψa Ψb qa qb q →
  rinjX ha qa (chans_of (mproj Ψa)) ∧ rinjX hb qb (chans_of (mproj Ψb)).
Proof. intros (Ψs & Hc & Hcs & _). split; [by eapply cutinv_rinjX|by eapply cutinv_rinjX_b]. Qed.

(** The restricted channels of the run are apart from the side interfaces
    in the composite names: a fresh channel of the composite meets neither. *)
Lemma jinv_free N Ψ ha hb Ψa Ψb qa qb q o : jinv N Ψ ha hb Ψa Ψb qa qb q → o ∈ dom Ψ → ech o ∉ q.1.
Proof.
  intros (Ψs & Hc & _ & Hle) Ho. destruct Hc as [_ _ _ _ _ _ _ _ Hf]. apply Hf. by rewrite (mle_dom _ _ Hle).
Qed.

Lemma cfg_union_empty (q : config) : (q.1 ∪ ∅, q.2) = q.
Proof. destruct q as [C M]. simpl. by rewrite (right_id_L ∅ (∪)). Qed.

(** A sync is no mixed link: the interface stays. *)
Lemma ctau_sync N C i j σ Ψ : ctau (Some N) C (EvSync i j σ) Ψ Ψ.
Proof.
  split; [split|].
  - intros o (i' & c & Hev & _). discriminate.
  - done.
  - intros i' c o Hev. discriminate.
Qed.

Lemma smap_nosend g σ : (∀ o v, σ ≠ SSend o v) → ∀ o v, smap g σ ≠ SSend o v.
Proof. intros H o v E. destruct σ as [o' v'| | | | |]; try discriminate. by apply (H o' v'). Qed.

(** An interface end of side a is, in the composite names, an end of a
    restricted channel (paired in U) or an end of the composite interface. *)
Lemma img_iface_a N ha hb Ψa Ψb Ψs qa qb q a :
  cutinv N ha hb Ψa Ψb Ψs qa qb q → a ∈ dom Ψa → ech (ha a) ∈ q.1 ∨ ha a ∈ dom Ψs.
Proof.
  intros [Hka _ Hd Hi _ _ _ Hcut _] Ha. apply elem_of_dom in Ha as [v Hv].
  assert (ha a ∈ dom (cU ha hb Ψa Ψb)) as HU.
  { rewrite cU_dom. apply elem_of_union_l. apply elem_of_dom_2 with v. by apply gren_lookup. }
  destruct (decide (edual (ha a) ∈ dom (cU ha hb Ψa Ψb))) as [Hp|Hn].
  - left. by destruct (Hcut (ha a) HU Hp).
  - right. rewrite Hi. by apply ifilt_dom.
Qed.

Section cases.
  Context (κ : ctable) (N : fuel).

  (** A τ step of side a: the side's choice of interface gives the
      composite's. *)
  Lemma jinv_tau_a Ψ ha hb ha' hb' Ψa Ψa' Ψb qa qb q qa' q' ea :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb' qa' qb q' → dcomm ha' →
    istep qa ea qa' → ev_tau ea →
    (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ qb.1 ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    istep q (evmap ha' ea) q' → q'.1 ## chans_of (mproj Ψ) →
    ctau (Some N) qa.1 ea Ψa Ψa' →
    ∃ Ψ', ctau (Some N) q.1 (evmap ha' ea) Ψ Ψ' ∧ jinv N Ψ' ha' hb' Ψa' Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hτ Hag Hagb Hst' Hfr Hct.
    destruct (cut_tau_a N ha hb ha' Ψa Ψa' Ψb Ψs qa qb q qa' q' ea Hc Hcs Hha' Hst Hτ Hag Hst') as (Ψs' & Hct' & Hc');
      [by rewrite (mle_mproj _ _ Hle)|done|].
    destruct (ctau_mle N _ _ _ _ _ Hle Hct') as (Ψ' & HΨ' & Hle').
    exists Ψ'. split; [done|]. exists Ψs'. split_and!; [|done|done]. by apply (cutinv_ag_b N ha' hb hb').
  Qed.

  (** An offer of side a to the outside other than a message: the
      environment's choice of interface gives the side's. *)
  Lemma jinv_offer_a Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i σa :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb (q''.1 ∪ K, q''.2) → dcomm ha' →
    istep qa (EvOffer i σa) qa' → (∀ o v, σa ≠ SSend o v) → (∀ o v, σa ≠ SRecv o v) →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    sends σa ⊆ dom Ψa →
    istep q (EvOffer i (smap ha' σa)) q'' →
    ooffer κ N q.1 (smap ha' σa) Ψ W Ψ' W' K →
    ∃ Ψa', ooffer κ N qa.1 σa Ψa W Ψa' W' ∅ ∧ jinv N Ψ' ha' hb Ψa' Ψb qa' qb (q''.1 ∪ K, q''.2).
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hns Hnr Hag Hsd Hst' Ho.
    destruct (ooffer_mle_down κ N _ _ _ _ _ _ _ _ (smap_nosend ha' σa Hns) Hle Ho) as (Ψs' & Ho' & Hle').
    destruct (cut_offer_a κ N ha hb ha' Ψa Ψb Ψs Ψs' W W' K qa qb q qa' q'' i σa Hc Hcs Hha' Hst Hns Hnr Hag Hsd Hst' Ho')
      as (Ψa' & Hoa & Hc').
    exists Ψa'. split; [done|]. by exists Ψs'.
  Qed.

  (** A send of side a to the outside: the side's choice gives the
      composite's. *)
  Lemma jinv_send_out_a Ψ W ha hb ha' Ψa Ψa' Ψb qa qb q qa' q'' i oa wa :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q'' → dcomm ha' →
    istep qa (EvOffer i (SSend oa wa)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
    istep q (EvOffer i (SSend (ha' oa) (emap ha' wa))) q'' →
    ∃ Ψ', ooffer κ N q.1 (SSend (ha' oa) (emap ha' wa)) Ψ W Ψ' W ∅ ∧ jinv N Ψ' ha' hb Ψa' Ψb qa' qb q''.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hag Ho Hst'.
    destruct (cut_send_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψs W qa qb q qa' q'' i oa wa Hc Hcs Hha' Hst Hag Ho Hst')
      as (Ψs' & Ho' & Hc').
    destruct (ooffer_mle_up_send κ N _ _ _ _ _ _ _ Hle Ho') as (Ψ' & HoΨ & Hle').
    exists Ψ'. split; [done|]. by exists Ψs'.
  Qed.

  (** The same at the side's payload environment X: the composite's is X
      renamed, and an end that joins the composite interface gets its
      side view. *)
  Lemma jinv_send_out_a_x Ψ W ha hb ha' Ψa Ψa' Ψb qa qb q qa' q'' i oa wa X :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q'' → dcomm ha' →
    istep qa (EvOffer i (SSend oa wa)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ X →
    istep q (EvOffer i (SSend (ha' oa) (emap ha' wa))) q'' →
    ∃ Ψ', ooffer_x κ N q.1 (SSend (ha' oa) (emap ha' wa)) Ψ W Ψ' W ∅ (mren ha' X) ∧ jinv N Ψ' ha' hb Ψa' Ψb qa' qb q'' ∧
      ∀ o en, o ∉ dom Ψ → Ψ' !! o = Some en → cU ha' hb Ψa' Ψb !! o = Some en.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hag Ho Hst'.
    destruct (cut_send_out_a_x κ N ha hb ha' Ψa Ψa' Ψb Ψs W qa qb q qa' q'' i oa wa X Hc Hcs Hha' Hst Hag Ho Hst')
      as (Ψs' & Ho' & Hc' & Hj).
    destruct (ooffer_x_mle_up_send κ N _ _ _ _ _ _ _ _ Hle Ho') as (Ψ' & HoΨ & Hle' & Ho2).
    exists Ψ'. split_and!; [done|by exists Ψs'|]. intros o en Ho1 H. apply Hj.
    - by rewrite (mle_dom _ _ Hle).
    - by rewrite <-Ho2.
  Qed.

  (** The premises of [csplit_grow_a] for the channels a receive of side a
      makes restricted. *)
  Definition cgrow (ha hb : cend → cend) (qa qb q : config) (Z : gset chan) : Prop :=
    (∀ c c', c ∈ Z → c' ∈ qa.1 ∪ Z → gch ha c = gch ha c' → c = c') ∧
    set_map (gch ha) Z ⊆ q.1 ∧ set_map (gch ha) Z ## cimg hb qb.

  Lemma jinv_grow N' Ψ ha hb Ψa Ψb qa qb q Z :
    cutinv N' ha hb Ψa Ψb Ψ (qa.1 ∪ Z, qa.2) qb q → csplit ha hb qa qb q → cgrow ha hb qa qb q Z →
    cutinv N' ha hb Ψa Ψb Ψ (qa.1 ∪ Z, qa.2) qb q ∧ csplit ha hb (qa.1 ∪ Z, qa.2) qb q.
  Proof. intros Hc Hcs (H1 & H2 & H3). split; [done|]. by apply csplit_grow_a. Qed.

  (** The channels a receive of side a from the outside makes restricted
      meet the premises of [csplit_grow_a]: each is the channel of a
      received end, its image is in the composite's K (both ends arrive,
      or the dual is an interface end of side a, unpaired in U because a
      received end is not restricted in the composite), apart from every
      restricted channel of the composite before. *)
  Lemma cgrow_recv_out Ψ Ψ' Ψs W W' K Ka ha hb ha' Ψa Ψa' Ψb qa qb q qa' q'' i oa wa :
    cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → mle Ψs Ψ → dcomm ha' →
    istep qa (EvOffer i (SRecv oa wa)) qa' →
    (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) → cinj ha' (fchans wa) →
    ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka →
    ooffer κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K →
    cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Ka.
  Proof.
    intros Hc Hcs Hle Hha' Hst Hag Hinj Hoa Ho.
    pose proof Hcs as (Hha & _ & _ & _ & _ & _ & HCa & HCb & _).
    destruct Hoa as (_ & S0 & x & fm & m & U & S & Ψin & HΨo & _ & _ & _ & _ & HV & _ & HK).
    destruct Ho as (_ & S0' & x' & fm' & m' & U' & S' & Ψin' & HΨo' & _ & Hfr & _ & _ & HV' & _ & HK').
    pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
    pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV' (onat 0))) as Ed'.
    assert (∀ u, u ∈ fends wa → ech (ha' u) ∉ q.1) as Hfu.
    { intros u Hu Hq. apply (Hfr (ech (ha' u))); [|done]. apply elem_of_map_2. rewrite Ed', fends_emap. by apply elem_of_map_2. }
    assert (∀ c, c ∈ Ka → ∃ u, u ∈ fends wa ∧ c = ech u ∧ (edual u ∈ dom Ψa ∨ edual u ∈ fends wa)) as HKa.
    { intros c Hc'. rewrite HK in Hc'. unfold recv_back in Hc'. apply elem_of_map in Hc' as (u & -> & Hu).
      apply elem_of_filter in Hu as [Hu1 Hu2]. rewrite dom_mproj, Ed in Hu2. rewrite dom_mproj in Hu1.
      exists u. split_and!; [done|done|]. rewrite dom_mproj, dom_insert_L, Ed in Hu1.
      destruct Hu1 as [Hu1|Hu1]; [left|by right]. apply elem_of_union in Hu1 as [Hu1|Hu1]; [|done].
      apply elem_of_singleton in Hu1 as ->. by eapply elem_of_dom_2. }
    assert (∀ u, u ∈ fends wa → gch ha' (ech u) = ech (ha' u)) as Eg by (intros u _; by rewrite (ech_gch ha' u Hha')).
    split_and!.
    - intros c c' Hc1 Hc2 E. destruct (HKa c Hc1) as (u & Hu & -> & _).
      apply elem_of_union in Hc2 as [Hc2|Hc2].
      + exfalso. apply (Hfu u Hu). rewrite <-Eg, E by done.
        assert (gch ha' c' = gch ha c') as -> by (unfold gch; rewrite Hag; [done|]; simpl; apply elem_of_union_l, (offer_C _ _ _ _ Hst), Hc2).
        apply HCa. apply elem_of_map_2. apply (offer_C _ _ _ _ Hst), Hc2.
      + destruct (HKa c' Hc2) as (u' & Hu' & -> & _). apply Hinj; [apply elem_of_fchans; eauto|apply elem_of_fchans; eauto|done].
    - intros c (c0 & -> & Hc0)%elem_of_map. destruct (HKa c0 Hc0) as (u & Hu & -> & Hdu).
      apply elem_of_union_r. rewrite Eg by done. rewrite HK'. unfold recv_back. apply elem_of_map_2.
      apply elem_of_filter. rewrite !dom_mproj, Ed', fends_emap. split; [|by apply elem_of_map_2].
      destruct Hdu as [Hdu|Hdu].
      + left. rewrite dom_insert_L. apply elem_of_union_r.
        assert (ha' (edual u) = ha (edual u)) as Ea by (apply Hag; apply elem_of_union_r; by apply chans_mproj).
        rewrite <-Hha', Ea. destruct (img_iface_a N ha hb Ψa Ψb Ψs qa qb q (edual u) Hc Hdu) as [Hq|Hs].
        * exfalso. apply (Hfu u Hu). rewrite <-(ech_edual (ha' u)), <-Hha', Ea. done.
        * by rewrite <-(mle_dom _ _ Hle).
      + right. rewrite <-Hha'. by apply elem_of_map_2.
    - intros c Hc1 Hc2. apply elem_of_map in Hc1 as (c0 & -> & Hc0). destruct (HKa c0 Hc0) as (u & Hu & -> & _).
      apply (Hfu u Hu). rewrite <-Eg by done. by apply HCb.
  Qed.

  (** A receive of side a from the outside: the environment's choice of
      interface gives the side's; the side's new restricted channels Ka
      enter the split. *)
  Lemma jinv_recv_out_a Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb (q''.1 ∪ K, q''.2) → dcomm ha' →
    istep qa (EvOffer i (SRecv oa wa)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    oa ∈ dom Ψa → recvx (chans_of (mproj Ψa)) ha ha' (EvOffer i (SRecv oa wa)) →
    istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
    ooffer κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K →
    ∃ Ψa' Ka, ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka ∧
      jinv N Ψ' ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2).
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hag Hoa Hrx Hst' Ho.
    destruct (ooffer_mle_down κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψs Ψ W Ψ' W' K ltac:(intros o' v' E'; discriminate) Hle Ho) as (Ψs' & Ho' & Hle').
    destruct (cut_recv_out_a κ N ha hb ha' Ψa Ψb Ψs Ψs' W W' K qa qb q qa' q'' i oa wa Hc Hcs Hha' Hst Hag Hoa)
      as (Ψa' & Ka & Hoa' & Hc'); [exact (proj1 (Hrx i oa wa eq_refl))| |exact Hst'|exact Ho'|].
    - apply (recv_R2 N ha hb ha' Ψa Ψb Ψs qa qb q i oa wa Hc Hcs Hrx Hag).
      exact (recv_fresh κ N q.1 _ ha' wa Ψs W Ψs' W' K Ho').
    - exists Ψa', Ka. split; [done|]. exists Ψs'.
      assert (cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Ka) as HG.
      { apply (cgrow_recv_out Ψ Ψ' Ψs W W' K Ka ha hb ha' Ψa Ψa' Ψb qa qb q qa' q'' i oa wa Hc Hcs Hle Hha' Hst); [|exact (proj1 (Hrx i oa wa eq_refl))|done|done].
        intros o Hoo. apply Hag. apply elem_of_union in Hoo as [Hoo|Hoo]; [apply elem_of_union_l, live_l, Hoo|by apply elem_of_union_r]. }
      destruct (jinv_grow N Ψs' ha' hb Ψa' Ψb qa' qb _ Ka Hc' Hcs' HG) as [H1 H2]. split_and!; done.
  Qed.

  (** A select across the cut ([MCross]); the composite's τ step keeps its
      interface. *)
  Lemma jinv_cross_choice Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob b S0 x fm S1 S2 S0' x' fm' S1' S2' :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb' qa' qb' q' →
    istep qa (EvOffer i (SSel oa b)) qa' → istep qb (EvOffer j (SBra ob b)) qb' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    hb' ob = edual (ha' oa) →
    Ψa !! oa = Some ((S0, x), fm) → unfoldS S0 = SPlus S1 S2 →
    Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SWith S1' S2' →
    istep q (EvSync i j (SSel (ha' oa) b)) q' →
    jinv N Ψ ha' hb' (<[oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψa)
      (<[ob := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> Ψb) qa' qb' q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs'. intros. exists Ψs. split_and!; [|done|done].
    by eapply cut_cross_choice.
  Qed.

  Lemma jinv_cross_close Ψ ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb' qa' qb' q' →
    istep qa (EvOffer i (SClose oa)) qa' → istep qb (EvOffer j (SClose ob)) qb' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    hb' ob = edual (ha' oa) → oa ∈ dom Ψa → ob ∈ dom Ψb →
    istep q (EvSync i j (SClose (ha' oa))) q' →
    jinv N Ψ ha' hb' (delete oa Ψa) (delete ob Ψb) qa' qb' q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs'. intros. exists Ψs. split_and!; [|done|done].
    by eapply cut_cross_close.
  Qed.

  (** A select or close on a fused pair ([MTwo]). *)
  Lemma jinv_two_choice Ψ ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob b S0 x fm S1 S2 S0' x' fm' S1' S2' :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q' →
    istep qa (EvOffer i (SSel oa b)) qm → istep qm (EvOffer j (SBra ob b)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
    ha' ob = edual (g oa) →
    Ψa !! oa = Some ((S0, x), fm) → unfoldS S0 = SPlus S1 S2 →
    Ψa !! ob = Some ((S0', x'), fm') → unfoldS S0' = SWith S1' S2' →
    istep q (EvSync i j (SSel (g oa) b)) q' →
    jinv N Ψ ha' hb (<[ob := ((bsel b S1' S2', bra_pt x' b), (fm'.2, fm'.2))]> (<[oa := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2))]> Ψa))
      Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs'. intros. exists Ψs. split_and!; [|done|done].
    by eapply cut_two_choice.
  Qed.

  Lemma jinv_two_close Ψ ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q' →
    istep qa (EvOffer i (SClose oa)) qm → istep qm (EvOffer j (SClose ob)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
    ha' ob = edual (g oa) → oa ∈ dom Ψa → ob ∈ dom Ψa →
    istep q (EvSync i j (SClose (g oa))) q' →
    jinv N Ψ ha' hb (delete ob (delete oa Ψa)) Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs'. intros. exists Ψs. split_and!; [|done|done].
    by eapply cut_two_close.
  Qed.

  (** A link of a cut end by side a ([MLinkX]): a τ step of side a, its
      choice of interface; the composite's τ step lifted by [ctau_mle]. *)
  Lemma jinv_linkx_pick Ψ ha hb g Ψa Ψa' Ψb qa qb q qa' q' i o1 o2 ea :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) qa' qb q' → dcomm g →
    istep qa ea qa' → (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → g o = ha o) →
    ech o1 ∉ cimg ha qa →
    evmap g ea = EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1) →
    ctau (Some N) qa.1 ea Ψa Ψa' →
    istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
    ∃ Ψ', ctau (Some N) q.1 (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ' ∧
      jinv N Ψ' (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) Ψa' Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hg Hst Hag Ho1 Hev Hct Hst'.
    destruct (cut_linkx_pick N ha hb g Ψa Ψa' Ψb Ψs qa qb q qa' q' i o1 o2 ea Hc Hcs Hg Hst Hag Ho1 Hev Hct Hst')
      as [Hct' Hc'].
    destruct (ctau_mle N _ _ _ _ _ Hle Hct') as (Ψ' & HΨ' & Hle').
    exists Ψ'. split; [done|]. by exists Ψs.
  Qed.

  (** A link offer of side a with a cut end ([MLinkX]). *)
  Lemma jinv_linkx_offer Ψ W ha hb g Ψa Ψb qa qb q qa' q' i o1 o2 oa1 oa2 S1 S2 x fm1 fm2 :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) qa' qb q' → dcomm g →
    istep qa (EvOffer i (SLink ({[oa1]} ∪ {[oa2]}))) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    g oa1 = o1 → g oa2 = o2 → oa1 ≠ oa2 →
    Ψa !! oa1 = Some ((S1, x), fm1) → Ψa !! oa2 = Some ((S2, pt_dual x), fm2) →
    lok N (mctr Ψa) ({[oa1]} ∪ {[oa2]}) → plink (mpen Ψa) ({[oa1]} ∪ {[oa2]}) →
    istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q' →
    ooffer κ N qa.1 (SLink ({[oa1]} ∪ {[oa2]})) Ψa W (delete oa1 (delete oa2 Ψa)) W ∅ ∧
    ∃ Ψ', ctau (Some N) q.1 (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) Ψ Ψ' ∧
      jinv N Ψ' (csub o1 o2 ∘ g) (csub o1 o2 ∘ hb) (delete oa1 (delete oa2 Ψa)) Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hg Hst Hag E1 E2 Hne H1 H2 Hlok Hpl Hst'.
    destruct (cut_linkx_offer κ N ha hb g Ψa Ψb Ψs W qa qb q qa' q' i o1 o2 oa1 oa2 S1 S2 x fm1 fm2
      Hc Hcs Hg Hst Hag E1 E2 Hne H1 H2 Hlok Hpl Hst') as (Hoa & Ψs' & Hct' & Hc').
    split; [done|].
    destruct (ctau_mle N _ _ _ _ _ Hle Hct') as (Ψ' & HΨ' & Hle').
    exists Ψ'. split; [done|]. by exists Ψs'.
  Qed.

  (** The channels side b's receive from side a makes restricted: each
      arriving end is the image of a sent end of side a, a restricted end of
      side a (its image is a restricted channel of side a, sent away) or an
      interface end of side a whose dual end in U the receive brings or
      side b holds (a cut channel, apart from both sides' restricted
      channels). *)
  Lemma cgrow_cross Ψs Ψa' Ψb' W Kb ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob wa wb :
    cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → dcomm ha' → dcomm hb' →
    istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    emap hb' wb = emap ha' wa → cinj hb' (fchans wb) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
    ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb →
    istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
    cgrow hb' ha' qb' qa' q' Kb.
  Proof.
    intros Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Ew Hinj Ho Hob Hst.
    pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hc Hcs) as HrX.
    pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs) as Hsf.
    pose proof Hcs as (Hha & Hhb & Hra & Hrb & _ & _ & HCa & HCb & Hab).
    destruct Hc as [Hka Hkb Hd Hi Hp Hcp Hw Hcut Hf].
    assert (q'.1 = q.1) as Eq1.
    { destruct q as [C M]. inversion Hst; subst; done. }
    destruct qa as [Ca Ma]. destruct (offer_inv _ _ _ _ _ Hsta) as (? & ? & _ & _ & _ & Eqa').
    destruct qb as [Cb Mb]. destruct (offer_inv _ _ _ _ _ Hstb) as (? & ? & _ & _ & _ & Eqb').
    simpl in Eqa', Eqb'. rewrite difference_empty_L in Eqb'. subst qa' qb'. simpl in *.
    destruct Hob as (_ & ? & ? & ? & ? & ? & ? & Ψin & HΨob & _ & _ & _ & _ & HV & _ & HK).
    pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
    assert (∀ c, c ∈ Kb → ∃ u, u ∈ fends wb ∧ c = ech u ∧ (edual u ∈ dom Ψb ∨ edual u ∈ fends wb)) as HKb.
    { intros c Hc'. rewrite HK in Hc'. unfold recv_back in Hc'. apply elem_of_map in Hc' as (u & -> & Hu).
      apply elem_of_filter in Hu as [Hu1 Hu2]. rewrite dom_mproj, Ed in Hu2. rewrite dom_mproj in Hu1.
      exists u. split_and!; [done|done|]. rewrite dom_mproj, dom_insert_L, Ed in Hu1.
      destruct Hu1 as [Hu1|Hu1]; [left|by right]. apply elem_of_union in Hu1 as [Hu1|Hu1]; [|done].
      apply elem_of_singleton in Hu1 as ->. by eapply elem_of_dom_2. }
    assert (∀ u, u ∈ fends wb → ∃ y, y ∈ fends wa ∧ hb' u = ha y) as Hpre.
    { intros u Hu. assert (hb' u ∈ fends (emap ha' wa)) as H by (rewrite <-Ew, fends_emap; by apply elem_of_map_2).
      rewrite fends_emap in H. apply elem_of_map in H as (y & Ey & Hy). exists y. split; [done|].
      rewrite Ey. apply Haga. apply elem_of_union_l. apply (offer_send_live _ _ _ _ _ Hsta). apply elem_of_fchans. eauto. }
    assert (∀ a, a ∈ dom Ψa → ha a ∈ dom (cU ha hb Ψa Ψb)) as HUa.
    { intros a (v & Hv)%elem_of_dom. rewrite cU_dom. apply elem_of_union_l. apply elem_of_dom_2 with v. by apply gren_lookup. }
    assert (∀ b, b ∈ dom Ψb → hb b ∈ dom (cU ha hb Ψa Ψb)) as HUb.
    { intros b (v & Hv)%elem_of_dom. rewrite cU_dom. apply elem_of_union_r. apply elem_of_dom_2 with v. by apply gren_lookup. }
    (* the two kinds of arriving ends *)
    assert (∀ u, u ∈ fends wb → (edual u ∈ dom Ψb ∨ edual u ∈ fends wb) →
      (∃ y, y ∈ fends wa ∧ ech y ∈ Ca ∧ hb' u = ha y) ∨
      (ech (hb' u) ∈ q.1 ∧ ech (hb' u) ∉ cimg ha (Ca, Ma) ∧ ech (hb' u) ∉ cimg hb (Cb, Mb))) as Hkind.
    { intros u Hu Hdu. destruct (Hpre u Hu) as (y & Hy & Ey).
      destruct (send_fends κ N _ _ _ _ _ _ y Ho Hy) as [[Hya _]|Hyq]; [|left; by exists y].
      right. rewrite Ey. destruct Hdu as [Hdu|Hdu].
      - assert (hb (edual u) = edual (ha y)) as E'.
        { rewrite <-(Hagb (edual u)) by (apply elem_of_union_r; by apply chans_mproj). by rewrite Hhb', Ey. }
        apply Hcut; [by apply HUa|]. rewrite <-E'. by apply HUb.
      - destruct (Hpre (edual u) Hdu) as (y' & Hy' & Ey'). rewrite Hhb', Ey in Ey'.
        destruct (send_fends κ N _ _ _ _ _ _ y' Ho Hy') as [[Hya' _]|Hyq'].
        + apply Hcut; [by apply HUa|]. rewrite Ey'. by apply HUa.
        + exfalso. assert (ech y' = ech y) as Ec.
          { apply HrX; [done|by apply chans_mproj|]. rewrite <-!(ech_gch ha _ Hha), <-Ey'. by rewrite ech_edual. }
          apply (Hsf (ech y)); [by apply chans_mproj|by rewrite <-Ec]. }
    assert (∀ c, c ∈ Ca ∖ fchans wa → gch ha' c = gch ha c) as Ega.
    { intros c Hc'. unfold gch. rewrite Haga; [done|]. apply elem_of_union_l, live_l. simpl. set_solver. }
    assert (∀ c, c ∈ Cb → gch hb' c = gch hb c) as Egb.
    { intros c Hc'. unfold gch. rewrite Hagb; [done|]. apply elem_of_union_l, live_l. done. }
    split_and!.
    - intros c c' Hc1 Hc2 E. destruct (HKb c Hc1) as (u & Hu & -> & Hdu). simpl in Hc2.
      apply elem_of_union in Hc2 as [Hc2|Hc2].
      + exfalso. rewrite (Egb c' Hc2), <-(ech_gch hb' u Hhb') in E.
        assert (gch hb c' ∈ cimg hb (Cb, Mb)) as Hin by (by apply elem_of_map_2).
        destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(_ & _ & N2)].
        * rewrite Ey, (ech_gch ha y Hha) in E. apply (Hab (gch ha (ech y))); [by apply elem_of_map_2|by rewrite E].
        * apply N2. by rewrite E.
      + destruct (HKb c' Hc2) as (u' & Hu' & -> & _). apply Hinj; [apply elem_of_fchans; eauto|apply elem_of_fchans; eauto|done].
    - intros c (c0 & -> & Hc0)%elem_of_map. rewrite Eq1. destruct (HKb c0 Hc0) as (u & Hu & -> & Hdu).
      rewrite <-(ech_gch hb' u Hhb').
      destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(H1 & _)]; [|done].
      rewrite Ey, (ech_gch ha y Hha). apply HCa. by apply elem_of_map_2.
    - intros c Hc1 Hc2. apply elem_of_map in Hc1 as (c0 & -> & Hc0). destruct (HKb c0 Hc0) as (u & Hu & -> & Hdu).
      rewrite <-(ech_gch hb' u Hhb') in Hc2. apply elem_of_map in Hc2 as (c1 & Ec1 & Hc1). simpl in Hc1. rewrite Ega in Ec1 by done.
      destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(_ & N1 & _)].
      + rewrite Ey, (ech_gch ha y Hha) in Ec1. assert (ech y = c1) as Ey1 by (apply Hra; [done|set_solver|done]).
        apply elem_of_difference in Hc1 as [_ Hn]. apply Hn. rewrite <-Ey1. apply elem_of_fchans. eauto.
      + apply N1. rewrite Ec1. apply elem_of_map_2. set_solver.
  Qed.

  (** A message across the cut ([MCross], side a sends): side a's choice of
      payload views, side b's receive at them. *)
  Lemma jinv_cross_msg Ψ W ha hb ha' hb' Ψa Ψb Ψa' qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb' qa' qb' q' → dcomm ha' → dcomm hb' →
    istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    smap hb' (SRecv ob wb) = sdual_lbl (smap ha' (SSend oa wa)) →
    recvx (chans_of (mproj Ψb)) hb hb' (EvOffer j (SRecv ob wb)) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
    Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
    istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
    ∃ Ψb' Kb, ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb ∧
      jinv N Ψ ha' hb' Ψa' Ψb' qa' (qb'.1 ∪ Kb, qb'.2) q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hhb' Hsta Hstb Haga Hagb Hsm Hrx Ho Hob HS Hst.
    simpl in Hsm. injection Hsm as Eob Ew.
    assert (∀ y, y ∈ fends wa → ech y ∈ live qa) as Hlv.
    { intros u Hu. apply (offer_send_live _ _ _ _ _ Hsta). apply elem_of_fchans. by exists u. }
    destruct (cut_cross_msg κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S'
      Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Eob Ew (proj1 (Hrx j ob wb eq_refl))) as (Ψb' & Kb & Ψs' & Hob' & Hc' & Hle');
      [exact (cross_R2 κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q j oa wa ob wb Hc Hcs Ho Haga Hagb Hlv Ew Hrx)|done..|].
    exists Ψb', Kb. split; [done|]. exists Ψs'. split_and!; [done| |by eapply mle_trans].
    pose proof (cgrow_cross Ψs Ψa' Ψb' W Kb ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob wa wb
      Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Ew (proj1 (Hrx j ob wb eq_refl)) Ho Hob' Hst) as HG.
    apply csplit_sym.
    destruct (jinv_grow N Ψs' hb' ha' Ψb' Ψa' qb' qa' q' Kb (cutinv_sym _ _ _ _ _ _ _ _ _ Hc') (csplit_sym _ _ _ _ _ Hcs') HG)
      as [_ H2]. done.
  Qed.

  (** The channels a message on a fused pair makes restricted: an arriving
      end is the image of a sent end, restricted (a restricted channel of
      side a sent away) or an interface end whose partner in U side a
      holds or receives too (a fused pair, restricted in the composite). Two
      arriving channels with one image: the ghost clause for a restricted
      image; for a fused pair the partner of the first end arrives or is an
      interface end of side a, and the latter is the sent partner. *)
  Lemma cgrow_two Ψs Ψm Ψa' W Ka ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob wa wb :
    cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q → dcomm g → dcomm ha' →
    istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
    emap ha' wb = emap g wa →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
    (∀ u, ech u ∈ fchans wa → ha' u = g u) →
    (∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
    (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
       ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
    ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka →
    istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
    cgrow ha' hb qa' qb q' Ka.
  Proof.
    intros Hc Hcs Hg Hha' Hst1 Hst2 Ew Hag1 Hag2 Hagw Hinjw HB Ho Hom Hst.
    pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hc Hcs) as HrX.
    pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs) as Hsf.
    pose proof Hcs as (Hha & Hhb & Hra & Hrb & _ & _ & HCa & HCb & Hab).
    pose proof Hc as [Hka Hkb Hd Hi Hp Hcp Hw Hcut Hf].
    assert (q'.1 = q.1) as Eq1.
    { destruct q as [C M]. inversion Hst; subst; done. }
    assert (∀ y, y ∈ fends wa → ech y ∈ live qa) as Hlv.
    { intros y Hy. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. eauto. }
    destruct qa as [Ca Ma]. destruct (offer_inv _ _ _ _ _ Hst1) as (? & ? & _ & _ & _ & Eqm).
    destruct qm as [Cm Mm]. destruct (offer_inv _ _ _ _ _ Hst2) as (? & ? & _ & _ & _ & Eqa').
    simpl in Eqm, Eqa'. rewrite difference_empty_L in Eqa'. injection Eqm as ECm _. subst qa' Cm. simpl in *.
    destruct Hom as (_ & ? & ? & ? & ? & ? & ? & Ψin & HΨob & _ & _ & _ & _ & HV & _ & HK).
    pose proof (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))) as Ed.
    assert (∀ c, c ∈ Ka → ∃ u, u ∈ fends wb ∧ c = ech u ∧ (edual u ∈ dom Ψm ∨ edual u ∈ fends wb)) as HKa.
    { intros c Hc'. rewrite HK in Hc'. unfold recv_back in Hc'. apply elem_of_map in Hc' as (u & -> & Hu).
      apply elem_of_filter in Hu as [Hu1 Hu2]. rewrite dom_mproj, Ed in Hu2. rewrite dom_mproj in Hu1.
      exists u. split_and!; [done|done|]. rewrite dom_mproj, dom_insert_L, Ed in Hu1.
      destruct Hu1 as [Hu1|Hu1]; [left|by right]. apply elem_of_union in Hu1 as [Hu1|Hu1]; [|done].
      apply elem_of_singleton in Hu1 as ->. by eapply elem_of_dom_2. }
    assert (∀ u, u ∈ fends wb → ∃ y, y ∈ fends wa ∧ ha' u = ha y) as Hpre.
    { intros u Hu. assert (ha' u ∈ fends (emap g wa)) as H by (rewrite <-Ew, fends_emap; by apply elem_of_map_2).
      rewrite fends_emap in H. apply elem_of_map in H as (y & Ey & Hy). exists y. split; [done|].
      rewrite Ey. apply Hag1. apply elem_of_union_l. by apply Hlv. }
    assert (∀ a, ech a ∈ chans_of (mproj Ψa) → ha' a = ha a) as HXa.
    { intros a Ha. rewrite Hag2 by (by apply elem_of_union_r). apply Hag1. by apply elem_of_union_r. }
    assert (∀ y, y ∈ fends wa → ha' y = ha y) as Hwa.
    { intros y Hy. rewrite Hagw by (apply elem_of_fchans; eauto). apply Hag1. apply elem_of_union_l. by apply Hlv. }
    assert (∀ y y', y ∈ dom Ψa → ech y' ∈ Ca → ech (ha y) ≠ ech (ha y')) as Hmix.
    { intros y y' Hy Hy' E. assert (ech y' = ech y) as Ec.
      { apply HrX; [done|by apply chans_mproj|]. by rewrite <-!(ech_gch ha _ Hha), E. }
      apply (Hsf (ech y)); [by apply chans_mproj|by rewrite <-Ec]. }
    (* the two kinds of arriving ends *)
    assert (∀ u, u ∈ fends wb → (edual u ∈ dom Ψm ∨ edual u ∈ fends wb) →
      (∃ y, y ∈ fends wa ∧ ech y ∈ Ca ∧ ha' u = ha y) ∨
      (∃ y, y ∈ fends wa ∧ y ∈ dom Ψa ∧ ha' u = ha y ∧
         ech (ha y) ∈ q.1 ∧ ech (ha y) ∉ cimg ha (Ca, Ma) ∧ ech (ha y) ∉ cimg hb qb)) as Hkind.
    { intros u Hu Hdu. destruct (Hpre u Hu) as (y & Hy & Ey).
      destruct (send_fends κ N _ _ _ _ _ _ y Ho Hy) as [[Hya _]|Hyq]; [|left; by exists y].
      right.
      assert (∃ a', a' ∈ dom Ψa ∧ ha a' = edual (ha y)) as (a' & Ha' & Ea').
      { destruct Hdu as [Hdu|Hdu].
        - destruct (send_dom' κ N _ _ _ _ _ _ _ Ho Hdu) as [Hdu'|[Hdu1 Hdu2]].
          + exists (edual u). split; [done|]. rewrite <-HXa by (by apply chans_mproj). by rewrite Hha', Ey.
          + exfalso. apply (Hmix y (edual u) Hya Hdu2). rewrite edual_edual in Hdu1.
            rewrite Hha, <-(Hwa u Hdu1), Ey, ech_edual. done.
        - destruct (Hpre (edual u) Hdu) as (y' & Hy' & Ey'). rewrite Hha', Ey in Ey'.
          destruct (send_fends κ N _ _ _ _ _ _ y' Ho Hy') as [[Hya' _]|Hyq'].
          + exists y'. split; [done|]. by rewrite <-Ey'.
          + exfalso. apply (Hmix y y' Hya Hyq'). by rewrite <-Ey', ech_edual. }
      destruct (pair_a_cut N ha hb Ψa Ψb Ψs (Ca, Ma) qb q y a' Hc Hya Ha' Ea') as (H1 & H2 & H3).
      exists y. split_and!; done. }
    split_and!.
    - intros c c' Hc1 Hc2 E. destruct (HKa c Hc1) as (u & Hu & -> & Hdu).
      apply elem_of_union in Hc2 as [Hc2|Hc2].
      + exfalso. simpl in Hc2. apply elem_of_difference in Hc2 as [Hc2 Hn].
        assert (ha' (EPos c') = g (EPos c')) as Ec1 by (apply Hag2; apply elem_of_union_l, live_l; simpl; set_solver).
        assert (g (EPos c') = ha (EPos c')) as Ec2 by (apply Hag1; apply elem_of_union_l, live_l; simpl; done).
        assert (gch ha' c' = gch ha c') as Ec' by (unfold gch; by rewrite Ec1, Ec2).
        rewrite Ec', <-(ech_gch ha' u Hha') in E.
        destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(y & _ & _ & Ey & _ & N1 & _)].
        * rewrite Ey, (ech_gch ha y Hha) in E. assert (ech y = c') as <- by (apply Hra; [done|done|done]).
          apply Hn. apply elem_of_fchans. eauto.
        * apply N1. rewrite <-Ey, E. by apply elem_of_map_2.
      + destruct (HKa c' Hc2) as (u' & Hu' & -> & _). rewrite <-!(ech_gch ha' _ Hha') in E.
        destruct (ech_pair_eq (ha' u) (ha' u') (eq_sym E)) as [E'|E'].
        * by rewrite (Hinjw u u' Hu Hu' (eq_sym E')).
        * destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(y & Hy & Hya & Ey & _ & N1 & _)].
          -- assert (u' = edual u) as -> by (apply (HB u' u Hu' (or_introl Hu)); [rewrite Ey, (ech_gch ha y Hha); by apply elem_of_map_2|done]).
             by rewrite ech_edual.
          -- destruct Hdu as [Hdu|Hdu].
             ++ destruct (send_dom' κ N _ _ _ _ _ _ _ Ho Hdu) as [Hdu'|[Hdu1 Hdu2]].
                ** exfalso. destruct (Hpre u' Hu') as (y' & Hy' & Ey'). rewrite E', Ey in Ey'.
                   assert (ha (edual u) = ha y') as Ea.
                   { rewrite <-HXa by (by apply chans_mproj). rewrite Hha', Ey. exact Ey'. }
                   destruct (send_fends κ N _ _ _ _ _ _ y' Ho Hy') as [[Hya' _]|Hyq'].
                   --- assert (edual u = y') as Eu.
                       { apply elem_of_dom in Hdu' as [v1 Hv1]. apply elem_of_dom in Hya' as [v2 Hv2]. by apply (Hka _ _ v1 v2). }
                       apply (send_gone κ N _ _ _ _ _ _ y' Ho Hy'); [|by rewrite <-Eu].
                       intros Hq. apply (Hsf (ech y')); [by apply chans_mproj|done].
                   --- apply (Hmix y y' Hya Hyq'). by rewrite <-Ey', ech_edual.
                ** exfalso. apply N1. rewrite edual_edual in Hdu1. rewrite ech_edual in Hdu2.
                   rewrite <-Ey, (Hwa u Hdu1), (ech_gch ha u Hha). by apply elem_of_map_2.
             ++ assert (edual u = u') as Eu by (apply Hinjw; [done|done|by rewrite Hha', E']).
                by rewrite <-Eu, ech_edual.
    - intros c (c0 & -> & Hc0)%elem_of_map. rewrite Eq1. destruct (HKa c0 Hc0) as (u & Hu & -> & Hdu).
      rewrite <-(ech_gch ha' u Hha').
      destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(y & _ & _ & Ey & H1 & _)]; rewrite Ey; [|done].
      rewrite (ech_gch ha y Hha). apply HCa. by apply elem_of_map_2.
    - intros c Hc1 Hc2. apply elem_of_map in Hc1 as (c0 & -> & Hc0). destruct (HKa c0 Hc0) as (u & Hu & -> & Hdu).
      rewrite <-(ech_gch ha' u Hha') in Hc2.
      destruct (Hkind u Hu Hdu) as [(y & Hy & Hyq & Ey)|(y & _ & _ & Ey & _ & _ & N2)]; rewrite Ey in Hc2; [|done].
      rewrite (ech_gch ha y Hha) in Hc2. apply (Hab (gch ha (ech y))); [by apply elem_of_map_2|done].
  Qed.

  (** A message on a fused pair ([MTwo], σ1 a send). *)
  Lemma jinv_two_msg Ψ W ha hb g ha' Ψa Ψb Ψm qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q' → dcomm g → dcomm ha' →
    istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
    smap ha' (SRecv ob wb) = sdual_lbl (smap g (SSend oa wa)) →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
    (∀ u, ech u ∈ fchans wa → ha' u = g u) →
    ((∀ y y', y ∈ fends wa → y' ∈ fends wa → g y = g y' → y = y') →
       ∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
    (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
       ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
    Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
    istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
    ∃ Ψa' Ka, ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka ∧
      jinv N Ψ ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB Ho Hob HS Hst.
    destruct (two_msg_of κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S'
      Hc Hcs Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB Ho Hob HS Hst) as (Ψa' & Ka & Ψs' & Ho' & Hc' & Hle').
    exists Ψa', Ka. split; [done|]. exists Ψs'.
    assert (∀ u, u ∈ fends wa → ech u ∈ live qa) as Hlv.
    { intros u Hu. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. by exists u. }
    assert (∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') as Hinjw.
    { apply HA. intros y y' Hy Hy' E. apply (send_inj κ N ha hb Ψa Ψb Ψs Ψm W qa qb q qm i oa wa Hc Hcs Hst1 Ho y y' Hy Hy').
      rewrite <-!Hag1; [done| |]; apply elem_of_union_l; by apply Hlv. }
    simpl in Hsm. injection Hsm as _ Ew.
    pose proof (cgrow_two Ψs Ψm Ψa' W Ka ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob wa wb
      Hc Hcs Hg Hha' Hst1 Hst2 Ew Hag1 Hag2 Hagw Hinjw HB Ho Ho' Hst) as HG.
    destruct (jinv_grow N Ψs' ha' hb Ψa' Ψb qa' qb q' Ka Hc' Hcs' HG) as [H1 H2]. split_and!; [done|done|by eapply mle_trans].
  Qed.

  (** F2: the payload environments of the messages. Across the cut, side
      b reads side a's, renamed. *)
  Lemma jinv_cross_msg_x Ψ W ha hb ha' hb' Ψa Ψb Ψa' qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xa :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb' qa' qb' q' → dcomm ha' → dcomm hb' →
    istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
    smap hb' (SRecv ob wb) = sdual_lbl (smap ha' (SSend oa wa)) →
    recvx (chans_of (mproj Ψb)) hb hb' (EvOffer j (SRecv ob wb)) →
    ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ Xa →
    Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
    istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
    ∃ Ψb' Kb Xb, ooffer_x κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb Xb ∧
      jinv N Ψ ha' hb' Ψa' Ψb' qa' (qb'.1 ∪ Kb, qb'.2) q' ∧
      ∀ u en, Xa !! u = Some en → ∃ y, hb' y = ha' u ∧ Xb !! y = Some en.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hhb' Hsta Hstb Haga Hagb Hsm Hrx HoX Hob HS Hst.
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
    simpl in Hsm. injection Hsm as Eob Ew.
    assert (∀ y, y ∈ fends wa → ech y ∈ live qa) as Hlv.
    { intros u Hu. apply (offer_send_live _ _ _ _ _ Hsta). apply elem_of_fchans. by exists u. }
    destruct (cut_cross_msg_x κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xa
      Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Eob Ew (proj1 (Hrx j ob wb eq_refl))) as (Ψb' & Kb & Ψs' & Xb & HobX & Hc' & Hle' & Hfl);
      [exact (cross_R2 κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q j oa wa ob wb Hc Hcs Ho Haga Hagb Hlv Ew Hrx)|done..|].
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HobX) as Hob'.
    exists Ψb', Kb, Xb. split; [done|]. split; [|done]. exists Ψs'. split_and!; [done| |by eapply mle_trans].
    pose proof (cgrow_cross Ψs Ψa' Ψb' W Kb ha hb ha' hb' Ψa Ψb qa qb q qa' qb' q' i j oa ob wa wb
      Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Ew (proj1 (Hrx j ob wb eq_refl)) Ho Hob' Hst) as HG.
    apply csplit_sym.
    destruct (jinv_grow N Ψs' hb' ha' Ψb' Ψa' qb' qa' q' Kb (cutinv_sym _ _ _ _ _ _ _ _ _ Hc') (csplit_sym _ _ _ _ _ Hcs') HG)
      as [_ H2]. done.
  Qed.

  (** On a fused pair, side a reads its own payload environment back. *)
  Lemma jinv_two_msg_x Ψ W ha hb g ha' Ψa Ψb Ψm qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q' → dcomm g → dcomm ha' →
    istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
    smap ha' (SRecv ob wb) = sdual_lbl (smap g (SSend oa wa)) →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
    (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) → ha' o = g o) →
    (∀ u, ech u ∈ fchans wa → ha' u = g u) →
    ((∀ y y', y ∈ fends wa → y' ∈ fends wa → g y = g y' → y = y') →
       ∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
    (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ qa.1 ∪ chans_of (mproj Ψa)) →
       ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
    ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ Xs →
    Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
    istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
    ∃ Ψa' Ka Xr, ooffer_x κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka Xr ∧
      jinv N Ψ ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb q' ∧
      ∀ u en, Xs !! u = Some en → ∃ y, ha' y = g u ∧ Xr !! y = Some en.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB HoX Hob HS Hst.
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho.
    destruct (two_msg_of_x κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs
      Hc Hcs Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB HoX Hob HS Hst) as (Ψa' & Ka & Ψs' & Xr & HoX' & Hc' & Hle' & Hfl).
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX') as Ho'.
    exists Ψa', Ka, Xr. split; [done|]. split; [|done]. exists Ψs'.
    assert (∀ u, u ∈ fends wa → ech u ∈ live qa) as Hlv.
    { intros u Hu. apply (offer_send_live _ _ _ _ _ Hst1). apply elem_of_fchans. by exists u. }
    assert (∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') as Hinjw.
    { apply HA. intros y y' Hy Hy' E. apply (send_inj κ N ha hb Ψa Ψb Ψs Ψm W qa qb q qm i oa wa Hc Hcs Hst1 Ho y y' Hy Hy').
      rewrite <-!Hag1; [done| |]; apply elem_of_union_l; by apply Hlv. }
    simpl in Hsm. injection Hsm as _ Ew.
    pose proof (cgrow_two Ψs Ψm Ψa' W Ka ha hb g ha' Ψa Ψb qa qb q qm qa' q' i j oa ob wa wb
      Hc Hcs Hg Hha' Hst1 Hst2 Ew Hag1 Hag2 Hagw Hinjw HB Ho Ho' Hst) as HG.
    destruct (jinv_grow N Ψs' ha' hb Ψa' Ψb qa' qb q' Ka Hc' Hcs' HG) as [H1 H2]. split_and!; [done|done|by eapply mle_trans].
  Qed.

  (** From the outside, side a reads the composite's arriving entries. *)
  Lemma jinv_recv_out_a_x Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa X :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb (q''.1 ∪ K, q''.2) → dcomm ha' →
    istep qa (EvOffer i (SRecv oa wa)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    oa ∈ dom Ψa → recvx (chans_of (mproj Ψa)) ha ha' (EvOffer i (SRecv oa wa)) →
    istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
    ooffer_x κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K X →
    ∃ Ψa' Ka Xa, ooffer_x κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka Xa ∧
      jinv N Ψ' ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2) ∧
      (∀ u en, Xa !! u = Some en → X !! ha' u = Some en) ∧ (∀ o en, X !! o = Some en → ∃ u, ha' u = o ∧ Xa !! u = Some en).
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hag Hoa Hrx Hst' HoX.
    destruct (ooffer_x_mle_down_recv κ N q.1 (ha' oa) (emap ha' wa) Ψs Ψ W Ψ' W' K X Hle HoX) as (Ψs' & HoX' & Hle').
    pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX') as Ho'.
    destruct (cut_recv_out_a_x κ N ha hb ha' Ψa Ψb Ψs Ψs' W W' K qa qb q qa' q'' i oa wa X Hc Hcs Hha' Hst Hag Hoa)
      as (Ψa' & Ka & Xa & Hoa' & Hc' & Hf1 & Hf2); [exact (proj1 (Hrx i oa wa eq_refl))| |exact Hst'|exact HoX'|].
    - apply (recv_R2 N ha hb ha' Ψa Ψb Ψs qa qb q i oa wa Hc Hcs Hrx Hag).
      exact (recv_fresh κ N q.1 _ ha' wa Ψs W Ψs' W' K Ho').
    - exists Ψa', Ka, Xa. split; [done|]. split; [|done]. exists Ψs'.
      pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ Hoa') as Hoa1.
      pose proof (ooffer_x_ooffer _ _ _ _ _ _ _ _ _ _ HoX) as Ho1.
      assert (cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Ka) as HG.
      { apply (cgrow_recv_out Ψ Ψ' Ψs W W' K Ka ha hb ha' Ψa Ψa' Ψb qa qb q qa' q'' i oa wa Hc Hcs Hle Hha' Hst); [|exact (proj1 (Hrx i oa wa eq_refl))|done|done].
        intros o Hoo. apply Hag. apply elem_of_union in Hoo as [Hoo|Hoo]; [apply elem_of_union_l, live_l, Hoo|by apply elem_of_union_r]. }
      destruct (jinv_grow N Ψs' ha' hb Ψa' Ψb qa' qb _ Ka Hc' Hcs' HG) as [H1 H2]. split_and!; done.
  Qed.

  (* CASES-CONTINUE *)
End cases.

(** ** One composite position: an offer of the environment *)

(** The subjects of an offer of a component in P are interface ends (the
    Q clauses look them up). *)
Lemma pm_offer_dom κ N W Ψ T q i σ q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i σ) q' → sends σ ⊆ dom Ψ.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & Hs & Hr & Hc & Hsl & Hb & Hl).
  destruct σ as [o v|o v|o|o b|o b|os]; simpl.
  - destruct (Hs q i o v q' eq_refl Hst) as (S0 & x & fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
    apply singleton_subseteq_l. by eapply elem_of_dom_2.
  - destruct (Hr q i o v q' eq_refl Hst) as (S0 & x & fm & _ & _ & _ & H & _).
    apply singleton_subseteq_l. by eapply elem_of_dom_2.
  - destruct (Hc q i o q' eq_refl Hst) as (S0 & x & fm & H & _).
    apply singleton_subseteq_l. by eapply elem_of_dom_2.
  - destruct (Hsl q i o b q' eq_refl Hst) as (S0 & x & fm & S1 & S2 & H & _).
    apply singleton_subseteq_l. by eapply elem_of_dom_2.
  - destruct (Hb q i o b q' eq_refl Hst) as (S0 & x & fm & S1 & S2 & H & _).
    apply singleton_subseteq_l. by eapply elem_of_dom_2.
  - destruct (Hl q i os q' eq_refl Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & _ & H1 & H2 & _).
    apply union_subseteq; split; apply singleton_subseteq_l; by eapply elem_of_dom_2.
Qed.

(** A sent end of a component in P is an interface end or an end of a
    restricted channel (Q-Send, [Vm_exact]). *)
Lemma pm_send_fends κ N W Ψ T q i o v q' y :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SSend o v)) q' → y ∈ fends v →
  y ∈ dom Ψ ∨ ech y ∈ q.1.
Proof.
  intros HP Hst Hy.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & Hs & _).
  destruct (Hs q i o v q' eq_refl Hst)
    as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & HΨo & HS & Hvr & Hdel & HΘ & Hss & Hpo & Hpe & _ & HV & _).
  assert (dom Ψout = fends v) as Ed.
  { destruct HV as [HV0 HV1]. destruct (decide (c_give κ = 0)) as [Hc|Hc].
    - exact (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV0 Hc)).
    - exact (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV1 Hc ozero (onat_lt 0 1 ltac:(lia)) (or_intror eq_refl))). }
  rewrite <-Ed, <-dom_mproj, Hpo, dom_union_L, dom_mproj in Hy. apply elem_of_union in Hy as [Hy|Hy].
  - left. assert (y ∈ dom (delete o Ψ)) as Hy' by (rewrite Hdel, dom_union_L; set_solver).
    rewrite dom_delete_L in Hy'. set_solver.
  - right. apply HΘ in Hy. destruct Hy as [_ Hy]. exact Hy.
Qed.

(** The redexes of a component in P act on restricted channels and on
    channels of its interface, and so do its offered values. *)
Lemma pm_sact κ N W Ψ T q :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → q.1 ## chans_of (mproj Ψ) → sact q (chans_of (mproj Ψ)).
Proof.
  intros HP Hfr i e σ e' Hi Hs. destruct q as [C M]. simpl in Hi, Hfr |- *.
  destruct (decide (subjs σ ## C)) as [Hd|Hnd].
  - pose proof (p_act_session C M i e σ e' Hi Hs Hd) as Hst.
    pose proof (pm_offer_dom κ N W Ψ T (C, M) i σ _ HP Hst) as Hsd.
    split.
    + rewrite subjs_sends'. intros c (o & -> & Ho)%elem_of_map. apply elem_of_union_r, chans_mproj, Hsd, Ho.
    + intros _. destruct σ as [o v| | | | |]; simpl; try apply empty_subseteq.
      intros c (y & Hy & <-)%elem_of_fchans.
      destruct (pm_send_fends κ N W Ψ T (C, M) i o v _ y HP Hst Hy) as [H|H];
        [apply elem_of_union_r, chans_mproj, H|by apply elem_of_union_l].
  - split; [|intros Hd; by exfalso].
    assert (∀ o, subjs σ = {[ech o]} → subjs σ ⊆ C ∪ chans_of (mproj Ψ)) as Hone.
    { intros o Eo. rewrite Eo in Hnd |- *. intros c ->%elem_of_singleton. apply elem_of_union_l.
      destruct (decide (ech o ∈ C)); [done|]. exfalso. apply Hnd. intros c ->%elem_of_singleton. done. }
    destruct σ as [o v|o v|o|o b|o b|os]; try (by apply (Hone o)).
    destruct (tstep_link_shape e os e' Hs) as (o1 & o2 & ->).
    destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase (C, M)) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
      as (_ & _ & Ht & _).
    assert (∀ a1 a2, ({[a1]} ∪ {[a2]} : gset cend) = {[o1]} ∪ {[o2]} → ech a1 ∈ C → ech a2 ∈ C ∪ chans_of (mproj Ψ)) as Hmh.
    { intros a1 a2 Ea H1. rewrite <-Ea in Hs.
      pose proof (p_act_link C M i e a1 a2 e' Hi Hs H1) as Hst.
      assert ((C ∖ {[ech a1]}) ## chans_of (mproj Ψ)) as Hdj by (intros c Hc1 Hc2; apply (Hfr c); [set_solver|done]).
      destruct (Ht _ _ _ eq_refl Hst eq_refl Hdj) as (W' & Ψ' & _ & [_ Hmd] & _).
      destruct (Hmd i a1 a2 eq_refl H1) as [H|H]; [apply elem_of_union_r, chans_mproj, H|by apply elem_of_union_l]. }
    simpl. rewrite set_map_union_L, !set_map_singleton_L. simpl in Hnd. rewrite set_map_union_L, !set_map_singleton_L in Hnd.
    destruct (decide (ech o1 ∈ C)) as [H1|H1].
    + pose proof (Hmh o1 o2 eq_refl H1). set_solver.
    + destruct (decide (ech o2 ∈ C)) as [H2|H2]; [|exfalso; apply Hnd; set_solver].
      pose proof (Hmh o2 o1 (upair_comm o2 o1) H2). set_solver.
Qed.

(** The images of the channels of a side interface are apart from the
    restricted channels of the other side. *)
Lemma cutinv_xapart N ha hb Ψa Ψb Ψ qa qb q : cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q →
  set_map (gch ha) (chans_of (mproj Ψa)) ## cimg hb qb.
Proof.
  intros [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf] Hcs c Hc1 Hc2. pose proof Hcs as (Hha & _ & _ & _ & _ & _ & _ & HCb & _).
  apply elem_of_map in Hc1 as (c0 & -> & Hc0). apply chans_mproj_inv in Hc0 as (o & -> & Ho).
  apply elem_of_dom in Ho as [en Hen]. rewrite <-(ech_gch ha o Hha) in Hc2.
  assert (cU ha hb Ψa Ψb !! ha o = Some en) as HU by (apply cU_lookup; [done|]; left; by apply gren_lookup).
  destruct (decide (edual (ha o) ∈ dom (cU ha hb Ψa Ψb))) as [Hpr|Hun].
  - destruct (Hcut (ha o) ltac:(by eapply elem_of_dom_2) Hpr) as (_ & _ & N2). done.
  - apply (Hf (ha o)); [rewrite Hi; apply ifilt_dom; split; [by eapply elem_of_dom_2|done]|]. by apply HCb.
Qed.

(** The premises of [csplit_step] at a position of the run invariant with
    both sides in P. *)
Lemma jinv_pre κ N Ta Tb W Ψ ha hb Ψa Ψb qa qb q :
  jinv N Ψ ha hb Ψa Ψb qa qb q →
  (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
  rinjX ha qa (chans_of (mproj Ψa)) ∧ rinjX hb qb (chans_of (mproj Ψb)) ∧
  sact qa (chans_of (mproj Ψa)) ∧ sact qb (chans_of (mproj Ψb)) ∧
  set_map (gch ha) (chans_of (mproj Ψa)) ## cimg hb qb ∧ set_map (gch hb) (chans_of (mproj Ψb)) ## cimg ha qa.
Proof.
  intros HJ HPa HPb. destruct (jinv_rinjX _ _ _ _ _ _ _ _ _ HJ) as [HXa HXb].
  destruct HJ as (Ψs & Hc & Hcs & _).
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs) as Hfa.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs)) as Hfb.
  split_and!; try done.
  - apply (pm_sact κ N W Ψa Ta qa HPa). by symmetry.
  - apply (pm_sact κ N W Ψb Tb qb HPb). by symmetry.
  - by eapply cutinv_xapart.
  - eapply cutinv_xapart; [by apply cutinv_sym|by apply csplit_sym].
Qed.

Lemma evmap_offer_inv g ea i σ : evmap g ea = EvOffer i σ → ∃ σa, ea = EvOffer i σa ∧ σ = smap g σa.
Proof. destruct ea as [| |i' σ']; simpl; try discriminate. intros E. injection E as <- <-. by exists σ'. Qed.

(** The side move of an environment offer. *)
Definition soffer κ N (q : config) (Ψ : menv) (W : world) (i : nat) (σ : slabel) (q' : config) (Ψ' : menv) (W' : world) : Prop :=
  ∃ q0 K, istep q (EvOffer i σ) q0 ∧ q' = (q0.1 ∪ K, q0.2) ∧ ooffer κ N q.1 σ Ψ W Ψ' W' K.

(** An offer at the payload environment X. *)
Definition soffer_x κ N (q : config) (Ψ : menv) (W : world) (i : nat) (σ : slabel) (q' : config) (Ψ' : menv) (W' : world)
    (X : menv) : Prop :=
  ∃ q0 K, istep q (EvOffer i σ) q0 ∧ q' = (q0.1 ∪ K, q0.2) ∧ ooffer_x κ N q.1 σ Ψ W Ψ' W' K X.

Lemma soffer_soffer_x κ N q Ψ W i σ q' Ψ' W' : soffer κ N q Ψ W i σ q' Ψ' W' → ∃ X, soffer_x κ N q Ψ W i σ q' Ψ' W' X.
Proof.
  intros (q0 & K & H1 & H2 & H3). destruct (ooffer_ooffer_x κ N _ _ _ _ _ _ _ H3) as [X HX]. exists X, q0, K. done.
Qed.

Lemma soffer_x_soffer κ N q Ψ W i σ q' Ψ' W' X : soffer_x κ N q Ψ W i σ q' Ψ' W' X → soffer κ N q Ψ W i σ q' Ψ' W'.
Proof. intros (q0 & K & H1 & H2 & H3). exists q0, K. split_and!; [done|done|]. by eapply ooffer_x_ooffer. Qed.

(** An offer other than a message reads no payload environment. *)
Lemma ooffer_x_other κ N C σ Ψ W Ψ' W' K X : (∀ o v, σ ≠ SSend o v) → (∀ o v, σ ≠ SRecv o v) →
  ooffer κ N C σ Ψ W Ψ' W' K → ooffer_x κ N C σ Ψ W Ψ' W' K X.
Proof. intros H1 H2. destruct σ as [o v|o v| | | |]; [by destruct (H1 o v)|by destruct (H2 o v)|done..]. Qed.

Lemma soffer_x_other κ N q Ψ W i σ q' Ψ' W' X : (∀ o v, σ ≠ SSend o v) → (∀ o v, σ ≠ SRecv o v) →
  soffer κ N q Ψ W i σ q' Ψ' W' → soffer_x κ N q Ψ W i σ q' Ψ' W' X.
Proof. intros H1 H2 (q0 & K & Hs & -> & Ho). exists q0, K. split_and!; [done|done|]. by apply ooffer_x_other. Qed.

(** An offer of side a to the environment of the composite. *)
Lemma env_offer_a κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' :
  dcomm hb' →
  jinv N Ψ ha hb Ψa Ψb qa qb q → (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) →
  csplit ha' hb' qa' qb' q'' →
  cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' (EvOffer i σ) →
  istep q (EvOffer i σ) q'' → ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
  ∃ qa1 Ψa' σs, soffer κ N qa Ψa W i σs qa1 Ψa' W' ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb' = qb ∧
    jinv N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2).
Proof.
  intros _ HJ HPa Hcs' Hm Hst Ho Hns.
  destruct Hm as [ea Hsta Hev Ehb -> _ Hagl _ Hrx|? ? ? ? ? ? Hev|? ? ? ? ? Hev|? ? ? ? ? Hev]; try discriminate.
  destruct (evmap_offer_inv _ _ _ _ (eq_sym Hev)) as (σa & -> & ->).
  rewrite (Ehb ltac:(intros ? ? ? ? [=])) in Hcs' |- *.
  pose proof (Hagl ltac:(intros ? ? ? ? [=])) as Hag.
  assert (∀ o v, σa ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (ha' o) (emap ha' v))).
  pose proof (csplit_grow_q _ _ _ _ _ K Hcs') as Hcs''.
  pose proof (pm_offer_dom κ N W Ψa Ta qa i σa qa' HPa Hsta) as Hd.
  assert ({oa & {wa | σa = SRecv oa wa}} + (∀ o v, σa ≠ SRecv o v)) as [[oa [wa ->]]|Hnr'].
  { destruct σa as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
  - destruct (jinv_recv_out_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa HJ Hcs'' (proj1 Hcs') Hsta Hag)
      as (Ψa' & Ka & Hoa & HJ'); [simpl in Hd; set_solver|done|done|done|].
    exists (qa'.1 ∪ Ka, qa'.2), Ψa', (SRecv oa wa). split_and!; [by exists qa', Ka|done|done|done|exact HJ'].
  - destruct (jinv_offer_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i σa HJ Hcs'' (proj1 Hcs') Hsta Hna Hnr'
      Hag Hd Hst Ho) as (Ψa' & Hoa & HJ').
    exists qa', Ψa', σa. split_and!; [|done|done|done|done].
    exists qa', ∅. by rewrite cfg_union_empty.
Qed.

(** An offer of the composite to its environment other than a send is an
    offer of one side, with the side's interface by the environment's
    choice. *)
Theorem jinv_env_offer κ N Ta Tb Ψ Ψ' W W' K ha hb Ψa Ψb qa qb q i σ q'' :
  jinv N Ψ ha hb Ψa Ψb qa qb q →
  (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) → (∀ n, Pm κ (Some N) n W Ψb Tb (erase qb)) →
  istep q (EvOffer i σ) q'' → ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
  ∃ ha' hb' qa' qb' qa1 qb1 Ψa' Ψb' σs, csplit ha' hb' qa' qb' q'' ∧
    ((soffer κ N qa Ψa W i σs qa1 Ψa' W' ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb1 = qb ∧ Ψb' = Ψb ∧
       jinv N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2)) ∨
     (soffer κ N qb Ψb W i σs qb1 Ψb' W' ∧ σ = smap hb' σs ∧ ha' = ha ∧ qa1 = qa ∧ Ψa' = Ψa ∧
       jinv N Ψ' ha hb' Ψa Ψb' qa qb1 (q''.1 ∪ K, q''.2))).
Proof.
  intros HJ HPa HPb Hst Ho Hns.
  destruct (jinv_pre κ N Ta Tb W Ψ ha hb Ψa Ψb qa qb q HJ HPa HPb) as (HXa & HXb & HSa & HSb & HIa & HIb).
  destruct (csplit_step (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb qa qb q (EvOffer i σ) q''
    (jinv_csplit _ _ _ _ _ _ _ _ _ HJ) HXa HXb HSa HSb HIa HIb ltac:(simpl; apply disjoint_empty_l) Hst (evrecv_ooffer _ _ _ _ _ _ _ _ _ _ Ho))
    as (ha' & hb' & qa' & qb' & Hcs' & [Hm|Hm]).
  - destruct (env_offer_a κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' (proj1 (proj2 Hcs')) HJ HPa Hcs' Hm Hst Ho Hns)
      as (qa1 & Ψa' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha', hb, qa', qb, qa1, qb, Ψa', Ψb, σs. split; [done|]. left. split_and!; done.
  - destruct (env_offer_a κ N Tb Ψ Ψ' W W' K hb ha hb' ha' Ψb Ψa qb qa q qb' qa' i σ q'' (proj1 Hcs') (jinv_sym _ _ _ _ _ _ _ _ _ HJ) HPb
      (csplit_sym _ _ _ _ _ Hcs') Hm Hst Ho Hns) as (qb1 & Ψb' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha, hb', qa, qb', qa, qb1, Ψa, Ψb', σs. split; [done|]. right. split_and!; [done..|].
    by apply jinv_sym.
Qed.

(** ** Fresh channels at a composite τ step *)

Lemma istep_evnew_in q ev q' : istep q ev q' → evnew ev ⊆ q'.1.
Proof. inversion 1; subst; simpl; try (match goal with H : beta_lbl _ |- _ => destruct H as [-> | ->] end); simpl; timeout 20 set_solver. Qed.



(** The premise of [csplit_ostep] at a τ step whose new channel is apart
    from the composite interface (the premise of HJτ in [runs_of_inv]). *)
Lemma jinv_evnew N Ψ ha hb Ψa Ψb qa qb q ev q' :
  jinv N Ψ ha hb Ψa Ψb qa qb q → istep q ev q' → q'.1 ## chans_of (mproj Ψ) →
  evnew ev ## set_map (gch ha) (chans_of (mproj Ψa)) ∪ set_map (gch hb) (chans_of (mproj Ψb)).
Proof.
  intros (Ψs & Hc & Hcs & Hle) Hst Hfr c Hc1 Hc2.
  pose proof (istep_evnew _ _ _ Hst) as [Hn1 _].
  pose proof (istep_evnew_in _ _ _ Hst c Hc1) as Hc'.
  pose proof Hcs as (Hha & Hhb & _).
  assert (∀ o, o ∈ dom Ψs → ech o ∉ q'.1) as Hfr'.
  { intros o Ho Hq. apply (Hfr (ech o) Hq). apply chans_mproj. by rewrite <-(mle_dom _ _ Hle). }
  apply elem_of_union in Hc2 as [Hc2|Hc2]; apply elem_of_map in Hc2 as (c0 & -> & Hc0);
    apply chans_mproj_inv in Hc0 as (a & -> & Ha).
  - rewrite <-(ech_gch ha a Hha) in Hc1, Hc'.
    destruct (img_iface_a N ha hb Ψa Ψb Ψs qa qb q a Hc Ha) as [H|H]; [by apply (Hn1 _ Hc1)|by apply (Hfr' _ H)].
  - rewrite <-(ech_gch hb a Hhb) in Hc1, Hc'.
    destruct (img_iface_a N hb ha Ψb Ψa Ψs qb qa q a (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) Ha) as [H|H];
      [by apply (Hn1 _ Hc1)|by apply (Hfr' _ H)].
Qed.

(** The premise of the side policy's totality at a τ step of side a: the
    side's new channel is apart from the side interface. *)
Lemma side_new_fresh N Ψ ha hb ha' Ψa Ψb qa qb q qa' ea :
  jinv N Ψ ha hb Ψa Ψb qa qb q → istep qa ea qa' →
  (∀ o, ech o ∈ qa.1 ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  evnew (evmap ha' ea) ## set_map (gch ha) (chans_of (mproj Ψa)) → qa'.1 ## chans_of (mproj Ψa).
Proof.
  intros (Ψs & Hc & Hcs & Hle) Hst Hag Hn c Hc1 Hc2.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs) as Hsf.
  apply (istep_C_sub _ _ _ Hst) in Hc1. apply elem_of_union in Hc1 as [Hc1|Hc1]; [by apply (Hsf c)|].
  apply (Hn (gch ha' c)).
  - rewrite evnew_evmap. by apply elem_of_map_2.
  - assert (gch ha' c = gch ha c) as -> by (unfold gch; rewrite Hag; [done|]; apply elem_of_union_r; done).
    by apply elem_of_map_2.
Qed.

(** The shape of a receiving end, from the Q clause of P. *)
Lemma pm_recv_shape κ N W Ψ T q i o w q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SRecv o w)) q' →
  ∃ S0 x fm m U S, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SRcv m U) S.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & _ & Hr & _).
  destruct (Hr q i o w q' eq_refl Hst) as (S0 & x & fm & m & U & S & H1 & H2 & _). by exists S0, x, fm, m, U, S.
Qed.

Lemma pm_sel_shape κ N W Ψ T q i o b q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SSel o b)) q' →
  ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & _ & _ & _ & Hs & _).
  destruct (Hs q i o b q' eq_refl Hst) as (S0 & x & fm & S1 & S2 & H1 & H2 & _). by exists S0, x, fm, S1, S2.
Qed.

Lemma pm_bra_shape κ N W Ψ T q i o b q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SBra o b)) q' →
  ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & _ & _ & _ & _ & Hb & _).
  destruct (Hb q i o b q' eq_refl Hst) as (S0 & x & fm & S1 & S2 & H1 & H2 & _). by exists S0, x, fm, S1, S2.
Qed.

(** The link offer of a component in P: its two ends, at dual points, and
    the Q-Link facts. *)
Lemma pm_link_shape κ N W Ψ T q i os q' :
  (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SLink os)) q' →
  ∃ o1 o2 S1 S2 x fm1 fm2, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
    Ψ !! o1 = Some ((S1, x), fm1) ∧ Ψ !! o2 = Some ((S2, pt_dual x), fm2) ∧
    lok N (mctr Ψ) os ∧ plink (mpen Ψ) os.
Proof.
  intros HP Hst.
  destruct (Pm_clauses κ (Some N) (onat 1) W Ψ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _))
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hl).
  destruct (Hl q i os q' eq_refl Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & H1 & H2 & H3 & H4 & _ & [H5 H6] & _).
  by exists o1, o2, S1, S2, x, fm1, fm2.
Qed.

  (* SECTION-CONTINUES *)
