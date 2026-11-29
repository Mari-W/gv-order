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
  assert (∀ u u', ech u ∈ qa.1 → ech u' ∈ live qa → ha u = ha u' → u = u') as Iq.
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
  - apply Iq; [done|by apply Hlv|done].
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
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ live qm ∪ chans_of (mproj Ψa) ∪ live qa) →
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
    + apply elem_of_union_l, elem_of_union_r. by apply chans_mproj.
    + apply elem_of_union_r. by apply (offer_send_live _ _ _ _ _ Hst1).
Qed.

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

Section cases.
  Context (κ : ctable) (N : fuel).

  (** A τ step of side a: the side's choice of interface gives the
      composite's. *)
  Lemma jinv_tau_a Ψ ha hb ha' Ψa Ψa' Ψb qa qb q qa' q' ea :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb q' → dcomm ha' →
    istep qa ea qa' → ev_tau ea →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    istep q (evmap ha' ea) q' → q'.1 ## chans_of (mproj Ψ) →
    ctau (Some N) qa.1 ea Ψa Ψa' →
    ∃ Ψ', ctau (Some N) q.1 (evmap ha' ea) Ψ Ψ' ∧ jinv N Ψ' ha' hb Ψa' Ψb qa' qb q'.
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hτ Hag Hst' Hfr Hct.
    destruct (cut_tau_a N ha hb ha' Ψa Ψa' Ψb Ψs qa qb q qa' q' ea Hc Hcs Hha' Hst Hτ Hag Hst') as (Ψs' & Hct' & Hc');
      [by rewrite (mle_mproj _ _ Hle)|done|].
    destruct (ctau_mle N _ _ _ _ _ Hle Hct') as (Ψ' & HΨ' & Hle').
    exists Ψ'. split; [done|]. by exists Ψs'.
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

  (** The premises of [csplit_grow_a] for the channels a receive of side a
      makes restricted. *)
  Definition cgrow (ha hb : cend → cend) (qa qb q : config) (Z : gset chan) : Prop :=
    Z ⊆ live qa ∧ (∀ c c', c ∈ Z → c' ∈ live qa → gch ha c = gch ha c' → c = c') ∧
    set_map (gch ha) Z ⊆ q.1 ∧ set_map (gch ha) Z ## cimg hb qb ∪ echans (soup (sideM hb qb)).

  Lemma jinv_grow N' Ψ ha hb Ψa Ψb qa qb q Z :
    cutinv N' ha hb Ψa Ψb Ψ (qa.1 ∪ Z, qa.2) qb q → csplit ha hb qa qb q → cgrow ha hb qa qb q Z →
    cutinv N' ha hb Ψa Ψb Ψ (qa.1 ∪ Z, qa.2) qb q ∧ csplit ha hb (qa.1 ∪ Z, qa.2) qb q.
  Proof. intros Hc Hcs (H1 & H2 & H3 & H4). split; [done|]. by apply csplit_grow_a. Qed.

  (** A receive of side a from the outside: the environment's choice of
      interface gives the side's; the side's new restricted channels Ka
      enter the split under [cgrow]. *)
  Lemma jinv_recv_out_a Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa :
    jinv N Ψ ha hb Ψa Ψb qa qb q → csplit ha' hb qa' qb (q''.1 ∪ K, q''.2) → dcomm ha' →
    istep qa (EvOffer i (SRecv oa wa)) qa' →
    (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
    oa ∈ dom Ψa → recvx (chans_of (mproj Ψa)) ha ha' (EvOffer i (SRecv oa wa)) →
    istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
    ooffer κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K →
    ∃ Ψa' Ka, ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka ∧
      (cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Ka → jinv N Ψ' ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2)).
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hst Hag Hoa Hrx Hst' Ho.
    destruct (ooffer_mle_down κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψs Ψ W Ψ' W' K ltac:(intros o' v' E'; discriminate) Hle Ho) as (Ψs' & Ho' & Hle').
    destruct (cut_recv_out_a κ N ha hb ha' Ψa Ψb Ψs Ψs' W W' K qa qb q qa' q'' i oa wa Hc Hcs Hha' Hst Hag Hoa)
      as (Ψa' & Ka & Hoa' & Hc'); [exact (proj1 (Hrx i oa wa eq_refl))| |exact Hst'|exact Ho'|].
    - apply (recv_R2 N ha hb ha' Ψa Ψb Ψs qa qb q i oa wa Hc Hcs Hrx Hag).
      exact (recv_fresh κ N q.1 _ ha' wa Ψs W Ψs' W' K Ho').
    - exists Ψa', Ka. split; [done|]. intros HG. exists Ψs'.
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
    istep qa ea qa' → (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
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
      (cgrow hb' ha' qb' qa' q' Kb → jinv N Ψ ha' hb' Ψa' Ψb' qa' (qb'.1 ∪ Kb, qb'.2) q').
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hha' Hhb' Hsta Hstb Haga Hagb Hsm Hrx Ho Hob HS Hst.
    simpl in Hsm. injection Hsm as Eob Ew.
    assert (∀ y, y ∈ fends wa → ech y ∈ live qa) as Hlv.
    { intros u Hu. apply (offer_send_live _ _ _ _ _ Hsta). apply elem_of_fchans. by exists u. }
    destruct (cut_cross_msg κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S'
      Hc Hcs Hha' Hhb' Hsta Hstb Haga Hagb Eob Ew (proj1 (Hrx j ob wb eq_refl))) as (Ψb' & Kb & Ψs' & Hob' & Hc' & Hle');
      [exact (cross_R2 κ N ha hb ha' hb' Ψa Ψb Ψs Ψa' W qa qb q j oa wa ob wb Hc Hcs Ho Haga Hagb Hlv Ew Hrx)|done..|].
    exists Ψb', Kb. split; [done|]. intros HG. exists Ψs'. split_and!; [done| |by eapply mle_trans].
    apply csplit_sym.
    destruct (jinv_grow N Ψs' hb' ha' Ψb' Ψa' qb' qa' q' Kb (cutinv_sym _ _ _ _ _ _ _ _ _ Hc') (csplit_sym _ _ _ _ _ Hcs') HG)
      as [_ H2]. done.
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
    (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ ech y ∈ live qm ∪ chans_of (mproj Ψa) ∪ live qa) →
       ech (ha' y) ∈ cimg ha qa → ha' u = edual (ha' y) → u = edual y) →
    ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
    Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
    istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
    ∃ Ψa' Ka, ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka ∧
      (cgrow ha' hb qa' qb q' Ka → jinv N Ψ ha' hb Ψa' Ψb (qa'.1 ∪ Ka, qa'.2) qb q').
  Proof.
    intros (Ψs & Hc & Hcs & Hle) Hcs' Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB Ho Hob HS Hst.
    destruct (two_msg_of κ N ha hb g ha' Ψa Ψb Ψs Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S'
      Hc Hcs Hg Hha' Hst1 Hst2 Hsm Hag1 Hag2 Hagw HA HB Ho Hob HS Hst) as (Ψa' & Ka & Ψs' & Ho' & Hc' & Hle').
    exists Ψa', Ka. split; [done|]. intros HG. exists Ψs'.
    destruct (jinv_grow N Ψs' ha' hb Ψa' Ψb qa' qb q' Ka Hc' Hcs' HG) as [H1 H2]. split_and!; [done|done|by eapply mle_trans].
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

Lemma evmap_offer_inv g ea i σ : evmap g ea = EvOffer i σ → ∃ σa, ea = EvOffer i σa ∧ σ = smap g σa.
Proof. destruct ea as [| |i' σ']; simpl; try discriminate. intros E. injection E as <- <-. by exists σ'. Qed.

(** The side move of an environment offer. *)
Definition soffer κ N (q : config) (Ψ : menv) (W : world) (i : nat) (σ : slabel) (q' : config) (Ψ' : menv) (W' : world) : Prop :=
  ∃ q0 K, istep q (EvOffer i σ) q0 ∧ q' = (q0.1 ∪ K, q0.2) ∧ ooffer κ N q.1 σ Ψ W Ψ' W' K.

(** An offer of side a to the environment of the composite. *)
Lemma env_offer_a κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' :
  jinv N Ψ ha hb Ψa Ψb qa qb q → (∀ n, Pm κ (Some N) n W Ψa Ta (erase qa)) →
  csplit ha' hb' qa' qb' q'' →
  cmove (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb ha' hb' qa qb qa' qb' (EvOffer i σ) →
  istep q (EvOffer i σ) q'' → ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
  ∃ qa1 Ψa' σs, soffer κ N qa Ψa W i σs qa1 Ψa' W' ∧ σ = smap ha' σs ∧ hb' = hb ∧ qb' = qb ∧
    ((∀ Z, qa1 = (qa'.1 ∪ Z, qa'.2) → cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Z) →
     jinv N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2)).
Proof.
  intros HJ HPa Hcs' Hm Hst Ho Hns.
  destruct Hm as [ea Hsta Hev -> -> Hag Hrx|? ? ? ? ? ? Hev|? ? ? ? ? Hev|? ? ? ? ? Hev]; try discriminate.
  destruct (evmap_offer_inv _ _ _ _ (eq_sym Hev)) as (σa & -> & ->).
  assert (∀ o v, σa ≠ SSend o v) as Hna by (intros o v ->; by apply (Hns (ha' o) (emap ha' v))).
  pose proof (csplit_grow_q _ _ _ _ _ K Hcs') as Hcs''.
  pose proof (pm_offer_dom κ N W Ψa Ta qa i σa qa' HPa Hsta) as Hd.
  assert ({oa & {wa | σa = SRecv oa wa}} + (∀ o v, σa ≠ SRecv o v)) as [[oa [wa ->]]|Hnr'].
  { destruct σa as [o v|o v|o|o b|o b|os]; [right; intros ? ? ?; discriminate|left; eauto|right; intros ? ? ?; discriminate..]. }
  - destruct (jinv_recv_out_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i oa wa HJ Hcs'' (proj1 Hcs') Hsta Hag)
      as (Ψa' & Ka & Hoa & HJ'); [simpl in Hd; set_solver|done|done|done|].
    exists (qa'.1 ∪ Ka, qa'.2), Ψa', (SRecv oa wa). split_and!; [by exists qa', Ka|done|done|done|].
    intros HG. apply HJ'. by apply HG.
  - destruct (jinv_offer_a κ N Ψ Ψ' W W' K ha hb ha' Ψa Ψb qa qb q qa' q'' i σa HJ Hcs'' (proj1 Hcs') Hsta Hna Hnr'
      Hag Hd Hst Ho) as (Ψa' & Hoa & HJ').
    exists qa', Ψa', σa. split_and!; [|done|done|done|by intros _].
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
      ((∀ Z, qa1 = (qa'.1 ∪ Z, qa'.2) → cgrow ha' hb qa' qb (q''.1 ∪ K, q''.2) Z) →
       jinv N Ψ' ha' hb Ψa' Ψb qa1 qb (q''.1 ∪ K, q''.2))) ∨
     (soffer κ N qb Ψb W i σs qb1 Ψb' W' ∧ σ = smap hb' σs ∧ ha' = ha ∧ qa1 = qa ∧ Ψa' = Ψa ∧
      ((∀ Z, qb1 = (qb'.1 ∪ Z, qb'.2) → cgrow hb' ha qb' qa (q''.1 ∪ K, q''.2) Z) →
       jinv N Ψ' ha hb' Ψa Ψb' qa qb1 (q''.1 ∪ K, q''.2)))).
Proof.
  intros HJ HPa HPb Hst Ho Hns.
  destruct (jinv_rinjX _ _ _ _ _ _ _ _ _ HJ) as [HXa HXb].
  destruct (csplit_step (chans_of (mproj Ψa)) (chans_of (mproj Ψb)) ha hb qa qb q (EvOffer i σ) q''
    (jinv_csplit _ _ _ _ _ _ _ _ _ HJ) HXa HXb ltac:(simpl; apply disjoint_empty_l) Hst (evrecv_ooffer _ _ _ _ _ _ _ _ _ _ Ho))
    as (ha' & hb' & qa' & qb' & Hcs' & [Hm|Hm]).
  - destruct (env_offer_a κ N Ta Ψ Ψ' W W' K ha hb ha' hb' Ψa Ψb qa qb q qa' qb' i σ q'' HJ HPa Hcs' Hm Hst Ho Hns)
      as (qa1 & Ψa' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha', hb, qa', qb, qa1, qb, Ψa', Ψb, σs. split; [done|]. left. split_and!; done.
  - destruct (env_offer_a κ N Tb Ψ Ψ' W W' K hb ha hb' ha' Ψb Ψa qb qa q qb' qa' i σ q'' (jinv_sym _ _ _ _ _ _ _ _ _ HJ) HPb
      (csplit_sym _ _ _ _ _ Hcs') Hm Hst Ho Hns) as (qb1 & Ψb' & σs & Hso & Eσ & -> & -> & HJ').
    exists ha, hb', qa, qb', qa, qb1, Ψa, Ψb', σs. split; [done|]. right. split_and!; [done..|].
    intros HG. apply jinv_sym. by apply HJ'.
Qed.

(** ** Fresh channels at a composite τ step *)

Lemma istep_evnew_in q ev q' : istep q ev q' → evnew ev ⊆ q'.1.
Proof. inversion 1; subst; simpl; try (match goal with H : beta_lbl _ |- _ => destruct H as [-> | ->] end); simpl; timeout 20 set_solver. Qed.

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
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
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
