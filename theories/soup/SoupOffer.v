(** * The soup across an offer (P_LF v2, stage 3)

    An offer of thread i on an end of the interface Σ. A select or a
    branch moves the end to its new protocol and point and sets its
    counter back to its tickets, after the actor ticks its other ends
    ([osoup_act]). A close removes the end, an offer link removes two.
    A send and a receive are in soup/SoupOfferMsg.v. The interface follows
    the same update at its entry. *)

From stdpp Require Import relations.
From GV Require Export soup.OSoupLink.

Section ooffer.
  Context (N : nat) (η : iann) (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  Local Lemma dA0 : dom A = dom K.
  Proof. exact (o_dA _ _ _ _ _ _ _ _ _ _ _ _ Hs). Qed.

  (** An end held by thread i whose channel is not restricted is an end of Σ. *)
  Lemma oheld_sig o : o ∈ dom K → ech o ∉ C → o ∈ dom Σ.
  Proof. intros Ho Hc. by destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o Ho). Qed.

  (** The entry of an end in the environment of its holder. *)
  Lemma oheld_entry i o sx fm : kenv A K i !! o = Some (sx, fm) →
    ∃ h, K !! o = Some h ∧ h.(h_th) = i ∧ A !! o = Some sx ∧ hctr h = fm.
  Proof.
    intros H. apply lookup_kenv in H as [H1 H2]. apply lookup_kres in H1 as [H1 (h & Hh & Ht)].
    apply lookup_ctrs in H2 as (h' & Hh' & _ & <-). rewrite Hh in Hh'. injection Hh' as <-. eauto.
  Qed.

  (** An action of thread i on the interface end o: o takes the entry v,
      its counter goes back to its tickets, the other ends of i tick. *)
  Lemma osoup_act i e' o h v :
    K !! o = Some h → h.(h_th) = i → ech o ∉ C → is_Some (Mq !! i) →
    Em live (Some (Some N)) lv W (<[o := (v, (h.(h_cap), h.(h_cap)))]> (mtick (kenv A K i))) (U i) ∅ None e' →
    soup_invk N η lv W (<[o := v]> Σ) T
      (LFState (C, <[i := e']> Mq) (kact o i v.2 (ktick i i ∅ K)) Ws) (<[o := v]> A) U.
  Proof.
    intros Ho Hi Hc [e He] HE. pose proof dA0 as Hd.
    assert (HoΣ : o ∈ dom Σ) by (apply oheld_sig; [by eapply elem_of_dom_2|done]).
    set (K0 := ktick i i ∅ K).
    assert (HK0 : K0 !! o = Some (htick h)).
    { unfold K0, ktick. rewrite lookup_kmod, Ho. simpl. rewrite decide_True; [done|]. split; [by left|set_solver]. }
    assert (Hcap : kcap K0 o = h.(h_cap)) by (rewrite (kcap_lookup _ _ _ HK0); done).
    unfold kact. rewrite Hcap.
    assert (HdK0 : dom K0 = dom K) by (unfold K0, ktick; by rewrite dom_kmod).
    assert (HdK : dom (<[o := Hold i v.2 h.(h_cap) h.(h_cap)]> K0) = dom K).
    { rewrite dom_insert_L, HdK0. apply elem_of_dom_2 in Ho. set_solver. }
    assert (HdA : dom (<[o := v]> A) = dom (<[o := Hold i v.2 h.(h_cap) h.(h_cap)]> K0)).
    { rewrite HdK, dom_insert_L, Hd. apply elem_of_dom_2 in Ho. set_solver. }
    assert (Hnot : ∀ t, t ≠ i → (¬ ∃ h', K !! o = Some h' ∧ h'.(h_th) = t)).
    { intros t Ht (h' & Hh' & Ht'). rewrite Ho in Hh'. injection Hh' as <-. congruence. }
    assert (Hcm : ∀ o0, ech o0 ∈ C → o ≠ o0) by (intros o0 H0 <-; done).
    constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
      + rewrite (kenv_of _ _ i (<[o := (v, (h.(h_cap), h.(h_cap)))]> (mtick (kenv A K i)))); [exact HE|exact HdA| |].
        * rewrite mproj_insert, mproj_mtick, (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs). rewrite kres_insert. simpl.
          rewrite decide_True by done. unfold K0. by rewrite kres_ktick_same.
        * rewrite mctr_insert, mctr_mtick, (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs). rewrite ctrs_insert. simpl.
          rewrite decide_True by done. unfold K0. by rewrite ctrs_ktick_self.
      + rewrite (kenv_same' K A).
        * eapply Em_down; [|exact (os_rel _ _ _ _ _ _ _ _ _ Hs t e1 He1)]. by apply olt_ole.
        * rewrite kres_insert. simpl. rewrite decide_False by done. unfold K0. rewrite kres_ktick_same.
          apply delete_id. apply lookup_kres_None. right. by apply Hnot.
        * rewrite ctrs_insert. simpl. rewrite decide_False by done. unfold K0. rewrite ctrs_ktick_other by done.
          apply delete_id. apply lookup_ctrs_None. by apply Hnot.
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]];
        [exact (os_ty _ _ _ _ _ _ _ _ _ Hs i e He)|exact (os_ty _ _ _ _ _ _ _ _ _ Hs t e1 He1)].
    - rewrite !fmap_insert. simpl. f_equal. apply map_eq. intros o0. rewrite !lookup_fmap. unfold K0, ktick.
      rewrite lookup_kmod. pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp.
      rewrite Hp. destruct (K !! o0); simpl; [|done]. by case_decide.
    - intros o0 h0 Ho0. rewrite lookup_insert_is_Some'. apply lookup_insert_Some in Ho0 as [[<- <-]|[_ Ho0]];
        [by left|]. unfold K0, ktick in Ho0. rewrite lookup_kmod in Ho0. apply fmap_Some in Ho0 as (h1 & Ho1 & ->).
      case_decide; simpl; (destruct (decide (i = h1.(h_th))); [by left|right; exact (os_owner _ _ _ _ _ _ _ _ _ Hs o0 h1 Ho1)]).
    - intros o0 Ho0. rewrite HdK in Ho0. rewrite dom_insert_L.
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o0 Ho0) as [|H0]; [by left|right; set_solver].
    - intros o0 Ho0 Hc0. rewrite HdK in Ho0 |- *. exact (os_pair _ _ _ _ _ _ _ _ _ Hs o0 Ho0 Hc0).
    - intros o0 S x S' x' H1 H2 Hc0.
      rewrite lookup_insert_ne in H1 by (by apply Hcm).
      rewrite lookup_insert_ne in H2 by (apply Hcm; by rewrite ech_edual).
      exact (os_sdual _ _ _ _ _ _ _ _ _ Hs o0 S x S' x' H1 H2 Hc0).
    - intros o0 P x P' x' H1 H2 Hc0.
      rewrite lookup_insert_ne in H1 by (by apply Hcm).
      rewrite lookup_insert_ne in H2 by (apply Hcm; by rewrite ech_edual).
      exact (os_pdual _ _ _ _ _ _ _ _ _ Hs o0 P x P' x' H1 H2 Hc0).
    - intros o0 y Hy. apply lookup_insert_Some in Hy as [[<- <-]|[Hne Hy]]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. exact (sp_sig _ _ _ _ _ _ _ _ Hs o0 y Hy).
    - intros o0 h0 Ho0. apply lookup_insert_Some in Ho0 as [[<- <-]|[_ Ho0]].
      + simpl. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o h Ho) as [_ Hc']. destruct (h_cap h); [by eexists|done].
      + unfold K0 in Ho0. exact (kfin_ktick _ _ _ _ (sp_fin _ _ _ _ _ _ _ _ Hs) o0 h0 Ho0).
    - pose proof (kcap_ok_kact (Some N) o i v.2 K0 (kcap_ok_ktick _ _ _ _ _ (os_cap _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 Ho0. exact (H o0 h0 Ho0).
    - pose proof (ktsumC_kact (Some N) C o i v.2 K0 (ktsumC_ktick _ _ _ _ _ _ (os_tsum _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 h0' H1 H2 Hc0. exact (H o0 h0 h0' H1 H2 Hc0).
    - pose proof (ksigcap_kact η Σ o i v.2 K0 (ksigcap_ktick _ _ _ _ _ _ (os_sigcap _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 Hd0 Ho0. rewrite dom_insert_L in Hd0. apply (H o0 h0); [set_solver|done].
  Qed.

  (** An offer select. *)
  Lemma ooffer_select i e e' o b :
    Mq !! i = Some e → tstep e (LSess (SSel o b)) e' → ech o ∉ C →
    ∃ S0 x S1 S2 h, A !! o = Some (S0, x) ∧ unfoldS S0 = SPlus S1 S2 ∧ K !! o = Some h ∧
      soup_invk N η lv W (<[o := (bsel b S1 S2, sel_pt x b)]> Σ) T
        (LFState (C, <[i := e']> Mq) (kact o i (sel_pt x b) (ktick i i ∅ K)) Ws)
        (<[o := (bsel b S1 S2, sel_pt x b)]> A) U.
  Proof.
    intros He Hst Hc. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    destruct HE as (S0 & x & fm & S1 & S2 & Ho & Hu & _ & HE').
    destruct (oheld_entry i o _ _ Ho) as (h & Kh & Hth & HA & <-).
    exists S0, x, S1, S2, h. split_and!; [done|done|done|].
    apply (osoup_act i e' o h (bsel b S1 S2, sel_pt x b) Kh Hth Hc ltac:(by eexists)).
    rewrite ftick_none in HE'. eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
  Qed.

  (** An offer branch. *)
  Lemma ooffer_branch i e e' o b :
    Mq !! i = Some e → tstep e (LSess (SBra o b)) e' → ech o ∉ C →
    ∃ S0 x S1 S2 h, A !! o = Some (S0, x) ∧ unfoldS S0 = SWith S1 S2 ∧ K !! o = Some h ∧
      soup_invk N η lv W (<[o := (bsel b S1 S2, bra_pt x b)]> Σ) T
        (LFState (C, <[i := e']> Mq) (kact o i (bra_pt x b) (ktick i i ∅ K)) Ws)
        (<[o := (bsel b S1 S2, bra_pt x b)]> A) U.
  Proof.
    intros He Hst Hc. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    destruct HE as (S0 & x & fm & S1 & S2 & Ho & Hu & _ & HE').
    destruct (oheld_entry i o _ _ Ho) as (h & Kh & Hth & HA & <-).
    exists S0, x, S1, S2, h. split_and!; [done|done|done|].
    apply (osoup_act i e' o h (bsel b S1 S2, bra_pt x b) Kh Hth Hc ltac:(by eexists)).
    rewrite ftick_none in HE'. eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
  Qed.
End ooffer.

(** ** Dropping interface ends *)

Definition ktick_if (tk : bool) (i : nat) (K : own) : own := if tk then ktick i i ∅ K else K.
Definition mtick_if (tk : bool) (Ψ : menv) : menv := if tk then mtick Ψ else Ψ.

Lemma kres_mrem {Y : Type} R (K : own) t (m : gmap cend Y) : kres (mrem R K) t (mrem R m) = mrem R (kres K t m).
Proof.
  apply map_eq_some. intros o v. rewrite lookup_kres, !lookup_mrem_Some, lookup_kres. setoid_rewrite lookup_mrem_Some.
  naive_solver.
Qed.

Lemma ctrs_mrem R (K : own) t : ctrs (mrem R K) t = mrem R (ctrs K t).
Proof.
  apply map_eq_some. intros o f. rewrite lookup_ctrs, lookup_mrem_Some, lookup_ctrs. setoid_rewrite lookup_mrem_Some.
  naive_solver.
Qed.

Lemma mproj_mrem R (Ψ : menv) : mproj (mrem R Ψ) = mrem R (mproj Ψ).
Proof.
  apply map_eq. intros o. rewrite lookup_mproj. unfold mrem. rewrite !map_lookup_filter, lookup_mproj.
  destruct (Ψ !! o); simpl; [|done]. by repeat case_guard.
Qed.

Lemma mctr_mrem R (Ψ : menv) : mctr (mrem R Ψ) = mrem R (mctr Ψ).
Proof.
  apply map_eq. intros o. rewrite lookup_mctr. unfold mrem. rewrite !map_lookup_filter, lookup_mctr.
  destruct (Ψ !! o); simpl; [|done]. by repeat case_guard.
Qed.

Lemma dom_ktick_if tk i K : dom (ktick_if tk i K) = dom K.
Proof. destruct tk; [unfold ktick_if, ktick; by rewrite dom_kmod|done]. Qed.

Lemma lookup_ktick_if tk i K o h : ktick_if tk i K !! o = Some h →
  ∃ h0, K !! o = Some h0 ∧ h.(h_pt) = h0.(h_pt) ∧ h.(h_cap) = h0.(h_cap) ∧ h.(h_th) = h0.(h_th) ∧ fle h.(h_ctr) h0.(h_ctr).
Proof.
  destruct tk; simpl; [|intros H; exists h; split_and!; auto using fle_refl].
  unfold ktick. rewrite lookup_kmod. intros H. apply fmap_Some in H as (h0 & H & ->). exists h0.
  case_decide; simpl; split_and!; auto using fle_refl, fle_ftick_le.
Qed.

Section odrop.
  Context (N : nat) (η : iann) (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  (** Thread i drops the interface ends R it holds, ticking its other ends
      when tk holds. *)
  Lemma osoup_drop tk i e' (R : gset cend) :
    (∀ o, o ∈ R → ∃ h, K !! o = Some h ∧ h.(h_th) = i ∧ ech o ∉ C) → is_Some (Mq !! i) →
    Em live (Some (Some N)) lv W (mtick_if tk (mrem R (kenv A K i))) (U i) ∅ None e' →
    soup_invk N η lv W (mrem R Σ) T
      (LFState (C, <[i := e']> Mq) (ktick_if tk i (mrem R K)) Ws) (mrem R A) U.
  Proof.
    intros HR [e He] HE. pose proof (o_dA _ _ _ _ _ _ _ _ _ _ _ _ Hs) as Hd.
    assert (HdK : dom (ktick_if tk i (mrem R K)) = dom K ∖ R) by (by rewrite dom_ktick_if, dom_mrem).
    assert (HdA : dom (mrem R A) = dom (ktick_if tk i (mrem R K))) by (by rewrite HdK, dom_mrem, Hd).
    assert (HnC : ∀ o0, ech o0 ∈ C → o0 ∉ R) by (intros o0 Hc Ho; destruct (HR o0 Ho) as (_ & _ & _ & Hn); done).
    assert (Hown : ∀ t, t ≠ i → ∀ o0, o0 ∈ R → ¬ ∃ h, K !! o0 = Some h ∧ h.(h_th) = t).
    { intros t Ht o0 Ho (h & Hh & Ht'). destruct (HR o0 Ho) as (h' & Hh' & Hi & _). rewrite Hh in Hh'.
      injection Hh' as <-. congruence. }
    constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
      + rewrite (kenv_of _ _ i (mtick_if tk (mrem R (kenv A K i)))); [exact HE|exact HdA| |].
        * destruct tk; simpl; rewrite ?mproj_mtick, mproj_mrem, (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs);
            [rewrite kres_ktick_same|]; by rewrite kres_mrem.
        * destruct tk; simpl; rewrite ?mctr_mtick, mctr_mrem, (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs);
            [rewrite ctrs_ktick_self|]; by rewrite ctrs_mrem.
      + rewrite (kenv_same' K A).
        * eapply Em_down; [|exact (os_rel _ _ _ _ _ _ _ _ _ Hs t e1 He1)]. by apply olt_ole.
        * assert (kres (ktick_if tk i (mrem R K)) t (mrem R A) = kres (mrem R K) t (mrem R A)) as ->
            by (destruct tk; [apply kres_ktick_same|done]).
          rewrite kres_mrem. apply map_eq_some. intros o0 v. rewrite lookup_mrem_Some. split; [tauto|].
          intros Hv. split; [done|]. intros Ho0. apply lookup_kres in Hv as [_ Hv]. by apply (Hown t (not_eq_sym Hti) o0).
        * assert (ctrs (ktick_if tk i (mrem R K)) t = ctrs (mrem R K) t) as ->
            by (destruct tk; [by apply ctrs_ktick_other|done]).
          rewrite ctrs_mrem. apply map_eq_some. intros o0 f. rewrite lookup_mrem_Some. split; [tauto|].
          intros Hf. split; [done|]. intros Ho0. apply lookup_ctrs in Hf as (h & Hh & Ht & _).
          apply (Hown t (not_eq_sym Hti) o0 Ho0). eauto.
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]];
        [exact (os_ty _ _ _ _ _ _ _ _ _ Hs i e He)|exact (os_ty _ _ _ _ _ _ _ _ _ Hs t e1 He1)].
    - apply map_eq. intros o0. rewrite !lookup_fmap. destruct (ktick_if tk i (mrem R K) !! o0) as [h|] eqn:E.
      + destruct (lookup_ktick_if tk i _ o0 h E) as (h0 & E0 & Hpt & _). apply lookup_mrem_Some in E0 as [E0 Hn].
        pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp. rewrite E0 in Hp.
        destruct (A !! o0) as [sx|] eqn:EA; [|done]. rewrite (proj2 (lookup_mrem_Some _ _ _ _) (conj EA Hn)).
        simpl in *. rewrite Hpt. congruence.
      + destruct (mrem R A !! o0) eqn:EA; [|done]. exfalso. apply elem_of_dom_2 in EA.
        rewrite HdA in EA. apply not_elem_of_dom in E. done.
    - intros o0 h0 Ho0. destruct (lookup_ktick_if tk i _ o0 h0 Ho0) as (h1 & E1 & _ & _ & Hth & _).
      apply lookup_mrem_Some in E1 as [E1 _]. rewrite Hth, lookup_insert_is_Some'.
      destruct (decide (i = h1.(h_th))); [by left|right; exact (os_owner _ _ _ _ _ _ _ _ _ Hs o0 h1 E1)].
    - intros o0 Ho0. rewrite HdK in Ho0. apply elem_of_difference in Ho0 as [Ho0 Hn].
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o0 Ho0) as [|H0]; [by left|right].
      rewrite dom_mrem. set_solver.
    - intros o0 Ho0 Hc0. rewrite HdK in Ho0 |- *. apply elem_of_difference in Ho0 as [Ho0 Hn].
      apply elem_of_difference. split; [exact (os_pair _ _ _ _ _ _ _ _ _ Hs o0 Ho0 Hc0)|].
      apply HnC. by rewrite ech_edual.
    - intros o0 S x S' x' H1 H2 Hc0. apply lookup_mrem_Some in H1 as [H1 _], H2 as [H2 _].
      exact (os_sdual _ _ _ _ _ _ _ _ _ Hs o0 S x S' x' H1 H2 Hc0).
    - intros o0 P x P' x' H1 H2 Hc0. apply lookup_mrem_Some in H1 as [H1 _], H2 as [H2 _].
      exact (os_pdual _ _ _ _ _ _ _ _ _ Hs o0 P x P' x' H1 H2 Hc0).
    - intros o0 y Hy. apply lookup_mrem_Some in Hy as [Hy Hn]. apply lookup_mrem_Some.
      split; [exact (sp_sig _ _ _ _ _ _ _ _ Hs o0 y Hy)|done].
    - intros o0 h0 Ho0. destruct (lookup_ktick_if tk i _ o0 h0 Ho0) as (h1 & E1 & _ & _ & _ & Hle).
      apply lookup_mrem_Some in E1 as [E1 _]. destruct tk; simpl in Ho0.
      + exact (kfin_ktick _ _ _ _ (λ o h H, sp_fin _ _ _ _ _ _ _ _ Hs o h (proj1 (proj1 (lookup_mrem_Some _ _ _ _) H))) o0 h0 Ho0).
      + apply lookup_mrem_Some in Ho0 as [Ho0 _]. exact (sp_fin _ _ _ _ _ _ _ _ Hs o0 h0 Ho0).
    - intros o0 h0 Ho0. destruct (lookup_ktick_if tk i _ o0 h0 Ho0) as (h1 & E1 & _ & Hc & _ & Hle).
      apply lookup_mrem_Some in E1 as [E1 _]. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o0 h1 E1) as [L1 L2].
      rewrite Hc. split; [eapply fle_trans; [exact Hle|done]|done].
    - intros o0 h0 h0' H1 H2 Hc0.
      destruct (lookup_ktick_if tk i _ o0 h0 H1) as (h1 & E1 & _ & Hc1 & _ & _).
      destruct (lookup_ktick_if tk i _ _ h0' H2) as (h2 & E2 & _ & Hc2 & _ & _).
      apply lookup_mrem_Some in E1 as [E1 _], E2 as [E2 _]. rewrite Hc1, Hc2.
      exact (os_tsum _ _ _ _ _ _ _ _ _ Hs o0 h1 h2 E1 E2 Hc0).
    - intros o0 h0 Hd0 Ho0. destruct (lookup_ktick_if tk i _ o0 h0 Ho0) as (h1 & E1 & _ & Hc1 & _ & _).
      apply lookup_mrem_Some in E1 as [E1 _]. rewrite Hc1. rewrite dom_mrem in Hd0.
      apply elem_of_difference in Hd0 as [Hd0 _]. exact (os_sigcap _ _ _ _ _ _ _ _ _ Hs o0 h1 Hd0 E1).
  Qed.

  (** An offer close. *)
  Lemma ooffer_close i e e' o :
    Mq !! i = Some e → tstep e (LSess (SClose o)) e' → ech o ∉ C →
    soup_invk N η lv W (mrem {[o]} Σ) T
      (LFState (C, <[i := e']> Mq) (ktick_if true i (mrem {[o]} K)) Ws) (mrem {[o]} A) U.
  Proof.
    intros He Hst Hc. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    destruct HE as (S0 & x & fm & Ho & Hu & _ & HE').
    destruct (oheld_entry K A i o _ _ Ho) as (h & Kh & Hth & HA & _).
    apply osoup_drop; [intros o0 Ho0; apply elem_of_singleton in Ho0 as ->; eauto|by eexists|].
    simpl. rewrite ftick_none in HE'.
    assert (mrem {[o]} (kenv A K i) = delete o (kenv A K i)) as ->.
    { apply map_eq_some. intros o0 v. rewrite lookup_mrem_Some, lookup_delete_Some, elem_of_singleton. naive_solver. }
    eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
  Qed.

  (** An offer link of two interface ends. *)
  Lemma ooffer_link i e e' o1 o2 :
    Mq !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∉ C → ech o2 ∉ C →
    soup_invk N η lv W (mrem ({[o1]} ∪ {[o2]}) Σ) T
      (LFState (C, <[i := e']> Mq) (ktick_if false i (mrem ({[o1]} ∪ {[o2]}) K)) Ws) (mrem ({[o1]} ∪ {[o2]}) A) U.
  Proof.
    intros He Hst Hc1 Hc2. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    destruct HE as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hp12 & Hp1 & Hp2 & Hsd & _ & HE').
    destruct (oheld_entry K A i p1 _ _ Hp1) as (h1 & Kh1 & Hth1 & _ & _).
    destruct (oheld_entry K A i p2 _ _ Hp2) as (h2 & Kh2 & Hth2 & _ & _).
    apply osoup_drop.
    - intros o0 Ho0. rewrite Hos in Ho0. apply elem_of_union in Ho0 as [Ho0|Ho0]; apply elem_of_singleton in Ho0 as ->.
      + exists h1. split_and!; [done|done|]. destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[-> ->]|[-> ->]]; done.
      + exists h2. split_and!; [done|done|]. destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[-> ->]|[-> ->]]; done.
    - by eexists.
    - simpl. rewrite Hos, mrem_kdel2. eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
  Qed.
End odrop.
