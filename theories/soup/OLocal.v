(** * One soup over an interface, locally (P_LF v2, stage 3, item 4)

    The facts of soup/LFLocal.v, soup/LFRunFacts.v ([m_act], [m_force],
    [m_link]) and soup/LFEvents.v ([s_ev_ends]) for a soup over an
    interface Σ. The dual end of an end is held only when the channel is
    restricted, so the partner, the fit of two redexes and the rank ask
    for the channel of the end in C. *)

From stdpp Require Import relations.
From GV Require Export soup.OpenRunFacts soup.LFEvents soup.LFRunFacts.

Lemma act_end_of' a1 o σ : aend a1 = Some o → offers a1 (LSess σ) → act_end σ = Some o.
Proof. destruct a1, σ; simpl; intros [= <-]; try done; intros; destruct_and?; by subst. Qed.

Section olocal.
  #[local] Set Default Proof Using "All".
  Context (N : nat) (η : iann) (n : Ix) (W : world) (Σ : senv) (T : ty) (a : lfstate) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T a A U).

  Local Abbreviation q := (s_q a).
  Local Abbreviation K := (s_K a).

  Lemma ol_E t e : q.2 !! t = Some e → Em live (Some (Some N)) n W (kenv A K t) (U t) ∅ None e.
  Proof. apply (sp_rel _ _ _ _ _ _ _ _ Hs). Qed.

  Lemma ol_obl t e α e' : q.2 !! t = Some e → tstep e α e' →
    MEobl live (Some (Some N)) n (Vm live (Some (Some N))) (Em live (Some (Some N)))
      (Vm live (Some (Some N)) n) (Em live (Some (Some N)) n) W (kenv A K t) (U t) ∅ None α e'.
  Proof. intros He Hst. exact (Em_step _ _ n W W _ _ _ _ _ _ _ (ol_E t e He) (wext_refl W) Hst). Qed.

  Lemma ol_dA : dom A = dom K.
  Proof. exact (os_domA _ _ _ _ _ _ _ _ _ Hs). Qed.

  Lemma ol_proj t : mproj (kenv A K t) = kres K t A.
  Proof. apply mproj_kenv, ol_dA. Qed.

  Lemma ol_ctr t : mctr (kenv A K t) = ctrs K t.
  Proof. apply mctr_kenv, ol_dA. Qed.

  Lemma ol_held_end t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o →
    ∃ S0 x, kres K t A !! o = Some (S0, x) ∧ akind a1 S0.
  Proof.
    intros He Ha Ho. destruct a1 as [| | | |o'|o' w|o'|o1 o2|o' b|o']; simpl in Ho; simplify_eq.
    - destruct (act_offer e (ARecv o) (LSess (SRecv o EUnit)) Ha (conj eq_refl I)) as [e' He'].
      pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
      destruct H as (S0 & x & fm & m & U0 & S & Ho & Hu & _). apply lookup_kenv in Ho as [Ho _].
      exists S0, x. split; [done|]. simpl. eauto.
    - destruct (act_offer e (ASend o w) (LSess (SSend o w)) Ha (conj eq_refl eq_refl)) as [e' He'].
      pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
      destruct H as (S0 & x & fm & m & U0 & S & ΘM & Θr & Ho & Hu & _). apply lookup_kenv in Ho as [Ho _].
      exists S0, x. split; [done|]. simpl. eauto.
    - destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e' He'].
      pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
      destruct H as (S0 & x & fm & Ho & Hu & _). apply lookup_kenv in Ho as [Ho _]. exists S0, x. done.
    - destruct (act_offer e (ASel o b) (LSess (SSel o b)) Ha (conj eq_refl eq_refl)) as [e' He'].
      pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
      destruct H as (S0 & x & fm & S1 & S2 & Ho & Hu & _). apply lookup_kenv in Ho as [Ho _].
      exists S0, x. split; [done|]. simpl. eauto.
    - destruct (act_offer e (ABra o) (LSess (SBra o false)) Ha eq_refl) as [e' He'].
      pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
      destruct H as (S0 & x & fm & S1 & S2 & Ho & Hu & _). apply lookup_kenv in Ho as [Ho _].
      exists S0, x. split; [done|]. simpl. eauto.
  Qed.

  (** The end of a session redex is held by its thread. *)
  Lemma ol_held t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → owns K o t.
  Proof.
    intros He Ha Ho. destruct (ol_held_end t e a1 o He Ha Ho) as (S0 & x & Hx & _).
    exact (owns_of _ _ _ _ _ Hx).
  Qed.

  Lemma ol_value_empty t e : q.2 !! t = Some e → act e = None → kres K t A = ∅.
  Proof.
    intros He Ha. pose proof (ol_E t e He) as HE. apply Em_iff in HE.
    destruct (HE W (wext_refl W)) as (Hstop & _ & _).
    pose proof (Hstop (proj2 (irred_act e) Ha)) as HV. rewrite <-ol_proj.
    destruct (os_ty _ _ _ _ _ _ _ _ _ Hs t e He) as [Ht|Ht]; rewrite Ht in HV.
    - by rewrite (Vm_tfree_empty _ _ _ _ _ _ _ (sp_tfree _ _ _ _ _ _ _ _ Hs) HV), mproj_empty.
    - apply Vm_unit_iff in HV as [-> _]. by rewrite mproj_empty.
  Qed.

  Lemma ol_ready t e a1 o S0 x o' S' x' :
    q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o →
    kres K t A !! o = Some (S0, x) → kres K t A !! o' = Some (S', x') → o' ≠ o → W ⊢ x ≺ pt_dual x'.
  Proof.
    intros He Ha Ho Hx Hx' Hne. pose proof (ol_E t e He) as HE. apply Em_iff in HE.
    destruct (HE W (wext_refl W)) as (_ & Hready & _). rewrite ol_proj in Hready.
    assert (¬ irred e) as Hni by (rewrite irred_act, Ha; done).
    assert (Hsends : ∀ σ e', tstep e (LSess σ) e' → sends σ = {[o]}).
    { intros σ e' Hst. destruct (act_step _ _ _ Hst) as (a2 & Ha2 & Hoff). rewrite Ha in Ha2. simplify_eq.
      destruct (aend_offers _ _ _ Ho Hoff) as (σ' & [= <-] & Hs'). done. }
    assert (stable_t e) as Hst.
    { intros α e' Hs'. destruct (act_step _ _ _ Hs') as (a2 & Ha2 & Hoff). rewrite Ha in Ha2. simplify_eq.
      destruct (aend_offers _ _ _ Ho Hoff) as (σ' & -> & _). by exists σ'. }
    destruct (Hready Hni Hst) as [_ [Hlink|Hbr]].
    { exfalso. destruct Hlink as (os & e' & Hs'). destruct (act_step _ _ _ Hs') as (a2 & Ha2 & Hoff).
      rewrite Ha in Ha2. simplify_eq. exact (aend_not_link _ _ _ Ho Hoff). }
    assert (offered_t (kres K t A) e o) as Hoff.
    { split; [by apply elem_of_dom_2 in Hx|]. destruct (aend_step e a1 o Ha Ho) as (σ & e' & Hs' & Hσ).
      exists σ, e'. split; [done|]. rewrite Hσ. set_solver. }
    destruct (Hbr o S0 x Hoff Hx) as [Hrest _]. apply (Hrest o' S' x' Hx').
    intros [_ (σ & e' & Hs' & Hin)]. rewrite (Hsends σ e' Hs') in Hin. apply elem_of_singleton in Hin. done.
  Qed.

  (** The dual end of a restricted end a thread acts on is held by another thread. *)
  Lemma ol_partner t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → ech o ∈ q.1 →
    ∃ s es h', K !! edual o = Some h' ∧ h'.(h_th) = s ∧ q.2 !! s = Some es ∧ s ≠ t.
  Proof.
    intros He Ha Ho Hc. destruct (ol_held_end t e a1 o He Ha Ho) as (S0 & x & Hx & _).
    pose proof (lookup_kres K t A o (S0, x)) as Hk. apply Hk in Hx as Hx0. destruct Hx0 as [HA (h & Kh & Eh)].
    assert (edual o ∈ dom K) as Hd.
    { apply (os_pair _ _ _ _ _ _ _ _ _ Hs); [by apply elem_of_dom_2 in Kh|done]. }
    apply elem_of_dom in Hd as [h' Kh']. destruct (os_owner _ _ _ _ _ _ _ _ _ Hs _ _ Kh') as [es Hes].
    exists h'.(h_th), es, h'. split_and!; [done|done|done|]. intros Hst.
    assert (edual o ∈ dom A) as HdA by (rewrite ol_dA; by apply elem_of_dom_2 in Kh').
    apply elem_of_dom in HdA as [[S' x'] HA'].
    assert (kres K t A !! edual o = Some (S', x')) as Hx'.
    { apply lookup_kres. split; [done|]. exists h'. split; [done|congruence]. }
    destruct (os_sdual _ _ _ _ _ _ _ _ _ Hs o S0 x S' x' HA HA' Hc) as [-> _].
    pose proof (ol_ready t e a1 o S0 x (edual o) S' (pt_dual x) He Ha Ho Hx Hx' (edual_ne o)) as Hlt.
    rewrite pt_dual_dual in Hlt. exact (w_lt_irrefl W x Hlt).
  Qed.

  Lemma ol_holder_act s es o h : K !! o = Some h → h.(h_th) = s → q.2 !! s = Some es → ∃ a2, act es = Some a2.
  Proof.
    intros Kh Eh Hes. destruct (act es) as [a2|] eqn:Ha; [by eexists|]. exfalso.
    pose proof (ol_value_empty s es Hes Ha) as Hemp.
    assert (o ∈ dom A) as HdA by (rewrite ol_dA; by apply elem_of_dom_2 in Kh).
    apply elem_of_dom in HdA as [v HA].
    assert (kres K s A !! o = Some v) as Hx by (apply lookup_kres; split; [done|eauto]).
    by rewrite Hemp, lookup_empty in Hx.
  Qed.

  Lemma ol_compat t e a1 o s es a2 : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → ech o ∈ q.1 →
    q.2 !! s = Some es → act es = Some a2 → aend a2 = Some (edual o) → compat a1 a2.
  Proof.
    intros He Ha Ho Hc Hes Ha2 Ho2.
    destruct (ol_held_end t e a1 o He Ha Ho) as (S0 & x & Hx & Hk1).
    destruct (ol_held_end s es a2 (edual o) Hes Ha2 Ho2) as (S0' & x' & Hx' & Hk2).
    apply lookup_kres in Hx as [HA _]. apply lookup_kres in Hx' as [HA' _].
    destruct (os_sdual _ _ _ _ _ _ _ _ _ Hs o S0 x S0' x' HA HA' Hc) as [_ Hd].
    exact (sdual_compat a1 a2 S0 S0' o Hd Hk1 Hk2 Ho Ho2).
  Qed.

  Lemma ol_rank t e a1 o s es a2 o2 :
    q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → ech o ∈ q.1 →
    owns K (edual o) s →
    q.2 !! s = Some es → act es = Some a2 → aend a2 = Some o2 → o2 ≠ edual o →
    W ⊢ kpt K o2 ≺ kpt K o.
  Proof.
    intros He Ha Ho Hc (h' & Kh' & Eh') Hes Ha2 Ho2 Hne.
    destruct (ol_held_end t e a1 o He Ha Ho) as (S0 & x & Hx & _).
    destruct (ol_held_end s es a2 o2 Hes Ha2 Ho2) as (S2 & x2 & Hx2 & _).
    assert (edual o ∈ dom A) as HdA by (rewrite ol_dA; by apply elem_of_dom_2 in Kh').
    apply elem_of_dom in HdA as [[S' x'] HA'].
    assert (kres K s A !! edual o = Some (S', x')) as Hx' by (apply lookup_kres; split; [done|eauto]).
    pose proof (ol_ready s es a2 o2 S2 x2 (edual o) S' x' Hes Ha2 Ho2 Hx2 Hx' (not_eq_sym Hne)) as Hlt.
    apply lookup_kres in Hx as [HA _]. apply lookup_kres in Hx2 as [HA2 _].
    destruct (os_sdual _ _ _ _ _ _ _ _ _ Hs o S0 x S' x' HA HA' Hc) as [-> _].
    rewrite pt_dual_dual in Hlt.
    rewrite (os_kpt _ _ _ _ _ _ _ _ _ Hs o2 S2 x2 HA2), (os_kpt _ _ _ _ _ _ _ _ _ Hs o S0 x HA). done.
  Qed.

  (** The two ends of a link redex are held by its thread. *)
  Lemma ol_link_held t e o1 o2 : q.2 !! t = Some e → act e = Some (ALink o1 o2) → owns K o1 t ∧ owns K o2 t.
  Proof.
    intros He Ha. destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e' He'].
    pose proof (ol_obl t e _ e' He He') as H. cbn [MEobl] in H.
    destruct H as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hp12 & Hp1 & Hp2 & _).
    apply lookup_kenv in Hp1 as [Hp1 _]. apply lookup_kenv in Hp2 as [Hp2 _].
    pose proof (owns_of _ _ _ _ _ Hp1) as H1. pose proof (owns_of _ _ _ _ _ Hp2) as H2.
    destruct (pair_set_eq _ _ _ _ Hos Hp12) as [[-> ->]|[-> ->]]; tauto.
  Qed.

  (** ** The counter clauses *)

  Lemma ol_act t e σ e' o : q.2 !! t = Some e → tstep e (LSess σ) e' → act_end σ = Some o →
    cact None (mpen (kenv A K t)) (ctrs K t) o.
  Proof.
    intros He Hst Ho. pose proof (ol_obl t e _ e' He Hst) as H. rewrite <-ol_ctr.
    destruct σ as [o0 w|o0 w|o0|o0 i|o0 i|os]; simpl in Ho; simplify_eq; cbn [MEobl] in H.
    - destruct H as (S0 & x & fm & m & U0 & S & ΨM & Ψr & _ & _ & _ & _ & Hact & _). exact Hact.
    - destruct H as (S0 & x & fm & m & U0 & S & _ & _ & Hact & _). exact Hact.
    - destruct H as (S0 & x & fm & _ & _ & Hact & _). exact Hact.
    - destruct H as (S0 & x & fm & S1 & S2 & _ & _ & Hact & _). exact Hact.
    - destruct H as (S0 & x & fm & S1 & S2 & _ & _ & Hact & _). exact Hact.
  Qed.

  Lemma ol_force t e e' : q.2 !! t = Some e → tstep e LForce e' →
    fspare (mpen (kenv A K t)) (ctrs K t) (dom (ctrs K t)).
  Proof.
    intros He Hst. pose proof (ol_obl t e _ e' He Hst) as H. cbn [MEobl] in H.
    destruct H as [[Hsp _] _]. rewrite <-ol_ctr. by rewrite dom_mctr.
  Qed.

  Lemma ol_lok t e os e' : q.2 !! t = Some e → tstep e (LSess (SLink os)) e' →
    lok (Some N) (ctrs K t) os.
  Proof.
    intros He Hst. pose proof (ol_obl t e _ e' He Hst) as H. cbn [MEobl] in H.
    destruct H as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & _ & _ & _ & _ & _ & [_ Hlok] & _).
    by rewrite <-ol_ctr.
  Qed.

  (** The dual end of a restricted end a thread acts on is not idle. *)
  Lemma ol_busy t e a1 o : q.2 !! t = Some e → act e = Some a1 → aend a1 = Some o → ech o ∈ q.1 →
    ∀ s, owns K (edual o) s → ¬ idle_at (mpen (kenv A K s)) (edual o).
  Proof.
    intros He Ha Ho Hc s (h' & Kh' & Eh').
    destruct (aend_step e a1 o Ha Ho) as (σ & e' & Hst & _).
    assert (act_end σ = Some o) as Hae.
    { destruct (act_step _ _ _ Hst) as (a' & Ha' & Hoff). rewrite Ha in Ha'. injection Ha' as <-.
      exact (act_end_of' _ _ _ Ho Hoff). }
    destruct (ol_act t e σ e' o He Hst Hae) as (Hni & Hdom & _).
    rewrite dom_ctrs in Hdom. apply elem_of_dom_kth in Hdom as (h & Kh & Eh).
    assert (o ∈ dom A) as HoA by (rewrite ol_dA; by apply elem_of_dom_2 in Kh).
    assert (edual o ∈ dom A) as HoA' by (rewrite ol_dA; by apply elem_of_dom_2 in Kh').
    apply elem_of_dom in HoA as [[P x] HP]. apply elem_of_dom in HoA' as [[P' x'] HP'].
    pose proof (os_pdual _ _ _ _ _ _ _ _ _ Hs o P x P' x' HP HP' Hc) as Hpd.
    assert (∀ u q0, mpen (kenv A K u) !! q0 = fst <$> kres K u A !! q0) as Hpen.
    { intros u q0. rewrite mpen_proj, ol_proj. by rewrite lookup_fmap. }
    intros (S1 & HS1 & Hid). rewrite Hpen in HS1. apply fmap_Some in HS1 as ([S1' y] & HS1 & ->).
    apply lookup_kres in HS1 as [HS1 _]. rewrite HP' in HS1. injection HS1 as <- <-.
    apply Hni. exists P. split.
    { rewrite Hpen. apply fmap_Some. exists (P, x). split; [|done]. apply lookup_kres. split; [done|eauto]. }
    apply (proj1 (idle_dual_self P)). by apply (proj2 (idle_ssub _ _ Hpd)).
  Qed.
End olocal.

(** The ends a τ step touches are held by its actors. *)
Lemma ol_ev_ends N η n W Σ T C Mq K Ws A U ev q' :
  olt ozero n → soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U →
  istep (C, Mq) ev q' → ev_tau ev → (∀ i c, ev = EvSolo i (LNew c) PickNone → c ∉ chans_of Σ) → ev_ends K ev.
Proof.
  intros Hn Hs Hst Hτ Hnew.
  pose proof (ol_obl _ _ _ _ _ _ _ _ _ Hs) as Hobl. cbn [s_q s_K] in Hobl.
  inversion Hst as [C0 M0 i α e e' Hi Hs' [-> | ->]|C0 M0 i e c e' Hi Hs' HC Hc
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf HC
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC]; subst; simpl; try done.
  - exact (o_notin_K _ _ _ _ _ _ _ _ _ _ _ _ Hs c HC (Hnew i c eq_refl)).
  - pose proof (Hobl i e _ e' Hi Hs') as H. cbn [MEobl] in H.
    destruct H as (ΨM & Ψr & Hd & HΨ & Hth & _).
    assert (HM : dom ΨM = fends v) by (destruct Hth as (e1 & -> & Hfe & _); exact Hfe).
    intros m Hm. rewrite <-HM in Hm. apply elem_of_dom in Hm as [v' Hv'].
    apply (owns_of_k A K i m v'). rewrite HΨ. by apply lookup_union_Some_l.
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl] in H1, H2.
    destruct H1 as (S0 & x & fm & m & U0 & S & ΨM & Ψr & Ho & _ & Hd & HΨ & _ & _ & HV & _).
    assert (HM : dom ΨM = fends v).
    { destruct (decide (c_give live = 0)) as [Hc|Hc].
      - rewrite <-(Vm_exact _ _ _ _ _ _ _ (proj1 HV Hc)). by rewrite dom_mtick.
      - rewrite <-(Vm_exact _ _ _ _ _ _ _ (proj2 HV Hc ozero Hn (or_intror eq_refl))). by rewrite dom_mtick. }
    destruct H2 as (S0' & x' & fm' & m' & U0' & S' & Ho' & _).
    split_and!; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')|].
    intros m1 Hm. rewrite <-HM in Hm. apply elem_of_dom in Hm as [v' Hv'].
    assert (delete o (kenv A K i) !! m1 = Some v') as Hv'' by (rewrite HΨ; by apply lookup_union_Some_l).
    apply lookup_delete_Some in Hv'' as [Hne Hv''].
    split; [exact (owns_of_k _ _ _ _ _ Hv'')|done].
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl] in H1, H2.
    destruct H1 as (S0 & x & fm & Ho & _). destruct H2 as (S0' & x' & fm' & Ho' & _).
    split; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')].
  - pose proof (Hobl i e _ e' Hi He) as H1. pose proof (Hobl j f _ f' Hj Hf) as H2. cbn [MEobl] in H1, H2.
    destruct H1 as (S0 & x & fm & S1 & S2 & Ho & _). destruct H2 as (S0' & x' & fm' & S1' & S2' & Ho' & _).
    split; [exact (owns_of_k _ _ _ _ _ Ho)|exact (owns_of_k _ _ _ _ _ Ho')].
  - destruct (olink_obl N η Σ n ozero Hn W T C Mq K Ws A U Hs i e o1 o2 e' Hi Hs') as (H12 & H1 & H2 & _).
    done.
Qed.
