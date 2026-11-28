(** * The soup along a step, over an interface (P_LF v2, stage 3)

    The step lemmas of soup/SoupStep.v at an interface Σ with annotations
    η. The clauses of the soup that speak about both ends of a channel
    hold for the restricted channels, the ends of Σ are held at their
    entries, and their tickets are at most η. A step of one thread keeps
    Σ. The new channel of a creation is fresh for C and for the channels
    of Σ, which an open run asks of every τ step it follows (the premise
    of [ptotal]). *)

From stdpp Require Import relations.
From GV Require Export soup.SoupStep.

(** ** Invariants of the tickets over the restricted channels *)

Definition ktsumC (N : fuel) (C : gset chan) (K : own) : Prop :=
  ∀ o h h', K !! o = Some h → K !! edual o = Some h' → ech o ∈ C → tsum_ok N h.(h_cap) h'.(h_cap).

Definition ksigcap (η : iann) (Σ : senv) (K : own) : Prop :=
  ∀ o h, o ∈ dom Σ → K !! o = Some h → fle h.(h_cap) (η o).2.

Lemma ktsumC_kmod N C f K : (∀ o h, (f o h).(h_cap) = h.(h_cap)) → ktsumC N C K → ktsumC N C (kmod f K).
Proof.
  intros Hf HK o h h' Ho Ho' Hc. rewrite lookup_kmod in Ho, Ho'.
  apply fmap_Some in Ho as (h0 & Ho & ->). apply fmap_Some in Ho' as (h1 & Ho' & ->).
  rewrite !Hf. exact (HK o h0 h1 Ho Ho' Hc).
Qed.

Lemma ksigcap_kmod η Σ f K : (∀ o h, (f o h).(h_cap) = h.(h_cap)) → ksigcap η Σ K → ksigcap η Σ (kmod f K).
Proof.
  intros Hf HK o h HΣ Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
  rewrite Hf. exact (HK o h0 HΣ Ho).
Qed.

Lemma ktsumC_ktick N C i j M K : ktsumC N C K → ktsumC N C (ktick i j M K).
Proof. apply ktsumC_kmod. intros o h. by case_decide. Qed.
Lemma ksigcap_ktick η Σ i j M K : ksigcap η Σ K → ksigcap η Σ (ktick i j M K).
Proof. apply ksigcap_kmod. intros o h. by case_decide. Qed.
Lemma ktsumC_khand N C M j K : ktsumC N C K → ktsumC N C (khand M j K).
Proof. apply ktsumC_kmod. intros o h. by case_decide. Qed.
Lemma ksigcap_khand η Σ M j K : ksigcap η Σ K → ksigcap η Σ (khand M j K).
Proof. apply ksigcap_kmod. intros o h. by case_decide. Qed.
Lemma ktsumC_kspawn N C M j K : ktsumC N C K → ktsumC N C (kspawn M j K).
Proof. apply ktsumC_kmod. intros o h. by case_decide. Qed.
Lemma ksigcap_kspawn η Σ M j K : ksigcap η Σ K → ksigcap η Σ (kspawn M j K).
Proof. apply ksigcap_kmod. intros o h. by case_decide. Qed.

Lemma ktsumC_kact N C o i y K : ktsumC N C K → o ∈ dom K → ktsumC N C (kact o i y K).
Proof.
  intros HK Ho o' h h' H1 H2 Hc. unfold kact in H1, H2. apply elem_of_dom in Ho as [h0 Hh0].
  rewrite (kcap_lookup _ _ _ Hh0) in H1, H2.
  apply lookup_insert_Some in H1 as [[E1 <-]|[Hn1 H1]];
    apply lookup_insert_Some in H2 as [[E2 <-]|[Hn2 H2]]; simpl.
  - exfalso. apply (edual_ne o'). congruence.
  - subst o'. exact (HK o h0 h' Hh0 H2 Hc).
  - exact (HK o' h h0 H1 ltac:(by rewrite <-E2) Hc).
  - exact (HK o' h h' H1 H2 Hc).
Qed.

Lemma ksigcap_kact η Σ o i y K : ksigcap η Σ K → o ∈ dom K → ksigcap η Σ (kact o i y K).
Proof.
  intros HK Ho o' h HΣ H1. unfold kact in H1. apply elem_of_dom in Ho as [h0 Hh0].
  rewrite (kcap_lookup _ _ _ Hh0) in H1.
  apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [simpl; exact (HK o h0 HΣ Hh0)|exact (HK o' h HΣ H1)].
Qed.

Lemma ktsumC_ksync N C i j o y y' M K : ktsumC N C K → o ∈ dom K → edual o ∈ dom K →
  ktsumC N C (ksync i j o y y' M K).
Proof.
  intros HT Ho Ho'. unfold ksync.
  assert (Hd : ∀ o0, o0 ∈ dom K → o0 ∈ dom (khand M j (ktick i j M K))).
  { intros o0. unfold khand, ktick. by rewrite !dom_kmod. }
  apply ktsumC_kact; [apply ktsumC_kact; [by apply ktsumC_khand, ktsumC_ktick|by apply Hd]|].
  unfold kact. rewrite dom_insert_L. apply elem_of_union_r. by apply Hd.
Qed.

Lemma ksigcap_ksync η Σ i j o y y' M K : ksigcap η Σ K → o ∈ dom K → edual o ∈ dom K →
  ksigcap η Σ (ksync i j o y y' M K).
Proof.
  intros HT Ho Ho'. unfold ksync.
  assert (Hd : ∀ o0, o0 ∈ dom K → o0 ∈ dom (khand M j (ktick i j M K))).
  { intros o0. unfold khand, ktick. by rewrite !dom_kmod. }
  apply ksigcap_kact; [apply ksigcap_kact; [by apply ksigcap_khand, ksigcap_ktick|by apply Hd]|].
  unfold kact. rewrite dom_insert_L. apply elem_of_union_r. by apply Hd.
Qed.

Lemma ktsumC_delete N C o K : ktsumC N C K → ktsumC N C (delete o K).
Proof.
  intros HK o' h h' Ho Ho' Hc. apply lookup_delete_Some in Ho as [_ Ho].
  apply lookup_delete_Some in Ho' as [_ Ho']. exact (HK o' h h' Ho Ho' Hc).
Qed.

Lemma ksigcap_delete η Σ o K : ksigcap η Σ K → ksigcap η Σ (delete o K).
Proof. intros HK o' h HΣ Ho. apply lookup_delete_Some in Ho as [_ Ho]. exact (HK o' h HΣ Ho). Qed.

(** ** The clauses of one soup over an interface *)

Section osoup.
  Context (N : nat) (η : iann) (n : Ix) (W : world) (Σ : senv) (T : ty) (a : lfstate) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T a A U).

  Lemma os_rel t e : (s_q a).2 !! t = Some e →
    Em live (Some (Some N)) n W (kenv A (s_K a) t) (U t) ∅ None e.
  Proof. apply (sp_rel _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_ty t e : (s_q a).2 !! t = Some e → U t = T ∨ U t = TUnit.
  Proof. apply (sp_ty _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_pts o : snd <$> A !! o = h_pt <$> s_K a !! o.
  Proof. rewrite <-!lookup_fmap. f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_domA : dom A = dom (s_K a).
  Proof. rewrite <-(dom_fmap_L snd A), <-(dom_fmap_L h_pt (s_K a)). f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_owner o h : s_K a !! o = Some h → is_Some ((s_q a).2 !! h.(h_th)).
  Proof. apply (sp_owner _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_closed o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 ∨ o ∈ dom Σ.
  Proof. apply (sp_closed _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_pair o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 → (edual o) ∈ dom (s_K a).
  Proof. apply (sp_pair _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_sdual o S x S' x' : A !! o = Some (S, x) → A !! (edual o) = Some (S', x') → ech o ∈ (s_q a).1 →
    x' = pt_dual x ∧ sdual S S'.
  Proof. apply (sp_sdual _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_pdual o P x P' x' : A !! o = Some (P, x) → A !! (edual o) = Some (P', x') → ech o ∈ (s_q a).1 →
    ssub (dual P) P'.
  Proof. apply (sp_pdual _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma os_cap : kcap_ok (Some N) (s_K a).
  Proof. intros o h Ho. apply (sp_cap _ _ _ _ _ _ _ _ Hs o h Ho). Qed.
  Lemma os_tsum : ktsumC (Some N) (s_q a).1 (s_K a).
  Proof. intros o h h' H1 H2 Hc. apply (sp_tsum _ _ _ _ _ _ _ _ Hs o h h' H1 H2 Hc). Qed.
  Lemma os_sigcap : ksigcap η Σ (s_K a).
  Proof. intros o h HΣ Ho. apply (sp_sigcap _ _ _ _ _ _ _ _ Hs o h HΣ Ho). Qed.
  Lemma os_kcfin : kcfin (s_K a).
  Proof. intros o h Ho. destruct (os_cap o h Ho) as [_ H]. destruct (h_cap h); [by eexists|done]. Qed.
  Lemma os_kpt o S x : A !! o = Some (S, x) → kpt (s_K a) o = x.
  Proof.
    intros H. pose proof (os_pts o) as Hp. rewrite H in Hp. unfold kpt.
    destruct (s_K a !! o); simpl in *; by simplify_eq.
  Qed.
End osoup.

(** ** One step of one thread *)

Section ostep.
  Context (N : nat) (η : iann) (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  Local Abbreviation E := (Em live (Some (Some N))).

  Lemma o_E t e : Mq !! t = Some e → E n W (kenv A K t) (U t) ∅ None e.
  Proof. apply (os_rel _ _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma o_ty t e : Mq !! t = Some e → U t = T ∨ U t = TUnit.
  Proof. apply (os_ty _ _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma o_dA : dom A = dom K.
  Proof. exact (os_domA _ _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma o_other t e : Mq !! t = Some e → E lv W (kenv A K t) (U t) ∅ None e.
  Proof. intros He. eapply Em_down; [|exact (o_E t e He)]. by apply olt_ole. Qed.
  Lemma o_obl t e α e' : Mq !! t = Some e → tstep e α e' →
    MEobl live (Some (Some N)) n (Vm live (Some (Some N))) E (Vm live (Some (Some N)) n) (E n)
      W (kenv A K t) (U t) ∅ None α e'.
  Proof. intros He Hst. exact (Em_step _ _ n W W _ _ _ _ _ _ _ (o_E t e He) (wext_refl W) Hst). Qed.
  Lemma o_proj t : mproj (kenv A K t) = kres K t A.
  Proof. apply mproj_kenv, o_dA. Qed.
  Lemma o_ctr t : mctr (kenv A K t) = ctrs K t.
  Proof. apply mctr_kenv, o_dA. Qed.
  Lemma o_threads o h : K !! o = Some h → is_Some (Mq !! h.(h_th)).
  Proof. apply (os_owner _ _ _ _ _ _ _ _ _ Hs). Qed.

  Lemma osoup_keep C' Mq' U' :
    C' = C →
    (∀ t, is_Some (Mq !! t) → is_Some (Mq' !! t)) →
    (∀ t e', Mq' !! t = Some e' →
       E lv W (kenv A K t) (U' t) ∅ None e' ∧ (U' t = T ∨ U' t = TUnit)) →
    soup_invk N η lv W Σ T (LFState (C', Mq') K Ws) A U'.
  Proof.
    intros -> Hdom Ht. constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e He. apply (Ht t e He).
    - intros t e He. apply (Ht t e He).
    - apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. apply Hdom. exact (sp_owner _ _ _ _ _ _ _ _ Hs o h Ho).
    - apply (sp_closed _ _ _ _ _ _ _ _ Hs).
    - apply (sp_pair _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sdual _ _ _ _ _ _ _ _ Hs).
    - apply (sp_pdual _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sig _ _ _ _ _ _ _ _ Hs).
    - apply (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply (sp_cap _ _ _ _ _ _ _ _ Hs).
    - apply (sp_tsum _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sigcap _ _ _ _ _ _ _ _ Hs).
  Qed.

  (** A new state from its clauses, over an interface Σ'. *)
  Lemma osoup_build Σ' Wx Wy C' Mq' K' A' U' :
    (∀ t e', Mq' !! t = Some e' →
       Em live (Some (Some N)) lv Wx (kenv A' K' t) (U' t) ∅ None e' ∧ (U' t = T ∨ U' t = TUnit)) →
    snd <$> A' = h_pt <$> K' →
    (∀ o h, K' !! o = Some h → is_Some (Mq' !! h.(h_th))) →
    (∀ o, o ∈ dom K' → ech o ∈ C' ∨ o ∈ dom Σ') →
    (∀ o, o ∈ dom K' → ech o ∈ C' → edual o ∈ dom K') →
    (∀ o S x S' x', A' !! o = Some (S, x) → A' !! edual o = Some (S', x') → ech o ∈ C' →
       x' = pt_dual x ∧ sdual S S') →
    (∀ o P x P' x', A' !! o = Some (P, x) → A' !! edual o = Some (P', x') → ech o ∈ C' → ssub (dual P) P') →
    (∀ o y, Σ' !! o = Some y → A' !! o = Some y) →
    kfin K' → kcap_ok (Some N) K' → ktsumC (Some N) C' K' → ksigcap η Σ' K' →
    soup_invk N η lv Wx Σ' T (LFState (C', Mq') K' Wy) A' U'.
  Proof.
    intros Ht Hp Ho Hc Hpr Hsd Hpd Hsig Hfin Hcap Hts Hsc. constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e He. apply (Ht t e He).
    - intros t e He. apply (Ht t e He).
    - done.
    - done.
    - done.
    - done.
    - intros o S x S' x' H1 H2 H3. by apply (Hsd o S x S' x').
    - done.
    - done.
    - exact Hfin.
    - exact Hcap.
    - exact Hts.
    - exact Hsc.
  Qed.

  Lemma kenv_same' A' K' t : kres K' t A' = kres K t A → ctrs K' t = ctrs K t → kenv A' K' t = kenv A K t.
  Proof. intros H1 H2. unfold kenv. by rewrite H1, H2. Qed.

  (** P-Act-Beta. *)
  Lemma ostep_beta i e e' :
    Mq !! i = Some e → tstep e LBeta e' →
    soup_invk N η lv W Σ T (LFState (C, <[i := e']> Mq) K Ws) A U.
  Proof.
    intros He Hst. pose proof (o_obl i e _ e' He Hst) as HE. cbn [MEobl] in HE. unfold mo_beta in HE.
    apply osoup_keep; [done|intros t Ht; rewrite lookup_insert_is_Some'; by right|].
    intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
    - split; [eapply mat_cost_E_live; [|exact HE|exact Hlv]; cbn; lia|exact (o_ty i e He)].
    - split; [exact (o_other t e0 He0)|exact (o_ty t e0 He0)].
  Qed.

  (** P-Act-Force. *)
  Lemma ostep_force i e e' :
    Mq !! i = Some e → tstep e LForce e' →
    soup_invk N η lv W Σ T (LFState (C, <[i := e']> Mq) (ktick i i ∅ K) Ws) A U.
  Proof.
    intros He Hst. pose proof (o_obl i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    unfold mo_force in HE. destruct HE as (_ & HE).
    assert (HdK : dom A = dom (ktick i i ∅ K)) by (unfold ktick; rewrite dom_kmod; exact o_dA).
    apply (osoup_build Σ W Ws C (<[i := e']> Mq) (ktick i i ∅ K) A U).
    - intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
      + split; [|exact (o_ty i e He)].
        rewrite (kenv_of A _ i (mtick (kenv A K i))).
        * eapply mat_cost_E_live; [|exact HE|exact Hlv]. cbn; lia.
        * exact HdK.
        * by rewrite mproj_mtick, o_proj, kres_ktick_same.
        * by rewrite mctr_mtick, o_ctr, ctrs_ktick_self.
      + rewrite kenv_same'; [|apply kres_ktick_same|by apply ctrs_ktick_other].
        split; [exact (o_other t e0 He0)|exact (o_ty t e0 He0)].
    - apply map_eq. intros o. rewrite !lookup_fmap. unfold ktick. rewrite lookup_kmod.
      pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs o) as Hp. cbn [s_K] in Hp.
      rewrite Hp. destruct (K !! o); simpl; [|done]. by case_decide.
    - intros o h Ho. unfold ktick in Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
      rewrite lookup_insert_is_Some'. case_decide; simpl;
        (destruct (decide (i = h0.(h_th))) as [Hi|Hi]; [by left|right; exact (o_threads o h0 Ho)]).
    - intros o Ho. unfold ktick in Ho. rewrite dom_kmod in Ho. exact (os_closed _ _ _ _ _ _ _ _ _ Hs o Ho).
    - intros o Ho Hc. unfold ktick in *. rewrite dom_kmod in Ho |- *. exact (os_pair _ _ _ _ _ _ _ _ _ Hs o Ho Hc).
    - exact (os_sdual _ _ _ _ _ _ _ _ _ Hs).
    - exact (os_pdual _ _ _ _ _ _ _ _ _ Hs).
    - exact (sp_sig _ _ _ _ _ _ _ _ Hs).
    - apply kfin_ktick. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_ktick, (os_cap _ _ _ _ _ _ _ _ _ Hs).
    - apply ktsumC_ktick, (os_tsum _ _ _ _ _ _ _ _ _ Hs).
    - apply ksigcap_ktick, (os_sigcap _ _ _ _ _ _ _ _ _ Hs).
  Qed.

  Lemma o_notin_K c : c ∉ C → c ∉ chans_of Σ → EPos c ∉ dom K ∧ ENeg c ∉ dom K.
  Proof.
    intros Hc HcΣ. split; intros Hin; destruct (os_closed _ _ _ _ _ _ _ _ _ Hs _ Hin) as [H|H]; simpl in H;
      [done|apply HcΣ; by apply (elem_of_chans_of' (EPos c))|done|apply HcΣ; by apply (elem_of_chans_of' (ENeg c))].
  Qed.

  Lemma o_kres_sub_dom {Y : Type} t (m : gmap cend Y) : dom (kres K t m) ⊆ dom K.
  Proof.
    intros o Ho. rewrite dom_kres in Ho. apply elem_of_intersection in Ho as [_ Ho].
    apply elem_of_dom_kth in Ho as (h & Hh & _). by apply elem_of_dom_2 in Hh.
  Qed.

  (** A new channel at x, given the obligation of the actor. *)
  Lemma ostep_create Wx i e' c x S m1 m2 : W ⊑ Wx →
    Mq !! i = Some (default EUnit (Mq !! i)) → c ∉ C → c ∉ chans_of Σ → tsum_ok (Some N) m1 m2 →
    Em live (Some (Some N)) lv Wx (mnew c S x m1 m2 (kenv A K i)) (U i) ∅ None e' →
    soup_invk N η lv Wx Σ T (LFState (C ∪ {[c]}, <[i := e']> Mq) (knew m1 m2 i c x K) Wx)
      (new_env c S x A) U.
  Proof.
    intros HWx Hi Hc HcΣ Hm HE. destruct (o_notin_K c Hc HcΣ) as [Hp Hn].
    assert (∃ a b, m1 = Some a ∧ m2 = Some b ∧ a + b ≤ N) as (a1 & a2 & -> & -> & Hab).
    { destruct m1 as [a|], m2 as [b|]; simpl in Hm; try done. by exists a, b. }
    assert (∀ {Y} (m : gmap cend Y) t, t ≠ i → delete (EPos c) (delete (ENeg c) (kres K t m)) = kres K t m)
      as Hdel.
    { intros Y m t _. rewrite (kres_notin _ _ _ (ENeg c)) by done. by rewrite kres_notin. }
    assert (HdK : dom (new_env c S x A) = dom (knew (Some a1) (Some a2) i c x K)).
    { unfold new_env, knew. rewrite !dom_insert_L, o_dA. done. }
    assert (Hold : ∀ o, o ∈ dom K → o ≠ EPos c ∧ o ≠ ENeg c) by (intros o Ho; split; intros ->; done).
    apply osoup_build.
    - intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
      + split; [|exact (o_ty i _ Hi)].
        rewrite (kenv_of _ _ i (mnew c S x (Some a1) (Some a2) (kenv A K i))); [exact HE|exact HdK| |].
        * rewrite mproj_mnew, o_proj. unfold knew, new_env. rewrite !kres_insert. simpl.
          by rewrite !decide_True.
        * rewrite mctr_mnew, o_ctr. unfold knew, cnew. rewrite !ctrs_insert. simpl.
          by rewrite !decide_True.
      + rewrite kenv_same'.
        * split; [eapply Em_mono; [done|exact (o_other t e0 He0)]|exact (o_ty t e0 He0)].
        * unfold knew, new_env. rewrite !kres_insert. simpl. rewrite !decide_False by done. by apply Hdel.
        * unfold knew. rewrite !ctrs_insert. simpl. rewrite !decide_False by done.
          by rewrite (ctrs_notin _ _ (ENeg c)), ctrs_notin.
    - unfold knew, new_env. rewrite !fmap_insert. simpl. f_equal. f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. unfold knew in Ho. apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]].
      { simpl. rewrite lookup_insert_eq. by eexists. }
      apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]].
      { simpl. rewrite lookup_insert_eq. by eexists. }
      rewrite lookup_insert_is_Some'. right. exact (o_threads o h Ho).
    - intros o. unfold knew. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton.
      intros [->|[->|Ho]]; [left; set_solver|left; set_solver|].
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o Ho) as [H|H]; [left; simpl in H; set_solver|by right].
    - intros o. unfold knew. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton.
      intros [->|[->|Ho]] Hc'; [simpl; tauto|simpl; tauto|]. right; right.
      apply (os_pair _ _ _ _ _ _ _ _ _ Hs o Ho). simpl. destruct Hc' as [|Hc']; [done|].
      destruct (Hold o Ho). destruct o; simpl in Hc'; subst; done.
    - intros o S0 x0 S0' x0' H1 H2.
      refine (pair_frame (λ o (v v' : sty * point), ech o ∈ C ∪ {[c]} → v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) _ _
        ({[EPos c]} ∪ {[ENeg c]}) (cends_dual c) _ _ _ o (S0, x0) (S0', x0') H1 H2).
      + intros o0 Ho. unfold new_env. rewrite !lookup_insert_ne by set_solver. done.
      + intros o0 [S1 x1] [S2 x2] H3 H4 Hc'. simpl.
        assert (o0 ∈ dom K) as Ho0 by (rewrite <-o_dA; by eapply elem_of_dom_2).
        apply elem_of_union in Hc' as [Hc'|Hc'].
        * exact (os_sdual _ _ _ _ _ _ _ _ _ Hs o0 S1 x1 S2 x2 H3 H4 Hc').
        * exfalso. apply elem_of_singleton in Hc'. destruct (Hold o0 Ho0). destruct o0; simpl in Hc'; subst; done.
      + intros o0 [S1 x1] [S2 x2] Ho H3 H4 _. simpl. unfold new_env in H3, H4.
        apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; simpl in H4.
        * rewrite lookup_insert_eq in H3. rewrite lookup_insert_ne, lookup_insert_eq in H4 by discriminate.
          simplify_eq. split; [done|apply seqv_refl].
        * rewrite lookup_insert_eq in H4. rewrite lookup_insert_ne, lookup_insert_eq in H3 by discriminate.
          simplify_eq. split; [by rewrite pt_dual_dual|]. unfold sdual. rewrite dual_involutive. apply seqv_refl.
    - intros o P y P' y' H1 H2.
      refine (pair_frame (λ o (v v' : sty * point), ech o ∈ C ∪ {[c]} → ssub (dual v.1) v'.1) _ _
        ({[EPos c]} ∪ {[ENeg c]}) (cends_dual c) _ _ _ o (P, y) (P', y') H1 H2).
      + intros o0 Ho. unfold new_env. rewrite !lookup_insert_ne by set_solver. done.
      + intros o0 [P1 y1] [P2 y2] H3 H4 Hc'. simpl.
        assert (o0 ∈ dom K) as Ho0 by (rewrite <-o_dA; by eapply elem_of_dom_2).
        apply elem_of_union in Hc' as [Hc'|Hc'].
        * exact (os_pdual _ _ _ _ _ _ _ _ _ Hs o0 P1 y1 P2 y2 H3 H4 Hc').
        * exfalso. apply elem_of_singleton in Hc'. destruct (Hold o0 Ho0). destruct o0; simpl in Hc'; subst; done.
      + intros o0 [P1 y1] [P2 y2] Ho H3 H4 _. simpl. unfold new_env in H3, H4.
        apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; simpl in H4.
        * rewrite lookup_insert_eq in H3. rewrite lookup_insert_ne, lookup_insert_eq in H4 by discriminate.
          simplify_eq. apply ssub_refl.
        * rewrite lookup_insert_eq in H4. rewrite lookup_insert_ne, lookup_insert_eq in H3 by discriminate.
          simplify_eq. rewrite dual_involutive. apply ssub_refl.
    - intros o y Hy. unfold new_env. pose proof (sp_sig _ _ _ _ _ _ _ _ Hs o y Hy) as HA.
      assert (o ∈ dom K) as Ho by (rewrite <-o_dA; by eapply elem_of_dom_2).
      destruct (Hold o Ho). rewrite !lookup_insert_ne by done. done.
    - unfold knew. apply kfin_insert; [by eexists|].
      apply kfin_insert; [by eexists|]. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. unfold knew in Ho. apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]]; [simpl; split; [simpl; lia|simpl; lia]|].
      apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]]; [simpl; split; [simpl; lia|]|exact (os_cap _ _ _ _ _ _ _ _ _ Hs o h Ho)].
      simpl; lia.
    - intros o h h' H1 H2 Hc'. unfold knew in H1, H2.
      apply lookup_insert_Some in H1 as [[<- <-]|[Hn1 H1]].
      { simpl in H2. rewrite lookup_insert_ne, lookup_insert_eq in H2 by discriminate. injection H2 as <-.
        simpl. unfold tsum_ok. simpl. lia. }
      apply lookup_insert_Some in H1 as [[<- <-]|[Hn1' H1]].
      { simpl in H2. rewrite lookup_insert_eq in H2. injection H2 as <-. simpl.
        unfold tsum_ok. simpl. lia. }
      assert (o ∈ dom K) as Ho by (by eapply elem_of_dom_2).
      assert (ech o ∈ C) as HcC.
      { apply elem_of_union in Hc' as [|Hc']; [done|]. apply elem_of_singleton in Hc'.
        destruct (Hold o Ho). destruct o; simpl in Hc'; subst; done. }
      assert (edual o ∈ dom K) as Hd2 by (by apply (os_pair _ _ _ _ _ _ _ _ _ Hs)).
      rewrite !lookup_insert_ne in H2 by (intros Hx; rewrite <-Hx in Hd2; done).
      exact (os_tsum _ _ _ _ _ _ _ _ _ Hs o h h' H1 H2 HcC).
    - intros o h HΣ Ho. unfold knew in Ho.
      assert (o ∉ ({[EPos c]} ∪ {[ENeg c]} : gset cend)) as Hno.
      { intros Hx. apply HcΣ. apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_singleton in Hx as ->;
          [exact (elem_of_chans_of' (EPos c) Σ HΣ)|exact (elem_of_chans_of' (ENeg c) Σ HΣ)]. }
      rewrite !lookup_insert_ne in Ho by set_solver. exact (os_sigcap _ _ _ _ _ _ _ _ _ Hs o h HΣ Ho).
  Qed.

  Lemma o_cfresh i c : c ∉ C → c ∉ chans_of Σ → cfresh c (mproj (kenv A K i)).
  Proof.
    intros Hc HcΣ. destruct (o_notin_K c Hc HcΣ) as [Hp Hn]. rewrite o_proj.
    pose proof (o_kres_sub_dom i A) as Hd. split; intros Hin; [apply Hp|apply Hn]; by apply Hd.
  Qed.

  (** P-Act-New. The creation picks the point, the world and the tickets. *)
  Lemma ostep_new i e c e' :
    Mq !! i = Some e → tstep e (LNew c) e' → c ∉ C → c ∉ chans_of Σ →
    ∃ tn A', tsum_ok (Some N) (tc_m1 tn) (tc_m2 tn) ∧ W ⊑ tc_W tn ∧ soup_invk N η lv (tc_W tn) Σ T
      (lf_next tn (LFState (C, Mq) K Ws) (EvSolo i (LNew c) PickNone) (C ∪ {[c]}, <[i := e']> Mq)) A' U.
  Proof.
    intros He Hst Hc HcΣ. pose proof (o_obl i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    unfold mo_new in HE.
    destruct (HE (o_cfresh i c Hc HcΣ)) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
    exists (TChoice m1 m2 π Wn). eexists _. split; [done|]. split; [done|].
    unfold lf_next. cbn [own_next world_next s_K s_q s_W tc_m1 tc_m2 tc_pt tc_W].
    apply (ostep_create Wn i e' c _ S m1 m2); [done|by rewrite He|done|done|done|].
    eapply mat_cost_E_live; [|exact HS|exact Hlv]. cbn; lia.
  Qed.

  (** P-Act-Spawn. *)
  Lemma ostep_spawn tc i j e v e' :
    Mq !! i = Some e → tstep e (LSpawn v) e' → Mq !! j = None →
    soup_invk N η lv W Σ T
      (lf_next tc (LFState (C, Mq) K Ws) (EvSolo i (LSpawn v) (PickChild j)) (C, <[j := App v EUnit]> (<[i := e']> Mq)))
      A (λ t, if decide (t = j) then TUnit else U t).
  Proof.
    intros He Hst Hj. assert (i ≠ j) as Hij by (intros ->; congruence).
    pose proof (o_obl i e _ e' He Hst) as HE. cbn [MEobl] in HE. unfold mo_spawn in HE.
    destruct HE as (ΨM & Ψr & Hd & HΨ & Hth & Hpar).
    assert (HM : dom ΨM = fends v) by (destruct Hth as (e1 & -> & Hfe & _); exact Hfe).
    destruct (msplit_parts _ _ _ Hd HΨ) as [[HM1 HM2] [Hr1 Hr2]].
    rewrite HM, o_proj, o_ctr in *.
    assert (Hnj : ∀ o h, K !! o = Some h → h.(h_th) ≠ j).
    { intros o h Ho Heq. destruct (o_threads o h Ho) as [? Hx]. congruence. }
    assert (HMi : (fends v) ⊆ dom (kth K i)).
    { rewrite <-HM, <-dom_mproj, HM1, dom_mres, dom_kres. set_solver. }
    destruct Hth as (e0 & -> & _ & _ & _ & Hb).
    destruct (Hb W lv ΨM ∅ EUnit ∅ (wext_refl W) ltac:(cbn; by apply olt_ole) (map_disjoint_empty_r _) eq_refl
                eq_refl (ccall_refl _ _)) as [Hb1 _].
    pose proof (Hb1 Hlv (proj2 (Vm_unit_iff _ _ _ _ _ _) (conj eq_refl eq_refl))) as Hbody.
    rewrite map_union_empty in Hbody.
    assert (Em live (Some (Some N)) lv W ΨM TUnit ∅ None (App (Lam e0) EUnit)) as Hchild.
    { apply (Em_beta live _ lv W _ TUnit ∅ None _ (subst1 EUnit e0)).
      - intros α e'' Hs'. assert (head_step (App (Lam e0) EUnit) α e'') as Hh by head_only.
        inversion Hh; by subst.
      - by apply tstep_head, t_act_app.
      - cbn. intros jb Hjb. eapply Em_down; [exact Hjb|exact Hbody]. }
    assert (HdK : dom A = dom (kspawn (fends (Lam e0)) j K)) by (unfold kspawn; rewrite dom_kmod; exact o_dA).
    unfold lf_next. cbn [own_next s_K s_q].
    apply osoup_build.
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Htj He1]].
      + rewrite decide_True by done. split; [|by right].
        rewrite (kenv_of _ _ j ΨM); [exact Hchild|exact HdK| |].
        * rewrite HM1. by rewrite (kres_kspawn_to _ i).
        * rewrite HM2. by rewrite (ctrs_kspawn_to _ i).
      + rewrite decide_False by done.
        apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
        * split; [|exact (o_ty i e He)].
          rewrite (kenv_of _ _ i Ψr); [|exact HdK| |].
          -- eapply mat_cost_E_live; [|exact Hpar|exact Hlv]. cbn; lia.
          -- rewrite Hr1. by rewrite kres_kspawn_from.
          -- rewrite Hr2. by rewrite ctrs_kspawn_from.
        * assert (∀ {Y} (m : gmap cend Y), mrem (fends (Lam e0)) (kres K t m) = kres K t m) as Hm.
          { intros Y m. apply map_eq_some. intros o w. rewrite lookup_mrem_Some. split; [tauto|].
            intros Hw. split; [done|]. intros Ho. pose proof (HMi o Ho) as Hi.
            apply elem_of_dom_kth in Hi as (h & Hh & Hhi). apply lookup_kres in Hw as [_ (h' & Hh' & Ht)].
            simplify_eq. }
          assert (mrem (fends (Lam e0)) (ctrs K t) = ctrs K t) as Hc.
          { apply map_eq_some. intros o f. rewrite lookup_mrem_Some. split; [tauto|].
            intros Hf. split; [done|]. intros Ho. pose proof (HMi o Ho) as Hi.
            apply elem_of_dom_kth in Hi as (h & Hh & Hhi). apply lookup_ctrs in Hf as (h' & Hh' & Ht & _).
            simplify_eq. }
          rewrite kenv_same'.
          -- split; [exact (o_other t e1 He1)|exact (o_ty t e1 He1)].
          -- rewrite kres_kspawn_from by done. apply Hm.
          -- rewrite ctrs_kspawn_from by done. apply Hc.
    - apply map_eq. intros o. rewrite !lookup_fmap, lookup_kspawn. pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs o) as Hp.
      cbn [s_K] in Hp. rewrite Hp. destruct (K !! o); simpl; [|done]. by case_decide.
    - intros o h Ho. rewrite lookup_kspawn in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
      case_decide; simpl; rewrite !lookup_insert_is_Some'; [by left|].
      destruct (decide (h0.(h_th) = i)); [by right; left|]. right; right. exact (o_threads o h0 Ho).
    - intros o Ho. unfold kspawn in Ho. rewrite dom_kmod in Ho. exact (os_closed _ _ _ _ _ _ _ _ _ Hs o Ho).
    - intros o Ho Hc. unfold kspawn in *. rewrite dom_kmod in Ho |- *. exact (os_pair _ _ _ _ _ _ _ _ _ Hs o Ho Hc).
    - exact (os_sdual _ _ _ _ _ _ _ _ _ Hs).
    - exact (os_pdual _ _ _ _ _ _ _ _ _ Hs).
    - exact (sp_sig _ _ _ _ _ _ _ _ Hs).
    - apply kfin_kspawn. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_kspawn, (os_cap _ _ _ _ _ _ _ _ _ Hs).
    - apply ktsumC_kspawn, (os_tsum _ _ _ _ _ _ _ _ _ Hs).
    - apply ksigcap_kspawn, (os_sigcap _ _ _ _ _ _ _ _ _ Hs).
  Qed.
End ostep.
