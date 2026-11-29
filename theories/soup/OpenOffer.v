(** * The open soup invariant across offers (P_LF v2, stage 3)

    Select, branch, close, link and receive on an interface end keep
    [oinv] at the interface and world the run reads. *)

From stdpp Require Import relations.
From GV Require Export soup.OpenRuns.

Lemma istep_offer_inv q i σ q' : istep q (EvOffer i σ) q' →
  ∃ e e', q.2 !! i = Some e ∧ tstep e (LSess σ) e' ∧ subjs σ ## q.1 ∧ q' = (q.1 ∖ sentc σ, <[i := e']> q.2).
Proof. inversion 1; subst. simpl. eauto 10. Qed.

Section offers.
  Context (N : nat) (T : ty).

  Lemma off_sel Ψ W a A U i o b q' Kc Ψ' W' :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SSel o b)) q' →
    ooffer live (Some N) (s_q a).1 (SSel o b) Ψ W Ψ' W' Kc →
    ∃ A', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) (koffer i (SSel o b) ∅ (s_K a)) W') A' U.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (Hs & Hu & Hst) Hstep (-> & -> & S0 & x & fm & S1 & S2 & HΨ & Hun & ->).
    destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
    assert (ech o ∉ C) as Hc by (simpl in Hsub; set_solver).
    simpl. rewrite (difference_empty_L C), (union_empty_r_L C).
    assert (HA : A !! o = Some (S0, x)).
    { apply (sp_sig _ _ _ _ _ _ _ _ (Hs ozero)). rewrite lookup_mproj, HΨ. done. }
    assert (kpt K o = x) as Hx by exact (os_kpt _ _ _ _ _ _ _ _ _ (Hs ozero) o S0 x HA).
    rewrite Hx.
    exists (<[o := (bsel b S1 S2, sel_pt x b)]> A). split_and!.
    - intros n. destruct (ooffer_select N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n))
        i e e' o b He Ht Hc) as (S0' & x' & S1' & S2' & h & HA' & Hu' & HK & Hs').
      rewrite HA in HA'. injection HA' as <- <-. rewrite Hun in Hu'. injection Hu' as <- <-.
      rewrite mproj_insert. simpl. eapply soup_invk_setW. exact Hs'.
    - eapply uok_upd; [by eexists|exact Hu].
    - assert (o ∈ dom K) as HoK.
      { destruct Hst as (Hv & _). apply (Hv o). by eapply elem_of_dom_2. }
      apply elem_of_dom in HoK as [h HK]. unfold kact. rewrite kcap_ktick, (kcap_lookup _ _ _ HK).
      exact (ostat_act Ψ C M _ K Ws W o i _ _ _ fm h Hst HΨ HK).
  Qed.
End offers.

Section offers2.
  Context (N : nat) (T : ty).

  Lemma off_bra Ψ W a A U i o b q' Kc Ψ' W' :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SBra o b)) q' →
    ooffer live (Some N) (s_q a).1 (SBra o b) Ψ W Ψ' W' Kc →
    ∃ A', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) (koffer i (SBra o b) ∅ (s_K a)) W') A' U.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (Hs & Hu & Hst) Hstep (-> & -> & S0 & x & fm & S1 & S2 & HΨ & Hun & ->).
    destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
    assert (ech o ∉ C) as Hc by (simpl in Hsub; set_solver).
    simpl. rewrite (difference_empty_L C), (union_empty_r_L C).
    assert (HA : A !! o = Some (S0, x)).
    { apply (sp_sig _ _ _ _ _ _ _ _ (Hs ozero)). rewrite lookup_mproj, HΨ. done. }
    assert (kpt K o = x) as Hx by exact (os_kpt _ _ _ _ _ _ _ _ _ (Hs ozero) o S0 x HA).
    rewrite Hx.
    exists (<[o := (bsel b S1 S2, bra_pt x b)]> A). split_and!.
    - intros n. destruct (ooffer_branch N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n))
        i e e' o b He Ht Hc) as (S0' & x' & S1' & S2' & h & HA' & Hu' & HK & Hs').
      rewrite HA in HA'. injection HA' as <- <-. rewrite Hun in Hu'. injection Hu' as <- <-.
      rewrite mproj_insert. simpl. eapply soup_invk_setW. exact Hs'.
    - eapply uok_upd; [by eexists|exact Hu].
    - assert (o ∈ dom K) as HoK.
      { destruct Hst as (Hv & _). apply (Hv o). by eapply elem_of_dom_2. }
      apply elem_of_dom in HoK as [h HK]. unfold kact. rewrite kcap_ktick, (kcap_lookup _ _ _ HK).
      exact (ostat_act Ψ C M _ K Ws W o i _ _ _ fm h Hst HΨ HK).
  Qed.

  Lemma off_close Ψ W a A U i o q' Kc Ψ' W' :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SClose o)) q' →
    ooffer live (Some N) (s_q a).1 (SClose o) Ψ W Ψ' W' Kc →
    ∃ A', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) (koffer i (SClose o) ∅ (s_K a)) W') A' U.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (Hs & Hu & Hst) Hstep (-> & -> & S0 & x & fm & HΨ & Hun & ->).
    destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
    assert (ech o ∉ C) as Hc by (simpl in Hsub; set_solver).
    simpl. rewrite (difference_empty_L C), (union_empty_r_L C).
    exists (mrem {[o]} A). rewrite <-mrem_singleton. split_and!.
    - intros n. pose proof (ooffer_close N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n))
        i e e' o He Ht Hc) as Hs'.
      rewrite mproj_mrem. eapply soup_invk_setW. exact Hs'.
    - eapply uok_upd; [by eexists|exact Hu].
    - apply (ostat_drop Ψ C M _ K Ws W {[o]} _ Hst).
      + apply singleton_subseteq_l. by eapply elem_of_dom_2.
      + apply kview_ktick, kview_mrem. apply Hst.
      + unfold ktick. by rewrite dom_kmod.
  Qed.

  Lemma off_link Ψ W a A U i os q' Kc Ψ' W' :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SLink os)) q' →
    ooffer live (Some N) (s_q a).1 (SLink os) Ψ W Ψ' W' Kc →
    ∃ A', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) (koffer i (SLink os) ∅ (s_K a)) W') A' U.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (Hs & Hu & Hst) Hstep (-> & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & Hne & H1 & H2 & ->).
    destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
    assert (ech o1 ∉ C ∧ ech o2 ∉ C) as [Hc1 Hc2].
    { simpl in Hsub. split; intros Hx.
      - apply (Hsub (ech o1)); [|exact Hx]. apply elem_of_map. exists o1. split; [done|set_solver].
      - apply (Hsub (ech o2)); [|exact Hx]. apply elem_of_map. exists o2. split; [done|set_solver]. }
    simpl. rewrite (difference_empty_L C), (union_empty_r_L C).
    exists (mrem ({[o1]} ∪ {[o2]}) A). change (delete o1 (delete o2 Ψ)) with (kdel2 o1 o2 Ψ). rewrite <-mrem_kdel2.
    split_and!.
    - intros n. pose proof (ooffer_link N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n))
        i e e' o1 o2 He Ht Hc1 Hc2) as Hs'.
      rewrite mproj_mrem. eapply soup_invk_setW. exact Hs'.
    - eapply uok_upd; [by eexists|exact Hu].
    - apply (ostat_drop Ψ C M _ K Ws W _ _ Hst).
      + apply elem_of_dom_2 in H1, H2. set_solver.
      + apply kview_mrem. apply Hst.
      + done.
  Qed.
End offers2.

(** ** A receive *)

Lemma epos_ech o : EPos (ech o) = o ∨ EPos (ech o) = edual o.
Proof. destruct o; simpl; auto. Qed.

Lemma ostat_recv Ψu C M M' K1 Ws Ws' i (Ψin : menv) :
  ostat Ψu (LFState (C, M) K1 Ws) → set_map ech (dom Ψin) ## C → recv_ok (mproj Ψu) (mproj Ψin) → mwf Ψin →
  ostat (mrecv_env Ψu Ψin) (LFState (C ∪ recv_back (mproj Ψu) (mproj Ψin), M') (K1 ∪ kin i Ψin) Ws').
Proof.
  intros (Hv & Hw & Hf & Hc & Hh) HC Hrok Hwf. simpl in *.
  assert (HinC : ∀ p, p ∈ dom Ψin → ech p ∉ C).
  { intros p Hp Hx. apply (HC (ech p)); [by apply elem_of_map_2|done]. }
  assert (HinΣ : ∀ p, p ∈ dom Ψin → p ∉ dom Ψu).
  { intros p Hp. rewrite <-dom_mproj. apply (proj1 Hrok). by rewrite dom_mproj. }
  assert (Hd : ∀ p, p ∈ dom Ψin → p ∉ dom K1).
  { intros p Hp HK. apply (HinΣ p Hp). apply Hv. split; [done|by apply HinC]. }
  assert (HΨK : ∀ p, p ∈ dom Ψu → p ∈ dom K1 ∧ ech p ∉ C) by (intros p; apply Hv).
  split_and!.
  - intros p. cbn [s_K s_q fst snd]. split.
    + rewrite dom_mrecv_env, (recv_env_dom _ _ _ Hrok), dom_union_L, dom_kin, elem_of_union, elem_of_union,
        recv_back_elem, !dom_mproj. split.
      * intros [[Hp Hn]|(Hp & Hn1 & Hn2)].
        -- destruct (HΨK p Hp) as [HpK HpC]. split; [by left|]. intros [Hx|(p' & Hp' & E & _)]; [done|].
           destruct (ech_inj_dual' _ _ E) as [Ee|Ee].
           ++ rewrite Ee in Hp'. by apply (HinΣ p).
           ++ rewrite Ee in Hp'. done.
        -- split; [by right|]. intros [Hx|(p' & Hp' & E & Hb)]; [by apply (HinC p)|].
           destruct (ech_inj_dual' _ _ E) as [Ee|Ee].
           ++ rewrite Ee in Hb. tauto.
           ++ rewrite Ee in Hp'. done.
      * intros [[HpK|HpK] Hn].
        -- assert (ech p ∉ C) as HpC by tauto. assert (p ∈ dom Ψu) as Hp by (apply Hv; done).
           left. split; [done|]. intros Hx. apply Hn. right. exists (edual p). split; [done|].
           rewrite ech_edual, edual_edual. split; [done|by left].
        -- right. split; [done|]. split; intros Hx; apply Hn; right; exists p; split_and!; auto.
    + intros h en Hh1 He. apply mrecv_env_lookup in He as [[He _]|[He _]].
      * assert (p ∈ dom K1) as HpK by (apply HΨK; by eapply elem_of_dom_2).
        apply elem_of_dom in HpK as [h1 Hh1']. rewrite (lookup_union_Some_l _ _ _ _ Hh1') in Hh1. injection Hh1 as <-.
        exact (proj2 (Hv p) h1 en Hh1' He).
      * assert (K1 !! p = None) as HpK by (apply not_elem_of_dom, Hd; by eapply elem_of_dom_2).
        rewrite lookup_union_r in Hh1 by done. apply lookup_kin in Hh1 as (en' & He' & ->).
        rewrite He in He'. injection He' as <-. simpl. split; apply fle_refl.
  - by apply mwf_mrecv_env.
  - rewrite mproj_mrecv_env. by apply pfree_recv_env.
  - rewrite mproj_mrecv_env. apply disjoint_union_r. split; [|symmetry; by apply recv_back_env_disj].
    apply elem_of_disjoint. intros c Hc1 Hpc. apply elem_of_chans_of_iff in Hc1 as (p & Hp & <-).
    apply (recv_env_dom _ _ _ Hrok) in Hp as [[Hp _]|[Hp _]].
    + apply (Hc (ech p)); [apply elem_of_chans_of_iff; by exists p|done].
    + rewrite dom_mproj in Hp. exact (HinC p Hp Hpc).
  - intros c Hcc. cbn [s_K s_q fst snd] in *. rewrite dom_union_L, dom_kin. apply elem_of_union in Hcc as [Hcc|Hcc].
    + apply elem_of_union. left. by apply Hh.
    + apply recv_back_elem in Hcc as (p & Hp & <- & Hb). rewrite !dom_mproj in Hp, Hb.
      destruct (epos_ech p) as [->| ->]; [set_solver|].
      destruct Hb as [Hb|Hb]; [apply elem_of_union; left; by apply HΨK|set_solver].
Qed.

Lemma mrecv_ok_real N (Ψu Ψin Θ : menv) : mle Θ Ψu → mrecv_ok N Ψu Ψin →
  ∀ o' en en', Ψin !! o' = Some en → (Θ ∪ Ψin) !! edual o' = Some en' → mpair N en en'.
Proof.
  intros Hle Hok o' en en' Hin H. pose proof (Hle (edual o')) as Hl.
  apply lookup_union_Some_raw in H as [H|[Hn H]].
  - rewrite H in Hl. destruct (Ψu !! edual o') as [en''|] eqn:Eu; inversion Hl as [? ? Hel|]; subst.
    destruct Hel as (E1 & _ & E3). apply mpair_sym. apply (mpair_mono N en''); [done|rewrite E1; apply ssub_refl|].
    apply mpair_sym. apply (Hok o' en en'' Hin). apply lookup_union_Some_raw. by left.
  - rewrite Hn in Hl. destruct (Ψu !! edual o') eqn:Eu; inversion Hl. apply (Hok o' en en' Hin). apply lookup_union_Some_raw. right. by rewrite Eu.
Qed.

Section recv.
  Context (N : nat) (T : ty).

  Lemma off_recv Ψ W a A U i o w q' Kc Ψ' W' Ψin :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SRecv o w)) q' →
    ooffer_x live (Some N) (s_q a).1 (SRecv o w) Ψ W Ψ' W' Kc Ψin →
    ∃ A', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) (koffer i (SRecv o w) Ψin (s_K a)) W') A' U.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (Hs & Hu & Hst) Hstep (HW & S0 & x & fm & m & U0 & S & HΨ & Hun & HC & Hrok & Hcn & HV & -> & ->).
    destruct Hcn as (Hwf & Hmok & Hcap).
    destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
    assert (ech o ∉ C) as Hc by (simpl in Hsub; set_solver).
    simpl. rewrite (difference_empty_L C).
    assert (HA : A !! o = Some (S0, x)).
    { apply (sp_sig _ _ _ _ _ _ _ _ (Hs ozero)). rewrite lookup_mproj, HΨ. done. }
    assert (kpt K o = x) as Hx by exact (os_kpt _ _ _ _ _ _ _ _ _ (Hs ozero) o S0 x HA).
    rewrite Hx.
    assert (o ∈ dom K) as HoK.
    { destruct Hst as (Hv & _). apply (Hv o). by eapply elem_of_dom_2. }
    apply elem_of_dom in HoK as [h HK].
    set (Ψu := <[o := ((S, (pt_shift 1 x)), (fm.2, fm.2))]> Ψ) in *.
    set (A1 := <[o := (S, (pt_shift 1 x))]> A). set (K1 := kact o i (pt_shift 1 x) (ktick i i ∅ K)).
    assert (Hst1 : ostat Ψu (LFState (C, M) K1 Ws)).
    { unfold K1, kact. rewrite kcap_ktick, (kcap_lookup _ _ _ HK).
      exact (ostat_act Ψ C M M K Ws Ws o i _ _ _ fm h Hst HΨ HK). }
    assert (HdA : dom A1 = dom K1).
    { unfold A1, K1, kact, ktick. rewrite !dom_insert_L, dom_kmod, (os_domA _ _ _ _ _ _ _ _ _ (Hs ozero)). done. }
    assert (Hsig1 : ∀ p sx, mproj Ψu !! p = Some sx → A1 !! p = Some sx).
    { intros p sx Hp. unfold Ψu, A1 in *. rewrite mproj_insert in Hp.
      apply lookup_insert_Some in Hp as [[<- <-]|[Hne Hp]]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. exact (sp_sig _ _ _ _ _ _ _ _ (Hs ozero) p sx Hp). }
    pose proof (kview_mle' C K1 A1 Ψu HdA Hsig1 (proj1 Hst1)) as Hle.
    assert (Hrok' : recv_ok (<[o := (S, (pt_shift 1 x))]> (mproj Ψ)) (mproj Ψin)) by (unfold Ψu in Hrok; by rewrite mproj_insert in Hrok).
    exists (A1 ∪ mproj Ψin). split_and!.
    - intros n. pose proof (ooffer_recv N (ktop N) (ktop_top N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U
        (Hs (osucc n)) i e e' o w S0 x m U0 S W' W' Ψin He Ht Hc HA Hun HW HC Hrok'
        (mrecv_ok_real _ _ _ _ Hle Hmok) Hwf Hcap (HV n)) as Hs'.
      unfold Ψu. rewrite mproj_mrecv_env, mproj_insert. exact Hs'.
    - eapply uok_upd; [by eexists|exact Hu].
    - exact (ostat_recv Ψu C M _ K1 Ws W' i Ψin Hst1 HC Hrok Hwf).
  Qed.
End recv.

(** ** Every offer but a send *)

Section off.
  Context (N : nat) (T : ty).

  Theorem ooff_all Ψ W a A U i σ q' Kc Ψ' W' X :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i σ) q' →
    ooffer_x live (Some N) (s_q a).1 σ Ψ W Ψ' W' Kc X → (∀ o v, σ ≠ SSend o v) →
    ∃ K', osuccX a (Some (EvOffer i σ)) X K' ∧ ∃ A' U', oinv N T Ψ' W' (LFState (q'.1 ∪ Kc, q'.2) K' W') A' U'.
  Proof.
    intros Hi Hst Ho Hns.
    assert (∀ K', (∀ o v, σ ≠ SRecv o v) → osuccK a (Some (EvOffer i σ)) K' → osuccX a (Some (EvOffer i σ)) X K') as HX.
    { intros K' Hr Hk. split; [done|]. intros i' o' w' E. injection E as -> ->. by destruct (Hr o' w'). }
    destruct σ as [o v|o v|o|o b|o b|os].
    - by destruct (Hns o v).
    - destruct (off_recv N T _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho) as (A' & H).
      eexists. split; [|by exists A', U]. split; [right; by exists i, (SRecv o v), X|].
      intros i' o' w' E. by injection E as -> -> ->.
    - destruct (off_close N T _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho) as (A' & H).
      eexists. split; [apply HX; [done|right; by exists i, (SClose o), ∅]|by exists A', U].
    - destruct (off_sel N T _ _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho) as (A' & H).
      eexists. split; [apply HX; [done|right; by exists i, (SSel o b), ∅]|by exists A', U].
    - destruct (off_bra N T _ _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho) as (A' & H).
      eexists. split; [apply HX; [done|right; by exists i, (SBra o b), ∅]|by exists A', U].
    - destruct (off_link N T _ _ _ _ _ _ _ _ _ _ _ Hi Hst Ho) as (A' & H).
      eexists. split; [apply HX; [done|right; by exists i, (SLink os), ∅]|by exists A', U].
  Qed.

  (** The received ends are new to the soup (F2). *)
  Lemma recv_fresh Ψ W a A U i o w q' Ψ' W' Kc X :
    oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SRecv o w)) q' →
    ooffer_x live (Some N) (s_q a).1 (SRecv o w) Ψ W Ψ' W' Kc X →
    ∀ e, e ∈ dom X → ech e ∉ (s_q a).1 ∧ s_K a !! e = None ∧ e ≠ o.
  Proof.
    destruct a as [[C M] K Ws]. simpl.
    intros (_ & _ & Hv & _) _ (_ & S0 & x & fm & m & U0 & S & HΨ & _ & HC & [Hrok _] & _) e He.
    assert (ech e ∉ C) as HeC by (intros Hx; apply (HC (ech e)); [by apply elem_of_map_2|done]).
    assert (e ∉ dom (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) as Hn.
    { rewrite <-dom_mproj. apply Hrok. by rewrite dom_mproj. }
    rewrite dom_insert_L, elem_of_union, elem_of_singleton in Hn.
    split_and!; [done| |naive_solver].
    apply not_elem_of_dom. intros HK. apply Hn. right. apply (Hv e). by split.
  Qed.
End off.
