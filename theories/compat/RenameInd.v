(** * E under a renaming, at one unfolding, at every mode (P-Term)

    The forward simulation of relation/MRename.v, stated for one unfolding
    of E with any reader X closed under renaming ([merel_ren]):

      MEbody_rename : merel_ren X → kinj h Ψ → e ∈ E⟦Ψ ⊢ T⟧^F →
        MEbody … X W Ψ T F d e → MEbody … X W (mren h Ψ) T F d (emap h e)

    and from it the induction over the steps of cost 0 whose predicate is
    closed under renaming ([Em_ind_ren]). P-Term reads a link of a single
    thread through it: the thread after a link is renamed. *)

From GV Require Export compat.Rename relation.MRename.

Section ren_ind.
  Context (κ : ctable) (cm : option mode).

  Definition merel_ren (X : merel) : Prop :=
    ∀ W Ψ T F d e h, kinj h Ψ → X W Ψ T F d e → X W (mren h Ψ) T F d (emap h e).

  Lemma MEbody_rename n (Xr : merel) W Ψ T0 F d e h :
    merel_ren Xr → kinj h Ψ → Em κ cm n W Ψ T0 F d e →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xr W Ψ T0 F d e →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) Xr W (mren h Ψ) T0 F d (emap h e).
  Proof.
    intros HX Hk HE Hb.
    set (X := set_map (D:=gset chan) ech (dom Ψ) ∪ fchans e).
    assert (∀ o, o ∈ dom Ψ → ech o ∈ X) as HXd.
    { intros o Ho. apply elem_of_union_l, elem_of_map. by exists o. }
    assert (∀ h', (∀ o, ech o ∈ X → h' o = h o) → emap h' e = emap h e) as Hee.
    { intros h' Hh'. apply emap_ext_on. intros o Ho. apply Hh'.
      apply elem_of_union_r, elem_of_fchans. by exists o. }
    assert (∀ c, c ∉ X → cfresh c (mproj Ψ)) as Hcf.
    { intros c Hc. unfold cfresh. rewrite dom_mproj.
      split; intros Hin; apply Hc, elem_of_union_l, elem_of_map; eexists; (split; [|exact Hin]); done. }
    apply MEbody_intro. intros W1 HW1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ Hb HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    assert (∀ σ e', tstep e (LSess σ) e' → sends σ ⊆ dom Ψ) as Hsends.
    { intros σ e' Hst. exact (Em_sends_any κ cm n W Ψ T0 F d e σ e' HE Hst). }
    assert (∀ Wx c Ψ' d' e' h', kinj h' Ψ' →
      mat_cost_E n c (Em κ cm) Xr Wx Ψ' T0 F d' e' →
      mat_cost_E n c (Em κ cm) Xr Wx (mren h' Ψ') T0 F d' (emap h' e')) as HacW.
    { intros Wx c Ψ' d' e' h' Hk' [A1 A2]. split.
      - intros Hc. apply HX; [done|]. by apply A1.
      - intros Hc j Hj. apply Em_rename; [done|]. by apply A2. }
    pose proof (HacW W1) as Hac.
    assert (∀ (M : menv) o v, dom M ⊆ dom Ψ → o ∈ dom Ψ → kinj h (<[o := v]> M)) as Hkins.
    { intros M o v HM Ho. eapply kinj_mono; [|exact Hk]. rewrite dom_insert_L. set_solver. }
    assert (∀ (M : menv), dom M ⊆ dom Ψ → kinj h M) as Hksub.
    { intros M HM. by eapply kinj_mono. }
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - (* (stop) *)
      intros Hi. apply irred_emap in Hi. apply Vm_rename; [done|]. by apply Hs.
    - (* (ready) *)
      intros Hni. apply mready_rename; [done|done|]. apply Hr. intros Hi. by apply Hni, irred_emap.
    - (* O-Beta *)
      intros x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = ABeta) as -> by (destruct a; simpl in Ho; try contradiction; done).
      destruct (act_offer e ABeta LBeta Ha I) as [e0 He0].
      rewrite (tstep_emap_back h h e LBeta x LBeta e0 Hst He0 I eq_refl eq_refl).
      apply (Hac _ _ _ _ h Hk). by apply H1.
    - (* O-Force *)
      intros x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = AForce) as -> by (destruct a; simpl in Ho; try contradiction; done).
      destruct (act_offer e AForce LForce Ha I) as [e0 He0].
      rewrite (tstep_emap_back h h e LForce x LForce e0 Hst He0 I eq_refl eq_refl).
      destruct (H3 e0 He0) as [Hc A]. split.
      + revert Hc. apply cnt_map. intros _ [Hsp H1d]. split; [|done].
        rewrite gren_dom by done. by apply ren_fspare.
      + rewrite mtick_mren by done. apply Hac; [apply Hksub; by rewrite dom_mtick|exact A].
    - (* O-New *)
      intros c x Hst Hc. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = ANew) as -> by (destruct a; simpl in Ho; try contradiction; by subst).
      destruct (fresh_pull h {[c]} X) as (kc & h' & K1 & _ & K3 & K4 & _).
      assert (kc c ∉ X) as Hc'' by (apply K1; set_solver).
      assert (h' (EPos (kc c)) = EPos c) as Hp by (apply (K3 (EPos c)); set_solver).
      assert (h' (ENeg (kc c)) = ENeg c) as Hn by (apply (K3 (ENeg c)); set_solver).
      destruct (act_offer e ANew (LNew (kc c)) Ha I) as [e0 He0].
      assert (lnew_ok h' (LNew (kc c))) as Hok by (unfold lnew_ok, gpol, gch; rewrite Hp; simpl; by rewrite Hn).
      assert (lmap h' (LNew (kc c)) = LNew c) as Hl by (simpl; unfold gch; by rewrite Hp).
      rewrite (tstep_emap_back h h' e _ x _ e0 Hst He0 Hok Hl (Hee h' K4)).
      destruct (H2 (kc c) e0 He0 (Hcf _ Hc'')) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|].
      destruct (mren_mnew h h' Ψ c (kc c) S π m1 m2 Hk Hc (Hcf _ Hc'') Hp Hn) as [Hk1 Heq].
      { intros o1 Ho1. by apply K4, HXd. }
      rewrite <-Heq. by apply HacW.
    - (* O-Spawn *)
      intros w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | |v| | | | | | |]; simpl in Ho; try contradiction. subst w.
      destruct (act_offer e (ASpawn v) (LSpawn v) Ha eq_refl) as [e0 He0].
      assert (lmap h (LSpawn v) = LSpawn (emap h v)) as Hl by reflexivity.
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H4 _ _ He0) as (ΨM & Ψr & A1 & -> & A4 & A5).
      assert (kinj h ΨM) as KM by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      assert (kinj h Ψr) as Kr by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      exists (mren h ΨM), (mren h Ψr). split_and!.
      + by apply gren_disjoint.
      + by apply gren_union.
      + destruct A4 as (e1 & -> & Hlb & Hc & HA). exists (emap h e1).
        split_and!.
        * done.
        * rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
        * revert Hc. apply cnt_map. intros _. by apply ren_cabove.
        * intros W' j Ψ0' Ψ' w' F0 HW Hj Hd Hub Hp Hc'.
          destruct (gpull_facts h ΨM Ψ0' KM Hp) as (Hdom & Hren0 & Hp0 & _).
          assert (cnt cm (λ _, ccall (Some 0) (mctr ΨM) (mctr (gpull h ΨM Ψ0')))) as Hcc.
          { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
          destruct (HA W' j (gpull h ΨM Ψ0') ∅ EUnit F0 HW Hj (map_disjoint_empty_r _) Hub Hp0 Hcc)
            as [B1 B2].
          assert (kinj h (gpull h ΨM Ψ0')) as Hkc by (apply (kinj_mono _ ΨM); [by rewrite Hdom|done]).
          split.
          -- intros Hjn Hu. apply Vm_unit_iff in Hu as [-> ->]. rewrite map_union_empty.
             rewrite map_union_empty in B1. rewrite <-Hren0.
             change EUnit with (emap h EUnit). rewrite <-emap_subst1.
             apply Em_rename; [done|]. apply B1; [done|by apply Vm_unit_iff].
          -- intros Hb0 [-> ->]. rewrite map_union_empty.
             pose proof (B2 Hb0 (conj eq_refl eq_refl)) as B3. rewrite map_union_empty in B3.
             rewrite <-Hren0. change EUnit with (emap h EUnit). rewrite <-emap_subst1.
             apply HX; [done|exact B3].
      + by apply Hac.
    - (* O-Send *)
      intros o' w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | |o v| | | | |]; simpl in Ho; try contradiction. destruct Ho as (<- & <-).
      destruct (act_offer e (ASend o v) (LSess (SSend o v)) Ha
        (conj eq_refl eq_refl)) as [e0 He0].
      assert (lmap h (LSess (SSend o v)) = LSess (SSend (h o) (emap h v))) as Hl by reflexivity.
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H5 _ _ _ He0) as (S0 & x0 & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      assert (dom ΨM ∪ dom Ψr ⊆ dom Ψ ∖ {[o]}) as Hdd by (rewrite <-dom_union_L, <-A4, dom_delete_L; done).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      assert (kinj h (ΨM ∪ Ψr)) as KMr by (apply Hksub; set_solver).
      assert (kinj h ΨM) as KM by (apply Hksub; set_solver).
      assert (kinj h Ψr) as Kr by (apply Hksub; set_solver).
      exists S0, x0, fm, m', U, S, (mren h ΨM), (mren h Ψr). split_and!.
      + by apply gren_lookup.
      + done.
      + by apply gren_disjoint.
      + rewrite <-gren_union by done. rewrite <-A4. rewrite gren_delete; [done|done|done].
      + unfold mact in *. revert A5. apply cnt_map. intros _. by apply ren_cact.
      + rewrite mtick_mren by done. destruct A6 as [B1 B2].
        assert (kinj h (mtick ΨM)) as KMt by (apply Hksub; rewrite dom_mtick; set_solver).
        split.
        * intros Hc. apply Vm_rename; [done|]. by apply B1.
        * intros Hc j Hj Hj'. apply Vm_rename; [done|]. by apply B2.
      + rewrite (mtick_mren h Ψr Kr).
        rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
        apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A7].
    - (* O-Recv *)
      intros o' w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | |o| | | | | |]; simpl in Ho; try contradiction. destruct Ho as [<- Hw].
      destruct (act_offer e (ARecv o) (LSess (SRecv o EUnit)) Ha (conj eq_refl I)) as [e00 He00].
      destruct (H6 _ _ _ He00) as (S0 & x0 & fm & m' & U & S & A1 & A2 & A2' & _).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, m', U, S. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      intros j Ψw Hj Hd HVw. pose proof (c_take_pos κ).
      destruct (mpull_value κ cm j W1 (payload_at m' U x0) h Ψ Ψw w X (λ W' Ψ' v' h0 Hk0 Hv', Vm_rename κ cm j W' Ψ' _ v' h0 Hk0 Hv') Hk
        ltac:(set_solver) Hd HVw) as (h' & w0 & Ψ0 & Hw0 & Hd0 & Hww & Hext & Hk' & Hren & _).
      assert (is_val w0) as Hv0 by (rewrite <-Hww, is_val_emap in Hw; done).
      destruct (act_offer e (ARecv o) (LSess (SRecv o w0)) Ha (conj eq_refl Hv0)) as [e0 He0].
      assert (h' o = h o) as Hho by (apply Hext, HXd; done).
      assert (lmap h' (LSess (SRecv o w0)) = LSess (SRecv (h o) w)) as Hl by (simpl; by rewrite Hww, Hho).
      rewrite (tstep_emap_back h h' e _ x _ e0 Hst He0 I Hl (Hee h' Hext)).
      destruct (H6 _ _ _ He0) as (S0' & x0' & fm' & m'' & U' & S' & A1' & A2'' & _ & A3').
      rewrite A1 in A1'. injection A1' as <- <- <-. rewrite A2 in A2''. injection A2'' as <- <- <-.
      assert (Em κ cm j W1 (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψ0) T0 F (ftick d) e0) as HE0
        by (apply A3'; [exact Hj|done|done]).
      rewrite <-insert_union_l in HE0.
      assert (kinj h' (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ ∪ Ψ0))) as Hk2.
      { eapply kinj_mono; [|exact Hk']. rewrite dom_insert_L, !dom_union_L, dom_mtick. set_solver. }
      pose proof (Em_rename κ cm j W1 _ T0 F _ e0 h' Hk2 HE0) as HR.
      assert (kinj h' (mtick Ψ ∪ Ψ0)) as Hk3.
      { eapply kinj_mono; [|exact Hk']. rewrite !dom_union_L, dom_mtick. set_solver. }
      rewrite gren_insert, gren_union, Hren, Hho in HR by done.
      rewrite (gren_ext h' h (mtick Ψ)) in HR.
      + rewrite mtick_mren by done. by rewrite insert_union_l in HR.
      + intros o1 Ho1. apply Hext, HXd. by rewrite dom_mtick in Ho1.
    - (* O-Close *)
      intros o' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | |o| | | |]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H7 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite <-(gren_delete h Ψ o Hk HoΨ).
      rewrite (mtick_mren h (delete o Ψ)) by (apply Hksub; rewrite dom_delete_L; set_solver).
      apply Hac; [apply Hksub; rewrite dom_mtick, dom_delete_L; set_solver|exact A3].
    - (* O-Select *)
      intros o' i x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | |o i0| |]; simpl in Ho; try contradiction. destruct Ho as [<- <-].
      destruct (act_offer e (ASel o i0) (LSess (SSel o i0)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H8 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A3].
    - (* O-Branch *)
      intros o' i x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | | |o |]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (ABra o) (LSess (SBra o i)) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H9 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A3].
    - (* O-Link *)
      intros os' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | |o1 o2| | |]; simpl in Ho; try contradiction. subst os'.
      destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e0 He0].
      assert (lmap h (LSess (SLink ({[o1]} ∪ {[o2]}))) = LSess (SLink ({[h o1]} ∪ {[h o2]}))) as Hl
        by (simpl; by rewrite set_map_upair).
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H10 _ _ He0) as (p1 & p2 & S1 & S2 & x0 & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      assert ({[o1]} ∪ {[o2]} ⊆ dom Ψ) as Hos.
      { rewrite A1. apply elem_of_dom_2 in A3, A4. set_solver. }
      exists (h p1), (h p2), S1, S2, x0, fm1, fm2. split_and!.
      + rewrite <-set_map_upair, A1, set_map_union_L, !set_map_singleton_L. done.
      + intros Heq. apply A2. exact (Hk p1 p2 _ _ A3 A4 Heq).
      + by apply gren_lookup.
      + by apply gren_lookup.
      + done.
      + revert A5'. apply cnt_map. intros N0 [Hpl Hlk].
        rewrite <-set_map_upair. split; [by apply ren_plink|by apply ren_lok].
      + rewrite <-(gren_delete h Ψ p2); [|done|by eapply elem_of_dom_2].
        rewrite <-(gren_delete h (delete p2 Ψ) p1); [|apply Hksub; set_solver|].
        * apply Hac; [|done]. apply Hksub. set_solver.
        * apply elem_of_dom. rewrite lookup_delete_ne; [by eexists|done].
    - (* O-Discard *)
      intros o' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | | | |o]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (ADiscard o) (LDiscard o) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H11 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done|].
      rewrite <-(gren_delete h Ψ o Hk HoΨ).
      apply Hac; [apply Hksub; rewrite dom_delete_L; set_solver|exact A3].
  Qed.

  (** The predicate Φ at every renaming. *)
  Definition Φren (Φ : merel) : merel :=
    λ W Ψ T F d e, ∀ h, kinj h Ψ → Φ W (mren h Ψ) T F d (emap h e).

  Lemma Em_ind_ren n (Φ : merel) :
    (∀ W Ψ T F d e,
       MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n)
         (λ W Ψ T F d e, Em κ cm n W Ψ T F d e ∧ Φren Φ W Ψ T F d e) W Ψ T F d e →
       Φ W Ψ T F d e) →
    ∀ W Ψ T F d e, Em κ cm n W Ψ T F d e → Φren Φ W Ψ T F d e.
  Proof.
    intros Hind. refine (Em_ind κ cm n _ _). intros W Ψ T F d e Hb h Hk.
    assert (Em κ cm n W Ψ T F d e) as HE.
    { apply Em_iff. revert Hb. apply MEbody_mapX. by intros ? ? ? ? ? ? [? _]. }
    apply Hind. apply MEbody_rename; [|done|done|done].
    intros W' Ψ' T' F' d' e' h' Hk' [H1 H2]. split; [by apply Em_rename|].
    intros g Hg. rewrite gren_gren by done. rewrite emap_emap. apply H2.
    apply (kinj_compose g h' Ψ' (mren h' Ψ')); [by apply gren_renk|done|done].
  Qed.
End ren_ind.
