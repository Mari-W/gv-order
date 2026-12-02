(** * P-Term at mode [Some N], the clauses of a single thread (the core)

    One unfolding of E at level n for thread i over Θ gives the clauses
    of P at mode [Some N] over [tag i Θ] in every world above, given the
    spawns of the thread ([core]). *)

From GV Require Export compat.PTermLF2.

Section lf.
  Context (κ : ctable) (N : nat).
  Local Abbreviation NN := (Some N : fuel).
  Local Abbreviation cm := (Some NN : option fuel).

  Lemma pth_upd C (Θ : menv) o v en0 Σ' ΘB' :
    sth (mproj (<[o := v]> (mtick Θ))) Σ' ΘB' C → mcap NN Θ → mdp NN C Θ → ech o ∉ C →
    Θ !! o = Some en0 → v.2 = (en0.2.2, en0.2.2) → pth NN C (<[o := v]> (mtick Θ)).
  Proof.
    intros Hs Hcap Hdp Hc Ho Hv. split_and!; [by exists Σ', ΘB'| |].
    - destruct (mcap_entry _ _ _ _ Hcap Ho) as (A & B & D).
      apply mcap_insert; [by apply mcap_mtick|by rewrite Hv|by rewrite Hv|by rewrite Hv].
    - intros k en en' Hk E1 E2. assert (k ≠ o) by (intros ->; done).
      assert (edual k ≠ o) by (intros E; apply Hc; by rewrite <-E, ech_edual).
      rewrite lookup_insert_ne in E1 by done. rewrite lookup_insert_ne in E2 by done.
      by apply (mdp_mtick NN C Θ Hdp k).
  Qed.

  Section core.
    Context (n : Ix) (IH : ∀ j, olt j n → PTermLF κ N j).
    Context (X : merel) (HXr : merel_ren X).
    Context (HX : ∀ W Θ T e i C, tfree T → pth NN C Θ → X W Θ T ∅ None e →
                   Pm κ cm n W (tag i Θ) T (C, {[i := e]})).

    Lemma core W Θ T e i C : olt ozero n → tfree T → pth NN C Θ → Em κ cm n W Θ T ∅ None e →
      MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) X W Θ T ∅ None e →
      (∀ W1, W ⊑ W1 → ∀ j v e', j ≠ i → tstep e (LSpawn v) e' →
         ∃ Ξ', hnext NN C (EvSolo i (LSpawn v) (PickChild j)) (tag i Θ) Ξ' ∧
           mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (C, <[j := App v EUnit]> {[i := e']})) →
      ∀ W1, W ⊑ W1 →
      MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (tag i Θ) T (C, {[i := e]}).
    Proof.
      intros Hn0 HT Hp HE Hb Hsp W1 HW1.
      pose proof Hp as ((Σ & ΘB & Hs) & Hcap & Hdp). pose proof (mcap_mwf _ _ Hcap) as Hw.
      pose proof (Em_mono κ cm _ _ _ _ _ _ _ _ HW1 HE) as HE1.
      destruct (Hb W1 HW1) as (Hstop & Hready & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      assert (mproj (hifc C (tag i Θ)) = Σ) as EΣ by exact (iface_sth C i Θ Σ ΘB Hs).
      assert (∀ o en, Θ !! o = Some en → ech o ∉ C → hifc C (tag i Θ) !! o = Some en) as LΨ.
      { intros o en Ho Hn. rewrite hifc_tag. by apply mfiltC_lookup. }
      assert (∀ o sx fm, Θ !! o = Some (sx, fm) → mproj Θ !! o = Some sx) as Lp.
      { intros o sx fm H. by rewrite lookup_mproj, H. }
      pose proof (ac_EP κ N n IH X HX) as acE.
      (** An offer of a stable thread without a link offer. *)
      assert (∀ a, act e = Some a → stable_t e → ¬ link_t e →
                ∃ o, o ∈ dom Σ ∧ offered_p Σ (C, {[+ e +]}) o ∧ offered_t (mproj Θ) e o ∧
                     below_rest W1 (mproj Θ) (offered_t (mproj Θ) e) ∅) as Hoff.
      { intros a Ha Hst Hl. destruct (act_offer _ _ (alabel a) Ha (offers_alabel a)) as [e' He'].
        assert (¬ irred e) as Hni by (intros Hi; exact (Hi _ _ He')).
        destruct (Hready Hni Hst) as [_ [Hl'|Hbr]]; [done|].
        destruct (Hst _ _ He') as [σ Hσ]. rewrite Hσ in He'.
        assert (∃ o, sends σ = {[o]}) as [o Ho].
        { destruct σ; simpl; eauto. exfalso. apply Hl. by eexists _, _. }
        assert (offered_t (mproj Θ) e o) as Hot.
        { split; [|exists σ, e'; split; [done|rewrite Ho; by apply elem_of_singleton]].
          pose proof (Em_sends_any κ cm n W1 Θ T ∅ None e σ e' HE1 He') as Hsub. rewrite dom_mproj.
          apply Hsub. rewrite Ho. by apply elem_of_singleton. }
        pose proof (offered_free W1 (mproj Θ) Σ ΘB C Hs e o Hbr Hl Hot) as Hc.
        destruct (offered_sess (mproj Θ) Σ ΘB C Hs e o Hot Hl Hc) as [HoΣ Hop]. eauto. }
      assert (∀ π p', pstep (C, {[+ e +]}) π p' → ¬ irred e) as Hps.
      { intros π p' (q & ev & q' & Hq & Hst & _) Hi.
        destruct (istep_single _ _ _ _ _ Hq Hst) as [(?&?&?&_&_&Hs'&_)|[(?&?&?&_&Hs'&_)|
          [(?&?&?&?&_&Hs'&_)|[(?&?&?&?&_&Hs'&_)|(?&?&?&_&Hs'&_)]]]]; by eapply Hi. }
      assert (∀ o σ, subjs σ ## C → o ∈ sends σ → ech o ∉ C) as HsubC.
      { intros o σ Hsub Ho Hc. apply (Hsub (ech o)); [|done]. rewrite subjs_sends. by apply elem_of_map_2. }
      unfold MPclauses. rewrite erase_one. cbn [fst snd]. rewrite EΣ.
      split; [|split; [|split; [|unfold MPsteps; split_and!]]].
      - (* P-Stop *)
        intros Hpi. destruct (act e) as [a|] eqn:Ha.
        + exfalso. assert (stable_p (C, {[+ e +]})) as Hsp' by (intros p' Hp'; by apply (Hpi PTau p')).
          destruct (single_stable C e Hsp') as [Hst Hlk].
          destruct (decide (link_t e)) as [Hl|Hl].
          * destruct (Hlk Hl) as (os & p' & Hp'). exact (Hpi _ p' Hp').
          * destruct (Hoff a ltac:(first [exact Ha|reflexivity]) Hst Hl) as (o & _ & (_ & σ & p' & Hp' & _) & _). exact (Hpi _ p' Hp').
        + apply irred_act in Ha. pose proof (Hstop Ha) as Hv.
          pose proof (Vm_tfree_nil κ cm _ _ _ _ _ HT Hv) as HΘ0.
          assert (C = ∅) as HC.
          { apply set_eq. intros c. split; [|intros Hc; by apply elem_of_empty in Hc]. intros Hc.
            destruct (sth_both _ _ _ _ (EPos c) Hs Hc) as [Hd _]. by rewrite HΘ0, mproj_empty, dom_empty_L in Hd. }
          exists e, ∅. split_and!.
          * rewrite HC. f_equal. by rewrite (right_id_L ∅ (⊎)).
          * rewrite HΘ0 in Hv |- *. unfold tag. rewrite fmap_empty, hifc_empty. exact Hv.
          * intros e0 He0. clear -He0. multiset_solver.
      - (* P-Ready *)
        intros Hni. split.
        + intros Hstab. destruct (single_stable C e Hstab) as [Hst Hlk].
          destruct (decide (link_t e)) as [Hl|Hl]; [left; by apply Hlk|right].
          destruct (act e) as [a|] eqn:Ha.
          2: { exfalso. apply Hni. intros π p' Hp'. apply (Hps π p' Hp'). by apply irred_act. }
          destruct (Hoff a ltac:(first [exact Ha|reflexivity]) Hst Hl) as (o & HoΣ & Hop & Hot & Hbr). split.
          * intros Hno. by destruct (Hno o).
          * intros o' S' x' Ho' Hno'. apply elem_of_dom in HoΣ as [[S0 x0] HoS].
            exists o, S0, x0. split_and!; [done|done|].
            apply (proj1 (Hbr o S0 x0 Hot (sth_lookup_S _ _ _ _ _ _ Hs HoS)) o' S' x' (sth_lookup_S _ _ _ _ _ _ Hs Ho')).
            intros Hot'. apply Hno'. by rewrite <-(offered_one _ _ _ _ Hot Hot' Hl).
        + simpl. exact (hready_one κ N n W1 W1 Θ T e i C HE1 Hready).
      - (* P-Held *)
        simpl. exact (hok_one κ N n W Θ T e i C HT Hp HE).
      - (* Q-Tau *)
        intros ev q' Hst Hτ Hdisj. cbn [fst] in Hdisj. rewrite EΣ in Hdisj.
        destruct (istep_one _ _ _ _ _ Hst) as [(α & e' & -> & Hα & Hs' & ->)|[(c & e' & -> & Hs' & HcC & ->)|
          [(j & v & e' & -> & Hji & Hs' & ->)|[(o1 & o2 & e' & -> & Hs' & Hc1 & ->)|(σ & e' & -> & _)]]]].
        + destruct Hα as [->| ->].
          * exists W1, (tag i Θ). split_and!; [apply wext_refl|reflexivity|].
            eapply acE; [done|exact Hp|apply hcup_refl|by apply H1].
          * destruct (H3 e' Hs') as [[Hfs _] A]. change (ftick None) with (None : fuel) in A.
            exists W1, (hlmax i ∅ (tag i Θ)). split_and!; [apply wext_refl| |].
            -- simpl. apply hlmax_hlow. eapply hpay_fspare; [|exact Hfs]. set_solver.
            -- eapply acE; [done|by apply pth_tick|by apply hcup_tick|exact A].
        + cbn [fst] in Hdisj. assert (c ∉ chans_of Σ) as HcΣ by (clear -Hdisj; set_solver).
          destruct (H2 c e' Hs' ltac:(by apply (sth_cfresh _ _ _ _ Hs c HcC HcΣ))) as (S & π & Wn & m1 & m2 & HWn & Hm12 & HS).
          simpl in Hm12.
          assert (EPos c ∉ dom Θ ∧ ENeg c ∉ dom Θ) as [Np Nn].
          { pose proof (sth_cfresh _ _ _ _ Hs c HcC HcΣ) as [A B]. by rewrite dom_mproj in A, B. }
          exists Wn, (tag i (mnew c S π m1 m2 Θ)). split_and!; [done| |].
          * simpl. exists S, (dual S), π, m1, m2. split_and!; [done|symmetry; apply idle_dual_f|]. unfold mnew. by rewrite !tag_insert.
          * eapply acE; [done| |apply hcup_refl|exact HS]. split_and!.
            -- exists Σ, (new_env c S π ΘB). rewrite mproj_mnew. by apply sth_new.
            -- destruct (tsum_le_l _ _ _ Hm12) as [A1 B1]. destruct (tsum_le_r _ _ _ Hm12) as [A2 B2].
               unfold mnew. apply mcap_insert; [apply mcap_insert|..]; simpl; try done; apply fle_refl.
            -- intros o en en' Ho E1 E2. unfold mnew in E1, E2.
               destruct (decide (ech o = c)) as [Ec|Ec].
               ++ destruct o as [c0|c0]; simpl in Ec; subst c0; simpl in E1, E2.
                  ** rewrite lookup_insert_eq in E1. rewrite lookup_insert_ne, lookup_insert_eq in E2 by done.
                     injection E1 as <-. injection E2 as <-. split; [done|]. simpl. apply ssub_refl.
                  ** rewrite lookup_insert_ne, lookup_insert_eq in E1 by done. rewrite lookup_insert_eq in E2.
                     injection E1 as <-. injection E2 as <-. split; [by apply tsum_ok_comm|]. simpl.
                     rewrite dual_involutive. apply ssub_refl.
               ++ assert (ech o ∈ C) as HoC by (apply elem_of_union in Ho as [?|?%elem_of_singleton]; done).
                  rewrite !lookup_insert_ne in E1 by (intros <-; done).
                  rewrite !lookup_insert_ne in E2 by (intros E; apply Ec; rewrite <-(ech_edual o), <-E; done).
                  by apply (Hdp o).
        + destruct (Hsp W1 HW1 j v e' Hji Hs') as (Ξ' & HΞ & HA).
          exists W1, Ξ'. split_and!; [apply wext_refl|exact HΞ|exact HA].
        + (* a link of a restricted end *)
          exists W1. destruct (H10 _ _ Hs') as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & Hd & Hcnt & HA).
          destruct (link_norm_m Θ o1 o2 p1 p2 S1 S2 x fm1 fm2 Hos Hne L1 L2 Hd) as (A1 & A2 & y & g1 & g2 & Hne' & K1 & K2 & Hd' & Edel).
          rewrite <-Edel in HA.
          pose proof (Lp _ _ _ K1) as K1s. pose proof (Lp _ _ _ K2) as K2s.
          destruct (lk_res (mproj Θ) Σ ΘB C Hs o1 o2 A1 A2 y K1s K2s Hd' Hne' Hc1) as [Hk (Σ'' & ΘB'' & Hs'' & _)].
          rewrite <-!mproj_delete in Hk, Hs''.
          assert (kinj (csub o1 o2) (delete o1 (delete o2 Θ))) as Hkm by (by apply kinj_mproj_iff).
          rewrite <-(mproj_mren (csub o1 o2) _ Hkm) in Hs''.
          assert (mat_cost_E n (c_link κ) (Em κ cm) X W1 (mren (csub o1 o2) (delete o1 (delete o2 Θ))) T ∅ None
                    (emap (csub o1 o2) e')) as HA'.
          { destruct HA as [B1 B2]. split; intros Hc; [apply HXr; [done|by apply B1]|].
            intros j Hj. apply Em_rename; [done|by apply B2]. }
          destruct (link_cnt NN Θ o1 o2 o1 o2 _ _ eq_refl Hne' Hne' K1 K2 Hcnt) as (Hss & L12 & L21).
          simpl in Hss, L12, L21.
          exists (tag i (mren (csub o1 o2) (delete o1 (delete o2 Θ)))). split_and!; [apply wext_refl| |].
          * simpl. split.
            -- apply hlinkok_tau_of. exists A1, A2, y, g1.1, g1.2, g2.1, g2.2. rewrite !lookup_tag, K1, K2.
               destruct g1, g2. split_and!; done.
            -- (* the renamed end keeps the protocol E holds o1‾ at *)
               destruct (sth_both _ _ _ _ o1 Hs Hc1) as [_ D1']. rewrite dom_mproj in D1'.
               apply elem_of_dom in D1' as [en1 E1d].
               assert (tag i Θ !! edual o1 = Some (i, en1)) as T1d by (by rewrite lookup_tag, E1d).
               exists en1.1.1. split; [split|].
               ++ intros he E. rewrite T1d in E. by injection E as <-.
               ++ intros Hn2 he E. rewrite lookup_tag, K2 in E. injection E as <-. simpl.
                  pose proof (Hdp o1 _ _ Hc1 K1 E1d) as [_ P]. simpl in P. eapply ssub_trans; [|exact P].
                  apply ssub_dual in Hss. rewrite dual_involutive in Hss. exact Hss.
               ++ assert (hsty1 (edual o1) en1.1.1 (tag i Θ) = tag i Θ) as -> by exact (hsty1_id _ _ _ T1d).
                  change (kmapr (csub o1 o2) (delete o1 (delete o2 (tag i Θ))))
                    with (gren (csub o1 o2) (delete o1 (delete o2 (tag i Θ)))).
                  by rewrite <-!tag_delete, tag_gren.
          * eapply acE; [done| |apply hcup_refl|exact HA']. split; [by exists Σ'', ΘB''|].
            destruct (decide (o2 = edual o1)) as [->|N2].
            -- assert (mren (csub o1 (edual o1)) (delete o1 (delete (edual o1) Θ)) = delete o1 (delete (edual o1) Θ)) as ->.
               { apply gren_id. intros o _. unfold csub. case_decide; [done|]. case_decide; [subst; by rewrite edual_edual|done]. }
               assert (delete o1 (delete (edual o1) Θ) ⊆ Θ) as Hsb by (etrans; apply delete_subseteq).
               split; [exact (mcap_le _ _ _ Hsb Hcap)|exact (mdp_sub _ C _ _ _ (ltac:(set_solver) : C ∖ {[ech o1]} ⊆ C) Hsb Hdp)].
            -- exact (link_pth NN Θ C o1 o2 _ _ Hcap Hdp Hne' N2 Hc1 Hkm K1 K2 Hss L12 L21).
        + exfalso. unfold ev_tau in Hτ. simpl in Hτ. discriminate.
      - (* Q-Send *)
        intros i' o w q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H5 _ _ _ Hs') as (S0 & x & fm & m & U & S & ΘM & Θr & Ho & Hu & Hd & HΘd & Hact & Hsp' & HV & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SSend o w)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _). unfold cnt in Hsp'.
        assert (dom ΘM = fends w) as HM.
        { rewrite <-(dom_mtick ΘM). exact (mat_cost_V_exact κ cm _ _ _ _ _ _ Hn0 HV). }
        assert (mproj ΘM ##ₘ mproj Θr) as Hd' by (by apply mdisj).
        assert (delete o (mproj Θ) = mproj ΘM ∪ mproj Θr) as HΘd' by (by rewrite <-mproj_delete, HΘd, mproj_union).
        pose proof (Lp _ _ _ Ho) as Hos.
        assert (∀ Θ0 : menv, mproj (mfiltC C Θ0) = rout C (mproj Θ0)) as ER by (intros; by apply mproj_filter).
        assert (ΘM ⊆ Θ ∧ Θr ⊆ Θ) as [SM Sr].
        { assert (ΘM ∪ Θr ⊆ Θ) as Hsub' by (rewrite <-HΘd; apply delete_subseteq).
          split; (etrans; [|exact Hsub']); [apply map_union_subseteq_l|by apply map_union_subseteq_r]. }
        assert (C ∖ sentc (SSend o w) = C ∖ set_map ech (dom (mproj ΘM))) as EC.
        { simpl. unfold fchans. by rewrite dom_mproj, HM. }
        change (ftick None) with (None : fuel) in HA.
        set (v := ((S, x⁺), (fm.2, fm.2)) : mentry).
        set (Θ'' := <[o := v]> (mtick Θr)).
        set (Ξ' := <[o := (i, v)]> (filter (λ oe : cend * hentry, oe.1 ∉ fends w) (hlmax i ({[o]} ∪ fends w) (tag i Θ)))).
        assert (hcup (tag i Θ'') Ξ') as Hcup.
        { unfold Θ'', Ξ'. rewrite (send_env_eq Θ ΘM Θr o v i Hd HΘd), HM. apply hcup_insert, hcup_filter, hcup_tick, Hw. }
        pose proof (snd_sth (mproj Θ) Σ ΘB C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd' (S, x⁺)) as Hs''.
        assert (sth (mproj Θ'') (<[o := (S, x⁺)]> (rout C (mproj Θr) ∪ rpart C (mproj ΘM) (mproj Θr)))
                  (rkeep C (mproj ΘM) (mproj Θr)) (C ∖ sentc (SSend o w))) as Hs2.
        { unfold Θ''. rewrite EC, mproj_insert, mproj_mtick. exact Hs''. }
        exists S0, x, fm, m, U, S, (mfiltC C ΘM), (mfiltC C Θr), (rin C (mproj ΘM)), (rpart C (mproj ΘM) (mproj Θr)),
          (mtick ΘM), Ξ'.
        cbn [fst snd]. split_and!.
        + by apply LΨ.
        + done.
        + by apply map_disjoint_filter.
        + rewrite hifc_tag. unfold mfiltC. rewrite <-map_filter_delete, HΘd. by apply map_filter_union.
        + intros o'. unfold rin. rewrite elem_of_dom_filter, <-HM. simpl. split.
          * intros (v' & Hv & Hc'). split; [|done]. rewrite <-dom_mproj. by eapply elem_of_dom_2.
          * intros [Hv Hc']. rewrite <-dom_mproj in Hv. apply elem_of_dom in Hv as [v' Hv]. eauto.
        + rewrite EΣ. exact (snd_opens (mproj Θ) Σ ΘB C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd').
        + by rewrite mproj_mtick, ER, snd_ΘM.
        + rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), ER. done.
        + simpl. split_and!.
          * split; [by rewrite dom_mtick|]. intros k en Hk Hkw. apply lookup_tag_Some' in Hk as [Hk _].
            rewrite <-HM in Hkw. apply elem_of_dom in Hkw as [eM HkM].
            pose proof (lookup_weaken _ _ _ _ HkM SM) as Hk'. rewrite Hk in Hk'. injection Hk' as <-.
            exists en.1.1, (ftick en.2.1). rewrite lookup_mtick, HkM. simpl.
            split_and!; [by destruct en as [[? ?] [? ?]]|by intros _|by intros _|].
            destruct (decide (idle en.1.1)) as [Hid|Hid].
            -- left. split; [done|]. eapply fle_trans; [apply ftick_le|exact (Hw k en Hk)].
            -- right. assert (fle (Some 1) en.2.1) as H1'.
               { apply (Hsp' k en.2); [by eapply elem_of_dom_2|unfold mctr; by rewrite lookup_fmap, Hk|].
                 intros (S' & HS' & Hi'). apply Hid. unfold mpen in HS'. rewrite lookup_fmap, Hk in HS'. by injection HS' as <-. }
               destruct en as [? [[k'|] ?]]; simpl in *; [unfold flt; simpl; lia|done].
          * exists S0, x, fm.1, fm.2, m, U, S, (hlmax i ({[o]} ∪ fends w) (tag i Θ)), (hlmax i ({[o]} ∪ fends w) (tag i Θ)).
            split_and!.
            -- rewrite lookup_tag, Ho. by destruct fm.
            -- done.
            -- intros k Hk. apply holds_tag. split; [|done]. rewrite <-HM in Hk. apply elem_of_dom in Hk as [? Hk].
               eapply elem_of_dom_2. eapply lookup_weaken; [exact Hk|exact SM].
            -- apply hlmax_hlow. eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. set_solver.
            -- apply hreq_refl.
            -- done.
          * intros e0 S5 y5 S6 y6 E5 E6.
            unfold rin in E5. apply map_lookup_filter_Some in E5 as [E5 Hc5]. simpl in Hc5.
            apply lookup_mproj_Some in E5 as [fm5 E5].
            assert (mproj Θ !! edual e0 = Some (S6, y6)) as E6'.
            { apply lookup_union_Some_raw in E6 as [E6|[_ E6]].
              - unfold rpart in E6. apply map_lookup_filter_Some in E6 as [E6 _]. apply lookup_mproj_Some in E6 as [fm6 E6].
                apply lookup_mproj_Some. exists fm6. by eapply lookup_weaken.
              - unfold rin in E6. apply map_lookup_filter_Some in E6 as [E6 _]. apply lookup_mproj_Some in E6 as [fm6 E6].
                apply lookup_mproj_Some. exists fm6. by eapply lookup_weaken. }
            apply lookup_mproj_Some in E6' as [fm6 E6'].
            exact (proj2 (Hdp e0 _ _ Hc5 (lookup_weaken _ _ _ _ E5 SM) E6')).
        + exact HV.
        + eapply acE; [done| |exact Hcup|exact HA]. split_and!; [by eexists _, _| |].
          * unfold Θ''. destruct (mcap_entry _ _ _ _ Hcap Ho) as (A & B & D).
            apply mcap_insert; [apply mcap_mtick; exact (mcap_le _ _ _ Sr Hcap)|done|done|done].
          * unfold Θ''. intros k en en' Hk E1 E2. apply elem_of_difference in Hk as [Hk Nk].
            assert (k ≠ o) as Nko by (intros ->; done).
            assert (edual k ≠ o) as Nko' by (intros E; apply Hc; by rewrite <-E, ech_edual).
            rewrite lookup_insert_ne, lookup_mtick in E1 by done. rewrite lookup_insert_ne, lookup_mtick in E2 by done.
            destruct (Θr !! k) as [e1|] eqn:Ek; [|done]. destruct (Θr !! edual k) as [e2|] eqn:Ek2; [|done].
            simpl in E1, E2. injection E1 as <-. injection E2 as <-.
            apply mpair_tick_l, mpair_tick_r. apply (Hdp k); [done|by eapply lookup_weaken|by eapply lookup_weaken].
      - (* Q-Recv *)
        intros i' o w q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H6 _ _ _ Hs') as (S0 & x & [a0 m0] & m & U & S & Ho & Hu & Hact & HR).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SRecv o w)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        assert (hpay i {[o]} (tag i Θ)) as Hpay.
        { eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. set_solver. }
        exists S0, x, (a0, m0), m, U, S. split_and!; [by apply LΨ|done|simpl; eexists; by apply hlmax_hlow|].
        intros j Ψin Ξ' Hj HC2 Hok _ Hcin Hw'. cbn [fst snd sentc]. rewrite difference_empty_L.
        cbn [fst snd] in Hok, Hcin. rewrite EΣ in Hok |- *.
        simpl in Hcin. destruct Hcin as (Hwin & Htin & Hmr & HR').
        destruct HR' as (S0' & x' & a' & m' & ξ' & U' & S' & Ξ1 & Ho' & Hu' & _ & -> & ->).
        rewrite lookup_tag, Ho in Ho'. simpl in Ho'. injection Ho' as <- <- <- <-.
        rewrite Hu in Hu'. injection Hu' as <- <- <-. rewrite hview_tag in Hmr.
        set (v := ((S, x⁺), (m0, m0)) : mentry).
        set (Θu := <[o := v]> (mtick Θ)).
        assert (o ∈ dom Θ) as HoΘ by (by eapply elem_of_dom_2).
        assert (sth (mproj Θu) (<[o := (S, x⁺)]> Σ) ΘB C) as Hs1.
        { unfold Θu. rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|by rewrite dom_mproj]. }
        assert (set_map ech (dom (mproj Ψin)) ## C) as HC2' by (by rewrite dom_mproj).
        pose proof (rcv_disj _ _ _ _ Hs1 (mproj Ψin) HC2' Hok) as Hd1. apply mdisj in Hd1.
        assert (Θ ##ₘ Ψin) as Hd.
        { apply map_disjoint_dom. apply map_disjoint_dom in Hd1. unfold Θu in Hd1.
          rewrite dom_insert_L, dom_mtick in Hd1. set_solver. }
        pose proof (HR j Ψin Hj Hd Hw') as HE'. change (ftick None) with (None : fuel) in HE'.
        pose proof (rcv_sth _ _ _ _ Hs1 (mproj Ψin) HC2' Hok) as Hs2. rewrite <-mproj_union in Hs2.
        assert (∀ k, k ∈ dom Ψin → ech k ∉ C) as HinC.
        { intros k Hk. apply (rcv_C2 C (mproj Ψin) HC2'). by rewrite dom_mproj. }
        eapply Pm_cup; [|refine (IH j (c_take_lt κ n j Hj) W1 _ T e' i _ HT _ HE')].
        + unfold Θu. fold (tag i Ψin). rewrite tag_union, tag_insert. apply hcup_union, hcup_insert, hcup_tick, Hw.
        + split_and!; [by eexists _, _| |].
          * apply mcap_union.
            -- unfold Θu. destruct (mcap_entry _ _ _ _ Hcap Ho) as (A & B & D).
               apply mcap_insert; [by apply mcap_mtick|done|done|done].
            -- intros k en Hk. pose proof (Hwin k en Hk) as A. pose proof (Htin k en Hk) as B.
               split_and!; [|done|done]. destruct en as [? [[?|] [?|]]]; simpl in *; try done; by eexists.
          * unfold Θu. apply (rcv_mdp NN Θ Ψin C o v Hdp Hc HoΘ Hd HinC Hmr).
            intros c Hc'. apply elem_of_union in Hc' as [?|Hc']; [by left|right].
            unfold closed in Hc'. apply elem_of_map in Hc' as (k & -> & Hk). apply elem_of_filter in Hk as [_ Hk].
            rewrite dom_mproj in Hk. eauto.
      - (* Q-Close *)
        intros i' o q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H7 _ _ Hs') as (S0 & x & fm & Ho & Hu & Hact & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SClose o)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        change (ftick None) with (None : fuel) in HA.
        assert (hcup (tag i (mtick (delete o Θ))) (delete o (hlmax i {[o]} (tag i Θ)))) as Hcup.
        { unfold mtick. rewrite fmap_delete. fold (mtick Θ). rewrite tag_delete. apply hcup_delete, hcup_tick, Hw. }
        assert (sth (mproj (mtick (delete o Θ))) (delete o Σ) ΘB C) as Hs2.
        { rewrite mproj_mtick, mproj_delete. by apply sth_del. }
        exists S0, x, fm, (delete o (hlmax i {[o]} (tag i Θ))). cbn [fst snd sentc]. rewrite difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. exists (hlmax i {[o]} (tag i Θ)). split_and!; [|apply hlmax_hlow|done].
          * apply holds_tag. split; [by eapply elem_of_dom_2|done].
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. set_solver.
        + eapply acE; [done| |exact Hcup|exact HA]. split_and!; [by eexists _, _| |].
          * apply mcap_mtick. exact (mcap_le _ _ _ (delete_subseteq _ _) Hcap).
          * apply mdp_mtick. exact (mdp_sub _ _ _ _ _ (reflexivity _) (delete_subseteq _ _) Hdp).
      - (* Q-Select *)
        intros i' o b q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H8 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & Hact & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SSel o b)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        change (ftick None) with (None : fuel) in HA.
        set (v := ((bsel b S1 S2, sel_pt x b), (fm.2, fm.2)) : mentry).
        assert (hcup (tag i (<[o := v]> (mtick Θ))) (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))) as Hcup.
        { rewrite tag_insert. apply hcup_insert, hcup_tick, Hw. }
        assert (sth (mproj (<[o := v]> (mtick Θ))) (<[o := v.1]> Σ) ΘB C) as Hs2.
        { rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2]. }
        exists S0, x, fm, S1, S2, (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ))). cbn [fst snd sentc]. rewrite difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. exists S0, x, fm.1, fm.2, S1, S2, (hlmax i {[o]} (tag i Θ)). split_and!; [|done|apply hlmax_hlow|done].
          * rewrite lookup_tag, Ho. by destruct fm.
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. set_solver.
        + eapply acE; [done| |exact Hcup|exact HA]. by eapply pth_upd.
      - (* Q-Branch *)
        intros i' o b q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H9 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & Hact & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SBra o b)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        change (ftick None) with (None : fuel) in HA.
        set (v := ((bsel b S1 S2, bra_pt x b), (fm.2, fm.2)) : mentry).
        assert (hcup (tag i (<[o := v]> (mtick Θ))) (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))) as Hcup.
        { rewrite tag_insert. apply hcup_insert, hcup_tick, Hw. }
        assert (sth (mproj (<[o := v]> (mtick Θ))) (<[o := v.1]> Σ) ΘB C) as Hs2.
        { rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2]. }
        exists S0, x, fm, S1, S2, (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ))). cbn [fst snd sentc]. rewrite difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. exists S0, x, fm.1, fm.2, S1, S2, (hlmax i {[o]} (tag i Θ)). split_and!; [|done|apply hlmax_hlow|done].
          * rewrite lookup_tag, Ho. by destruct fm.
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. set_solver.
        + eapply acE; [done| |exact Hcup|exact HA]. by eapply pth_upd.
      - (* Q-Link *)
        intros i' os q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H10 _ _ Hs') as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & Hd & Hcnt & HA).
        assert (ech o1 ∉ C) as Hc1 by (apply (HsubC o1 (SLink os)); [done|simpl; set_solver]).
        assert (ech o2 ∉ C) as Hc2 by (apply (HsubC o2 (SLink os)); [done|simpl; set_solver]).
        assert (sth (mproj (delete o1 (delete o2 Θ))) (delete o1 (delete o2 Σ)) ΘB C) as Hs2.
        { rewrite !mproj_delete. apply sth_del; [|done]. by apply sth_del. }
        subst os.
        exists o1, o2, S1, S2, x, fm1, fm2, (delete o1 (delete o2 (tag i Θ))). cbn [fst snd sentc].
        rewrite difference_empty_L. split_and!; [done|done|by apply LΨ|by apply LΨ|done| | |].
        + rewrite <-!tag_delete, (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. exists o1, o2. split_and!; [done|done| |done].
          destruct (link_cnt NN Θ o1 o2 o1 o2 _ _ eq_refl Hne Hne L1 L2 Hcnt) as (Hss & L12 & L21).
          simpl in Hss, L12, L21. exists S1, S2, x, fm1.1, fm1.2, fm2.1, fm2.2.
          rewrite !lookup_tag, L1, L2. destruct fm1, fm2. split_and!; done.
        + rewrite <-!tag_delete. eapply acE; [done| |apply hcup_refl|exact HA].
          assert (delete o1 (delete o2 Θ) ⊆ Θ) as Hsb by (etrans; apply delete_subseteq).
          split_and!; [by eexists _, _|exact (mcap_le _ _ _ Hsb Hcap)|exact (mdp_sub _ _ _ _ _ (reflexivity _) Hsb Hdp)].
    Qed.
  End core.
End lf.
