(** * P-Term at mode [Some N], the clauses of a single thread (the core)

    One unfolding of E at level n for thread i over Θ gives the clauses
    of P at mode [Some N] over [tag i Θ] in every world above, given the
    spawns of the thread ([core]). *)

From GV Require Export compat.PTermLF2.
From GV Require compat.Fusion.

(** ** The held ends after a τ link and after a creation *)

Lemma ren_link_lookup_g {Y : Type} (X : gmap cend Y) o1 o2 k v : o1 ≠ o2 → o2 ≠ edual o1 →
  kinj (csub o1 o2) (delete o1 (delete o2 X)) →
  gren (csub o1 o2) (delete o1 (delete o2 X)) !! k = Some v ↔
  (k = o2 ∧ X !! edual o1 = Some v) ∨ (k ≠ o1 ∧ k ≠ o2 ∧ k ≠ edual o1 ∧ X !! k = Some v).
Proof.
  intros N12 N2 Hk. assert (edual o1 ≠ o1) as N11 by (destruct o1; discriminate). split.
  - intros H. destruct (gren_lookup_inv _ _ _ _ H) as (k0 & -> & H0).
    apply lookup_delete_Some in H0 as [Nk1 H0]. apply lookup_delete_Some in H0 as [Nk2 H0].
    unfold csub. case_decide as E1; [subst; left; done|]. case_decide as E2; [done|].
    right. split_and!; done.
  - intros [[-> H]|(Nk1 & Nk2 & Nk3 & H)].
    + assert (csub o1 o2 (edual o1) = o2) as Hc by (unfold csub; by rewrite decide_True).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 X)) (edual o1) v Hk) as G.
      rewrite Hc in G. apply G. rewrite !lookup_delete_ne by (by intros ?; subst). done.
    + assert (csub o1 o2 k = k) as Hc by (unfold csub; by rewrite !decide_False).
      pose proof (gren_lookup (csub o1 o2) (delete o1 (delete o2 X)) k v Hk) as G.
      rewrite Hc in G. apply G. by rewrite !lookup_delete_ne by done.
Qed.

Lemma ren_link_lk {Y : Type} (X : gmap cend Y) o1 o2 k : o1 ≠ o2 → o2 ≠ edual o1 →
  kinj (csub o1 o2) (delete o1 (delete o2 X)) →
  gren (csub o1 o2) (delete o1 (delete o2 X)) !! k =
    if decide (k = o2) then X !! edual o1 else if decide (k = o1 ∨ k = edual o1) then None else X !! k.
Proof.
  intros N12 N2 Hk. apply option_eq. intros v. rewrite (ren_link_lookup_g X o1 o2 k v N12 N2 Hk).
  repeat case_decide; naive_solver.
Qed.

Section tlink.
  Context (C : gset chan) (i : nat) (Θ : menv) (os : gset cend) (o1 o2 : cend).
  Context (A1 A2 : sty) (y : point) (a1 : fuel) (m1 : tix) (a2 : fuel) (m2 : tix) (en1 : mentry).
  Context (Hcap : mcap Θ) (Hdp : mdp C Θ) (Hne : o1 ≠ o2) (Hc1 : ech o1 ∈ C).
  Context (K1 : Θ !! o1 = Some ((A1, y), (a1, m1))) (K2 : Θ !! o2 = Some ((A2, y‾), (a2, m2))).
  Context (E1 : Θ !! edual o1 = Some en1) (P1 : en1.1.2 = y‾) (Hss : ssub A1 (dual A2)).
  Context (L12 : tlink a1 m2) (L21 : tlink a2 m1) (Hkm : kinj (csub o1 o2) (delete o1 (delete o2 Θ))).
  Local Abbreviation Ξ := (hforget C (tag i Θ)).

  Local Lemma HI : idle A1 ↔ idle A2.
  Proof. rewrite (idle_ssub _ _ Hss). apply idle_dual_f. Qed.
  Local Lemma HI1 : idle A1 ↔ idle en1.1.1.
  Proof.
    destruct (Hdp o1 _ _ Hc1 K1 E1) as [[_ P]|[I J]]; simpl in *; [|tauto].
    rewrite <-(idle_ssub _ _ P). symmetry. apply idle_dual_f.
  Qed.
  Local Lemma Hsub2 : ssub A2 en1.1.1.
  Proof.
    destruct (Hdp o1 _ _ Hc1 K1 E1) as [[_ P]|[I J]]; simpl in *.
    - eapply ssub_trans; [|exact P]. apply ssub_dual in Hss. rewrite dual_involutive in Hss. exact Hss.
    - apply ssub_idle; [by apply HI|done].
  Qed.
  Local Lemma gone o en : ech o ∈ C → Θ !! o = Some en → idle en.1.1 → o ∉ dom Ξ.
  Proof.
    intros Hc E Hi D. apply elem_of_dom in D as [[t en'] D].
    destruct (ftag_Some _ _ _ _ _ _ D) as (_ & en0 & E0 & _ & _ & [[A _]|(_ & B & _)]); [done|].
    rewrite E in E0. injection E0 as <-. done.
  Qed.
  Local Lemma live o en : ech o ∈ C → Θ !! o = Some en → ¬ idle en.1.1 → Ξ !! o = Some (i, ((sres, en.1.2), en.2)).
  Proof.
    intros Hc E Hi. apply hforget_lookup_Some. exists (i, en). split; [by rewrite lookup_tag, E|]. right. by split_and!.
  Qed.

  Lemma tau_link_ftag : hnext C (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) Ξ
    (hforget (C ∖ {[ech o1]}) (tag i (mren (csub o1 o2) (delete o1 (delete o2 Θ))))).
  Proof.
    eexists; split; [|simpl; apply hghost_refl]. simpl.
    assert (∀ k, ech k = ech o1 → k = o1 ∨ k = edual o1) as Ek by (intros k E; destruct (ech_eq o1 k (eq_sym E)); auto).
    destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
    - assert (kinj (csub o1 o2) (delete o1 (delete o2 (tag i Θ)))) as Hkt by (apply kinj_csub; rewrite !dom_delete_L; clear; set_solver).
      rewrite <-(tag_gren i (csub o1 o2) _ Hkm), !tag_delete.
      rewrite (gren_hforget (csub o1 o2) (C ∖ {[ech o1]}) C _ Hkt).
      2:{ intros o Ho. rewrite !dom_delete_L, dom_tag in Ho.
          destruct (csub_cases o1 o2 o) as [[-> ->]|[[-> _]|(N1 & N2 & ->)]].
          - rewrite ech_edual. assert (ech o2 ≠ ech o1) as Nc.
            { intros E. destruct (Ek o2 E) as [A|A]; [done|]. subst o2. clear -Ho; set_solver. }
            split; intros _; [done|]. apply elem_of_difference. split; [done|]. by apply not_elem_of_singleton.
          - clear -Ho; set_solver.
          - assert (ech o ≠ ech o1) as Nc by (intros E; destruct (Ek o E); done).
            split; [intros A; apply elem_of_difference in A as [A _]; done|].
            intros A. apply elem_of_difference. split; [done|]. by apply not_elem_of_singleton. }
      rewrite !hforget_delete. destruct (decide (idle A1)) as [I1|I1].
      + assert (idle A2) as I2 by (by apply HI).
        assert (o1 ∉ dom Ξ) as G1 by exact (gone o1 _ Hc1 K1 I1).
        assert (o2 ∉ dom Ξ) as G2 by exact (gone o2 _ Hc2 K2 I2).
        assert (edual o1 ∉ dom Ξ) as G3 by (apply (gone _ en1); [by rewrite ech_edual|done|by apply HI1]).
        assert (edual o2 ∉ dom Ξ) as G4.
        { destruct (Θ !! edual o2) as [en2|] eqn:E2.
          - apply (gone _ en2); [by rewrite ech_edual|done|]. exact (mpairi_idle_l _ _ (Hdp o2 _ _ Hc2 K2 E2) I2).
          - intros D. apply (dom_hforget C (tag i Θ)) in D. rewrite dom_tag in D. by apply not_elem_of_dom in E2. }
        apply hlink_rel1; [done|done|done|].
        rewrite (delete_id Ξ o2) by (by apply not_elem_of_dom). rewrite (delete_id Ξ o1) by (by apply not_elem_of_dom).
        rewrite gren_id.
        2:{ intros k Hk. destruct (csub_cases o1 o2 k) as [[-> _]|[[-> _]|(_ & _ & ->)]]; [done|done|done]. }
        symmetry. apply filter_ech_none. intros k Hk Ekk. destruct (ech_eq o2 k (eq_sym Ekk)) as [->| ->]; done.
      + left. assert (¬ idle A2) as I2 by (intros I2; apply I1, HI, I2).
        exists sres, sres, y, a1, m1, a2, m2, sres. split_and!.
        * exact (live o1 _ Hc1 K1 I1).
        * exact (live o2 _ Hc2 K2 I2).
        * done.
        * done.
        * intros A. done.
        * done.
        * assert (Ξ !! edual o1 = Some (i, ((sres, en1.1.2), en1.2))) as F1.
          { apply (live _ en1); [by rewrite ech_edual|done|]. intros A. apply I1, HI1, A. }
          rewrite (hsty1_sres (edual o1) Ξ _ F1) by done. reflexivity.
    - assert (o2 ≠ edual o1) as N2 by (intros ->; apply Hc2; by rewrite ech_edual).
      assert (∀ k, k ≠ o1 → k ≠ edual o1 → (ech k ∈ C ∖ {[ech o1]} ↔ ech k ∈ C)) as Hiff.
      { intros k Nk1 Nk3. assert (ech k ≠ ech o1) as Nc by (intros E; destruct (Ek k E); done).
        split; [intros A; apply elem_of_difference in A as [A _]; done|].
        intros A. apply elem_of_difference. split; [done|]. by apply not_elem_of_singleton. }
      assert (∀ k, k ≠ o1 → k ≠ edual o1 → hforget (C ∖ {[ech o1]}) (tag i Θ) !! k = Ξ !! k) as Hlk.
      { intros k Nk1 Nk3. apply hforget_lookup_ext. by apply Hiff. }
      change (mren (csub o1 o2) (delete o1 (delete o2 Θ))) with (gren (csub o1 o2) (delete o1 (delete o2 Θ))).
      destruct (decide (idle A1)) as [I1|I1].
      + assert (idle A2) as I2 by (by apply HI).
        apply hlink_acq; [exact (gone o1 _ Hc1 K1 I1)|done|].
        exists i, i, A2, (y‾), (a2, m2), en1.1.1, en1.2. split_and!; [|done|exact Hsub2|].
        { by rewrite hforget_lookup_ifc, lookup_tag, K2. }
        apply map_eq. intros k. rewrite lookup_hforget, lookup_tag, (ren_link_lk Θ o1 o2 k Hne N2 Hkm).
        destruct (decide (k = o2)) as [->|Nk2].
        { rewrite lookup_insert_eq, E1. simpl. rewrite decide_False by (intros A; apply Hc2; apply elem_of_difference in A as [A _]; done).
          destruct en1 as [[? ?] ?]. simpl in *. by subst. }
        rewrite lookup_insert_ne by done.
        destruct (decide (k = o1 ∨ k = edual o1)) as [[->| ->]|Nk].
        * simpl. symmetry. apply not_elem_of_dom. exact (gone o1 _ Hc1 K1 I1).
        * simpl. symmetry. apply not_elem_of_dom. apply (gone _ en1); [by rewrite ech_edual|done|by apply HI1].
        * rewrite <-lookup_tag, <-lookup_hforget. apply Hlk; intros ->; apply Nk; auto.
      + left. assert (¬ idle A2) as I2 by (intros I2; apply I1, HI, I2).
        exists sres, A2, y, a1, m1, a2, m2, en1.1.1. split_and!.
        * exact (live o1 _ Hc1 K1 I1).
        * by rewrite hforget_lookup_ifc, lookup_tag, K2.
        * done.
        * done.
        * intros _. exact Hsub2.
        * intros A. done.
        * assert (¬ idle en1.1.1) as Il by (intros A; apply I1, HI1, A).
          assert (Ξ !! edual o1 = Some (i, ((sres, en1.1.2), en1.2))) as F1 by (apply (live _ en1); [by rewrite ech_edual|done|done]).
          change (kmapr (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) en1.1.1 Ξ))))
            with (gren (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) en1.1.1 Ξ)))).
          assert (kinj (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) en1.1.1 Ξ)))) as Hkz
            by (apply kinj_csub; rewrite !dom_delete_L; clear; set_solver).
          apply map_eq. intros k. rewrite lookup_hforget, lookup_tag, (ren_link_lk Θ o1 o2 k Hne N2 Hkm),
            (ren_link_lk _ o1 o2 k Hne N2 Hkz).
          destruct (decide (k = o2)) as [->|Nk2].
          { rewrite E1, (lookup_hsty1_eq _ _ _ _ _ _ _ F1). simpl.
            rewrite decide_False by (intros A; apply Hc2; apply elem_of_difference in A as [A _]; done).
            destruct en1 as [[? ?] ?]. done. }
          destruct (decide (k = o1 ∨ k = edual o1)) as [D|D]; [done|].
          rewrite lookup_hsty1_ne by (intros ->; apply D; auto).
          rewrite <-lookup_tag, <-lookup_hforget. apply Hlk; intros ->; apply D; auto.
  Qed.
End tlink.

(** A creation: both ends held at the restricted protocol when live, both
    released when idle. *)
Lemma ftag_new C i c S π m1 m2 (Θ : menv) : EPos c ∉ dom Θ → ENeg c ∉ dom Θ →
  hghost (C ∪ {[c]})
    (<[EPos c := (i, ((sres, π), (m1.1, m1)))]> (<[ENeg c := (i, ((sres, π‾), (m2.1, m2)))]> (hforget C (tag i Θ))))
    (hforget (C ∪ {[c]}) (tag i (mnew c S π m1 m2 Θ))).
Proof.
  intros Np Nn.
  assert (∀ k, k ∈ dom (tag i Θ) → ech k ≠ c) as Hk.
  { intros k Hk E. rewrite dom_tag in Hk. destruct k as [c0|c0]; simpl in E; subst c0; done. }
  assert (hforget (C ∪ {[c]}) (tag i Θ) = hforget C (tag i Θ)) as EH.
  { apply hforget_add_sres. intros o he Ho Eo. exfalso. apply (Hk o); [by eapply elem_of_dom_2|done]. }
  unfold mnew. rewrite !tag_insert. destruct (decide (idle S)) as [HiS|HiS].
  - exists {[c]}. split; [clear; set_solver|].
    rewrite (hforget_insert_idle _ _ (EPos c)); [|simpl; clear; set_solver|simpl; exact HiS].
    rewrite (hforget_insert_idle _ _ (ENeg c)); [|simpl; clear; set_solver|simpl; by apply idle_dual_f].
    rewrite EH. apply map_eq. intros k. rewrite map_lookup_filter.
    destruct (decide (ech k = c)) as [Ec|Ec].
    + destruct k as [c0|c0]; simpl in Ec; subst c0.
      * rewrite lookup_delete_eq, lookup_insert_eq. simpl. rewrite option_guard_False; [done|]. intros A. apply A. clear; set_solver.
      * rewrite lookup_delete_ne, lookup_delete_eq by done. rewrite lookup_insert_ne, lookup_insert_eq by done.
        simpl. rewrite option_guard_False; [done|]. intros A. apply A. clear; set_solver.
    + assert (k ≠ EPos c) as K1 by (intros ->; done). assert (k ≠ ENeg c) as K2 by (intros ->; done).
      rewrite !lookup_delete_ne, !lookup_insert_ne by done.
      destruct (hforget C (tag i Θ) !! k); simpl; [|done]. rewrite option_guard_True; [done|]. clear -Ec; set_solver.
  - rewrite (hforget_insert_live _ _ (EPos c)); [|clear; set_solver|exact HiS].
    rewrite (hforget_insert_live _ _ (ENeg c)); [|clear; set_solver|intros A; apply HiS, idle_dual_f, A].
    rewrite EH. apply hghost_refl.
Qed.

Section lf.
  Context (κ : ctable).
  Local Abbreviation NN := (Some tt : mode).
  Local Abbreviation cm := (Some NN : option mode).

  Lemma pth_upd C (Θ : menv) o v en0 Σ' ΘB' :
    sth (mproj (<[o := v]> (mtick Θ))) Σ' ΘB' C → mcap Θ → mdp C Θ → ech o ∉ C →
    Θ !! o = Some en0 → v.2 = (en0.2.2.1, en0.2.2) → pth C (<[o := v]> (mtick Θ)).
  Proof.
    intros Hs Hcap Hdp Hc Ho Hv. split_and!; [by exists Σ', ΘB'| |].
    - destruct (mcap_entry _ _ _ Hcap Ho) as (A & B & D).
      apply mcap_insert; [by apply mcap_mtick|by rewrite Hv|by rewrite Hv|by rewrite Hv].
    - intros k en en' Hk E1 E2. assert (k ≠ o) by (intros ->; done).
      assert (edual k ≠ o) by (intros E; apply Hc; by rewrite <-E, ech_edual).
      rewrite lookup_insert_ne in E1 by done. rewrite lookup_insert_ne in E2 by done.
      by apply (mdp_mtick C Θ Hdp k).
  Qed.

  Section core.
    Context (n : Ix) (IH : ∀ j, olt j n → PTermLF κ j).
    Context (X : merel) (HXr : merel_ren X).
    Context (HX : ∀ W Θ T e i C, tfree T → pth C Θ → X W Θ T ∅ None e →
                   Pm κ cm n W (hforget C (tag i Θ)) T (C, {[i := e]})).

    Lemma core W Θ T e i C : olt ozero n → tfree T → pth C Θ → Em κ cm n W Θ T ∅ None e →
      MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) X W Θ T ∅ None e →
      (∀ W1, W ⊑ W1 → ∀ j v e', j ≠ i → tstep e (LSpawn v) e' →
         ∃ Ξ', hnext C (EvSolo i (LSpawn v) (PickChild j)) (hforget C (tag i Θ)) Ξ' ∧
           mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (C, <[j := App v EUnit]> {[i := e']})) →
      ∀ W1, W ⊑ W1 →
      MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (hforget C (tag i Θ)) T (C, {[i := e]}).
    Proof.
      intros Hn0 HT Hp HE Hb Hsp W1 HW1.
      pose proof Hp as ((Σ & ΘB & Hs) & Hcap & Hdp). pose proof (mcap_mwf _ Hcap) as Hw.
      pose proof (Em_mono κ cm _ _ _ _ _ _ _ _ HW1 HE) as HE1.
      destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ Hb HW1) as (Hstop & Hready & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (mproj (hifc C (tag i Θ)) = Σ) as EΣ by exact (iface_sth C i Θ Σ ΘB Hs).
      assert (mproj (hifc C (hforget C (tag i Θ))) = Σ) as EΣf by (rewrite hifc_hforget by done; exact EΣ).
      assert (∀ o en, Θ !! o = Some en → ech o ∉ C → hifc C (hforget C (tag i Θ)) !! o = Some en) as LΨ.
      { intros o en Ho Hn. rewrite hifc_hforget, hifc_tag by done. by apply mfiltC_lookup. }
      assert (∀ o sx fm, Θ !! o = Some (sx, fm) → mproj Θ !! o = Some sx) as Lp.
      { intros o sx fm H. by rewrite lookup_mproj, H. }
      pose proof (ac_EP κ n IH X HX) as acE.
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
        assert (∀ S x, mproj Θ !! o = Some (S, x) → ¬ idle S) as Hlv.
        { intros S x HoS. rewrite lookup_mproj in HoS. destruct (Θ !! o) as [en|] eqn:E; [|done].
          simpl in HoS. injection HoS as HoS.
          pose proof (kind_one κ n W1 Θ T e σ e' o en HE1 He' ltac:(rewrite Ho; by apply elem_of_singleton) E) as Hk.
          rewrite HoS in Hk. apply (skind_live σ S Hk). destruct σ; simpl; [tauto..|intros _; apply Hl; by eexists _, _]. }
        pose proof (offered_free W1 (mproj Θ) Σ ΘB C Hs e o Hbr Hl Hot Hlv) as Hc.
        destruct (offered_sess (mproj Θ) Σ ΘB C Hs e o Hot Hl Hc) as [HoΣ Hop]. eauto. }
      assert (∀ π p', pstep (C, {[+ e +]}) π p' → ¬ irred e) as Hps.
      { intros π p' (q & ev & q' & Hq & Hst & _) Hi.
        destruct (istep_single _ _ _ _ _ Hq Hst) as [(?&?&?&_&_&Hs'&_)|[(?&?&?&_&Hs'&_)|
          [(?&?&?&?&_&Hs'&_)|[(?&?&?&?&_&Hs'&_)|[(?&?&?&_&Hs'&_)|(?&?&?&_&Hs'&_)]]]]]; by eapply Hi. }
      assert (∀ o σ, subjs σ ## C → o ∈ sends σ → ech o ∉ C) as HsubC.
      { intros o σ Hsub Ho Hc. apply (Hsub (ech o)); [|done]. rewrite subjs_sends. by apply elem_of_map_2. }
      unfold MPclauses. rewrite erase_one. cbn [fst snd]. rewrite EΣf.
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
          * rewrite hifc_hforget by done. rewrite HΘ0 in Hv |- *. unfold tag. rewrite fmap_empty, hifc_empty. exact Hv.
          * intros e0 He0. clear -He0. multiset_solver.
      - (* P-Ready *)
        intros Hni. split.
        + intros Hstab. destruct (single_stable C e Hstab) as [Hst Hlk].
          destruct (decide (link_t e)) as [Hl|Hl]; [left; by apply Hlk|right].
          destruct (act e) as [a|] eqn:Ha.
          2: { exfalso. apply Hni. intros π p' Hp'. apply (Hps π p' Hp'). by apply irred_act. }
          destruct (Hoff a ltac:(first [exact Ha|reflexivity]) Hst Hl) as (o & HoΣ & Hop & Hot & Hbr). split.
          * by exists o.
          * intros o' S' x' Ho' Hno' Hlv'. apply elem_of_dom in HoΣ as [[S0 x0] HoS].
            exists o, S0, x0. split_and!; [done|done|].
            apply (proj1 (Hbr o S0 x0 Hot (sth_lookup_S _ _ _ _ _ _ Hs HoS)) o' S' x' (sth_lookup_S _ _ _ _ _ _ Hs Ho')); [|exact Hlv'].
            intros Hot'. apply Hno'. by rewrite <-(offered_one _ _ _ _ Hot Hot' Hl).
        + simpl. exact (hready_one κ n W1 W1 Θ T e i C HE1 Hready).
      - (* P-Held *)
        simpl. exact (hok_one κ n W Θ T e i C HT Hp HE).
      - (* Q-Tau *)
        intros ev q' Hst Hτ Hnd Hdisj. cbn [fst] in Hdisj. rewrite EΣf in Hdisj.
        destruct (istep_one _ _ _ _ _ Hst) as [(α & e' & -> & Hα & Hs' & ->)|[(c & e' & -> & Hs' & HcC & ->)|
          [(j & v & e' & -> & Hji & Hs' & ->)|[(o1 & o2 & e' & -> & Hs' & Hc1 & ->)|[(σ & e' & -> & _)|(od & e' & -> & _)]]]]].
        6: { exfalso. apply Hnd. exact I. }
        + destruct Hα as [->| ->].
          * exists W1, (hforget C (tag i Θ)). split_and!; [apply wext_refl|apply htau_some; exists (hforget C (tag i Θ)); split; [done|apply hghost_refl]|].
            eapply acE; [done|exact Hp|apply hcup_refl|by apply H1].
          * destruct (H3 e' Hs') as [[Hfs _] A]. change (ftick None) with (None : fuel) in A.
            exists W1, (hlmax i ∅ (hforget C (tag i Θ))). split_and!; [apply wext_refl| |].
            -- apply htau_some. exists (hlmax i ∅ (hforget C (tag i Θ))). split; [|apply hghost_refl].
               apply hlmax_hlow, hpay_hforget. eapply hpay_fspare; [|exact Hfs]. clear; set_solver.
            -- eapply acE; [done|by apply pth_tick| |exact A]. rewrite <-hlmax_hforget. apply hcup_hforget, hcup_tick, Hw.
        + cbn [fst] in Hdisj. assert (c ∉ chans_of Σ) as HcΣ by (clear -Hdisj; set_solver).
          destruct (H2 c e' Hs' ltac:(by apply (sth_cfresh _ _ _ _ Hs c HcC HcΣ))) as (S & π & Wn & m1 & m2 & HWn & Hm12 & HS).
          simpl in Hm12.
          assert (EPos c ∉ dom Θ ∧ ENeg c ∉ dom Θ) as [Np Nn].
          { pose proof (sth_cfresh _ _ _ _ Hs c HcC HcΣ) as [A B]. by rewrite dom_mproj in A, B. }
          exists Wn, (hforget (C ∪ {[c]}) (tag i (mnew c S π m1 m2 Θ))). split_and!; [done| |].
          * apply htau_some. eexists. split; [exists π, m1, m2; reflexivity|]. exact (ftag_new C i c S π m1 m2 Θ Np Nn).
          * eapply acE; [done| |apply hcup_refl|exact HS]. split_and!.
            -- exists Σ, (new_env c S π ΘB). rewrite mproj_mnew. by apply sth_new.
            -- destruct Hm12 as (Hp12 & F1 & F2). specialize (F1 ltac:(done)). specialize (F2 ltac:(done)).
               unfold mnew. apply mcap_insert; [apply mcap_insert|..]; simpl; try done; apply fle_refl.
            -- intros o en en' Ho E1 E2. unfold mnew in E1, E2.
               destruct (decide (ech o = c)) as [Ec|Ec].
               ++ destruct o as [c0|c0]; simpl in Ec; subst c0; simpl in E1, E2.
                  ** rewrite lookup_insert_eq in E1. rewrite lookup_insert_ne, lookup_insert_eq in E2 by done.
                     injection E1 as <-. injection E2 as <-. left. split; [apply Hm12|]. simpl. apply ssub_refl.
                  ** rewrite lookup_insert_ne, lookup_insert_eq in E1 by done. rewrite lookup_insert_eq in E2.
                     injection E1 as <-. injection E2 as <-. left. split; [by apply tpair_comm, Hm12|]. simpl.
                     rewrite dual_involutive. apply ssub_refl.
               ++ assert (ech o ∈ C) as HoC by (apply elem_of_union in Ho as [?|?%elem_of_singleton]; done).
                  rewrite !lookup_insert_ne in E1 by (intros <-; done).
                  rewrite !lookup_insert_ne in E2 by (intros E; apply Ec; rewrite <-(ech_edual o), <-E; done).
                  by apply (Hdp o).
        + destruct (Hsp W1 HW1 j v e' Hji Hs') as (Ξ' & HΞ & HA).
          exists W1, Ξ'. split_and!; [apply wext_refl|apply htau_some; exact HΞ|exact HA].
        + (* a link of a restricted end *)
          exists W1. destruct (H10 _ _ Hs') as (p1 & p2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & [Hd _] & Hcnt & HA).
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
          destruct (link_cnt Θ o1 o2 o1 o2 _ _ eq_refl Hne' Hne' K1 K2 Hcnt) as (Hss & L12 & L21).
          simpl in Hss, L12, L21.
          destruct (sth_both _ _ _ _ o1 Hs Hc1) as [_ D1']. rewrite dom_mproj in D1'.
          apply elem_of_dom in D1' as [[[S1' x1'] f1'] E1d].
          assert (x1' = y‾) as P1.
          { destruct (st_pairs _ _ _ _ Hs o1 Hc1) as (S0 & x0 & S0' & B1 & B2 & _).
            apply (sth_lookup_B _ _ _ _ _ _ Hs) in B1, B2. rewrite lookup_mproj, K1 in B1. rewrite lookup_mproj, E1d in B2.
            simpl in B1, B2. injection B1 as _ <-. injection B2 as _ <-. done. }
          exists (hforget (C ∖ {[ech o1]}) (tag i (mren (csub o1 o2) (delete o1 (delete o2 Θ))))).
          split_and!; [apply wext_refl| |].
          * apply htau_some. destruct g1 as [a1 m1], g2 as [a2 m2].
            exact (tau_link_ftag C i Θ _ o1 o2 A1 A2 y a1 m1 a2 m2 _ Hdp Hne' Hc1 K1 K2 E1d P1 Hss L12 L21 Hkm).
          * eapply acE; [done| |apply hcup_refl|exact HA']. split; [by exists Σ'', ΘB''|].
            destruct (decide (o2 = edual o1)) as [->|N2].
            -- assert (mren (csub o1 (edual o1)) (delete o1 (delete (edual o1) Θ)) = delete o1 (delete (edual o1) Θ)) as ->.
               { apply gren_id. intros o _. unfold csub. case_decide; [done|]. case_decide; [subst; by rewrite edual_edual|done]. }
               assert (delete o1 (delete (edual o1) Θ) ⊆ Θ) as Hsb by (etrans; apply delete_subseteq).
               split; [exact (mcap_le _ _ Hsb Hcap)|exact (mdp_sub C _ _ _ (ltac:(set_solver) : C ∖ {[ech o1]} ⊆ C) Hsb Hdp)].
            -- exact (link_pth Θ C o1 o2 _ _ Hcap Hdp Hne' N2 Hc1 Hkm K1 K2 Hss L12 L21).
        + exfalso. unfold ev_tau in Hτ. simpl in Hτ. discriminate.
      - (* Q-Send *)
        intros i' o w q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H5 _ _ _ Hs') as (S0 & x & fm & m & U & S & ΘM & Θr & Ho & Hu & Hd & HΘd & Hact & HV & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SSend o w)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        assert (mproj ΘM ##ₘ mproj Θr) as Hd' by (by apply mdisj).
        assert (delete o (mproj Θ) = mproj ΘM ∪ mproj Θr) as HΘd' by (by rewrite <-mproj_delete, HΘd, mproj_union).
        pose proof (Lp _ _ _ Ho) as Hos.
        assert (∀ Θ0 : menv, mproj (mfiltC C Θ0) = rout C (mproj Θ0)) as ER by (intros; by apply mproj_filter).
        assert (ΘM ⊆ Θ ∧ Θr ⊆ Θ) as [SM Sr].
        { assert (ΘM ∪ Θr ⊆ Θ) as Hsub' by (rewrite <-HΘd; apply delete_subseteq).
          split; (etrans; [|exact Hsub']); [apply map_union_subseteq_l|by apply map_union_subseteq_r]. }
        assert (C ∖ mchans (dom ΘM) = C ∖ set_map ech (dom (mproj ΘM))) as EC.
        { unfold mchans. by rewrite dom_mproj. }
        change (ftick None) with (None : fuel) in HA.
        set (v := ((S, x⁺), (fm.2.1, fm.2)) : mentry).
        set (Θ'' := <[o := v]> (mtick Θr)).
        set (Ξ' := <[o := (i, v)]> (filter (λ oe : cend * hentry, oe.1 ∉ dom ΘM) (hlmax i ({[o]} ∪ dom ΘM) (tag i Θ)))).
        assert (hcup (tag i Θ'') Ξ') as Hcup.
        { unfold Θ'', Ξ'. rewrite (send_env_eq Θ ΘM Θr o v i Hd HΘd). apply hcup_insert, hcup_filter, hcup_tick, Hw. }
        pose proof (snd_sth (mproj Θ) Σ ΘB C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd' (S, x⁺)) as Hs''.
        assert (sth (mproj Θ'') (<[o := (S, x⁺)]> (rout C (mproj Θr) ∪ rpart C (mproj ΘM) (mproj Θr)))
                  (rkeep C (mproj ΘM) (mproj Θr)) (C ∖ mchans (dom ΘM))) as Hs2.
        { unfold Θ''. rewrite EC, mproj_insert, mproj_mtick. exact Hs''. }
        assert (Hex : ∀ o', o' ∈ dom (rin C (mproj ΘM)) ↔ o' ∈ dom ΘM ∧ ech o' ∈ C).
        { intros o'. unfold rin. rewrite elem_of_dom_filter. simpl. split.
          * intros (v' & Hv & Hc'). split; [|done]. rewrite <-dom_mproj. by eapply elem_of_dom_2.
          * intros [Hv Hc']. rewrite <-dom_mproj in Hv. apply elem_of_dom in Hv as [v' Hv]. eauto. }
        exists S0, x, fm, m, U, S, (mfiltC C ΘM), (mfiltC C Θr), (rin C (mproj ΘM)), (rpart C (mproj ΘM) (mproj Θr)),
          (mtick ΘM), (hforget (C ∖ mchans (dom ΘM)) Ξ').
        rewrite (sscope_set _ _ _ _ Hex).
        cbn [fst snd]. split_and!.
        + by apply LΨ.
        + done.
        + by apply map_disjoint_filter.
        + rewrite hifc_hforget, hifc_tag by done. unfold mfiltC. rewrite <-map_filter_delete, HΘd. by apply map_filter_union.
        + intros o' Ho'. by apply Hex in Ho' as [_ ?].
        + rewrite EΣf. exact (snd_ifc_send (mproj Θ) Σ ΘB C Hs o S0 x Hos Hc (mproj ΘM) (mproj Θr) Hd' HΘd').
        + by rewrite mproj_mtick, ER, snd_ΘM.
        + rewrite hifc_hforget by reflexivity. rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), ER. done.
        + simpl. split_and!.
          * intros k en Hk Hkw. rewrite dom_mtick in Hkw.
            destruct (ftag_Some _ _ _ _ _ _ Hk) as (_ & en0 & Hk0 & Pt & Fm & Hor).
            assert (idle en.1.1 → en = en0) as HI.
            { intros Hi. destruct Hor as [[_ ->]|(_ & _ & Hsr)]; [done|exfalso; rewrite Hsr in Hi; exact (sres_live Hi)]. }
            assert (¬ idle en.1.1 → ¬ idle en0.1.1) as HL.
            { intros Hi Hi0. destruct Hor as [[_ ->]|(_ & B & _)]; done. }
            apply elem_of_dom in Hkw as [eM HkM].
            pose proof (lookup_weaken _ _ _ _ HkM SM) as Hk'. rewrite Hk0 in Hk'. injection Hk' as ->.
            exists eM.1.1, (ftick eM.2.1). rewrite lookup_mtick, HkM. simpl.
            split_and!; [rewrite Pt, Fm; by destruct eM as [[? ?] [? ?]]|intros Hc'; destruct Hor as [[_ ->]|[A _]]; done|].
            rewrite Fm. destruct (decide (idle en.1.1)) as [Hid|Hid].
            -- left. rewrite (HI Hid) in Hid |- *. split; [done|]. eapply fle_trans; [apply ftick_le|exact (Hw k eM Hk0)].
            -- right. pose proof (HL Hid) as Hid0. assert (fle (Some 1) eM.2.1) as H1'.
               { apply (Hfs k eM.2); [|unfold mctr; by rewrite lookup_fmap, Hk0|].
                 { assert (k ∈ dom (delete o Θ)) as Hkd by (rewrite HΘd, dom_union_L; apply elem_of_union_l; by eapply elem_of_dom_2).
                   rewrite dom_delete_L in Hkd. unfold mctr. by rewrite dom_fmap_L. }
                 intros (S' & HS' & Hi'). apply Hid0. unfold mpen in HS'. rewrite lookup_fmap, Hk0 in HS'. by injection HS' as <-. }
               destruct eM as [? [[k'|] ?]]; simpl in *; [unfold flt; simpl; lia|done].
          * rewrite dom_mtick. apply (hsnd_send_forget C i o (dom ΘM) (tag i Θ) Ξ' Hc).
            { intros e0 he E0 _ _ _. apply lookup_tag_Some in E0 as (en & E0 & ->). destruct (Hcap e0 en E0) as (_ & A & B). done. }
            exists S0, x, fm.1, fm.2, m, U, S, (hlmax i ({[o]} ∪ dom ΘM) (tag i Θ)), (hlmax i ({[o]} ∪ dom ΘM) (tag i Θ)).
            split_and!.
            -- rewrite lookup_tag, Ho. by destruct fm.
            -- done.
            -- intros k Hk. left. apply holds_tag. split; [|done]. apply elem_of_dom in Hk as [? Hk].
               eapply elem_of_dom_2. eapply lookup_weaken; [exact Hk|exact SM].
            -- apply hlmax_hlow. eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. clear; set_solver.
            -- split; [intros k he E0; exists he.2.1.1; split; [by destruct he as [? [[? ?] ?]]|by right]|].
               intros k he E0 E0'. congruence.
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
            destruct (Hdp e0 _ _ Hc5 (lookup_weaken _ _ _ _ E5 SM) E6') as [[_ P]|[I J]]; simpl in *; [exact P|].
            apply ssub_idle; [by apply idle_dual_f|done].
          * intros e0 en en' Hq D0 E0 E0'.
            rewrite lookup_mtick in E0. destruct (ΘM !! e0) as [eM|] eqn:EM; [|done]. simpl in E0. injection E0 as <-. simpl.
            pose proof (lookup_weaken _ _ _ _ EM SM) as EM'.
            assert (¬ idle eM.1.1) as Hl.
            { apply elem_of_dom in D0 as [[t en1] D0].
              destruct (ftag_Some _ _ _ _ _ _ D0) as (_ & en0 & E00 & _ & _ & [[A _]|(_ & B & _)]); [done|].
              rewrite EM' in E00. by injection E00 as <-. }
            assert (∃ eb, Θ !! edual e0 = Some eb ∧ en'.2.2 = eb.2.2) as (eb & Eb & Tb).
            { apply lookup_union_Some_raw in E0' as [E0'|[N0 E0']].
              - rewrite lookup_hview in E0'. destruct (hforget (C ∖ mchans (dom ΘM)) Ξ' !! edual e0) as [[t e1]|] eqn:F; [|done].
                simpl in E0'. injection E0' as ->.
                apply hforget_lookup_Some in F as (he & F & Hor').
                assert (he.2.2 = en'.2) as Fh by (destruct Hor' as [[_ <-]|(_ & _ & Eh)]; [done|injection Eh as _ Ee; by rewrite Ee]).
                unfold Ξ' in F. rewrite lookup_insert_ne in F by (intros E; apply Hc; rewrite E, ech_edual; done).
                rewrite map_lookup_filter, lookup_hlmax, lookup_tag in F.
                destruct (Θ !! edual e0) as [eb|] eqn:Eb; [|done]. exists eb. split; [done|].
                simpl in F. case_guard; [|done]. simpl in F. injection F as <-. rewrite <-Fh. by case_decide.
              - rewrite lookup_mtick in E0'. destruct (ΘM !! edual e0) as [eM2|] eqn:EM2; [|done]. simpl in E0'. injection E0' as <-.
                exists eM2. split; [by eapply lookup_weaken|done]. }
            rewrite Tb. exact (proj1 (mpairi_live _ _ (Hdp e0 _ _ Hq EM' Eb) Hl)).
          * intros e0 en _ _ E0. destruct (mcap_mtick _ (mcap_le _ _ SM Hcap) e0 en E0) as (_ & A & B). done.
          * intros e0 en _ N0 E0. left. rewrite lookup_mtick in E0. destruct (ΘM !! e0) as [eM|] eqn:EM; [|done].
            simpl in E0. injection E0 as <-. simpl. pose proof (lookup_weaken _ _ _ _ EM SM) as EM'.
            apply not_elem_of_dom, hforget_lookup_None in N0 as [N0|(he1 & E1 & _ & Hi)].
            { by rewrite lookup_tag, EM' in N0. }
            rewrite lookup_tag, EM' in E1. simpl in E1. by injection E1 as <-.
        + exact HV.
        + eapply acE; [done| |apply hcup_hforget, Hcup|exact HA]. split_and!; [by eexists _, _| |].
          * unfold Θ''. destruct (mcap_entry _ _ _ Hcap Ho) as (A & B & D).
            apply mcap_insert; [apply mcap_mtick; exact (mcap_le _ _ Sr Hcap)|done|done|done].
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
        exists S0, x, (a0, m0), m, U, S. split_and!; [by apply LΨ|done|simpl; eexists; by apply hlmax_hlow, hpay_hforget|].
        intros j Ψin Ξ' K Hj HC2 [-> Hok] _ Hcin Hw'. cbn [fst snd sentc]. rewrite ?difference_empty_L.
        cbn [fst snd] in Hok, Hcin. rewrite EΣf in Hok, Hcin |- *.
        simpl in Hcin. destruct Hcin as (Hwin & Htin & Hmr & HR').
        destruct HR' as (S0' & x' & a' & m' & ξ' & U' & S' & Ξ1 & Ho' & Hu' & _ & -> & ->).
        rewrite hforget_lookup_ifc, lookup_tag, Ho in Ho' by done. simpl in Ho'. injection Ho' as <- <- <- <-.
        rewrite Hu in Hu'. injection Hu' as <- <- <-.
        set (v := ((S, x⁺), (m0.1, m0)) : mentry).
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
        + assert (dom (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ))) ## dom (tag i Ψin)) as Dd.
          { rewrite dom_insert_L, dom_tag, (hlow_dom _ _ _ _ (hlmax_hlow _ _ _ Hpay)), dom_tag.
            apply map_disjoint_dom in Hd. clear -Hd HoΘ. set_solver. }
          fold (tag i Ψin). rewrite <-hlmax_hforget, <-hforget_insert by done.
          rewrite <-(hforget_union_off C _ (tag i Ψin)), hforget_hforget, (union_comm_L _ C);
            [|intros k Hk; rewrite dom_tag in Hk; by apply HinC|exact Dd].
          apply hcup_hforget. unfold Θu. rewrite tag_union, tag_insert. apply hcup_union, hcup_insert, hcup_tick, Hw.
        + split_and!; [by eexists _, _| |].
          * apply mcap_union.
            -- unfold Θu. destruct (mcap_entry _ _ _ Hcap Ho) as (A & B & D).
               apply mcap_insert; [by apply mcap_mtick|done|done|done].
            -- intros k en Hk. pose proof (Hwin k en Hk) as A. pose proof (Htin k en Hk) as B.
               split_and!; [|done|done]. destruct en as [? [[?|] [[?|] ?]]]; simpl in *; try done; try by eexists; by destruct B.
          * unfold Θu. apply (rcv_mdp Θ Ψin C o v Hdp Hc HoΘ Hd HinC (mrecv_ftag _ _ _ _ _ _ HinC Hmr)).
            intros c Hc'. apply elem_of_union in Hc' as [?|Hc']; [by left|right].
            unfold ifc_closed in Hc'. apply elem_of_map in Hc' as (k & -> & Hk). apply elem_of_filter in Hk as [_ Hk].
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
        exists S0, x, fm, (hforget C (delete o (hlmax i {[o]} (tag i Θ)))). cbn [fst snd sentc]. rewrite ?difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite !hifc_hforget by done. rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. apply hnext_off_forget; [intros o' Ho'; simpl in Ho'; apply elem_of_singleton in Ho' as ->; done|intros; discriminate|].
          exists (hlmax i {[o]} (tag i Θ)). split_and!; [|apply hlmax_hlow|done].
          * apply holds_tag. split; [by eapply elem_of_dom_2|done].
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. clear; set_solver.
        + eapply acE; [done| |apply hcup_hforget, Hcup|exact HA]. split_and!; [by eexists _, _| |].
          * apply mcap_mtick. exact (mcap_le _ _ (delete_subseteq _ _) Hcap).
          * apply mdp_mtick. exact (mdp_sub _ _ _ _ (reflexivity _) (delete_subseteq _ _) Hdp).
      - (* Q-Select *)
        intros i' o b q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H8 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & Hact & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SSel o b)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        change (ftick None) with (None : fuel) in HA.
        set (v := ((bsel b S1 S2, sel_pt x b), (fm.2.1, fm.2)) : mentry).
        assert (hcup (tag i (<[o := v]> (mtick Θ))) (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))) as Hcup.
        { rewrite tag_insert. apply hcup_insert, hcup_tick, Hw. }
        assert (sth (mproj (<[o := v]> (mtick Θ))) (<[o := v.1]> Σ) ΘB C) as Hs2.
        { rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2]. }
        exists S0, x, fm, S1, S2, (hforget C (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))). cbn [fst snd sentc]. rewrite ?difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite !hifc_hforget by done. rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. apply hnext_off_forget; [intros o' Ho'; simpl in Ho'; apply elem_of_singleton in Ho' as ->; done|intros; discriminate|].
          exists S0, x, fm.1, fm.2, S1, S2, (hlmax i {[o]} (tag i Θ)). split_and!; [|done|apply hlmax_hlow|done].
          * rewrite lookup_tag, Ho. by destruct fm.
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. clear; set_solver.
        + eapply acE; [done| |apply hcup_hforget, Hcup|exact HA]. by eapply pth_upd.
      - (* Q-Branch *)
        intros i' o b q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H9 _ _ _ Hs') as (S0 & x & fm & S1 & S2 & Ho & Hu & Hact & HA).
        assert (ech o ∉ C) as Hc by (apply (HsubC o (SBra o b)); [done|simpl; set_solver]).
        unfold mact, cnt, cact in Hact. destruct Hact as (_ & _ & Hfs & _).
        change (ftick None) with (None : fuel) in HA.
        set (v := ((bsel b S1 S2, bra_pt x b), (fm.2.1, fm.2)) : mentry).
        assert (hcup (tag i (<[o := v]> (mtick Θ))) (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))) as Hcup.
        { rewrite tag_insert. apply hcup_insert, hcup_tick, Hw. }
        assert (sth (mproj (<[o := v]> (mtick Θ))) (<[o := v.1]> Σ) ΘB C) as Hs2.
        { rewrite mproj_insert, mproj_mtick. apply sth_upd; [done|done|rewrite dom_mproj; by eapply elem_of_dom_2]. }
        exists S0, x, fm, S1, S2, (hforget C (<[o := (i, v)]> (hlmax i {[o]} (tag i Θ)))). cbn [fst snd sentc]. rewrite ?difference_empty_L.
        split_and!.
        + by apply LΨ.
        + done.
        + rewrite !hifc_hforget by done. rewrite (mproj_hifc_cup _ _ _ Hcup), (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. apply hnext_off_forget; [intros o' Ho'; simpl in Ho'; apply elem_of_singleton in Ho' as ->; done|intros; discriminate|].
          exists S0, x, fm.1, fm.2, S1, S2, (hlmax i {[o]} (tag i Θ)). split_and!; [|done|apply hlmax_hlow|done].
          * rewrite lookup_tag, Ho. by destruct fm.
          * eapply hpay_fspare; [|exact Hfs]. unfold mctr. rewrite dom_fmap_L. clear; set_solver.
        + eapply acE; [done| |apply hcup_hforget, Hcup|exact HA]. by eapply pth_upd.
      - (* Q-Link *)
        intros i' os q' Hst. destruct (istep_one_offer _ _ _ _ _ _ Hst) as (-> & e' & Hs' & Hsub & ->).
        destruct (H10 _ _ Hs') as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Hos & Hne & L1 & L2 & Hd & Hcnt & HA).
        assert (ech o1 ∉ C) as Hc1 by (apply (HsubC o1 (SLink os)); [done|simpl; set_solver]).
        assert (ech o2 ∉ C) as Hc2 by (apply (HsubC o2 (SLink os)); [done|simpl; set_solver]).
        assert (sth (mproj (delete o1 (delete o2 Θ))) (delete o1 (delete o2 Σ)) ΘB C) as Hs2.
        { rewrite !mproj_delete. apply sth_del; [|done]. by apply sth_del. }
        subst os.
        exists o1, o2, S1, S2, x, fm1, fm2, (hforget C (delete o1 (delete o2 (tag i Θ)))). cbn [fst snd sentc].
        rewrite ?difference_empty_L. split_and!; [done|done|by apply LΨ|by apply LΨ|done| | |].
        + rewrite !hifc_hforget by done. rewrite <-!tag_delete, (iface_sth _ i _ _ _ Hs2), EΣ. done.
        + simpl. apply hnext_off_forget; [intros o' Ho'; simpl in Ho'; apply elem_of_union in Ho' as [->%elem_of_singleton| ->%elem_of_singleton]; done|intros; discriminate|].
          exists o1, o2. split_and!; [done|done| |done].
          destruct (link_cnt Θ o1 o2 o1 o2 _ _ eq_refl Hne Hne L1 L2 Hcnt) as (Hss & L12 & L21).
          simpl in Hss, L12, L21. exists S1, S2, x, fm1.1, fm1.2, fm2.1, fm2.2.
          rewrite !lookup_tag, L1, L2. destruct fm1, fm2. split_and!; done.
        + rewrite <-!tag_delete. eapply acE; [done| |apply hcup_refl|exact HA].
          assert (delete o1 (delete o2 Θ) ⊆ Θ) as Hsb by (etrans; apply delete_subseteq).
          split_and!; [by eexists _, _|exact (mcap_le _ _ Hsb Hcap)|exact (mdp_sub _ _ _ _ (reflexivity _) Hsb Hdp)].
      - (* Q-Discard *)
        intros i' o q' Hst. destruct (istep_one _ _ _ _ _ Hst) as [(α' & ? & Heq & Hbz & _)|[(?&?&Heq&_)|[(?&?&?&Heq&_)|
          [(?&?&?&Heq&_)|[(?&?&Heq&_)|(o' & e' & Heq & Hs' & ->)]]]]]; try discriminate.
        1: { exfalso. injection Heq as _ <-. destruct Hbz as [Hbz|Hbz]; discriminate. }
        injection Heq as -> <-.
        destruct (H11 _ _ Hs') as (S0 & x & fm & Ho & Hu & HA).
        pose proof (Lp _ _ _ Ho) as Hos.
        assert (delete o Θ ⊆ Θ) as Hsb by apply delete_subseteq.
        split.
        { destruct (decide (ech o ∈ C)) as [Hc|Hc]; [by left|right]. exists S0, x, fm. split; [by apply LΨ|done]. }
        destruct (decide (ech o ∈ C)) as [Hc|Hc].
        + destruct (sth_dis (mproj Θ) Σ ΘB C Hs o S0 x Hc Hos) as (S' & x' & Ho' & Hid & Hs'').
          rewrite <-mproj_delete in Hs''.
          exists (hforget (C ∖ {[ech o]}) (tag i (delete o Θ))). split_and!.
          * exists {[edual o := (S', x')]}. split_and!; [by rewrite dom_singleton_L|by intros []
              |intros o'' y Hy; apply lookup_singleton_Some in Hy as [_ <-]; simpl; by apply Hid|].
            simpl. rewrite hifc_hforget by done. rewrite (iface_sth _ i _ _ _ Hs''). by rewrite ?EΣf.
          * simpl. exists (hforget (C ∖ {[ech o]}) (tag i (delete o Θ))). split; [|apply hghost_refl].
            simpl. exists (filter (λ kv : cend * hentry, kv.1 = edual o) (tag i Θ)). split_and!.
            -- intros k Hk. apply elem_of_dom in Hk as [he Hk]. apply map_lookup_filter_Some in Hk as [_ Hk].
               simpl in Hk. subst k. clear. set_solver.
            -- intros Hn. exfalso. by apply Hn.
            -- intros k he Hk. apply map_lookup_filter_Some in Hk as [Hk Ek]. simpl in Ek. subst k.
               apply lookup_tag_Some in Hk as (en & Hk & ->). simpl.
               rewrite lookup_mproj, Hk in Ho'. simpl in Ho'. injection Ho' as Ho'. rewrite Ho'. simpl. by apply Hid.
            -- rewrite decide_True by done. rewrite tag_delete. by apply Fusion.hforget_release_q.
          * eapply acE; [done| |apply hcup_refl|exact HA]. split; [by eexists _, _|].
            split; [exact (mcap_le _ _ Hsb Hcap)|exact (mdp_sub C _ _ _ (ltac:(set_solver) : C ∖ {[ech o]} ⊆ C) Hsb Hdp)].
        + assert (sth (mproj (delete o Θ)) (delete o Σ) ΘB C) as Hs2.
          { rewrite mproj_delete. exact (sth_del _ _ _ _ Hs o Hc). }
          replace (C ∖ {[ech o]}) with C by (clear -Hc; set_solver).
          exists (hforget C (tag i (delete o Θ))). split_and!.
          * exists ∅. split_and!; [by rewrite dom_empty_L|done|by intros ? ? ?|].
            rewrite (left_id_L ∅ (∪)). simpl. rewrite hifc_hforget by done. rewrite (iface_sth _ i _ _ _ Hs2). by rewrite ?EΣf.
          * simpl. exists (hforget C (tag i (delete o Θ))). split; [|apply hghost_refl].
            simpl. exists ∅. split_and!; [by rewrite dom_empty_L|done|by intros ? ? ?|].
            rewrite decide_False by done. rewrite (left_id_L ∅ (∪)), tag_delete. apply hforget_delete.
          * eapply acE; [done| |apply hcup_refl|exact HA]. split; [by eexists _, _|].
            split; [exact (mcap_le _ _ Hsb Hcap)|exact (mdp_sub C _ _ _ (reflexivity _) Hsb Hdp)].
    Qed.
  End core.
End lf.
