(** * The one relation under terms related occurrence by occurrence

    Let h be a map of ends injective on the ends of Ψ, and let e' be a
    term of the shape of e whose ends stand opposite those of e by
    [hR h Ψ]: an end of Ψ by its image under h, any other end by any end.
    Then

      v ∈ V[κ,cm]^W _ n⟦Ψ ⊢ T⟧        ⟹  v' ∈ V[κ,cm]^W _ n⟦mren h Ψ ⊢ T⟧          [Vm_crel]
      e ∈ E[κ,cm]^W _ n⟦Ψ ⊢ T ! d⟧^F  ⟹  e' ∈ E[κ,cm]^W _ n⟦mren h Ψ ⊢ T ! d⟧^F    [Em_crel]

    An end the term does not hold is never acted on, because every
    obligation reads the entry of its subject, so the ends that stand
    opposite such an end do not matter. The proof is the simulation of
    relation/MRename.v with [crel] in place of [emap]: the steps of e'
    come from steps of e ([crel_back], [crel_tstep]), a creation of e' is
    matched by a creation of a fresh name, and a received value and an
    argument are pulled back to fresh channels ([mpull_value]).
    [Vm_rename] is the instance R := graph of h. A value no longer holds
    exactly the ends it mentions, so the fusion of processes
    (compat/Fusion.v) needs this form for the payloads it carries. *)

From GV Require Export compat.Occ.
From GV Require Import relation.MRename.

Definition hR {Y : Type} (h : cend → cend) (m : gmap cend Y) : cend → cend → Prop :=
  λ o o', o ∈ dom m → o' = h o.

Lemma hR_mono {Y Z : Type} h h' (m : gmap cend Y) (m' : gmap cend Z) e e' :
  (∀ o, o ∈ fends e → o ∈ dom m' → o ∈ dom m ∧ h' o = h o) → crel (hR h m) e e' → crel (hR h' m') e e'.
Proof.
  intros H. apply crel_mono. intros o o' Ho Hr Hd. destruct (H o Ho Hd) as [A B]. rewrite B. by apply Hr.
Qed.

(** ** Steps of related terms *)

Lemma act_steps e a : act e = Some a → ∃ α f, tstep e α f.
Proof.
  intros Ha. destruct a as [| | |v|o|o v|o|o1 o2|o i|o|o].
  - destruct (act_offer e _ LBeta Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ LForce Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LNew ""%string) Ha I) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSpawn v) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SRecv o EUnit)) Ha) as [f Hf]; [split; [done|constructor]|]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SClose o)) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SSel o i)) Ha (conj eq_refl eq_refl)) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LSess (SBra o false)) Ha eq_refl) as [f Hf]. by eexists _, f.
  - destruct (act_offer e _ (LDiscard o) Ha eq_refl) as [f Hf]. by eexists _, f.
Qed.

Lemma crel_irred (R : cend → cend → Prop) e e' : crel R e e' → irred e' → irred e.
Proof.
  intros Hc Hi. destruct (crel_act R e e' Hc) as [[E _]|(a & a' & _ & Ea' & _)]; [by apply act_None_irred|].
  destruct (act_steps e' a' Ea') as (α & f & Hf). by destruct (Hi α f).
Qed.

Lemma crel_back (R : cend → cend → Prop) e e' α' f' : crel R e e' → tstep e' α' f' →
  ∃ a a', act e = Some a ∧ act e' = Some a' ∧ arel R a a' ∧ offers a' α'.
Proof.
  intros Hc Hs. destruct (act_step _ _ _ Hs) as (a' & Ha' & Ho).
  destruct (crel_act R e e' Hc) as [[_ E]|(a & a'' & Ha & Ha'' & Har)]; [congruence|].
  rewrite Ha' in Ha''. injection Ha'' as <-. eauto 10.
Qed.

(** A session step of e has a session step of e' with related subjects. *)
Lemma crel_sess (R : cend → cend → Prop) e e' σ f : crel R e e' → tstep e (LSess σ) f →
  ∃ σ' f', tstep e' (LSess σ') f' ∧ (∀ o, o ∈ sends σ → ∃ o', o' ∈ sends σ' ∧ R o o') ∧
    (∀ o', o' ∈ sends σ' → ∃ o, o ∈ sends σ ∧ R o o') ∧ (slink σ → slink σ').
Proof.
  intros Hc Hs. destruct (act_step _ _ _ Hs) as (a & Ha & Ho).
  destruct (crel_act R e e' Hc) as [[E _]|(a0 & a' & Ha0 & Ha' & Har)]; [congruence|].
  rewrite Ha in Ha0. injection Ha0 as <-.
  destruct a as [| | |v|o|o v|o|o1 o2|o i|o |], a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |];
    simpl in Har; try contradiction; destruct σ as [?|?|?|?|?|?]; simpl in Ho; try contradiction.
  - destruct (act_offer e' _ (LSess (SRecv o' EUnit)) Ha') as [f' Hf']; [split; [done|constructor]|].
    exists (SRecv o' EUnit), f'. simpl. split_and!; [done| | |done]; intros u Hu; apply elem_of_singleton in Hu as ->;
      [exists o'|exists o]; destruct Ho as [<- _]; split; [set_solver|done|set_solver|done].
  - destruct Har as [Hr Hv]. destruct (act_offer e' _ (LSess (SSend o' v')) Ha' (conj eq_refl eq_refl)) as [f' Hf'].
    exists (SSend o' v'), f'. simpl. destruct Ho as [<- <-].
    split_and!; [done| | |done]; intros u Hu; apply elem_of_singleton in Hu as ->; [exists o'|exists o]; split; set_solver.
  - destruct (act_offer e' _ (LSess (SClose o')) Ha' eq_refl) as [f' Hf'].
    exists (SClose o'), f'. simpl. rewrite <-Ho.
    split_and!; [done| | |done]; intros u Hu; apply elem_of_singleton in Hu as ->; [exists o'|exists o]; split; set_solver.
  - destruct Har as [H1 H2]. destruct (act_offer e' (ALink o1' o2') (LSess (SLink ({[o1']} ∪ {[o2']}))) Ha' eq_refl) as [f' Hf'].
    exists (SLink ({[o1']} ∪ {[o2']})), f'. simpl. subst. split_and!; [done| | |done].
    + intros u Hu. apply elem_of_union in Hu as [->%elem_of_singleton| ->%elem_of_singleton]; [exists o1'|exists o2']; split; set_solver.
    + intros u Hu. apply elem_of_union in Hu as [->%elem_of_singleton| ->%elem_of_singleton]; [exists o1|exists o2]; split; set_solver.
  - destruct Har as [Hr <-]. destruct (act_offer e' _ (LSess (SSel o' i)) Ha' (conj eq_refl eq_refl)) as [f' Hf'].
    exists (SSel o' i), f'. simpl. destruct Ho as [<- <-].
    split_and!; [done| | |done]; intros u Hu; apply elem_of_singleton in Hu as ->; [exists o'|exists o]; split; set_solver.
  - rename select bool into b. destruct (act_offer e' _ (LSess (SBra o' b)) Ha' eq_refl) as [f' Hf'].
    exists (SBra o' b), f'. simpl. rewrite <-Ho.
    split_and!; [done| | |done]; intros u Hu; apply elem_of_singleton in Hu as ->; [exists o'|exists o]; split; set_solver.
Qed.

Lemma crel_stable (R : cend → cend → Prop) e e' : crel R e e' → stable_t e → stable_t e'.
Proof.
  intros Hc Hst α' f' Hs. destruct (crel_back R e e' α' f' Hc Hs) as (a & a' & Ha & Ha' & Har & Ho).
  destruct a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |od'];
    destruct a as [| | |v|o|o v|o|o1 o2|o i|o|od]; simpl in Har; try contradiction;
    try (destruct α' as [| | | |σ|od2]; simpl in Ho; try contradiction; by eexists).
  - destruct (act_offer e _ LBeta Ha I) as [f Hf]. by destruct (Hst _ _ Hf).
  - destruct (act_offer e _ LForce Ha I) as [f Hf]. by destruct (Hst _ _ Hf).
  - destruct (act_offer e _ (LNew ""%string) Ha I) as [f Hf]. by destruct (Hst _ _ Hf).
  - destruct (act_offer e _ (LSpawn v) Ha eq_refl) as [f Hf]. by destruct (Hst _ _ Hf).
  - destruct (act_offer e _ (LDiscard od) Ha eq_refl) as [f Hf]. by destruct (Hst _ _ Hf).
Qed.

Lemma crel_unit_inv R v' : crel R EUnit v' → v' = EUnit.
Proof. by inversion 1. Qed.
Lemma crel_lam_inv R e v' : crel R (Lam e) v' → ∃ e', v' = Lam e' ∧ crel R e e'.
Proof. inversion 1; subst; eauto. Qed.
Lemma crel_pair_inv R v1 v2 v' : crel R (Pair v1 v2) v' → ∃ v1' v2', v' = Pair v1' v2' ∧ crel R v1 v1' ∧ crel R v2 v2'.
Proof. inversion 1; subst; eauto 10. Qed.
Lemma crel_inj_inv R b u v' : crel R (Inj b u) v' → ∃ u', v' = Inj b u' ∧ crel R u u'.
Proof. inversion 1; subst; eauto. Qed.
Lemma crel_box_inv R e v' : crel R (EBox e) v' → ∃ e', v' = EBox e' ∧ crel R e e'.
Proof. inversion 1; subst; eauto. Qed.
Lemma crel_chan_inv R o v' : crel R (Chan o) v' → ∃ o', v' = Chan o' ∧ R o o'.
Proof. inversion 1; subst; eauto. Qed.

(** ** Readiness of related terms *)

Lemma ready_crel W (Θ : senv) F e e' h :
  kinj h Θ → crel (hR h Θ) e e' → (∀ σ f, tstep e (LSess σ) f → sends σ ⊆ dom Θ) →
  ready _ W(Θ ∣ F, e) → ready _ W(kren h Θ ∣ F, e').
Proof.
  intros Hk Hc Hsends H Hst'.
  assert (stable_t e) as Hst by (apply (crel_stable (flip (hR h Θ)) e' e); [by apply crel_flip|done]).
  destruct (H Hst) as [H1 H2].
  assert (∀ o, offered_t Θ e o → offered_t (kren h Θ) e' (h o)) as Hoff1.
  { intros o [Hd (σ & f & Hs & Ho)]. destruct (crel_sess _ _ _ _ _ Hc Hs) as (σ' & f' & Hs' & A & _ & _).
    destruct (A o Ho) as (o' & Ho' & Hr). rewrite (Hr Hd) in Ho'. split.
    - rewrite kren_dom by done. apply elem_of_map. by exists o.
    - by exists σ', f'. }
  assert (∀ o', offered_t (kren h Θ) e' o' → ∃ o, o' = h o ∧ offered_t Θ e o) as Hoff2.
  { intros o' [Hd (σ' & f' & Hs' & Ho')].
    destruct (crel_sess _ _ _ _ _ (crel_flip _ _ _ Hc) Hs') as (σ & f & Hs & B & _ & _).
    destruct (B o' Ho') as (o & Ho & Hr). unfold flip, hR in Hr.
    assert (o ∈ dom Θ) as HoΘ by (by apply (Hsends σ f)).
    exists o. split; [by apply Hr|]. split; [done|]. eauto. }
  destruct H1 as [o0 H1]. split; [exists (h o0); by apply Hoff1|].
  destruct H2 as [(os & f & Hl)|Hb]; [left|right].
  - destruct (crel_sess _ _ _ _ _ Hc Hl) as (σ' & f' & Hs' & _ & _ & Hsl).
    destruct σ' as [| | | | |os']; simpl in Hsl; try (by destruct (Hsl I)). by exists os', f'.
  - intros o' S x Ho' Hx. destruct (Hoff2 _ Ho') as (o & -> & Ho).
    apply kren_lookup_held in Hx; [|done|by destruct Ho].
    destruct (Hb _ _ _ Ho Hx) as [B1 B2]. split; [|done].
    intros o2' S' x' Hx' Hno. destruct (kren_lookup_inv _ _ _ _ Hx') as (o2 & -> & Ho2).
    apply (B1 _ _ _ Ho2). intros Hoff. by apply Hno, Hoff1.
Qed.

Lemma mready_crel W (Ψ : menv) F e e' h :
  kinj h Ψ → crel (hR h Ψ) e e' → (∀ σ f, tstep e (LSess σ) f → sends σ ⊆ dom Ψ) →
  ready _ W(mproj Ψ ∣ F, e) → ready _ W(mproj (mren h Ψ) ∣ F, e').
Proof.
  intros Hk Hc Hs H. rewrite mproj_mren by done. apply (ready_crel W (mproj Ψ) F e e' h); [by apply kinj_mproj| | |done].
  - revert Hc. apply crel_mono. intros o o' _ Hr Hd. rewrite dom_mproj in Hd. by apply Hr.
  - intros σ f Hst. rewrite dom_mproj. by apply (Hs σ f).
Qed.

(** ** V and E of related terms *)

Section crename.
  Context (κ : ctable) (cm : option mode).

  Definition VRc n T : Prop :=
    ∀ W Ψ v v' h, kinj h Ψ → crel (hR h Ψ) v v' → Vm κ cm n W Ψ T v → Vm κ cm n W (mren h Ψ) T v'.
  Definition ERc n T : Prop :=
    ∀ W Ψ F d e e' h, kinj h Ψ → crel (hR h Ψ) e e' → Em κ cm n W Ψ T F d e →
      Em κ cm n W (mren h Ψ) T F d e'.

  (** An argument or a received value, pulled back: it stands opposite
      the value it comes from. *)
  Lemma crel_pulled h' (Ψ : menv) w0 w : emap h' w0 = w → crel (hR h' Ψ) w0 w.
  Proof. intros <-. apply crel_emap. intros o _ _. done. Qed.

  Lemma CV_step n T :
    (∀ j, olt j n → ∀ T, VRc j T ∧ ERc j T) →
    (∀ T', tsize T' < tsize T → ∀ j, ole j n → VRc j T') →
    (c_beta κ = 0 → ∀ U, tsize U < tsize T → ∀ j, ole j n → ERc j U) →
    VRc n T.
  Proof.
    intros IHl IHt IHe W Ψ v v' h Hk Hc. unfold VRc in IHt.
    destruct T as [|ub lb c T1 U a0|T1 U|T1 U|ub c U|s x a0 mt0|m T1|m T1|kk T1|lb C T1 ac|lb C T1].
    - intros [-> ->]%Vm_unit_iff. rewrite (crel_unit_inv _ _ Hc). apply Vm_unit_iff. by rewrite gren_empty.
    - intros (e & -> & Hlb & Hcb & H)%Vm_lolli_iff. destruct (crel_lam_inv _ _ _ Hc) as (e' & -> & He').
      apply Vm_lolli_iff. exists e'. split_and!.
      + done.
      + rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
      + revert Hcb. apply cnt_map. intros _. by apply ren_cabove.
      + intros W' j Ψ0' Ψw w F HW Hj Hd Hub Hp Hc' Hw.
        pose proof (proj1 (mrename_level κ cm j T1)) as HV1.
        assert (ERc j U) as HEU.
        { destruct (decide (c_beta κ = 0)) as [Hb|Hb]; [apply IHe; [done|simpl; lia|exact (oadd_le_l _ _ _ Hj)]|].
          by apply IHl, (oadd_lt _ _ _ Hb Hj). }
        destruct (gpull_facts h Ψ Ψ0' Hk Hp) as (Hdom & Hren0 & Hp0 & _).
        assert (kinj h (gpull h Ψ Ψ0')) as Hkc by (apply (kinj_mono _ Ψ); [by rewrite Hdom|done]).
        destruct (mpull_value κ cm j W' T1 h (gpull h Ψ Ψ0') Ψw w (set_map ech (dom Ψ) ∪ fchans e) HV1 Hkc
          ltac:(rewrite Hdom; set_solver) ltac:(by rewrite Hren0) Hw)
          as (h' & w0 & Ψ0 & Hw0 & Hd0 & Hww & Hext & Hk' & Hren & Hfr).
        assert (cnt cm (λ _, ccall a0 (mctr Ψ) (mctr (gpull h Ψ Ψ0')))) as Hcc.
        { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
        pose proof (H W' j (gpull h Ψ Ψ0') Ψ0 w0 F HW Hj Hd0 Hub Hp0 Hcc Hw0) as HE.
        assert (crel (hR h' (gpull h Ψ Ψ0' ∪ Ψ0)) (subst1 w0 e) (subst1 w e')) as Hcs.
        { apply crel_subst1; [by apply crel_pulled|]. revert He'. apply hR_mono.
          intros o Ho Hd'. rewrite dom_union_L, elem_of_union, Hdom in Hd'.
          assert (ech o ∈ set_map ech (dom Ψ) ∪ fchans e) as HX.
          { apply elem_of_union_r, elem_of_fchans. by exists o. }
          destruct Hd' as [Hd'|Hd'].
          - split; [done|]. by apply Hext.
          - exfalso. by apply (Hfr o Hd'). }
        pose proof (HEU W' _ F c _ _ h' Hk' Hcs HE) as HR.
        rewrite gren_union in HR by done.
        rewrite (gren_ext h' h (gpull h Ψ Ψ0')) in HR.
        * by rewrite Hren0, Hren in HR.
        * intros o Ho. apply Hext. apply elem_of_union_l, elem_of_map. exists o. by rewrite <-Hdom.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2)%Vm_prod_iff.
      destruct (crel_pair_inv _ _ _ _ Hc) as (v1' & v2' & -> & Hc1 & Hc2). apply Vm_prod_iff.
      assert (kinj h Ψ1) as K1 by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      assert (kinj h Ψ2) as K2 by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      exists v1', v2', (mren h Ψ1), (mren h Ψ2).
      split_and!; [done|by apply gren_disjoint|by apply gren_union| |].
      + apply (IHt T1 ltac:(simpl; lia) n (ole_refl _) W Ψ1 v1 v1' h K1); [|done].
        revert Hc1. apply hR_mono. intros o _ Ho. split; [rewrite dom_union_L; set_solver|done].
      + apply (IHt U ltac:(simpl; lia) n (ole_refl _) W Ψ2 v2 v2' h K2); [|done].
        revert Hc2. apply hR_mono. intros o _ Ho. split; [rewrite dom_union_L; set_solver|done].
    - intros [(u & -> & H)|(u & -> & H)]%Vm_sum_iff; destruct (crel_inj_inv _ _ _ _ Hc) as (u' & -> & Hcu);
        apply Vm_sum_iff; [left|right]; exists u'; (split; [done|]);
        [apply (IHt T1 ltac:(simpl; lia) n (ole_refl _) W Ψ u u' h)|apply (IHt U ltac:(simpl; lia) n (ole_refl _) W Ψ u u' h)]; done.
    - intros (-> & e & -> & H)%Vm_box_iff. destruct (crel_box_inv _ _ _ Hc) as (e' & -> & He').
      apply Vm_box_iff. rewrite gren_empty.
      split; [done|]. exists e'. split_and!; [done|].
      intros W' j F HW Hj Hub.
      assert (olt j n) as Hjn.
      { pose proof (c_force_pos κ) as Hcf. apply (oadd_lt _ (c_force κ)); [lia|exact Hj]. }
      rewrite <-(gren_empty (Y:=mentry) h).
      apply (proj2 (IHl j Hjn _) _ ∅ _ _ (subst1 (EBox e) e)); [apply kinj_nil| |by apply H].
      apply crel_subst1; [by constructor|]. revert He'. apply crel_mono. intros o o' _ _ Hd. by rewrite dom_empty_L in Hd.
    - intros (o & s' & fm & -> & -> & Hs & Hcs)%Vm_sess_iff. destruct (crel_chan_inv _ _ _ Hc) as (o' & -> & Ho).
      apply Vm_sess_iff. exists (h o), s', fm. rewrite gren_singleton. rewrite (Ho ltac:(rewrite dom_singleton_L; set_solver)).
      done.
    - intros (xs & Hxs & H)%Vm_exp_iff. apply Vm_exp_iff. exists xs. split; [done|].
      assert (tsize (ty_inst xs T1) < tsize (TExP m T1)) as Hsz by (unfold ty_inst; rewrite tsize_pinst; simpl; lia).
      apply (IHt (ty_inst xs T1) Hsz n (ole_refl _) W Ψ v v' h); done.
    - intros H. rewrite Vm_allp_iff in H. rewrite Vm_allp_iff. intros xs Hxs.
      assert (tsize (ty_inst xs T1) < tsize (TAllP m T1)) as Hsz by (unfold ty_inst; rewrite tsize_pinst; simpl; lia).
      apply (IHt (ty_inst xs T1) Hsz n (ole_refl _) W Ψ v v' h); [done|done|by apply H].
    - intros H. rewrite Vm_alls_iff in H. rewrite Vm_alls_iff. intros ss Hss Hsc Hsi.
      assert (tsize (sinst_ty (slist ss) T1) < tsize (TAllS kk T1)) as Hsz by (rewrite tsize_sinst; simpl; lia).
      apply (IHt (sinst_ty (slist ss) T1) Hsz n (ole_refl _) W Ψ v v' h); [done|done|by apply H].
    - intros (Hv & Hlb & Hcb & H)%Vm_imp_iff. apply Vm_imp_iff. split_and!.
      + by rewrite <-(crel_val _ _ _ Hc).
      + rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
      + revert Hcb. apply cnt_map. intros _. by apply ren_cabove.
      + intros W' Ψ0' HW HC Hp Hc'.
        destruct (gpull_facts h Ψ Ψ0' Hk Hp) as (Hdom & Hren0 & Hp0 & _).
        assert (kinj h (gpull h Ψ Ψ0')) as Hkc by (apply (kinj_mono _ Ψ); [by rewrite Hdom|done]).
        assert (cnt cm (λ _, ccall ac (mctr Ψ) (mctr (gpull h Ψ Ψ0')))) as Hcc.
        { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
        pose proof (H W' (gpull h Ψ Ψ0') HW HC Hp0 Hcc) as HV0.
        rewrite <-Hren0.
        assert (tsize T1 < tsize (TImp lb C T1 ac)) as Hsz by (simpl; lia).
        apply (IHt _ Hsz n (ole_refl _) W' (gpull h Ψ Ψ0') v v' h Hkc); [|done].
        revert Hc. apply hR_mono. intros o _ Ho. split; [by rewrite Hdom in Ho|done].
    - intros (Hlb & HC & H)%Vm_and_iff. apply Vm_and_iff.
      rewrite mproj_mren, kren_heads; [|by apply kinj_mproj|done].
      split_and!; [done|done|].
      assert (tsize T1 < tsize (TAnd lb C T1)) as Hsz by (simpl; lia).
      apply (IHt T1 Hsz n (ole_refl _) W Ψ v v' h); done.
  Qed.
  (** One level of E at T, given V at T and at the payloads of free sends. *)
  Lemma CE_step n T :
    (∀ j, olt j n → ∀ T, VRc j T ∧ ERc j T) → VRc n T → VRc n TUnit →
    (c_give κ = 0 → ∀ T', VRc n T') →
    ERc n T.
  Proof.
    intros IHl HVT HVU HVP.
    intros W Ψ F d e e' h Hk Hc HE.
    cut (∀ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e → T0 = T ∨ T0 = TUnit →
           ∀ e' h, kinj h Ψ → crel (hR h Ψ) e e' → Em κ cm n W (mren h Ψ) T0 F d e');
      [intros H; by apply (H W Ψ T F d e HE (or_introl eq_refl))|].
    clear W Ψ F d e e' h Hk Hc HE.
    refine (Em_ind κ cm n _ _). intros W Ψ T0 F d e Hb HT0 e' h Hk Hc.
    assert (VRc n T0) as HV0 by (destruct HT0 as [->| ->]; done).
    assert (Em κ cm n W Ψ T0 F d e) as HE.
    { apply Em_iff. revert Hb. apply MEbody_mapX. by intros ? ? ? ? ? ? [? _]. }
    set (X := set_map (D:=gset chan) ech (dom Ψ) ∪ fchans e).
    assert (∀ o, o ∈ dom Ψ → ech o ∈ X) as HXd.
    { intros o Ho. apply elem_of_union_l, elem_of_map. by exists o. }
    assert (∀ o, o ∈ fends e → ech o ∈ X) as HXe.
    { intros o Ho. apply elem_of_union_r, elem_of_fchans. by exists o. }
    assert (∀ c, c ∉ X → cfresh c (mproj Ψ)) as Hcf.
    { intros c Hc0. unfold cfresh. rewrite dom_mproj.
      split; intros Hin; apply Hc0, elem_of_union_l, elem_of_map; eexists; (split; [|exact Hin]); done. }
    apply Em_iff, MEbody_intro. intros W1 HW1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ Hb HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    assert (∀ σ f, tstep e (LSess σ) f → sends σ ⊆ dom Ψ) as Hsends.
    { intros σ f Hst. exact (Em_sends_any κ cm n W Ψ T0 F d e σ f HE Hst). }
    assert (∀ Wx c Ψ' d' f f' h', kinj h' Ψ' → crel (hR h' Ψ') f f' →
      mat_cost_E n c (Em κ cm) (λ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e ∧
          (T0 = T ∨ T0 = TUnit → ∀ e' h, kinj h Ψ → crel (hR h Ψ) e e' → Em κ cm n W (mren h Ψ) T0 F d e'))
        Wx Ψ' T0 F d' f →
      mat_cost_E n c (Em κ cm) (Em κ cm n) Wx (mren h' Ψ') T0 F d' f') as HacW.
    { intros Wx c Ψ' d' f f' h' Hk' Hc' [A1 A2]. split.
      - intros Hc0. destruct (A1 Hc0) as [_ HΦ]. by apply HΦ.
      - intros Hc0 j Hj. apply (proj2 (IHl j (oadd_lt _ _ _ Hc0 Hj) T0) _ _ _ _ f); [done|done|]. by apply A2. }
    pose proof (HacW W1) as Hac.
    assert (∀ (M : menv) o v, dom M ⊆ dom Ψ → o ∈ dom Ψ → kinj h (<[o := v]> M)) as Hkins.
    { intros M o v HM Ho. eapply kinj_mono; [|exact Hk]. rewrite dom_insert_L. set_solver. }
    assert (∀ (M : menv), dom M ⊆ dom Ψ → kinj h M) as Hksub.
    { intros M HM. by eapply kinj_mono. }
    assert (∀ (M : menv) f f', dom M ⊆ dom Ψ → crel (hR h Ψ) f f' → crel (hR h M) f f') as Hcm.
    { intros M f f' HM. apply hR_mono. intros o _ Ho. split; [set_solver|done]. }
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - (* (stop) *)
      intros Hi. apply (HV0 W1 Ψ e e' h Hk Hc). apply Hs. exact (crel_irred (hR h Ψ) e e' Hc Hi).
    - (* (ready) *)
      intros Hni. apply (mready_crel W1 Ψ F e e' h); [done|done|done|]. apply Hr. intros Hi. apply Hni.
      exact (crel_irred (flip (hR h Ψ)) e' e (crel_flip _ _ _ Hc) Hi).
    - (* O-Beta *)
      intros x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |]; simpl in Ho; try contradiction.
      destruct a as [| | |v|o|o v|o|o1 o2|o i|o |]; simpl in Har; try contradiction.
      destruct (act_offer e ABeta LBeta Ha I) as [e0 He0].
      apply (Hac _ _ _ e0 _ h Hk); [exact (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I)|]. by apply H1.
    - (* O-Force *)
      intros x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |]; simpl in Ho; try contradiction.
      destruct a as [| | |v|o|o v|o|o1 o2|o i|o |]; simpl in Har; try contradiction.
      destruct (act_offer e AForce LForce Ha I) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H3 e0 He0) as [Hcn A]. split.
      + revert Hcn. apply cnt_map. intros _ [Hsp H1d]. split; [|done].
        rewrite gren_dom by done. by apply ren_fspare.
      + rewrite mtick_mren by done. apply (Hac _ _ _ e0); [apply Hksub; by rewrite dom_mtick| |exact A].
        apply Hcm; [by rewrite dom_mtick|done].
    - (* O-New *)
      intros c x Hst Hcq. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |]; simpl in Ho; try contradiction.
      destruct a as [| | |v|o|o v|o|o1 o2|o i|o |]; simpl in Har; try contradiction.
      destruct (fresh_pull h {[c]} X) as (kc & h' & K1 & _ & K3 & K4 & _).
      assert (kc c ∉ X) as Hc'' by (apply K1; set_solver).
      assert (h' (EPos (kc c)) = EPos c) as Hp by (apply (K3 (EPos c)); set_solver).
      assert (h' (ENeg (kc c)) = ENeg c) as Hn by (apply (K3 (ENeg c)); set_solver).
      destruct (act_offer e ANew (LNew (kc c)) Ha I) as [e0 He0].
      destruct (H2 (kc c) e0 He0 (Hcf _ Hc'')) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|].
      destruct (mren_mnew h h' Ψ c (kc c) S π m1 m2 Hk Hcq (Hcf _ Hc'') Hp Hn) as [Hk1 Heq].
      { intros o1 Ho1. by apply K4, HXd. }
      rewrite <-Heq. apply (HacW _ _ _ _ e0); [done| |exact HS].
      assert (crel (hR h' (mnew (kc c) S π m1 m2 Ψ)) e e') as HcR.
      { revert Hc. apply hR_mono. intros o Hoe Hd. unfold mnew in Hd. rewrite !dom_insert_L in Hd.
        assert (ech o ≠ kc c) as Ne by (intros E; apply Hc''; rewrite <-E; by apply HXe).
        assert (o ∈ dom Ψ) as HoΨ.
        { apply elem_of_union in Hd as [Hd|Hd]; [apply elem_of_singleton in Hd as ->; by destruct Ne|].
          apply elem_of_union in Hd as [Hd|Hd]; [apply elem_of_singleton in Hd as ->; by destruct Ne|done]. }
        split; [done|]. by apply K4, HXd. }
      apply (crel_tstep _ e e' _ e0 _ x HcR He0 Hst). simpl. split; intros _; done.
    - (* O-Spawn *)
      intros w x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o'|o' v'|o'|o1' o2'|o' i'|o' |]; simpl in Ho; try contradiction. subst w.
      destruct a as [| | |v|o|o v|o|o1 o2|o i|o |]; simpl in Har; try contradiction.
      destruct (act_offer e (ASpawn v) (LSpawn v) Ha eq_refl) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H4 _ _ He0) as (ΨM & Ψr & A1 & -> & A4 & A5).
      assert (kinj h ΨM) as KM by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      assert (kinj h Ψr) as Kr by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      exists (mren h ΨM), (mren h Ψr). split_and!.
      + by apply gren_disjoint.
      + by apply gren_union.
      + destruct A4 as (e1 & -> & Hlb & Hcb & HA). destruct (crel_lam_inv _ _ _ Har) as (e1' & -> & He1).
        exists e1'. split_and!.
        * done.
        * rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
        * revert Hcb. apply cnt_map. intros _. by apply ren_cabove.
        * intros W' j Ψ0' Ψ' w' F0 HW Hj Hd Hub Hp Hc'.
          destruct (gpull_facts h ΨM Ψ0' KM Hp) as (Hdom & Hren0 & Hp0 & _).
          assert (cnt cm (λ _, ccall (Some 0) (mctr ΨM) (mctr (gpull h ΨM Ψ0')))) as Hcc.
          { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
          destruct (HA W' j (gpull h ΨM Ψ0') ∅ EUnit F0 HW Hj (map_disjoint_empty_r _) Hub Hp0 Hcc)
            as [B1 B2].
          assert (kinj h (gpull h ΨM Ψ0')) as Hkc by (apply (kinj_mono _ ΨM); [by rewrite Hdom|done]).
          assert (crel (hR h (gpull h ΨM Ψ0')) (subst1 EUnit e1) (subst1 EUnit e1')) as Hcs.
          { apply crel_subst1; [constructor|]. revert He1. apply hR_mono. intros o _ Ho.
            rewrite Hdom in Ho. split; [rewrite dom_union_L; set_solver|done]. }
          split.
          -- intros Hjn Hu. apply Vm_unit_iff in Hu as [-> ->]. rewrite map_union_empty.
             rewrite map_union_empty in B1. rewrite <-Hren0.
             apply (proj2 (IHl j Hjn TUnit) _ _ _ _ (subst1 EUnit e1)); [done|done|]. apply B1; [done|by apply Vm_unit_iff].
          -- intros Hb0 [-> ->]. rewrite map_union_empty.
             destruct (B2 Hb0 (conj eq_refl eq_refl)) as [_ B3]. rewrite map_union_empty in B3.
             rewrite <-Hren0. apply (B3 (or_intror eq_refl)); done.
      + apply (Hac _ _ _ e0); [done| |exact A5]. apply Hcm; [rewrite dom_union_L; set_solver|done].
    - (* O-Send *)
      intros o' w x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction.
      destruct Ho as (<- & <-).
      destruct a as [| | |v0|o0|o v|o0|o1 o2|o0 i|o0 |]; simpl in Har; try contradiction. destruct Har as [Ro Rv].
      destruct (act_offer e (ASend o v) (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H5 _ _ _ He0) as (S0 & x0 & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      assert (dom ΨM ∪ dom Ψr ⊆ dom Ψ ∖ {[o]}) as Hdd by (rewrite <-dom_union_L, <-A4, dom_delete_L; done).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Ro HoΨ).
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
        assert (crel (hR h (mtick ΨM)) v v') as Hcv by (apply Hcm; [rewrite dom_mtick; set_solver|done]).
        split.
        * intros Hc1. apply (HVP Hc1 _ _ _ v); [done|done|]. by apply B1.
        * intros Hc1 j Hj Hj'. apply (proj1 (IHl j Hj _) _ _ v); [done|done|]. by apply B2.
      + rewrite (mtick_mren h Ψr Kr).
        rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
        apply (Hac _ _ _ e0); [apply Hkins; [rewrite dom_mtick; set_solver|done]| |exact A7].
        revert Hc0. apply hR_mono. intros u _ Hu. rewrite dom_insert_L, dom_mtick in Hu.
        split; [set_solver|done].
    - (* O-Recv *)
      intros o' w x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction.
      destruct Ho as [<- Hw].
      destruct a as [| | |v0|o|o0 v0|o0|o1 o2|o0 i|o0 |]; simpl in Har; try contradiction.
      destruct (act_offer e (ARecv o) (LSess (SRecv o EUnit)) Ha (conj eq_refl I)) as [e00 He00].
      destruct (H6 _ _ _ He00) as (S0 & x0 & fm & m' & U & S & A1 & A2 & A2' & _).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Har HoΨ).
      exists S0, x0, fm, m', U, S. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      intros j Ψw Hj Hd HVw. pose proof (c_take_pos κ).
      destruct (mpull_value κ cm j W1 (payload_at m' U x0) h Ψ Ψw w X (proj1 (mrename_level κ cm j _)) Hk
        ltac:(set_solver) Hd HVw) as (h' & w0 & Ψ0 & Hw0 & Hd0 & Hww & Hext & Hk' & Hren & Hfr).
      assert (is_val w0) as Hv0 by (rewrite <-Hww, is_val_emap in Hw; done).
      destruct (act_offer e (ARecv o) (LSess (SRecv o w0)) Ha (conj eq_refl Hv0)) as [e0 He0].
      assert (h' o = h o) as Hho by (apply Hext, HXd; done).
      destruct (H6 _ _ _ He0) as (S0' & x0' & fm' & m'' & U' & S' & A1' & A2'' & _ & A3').
      rewrite A1 in A1'. injection A1' as <- <- <-. rewrite A2 in A2''. injection A2'' as <- <- <-.
      assert (Em κ cm j W1 (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψ0) T0 F (ftick d) e0) as HE0
        by (apply A3'; [exact Hj|done|done]).
      rewrite <-insert_union_l in HE0.
      assert (kinj h' (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ ∪ Ψ0))) as Hk2.
      { eapply kinj_mono; [|exact Hk']. rewrite dom_insert_L, !dom_union_L, dom_mtick. set_solver. }
      assert (crel (hR h' (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ ∪ Ψ0))) e e') as HcR.
      { revert Hc. apply hR_mono. intros u Hu Hd2.
        rewrite dom_insert_L, dom_union_L, dom_mtick, !elem_of_union in Hd2.
        assert (u ∈ dom Ψ) as HuΨ.
        { destruct Hd2 as [Hd2|[Hd2|Hd2]]; [apply elem_of_singleton in Hd2 as ->; done|done|].
          exfalso. apply (Hfr u Hd2). by apply HXe. }
        split; [done|]. by apply Hext, HXd. }
      assert (crel (hR h' (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ ∪ Ψ0))) e0 x) as Hc0.
      { apply (crel_tstep _ e e' _ e0 _ x HcR He0 Hst). simpl. by apply crel_pulled. }
      pose proof (proj2 (IHl j (c_take_lt κ n j Hj) T0) W1 _ F _ e0 x h' Hk2 Hc0 HE0) as HR.
      assert (kinj h' (mtick Ψ ∪ Ψ0)) as Hk3.
      { eapply kinj_mono; [|exact Hk']. rewrite !dom_union_L, dom_mtick. set_solver. }
      rewrite gren_insert, gren_union, Hren, Hho in HR by done.
      rewrite (gren_ext h' h (mtick Ψ)) in HR.
      + rewrite mtick_mren by done. by rewrite insert_union_l in HR.
      + intros o1 Ho1. apply Hext, HXd. by rewrite dom_mtick in Ho1.
    - (* O-Close *)
      intros o' x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction. subst o'.
      destruct a as [| | |v0|o0|o0 v0|o|o1 o2|o0 i|o0 |]; simpl in Har; try contradiction.
      destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H7 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Har HoΨ).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite <-(gren_delete h Ψ o Hk HoΨ).
      rewrite (mtick_mren h (delete o Ψ)) by (apply Hksub; rewrite dom_delete_L; set_solver).
      apply (Hac _ _ _ e0); [apply Hksub; rewrite dom_mtick, dom_delete_L; set_solver| |exact A3].
      apply Hcm; [rewrite dom_mtick, dom_delete_L; set_solver|done].
    - (* O-Select *)
      intros o' i x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction.
      destruct Ho as [<- <-].
      destruct a as [| | |v0|o0|o0 v0|o0|o1 o2|o i0|o0 |]; simpl in Har; try contradiction. destruct Har as [Ro <-].
      destruct (act_offer e (ASel o i0) (LSess (SSel o i0)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H8 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Ro HoΨ).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply (Hac _ _ _ e0); [apply Hkins; [rewrite dom_mtick; set_solver|done]| |exact A3].
      revert Hc0. apply hR_mono. intros u _ Hu. rewrite dom_insert_L, dom_mtick in Hu.
      split; [set_solver|done].
    - (* O-Branch *)
      intros o' i x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction. subst o'.
      destruct a as [| | |v0|o0|o0 v0|o0|o1 o2|o0 i0|o |]; simpl in Har; try contradiction.
      destruct (act_offer e (ABra o) (LSess (SBra o i)) Ha eq_refl) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst eq_refl) as Hc0.
      destruct (H9 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Har HoΨ).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply (Hac _ _ _ e0); [apply Hkins; [rewrite dom_mtick; set_solver|done]| |exact A3].
      revert Hc0. apply hR_mono. intros u _ Hu. rewrite dom_insert_L, dom_mtick in Hu.
      split; [set_solver|done].
    - (* O-Link *)
      intros os' x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |]; simpl in Ho; try contradiction. subst os'.
      destruct a as [| | |v0|o0|o0 v0|o0|o1 o2|o0 i0|o0 |]; simpl in Har; try contradiction. destruct Har as [R1 R2].
      destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H10 _ _ He0) as (p1 & p2 & S1 & S2 & x0 & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      assert ({[o1]} ∪ {[o2]} ⊆ dom Ψ) as Hos.
      { rewrite A1. apply elem_of_dom_2 in A3, A4. set_solver. }
      rewrite (R1 ltac:(set_solver)), (R2 ltac:(set_solver)).
      exists (h p1), (h p2), S1, S2, x0, fm1, fm2. split_and!.
      + assert (o1 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as E1 by (rewrite <-A1; set_solver).
        assert (o2 ∈ ({[p1]} ∪ {[p2]} : gset cend)) as E2 by (rewrite <-A1; set_solver).
        assert (p1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as E3 by (rewrite A1; set_solver).
        assert (p2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as E4 by (rewrite A1; set_solver).
        rewrite !elem_of_union, !elem_of_singleton in E1, E2, E3, E4.
        apply set_eq. intros u. rewrite !elem_of_union, !elem_of_singleton.
        split; intros [-> | ->].
        * destruct E1 as [E|E]; rewrite E; tauto.
        * destruct E2 as [E|E]; rewrite E; tauto.
        * destruct E3 as [E|E]; rewrite E; tauto.
        * destruct E4 as [E|E]; rewrite E; tauto.
      + intros Heq. apply A2. exact (Hk p1 p2 _ _ A3 A4 Heq).
      + by apply gren_lookup.
      + by apply gren_lookup.
      + done.
      + revert A5'. apply cnt_map. intros N0 [Hpl Hlk].
        rewrite <-set_map_upair. split; [by apply ren_plink|by apply ren_lok].
      + rewrite <-(gren_delete h Ψ p2); [|done|by eapply elem_of_dom_2].
        rewrite <-(gren_delete h (delete p2 Ψ) p1); [|apply Hksub; set_solver|].
        * apply (Hac _ _ _ e0); [apply Hksub; set_solver| |done].
          apply Hcm; [set_solver|done].
        * apply elem_of_dom. rewrite lookup_delete_ne; [by eexists|done].
    - (* O-Discard *)
      intros o' x Hst. destruct (crel_back _ _ _ _ _ Hc Hst) as (a & a' & Ha & Ha' & Har & Ho).
      destruct a' as [| | |v'|o1'|o1' v'|o1'|o1' o2'|o1' i'|o1' |o1']; simpl in Ho; try contradiction. subst o'.
      destruct a as [| | |v0|o0|o0 v0|o0|o1 o2|o0 i0|o0 |o]; simpl in Har; try contradiction.
      destruct (act_offer e (ADiscard o) (LDiscard o) Ha eq_refl) as [e0 He0].
      pose proof (crel_tstep _ _ _ _ _ _ _ Hc He0 Hst I) as Hc0.
      destruct (H11 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      rewrite (Har HoΨ).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done|].
      rewrite <-(gren_delete h Ψ o); [|done|done].
      apply (Hac _ _ _ e0); [apply Hksub; set_solver| |exact A3].
      apply Hcm; [set_solver|done].
  Qed.

  Lemma crename_level n : ∀ T, VRc n T ∧ ERc n T.
  Proof.
    induction n as [n IHn] using oind.
    assert (∀ j, ole j n → ∀ i, olt i j → ∀ T, VRc i T ∧ ERc i T) as IHj.
    { intros j Hj i Hi. apply IHn. exact (olt_trans_le _ _ _ Hi Hj). }
    assert (∀ j, ole j n → VRc j TUnit) as HVU.
    { intros j Hj. apply CV_step; [by apply IHj|intros T' HT|intros _ U HU];
        [pose proof (tsize_pos T')|pose proof (tsize_pos U)]; simpl in *; lia. }
    assert (∀ T j, ole j n → VRc j T) as HV.
    { intros T. induction T as [T IH] using tsize_ind. intros j Hj.
      apply CV_step; [by apply IHj| |].
      - intros T' HT j' Hj'. apply IH; [done|exact (ole_trans _ _ _ Hj' Hj)].
      - intros Hb U HU j' Hj'. assert (ole j' n) as Hj'n by exact (ole_trans _ _ _ Hj' Hj).
        apply CE_step; [by apply IHj|by apply IH|by apply HVU|].
        intros Hg. pose proof (c_give_pos κ Hb). lia. }
    intros T. split; [by apply HV, ole_refl|].
    apply CE_step; [done|by apply HV, ole_refl|by apply HVU, ole_refl|].
    intros _ T'. by apply HV, ole_refl.
  Qed.

  Theorem Vm_crel n W Ψ T v v' h :
    kinj h Ψ → crel (hR h Ψ) v v' → Vm κ cm n W Ψ T v → Vm κ cm n W (mren h Ψ) T v'.
  Proof. intros Hk Hc. by apply (proj1 (crename_level n T)). Qed.

  Theorem Em_crel n W Ψ T F d e e' h :
    kinj h Ψ → crel (hR h Ψ) e e' → Em κ cm n W Ψ T F d e → Em κ cm n W (mren h Ψ) T F d e'.
  Proof. intros Hk Hc. by apply (proj2 (crename_level n T)). Qed.
End crename.
