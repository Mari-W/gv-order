(** * The open soup invariant across a send to the environment (P_LF v2, stage 3)

    The policy offers, after a send of thread i on the interface end o,
    the interface of the Q-Send clause with: the moved interface ends Ψv
    at their views, the payload environment Ψout at the real counters of
    the moved ends ticked, and the partners Ψe of the moved restricted ends
    at their real counters. The soup after the send ([ooffer_send]) keeps
    [oinv] at that interface. *)

From stdpp Require Import relations.
From GV Require Export soup.OpenOffer.
From GV Require Import compat.PTerm relation.ExProp relation.MPClosure.

Section send.
  Context (N : nat) (T : ty).
  Context (Ψ : menv) (W : world) (C : gset chan) (M : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hi : oinv N T Ψ W (LFState (C, M) K Ws) A U).
  Context (i : nat) (o : cend) (Mv : gset cend).
  Context (HoM : o ∉ Mv) (HMi : Mv ⊆ dom (kth K i)) (Hc : ech o ∉ C).

  Local Lemma Hs n : soup_invk N (ktop N) n W (mproj Ψ) T (LFState (C, M) K Ws) A U.
  Proof. apply Hi. Qed.
  Local Lemma Hv : kview C K Ψ.
  Proof. apply Hi. Qed.
  Local Lemma HdA : dom A = dom K.
  Proof. exact (os_domA _ _ _ _ _ _ _ _ _ (Hs ozero)). Qed.
  Local Lemma Hsig p sx : mproj Ψ !! p = Some sx → A !! p = Some sx.
  Proof. apply (sp_sig _ _ _ _ _ _ _ _ (Hs ozero)). Qed.
  Local Lemma HΣC : chans_of (mproj Ψ) ## C.
  Proof. apply Hi. Qed.

  Local Lemma HMK p : p ∈ Mv → ∃ hp, K !! p = Some hp ∧ hp.(h_th) = i.
  Proof. intros Hp. apply elem_of_dom_kth. by apply HMi. Qed.

  Local Lemma HMA p : p ∈ Mv → ∃ sx, A !! p = Some sx.
  Proof.
    intros Hp. destruct (HMK p Hp) as (hp & Hk & _). apply elem_of_dom. rewrite HdA. by eapply elem_of_dom_2.
  Qed.

  Definition sΨv : menv := mres Mv (delete o Ψ).
  Definition sΨr : menv := mrem Mv (delete o Ψ).
  Definition sΘe : senv := filter (λ pe : cend * (sty * point), pe.1 ∈ Mv ∧ ech pe.1 ∈ C) A.
  Definition sΨout : menv := mtick (mres Mv (kenv A K i)).
  Definition sΨe : menv := filter (λ pe : cend * mentry, pe.1 ∉ Mv ∧ edual pe.1 ∈ Mv ∧ ech pe.1 ∈ C) (kfull A K).

  Lemma lk_out p en : sΨout !! p = Some en ↔ p ∈ Mv ∧ ∃ hp sx, K !! p = Some hp ∧ A !! p = Some sx ∧ en = (sx, ctick (hctr hp)).
  Proof.
    unfold sΨout. rewrite lookup_mtick, fmap_Some. split.
    - intros ([sx f] & Hp & ->). apply lookup_mres_Some in Hp as [Hp HpM]. apply lookup_kenv in Hp as [H1 H2].
      apply lookup_kres in H1 as [H1 _]. apply lookup_ctrs in H2 as (hp & Hk & _ & <-). split; [done|]. by exists hp, sx.
    - intros [HpM (hp & sx & Hk & HA & ->)]. exists (sx, hctr hp). split; [|done]. apply lookup_mres_Some. split; [|done].
      destruct (HMK p HpM) as (hp' & Hk' & Ht). rewrite Hk in Hk'. injection Hk' as <-.
      apply lookup_kenv. split; [apply lookup_kres; split; [done|by exists hp]|apply lookup_ctrs; by exists hp].
  Qed.

  Lemma lk_e p en : sΨe !! p = Some en ↔
    p ∉ Mv ∧ edual p ∈ Mv ∧ ech p ∈ C ∧ A !! p = Some en.1 ∧ ∃ hp, K !! p = Some hp ∧ hctr hp = en.2.
  Proof. unfold sΨe. rewrite map_lookup_filter_Some, kfull_lookup. simpl. tauto. Qed.

  Lemma lk_Θe p sx : sΘe !! p = Some sx ↔ A !! p = Some sx ∧ p ∈ Mv ∧ ech p ∈ C.
  Proof. unfold sΘe. by rewrite map_lookup_filter_Some. Qed.

  (** An interface end is held outside C, at the entry of A. *)
  Local Lemma iface p sx fm : Ψ !! p = Some (sx, fm) → ech p ∉ C ∧ A !! p = Some sx ∧ ∃ hp, K !! p = Some hp ∧
    fle hp.(h_ctr) fm.1 ∧ fle hp.(h_cap) fm.2.
  Proof.
    intros Hp. destruct (proj1 (proj1 (Hv p)) (elem_of_dom_2 _ _ _ Hp)) as [HpK HpC]. split; [done|]. split.
    - apply Hsig. rewrite lookup_mproj, Hp. done.
    - apply elem_of_dom in HpK as [hp Hk]. exists hp. split; [done|]. exact (proj2 (Hv p) hp _ Hk Hp).
  Qed.

  Lemma s_split : sΨv ##ₘ sΨr ∧ delete o Ψ = sΨv ∪ sΨr.
  Proof.
    split.
    - apply map_disjoint_spec. intros p x y H1 H2. unfold sΨv, sΨr in *.
      apply lookup_mres_Some in H1 as [_ H1]. apply lookup_mrem_Some in H2 as [_ H2]. done.
    - apply map_eq. intros p. unfold sΨv, sΨr. destruct (delete o Ψ !! p) as [x|] eqn:E.
      + symmetry. destruct (decide (p ∈ Mv)).
        * apply lookup_union_Some_l. by apply lookup_mres_Some.
        * apply lookup_union_Some_raw. right. split; [|by apply lookup_mrem_Some].
          apply eq_None_not_Some. intros [? Hx]. by apply lookup_mres_Some in Hx as [_ ?].
      + symmetry. apply lookup_union_None. split; apply eq_None_not_Some; intros [? Hx];
          [apply lookup_mres_Some in Hx as [Hx _]|apply lookup_mrem_Some in Hx as [Hx _]]; congruence.
  Qed.

  Lemma s_Θe_dom p : p ∈ dom sΘe ↔ p ∈ Mv ∧ ech p ∈ C.
  Proof.
    rewrite elem_of_dom. split.
    - intros [sx Hp]. apply lk_Θe in Hp. tauto.
    - intros [HpM HpC]. destruct (HMA p HpM) as [sx HA]. exists sx. by apply lk_Θe.
  Qed.

  Lemma s_send_split : send_split (mproj Ψ) (sendsig A C Mv) sΘe.
  Proof.
    split_and!.
    - intros p Hp. apply s_Θe_dom in Hp as [_ HpC]. rewrite !dom_mproj.
      split; intros Hx; apply elem_of_dom in Hx as [[sx fm] Hx]; destruct (iface _ _ _ Hx) as [Hn _];
        [done|by rewrite ech_edual in Hn].
    - intros p. rewrite !s_Θe_dom, elem_of_dom. split.
      + intros [sx Hp]. apply lookup_sendsig in Hp as (_ & H1 & H2 & H3). rewrite ech_edual.
        split; [done|]. tauto.
      + intros [[H1 H2] H3]. rewrite ech_edual in H2. assert (p ∉ Mv) as H4 by tauto.
        destruct (HMK _ H1) as (hp & Hk & _).
        assert (p ∈ dom K) as HpK.
        { rewrite <-(edual_edual p). apply (sp_pair _ _ _ _ _ _ _ _ (Hs ozero)); [by eapply elem_of_dom_2|].
          simpl. by rewrite ech_edual. }
        rewrite <-HdA in HpK. apply elem_of_dom in HpK as [sx HA]. exists sx. by apply lookup_sendsig.
    - intros p S y Hp. apply lk_Θe in Hp as (HA & HpM & HpC).
      assert (edual p ∈ dom K) as HpK.
      { apply (sp_pair _ _ _ _ _ _ _ _ (Hs ozero)); [|done]. destruct (HMK _ HpM) as (hp & Hk & _). by eapply elem_of_dom_2. }
      rewrite <-HdA in HpK. apply elem_of_dom in HpK as [[S' y'] HA'].
      destruct (sp_sdual _ _ _ _ _ _ _ _ (Hs ozero) p S y S' y' HA HA' HpC) as [-> Hsq].
      exists S'. split; [|exact Hsq]. destruct (decide (edual p ∈ Mv)) as [HdM|HdM].
      + apply lookup_union_Some_raw. right. split.
        * apply eq_None_not_Some. intros [? Hx]. apply lookup_sendsig in Hx as (_ & Hx & _). done.
        * apply lk_Θe. split_and!; [done|done|by rewrite ech_edual].
      + apply lookup_union_Some_l. apply lookup_sendsig. rewrite edual_edual, ech_edual. done.
  Qed.

  Lemma s_proj_out : mproj sΨout = mproj sΨv ∪ sΘe.
  Proof.
    apply map_eq. intros p. rewrite lookup_mproj. destruct (sΨout !! p) as [en|] eqn:E.
    - apply lk_out in E as [HpM (hp & sx & Hk & HA & ->)]. simpl. symmetry.
      destruct (decide (ech p ∈ C)) as [HpC|HpC].
      + apply lookup_union_Some_raw. right. split; [|by apply lk_Θe].
        rewrite lookup_mproj. unfold sΨv. apply fmap_None. apply eq_None_not_Some. intros [[sx' fm] Hx].
        apply lookup_mres_Some in Hx as [Hx _]. apply lookup_delete_Some in Hx as [_ Hx].
        destruct (iface _ _ _ Hx) as [Hn _]. done.
      + apply lookup_union_Some_l. assert (p ∈ dom Ψ) as Hp by (apply Hv; split; [by eapply elem_of_dom_2|done]).
        apply elem_of_dom in Hp as [[sx' fm] Hp]. destruct (iface _ _ _ Hp) as (_ & HA' & _). rewrite HA in HA'.
        injection HA' as <-.
        assert (sΨv !! p = Some (sx, fm)) as Hv'.
        { unfold sΨv. apply lookup_mres_Some. split; [|done]. rewrite lookup_delete_ne; [done|]. intros ->. done. }
        rewrite lookup_mproj, Hv'. done.
    - simpl. symmetry. apply lookup_union_None. split.
      + rewrite lookup_mproj. apply fmap_None. apply eq_None_not_Some. intros [[sx fm] Hx]. unfold sΨv in Hx.
        apply lookup_mres_Some in Hx as [Hx HpM]. apply lookup_delete_Some in Hx as [_ Hx].
        destruct (iface _ _ _ Hx) as (_ & HA & hp & Hk & _).
        assert (sΨout !! p = Some (sx, ctick (hctr hp))) as Hy by (apply lk_out; split; [done|by exists hp, sx]).
        congruence.
      + apply eq_None_not_Some. intros [sx Hx]. apply lk_Θe in Hx as (HA & HpM & _).
        destruct (HMK p HpM) as (hp & Hk & _).
        assert (sΨout !! p = Some (sx, ctick (hctr hp))) as Hy by (apply lk_out; split; [done|by exists hp, sx]).
        congruence.
  Qed.

  Lemma s_proj_e : mproj sΨe = sendsig A C Mv.
  Proof.
    apply map_eq. intros p. rewrite lookup_mproj. destruct (sΨe !! p) as [en|] eqn:E.
    - apply lk_e in E as (H1 & H2 & H3 & HA & _). simpl. symmetry. apply lookup_sendsig. done.
    - simpl. symmetry. apply eq_None_not_Some. intros [sx Hx]. apply lookup_sendsig in Hx as (HA & H1 & H2 & H3).
      assert (p ∈ dom K) as HpK by (rewrite <-HdA; by eapply elem_of_dom_2). apply elem_of_dom in HpK as [hp Hk].
      assert (sΨe !! p = Some (sx, hctr hp)) as Hy by (apply lk_e; split_and!; [done|done|done|done|by exists hp]).
      congruence.
  Qed.

  Lemma s_mhop : fspare (mpen (kenv A K i)) (mctr (kenv A K i)) Mv → mhop sΨv sΨout.
  Proof.
    intros Hsp. split.
    - intros p f Hp Hf Hid. rewrite lookup_mctr in Hf. apply fmap_Some in Hf as ([sx fm] & Hx & ->).
      unfold sΨv in Hx. apply lookup_mres_Some in Hx as [Hx HpM]. apply lookup_delete_Some in Hx as [_ Hx].
      destruct (iface _ _ _ Hx) as (_ & HA & hp & Hk & L1 & _).
      destruct (HMK p HpM) as (hp' & Hk' & Ht). rewrite Hk in Hk'. injection Hk' as <-.
      assert (kenv A K i !! p = Some (sx, hctr hp)) as Hke.
      { apply lookup_kenv. split; [apply lookup_kres; split; [done|by exists hp]|apply lookup_ctrs; by exists hp]. }
      assert (¬ idle_at (mpen (kenv A K i)) p) as Hid'.
      { intros (S' & HS & Hidle). apply Hid. exists S'. split; [|done].
        assert (sΨv !! p = Some (sx, fm)) as Hv'.
        { unfold sΨv. apply lookup_mres_Some. split; [|done]. rewrite lookup_delete_ne; [done|]. intros ->. done. }
        rewrite lookup_mpen, Hv'. rewrite lookup_mpen, Hke in HS. done. }
      pose proof (Hsp p (hctr hp) HpM ltac:(by rewrite lookup_mctr, Hke) Hid') as H1.
      exact (fle_trans _ _ _ H1 L1).
    - intros p en en' H1 H2. unfold sΨv in H1. apply lookup_mres_Some in H1 as [H1 HpM].
      apply lookup_delete_Some in H1 as [_ H1]. destruct en as [sx fm].
      destruct (iface _ _ _ H1) as (_ & HA & hp & Hk & L1 & L2).
      apply lk_out in H2 as [_ (hp' & sx' & Hk' & HA' & ->)]. rewrite Hk in Hk'. injection Hk' as <-. simpl.
      split; [by apply fle_ftick|done].
  Qed.

  (** F2's spare unit: a moved end that is not idle has real counter at
      least 1 (F-Tick's [fspare] on the hand-over). *)
  Lemma s_spare : fspare (mpen (kenv A K i)) (mctr (kenv A K i)) Mv →
    ∀ p en, sΨout !! p = Some en → ∃ hp, K !! p = Some hp ∧ (idle en.1.1 ∨ fle (Some 1) hp.(h_ctr)).
  Proof.
    intros Hsp p en Hp. apply lk_out in Hp as [HpM (hp & sx & Hk & HA & ->)]. exists hp. split; [done|].
    destruct (HMK p HpM) as (hp' & Hk' & Ht). rewrite Hk in Hk'. injection Hk' as <-.
    assert (kenv A K i !! p = Some (sx, hctr hp)) as Hke.
    { apply lookup_kenv. split; [apply lookup_kres; split; [done|by exists hp]|apply lookup_ctrs; by exists hp]. }
    assert (Hd : idle sx.1 ∨ ¬ idle sx.1) by (unfold idle; destruct (unfoldS sx.1); (by left) || (right; discriminate)).
    destruct Hd as [Hid|Hid]; [by left|right].
    apply (Hsp p (hctr hp) HpM ltac:(by rewrite lookup_mctr, Hke)).
    intros (S' & HS & Hidle). rewrite lookup_mpen, Hke in HS. injection HS as <-. done.
  Qed.

  Lemma s_mext : mext (Some N) sΘe sΨout sΨe.
  Proof.
    intros p en en' Hp H1 H2. apply s_Θe_dom in Hp as [HpM HpC].
    apply lk_out in H1 as [_ (hp & sx & Hk & HA & ->)].
    assert (edual p ∈ dom K) as HdK by (apply (sp_pair _ _ _ _ _ _ _ _ (Hs ozero)); [by eapply elem_of_dom_2|done]).
    apply elem_of_dom in HdK as [hd Hkd].
    assert (edual p ∈ dom A) as HdA' by (rewrite HdA; by eapply elem_of_dom_2). apply elem_of_dom in HdA' as [[S' y'] HAd].
    destruct sx as [S y].
    assert (mpair (Some N) ((S, y), hctr hp) ((S', y'), hctr hd)) as Hpr.
    { split; simpl.
      - exact (sp_tsum _ _ _ _ _ _ _ _ (Hs ozero) p hp hd Hk Hkd HpC).
      - exact (sp_pdual _ _ _ _ _ _ _ _ (Hs ozero) p S y S' y' HA HAd HpC). }
    apply mpair_tick_l. apply lookup_union_Some_raw in H2 as [H2|[_ H2]].
    - apply lk_e in H2 as (_ & _ & _ & HA2 & hd' & Hkd' & Hc2). rewrite Hkd in Hkd'. injection Hkd' as <-.
      rewrite HAd in HA2. injection HA2 as HA2. destruct en' as [sx' fm']. simpl in *. subst. exact Hpr.
    - apply lk_out in H2 as [_ (hd' & sx' & Hkd' & HA2 & ->)]. rewrite Hkd in Hkd'. injection Hkd' as <-.
      rewrite HAd in HA2. injection HA2 as <-. apply mpair_tick_r. exact Hpr.
  Qed.

  Lemma s_mwf_out : mwf sΨout.
  Proof.
    intros p en Hp. apply lk_out in Hp as [_ (hp & sx & Hk & _ & ->)]. simpl.
    eapply fle_trans; [apply fle_ftick_le|exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs ozero) p hp Hk))].
  Qed.

  Lemma s_mwf_e : mwf sΨe.
  Proof.
    intros p en Hp. apply lk_e in Hp as (_ & _ & _ & _ & hp & Hk & <-). simpl.
    exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs ozero) p hp Hk)).
  Qed.
End send.

Section send_ostat.
  Context (N : nat) (T : ty).
  Context (Ψ : menv) (W : world) (C : gset chan) (M : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hi : oinv N T Ψ W (LFState (C, M) K Ws) A U).
  Context (i : nat) (o : cend) (Mv : gset cend).
  Context (HoM : o ∉ Mv) (HMi : Mv ⊆ dom (kth K i)) (Hc : ech o ∉ C).
  Context (sx : sty * point) (fm : fuel * fuel) (HΨo : Ψ !! o = Some (sx, fm)) (h : hold) (HKo : K !! o = Some h).

  Local Lemma Hs' n : soup_invk N (ktop N) n W (mproj Ψ) T (LFState (C, M) K Ws) A U.
  Proof. apply Hi. Qed.
  Local Lemma HdA' : dom A = dom K.
  Proof. exact (os_domA _ _ _ _ _ _ _ _ _ (Hs' ozero)). Qed.
  Local Lemma Hv' : kview C K Ψ.
  Proof. apply Hi. Qed.

  Local Abbreviation Ψr := (sΨr Ψ o Mv).
  Local Abbreviation Ψe := (sΨe C K A Mv).

  Lemma s_ostat S y y' M' W' :
    ostat (<[o := ((S, y), (fm.2, fm.2))]> (Ψr ∪ Ψe))
      (LFState (C ∖ set_map ech Mv, M') (kact o i y' (ktick i i ∅ (mrem Mv K))) W').
  Proof.
    destruct Hi as (_ & _ & Hv & Hw & Hf & HΣC & Hh). simpl in Hv, HΣC, Hh.
    assert (Hr : ∀ p en, Ψr !! p = Some en ↔ Ψ !! p = Some en ∧ p ≠ o ∧ p ∉ Mv).
    { intros p en. unfold sΨr. rewrite lookup_mrem_Some, lookup_delete_Some. naive_solver. }
    assert (Hre : ∀ p en, (Ψr ∪ Ψe) !! p = Some en ↔ (Ψ !! p = Some en ∧ p ≠ o ∧ p ∉ Mv) ∨
      (Ψ !! p = None ∧ p ∉ Mv ∧ edual p ∈ Mv ∧ ech p ∈ C ∧ A !! p = Some en.1 ∧ ∃ hp, K !! p = Some hp ∧ hctr hp = en.2)).
    { intros p en. rewrite lookup_union_Some_raw, Hr, (lk_e C K A Mv). split.
      - intros [H|[Hn H]]; [by left|right]. split; [|done].
        apply eq_None_not_Some. intros [en0 Hx]. destruct (proj1 (proj1 (Hv p)) (elem_of_dom_2 _ _ _ Hx)) as [_ Hx'].
        destruct H as (_ & _ & H & _). done.
      - intros [H|[Hn H]]; [by left|right]. split; [|done]. apply eq_None_not_Some. intros [en0 Hx].
        apply Hr in Hx as (Hx & _). congruence. }
    assert (HK' : ∀ p h', p ≠ o → kact o i y' (ktick i i ∅ (mrem Mv K)) !! p = Some h' →
      p ∉ Mv ∧ ∃ hp, K !! p = Some hp ∧ fle h'.(h_ctr) hp.(h_ctr) ∧ h'.(h_cap) = hp.(h_cap)).
    { intros p h' Hpo Hp. unfold kact in Hp. rewrite lookup_insert_ne in Hp by done.
      unfold ktick in Hp. rewrite lookup_kmod in Hp. apply fmap_Some in Hp as (hp & Hp & ->).
      apply lookup_mrem_Some in Hp as [Hp HpM]. split; [done|]. exists hp. split; [done|].
      case_decide; simpl; [split; [apply fle_ftick_le|done]|split; [apply fle_refl|done]]. }
    assert (HdK' : ∀ p, p ∈ dom (kact o i y' (ktick i i ∅ (mrem Mv K))) ↔ p = o ∨ (p ∈ dom K ∧ p ∉ Mv)).
    { intros p. unfold kact, ktick. rewrite dom_insert_L, dom_kmod, dom_mrem, elem_of_union, elem_of_singleton,
        elem_of_difference. done. }
    assert (HoK : o ∈ dom K) by (by eapply elem_of_dom_2).
    split_and!.
    - intros p. cbn [s_q s_K fst]. split.
      + rewrite HdK', dom_insert_L, elem_of_union, elem_of_singleton, elem_of_dom. split.
        * intros [->|[en Hp]]; [split; [by left|]|].
          { intros Hx. apply elem_of_difference in Hx as [Hx _]. done. }
          apply Hre in Hp as [(Hp & Hpo & HpM)|(Hn & HpM & HdM & HpC & HA & hp & Hk & _)].
          -- destruct (proj1 (proj1 (Hv p)) (elem_of_dom_2 _ _ _ Hp)) as [HpK HpC]. split; [by right|].
             intros Hx. apply elem_of_difference in Hx as [Hx _]. done.
          -- split; [right; split; [by eapply elem_of_dom_2|done]|].
             intros Hx. apply elem_of_difference in Hx as [_ Hx]. apply Hx. apply elem_of_map. exists (edual p).
             by rewrite ech_edual.
        * intros [[->|[HpK HpM]] HpC]; [by left|]. destruct (decide (p = o)) as [->|Hpo]; [by left|right].
          destruct (decide (ech p ∈ C)) as [Hin|Hin].
          -- assert (ech p ∈ (set_map ech Mv : gset chan)) as Hx.
             { apply dec_stable. intros Hx. apply HpC. by apply elem_of_difference. }
             apply elem_of_map in Hx as (q & Eq & HqM).
             destruct (ech_inj_dual' _ _ Eq) as [Eqq|Eqq]; [subst q; done|].
             assert (q = edual p) as -> by (rewrite Eqq, edual_edual; done).
             apply elem_of_dom in HpK as [hp Hk]. assert (p ∈ dom A) as HpA by (rewrite HdA'; by eapply elem_of_dom_2).
             apply elem_of_dom in HpA as [sp HA].
             exists (sp, hctr hp). apply Hre. right. split_and!; [|done|done|done|done|by exists hp].
             apply eq_None_not_Some. intros [en0 Hx]. destruct (proj1 (proj1 (Hv p)) (elem_of_dom_2 _ _ _ Hx)) as [_ Hx'].
             done.
          -- assert (p ∈ dom Ψ) as HpΨ by (apply Hv; done). apply elem_of_dom in HpΨ as [en Hp].
             exists en. apply Hre. left. done.
      + intros h' en Hh' He. destruct (decide (p = o)) as [->|Hpo].
        * rewrite lookup_insert_eq in He. injection He as <-. unfold kact in Hh'. rewrite lookup_insert_eq in Hh'.
          injection Hh' as <-. simpl. rewrite kcap_ktick.
          assert (mrem Mv K !! o = Some h) as Hm by (by apply lookup_mrem_Some).
          rewrite (kcap_lookup _ _ _ Hm). destruct (proj2 (Hv o) h _ HKo HΨo) as [_ L2]. split; done.
        * rewrite lookup_insert_ne in He by done. destruct (HK' p h' Hpo Hh') as (HpM & hp & Hk & L1 & L2).
          apply Hre in He as [(Hp & _ & _)|(_ & _ & _ & _ & _ & hp' & Hk' & E)].
          -- destruct (proj2 (Hv p) hp en Hk Hp) as [L3 L4]. rewrite L2. split; [by eapply fle_trans|done].
          -- rewrite Hk in Hk'. injection Hk' as <-. rewrite <-E. simpl. rewrite L2. split; [done|apply fle_refl].
    - apply mwf_insert'; [|apply fle_refl]. intros p en Hp. apply Hre in Hp as [(Hp & _)|(_ & _ & _ & _ & _ & hp & Hk & <-)].
      + exact (Hw p en Hp).
      + exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs' ozero) p hp Hk)).
    - assert (Hd : ∀ p, p ∈ dom (mproj (<[o := ((S, y), (fm.2, fm.2))]> (Ψr ∪ Ψe))) →
        (p ∈ dom Ψ ∧ p ∉ Mv) ∨ (p ∉ dom Ψ ∧ p ∉ Mv ∧ edual p ∈ Mv ∧ ech p ∈ C)).
      { intros p. rewrite dom_mproj, dom_insert_L, elem_of_union, elem_of_singleton. intros [->|Hp].
        - left. split; [by eapply elem_of_dom_2|done].
        - apply elem_of_dom in Hp as [en Hp]. apply Hre in Hp as [(Hp & _ & HpM)|(Hn & HpM & HdM & HpC & _)].
          + left. split; [by eapply elem_of_dom_2|done].
          + right. split_and!; [by apply not_elem_of_dom|done|done|done]. }
      intros p Hp Hp'. apply Hd in Hp, Hp'.
      destruct Hp as [[HpΨ HpM]|(HpΨ & HpM & HdM & HpC)]; destruct Hp' as [[HdΨ HdM']|(HdΨ & HdM' & HddM & HdC)].
      + apply (Hf p); by rewrite dom_mproj.
      + rewrite ech_edual in HdC. destruct (proj1 (proj1 (Hv p)) HpΨ). done.
      + done.
      + done.
    - apply elem_of_disjoint. intros c Hc1 Hc2. cbn [s_q fst] in Hc2. unfold chans_of in Hc1. apply elem_of_map in Hc1 as (p & -> & Hp). apply elem_of_difference in Hc2 as [HpC Hn].
      rewrite dom_mproj, dom_insert_L, elem_of_union, elem_of_singleton in Hp. destruct Hp as [->|Hp]; [done|].
      apply elem_of_dom in Hp as [en Hp]. apply Hre in Hp as [(Hp & _)|(_ & _ & HdM & _)].
      + destruct (proj1 (proj1 (Hv p)) (elem_of_dom_2 _ _ _ Hp)). done.
      + apply Hn. apply elem_of_map. exists (edual p). by rewrite ech_edual.
    - intros c Hcc. cbn [s_q s_K fst] in *. apply elem_of_difference in Hcc as [Hcc Hn].
      apply HdK'. right. split; [by apply Hh|]. intros HM. apply Hn. apply elem_of_map. by exists (EPos c).
  Qed.
End send_ostat.

Lemma ins_mrem_delete {Y : Type} (Σ X : gmap cend Y) (Mv : gset cend) o v :
  <[o := v]> (mrem Mv (delete o Σ) ∪ X) = <[o := v]> (mrem Mv Σ ∪ X).
Proof.
  apply map_eq. intros p. destruct (decide (p = o)) as [->|Hpo]; [by rewrite !lookup_insert_eq|].
  rewrite !lookup_insert_ne by done. rewrite !lookup_union. f_equal.
  apply option_eq. intros v'. rewrite !lookup_mrem_Some, lookup_delete_ne by done. done.
Qed.

(** ** The send *)

(** The payload environment is the policy's choice: the real counters of
    the moved ends ticked, which gives F2. *)
Theorem osnd_all N T Ψ W a A U i o w q' :
  oinv N T Ψ W a A U → istep (s_q a) (EvOffer i (SSend o w)) q' →
  ∃ Ψ' K' X', ooffer_x live (Some N) (s_q a).1 (SSend o w) Ψ W Ψ' W ∅ X' ∧ osuccK a (Some (EvOffer i (SSend o w))) K' ∧
    (∃ A' U', oinv N T Ψ' W (LFState q' K' W) A' U') ∧
    (∀ e en, X' !! e = Some en → ∃ h, s_K a !! e = Some h ∧ fle en.2.1 (ftick h.(h_ctr)) ∧
       (idle en.1.1 ∨ fle (Some 1) h.(h_ctr))) ∧
    ∀ e en, ech e ∈ (s_q a).1 → Ψ' !! e = Some en → ∃ h, s_K a !! e = Some h ∧ fle en.2.1 h.(h_ctr).
Proof.
  destruct a as [[C M] K Ws]. simpl. intros Hi Hstep.
  destruct (istep_offer_inv _ _ _ _ Hstep) as (e & e' & He & Ht & Hsub & ->). simpl in *.
  assert (ech o ∉ C) as Hc by (simpl in Hsub; set_solver).
  pose proof (proj1 Hi) as Hs.
  destruct (ooffer_send N (ktop N) (ktop_top N) (mproj Ψ) (osucc ozero) ozero (olt_succ ozero) W T C M K Ws A U (Hs _)
    i e e' o w He Ht Hc) as (S0 & x & m & U0 & S & h & HA & Hun & HKo & Hth & HoM & HMi & Hsp & _ & _).
  set (Mv := fends w) in *.
  assert (o ∈ dom Ψ) as HoΨ.
  { destruct Hi as (_ & _ & Hv & _). apply (Hv o). split; [by eapply elem_of_dom_2|done]. }
  apply elem_of_dom in HoΨ as [[sx fm] HΨo].
  assert (sx = (S0, x)) as ->.
  { pose proof (sp_sig _ _ _ _ _ _ _ _ (Hs ozero) o sx ltac:(by rewrite lookup_mproj, HΨo)) as H. rewrite HA in H. by injection H. }
  assert (kpt K o = x) as Hx by exact (os_kpt _ _ _ _ _ _ _ _ _ (Hs ozero) o S0 x HA).
  set (Ψ' := <[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> (sΨr Ψ o Mv ∪ sΨe C K A Mv)).
  assert (HV : ∀ j, Vm live (Some (Some N)) j W (sΨout K A i Mv) (payload_at m U0 x) w).
  { intros j. destruct (ooffer_send N (ktop N) (ktop_top N) (mproj Ψ) (osucc j) j (olt_succ j) W T C M K Ws A U (Hs _)
      i e e' o w He Ht Hc) as (S0' & x' & m' & U0' & S' & h' & HA' & Hun' & _ & _ & _ & _ & _ & HV & _).
    rewrite HA in HA'. injection HA' as <- <-. rewrite Hun in Hun'. injection Hun' as <- <- <-. exact HV. }
  exists Ψ', (koffer i (SSend o w) ∅ K), (sΨout K A i Mv). split; [|split; [|split; [|split]]].
  - destruct (s_split Ψ o Mv) as [Hd1 Hd2].
    split; [done|split; [done|]].
    exists S0, x, fm, m, U0, S, (sΨv Ψ o Mv), (sΨr Ψ o Mv), (sΘe C A Mv), (sendsig A C Mv), (sΨe C K A Mv).
    refine (conj HΨo (conj Hun (conj Hd1 (conj Hd2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj HV eq_refl)))))))))).
    + intros o'. apply (s_Θe_dom N T Ψ W C M K Ws A U Hi i Mv HMi).
    + exact (s_send_split N T Ψ W C M K Ws A U Hi i Mv HMi).
    + exact (s_proj_out N T Ψ W C M K Ws A U Hi i o Mv HoM HMi Hc).
    + exact (s_proj_e N T Ψ W C M K Ws A U Hi Mv).
    + cbn [cnt]. split_and!.
      * exact (s_mhop N T Ψ W C M K Ws A U Hi i o Mv HoM HMi Hc Hsp).
      * exact (s_mext N T Ψ W C M K Ws A U Hi i Mv HMi).
      * exact (s_mwf_out N T Ψ W C M K Ws A U Hi i Mv HMi).
      * exact (s_mwf_e N T Ψ W C M K Ws A U Hi Mv).
  - right. by exists i, (SSend o w), ∅.
  - exists (<[o := (S, pt_shift 1 x)]> (mrem Mv A)), U. split_and!.
    + intros n. destruct (ooffer_send N (ktop N) (ktop_top N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs _)
        i e e' o w He Ht Hc) as (S0' & x' & m' & U0' & S' & h' & HA' & Hun' & _ & _ & _ & _ & _ & _ & Hs').
      rewrite HA in HA'. injection HA' as <- <-. rewrite Hun in Hun'. injection Hun' as <- <- <-.
      simpl. rewrite Hx. unfold Ψ'. rewrite mproj_insert, mproj_union. unfold sΨr. rewrite mproj_mrem, mproj_delete.
      rewrite (s_proj_e N T Ψ W C M K Ws A U Hi Mv). simpl. rewrite ins_mrem_delete.
      eapply soup_invk_setW. exact Hs'.
    + eapply uok_upd; [by eexists|exact (proj1 (proj2 Hi))].
    + simpl. rewrite Hx. exact (s_ostat N T Ψ W C M K Ws A U Hi i o Mv HoM Hc _ fm HΨo h HKo S _ _ _ W).
  - intros e0 en He0.
    destruct (s_spare K A i Mv HMi Hsp e0 en He0) as (hp0 & Hk0 & Hsp0).
    apply (lk_out K A i Mv HMi) in He0 as [_ (hp & sx & Hk & _ & ->)]. rewrite Hk in Hk0. injection Hk0 as <-.
    exists hp. split; [done|]. split; [simpl; apply fle_refl|exact Hsp0].
  - intros e0 en Hc0 He0. simpl in Hc0. unfold Ψ' in He0. rewrite lookup_insert_ne in He0 by (intros ->; done).
    apply lookup_union_Some_raw in He0 as [He0|[_ He0]].
    + unfold sΨr in He0. apply lookup_mrem_Some in He0 as [He0 _]. apply lookup_delete_Some in He0 as [_ He0].
      destruct Hi as (_ & _ & Hv & _). simpl in Hv. destruct (proj1 (proj1 (Hv e0)) (elem_of_dom_2 _ _ _ He0)). done.
    + apply (lk_e C K A Mv) in He0 as (_ & _ & _ & _ & hp & Hk & Ec). exists hp. split; [done|]. rewrite <-Ec. apply fle_refl.
Qed.
