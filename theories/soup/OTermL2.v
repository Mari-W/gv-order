(** * (L2) along the open runs of P-Term (P_LF v2, stage 3, item 4)

    A neglected non-idle interface end o keeps its entry in the
    interface ([psi_const]). Its holder steps finitely often: every
    action of the holder on another end ticks o, which F-Tick keeps
    at 1 or more because o is not idle, and every other step of the
    holder is free and lowers its administrative measure ([n_fuel],
    [final_holder]). The final holder h never takes part again. Its
    redex is a link (a starved link, [admin_never]) or an action on an
    end below o‾ (readiness). From there the chain of waits descends in
    the ranked trace world ([desc]): a thread that waits on an interface
    end infinitely often is starved, one that waits on internal ends only
    from some point on has a holder of the dual end that stops too, by
    the measure of the closed criterion ([o_core_gen]), and that holder
    waits on an end of lower rank, or on a link. *)

From stdpp Require Import relations.
From GV Require Export soup.OTermL1.
From GV Require Import lockfree.Criterion.

Lemma istep_link_lbl q u α o1 o2 q' : istep q (EvSolo u α (PickLink o1 o2)) q' → α = LSess (SLink ({[o1]} ∪ {[o2]})).
Proof. destruct q as [C M]. intros H. inversion H; subst. done. Qed.

Section oterm2.
  #[local] Set Default Proof Using "All".
  Context (EM : FairRun.excluded_middle).
  Context (N : nat) (T : ty) (R : world) (HRk : wranked R) (Ψ0 : menv) (p : proc) (ρ : orun).
  Context (Hρ : orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p ρ) (Hfair : ofair ρ).
  Context (sk : nat → lfstate) (Hq : ∀ k, s_q (sk k) = or_q ρ k).
  Context (Hinv : ∀ k, ∃ A U, oinv N T (or_Ψ ρ k) (or_W ρ k) (sk k) A U).
  Context (Hsucc : ∀ k, osuccK (sk k) (OpenRun.or_l ρ k) (s_K (sk (S k)))).

  Local Abbreviation r := (or_q ρ).
  Local Abbreviation l := (OpenRun.or_l ρ).
  Local Abbreviation Ψ := (or_Ψ ρ).
  Local Abbreviation Wk := (or_W ρ).
  Local Abbreviation Kk k := (s_K (sk k)).

  Local Notation sk_soup' := (sk_soup EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation sk_stat' := (sk_stat EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation sk_W' := (sk_W EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation ostep_cases' := (ostep_cases EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation held_int' := (held_int EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation held_at' := (held_at EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation int_end' := (int_end EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation o_other' := (o_other EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation never_term' := (never_term EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_adm' := (c_adm EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_has' := (c_has EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_hact' := (c_hact EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_acc' := (c_acc EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_free' := (c_free EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation offer_term' := (offer_term EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation sk_offer_ends' := (sk_offer_ends EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation tau_ev_ends' := (tau_ev_ends EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_stab' := (c_stab EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_pers' := (c_pers EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation c_fuel' := (c_fuel EM N T R HRk Ψ0 p ρ Hρ Hfair sk Hq Hinv Hsucc).
  Local Notation I' := (I ρ).
  Local Notation wt' := (wt ρ sk).
  Local Notation fu' := (fu ρ sk).
  Local Notation we' := (we ρ sk).

  (** ** A neglected end keeps its entry *)

  Lemma psi_keep k o : o ∈ dom (Ψ k) → o ∈ dom (Ψ (S k)) → ¬ lacts (l k) o → Ψ (S k) !! o = Ψ k !! o.
  Proof.
    intros Hd Hd' Hla. apply elem_of_dom in Hd as [en Hen]. rewrite Hen.
    destruct (ostep_cases' k) as [(ev & tc & Hl & Hst & Hct & HK)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr' & Hoo & HK)|(Hl & Hr' & HΨ & HK)]].
    - destruct Hct as [[Hm1 Hm2] _]. destruct (EM (∃ o2, mlinked (r k).1 (Ψ k) ev o2)) as [[o2 Ho2]|Hn].
      + destruct (Hm1 o2 Ho2) as (en1 & en' & _ & _ & ->). rewrite lookup_insert_ne; [done|].
        intros <-. apply Hla. rewrite Hl. destruct Ho2 as (i & c & -> & _). simpl. set_solver.
      + rewrite Hm2; [done|]. intros o2 H. apply Hn. eauto.
    - rewrite Hl in Hla. simpl in Hla.
      destruct σ as [o' w|o' w|o'|o' b|o' b|os]; simpl in Hoo.
      + destruct Hoo as (_ & _ & S0 & x & fm & m & U & S9 & Ψv & Ψr & Θe & Σe & Ψout & Ψe & Ho' & _ & Hdisj & Hdel & _ & _ & Hout & _ & _ & HV & ->).
        assert (o ≠ o') as Hne by (intros ->; apply Hla; left; simpl; set_solver).
        assert (o ∉ fends w) as Hnw by (intros Hx; apply Hla; right; eauto).
        assert (dom Ψout = fends w) as HdO by exact (Vm_exact _ _ _ _ _ _ _ (HV ozero)).
        assert (Ψv !! o = None) as Hv.
        { apply not_elem_of_dom. intros Hx. apply Hnw. rewrite <-HdO, <-(dom_mproj Ψout), Hout, dom_union_L, dom_mproj.
          set_solver. }
        assert (Ψr !! o = Some en) as Hr.
        { rewrite <-Hen, <-(lookup_delete_ne (Ψ k) o' o) by done. rewrite Hdel. by rewrite lookup_union_r. }
        rewrite lookup_insert_ne by done. by apply lookup_union_Some_l.
      + destruct Hoo as (_ & S0 & x & fm & m & U & S9 & Ψi & Ho' & _ & _ & _ & _ & _ & HΨ' & HKc).
        assert (o ≠ o') as Hne by (intros ->; apply Hla; left; simpl; set_solver).
        rewrite HΨ'. unfold mrecv_env. destruct (decide (edual o ∈ dom Ψi)) as [Hin|Hnin].
        * exfalso. destruct (sk_stat' (S k)) as (Hv & _). rewrite Hq in Hv.
          apply (proj1 (Hv o)) in Hd' as [_ Hc]. apply Hc. rewrite Hr'. simpl. apply elem_of_union. right.
          rewrite HKc. unfold recv_back. apply elem_of_map. exists (edual o). split; [by rewrite ech_edual|].
          apply elem_of_filter. split; [|by rewrite dom_mproj].
          left. rewrite edual_edual, dom_mproj, dom_insert_L. apply elem_of_dom_2 in Hen. set_solver.
        * apply lookup_union_Some_l. apply map_lookup_filter_Some. split; [|done].
          by rewrite lookup_insert_ne by done.
      + destruct Hoo as (_ & _ & S0 & x & fm & Ho' & _ & ->).
        assert (o ≠ o') as Hne by (intros ->; apply Hla; simpl; set_solver).
        by rewrite lookup_delete_ne by done.
      + destruct Hoo as (_ & _ & S0 & x & fm & S1 & S2 & Ho' & _ & ->).
        assert (o ≠ o') as Hne by (intros ->; apply Hla; simpl; set_solver).
        by rewrite lookup_insert_ne by done.
      + destruct Hoo as (_ & _ & S0 & x & fm & S1 & S2 & Ho' & _ & ->).
        assert (o ≠ o') as Hne by (intros ->; apply Hla; simpl; set_solver).
        by rewrite lookup_insert_ne by done.
      + destruct Hoo as (_ & _ & o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & _ & _ & _ & ->).
        assert (o ≠ o1) as H1 by (intros ->; apply Hla; simpl; set_solver).
        assert (o ≠ o2) as H2 by (intros ->; apply Hla; simpl; set_solver).
        by rewrite !lookup_delete_ne by done.
    - by rewrite HΨ.
  Qed.

  Lemma psi_const k0 o en : Ψ k0 !! o = Some en → neglect ρ o k0 → ∀ j, k0 ≤ j → Ψ j !! o = Some en.
  Proof.
    intros Hen Hneg j Hj. induction Hj as [|j Hj IH]; [done|].
    rewrite psi_keep; [done|by apply elem_of_dom_2 in IH|apply Hneg; lia|apply Hneg; lia].
  Qed.

  (** ** Facts of one position *)

  Lemma o_held j o : o ∈ dom (Ψ j) → ∃ h, owns (Kk j) o h.
  Proof.
    intros Ho. destruct (sk_stat' j) as (Hv & _). apply (proj1 (Hv o)) in Ho as [Ho _].
    apply elem_of_dom in Ho as [h Kh]. by exists h.(h_th), h.
  Qed.

  Lemma psi_ext j o : o ∈ dom (Ψ j) → ech o ∉ (r j).1.
  Proof. intros Ho. destruct (sk_stat' j) as (Hv & _). rewrite Hq in Hv. by apply (proj1 (Hv o)) in Ho as [_ Hc]. Qed.

  (** The point of an interface end is its point in the ownership. *)
  Lemma psi_kpt j o S x fm : Ψ j !! o = Some ((S, x), fm) → kpt (Kk j) o = x.
  Proof.
    intros H. destruct (sk_soup' j) as (A & U & Hs).
    apply (os_kpt _ _ _ _ _ _ _ _ _ Hs o S). apply (sp_sig _ _ _ _ _ _ _ _ Hs). by rewrite lookup_mproj, H.
  Qed.

  Lemma npend_waits_rend q t o : npend q t → waits q t o → rend q t = Some o.
  Proof.
    intros Hp (e & σ & e' & He & Hst & Ho). destruct (npend_end' _ _ Hp) as (e0 & a1 & o1 & He0 & Ha & Ho1 & Hr).
    rewrite He in He0. injection He0 as <-. destruct (act_step _ _ _ Hst) as (a' & Ha' & Hoff).
    rewrite Ha in Ha'. injection Ha' as <-. destruct (aend_offers _ _ _ Ho1 Hoff) as (σ' & [= <-] & Hs).
    rewrite Hs in Ho. apply elem_of_singleton in Ho as ->. done.
  Qed.

  Lemma npend_never j t : npend (r j) t → (∀ j', j ≤ j' → t ∉ lparts (l j')) →
    ∀ j', j ≤ j' → npend (r j') t ∧ we' j' t = we' j t.
  Proof.
    intros Hp Hn j' Hj'. induction Hj' as [|j' Hj' [IH1 IH2]]; [done|].
    split.
    - destruct IH1 as [Hp1 Hna]. split; [apply (orun_pend N _ R Ψ0 p ρ Hρ); [apply Hn; lia|done]|].
      intros (e' & a' & He' & Ha' & Had). apply Hna. destruct Hp1 as (e & a & He & Ha & _).
      destruct (o_other' j' t e (Hn j' ltac:(lia)) He) as [g Hg]. rewrite Hg in He'.
      injection He' as <-. rewrite act_emap, Ha in Ha'. injection Ha' as <-.
      exists e, a. split_and!; [done|done|]. by apply (amap_admin g).
    - rewrite c_stab'; [done|done|apply Hn; lia].
  Qed.

  (** A thread that never takes part again and does not settle on
      internal ends is starved. *)
  Lemma starve_from j t : pend (r j) t → (∀ j', j ≤ j' → t ∉ lparts (l j')) →
    ¬ (∃ j2, j ≤ j2 ∧ ∀ j', j2 ≤ j' → I' j' t) →
    ∃ k' o', j ≤ k' ∧ tstarve ρ t k' ∧ waits (r k') t o' ∧ o' ∈ dom (Ψ k').
  Proof.
    intros Hp Hn Hns.
    assert (Hinf : ∀ j2, j ≤ j2 → ∃ j' o', j2 ≤ j' ∧ waits (r j') t o' ∧ o' ∈ dom (Ψ j')).
    { intros j2 Hj2. destruct (EM (∃ j' o', j2 ≤ j' ∧ waits (r j') t o' ∧ o' ∈ dom (Ψ j'))) as [H|H]; [done|].
      exfalso. apply Hns. exists j2. split; [done|]. intros j' Hj' o' Hw Ho. apply H. eauto. }
    assert (Hw : ∀ j', j ≤ j' → t ∉ lparts (l j') ∧ ∃ o, waits (r j') t o).
    { intros j' Hj'. split; [by apply Hn|]. destruct Hp as (e & a & He & Ha & Hs).
      destruct (never_term' j t e He Hn j' Hj') as [g Hg].
      apply (sess_waits _ t (emap g e) (amap g a) Hg); [by rewrite act_emap, Ha|by apply amap_sess]. }
    destruct (Hinf j (Nat.le_refl _)) as (k' & o' & Hk' & Hwo & Hdo).
    exists k', o'. split_and!; [done| |done|done]. split.
    - intros j' Hj'. apply Hw. lia.
    - intros j' Hj'. destruct (Hinf j' ltac:(lia)) as (j'' & o'' & ? & ? & ?). eauto.
  Qed.

  (** An administrative redex that never takes part is a starved link. *)
  Lemma admin_never k s : admin_at (r k) s → (∀ j, k ≤ j → s ∉ lparts (l j)) →
    ∃ k' o', k ≤ k' ∧ tstarve ρ s k' ∧ waits (r k') s o' ∧ o' ∈ dom (Ψ k') ∧ link_at (r k') s.
  Proof.
    intros (e & a & He & Ha & Had) Hn.
    assert (Hadm : ∀ j, k ≤ j → admin_at (r j) s).
    { intros j Hj. destruct (never_term' k s e He Hn j Hj) as [g Hg].
      exists (emap g e), (amap g a). split_and!; [done|by rewrite act_emap, Ha|by apply amap_admin]. }
    destruct (EM (∃ j2, k ≤ j2 ∧ ∀ j', j2 ≤ j' → I' j' s)) as [(j2 & Hj2 & HI)|Hns].
    - exfalso. destruct (o_fair_persist (or_q ρ) l Hfair s j2 (λ m, j2 ≤ m)) as (j & Hj & Hsj).
      + done.
      + intros m Hm _ _. lia.
      + intros m Hm. apply c_adm'; [apply Hadm; lia|by apply HI].
      + apply (Hn j); [lia|done].
    - destruct a as [| | | |o|o w|o|o1 o2|o b|o]; try done.
      1-4: exfalso; apply Hns; exists k; split; [done|]; intros j' Hj' o' (e' & σ & e'' & He' & Hst & _);
        destruct (never_term' k s e He Hn j' Hj') as [g Hg]; rewrite Hg in He'; injection He' as <-;
        destruct (act_step _ _ _ Hst) as (a' & Ha' & Hoff); rewrite act_emap, Ha in Ha'; injection Ha' as <-;
        simpl in Hoff; done.
      destruct (starve_from k s ltac:(exists e, (ALink o1 o2); split_and!; [done|done|unfold is_sess; simpl; by eexists]) Hn Hns)
        as (k' & o' & Hk' & Hst & Hw & Hd).
      exists k', o'. split_and!; [done|done|done|done|].
      destruct (never_term' k s e He Hn k' Hk') as [g Hg].
      assert (act (emap g e) = Some (ALink (g o1) (g o2))) as Ha' by (by rewrite act_emap, Ha).
      destruct (act_offer _ _ (LSess (SLink ({[g o1]} ∪ {[g o2]}))) Ha' eq_refl) as [e' He'].
      exists (emap g e), ({[g o1]} ∪ {[g o2]}), e'. split; [done|exact He'].
  Qed.
  (** ** The holder of a neglected end steps finitely often *)

  Definition nnext (k s : nat) (o : cend) : Prop :=
    ∀ s', owns (Kk (S k)) o s' → s' = s ∨
      ∃ es es', (r k).2 !! s = Some es ∧ (r (S k)).2 !! s' = Some es' ∧ tRs (cerase es') (cerase es).

  Lemma n_fuel k o s Sx y fm : Ψ k !! o = Some ((Sx, y), fm) → ¬ idle Sx → o ∈ dom (Ψ (S k)) →
    ¬ lacts (l k) o → owns (Kk k) o s →
    (s ∉ lparts (l k) → kval (Kk (S k)) o = kval (Kk k) o ∧ owns (Kk (S k)) o s) ∧
    (s ∈ lparts (l k) → kval (Kk (S k)) o < kval (Kk k) o ∨
       (kval (Kk (S k)) o = kval (Kk k) o ∧ free_at (r k) s ∧ nnext k s o)).
  Proof.
    intros HΨ Hid Hd' Hla (h & Kh & Eh).
    destruct (sk_soup' k) as (A & U & Hs).
    assert (Hco : ech o ∉ (r k).1) by (apply psi_ext; by eapply elem_of_dom_2).
    assert (Hbusy : ¬ idle_at (mpen (kenv A (Kk k) s)) o).
    { intros (S1 & HS1 & Hid1). apply Hid. rewrite mpen_proj, (ol_proj _ _ _ _ _ _ _ _ _ Hs), lookup_fmap in HS1.
      assert (A !! o = Some (Sx, y)) as HA by (apply (sp_sig _ _ _ _ _ _ _ _ Hs); by rewrite lookup_mproj, HΨ).
      assert (kres (Kk k) s A !! o = Some (Sx, y)) as Hk by (apply lookup_kres; split; [done|by exists h]).
      rewrite Hk in HS1. simpl in HS1. by injection HS1 as ->. }
    destruct (sp_fin _ _ _ _ _ _ _ _ Hs o h Kh) as [m Hm].
    assert (Hφ : ctrs (Kk k) s !! o = Some (Some m, h.(h_cap))).
    { apply lookup_ctrs. exists h. split_and!; [done|done|]. unfold hctr. by rewrite Hm. }
    assert (Hkeep : Kk (S k) !! o = Some h → (s ∈ lparts (l k) → free_at (r k) s) →
      (s ∉ lparts (l k) → kval (Kk (S k)) o = kval (Kk k) o ∧ owns (Kk (S k)) o s) ∧
      (s ∈ lparts (l k) → kval (Kk (S k)) o < kval (Kk k) o ∨
         (kval (Kk (S k)) o = kval (Kk k) o ∧ free_at (r k) s ∧ nnext k s o))).
    { intros HK' Hf. assert (kval (Kk (S k)) o = kval (Kk k) o) as Hv by (unfold kval; by rewrite HK', Kh).
      split; [intros _; split; [done|by exists h]|]. intros Hin. right. split_and!; [done|by apply Hf|].
      intros s' (h' & Kh' & Eh'). left. rewrite HK' in Kh'. injection Kh' as <-. congruence. }
    assert (Htick : s ∈ lparts (l k) → 1 ≤ m → ∀ h', Kk (S k) !! o = Some h' → h'.(h_ctr) = ftick h.(h_ctr) →
      (s ∉ lparts (l k) → kval (Kk (S k)) o = kval (Kk k) o ∧ owns (Kk (S k)) o s) ∧
      (s ∈ lparts (l k) → kval (Kk (S k)) o < kval (Kk k) o ∨
         (kval (Kk (S k)) o = kval (Kk k) o ∧ free_at (r k) s ∧ nnext k s o))).
    { intros Hin H1 h' HK' Hc. split; [intros Hn; by destruct Hn|]. intros _. left.
      exact (kval_tick' _ _ _ h m h' Kh Hm H1 HK' Hc). }
    assert (Hsp : ∀ p0, p0 ≠ o → cact None (mpen (kenv A (Kk k) s)) (ctrs (Kk k) s) p0 → 1 ≤ m).
    { intros p0 Hne (_ & _ & Htk & _). eapply (fspare_one' _ _ _ o _ _ Htk); [|exact Hφ|done].
      apply elem_of_difference. split; [by apply elem_of_dom_2 in Hφ|by rewrite elem_of_singleton]. }
    destruct (ostep_cases' k) as [(ev & tc & Hl & Hst & Hct & HK)|[(i & σ & q' & Kc & Ψin & wW & Hl & Hi & Hr' & Hoo & HK)|(Hl & Hr' & HΨ' & HK)]].
    3: { apply Hkeep; [by rewrite HK|]. intros Hx. rewrite Hl in Hx. simpl in Hx. set_solver. }
    2: { rewrite Hl in Hla. simpl in Hla.
      assert (o ∉ sends σ) as Hns by (intros Hx; apply Hla; by left).
      destruct (istep_offer_inv _ _ _ _ Hi) as (ei & ei' & Hei & Hsti & Hsub & Hq').
      pose proof (sk_offer_ends' k i ei σ ei' Hei Hsti) as Hoe.
      destruct (decide (s = i)) as [->|Hsi].
      2: { apply Hkeep; [rewrite HK; apply koffer_keep; [done|done|by rewrite Eh]|].
           intros Hx. rewrite Hl in Hx. simpl in Hx. set_solver. }
      assert (i ∈ lparts (l k)) as Hin by (rewrite Hl; simpl; set_solver).
      destruct (act_step _ _ _ Hsti) as (a2 & Ha2 & Hoff).
      pose proof Hei as Hei0. rewrite <-(Hq k) in Hei0.
      assert (Hti : ∀ o', act_end σ = Some o' → 1 ≤ m).
      { intros o' Hae. apply (Hsp o'); [|exact (ol_act _ _ _ _ _ _ _ _ _ Hs i ei σ ei' o' Hei0 Hsti Hae)].
        intros ->. apply Hns. destruct σ; simpl in Hae |- *; try done; injection Hae as ->; set_solver. }
      assert (Htk' : ∀ M, o ∉ M → ktick i i M (Kk k) !! o = Some (htick h)).
      { intros M HM. unfold ktick. rewrite lookup_kmod, Kh. simpl. rewrite decide_True; [done|]. rewrite Eh. set_solver. }
      destruct σ as [o' w|o' w|o'|o' b|o' b|os].
      - assert (o ∉ fends w) as Hnw by (intros Hx; apply Hla; right; eauto).
        apply (Htick Hin (Hti o' eq_refl) (htick h)); [|done].
        rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        unfold ktick. rewrite lookup_kmod.
        assert (mrem (fends w) (Kk k) !! o = Some h) as -> by (by apply lookup_mrem_Some).
        simpl. rewrite decide_True; [done|]. rewrite Eh. set_solver.
      - apply (Htick Hin (Hti o' eq_refl) (htick h)); [|done].
        rewrite HK. simpl. apply lookup_union_Some_l. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      - apply (Htick Hin (Hti o' eq_refl) (htick h)); [|done].
        rewrite HK. simpl. unfold ktick. rewrite lookup_kmod.
        assert (mrem {[o']} (Kk k) !! o = Some h) as -> by (apply lookup_mrem_Some; split; [done|intros Hx; apply Hns; simpl; set_solver]).
        simpl. rewrite decide_True; [done|]. rewrite Eh. set_solver.
      - apply (Htick Hin (Hti o' eq_refl) (htick h)); [|done].
        rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      - apply (Htick Hin (Hti o' eq_refl) (htick h)); [|done].
        rewrite HK. simpl. unfold kact. rewrite lookup_insert_ne by (intros Hx; apply Hns; simpl; set_solver).
        by apply Htk'.
      - apply Hkeep.
        + rewrite HK. simpl. apply lookup_mrem_Some. done.
        + intros _. exists ei, a2. split_and!; [done|done|]. apply offers_link in Hoff as (o1 & o2 & -> & _). done. }
    (* a τ step *)
    pose proof (tau_ev_ends' k ev Hst Hct) as Hen.
    assert (Hlink : ∀ u α o1 o2, ev = EvSolo u α (PickLink o1 o2) → owns (Kk k) o1 u → owns (Kk k) o2 u →
      s ∈ ev_parts ev ∨ s ≠ u → (s ∈ lparts (l k) → free_at (r k) s) →
      (s ∉ lparts (l k) → kval (Kk (S k)) o = kval (Kk k) o ∧ owns (Kk (S k)) o s) ∧
      (s ∈ lparts (l k) → kval (Kk (S k)) o < kval (Kk k) o ∨
         (kval (Kk (S k)) o = kval (Kk k) o ∧ free_at (r k) s ∧ nnext k s o))).
    { intros u α o1 o2 -> H1 H2 _ Hf. apply Hkeep; [|done].
      pose proof (istep_link_lbl _ _ _ _ _ _ (proj1 Hst)) as ->.
      rewrite Hl in Hla. simpl in Hla.
      assert (o ≠ o1) as Ho1 by (intros ->; apply Hla; set_solver).
      assert (o ≠ o2) as Ho2 by (intros ->; apply Hla; set_solver).
      assert (o ≠ edual o1) as Ho1'.
      { intros ->. apply Hco. rewrite ech_edual. exact (proj1 (istep_link_C _ _ _ _ _ _ (proj1 Hst))). }
      rewrite HK. cbn [own_next]. change (delete o1 (delete o2 (Kk k))) with (kdel2 o1 o2 (Kk k)).
      rewrite <-(csub_eq_off o1 o2 o) at 1 by done. rewrite link_lookup' by done. exact Kh. }
    destruct (decide (s ∈ ev_parts ev)) as [Hin|Hnin].
    2: { destruct (EM (∃ u α o1 o2, ev = EvSolo u α (PickLink o1 o2))) as [(u & α & o1 & o2 & ->)|Hnl].
         - simpl in Hen. destruct Hen as (H1 & H2 & _). apply (Hlink u α o1 o2 eq_refl H1 H2); [right; simpl in Hnin; set_solver|].
           intros Hx. rewrite Hl in Hx. done.
         - apply Hkeep.
           + rewrite HK. apply (own_next_keep tc ev (Kk k) s o h Hen); [|done|done|done].
             intros u α o1 o2 ->. apply Hnl. eauto.
           + intros Hx. rewrite Hl in Hx. done. }
    assert (s ∈ lparts (l k)) as Hin' by (by rewrite Hl).
    assert (Hfree : ev_free ev → free_at (r k) s) by (intros Hf; exact (istep_free_actor _ _ _ s (proj1 Hst) Hf Hin)).
    destruct (istep_event _ _ _ (proj1 Hst)) as [(u & α & -> & [-> | ->])|[(u & c & ->)|[(u & j & v & ->)
      |[(i & j & o' & w & ->)|[(i & j & o' & ->)|[(i & j & o' & b & ->)|[(u & o1 & o2 & ->)|(u & σ & ->)]]]]]]].
    - apply Hkeep; [by rewrite HK|]. intros _. apply Hfree. simpl. discriminate.
    - simpl in Hin. apply elem_of_singleton in Hin as <-.
      destruct (istep_force_inv _ _ _ _ (proj1 Hst)) as (eu & e' & Heu & Hsu).
      rewrite <-(Hq k) in Heu. pose proof (ol_force _ _ _ _ _ _ _ _ _ Hs s eu e' Heu Hsu) as Hsp'.
      assert (1 ≤ m) as H1 by (eapply (fspare_one' _ _ _ o _ _ Hsp'); [by apply elem_of_dom_2 in Hφ|exact Hφ|done]).
      apply (Htick Hin' H1 (htick h)); [|done].
      rewrite HK. cbn [own_next]. unfold ktick. rewrite lookup_kmod, Kh. simpl.
      rewrite decide_True; [done|]. rewrite Eh. set_solver.
    - apply Hkeep; [|intros _; apply Hfree; simpl; discriminate].
      rewrite HK. cbn [own_next]. destruct Hen as [Hp1 Hp2]. unfold knew. pose proof (elem_of_dom_2 _ _ _ Kh) as Hd.
      rewrite !lookup_insert_ne; [done|intros Hx; rewrite <-Hx in Hd; done|intros Hx; rewrite <-Hx in Hd; done].
    - simpl in Hin. apply elem_of_singleton in Hin as <-.
      destruct (istep_spawn_inv _ _ _ _ _ (proj1 Hst)) as (eu & e' & Heu & Hsu & Hj & Hj' & Hdom).
      destruct (decide (o ∈ fends v)) as [HM|HM].
      + assert (HK' : Kk (S k) !! o = Some (Hold j h.(h_pt) h.(h_ctr) h.(h_cap))).
        { rewrite HK. cbn [own_next]. rewrite lookup_kspawn, Kh. simpl. by rewrite decide_True. }
        split; [intros Hn; by destruct Hn|]. intros _. right. split_and!.
        * unfold kval. by rewrite HK', Kh.
        * apply Hfree. simpl. discriminate.
        * intros s' (h0 & Kh0 & E0). rewrite HK' in Kh0. injection Kh0 as <-. simpl in E0. subst s'.
          right. exists eu, (App v EUnit). split_and!; [exact Heu|exact Hj'|].
          right. destruct (tstep_cerase _ _ _ Hsu) as (x' & Hx' & _). exists (cerase v), x'.
          split; [exact Hx'|]. unfold cerase. simpl. by rewrite emap_emap.
      + apply Hkeep; [|intros _; apply Hfree; simpl; discriminate].
        rewrite HK. cbn [own_next]. rewrite lookup_kspawn, Kh. simpl. by rewrite decide_False.
    - rewrite Hl in Hla. simpl in Hla. simpl in Hen. destruct Hen as (H1 & H2 & H3).
      assert (o ≠ o') as Hn1 by (intros ->; apply Hla; left; simpl; set_solver).
      assert (o ≠ edual o') as Hn2 by (intros Hx; apply Hla; right; left; simpl; rewrite Hx, edual_edual; set_solver).
      assert (o ∉ fends w) as Hnw by (intros Hx; apply Hla; right; right; eauto).
      set (pq := if decide (s = i) then o' else edual o').
      assert (ev_end (EvSync i j (SSend o' w)) s = Some pq) as Hp'.
      { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. simpl in Hin. set_solver. }
      assert ((s_q (sk k)).2 !! s = Some (default EUnit ((r k).2 !! s))) as Hes.
      { destruct (os_owner _ _ _ _ _ _ _ _ _ Hs o h Kh) as [es Hes]. rewrite Eh in Hes. by rewrite Hes, <-(Hq k), Hes. }
      pose proof Hes as Hes2. rewrite (Hq k) in Hes2.
      destruct (istep_sync_step _ _ _ s _ pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
      pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s _ σ es' pq Hes Hσ Hae) as Hc.
      assert (pq ≠ o) as Hnp by (unfold pq; destruct (decide (s = i)); congruence).
      apply (Htick Hin' (Hsp pq Hnp Hc) (htick h)); [|done].
      rewrite HK. cbn [own_next]. rewrite lookup_ksync, !decide_False by done. rewrite Kh. simpl.
      rewrite decide_False by done. rewrite decide_True; [done|]. rewrite Eh. simpl in Hin. set_solver.
    - rewrite Hl in Hla. simpl in Hla. simpl in Hen. destruct Hen as (H1 & H2).
      assert (o ≠ o') as Hn1 by (intros ->; apply Hla; left; simpl; set_solver).
      assert (o ≠ edual o') as Hn2 by (intros Hx; apply Hla; right; left; simpl; rewrite Hx, edual_edual; set_solver).
      set (pq := if decide (s = i) then o' else edual o').
      assert (ev_end (EvSync i j (SClose o')) s = Some pq) as Hp'.
      { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. simpl in Hin. set_solver. }
      assert ((s_q (sk k)).2 !! s = Some (default EUnit ((r k).2 !! s))) as Hes.
      { destruct (os_owner _ _ _ _ _ _ _ _ _ Hs o h Kh) as [es Hes]. rewrite Eh in Hes. by rewrite Hes, <-(Hq k), Hes. }
      pose proof Hes as Hes2. rewrite (Hq k) in Hes2.
      destruct (istep_sync_step _ _ _ s _ pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
      pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s _ σ es' pq Hes Hσ Hae) as Hc.
      assert (pq ≠ o) as Hnp by (unfold pq; destruct (decide (s = i)); congruence).
      apply (Htick Hin' (Hsp pq Hnp Hc) (htick h)); [|done].
      rewrite HK. cbn [own_next]. unfold ktick. rewrite lookup_kmod, !lookup_delete_ne by done. rewrite Kh. simpl.
      rewrite decide_True; [done|]. rewrite Eh. simpl in Hin. set_solver.
    - rewrite Hl in Hla. simpl in Hla. simpl in Hen. destruct Hen as (H1 & H2).
      assert (o ≠ o') as Hn1 by (intros ->; apply Hla; left; simpl; set_solver).
      assert (o ≠ edual o') as Hn2 by (intros Hx; apply Hla; right; left; simpl; rewrite Hx, edual_edual; set_solver).
      set (pq := if decide (s = i) then o' else edual o').
      assert (ev_end (EvSync i j (SSel o' b)) s = Some pq) as Hp'.
      { simpl. unfold pq. destruct (decide (s = i)); [done|]. rewrite decide_True; [done|]. simpl in Hin. set_solver. }
      assert ((s_q (sk k)).2 !! s = Some (default EUnit ((r k).2 !! s))) as Hes.
      { destruct (os_owner _ _ _ _ _ _ _ _ _ Hs o h Kh) as [es Hes]. rewrite Eh in Hes. by rewrite Hes, <-(Hq k), Hes. }
      pose proof Hes as Hes2. rewrite (Hq k) in Hes2.
      destruct (istep_sync_step _ _ _ s _ pq (proj1 Hst) Hp' Hes2) as (σ & es' & Hσ & Hae).
      pose proof (ol_act _ _ _ _ _ _ _ _ _ Hs s _ σ es' pq Hes Hσ Hae) as Hc.
      assert (pq ≠ o) as Hnp by (unfold pq; destruct (decide (s = i)); congruence).
      apply (Htick Hin' (Hsp pq Hnp Hc) (htick h)); [|done].
      rewrite HK. cbn [own_next]. rewrite lookup_ksync, !decide_False by done. rewrite Kh. simpl.
      rewrite decide_False by set_solver. rewrite decide_True; [done|]. rewrite Eh. simpl in Hin. set_solver.
    - simpl in Hen. destruct Hen as (H1 & H2 & _).
      apply (Hlink u _ o1 o2 eq_refl H1 H2 (or_introl Hin)). intros _. apply Hfree. simpl. discriminate.
    - exfalso. by destruct Hst as [_ Hτ].
  Qed.

  Lemma owner_term j o s : owns (Kk j) o s → ∃ es, (r j).2 !! s = Some es.
  Proof.
    intros (h & Kh & <-). destruct (sk_soup' j) as (A & U & Hs).
    destruct (os_owner _ _ _ _ _ _ _ _ _ Hs o h Kh) as [es Hes]. rewrite (Hq j) in Hes. eauto.
  Qed.

  (** The final holder of a neglected non-idle end. *)
  Lemma final_holder k0 o Sx y fm : Ψ k0 !! o = Some ((Sx, y), fm) → ¬ idle Sx → neglect ρ o k0 →
    ∃ j1 h, k0 ≤ j1 ∧ ∀ j, j1 ≤ j → owns (Kk j) o h ∧ h ∉ lparts (l j).
  Proof.
    intros HΨ Hid Hneg.
    assert (Hnf : ∀ j s, k0 ≤ j → owns (Kk j) o s →
      (s ∉ lparts (l j) → kval (Kk (S j)) o = kval (Kk j) o ∧ owns (Kk (S j)) o s) ∧
      (s ∈ lparts (l j) → kval (Kk (S j)) o < kval (Kk j) o ∨
         (kval (Kk (S j)) o = kval (Kk j) o ∧ free_at (r j) s ∧ nnext j s o))).
    { intros j s Hj Hown. apply (n_fuel j o s Sx y fm); [exact (psi_const k0 o _ HΨ Hneg j Hj)|done
        |apply Hneg; lia|apply Hneg; lia|done]. }
    assert (Hmain : ∀ n k s es, k0 ≤ k → kval (Kk k) o = n → owns (Kk k) o s → (r k).2 !! s = Some es →
      ∃ j1 h, k ≤ j1 ∧ ∀ j, j1 ≤ j → owns (Kk j) o h ∧ h ∉ lparts (l j)).
    { intros n. induction n as [n IHn] using (well_founded_ind lt_wf). intros k1 s1 es1 Hk1 Hn1 Hown1 Hes1.
      pose proof (c_acc' k1 s1 es1 Hes1) as Hacc. remember (cerase es1) as x eqn:Hx.
      assert (∀ k s es, k1 ≤ k → kval (Kk k) o = n → owns (Kk k) o s → (r k).2 !! s = Some es → cerase es = x →
        ∃ j1 h, k ≤ j1 ∧ ∀ j, j1 ≤ j → owns (Kk j) o h ∧ h ∉ lparts (l j)) as Hinner;
        [|by apply (Hinner k1 s1 es1 (Nat.le_refl _) Hn1 Hown1 Hes1)].
      clear Hes1 Hx es1 Hown1 s1 Hn1. revert x Hacc. induction 1 as [x _ IHx].
      intros k s es Hk Hn Hown Hes Hx.
      destruct (EM (∃ j, k ≤ j ∧ s ∈ lparts (l j))) as [(j0 & Hj0 & Hsj0)|Hno].
      2: { exists k, s. split; [done|]. intros j Hj. induction Hj as [|j Hj IH].
           - split; [done|]. intros Hx'. apply Hno. eauto.
           - destruct IH as [IH1 IH2]. split; [apply (proj1 (Hnf j s ltac:(lia) IH1) IH2)|].
             intros Hx'. apply Hno. exists (S j). split; [lia|done]. }
      destruct (first_hit (λ m, s ∈ lparts (l m)) k j0 Hj0 Hsj0) as (m & Hm & Hsm & Hfirst).
      assert (∀ m', k ≤ m' → m' ≤ m → kval (Kk m') o = n ∧ owns (Kk m') o s ∧
                ∃ es', (r m').2 !! s = Some es' ∧ cerase es' = x) as Hiv.
      { intros m' Hkm' Hm'm. induction Hkm' as [|m' Hkm' IH]; [split_and!; [done|done|by exists es]|].
        destruct IH as (Hv & Ho & es' & Hes' & Hx'); [lia|].
        assert (s ∉ lparts (l m')) as Hsn by (apply Hfirst; lia).
        destruct (proj1 (Hnf m' s ltac:(lia) Ho) Hsn) as [Hv' Ho'].
        split_and!; [congruence|done|]. destruct (o_other' m' s es' Hsn Hes') as [g Hg].
        exists (emap g es'). split; [done|]. by rewrite cerase_emap. }
      destruct (Hiv m ltac:(lia) (Nat.le_refl _)) as (Hv & Ho & es' & Hes' & Hx').
      destruct (o_held (S m) o (proj1 (Hneg (S m) ltac:(lia)))) as [s' Hs'].
      destruct (owner_term (S m) o s' Hs') as [es2 Hes2].
      destruct (proj2 (Hnf m s ltac:(lia) Ho) Hsm) as [Hlt|(Hveq & (es0 & a & Hes0 & Ha & Hfr) & Hnext)].
      - destruct (IHn _ (eq_ind _ (λ v, kval (Kk (S m)) o < v) Hlt _ Hv) (S m) s' es2 ltac:(lia) eq_refl Hs' Hes2)
          as (j1 & h & Hj1 & Hh). exists j1, h. split; [lia|done].
      - rewrite Hes' in Hes0. injection Hes0 as <-.
        assert (∃ j1 h, S m ≤ j1 ∧ ∀ j, j1 ≤ j → owns (Kk j) o h ∧ h ∉ lparts (l j)) as (j1 & h & Hj1 & Hh);
          [|exists j1, h; split; [lia|done]].
        destruct (Hnext s' Hs') as [->|(es3 & es4 & Hes3 & Hes4 & HtRs)].
        + destruct (c_free' m s es' a Hsm Hes' Ha Hfr) as (α & e2 & g & Hα & Hst2 & He2).
          assert (tRs (cerase (emap g e2)) x) as HtR
            by (left; rewrite cerase_emap, <-Hx'; exact (tR_step false _ α _ Hα Hst2)).
          exact (IHx _ HtR (S m) s (emap g e2) ltac:(lia) (eq_trans Hveq Hv) Hs' He2 eq_refl).
        + rewrite Hes' in Hes3. injection Hes3 as <-. rewrite Hx' in HtRs.
          exact (IHx _ HtRs (S m) s' es4 ltac:(lia) (eq_trans Hveq Hv) Hs' Hes4 eq_refl). }
    destruct (o_held k0 o (proj1 (Hneg k0 (Nat.le_refl _)))) as [s Hs].
    destruct (owner_term k0 o s Hs) as [es Hes].
    exact (Hmain _ k0 s es (Nat.le_refl _) eq_refl Hs Hes).
  Qed.

  (** ** The descent *)

  Lemma c_rank' k t s : npend (r k) t → I' k t → wt' k t s → npend (r k) s →
    tenabled (r k) t ∨ Wk k ⊢ we' k s ≺ we' k t.
  Proof.
    intros Hpt HI (_ & o & Ho & Hown) Hps.
    destruct (npend_end' _ _ Hpt) as (e & a1 & o' & He & Ha & Ho1 & Hr). rewrite Ho in Hr. injection Hr as <-.
    destruct (npend_end' _ _ Hps) as (es & a2 & o2 & Hes & Ha2 & Ho2 & Hr2).
    pose proof (int_end' k t e a1 o He Ha Ho1 HI) as Hc.
    destruct (sk_soup' k) as (A & U & Hs).
    unfold we. rewrite Ho, Hr2. rewrite <-(Hq k) in He, Hes, Hc.
    destruct (decide (o2 = edual o)) as [->|Hne].
    - left. rewrite <-(Hq k).
      assert (t ≠ s) as Hts.
      { intros <-. rewrite He in Hes. injection Hes as <-. rewrite Ha in Ha2. injection Ha2 as <-.
        rewrite Ho1 in Ho2. injection Ho2 as Hx. by apply (edual_ne o). }
      apply (compat_enabled'' _ t s e es a1 a2); try done.
      + exact (ol_compat _ _ _ _ _ _ _ _ _ Hs t e a1 o s es a2 He Ha Ho1 Hc Hes Ha2 Ho2).
      + intros o'' ->. simpl in Ho1. by injection Ho1 as ->.
    - right. exact (ol_rank _ _ _ _ _ _ _ _ _ Hs t e a1 o s es a2 o2 He Ha Ho1 Hc Hown Hes Ha2 Ho2 Hne).
  Qed.

  Definition concl (j : nat) (e : point) : Prop :=
    ∃ t' o' k' S' x fm', j ≤ k' ∧ tstarve ρ t' k' ∧ waits (r k') t' o' ∧ Ψ k' !! o' = Some ((S', x), fm') ∧
      ((Wk k' ⊢ x ≺ e ∨ x = e) ∨ link_at (r k') t').

  Lemma HW0 : wranked (Wk 0).
  Proof. destruct Hρ as (_ & _ & -> & _). exact HRk. Qed.

  Lemma desc : ∀ e j t, npend (r j) t → (∀ j', j ≤ j' → t ∉ lparts (l j')) → we' j t = e → concl j e.
  Proof.
    intros e. induction e as [e IH] using (well_founded_ind (wchain_lt_wf Wk sk_W' HW0)).
    intros j t Hp Hn Hwe.
    destruct (EM (∃ j2, j ≤ j2 ∧ ∀ j', j2 ≤ j' → I' j' t)) as [(j2 & Hj2 & HI)|Hns].
    2: { destruct (starve_from j t (proj1 Hp) Hn Hns) as (k' & o' & Hk' & Hst & Hw & Hd).
         apply elem_of_dom in Hd as [[[S' x] fm'] Ho'].
         exists t, o', k', S', x, fm'. split_and!; [done|done|done|done|].
         left. right. destruct (npend_never j t Hp Hn k' Hk') as [Hp' Hwe'].
         rewrite <-Hwe, <-Hwe'. unfold we. rewrite (npend_waits_rend _ _ _ Hp' Hw). symmetry.
         exact (psi_kpt k' o' S' x fm' Ho'). }
    destruct (npend_never j t Hp Hn j2 Hj2) as [Hp2 Hwe2].
    assert (Hn2 : ∀ j', j2 ≤ j' → t ∉ lparts (l j')) by (intros j' Hj'; apply Hn; lia).
    refine (o_core_gen r l o_other' c_free' I' wt' c_has' c_hact' nat lt fu' lt_wf c_fuel' point we' c_stab' c_acc'
      t j2 Hn2 HI e (concl j e) _ (fu' j2 t) j2 (Nat.le_refl _) eq_refl ltac:(congruence) Hp2).
    intros k s Hk Hwek Hpk Hw.
    destruct (EM (∃ j', k ≤ j' ∧ s ∈ lparts (l j'))) as [H|Hns']; [by left|right].
    assert (Hnvs : ∀ j', k ≤ j' → s ∉ lparts (l j')) by (intros j' Hj' Hx; apply Hns'; eauto).
    destruct (c_hact' k t s Hpk (HI k Hk) Hw) as (es & a & Hes & Ha).
    destruct (Criterion.is_admin_dec a) as [Had|Hna].
    - destruct (admin_never k s (ex_intro _ es (ex_intro _ a (conj Hes (conj Ha Had)))) Hnvs)
        as (k' & o' & Hk' & Hst & Hwo & Hd & Hlk).
      apply elem_of_dom in Hd as [[[S' x] fm'] Ho'].
      exists s, o', k', S', x, fm'. split_and!; [lia|done|done|done|by right].
    - assert (npend (r k) s) as Hps.
      { split.
        - exists es, a. split_and!; [done|done|]. destruct a; simpl in Hna; try done;
            unfold is_sess; simpl; by eexists.
        - intros (es' & a' & Hes' & Ha' & Had'). rewrite Hes in Hes'. injection Hes' as <-.
          rewrite Ha in Ha'. injection Ha' as <-. done. }
      destruct (c_rank' k t s Hpk (HI k Hk) Hw Hps) as [Hen|Hlt].
      + exfalso. exact (o_enabled_never r l o_other' Hfair I' c_pers' t j2 Hn2 HI k Hk Hpk Hen).
      + destruct (IH (we' k s) (ex_intro _ k (eq_ind _ (λ v, Wk k ⊢ we' k s ≺ v) Hlt _ Hwek)) k s Hps Hnvs eq_refl)
          as (t' & o' & k' & S' & x & fm' & Hk' & Hst & Hwo & Ho' & Hrel).
        exists t', o', k', S', x, fm'. split_and!; [lia|done|done|done|].
        destruct Hrel as [Hrel|Hlk]; [left; left|by right].
        assert (Wk k' ⊢ we' k s ≺ e) as Hlt'.
        { rewrite <-Hwek. exact (w_lt_mono _ _ _ _ (wchain_le Wk sk_W' k k' Hk') Hlt). }
        destruct Hrel as [Hx| ->]; [exact (w_lt_trans _ _ _ _ Hx Hlt')|exact Hlt'].
  Qed.

  (** ** (L2) *)

  Lemma c_l2 : rl2 ρ.
  Proof.
    intros k o Sx y fm HΨ Hid Hneg.
    destruct (final_holder k o Sx y fm HΨ Hid Hneg) as (j1 & h & Hj1 & Hh).
    destruct (Hh j1 (Nat.le_refl _)) as [Hown _].
    assert (Hnv : ∀ j, j1 ≤ j → h ∉ lparts (l j)) by (intros j Hj; apply (Hh j Hj)).
    destruct (owner_term j1 o h Hown) as [eh Heh].
    destruct (sk_soup' j1) as (A & U & Hs).
    pose proof Heh as Heh0. rewrite <-(Hq j1) in Heh0.
    destruct Hown as (hh & Khh & Ehh).
    destruct (ol_holder_act _ _ _ _ _ _ _ _ _ Hs h eh o hh Khh Ehh Heh0) as [a Ha].
    destruct (Criterion.is_admin_dec a) as [Had|Hna].
    - destruct (admin_never j1 h (ex_intro _ eh (ex_intro _ a (conj Heh (conj Ha Had)))) Hnv)
        as (k' & o' & Hk' & Hst & Hwo & Hd & Hlk).
      apply elem_of_dom in Hd as [[[S' x] fm'] Ho'].
      exists h, o', k', S', x, fm'. split_and!; [done|done|done|by right].
    - assert (npend (r j1) h) as Hph.
      { split.
        - exists eh, a. split_and!; [done|done|]. destruct a; simpl in Hna; try done;
            unfold is_sess; simpl; by eexists.
        - intros (es' & a' & Hes' & Ha' & Had'). rewrite Heh in Hes'. injection Hes' as <-.
          rewrite Ha in Ha'. injection Ha' as <-. done. }
      destruct (npend_end' _ _ Hph) as (e1 & a1 & oh & He1 & Ha1 & Hoh & Hr).
      rewrite Heh in He1. injection He1 as <-. rewrite Ha in Ha1. injection Ha1 as <-.
      assert (oh ≠ o) as Hne.
      { intros ->.
        destruct (Hneg j1 Hj1) as (_ & Hnr & _). apply Hnr.
        destruct (rend_waits _ h eh a o Heh Ha Hoh) as (e' & σ & e'' & He' & Hst & Hin).
        exists h, e', σ, e''. done. }
      destruct (ol_held_end _ _ _ _ _ _ _ _ _ Hs h eh a oh Heh0 Ha Hoh) as (S0 & xh & Hxh & _).
      pose proof (psi_const k o _ HΨ Hneg j1 Hj1) as HΨ1.
      assert (A !! o = Some (Sx, y)) as HA by (apply (sp_sig _ _ _ _ _ _ _ _ Hs); by rewrite lookup_mproj, HΨ1).
      assert (kres (Kk j1) h A !! o = Some (Sx, y)) as Hxo by (apply lookup_kres; split; [done|by exists hh]).
      pose proof (ol_ready _ _ _ _ _ _ _ _ _ Hs h eh a oh S0 xh o Sx y Heh0 Ha Hoh Hxh Hxo (not_eq_sym Hne)) as Hrd.
      assert (we' j1 h = xh) as Hwe.
      { unfold we. rewrite Hr. apply lookup_kres in Hxh as [HAh _]. exact (os_kpt _ _ _ _ _ _ _ _ _ Hs oh S0 xh HAh). }
      destruct (desc _ j1 h Hph Hnv eq_refl) as (t' & o' & k' & S' & x & fm' & Hk' & Hst & Hwo & Ho' & Hrel).
      exists t', o', k', S', x, fm'. split_and!; [done|done|done|].
      destruct Hrel as [Hrel|Hlk]; [left|by right].
      assert (Wk k' ⊢ we' j1 h ≺ pt_dual y) as Hlt'.
      { rewrite Hwe. exact (w_lt_mono _ _ _ _ (wchain_le Wk sk_W' j1 k' Hk') Hrd). }
      destruct Hrel as [Hx| ->]; [exact (w_lt_trans _ _ _ _ Hx Hlt')|exact Hlt'].
  Qed.

End oterm2.

(** ** The run clauses of P-Term, unconditionally *)

Theorem oruns_inv_ok (EM : FairRun.excluded_middle) N T R Ψ0 p : wranked R → oruns_inv N T R Ψ0 p.
Proof.
  intros HRk rr Hρ Hf sk Hq Hinv Hsucc. split.
  - exact (oruns_rl1 EM N T R Ψ0 p HRk rr Hρ Hf sk Hq Hinv Hsucc).
  - exact (c_l2 EM N T R HRk Ψ0 p rr Hρ Hf sk Hq Hinv Hsucc).
Qed.

Section term_runs.
  Context (EM : FairRun.excluded_middle) (FC : FairRun.functional_choice).

  Theorem lf_term_runs N η Σ ΘB C0 t T R :
    wranked R → tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
    (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
    (∀ n, Em live (Some (Some N)) n R (SoupCompose.tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
    Runs live (Some N) T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}).
  Proof.
    intros HRk HT HB HΣ Hf Htk Hd He.
    exact (lf_term_runs_of EM FC N η Σ ΘB C0 t T R HT HB HΣ Hf Htk Hd He (oruns_inv_ok EM N T R _ _ HRk)).
  Qed.

  (** P-Term in the lock-free relation. *)
  Theorem lf_term_plf N η Σ ΘB C0 t T R :
    wranked R → tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
    (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
    (∀ n, Em live (Some (Some N)) n R (SoupCompose.tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
    PLF live (Some N) T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}).
  Proof.
    intros HRk HT HB HΣ Hf Htk Hd He.
    exact (lf_term_plf_of EM FC N η Σ ΘB C0 t T R HT HB HΣ Hf Htk Hd He (oruns_inv_ok EM N T R _ _ HRk)).
  Qed.
End term_runs.
