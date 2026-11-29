(** * The open soup invariant across τ steps (P_LF v2, stage 3)

    A τ step of the component keeps [oinv]. The policy offers the world
    the soup's creation chose and the interface after a mixed link at the
    real counters of the end the interface end replaces. *)

From stdpp Require Import relations.
From GV Require Export soup.OpenRuns.
From GV Require Import compat.PTerm relation.ExProp soup.LFRunFacts.

(** ** The views along the ownership updates of τ steps *)

Lemma kview_new C K Ψ m1 m2 i c x : kview C K Ψ → c ∉ chans_of (mproj Ψ) →
  kview (C ∪ {[c]}) (knew m1 m2 i c x K) Ψ.
Proof.
  intros Hv Hc o. destruct (Hv o) as [Hdo Hle].
  assert (Hne : o ∈ dom Ψ → ech o ≠ c).
  { intros Ho <-. apply Hc. unfold chans_of. apply elem_of_map_2. by rewrite dom_mproj. }
  split.
  - unfold knew. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton, Hdo. split.
    + intros [HoK HoC]. split; [by right; right|]. intros [Hx|Hx]; [done|].
      apply (Hne ltac:(apply Hdo; done)). done.
    + intros [[->|[->|HoK]] HoC]; [exfalso; apply HoC; set_solver|exfalso; apply HoC; set_solver|].
      split; [done|set_solver].
  - intros h en Hh He. assert (ech o ≠ c) as Hoc by (apply Hne; by eapply elem_of_dom_2).
    unfold knew in Hh. rewrite !lookup_insert_ne in Hh by (intros <-; simpl in Hoc; done).
    exact (Hle h en Hh He).
Qed.

Lemma kview_close C K Ψ o : kview C K Ψ → ech o ∈ C → kview (C ∖ {[ech o]}) (delete o (delete (edual o) K)) Ψ.
Proof.
  intros Hv Hc p. destruct (Hv p) as [Hdo Hle]. split.
  - rewrite Hdo, !dom_delete_L, !elem_of_difference, !elem_of_singleton. split.
    + intros [HpK HpC]. split_and!; [done|intros ->; rewrite ech_edual in HpC; done|intros ->; done|tauto].
    + intros [[[HpK Hp1] Hp2] HpC]. split; [done|]. intros Hx. apply HpC. split; [done|]. intros E.
      destruct (ech_inj_dual' _ _ E) as [->| ->]; done.
  - intros h en Hh He. apply lookup_delete_Some in Hh as [_ Hh]. apply lookup_delete_Some in Hh as [_ Hh].
    exact (Hle h en Hh He).
Qed.

Lemma link_lookup' (K : own) o1 o2 a :
  a ≠ o1 → a ≠ o2 → kmapr (csub o1 o2) (kdel2 o1 o2 K) !! csub o1 o2 a = K !! a.
Proof.
  intros H1 H2. destruct (K !! a) as [h|] eqn:E.
  - apply kmapr_lookup; [apply kinj_csub|]. by apply lookup_kdel2.
  - destruct (kmapr (csub o1 o2) (kdel2 o1 o2 K) !! csub o1 o2 a) as [h|] eqn:E'; [|done].
    apply kmapr_lookup_inv in E' as (b & Hb & Hb'). apply lookup_kdel2 in Hb' as (Hb1 & Hb2 & Hb').
    assert (b = a) as ->.
    { unfold csub in Hb. repeat case_decide; subst; first [done|congruence]. }
    congruence.
Qed.

(** The ownership after a link, entry by entry. *)
Lemma link_lookup_full (K : own) o1 o2 p : o1 ≠ o2 →
  kmapr (csub o1 o2) (kdel2 o1 o2 K) !! p =
    if decide (p = o2) then (if decide (o2 = edual o1) then None else K !! edual o1)
    else if decide (p = o1 ∨ p = edual o1) then None else K !! p.
Proof.
  intros H12. destruct (decide (p = o2)) as [->|Hp2].
  - destruct (decide (o2 = edual o1)) as [E|Hne].
    + apply eq_None_not_Some. intros [h Hh]. apply kmapr_lookup_inv in Hh as (b & Hb & Hb').
      apply lookup_kdel2 in Hb' as (Hb1 & Hb2 & _). unfold csub in Hb. subst o2.
      repeat case_decide; subst; try done; rewrite ?edual_edual in Hb; done.
    + rewrite <-(link_lookup' K o1 o2 (edual o1)); [|apply edual_ne|intros E; apply Hne; by rewrite E].
      unfold csub. by rewrite decide_True.
  - destruct (decide (p = o1 ∨ p = edual o1)) as [Hp|Hp].
    + apply eq_None_not_Some. intros [h Hh]. apply kmapr_lookup_inv in Hh as (b & Hb & Hb').
      apply lookup_kdel2 in Hb' as (Hb1 & Hb2 & _). unfold csub in Hb.
      repeat case_decide; subst; try done; try (destruct Hp; done).
      all: destruct Hp as [E|E]; [apply H12; by rewrite <-(edual_edual o2), <-E, edual_edual|].
      all: apply H12; by apply edual_inj.
    + assert (csub o1 o2 p = p) as Hc.
      { unfold csub. repeat case_decide; subst; tauto. }
      rewrite <-Hc at 1. apply link_lookup'; tauto.
Qed.

Lemma kview_link C K Ψ o1 o2 h1 :
  kview C K Ψ → ech o1 ∈ C → o2 ∈ dom K → o1 ≠ o2 → K !! edual o1 = Some h1 →
  (∀ sx, o2 ∈ dom Ψ → kview (C ∖ {[ech o1]}) (kmapr (csub o1 o2) (kdel2 o1 o2 K)) (<[o2 := (sx, hctr h1)]> Ψ)) ∧
  (o2 ∉ dom Ψ → kview (C ∖ {[ech o1]}) (kmapr (csub o1 o2) (kdel2 o1 o2 K)) Ψ).
Proof.
  intros Hv Hc1 Ho2 H12 Hh1.
  assert (Hno : ∀ p, p ∈ dom Ψ → ech p ≠ ech o1).
  { intros p Hp E. apply (Hv p) in Hp as [_ Hx]. by rewrite E in Hx. }
  assert (Hlk : ∀ p, p ≠ o2 → ech p ≠ ech o1 → kmapr (csub o1 o2) (kdel2 o1 o2 K) !! p = K !! p).
  { intros p Hp2 Hp1. rewrite link_lookup_full by done. rewrite decide_False by done.
    rewrite decide_False; [done|]. intros [->| ->]; [done|by rewrite ech_edual in Hp1]. }
  split.
  - intros sx Ho2Ψ. assert (o2 ≠ edual o1) as Hne2 by (intros ->; apply (Hno _ Ho2Ψ); by rewrite ech_edual).
    intros p. split.
    + rewrite dom_insert_L, elem_of_union, elem_of_singleton, (elem_of_dom (kmapr (csub o1 o2) (kdel2 o1 o2 K))), link_lookup_full by done. split.
      * intros [->|Hp].
        -- rewrite decide_True, decide_False by done. rewrite Hh1. split; [by eexists|].
           intros [Hx _]%elem_of_difference. by apply (Hv o2) in Ho2Ψ as [_ ?].
        -- destruct (decide (p = o2)) as [->|Hp2].
           ++ rewrite decide_False by done. rewrite Hh1. split; [by eexists|].
              intros [Hx _]%elem_of_difference. by apply (Hv o2) in Ho2Ψ as [_ ?].
           ++ assert (ech p ≠ ech o1) as Hp1 by (by apply Hno).
              rewrite decide_False by (intros [->| ->]; [done|by rewrite ech_edual in Hp1]).
              apply (Hv p) in Hp as [HpK HpC]. split; [by apply elem_of_dom|].
              intros [Hx _]%elem_of_difference. done.
      * intros [HpK HpC]. destruct (decide (p = o2)) as [->|Hp2]; [by left|right].
        destruct (decide (p = o1 ∨ p = edual o1)) as [Hp|Hp]; [destruct HpK as [? Hx]; done|].
        apply (Hv p). split; [by apply elem_of_dom|]. intros Hx. apply HpC. apply elem_of_difference.
        split; [done|]. intros E%elem_of_singleton. destruct (ech_inj_dual' _ _ E) as [->| ->]; tauto.
    + intros h en Hh He. destruct (decide (p = o2)) as [->|Hp2].
      * rewrite lookup_insert_eq in He. injection He as <-. rewrite link_lookup_full, !decide_True in Hh by done.
        rewrite decide_False in Hh by done. rewrite Hh1 in Hh. injection Hh as <-. simpl. split; apply fle_refl.
      * rewrite lookup_insert_ne in He by done. rewrite Hlk in Hh; [|done|apply Hno; by eapply elem_of_dom_2].
        exact (proj2 (Hv p) h en Hh He).
  - intros Ho2Ψ p. split.
    + rewrite (elem_of_dom (kmapr (csub o1 o2) (kdel2 o1 o2 K))), link_lookup_full by done. split.
      * intros Hp. assert (p ≠ o2) as Hp2 by (intros ->; done). assert (ech p ≠ ech o1) as Hp1 by (by apply Hno).
        rewrite decide_False by done. rewrite decide_False by (intros [->| ->]; [done|by rewrite ech_edual in Hp1]).
        apply (Hv p) in Hp as [HpK HpC]. split; [by apply elem_of_dom|]. intros [Hx _]%elem_of_difference. done.
      * intros [HpK HpC]. destruct (decide (p = o2)) as [->|Hp2].
        -- exfalso. apply Ho2Ψ. destruct (decide (o2 = edual o1)) as [E|Hne]; [destruct HpK as [? Hx]; done|].
           exfalso. apply HpC. apply elem_of_difference. split.
           ++ apply dec_stable. intros Hx. apply Ho2Ψ. apply (Hv o2). done.
           ++ intros E%elem_of_singleton. destruct (ech_inj_dual' _ _ E) as [->| ->]; done.
        -- destruct (decide (p = o1 ∨ p = edual o1)) as [Hp|Hp]; [destruct HpK as [? Hx]; done|].
           apply (Hv p). split; [by apply elem_of_dom|]. intros Hx. apply HpC. apply elem_of_difference.
           split; [done|]. intros E%elem_of_singleton. destruct (ech_inj_dual' _ _ E) as [->| ->]; tauto.
    + intros h en Hh He. assert (p ≠ o2) as Hp2 by (intros ->; apply Ho2Ψ; by eapply elem_of_dom_2).
      rewrite Hlk in Hh; [|done|apply Hno; by eapply elem_of_dom_2]. exact (proj2 (Hv p) h en Hh He).
Qed.

Lemma kview_ksync C K Ψ i j o y y' M : kview C K Ψ → o ∈ dom K → edual o ∈ dom K → ech o ∈ C →
  kview C (ksync i j o y y' M K) Ψ ∧ dom (ksync i j o y y' M K) = dom K.
Proof.
  intros Hv Ho Ho' Hc. unfold ksync.
  assert (dom (khand M j (ktick i j M K)) = dom K) as Hd by (unfold khand, ktick; by rewrite !dom_kmod).
  split.
  - apply kview_kact_res; [| |done].
    + apply kview_kact_res; [by apply kview_khand, kview_ktick|by rewrite Hd|by rewrite ech_edual].
    + unfold kact. rewrite dom_insert_L, Hd. set_solver.
  - unfold kact. rewrite !dom_insert_L, Hd. set_solver.
Qed.

Lemma cheld_sub C K K' : cheldK C K → dom K ⊆ dom K' → cheldK C K'.
Proof. intros H Hs c Hc. apply Hs, H, Hc. Qed.

Lemma ctau_plain N C ev Ψ : (∀ i c o, ev ≠ EvSolo i (LSess (SLink ({[c]} ∪ {[o]}))) (PickLink c o)) →
  ctau (Some (Some N)) C ev Ψ Ψ.
Proof.
  intros Hn. split; [split|].
  - intros o (i & c & E & _). by destruct (Hn i c o).
  - done.
  - intros i c o E. by destruct (Hn i c o).
Qed.

Lemma uok_spawn C M i j x y T U : M !! j = None → is_Some (M !! i) → uok (C, M) T U →
  uok (C, <[j := x]> (<[i := y]> M)) T (λ t, if decide (t = j) then TUnit else U t).
Proof.
  intros Hj Hi (t0 & Ht0 & HU0 & HU). assert (t0 ≠ j) as Ht0j by (intros ->; simpl in Ht0; rewrite Hj in Ht0; by destruct Ht0).
  exists t0. simpl in *. split_and!.
  - rewrite !lookup_insert_is_Some'. by right; right.
  - by rewrite decide_False.
  - intros t e He Hne. destruct (decide (t = j)) as [->|Htj]; [done|].
    rewrite lookup_insert_ne in He by done. apply lookup_insert_Some in He as [[<- _]|[_ He]].
    + destruct Hi as [ei Hi]. exact (HU _ ei Hi Hne).
    + exact (HU t e He Hne).
Qed.

(** One held end of the actor of a session action. *)
Lemma o_held N η Σ n W T C Mq K Ws A U i e σ e' o :
  soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U → Mq !! i = Some e → tstep e (LSess σ) e' → act_end σ = Some o →
  ∃ h, K !! o = Some h ∧ h.(h_th) = i.
Proof.
  intros Hs He Hst Ho. pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as H.
  assert (∃ sx fm, kenv A K i !! o = Some (sx, fm)) as (sx & fm & Hk).
  { destruct σ as [o0 w|o0 w|o0|o0 b|o0 b|os]; simpl in Ho; simplify_eq; cbn [MEobl] in H.
    - destruct H as (S0 & x & fm & m & U0 & S & ΨM & Ψr & Hk & _). eauto.
    - destruct H as (S0 & x & fm & m & U0 & S & Hk & _). eauto.
    - destruct H as (S0 & x & fm & Hk & _). eauto.
    - destruct H as (S0 & x & fm & S1 & S2 & Hk & _). eauto.
    - destruct H as (S0 & x & fm & S1 & S2 & Hk & _). eauto. }
  destruct (oheld_entry K A i o _ _ Hk) as (h & Kh & Hth & _). eauto.
Qed.

Section tau.
  Context (EM : excluded_middle) (FC : functional_choice) (N : nat) (T : ty).
  Context (Ψ : menv) (W : world) (C : gset chan) (M : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hi : oinv N T Ψ W (LFState (C, M) K Ws) A U).

  Local Lemma Hs n : soup_invk N (ktop N) n W (mproj Ψ) T (LFState (C, M) K Ws) A U.
  Proof. apply Hi. Qed.
  Local Lemma Hu : uok (C, M) T U.
  Proof. apply Hi. Qed.
  Local Lemma Hv : kview C K Ψ.
  Proof. apply Hi. Qed.
  Local Lemma Hw : mwf Ψ.
  Proof. apply Hi. Qed.
  Local Lemma Hf : pfree (mproj Ψ).
  Proof. apply Hi. Qed.
  Local Lemma Hc : chans_of (mproj Ψ) ## C.
  Proof. apply Hi. Qed.
  Local Lemma Hh : cheldK C K.
  Proof. apply Hi. Qed.

  Definition tgoal (ev : event) (q' : config) : Prop :=
    ∃ w Ψ' tc A' U', ctau (Some (Some N)) C ev Ψ Ψ' ∧ wext W w ∧
      oinv N T Ψ' w (LFState q' (own_next tc ev K) w) A' U'.

  Lemma pick {X : Type} (Q : X → Prop) (S : X → Ix → Prop) :
    (∀ x a b, ole a b → S x b → S x a) → (∀ lv, ∃ x, Q x ∧ S x lv) → ∃ x, Q x ∧ ∀ lv, S x lv.
  Proof.
    intros Hd Hall. destruct (exist_prop EM FC X (λ x lv, Q x ∧ S x lv)) as [x Hx].
    - intros x a b Hab [H1 H2]. split; [done|]. by apply (Hd x a b).
    - done.
    - exists x. split; [exact (proj1 (Hx ozero))|intros lv; exact (proj2 (Hx lv))].
  Qed.

  Lemma tau_beta i e e' : M !! i = Some e → tstep e LBeta e' → tgoal (EvSolo i LBeta PickNone) (C, <[i := e']> M).
  Proof.
    intros He Hst. exists W, Ψ, (tc0 W), A, U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - apply wext_refl.
    - intros n. eapply soup_invk_setW.
      exact (ostep_beta N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n)) i e e' He Hst).
    - eapply uok_upd; [by eexists|exact Hu].
    - exact (proj2 (proj2 Hi)).
  Qed.

  Lemma tau_force i e e' : M !! i = Some e → tstep e LForce e' → tgoal (EvSolo i LForce PickNone) (C, <[i := e']> M).
  Proof.
    intros He Hst. exists W, Ψ, (tc0 W), A, U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - apply wext_refl.
    - intros n. eapply soup_invk_setW.
      exact (ostep_force N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n)) i e e' He Hst).
    - eapply uok_upd; [by eexists|exact Hu].
    - split_and!; [apply kview_ktick, Hv|apply Hw|apply Hf|apply Hc|].
      apply (cheld_sub C K); [apply Hh|]. simpl. unfold ktick. by rewrite dom_kmod.
  Qed.

  Lemma tau_new i e c e' : M !! i = Some e → tstep e (LNew c) e' → c ∉ C → c ∉ chans_of (mproj Ψ) →
    tgoal (EvSolo i (LNew c) PickNone) (C ∪ {[c]}, <[i := e']> M).
  Proof.
    intros He Hst HcC HcΨ.
    set (ev := EvSolo i (LNew c) PickNone). set (q' := (C ∪ {[c]}, <[i := e']> M)).
    destruct (pick (λ x : tchoice * senv, wext W (tc_W x.1))
      (λ x lv, soup_invk N (ktop N) lv (tc_W x.1) (mproj Ψ) T (LFState q' (own_next x.1 ev K) (tc_W x.1)) x.2 U))
      as ([tn A'] & HW & Hall).
    { intros x a b Hab H. by eapply soup_invk_down. }
    { intros lv. destruct (ostep_new N (ktop N) (mproj Ψ) (osucc lv) lv (olt_succ lv) W T C M K Ws A U (Hs (osucc lv))
        i e c e' He Hst HcC HcΨ) as (tn & A' & _ & HW & Hs').
      exists (tn, A'). split; [done|]. simpl. eapply soup_invk_setW. exact Hs'. }
    simpl in HW, Hall. exists (tc_W tn), Ψ, tn, A', U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - done.
    - exact Hall.
    - eapply uok_upd; [by eexists|exact Hu].
    - simpl. split_and!; [apply kview_new; [apply Hv|done]|apply Hw|apply Hf| |].
      + apply disjoint_union_r. split; [apply Hc|]. intros x Hx Hx'. apply elem_of_singleton in Hx'. subst. done.
      + intros c' Hc'. subst ev q'. simpl in *. unfold knew. rewrite !dom_insert_L. apply elem_of_union in Hc' as [Hc'|Hc'%elem_of_singleton].
        * apply elem_of_union. right. apply elem_of_union. right. by apply Hh.
        * subst. set_solver.
  Qed.

  Lemma tau_spawn i j e v e' : M !! i = Some e → tstep e (LSpawn v) e' → M !! j = None →
    tgoal (EvSolo i (LSpawn v) (PickChild j)) (C, <[j := App v EUnit]> (<[i := e']> M)).
  Proof.
    intros He Hst Hj. exists W, Ψ, (tc0 W), A, (λ t, if decide (t = j) then TUnit else U t). refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - apply wext_refl.
    - intros n. eapply soup_invk_setW.
      exact (ostep_spawn N (ktop N) (mproj Ψ) (osucc n) n (olt_succ n) W T C M K Ws A U (Hs (osucc n)) (tc0 W) i j e v e'
        He Hst Hj).
    - apply uok_spawn; [done|by eexists|exact Hu].
    - simpl. split_and!; [apply kview_kspawn, Hv|apply Hw|apply Hf|apply Hc|].
      apply (cheld_sub C K); [apply Hh|]. simpl. unfold kspawn. by rewrite dom_kmod.
  Qed.

  (** A synchronization is on a restricted channel. *)
  Lemma sync_res o : o ∈ dom K → edual o ∈ dom K → ech o ∈ C.
  Proof.
    intros H1 H2. apply dec_stable. intros Hn.
    assert (o ∈ dom Ψ) as P1 by (apply Hv; done).
    assert (edual o ∈ dom Ψ) as P2 by (apply Hv; by rewrite ech_edual).
    apply (Hf o); by rewrite dom_mproj.
  Qed.

  Lemma tau_sync tc i j σ e e' f f' o o' C' :
    M !! i = Some e → M !! j = Some f → tstep e (LSess σ) e' → tstep f (LSess o') f' →
    act_end σ = Some o → act_end o' = Some (edual o) →
    (∀ lv, ∃ A', soup_invk N (ktop N) lv W (mproj Ψ) T
       (lf_next tc (LFState (C, M) K Ws) (EvSync i j σ) (C', <[j := f']> (<[i := e']> M))) A' U) →
    (ech o ∈ C → kview C (own_next tc (EvSync i j σ) K) Ψ → ostat Ψ (LFState (C', <[j := f']> (<[i := e']> M))
       (own_next tc (EvSync i j σ) K) W)) →
    (kview C K Ψ → o ∈ dom K → edual o ∈ dom K → ech o ∈ C → kview C (own_next tc (EvSync i j σ) K) Ψ) →
    tgoal (EvSync i j σ) (C', <[j := f']> (<[i := e']> M)).
  Proof.
    intros He Hf' Hst Hstf Ho Ho' Hall Hos Hkv.
    destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ i e σ e' o (Hs ozero) He Hst Ho) as (h1 & K1 & _).
    destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ j f o' f' (edual o) (Hs ozero) Hf' Hstf Ho') as (h2 & K2 & _).
    assert (ech o ∈ C) as HoC by (apply sync_res; by eapply elem_of_dom_2).
    destruct (pick (λ _ : senv, True)
      (λ A' lv, soup_invk N (ktop N) lv W (mproj Ψ) T
         (LFState (C', <[j := f']> (<[i := e']> M)) (own_next tc (EvSync i j σ) K) W) A' U)) as (A' & _ & Hall').
    { intros x a b Hab H. by eapply soup_invk_down. }
    { intros lv. destruct (Hall lv) as [A' Hs']. exists A'. split; [done|]. eapply soup_invk_setW. exact Hs'. }
    exists W, Ψ, tc, A', U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - apply wext_refl.
    - exact Hall'.
    - apply (uok_upd C' C' (<[i := e']> M)); [rewrite lookup_insert_is_Some'; right; by eexists|].
      apply (uok_upd C C' M); [by eexists|exact Hu].
    - apply Hos; [done|]. apply Hkv; [apply Hv|by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  Qed.

  Lemma tau_msg i j e e' f f' o v : i ≠ j → M !! i = Some e → M !! j = Some f →
    tstep e (LSess (SSend o v)) e' → tstep f (LSess (SRecv (edual o) v)) f' →
    tgoal (EvSync i j (SSend o v)) (C, <[j := f']> (<[i := e']> M)).
  Proof.
    intros Hij He Hf' Hst Hstf. apply (tau_sync (tc0 W) i j _ e e' f f' o (SRecv (edual o) v)); try done.
    - intros lv. exact (ostep_msg N (ktop N) (mproj Ψ) (osucc lv) lv (olt_succ lv) W T C M K Ws A U (Hs (osucc lv))
        Hf Hc (tc0 W) i j e e' f f' o v Hij He Hf' Hst Hstf).
    - intros HoC Hkv'. split_and!; [exact Hkv'|apply Hw|apply Hf|apply Hc|].
      apply (cheld_sub C K); [apply Hh|]. simpl.
      destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ i e _ e' o (Hs ozero) He Hst eq_refl) as (h1 & K1 & _).
      destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ j f _ f' (edual o) (Hs ozero) Hf' Hstf eq_refl) as (h2 & K2 & _).
      rewrite (proj2 (kview_ksync C K Ψ i j o _ _ (fends v) Hv (elem_of_dom_2 _ _ _ K1) (elem_of_dom_2 _ _ _ K2) HoC)).
      done.
    - intros Hv' H1 H2 HoC. exact (proj1 (kview_ksync C K Ψ i j o _ _ (fends v) Hv' H1 H2 HoC)).
  Qed.

  Lemma tau_choice i j e e' f f' o b : i ≠ j → M !! i = Some e → M !! j = Some f →
    tstep e (LSess (SSel o b)) e' → tstep f (LSess (SBra (edual o) b)) f' →
    tgoal (EvSync i j (SSel o b)) (C, <[j := f']> (<[i := e']> M)).
  Proof.
    intros Hij He Hf' Hst Hstf. apply (tau_sync (tc0 W) i j _ e e' f f' o (SBra (edual o) b)); try done.
    - intros lv. exact (ostep_choice N (ktop N) (mproj Ψ) (osucc lv) lv (olt_succ lv) W T C M K Ws A U (Hs (osucc lv))
        Hf Hc (tc0 W) i j e e' f f' o b Hij He Hf' Hst Hstf).
    - intros HoC Hkv'. split_and!; [exact Hkv'|apply Hw|apply Hf|apply Hc|].
      apply (cheld_sub C K); [apply Hh|]. simpl.
      destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ i e _ e' o (Hs ozero) He Hst eq_refl) as (h1 & K1 & _).
      destruct (o_held _ _ _ _ _ _ _ _ _ _ _ _ j f _ f' (edual o) (Hs ozero) Hf' Hstf eq_refl) as (h2 & K2 & _).
      rewrite (proj2 (kview_ksync C K Ψ i j o _ _ ∅ Hv (elem_of_dom_2 _ _ _ K1) (elem_of_dom_2 _ _ _ K2) HoC)).
      done.
    - intros Hv' H1 H2 HoC. exact (proj1 (kview_ksync C K Ψ i j o _ _ ∅ Hv' H1 H2 HoC)).
  Qed.

  Lemma tau_close i j e e' f f' o : i ≠ j → M !! i = Some e → M !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' → ech o ∈ C →
    tgoal (EvSync i j (SClose o)) (C ∖ {[ech o]}, <[j := f']> (<[i := e']> M)).
  Proof.
    intros Hij He Hf' Hst Hstf HoC.
    destruct (pick (λ _ : senv, True)
      (λ A' lv, soup_invk N (ktop N) lv W (mproj Ψ) T
         (LFState (C ∖ {[ech o]}, <[j := f']> (<[i := e']> M)) (own_next (tc0 W) (EvSync i j (SClose o)) K) W) A' U))
      as (A' & _ & Hall').
    { intros x a b Hab H. by eapply soup_invk_down. }
    { intros lv. destruct (ostep_close N (ktop N) (mproj Ψ) (osucc lv) lv (olt_succ lv) W T C M K Ws A U (Hs (osucc lv))
        Hf Hc (tc0 W) i j e e' f f' o Hij He Hf' Hst Hstf) as [A' Hs'].
      exists A'. split; [done|]. eapply soup_invk_setW. exact Hs'. }
    exists W, Ψ, (tc0 W), A', U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - apply ctau_plain. intros ???; discriminate.
    - apply wext_refl.
    - exact Hall'.
    - apply (uok_upd (C ∖ {[ech o]}) (C ∖ {[ech o]}) (<[i := e']> M)); [rewrite lookup_insert_is_Some'; right; by eexists|].
      apply (uok_upd C (C ∖ {[ech o]}) M); [by eexists|exact Hu].
    - simpl. split_and!; [apply kview_ktick, kview_close; [apply Hv|done]|apply Hw|apply Hf| |].
      + intros x H1 H2. simpl in H2. apply elem_of_difference in H2 as [H2 _]. exact (Hc x H1 H2).
      + intros c Hcc. simpl in Hcc |- *. apply elem_of_difference in Hcc as [Hcc Hne]. unfold ktick. rewrite dom_kmod, !dom_delete_L.
        apply elem_of_difference. split; [apply elem_of_difference; split; [by apply Hh|]|];
          intros Hx%elem_of_singleton; apply Hne, elem_of_singleton; apply (f_equal ech) in Hx; simpl in Hx;
          rewrite Hx; by rewrite ?ech_edual.
  Qed.
End tau.

Lemma uok_fmap C C' M (g : expr → expr) T U : uok (C, M) T U → uok (C', g <$> M) T U.
Proof.
  intros (t0 & Ht0 & HU0 & HU). exists t0. simpl in *. split_and!; [|done|].
  - rewrite lookup_fmap. destruct Ht0 as [e0 ->]. by eexists.
  - intros t e He Hne. rewrite lookup_fmap in He. apply fmap_Some in He as (e0 & He & _). exact (HU t e0 He Hne).
Qed.

Lemma link_ev_eq i c o i' o1 o2 :
  EvSolo i (LSess (SLink ({[c]} ∪ {[o]}))) (PickLink c o) = EvSolo i' (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2) →
  c = o1 ∧ o = o2.
Proof. intros E. injection E. intros; subst. done. Qed.

Section tau_link.
  Context (EM : excluded_middle) (FC : functional_choice) (N : nat) (T : ty).
  Context (Ψ : menv) (W : world) (C : gset chan) (M : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hi : oinv N T Ψ W (LFState (C, M) K Ws) A U).

  Lemma tau_link i e o1 o2 e' : M !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ C →
    tgoal N T Ψ W C K (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2))
      (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> M)).
  Proof.
    intros He Hst Hc1. destruct Hi as (Hs & Hu & Hv & Hw & Hf & Hc & Hh). simpl in Hv, Hc, Hh.
    set (ev := EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)).
    set (q' := (C ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> M))).
    destruct (olink_obl N (ktop N) (mproj Ψ) (osucc ozero) ozero (olt_succ ozero) W T C M K Ws A U (Hs _) i e o1 o2 e'
      He Hst) as (H12 & (h1 & K1 & E1) & (h2 & K2 & E2) & (Sa & Sb & xa & HA1 & HA2 & Hsd & Hsub) & _ & Hlok).
    assert (edual o1 ∈ dom K) as Hd1 by (apply (sp_pair _ _ _ _ _ _ _ _ (Hs ozero)); [by eapply elem_of_dom_2|done]).
    apply elem_of_dom in Hd1 as [h1' K1'].
    assert (edual o1 ∈ dom A) as HdA by (rewrite (os_domA _ _ _ _ _ _ _ _ _ (Hs ozero)); by eapply elem_of_dom_2).
    apply elem_of_dom in HdA as [[S1' x1'] HA1'].
    destruct (sp_sdual _ _ _ _ _ _ _ _ (Hs ozero) o1 Sa xa S1' x1' HA1 HA1' Hc1) as [Ex1' _].
    set (Ψ' := if decide (o2 ∈ dom Ψ) then <[o2 := ((S1', x1'), hctr h1')]> Ψ else Ψ).
    assert (Hlsig : lsig (mproj Ψ) A o1 o2 = mproj Ψ').
    { unfold lsig, Ψ'. rewrite HA1', dom_mproj. destruct (decide (o2 ∈ dom Ψ)); [by rewrite mproj_insert|done]. }
    assert (HK' : own_next (tc0 W) ev K = kmapr (csub o1 o2) (kdel2 o1 o2 K)) by done.
    destruct (pick EM FC (λ _ : senv, True)
      (λ A' lv, soup_invk N (ktop N) lv W (mproj Ψ') T (LFState q' (own_next (tc0 W) ev K) W) A' U)) as (A' & _ & Hall').
    { intros x a b Hab H. by eapply soup_invk_down. }
    { intros lv. destruct (ostep_link N (ktop N) (mproj Ψ) (osucc lv) lv (olt_succ lv) W T C M K Ws A U (Hs (osucc lv))
        Hf Hc (ktop_top N) (tc0 W) i e o1 o2 e' He Hst Hc1) as [A' Hs'].
      exists A'. split; [done|]. rewrite <-Hlsig. eapply soup_invk_setW. exact Hs'. }
    assert (Hheld : o2 ∈ dom Ψ ∨ ech o2 ∈ C).
    { destruct (decide (ech o2 ∈ C)) as [|Hn]; [by right|left]. apply Hv. split; [by eapply elem_of_dom_2|done]. }
    assert (Hmh : mheld C Ψ ev).
    { intros i' c o E Hc'. destruct (link_ev_eq _ _ _ _ _ _ E) as [Ec Eo]; subst c o. done. }
    assert (Hdom' : dom Ψ' = dom Ψ).
    { unfold Ψ'. destruct (decide (o2 ∈ dom Ψ)); [rewrite dom_insert_L; set_solver|done]. }
    destruct (kview_link C K Ψ o1 o2 h1' Hv Hc1 (elem_of_dom_2 _ _ _ K2) H12 K1') as [Hkm Hkp].
    exists W, Ψ', (tc0 W), A', U. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - split; [split|done].
      + intros o (i' & c & E & Hc' & Ho). destruct (link_ev_eq _ _ _ _ _ _ E) as [Ec Eo]; subst c o.
        apply elem_of_dom in Ho as [[[Sb' y] fm2] Ho].
        exists ((Sb', y), fm2), ((S1', x1'), hctr h1'). split_and!; [done| |unfold Ψ'; by rewrite decide_True by (by eapply elem_of_dom_2)].
        assert (mproj Ψ !! o2 = Some (Sb', y)) as Hm by (rewrite lookup_mproj, Ho; done).
        pose proof (sp_sig _ _ _ _ _ _ _ _ (Hs ozero) _ _ Hm) as HA2'. rewrite HA2 in HA2'. injection HA2' as <- <-.
        destruct (proj2 (Hv o2) h2 _ K2 Ho) as [L1 L2]. simpl in L1, L2.
        assert (G1 : ctrs K i !! o1 = Some (hctr h1)) by (apply lookup_ctrs; by exists h1).
        assert (G2 : ctrs K i !! o2 = Some (hctr h2)) by (apply lookup_ctrs; by exists h2).
        destruct (Hlok o1 o2 _ _ eq_refl H12 G1 G2) as [Lk1 Lk2].
        apply (mixfit_link (Some N) _ ((Sa, xa), hctr h1)).
        * split; simpl.
          -- exact (sp_tsum _ _ _ _ _ _ _ _ (Hs ozero) o1 h1 h1' K1 K1' Hc1).
          -- exact (sp_pdual _ _ _ _ _ _ _ _ (Hs ozero) o1 Sa xa S1' x1' HA1 HA1' Hc1).
        * done.
        * exact (lgt_mono (Some N) _ _ _ _ (fle_refl _) L2 Lk1).
        * exact (lgt_mono (Some N) _ _ _ _ L1 (fle_refl _) Lk2).
        * exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs ozero) o1 h1 K1)).
        * exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs ozero) _ h1' K1')).
        * simpl. done.
      + intros Hno. unfold Ψ'. destruct (decide (o2 ∈ dom Ψ)) as [Ho|]; [|done]. exfalso.
        apply (Hno o2). exists i, o1. split_and!; [done|done|done].
    - apply wext_refl.
    - exact Hall'.
    - apply uok_fmap with (C := C). apply (uok_upd C C M); [by eexists|exact Hu].
    - rewrite HK'. unfold ostat, q'. cbn [s_q s_K fst]. split_and!.
      + unfold Ψ'. destruct (decide (o2 ∈ dom Ψ)) as [Ho|Ho]; [by apply Hkm|by apply Hkp].
      + unfold Ψ'. destruct (decide (o2 ∈ dom Ψ)); [|done]. apply mwf_insert'; [done|].
        exact (proj1 (sp_cap _ _ _ _ _ _ _ _ (Hs ozero) _ h1' K1')).
      + unfold pfree in *. rewrite dom_mproj, Hdom'. rewrite dom_mproj in Hf. done.
      + unfold chans_of. rewrite dom_mproj, Hdom'. intros x Hx Hx'. apply elem_of_difference in Hx' as [Hx' _].
        apply (Hc x); [unfold chans_of; by rewrite dom_mproj|done].
      + intros c Hcc. apply elem_of_difference in Hcc as [Hcc Hne]. apply elem_of_dom.
        rewrite link_lookup_full by done.
        assert (ech (EPos c) ≠ ech o1) as Hne' by (simpl; intros ->; apply Hne; by apply elem_of_singleton).
        destruct (decide (EPos c = o2)) as [E2'|Hn2].
        * rewrite decide_False; [rewrite K1'; by eexists|]. intros E. apply Hne'. rewrite E2', E, ech_edual. done.
        * rewrite decide_False; [apply elem_of_dom, Hh, Hcc|]. intros [E|E]; apply Hne'; rewrite E; by rewrite ?ech_edual.
  Qed.
End tau_link.

(** ** Every τ step *)

Theorem otau_all (EM : excluded_middle) (FC : functional_choice) N T Ψ W a A U ev q' :
  oinv N T Ψ W a A U → itstep (s_q a) ev q' → q'.1 ## chans_of (mproj Ψ) →
  ∃ w Ψ' K', ctau (Some (Some N)) (s_q a).1 ev Ψ Ψ' ∧ wext W w ∧ osuccK a (Some ev) K' ∧
    ∃ A' U', oinv N T Ψ' w (LFState q' K' w) A' U'.
Proof.
  destruct a as [[C M] K Ws]. intros HI [Hst Hτ] Hd. simpl in *.
  assert (tgoal N T Ψ W C K ev q') as (w & Ψ' & tc & A' & U' & H1 & H2 & H3).
  { inversion Hst as [C0 M0 i α e e' Hi' Hs' [-> | ->]|C0 M0 i e c e' Hi' Hs' HC Hc
      |C0 M0 i j e v e' Hi' Hs' Hj
      |C0 M0 i j o v e e' f f' Hij Hi' Hj He Hf|C0 M0 i j o e e' f f' Hij Hi' Hj He Hf HC
      |C0 M0 i j o b e e' f f' Hij Hi' Hj He Hf|C0 M0 i e o1 o2 e' Hi' Hs' HC
      |C0 M0 i e σ e' Hi' Hs' HC]; subst.
    - exact (tau_beta N T Ψ W C M K Ws A U HI i e e' Hi' Hs').
    - exact (tau_force N T Ψ W C M K Ws A U HI i e e' Hi' Hs').
    - apply (tau_new EM FC N T Ψ W C M K Ws A U HI i e c e' Hi' Hs' HC).
      intros Hx. apply (Hd c); [set_solver|done].
    - exact (tau_spawn N T Ψ W C M K Ws A U HI i j e v e' Hi' Hs' Hj).
    - exact (tau_msg EM FC N T Ψ W C M K Ws A U HI i j e e' f f' o v Hij Hi' Hj He Hf).
    - exact (tau_close EM FC N T Ψ W C M K Ws A U HI i j e e' f f' o Hij Hi' Hj He Hf HC).
    - exact (tau_choice EM FC N T Ψ W C M K Ws A U HI i j e e' f f' o b Hij Hi' Hj He Hf).
    - exact (tau_link EM FC N T Ψ W C M K Ws A U HI i e o1 o2 e' Hi' Hs' HC).
    - by unfold ev_tau in Hτ. }
  exists w, Ψ', (own_next tc ev K). split; [done|]. split; [done|]. split.
  - left. split; [done|by exists tc].
  - by exists A', U'.
Qed.
