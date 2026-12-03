(** * The lock-free judgment and its composition rules (P_Ξ)

    [lf_semx N η R Σ p T]: a lifting q of p and held ends Ξ whose
    interface is Σ at the tickets of η are in P at mode [Some N] at every
    level, at the ranked world R. [lf_sems N η W] reads it at every ranked
    world that models the static world W. Its rules:

      lf_p_term    : the premises of P-Term at Some N, pfree Σ, a thread in E
                     ⟹ lf_sems N η W Σ (C0, {t}) T
      lf_p_connect : lf_sems N η W1 (Σ1 ∪ ΣC) p1 T, lf_sems N η W2 (Σ2 ∪ Σ̄C) p2 ∗,
                     the channel and ticket premises of P-Connect
                     ⟹ lf_sems N η (W1 ⊔ W2) (Σ1 ∪ Σ2) (p1 ∥ p2) T

    P-Term is [pm_term_lf] (compat/PTermLF5.v), P-Connect is [sem_pm_connect]
    (compat/ConnectP.v) on the union of the held ends, both components read
    at one ranked world R of the join. A ranked world of the join exists
    when the two static worlds are well-founded together at their shared
    constants ([join_models]). Two closed components are then lock free
    ([lf_connect_adequacy], through [plf_adequacy], lockfree/PAdequacy.v),
    and so is a closed thread ([lf_soundness_source]). The soup
    (soup/Soup.v) is no longer the judgment. Its composition lemmas
    [lf_soup_connect] and [lf_soup_term] stay, with the closed results of
    soup/LFAdequacy.v. *)

From stdpp Require Import relations.
From GV Require Import soup.LFAdequacy lockfree.PAdequacy compat.PTermLF5.
From GV Require Export soup.SoupCompose static.Fundamental relation.MFund compat.ConnectP.
From GV Require Import compat.Conv static.FundamentalProc.

(** ** Liftings at an interface *)

Lemma soup_lift1 N η W Σ T a q n :
  SoupK N η W n Σ T a → erase q = erase (s_q a) →
  ∃ a', s_q a' = q ∧ s_W a' = s_W a ∧ SoupK N η W n Σ T a'.
Proof.
  destruct a as [[C1 M1] K Wa], q as [C2 M2]. intros Hs Hq. unfold erase in Hq. simpl in Hq.
  injection Hq as -> HM. destruct (relabel_map M1 M2 (eq_sym HM)) as (f & g & H1 & H2).
  exists (LFState (C1, M2) (krelabel f K) Wa). split; [done|]. split; [done|].
  destruct Hs as (HW & A & U & Hsi). split; [done|]. exists A, (U ∘ g).
  exact (soup_relabel _ _ _ _ _ _ _ M1 M2 _ _ _ _ _ f g H1 H2 Hsi).
Qed.

Lemma soup_lift N η W Σ T a q :
  (∀ n, SoupK N η W n Σ T a) → erase q = erase (s_q a) →
  ∃ a', s_q a' = q ∧ ∀ n, SoupK N η W n Σ T a'.
Proof.
  destruct a as [[C1 M1] K Wa], q as [C2 M2]. intros Hs Hq. unfold erase in Hq. simpl in Hq.
  injection Hq as -> HM. destruct (relabel_map M1 M2 (eq_sym HM)) as (f & g & H1 & H2).
  exists (LFState (C1, M2) (krelabel f K) Wa). split; [done|]. intros n.
  destruct (Hs n) as (HW & A & U & Hsi). split; [done|]. exists A, (U ∘ g).
  exact (soup_relabel _ _ _ _ _ _ _ M1 M2 _ _ _ _ _ f g H1 H2 Hsi).
Qed.

(** Thread identifiers shifted by k. *)
Definition tshift (k : nat) (M : gmap nat expr) : gmap nat expr := kmap (λ t, t + k) M.

Local Instance add_r_inj (k : nat) : base.Inj eq eq (λ t : nat, t + k).
Proof. intros x y H. lia. Qed.

Lemma soup_tshift k M : soup (tshift k M) = soup M.
Proof.
  unfold tshift. induction M as [|i e M Hi IH] using map_ind.
  - by rewrite kmap_empty.
  - assert (kmap (λ t, t + k) M !! (i + k) = None) as Hn by (apply lookup_kmap_None; [apply _|]; intros i' Hi'; assert (i' = i) as -> by lia; done).
    rewrite kmap_insert; [|apply _]. rewrite (soup_insert _ (i + k)), (soup_insert M i); [|done|done]. by rewrite IH.
Qed.

Lemma tshift_disj k (M1 M2 : gmap nat expr) : (∀ t, t ∈ dom M1 → t < k) → M1 ##ₘ tshift k M2.
Proof.
  intros Hk. apply map_disjoint_dom. intros t H1 H2. unfold tshift in H2.
  apply elem_of_dom in H2 as [e He]. apply lookup_kmap_Some in He as (i & -> & _); [|apply _].
  specialize (Hk _ H1). lia.
Qed.

Lemma soup_union_c M1 M2 : M1 ##ₘ M2 → soup (M1 ∪ M2) = soup M1 ⊎ soup M2.
Proof.
  induction M1 as [|i e M1 Hi IH] using map_ind; intros Hd.
  - by rewrite (left_id_L ∅ (∪)), soup_empty, (left_id_L ∅ (⊎)).
  - apply map_disjoint_insert_l in Hd as [Hi2 Hd]. rewrite <-insert_union_l.
    rewrite !soup_insert; [|done|by rewrite lookup_union, Hi, Hi2]. rewrite IH by done. multiset_solver.
Qed.

(** ** P-Connect and P-Join *)

Theorem lf_soup_connect N η W Σ1 Σ2 ΣC C1 C2 E1 E2 T :
  lf_semk N η W (Σ1 ∪ ΣC) (C1, E1) T →
  (∀ W', wext W W' → lf_semk N η W' (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit) →
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
  (∀ o, o ∈ dom ΣC → edual o ∉ dom ΣC) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_semk N η W (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.
Proof.
  intros Hl1 Hl2 Hts Hf H12 H1C H2C HC HC1 HC2 n.
  destruct (Hl1 n) as ([[C1' M1] K1 V1] & He1 & Hs1).
  unfold erase in He1. simpl in He1. injection He1 as -> <-.
  destruct Hs1 as (HV1 & A1 & U1 & H1). simpl in HV1, H1.
  set (k := S (max_list (elements (dom M1)))).
  destruct (Hl2 V1 HV1 n) as ([[C2' M2'] K2' V2] & He2 & Hs2).
  unfold erase in He2. simpl in He2. injection He2 as -> <-.
  destruct (soup_lift1 N η V1 _ TUnit _ (C2, tshift k M2') n Hs2) as ([[C2'' M2] K2 V2'] & Hq & HWq & Hs2');
    [unfold erase; simpl; by rewrite soup_tshift|].
  simpl in Hq, HWq. injection Hq as -> ->. subst V2'.
  destruct Hs2' as (HV2 & A2 & U2 & H2). simpl in HV2, H2.
  assert (M1 ##ₘ tshift k M2') as HM.
  { apply tshift_disj. intros t Ht. subst k. apply Nat.lt_succ_r, max_list_elem_of_le.
    by apply elem_of_elements. }
  exists (LFState (C1 ∪ C2 ∪ chans_of ΣC, M1 ∪ tshift k M2') (K1 ∪ K2) V2). split.
  - unfold erase. simpl. by rewrite soup_union_c, soup_tshift.
  - split; [simpl; by eapply wext_trans|]. eexists _, _.
    eapply soup_connect; [exact (soup_invk_mono _ _ _ _ _ _ _ _ _ _ HV2 H1)|exact H2|exact Hts|done..].
Qed.


(** The composite world: the join is ranked by its own order, which is
    well-founded when the two sides are and their restrictions to the
    shared constants are together ([wf_join_iff]). *)
Lemma join_models W1 W2 :
  sworld_wf W1 → sworld_wf W2 → swf W1 → swf W2 →
  swf (swrestrict W1 (swshared W1 W2) ⊔ swrestrict W2 (swshared W1 W2)) →
  ∃ R, wranked R ∧ wmodels R (W1 ⊔ W2).
Proof.
  intros Hw1 Hw2 HS1 HS2 HS. apply wmodels_exists; [by apply swjoin_wf|].
  by apply (wf_join_iff W1 W2 Hw1 Hw2).
Qed.

(** ** P-Term *)

Theorem lf_soup_term N η W Σ ΘB C0 t T :
  tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
  (∀ n, Em live (Some (Some N)) n W (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  lf_semk N η W Σ (C0, {[+ t +]}) T.
Proof.
  intros Hp HB HΣ Htk Hd He n. exists (LFState (C0, {[0 := t]}) (kterm (tenv_ofk η Σ ∪ ΘB)) W).
  split.
  - unfold erase. simpl. by rewrite <-insert_empty, soup_insert, soup_empty, (left_id_L ∅ (⊎)).
  - split; [apply wext_refl|]. eexists _, _. by apply soup_term.
Qed.


(** ** The judgment: P_Ξ at a ranked world

    [lf_semx N η R Σ p T]: a lifting q of p and held ends Ξ whose
    interface is Σ at the tickets of η, in P at mode [Some N] at every
    level. [lf_sems N η W] reads it at every ranked world that models the
    static world W. The soup (soup/Soup.v) is no longer the judgment; it
    stays the engine of the closed results of soup/LFAdequacy.v. *)
Definition lf_semx (N : nat) (η : iann) (R : world) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∃ q Ξ, erase q = p ∧ hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ ∀ n, Pm live (Some (Some N)) n R Ξ T q.

Definition lf_sems (N : nat) (η : iann) (W : sworld) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∀ R, wmodels R W → wranked R → lf_semx N η R Σ p T.

Lemma lookup_tkmenv_ofk η Σ o :
  tkmenv (tenv_ofk η Σ) !! o = (λ e : sty * point, (e, ((η o).2, (η o).2))) <$> Σ !! o.
Proof. unfold tkmenv. rewrite lookup_fmap, lookup_tenv_ofk. by destruct (Σ !! o) as [[S x]|]. Qed.

Lemma mproj_tkmenv_ofk η Σ : mproj (tkmenv (tenv_ofk η Σ)) = Σ.
Proof. apply map_eq. intros o. rewrite lookup_mproj, lookup_tkmenv_ofk. by destruct (Σ !! o). Qed.

Lemma Pm_hok N n R Ξ T q : olt ozero n → Pm live (Some (Some N)) n R Ξ T q → Relation.hok (Some N) T q Ξ.
Proof.
  intros Hn HP. destruct (Pm_clauses live (Some (Some N)) n R Ξ T q Hn HP R (wext_refl R)) as (_ & _ & H & _).
  exact H.
Qed.

(** Thread identifiers shifted by k, on held ends. *)
Lemma rlb_tshift k (M : gmap nat expr) : rlb (λ t, t + k) (λ t, t - k) M (tshift k M).
Proof.
  split.
  - intros t e E. split; [|lia]. unfold tshift. by rewrite (lookup_kmap (λ t, t + k) M t).
  - intros t' e E. unfold tshift in E. apply lookup_kmap_Some in E as (t & -> & E); [|apply _].
    replace (t + k - k) with t by lia. done.
Qed.

Section connect.
  Context (N : nat) (η : iann) (Σ1 Σ2 ΣC : senv) (q1 q2 : config) (Ξ1 Ξ2 : held).
  Context (E1 : hifc q1.1 Ξ1 = tkmenv (tenv_ofk η (Σ1 ∪ ΣC))).
  Context (E2 : hifc q2.1 Ξ2 = tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC))).
  Context (Hd : dom Ξ1 ## dom Ξ2).
  Context (H12 : chans_of Σ1 ## chans_of Σ2) (H1C : chans_of Σ1 ## chans_of ΣC) (H2C : chans_of Σ2 ## chans_of ΣC).
  Context (HC : q1.1 ## q2.1) (HC1 : q1.1 ## chans_of Σ2 ∪ chans_of ΣC) (HC2 : q2.1 ## chans_of Σ1 ∪ chans_of ΣC).
  Context (HD1 : q1.1 ## chans_of Σ1) (HD2 : q2.1 ## chans_of Σ2).

  Local Lemma ifc1 o : ech o ∉ q1.1 → Relation.hview Ξ1 !! o = (λ e : sty * point, (e, ((η o).2, (η o).2))) <$> (Σ1 ∪ ΣC) !! o.
  Proof. intros Ho. rewrite lookup_hview, <-(lookup_hifc q1.1) by done. rewrite E1. apply lookup_tkmenv_ofk. Qed.
  Local Lemma ifc2 o : ech o ∉ q2.1 →
    Relation.hview Ξ2 !! o = (λ e : sty * point, (e, ((η o).2, (η o).2))) <$> (Σ2 ∪ senv_dual ΣC) !! o.
  Proof. intros Ho. rewrite lookup_hview, <-(lookup_hifc q2.1) by done. rewrite E2. apply lookup_tkmenv_ofk. Qed.

  Local Lemma dchC o : o ∈ dom (senv_dual ΣC) → ech o ∈ chans_of ΣC.
  Proof.
    intros Ho. apply elem_of_dom in Ho as [y Hy]. apply senv_dual_lookup_inv in Hy as (S & x & Hy & _).
    rewrite <-(ech_edual o). apply elem_of_chans_of'. by eapply elem_of_dom_2.
  Qed.

  Lemma comp_ifc : hifc (q1.1 ∪ q2.1 ∪ chans_of ΣC) (Ξ1 ∪ Ξ2) = tkmenv (tenv_ofk η (Σ1 ∪ Σ2)).
  Proof.
    apply map_eq. intros o. rewrite lookup_tkmenv_ofk.
    destruct (decide (ech o ∈ q1.1 ∪ q2.1 ∪ chans_of ΣC)) as [Hc|Hc].
    - rewrite (proj2 (lookup_hifc_None _ _ o)) by (left; done).
      destruct ((Σ1 ∪ Σ2) !! o) eqn:L; [|done]. exfalso. apply elem_of_dom_2 in L. rewrite dom_union_L in L.
      apply elem_of_union in L as [L|L]; apply elem_of_chans_of' in L; clear -Hc L H12 H1C H2C HC1 HC2 HD1 HD2; set_solver.
    - rewrite lookup_hifc by done. rewrite lookup_union.
      assert (ech o ∉ q1.1 ∧ ech o ∉ q2.1 ∧ ech o ∉ chans_of ΣC) as (N1 & N2 & NK) by set_solver.
      pose proof (ifc1 o N1) as I1. pose proof (ifc2 o N2) as I2. unfold Relation.hview in I1, I2. rewrite lookup_fmap in I1, I2.
      assert (ΣC !! o = None) as C0 by (apply not_elem_of_dom; intros D; apply NK; by apply elem_of_chans_of').
      assert (senv_dual ΣC !! o = None) as D0 by (apply not_elem_of_dom; intros D; apply NK; by apply dchC).
      rewrite lookup_union, C0 in I1. rewrite lookup_union, D0 in I2.
      rewrite lookup_union.
      destruct (Ξ1 !! o) as [he1|] eqn:L1, (Ξ2 !! o) as [he2|] eqn:L2.
      + exfalso. apply (Hd o); by eapply elem_of_dom_2.
      + simpl in I1 |- *. destruct (Σ1 !! o) as [y1|] eqn:S1; [|by destruct (Σ2 !! o)]. simpl in I1.
        destruct (Σ2 !! o) eqn:S2; [|done]. exfalso. apply elem_of_dom_2 in S1, S2.
        apply elem_of_chans_of' in S1, S2. clear -S1 S2 H12. set_solver.
      + simpl in I2 |- *. destruct (Σ1 !! o) as [y1|] eqn:S1.
        * exfalso. destruct (Σ2 !! o) eqn:S2; [|simpl in I1; done]. apply elem_of_dom_2 in S1, S2.
          apply elem_of_chans_of' in S1, S2. clear -S1 S2 H12. set_solver.
        * simpl in I1. destruct (Σ2 !! o); simpl in I2 |- *; done.
      + simpl in I1, I2 |- *. destruct (Σ1 !! o); [done|]. by destruct (Σ2 !! o).
  Qed.

  Lemma comp_hcut : (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
    hcut (Some N) (chans_of ΣC) Ξ1 Ξ2.
  Proof.
    intros Hts o he he' Ho L1 L2.
    assert (ech o ∉ q1.1) as N1 by (clear -Ho HC1; set_solver).
    assert (ech o ∉ q2.1) as N2 by (rewrite <-(ech_edual o) in Ho; clear -Ho HC2; rewrite ech_edual in Ho; set_solver).
    pose proof (ifc1 o N1) as I1. assert (ech (edual o) ∉ q2.1) as N2' by (by rewrite ech_edual).
    pose proof (ifc2 (edual o) N2') as I2. unfold Relation.hview in I1, I2. rewrite lookup_fmap, L1 in I1. rewrite lookup_fmap, L2 in I2.
    simpl in I1, I2. rewrite lookup_union in I1, I2.
    assert (Σ1 !! o = None) as S1.
    { apply not_elem_of_dom. intros D. apply elem_of_chans_of' in D. clear -D Ho H1C. set_solver. }
    assert (Σ2 !! edual o = None) as S2.
    { apply not_elem_of_dom. intros D. apply elem_of_chans_of' in D. rewrite ech_edual in D. clear -D Ho H2C. set_solver. }
    rewrite S1 in I1. rewrite S2 in I2. simpl in I1, I2.
    destruct (ΣC !! o) as [[S x]|] eqn:C; [|by destruct (senv_dual ΣC !! edual o)].
    rewrite (senv_dual_lookup ΣC o S x C) in I2. simpl in I1, I2.
    injection I1 as E1'. injection I2 as E2'. left. unfold mpair. rewrite E1', E2'. simpl. split.
    + apply Hts. by eapply elem_of_dom_2.
    + apply ssub_refl.
  Qed.
End connect.

(** The rule P-Connect on P_Ξ: both components read at the one ranked
    world R, the threads of the second shifted past those of the first,
    the held ends united ([sem_pm_connect], compat/ConnectP.v). *)
Theorem lf_p_connect N η W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T :
  lf_sems N η W1 (Σ1 ∪ ΣC) (C1, E1) T → lf_sems N η W2 (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit →
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
  (∀ o, o ∈ dom ΣC → (o‾)%cend ∉ dom ΣC) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_sems N η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.
Proof.
  intros H1 H2 Hts Hf H12 H1C H2C HC HC1 HC2 R HR Hr.
  destruct (H1 R ltac:(by eapply wmodels_ext; [apply swext_join_l|]) Hr) as ([C1' M1] & Ξ1 & Eq1 & EI1 & HP1).
  destruct (H2 R ltac:(by eapply wmodels_ext; [apply swext_join_r|]) Hr) as ([C2' M2] & Ξ2 & Eq2 & EI2 & HP2).
  unfold erase in Eq1, Eq2. simpl in *. injection Eq1 as -> <-. injection Eq2 as -> <-.
  set (k := S (max_list (elements (dom M1)))).
  assert (M1 ##ₘ tshift k M2) as HM.
  { apply tshift_disj. intros t Ht. subst k. apply Nat.lt_succ_r, max_list_elem_of_le. by apply elem_of_elements. }
  set (Ξ2' := hrelabel (λ t, t + k) Ξ2).
  assert (∀ n, Pm live (Some (Some N)) n R Ξ2' TUnit (C2, tshift k M2)) as HP2'.
  { intros n. exact (Pm_relabel live (Some (Some N)) n R Ξ2 TUnit C2 M2 (tshift k M2) _ _ (rlb_tshift k M2) (HP2 n)). }
  assert (hifc C2 Ξ2' = tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC))) as EI2' by (unfold Ξ2'; by rewrite hifc_hrelabel).
  pose proof (Pm_hok N (osucc ozero) R Ξ1 T (C1, M1) (olt_succ ozero) (HP1 _)) as Hk1.
  pose proof (Pm_hok N (osucc ozero) R Ξ2' TUnit (C2, tshift k M2) (olt_succ ozero) (HP2' _)) as Hk2.
  assert (mproj (hifc C1 Ξ1) = Σ1 ∪ ΣC) as P1 by (by rewrite EI1, mproj_tkmenv_ofk).
  assert (mproj (hifc C2 Ξ2') = Σ2 ∪ senv_dual ΣC) as P2 by (by rewrite EI2', mproj_tkmenv_ofk).
  assert (dchC : ∀ o, o ∈ dom (senv_dual ΣC) → edual o ∈ dom ΣC).
  { intros o Ho. apply elem_of_dom in Ho as [y Hy]. apply senv_dual_lookup_inv in Hy as (S & x & Hy & _).
    by eapply elem_of_dom_2. }
  assert (dom Ξ1 ## dom Ξ2') as Hd.
  { intros o O1 O2.
    destruct (held_restr_or_ifc C1 Ξ1 o O1) as [A|A], (held_restr_or_ifc C2 Ξ2' o O2) as [B|B]; try rewrite P1 in A; try rewrite P2 in B.
    - clear -A B HC. set_solver.
    - rewrite dom_union_L in B. apply elem_of_union in B as [B|B].
      + apply elem_of_chans_of' in B. clear -A B HC1. set_solver.
      + apply dchC in B. apply elem_of_chans_of' in B. rewrite ech_edual in B. clear -A B HC1. set_solver.
    - rewrite dom_union_L in A. apply elem_of_union in A as [A|A]; apply elem_of_chans_of' in A; clear -A B HC2; set_solver.
    - rewrite !dom_union_L in A, B. apply elem_of_union in A as [A|A], B as [B|B].
      + apply elem_of_chans_of' in A, B. clear -A B H12. set_solver.
      + apply dchC in B. apply elem_of_chans_of' in A, B. rewrite ech_edual in B. clear -A B H1C. set_solver.
      + apply elem_of_chans_of' in A, B. clear -A B H2C. set_solver.
      + apply dchC in B. exact (Hf o A B). }
  assert (C1 ## chans_of Σ1) as HD1.
  { pose proof (hifc_chans C1 Ξ1) as Z. rewrite P1, chans_of_union in Z. clear -Z. set_solver. }
  assert (C2 ## chans_of Σ2) as HD2.
  { pose proof (hifc_chans C2 Ξ2') as Z. rewrite P2, chans_of_union in Z. clear -Z. set_solver. }
  assert (hconn (Some (Some N)) Ξ1 (C1, M1) Ξ2' (C2, tshift k M2) Σ1 ΣC Σ2 (senv_dual ΣC)) as Hm.
  { split_and!; [done|done|done| |].
    - apply conn_of; [rewrite <-P1; exact (hk_ifc Hk1)|rewrite <-P2; exact (hk_ifc Hk2)
        |rewrite <-P1; apply hifc_chans|rewrite <-P2; apply hifc_chans|done..].
    - apply cnt_intro. intros N' E. injection E as <-.
      eapply (comp_hcut N η Σ1 Σ2 ΣC (C1, M1) (C2, tshift k M2) Ξ1 Ξ2'); eassumption. }
  exists (qconn (C1, M1) (C2, tshift k M2) (chans_of ΣC)), (hforget (chans_of ΣC) (Ξ1 ∪ Ξ2')). split_and!.
  - unfold erase, qconn. simpl. by rewrite soup_union_c, soup_tshift by done.
  - unfold qconn. simpl. rewrite hifc_hforget; [|clear; set_solver]. eapply (comp_ifc η Σ1 Σ2 ΣC (C1, M1) (C2, tshift k M2) Ξ1 Ξ2'); eassumption.
  - intros n. exact (sem_pm_connect live (Some (Some N)) n R Ξ1 Ξ2' _ _ Σ1 ΣC Σ2 (senv_dual ΣC) T (hk_tfree Hk1) (HP1 n) (HP2' n) Hm).
Qed.

(** ** P-Term *)

(** The rule P-Term, given the thread in the one relation at mode
    [Some N] at its tickets, at every ranked world R that models the
    static world W and every level ([pm_term_lf], compat/PTermLF5.v). *)
Theorem lf_p_term_gen W N η Σ ΘB C0 t T :
  tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
  (∀ R, wmodels R W → wranked R → ∀ n,
     Em live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  lf_sems N η W Σ (C0, {[+ t +]}) T.
Proof.
  intros Hp Hf HB HΣ Htk Hd Hth R HR Hr.
  exact (pm_term_lf N η R Σ ΘB C0 t T Hp Hf HB HΣ Htk Hd (Hth R HR Hr)).
Qed.

(** The rule P-Term at Some N from the typing derivation: the thread is
    in the one relation at every level of every model of W, every end at
    its tickets ([lf_thread], relation/MFund.v). *)
Theorem lf_p_term (EM : excluded_middle) W N η Σ ΘB C0 t T c :
  sworld_wf W → tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
  tenv_ofk η Σ ∪ ΘB ; hc_empty ; [] ⊢^(∅, None) _{W,(Some N)} t : T ▷ c →
  lf_sems N η W Σ (C0, {[+ t +]}) T.
Proof.
  intros HW Hp Hf HB HΣ Htk Hd Hty.
  apply (lf_p_term_gen W N η Σ ΘB C0 t T); try done.
  intros R HR _ n. exact (lf_thread EM W R N _ t T c HW Hty HR n).
Qed.

(** ** Adequacy at a static world

    A closed component at a well-founded static world is lock free: the
    rank function of its order gives the ranked world to start from, and
    P_Ξ at the empty interface gives lock freedom ([plf_adequacy],
    lockfree/PAdequacy.v). *)
Theorem lf_sems_adequacy (EM : excluded_middle) (FC : functional_choice) N η W p T :
  sworld_wf W → swf W → lf_sems N η W ∅ p T → lock_free p.
Proof.
  intros Hwf HW Hs. destruct (wmodels_exists W Hwf HW) as (R & Hr & HR).
  destruct (Hs R HR Hr) as (q & Ξ & <- & EI & HP).
  apply (plf_adequacy EM FC N T R Ξ q Hr); [|exact HP].
  rewrite EI. apply map_eq. intros o. rewrite lookup_tkmenv_ofk. by rewrite !lookup_empty.
Qed.

(** Two closed components over a cut, each at its own static world, are
    lock free when the two worlds are well-founded together at their
    shared constants. *)
Theorem lf_connect_adequacy (EM : excluded_middle) (FC : functional_choice) N η W1 W2 ΣC C1 C2 E1 E2 T :
  lf_sems N η W1 ΣC (C1, E1) T → lf_sems N η W2 (senv_dual ΣC) (C2, E2) TUnit →
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
  (∀ o, o ∈ dom ΣC → (o‾)%cend ∉ dom ΣC) →
  C1 ## C2 → C1 ## chans_of ΣC → C2 ## chans_of ΣC →
  sworld_wf W1 → sworld_wf W2 → swf W1 → swf W2 →
  swf (swrestrict W1 (swshared W1 W2) ⊔ swrestrict W2 (swshared W1 W2)) →
  lock_free (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2).
Proof.
  intros H1 H2 Hts Hf HC HC1 HC2 Hw1 Hw2 HS1 HS2 HS.
  destruct (join_models W1 W2 Hw1 Hw2 HS1 HS2 HS) as (R & Hr & HR).
  pose proof (lf_p_connect N η W1 W2 ∅ ∅ ΣC C1 C2 E1 E2 T) as Hc.
  assert (chans_of (∅ : senv) = ∅) as E0 by (unfold chans_of; by rewrite dom_empty_L, set_map_empty).
  rewrite E0, !(left_id_L ∅ (∪)) in Hc.
  destruct (Hc H1 H2 Hts ltac:(done) ltac:(set_solver) ltac:(set_solver) ltac:(set_solver) HC ltac:(set_solver) ltac:(set_solver) R HR Hr)
    as (q & Ξ & <- & EI & HP).
  apply (plf_adequacy EM FC N T R Ξ q Hr); [|exact HP].
  rewrite EI. apply map_eq. intros o. rewrite lookup_tkmenv_ofk. by rewrite !lookup_empty.
Qed.

(** ** One closed thread

    A closed thread of primitive type, typed at a finite N, is
    lock free, under excluded middle and functional choice. *)
Theorem lf_soundness_source (EM : excluded_middle) (FC : functional_choice) W N t T c :
  sworld_wf W → swf W → tfree T →
  ∅ ; hc_empty ; [] ⊢^(∅, None) _{W,(Some N)} t : T ▷ c →
  lock_free (∅, {[+ t +]}).
Proof.
  intros Hwf HW Hp Hty.
  assert (tenv_ofk (khalf (Some N)) ∅ ∪ ∅ = (∅ : tenv)) as E.
  { rewrite map_union_empty. apply map_eq. intros o. by rewrite lookup_tenv_ofk, !lookup_empty. }
  rewrite <-E in Hty.
  assert (∀ o, o ∈ dom (∅ : tenv) ↔ ech o ∈ (∅ : gset chan)) as HB by (intros o; rewrite dom_empty_L; set_solver).
  apply (lf_sems_adequacy EM FC N (khalf (Some N)) W _ T Hwf HW).
  exact (lf_p_term EM W N (khalf (Some N)) ∅ ∅ ∅ t T c Hwf Hp pfree_empty HB ltac:(set_solver) ltac:(set_solver) ltac:(set_solver) Hty).
Qed.
