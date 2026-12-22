(** * The lock-free judgment and its composition rules (P_Ξ)

    [lf_semx η R Σ q T]: at every level the configuration q with named
    threads is in P at mode [Some (Some tt)] at the ranked world R, with
    held ends Ξ whose interface is Σ at the tickets of η. [lf_sems η W]
    reads it at every ranked world that models the static world W. Its
    rules:

      lf_p_term    : the premises of P-Term, pfree Σ, a thread in E
                     ⟹ lf_sems η W Σ (C0, {i ↦ t}) T
      lf_p_connect : lf_sems η W1 (Σ1 ∪ ΣC) (C1, M1) T,
                     lf_sems η W2 (Σ2 ∪ Σ̄C) (C2, M2) ∗, M1 ##ₘ M2,
                     the channel and ticket premises of P-Connect
                     ⟹ lf_sems η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ C(ΣC), M1 ∪ M2) T
      lf_p_connect_sub : the same with Σ̄C replaced by any ΣD that holds
                     each dual end at a supertype of the dual protocol
                     ([cut_sub])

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
From GV Require relation.ExProp.

(** ** Liftings at an interface *)

Lemma soup_lift1 η W Σ T a q n :
  SoupK η W n Σ T a → erase q = erase (s_q a) →
  ∃ a', s_q a' = q ∧ s_W a' = s_W a ∧ SoupK η W n Σ T a'.
Proof.
  destruct a as [[C1 M1] K Wa], q as [C2 M2]. intros Hs Hq. unfold erase in Hq. simpl in Hq.
  injection Hq as -> HM. destruct (relabel_map M1 M2 (eq_sym HM)) as (f & g & H1 & H2).
  exists (LFState (C1, M2) (krelabel f K) Wa). split; [done|]. split; [done|].
  destruct Hs as (HW & A & U & Hsi). split; [done|]. exists A, (U ∘ g).
  exact (soup_relabel _ _ _ _ _ _ M1 M2 _ _ _ _ _ f g H1 H2 Hsi).
Qed.

Lemma soup_lift η W Σ T a q :
  (∀ n, SoupK η W n Σ T a) → erase q = erase (s_q a) →
  ∃ a', s_q a' = q ∧ ∀ n, SoupK η W n Σ T a'.
Proof.
  destruct a as [[C1 M1] K Wa], q as [C2 M2]. intros Hs Hq. unfold erase in Hq. simpl in Hq.
  injection Hq as -> HM. destruct (relabel_map M1 M2 (eq_sym HM)) as (f & g & H1 & H2).
  exists (LFState (C1, M2) (krelabel f K) Wa). split; [done|]. intros n.
  destruct (Hs n) as (HW & A & U & Hsi). split; [done|]. exists A, (U ∘ g).
  exact (soup_relabel _ _ _ _ _ _ M1 M2 _ _ _ _ _ f g H1 H2 Hsi).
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

(** A soup with one thread is a configuration with one named thread,
    and a split soup is a split configuration. *)
Lemma soup_empty_inv M : soup M = ∅ → M = ∅.
Proof.
  intros H. apply map_eq. intros i. rewrite lookup_empty.
  destruct (M !! i) as [e|] eqn:E; [|done]. exfalso.
  assert (e ∈ soup M) as He by (apply elem_of_soup; by exists i).
  rewrite H in He. multiset_solver.
Qed.

Lemma soup_one_inv M t : soup M = {[+ t +]} → ∃ i, M = {[i := t]}.
Proof.
  intros H. destruct (soup_extract M ∅ t) as (i & Hi & Hd); [by rewrite (left_id_L ∅ (⊎))|].
  exists i. apply soup_empty_inv in Hd. rewrite <-(insert_delete_id M i t Hi), Hd. by rewrite insert_empty.
Qed.

Lemma soup_split M E1 E2 :
  soup M = E1 ⊎ E2 → ∃ M1 M2, M = M1 ∪ M2 ∧ M1 ##ₘ M2 ∧ soup M1 = E1 ∧ soup M2 = E2.
Proof.
  revert E1 E2. induction M as [|i e M Hi IH] using map_ind; intros E1 E2 H.
  - rewrite soup_empty in H. exists ∅, ∅. rewrite map_union_empty, soup_empty.
    split_and!; [done|apply map_disjoint_empty_l|multiset_solver|multiset_solver].
  - rewrite soup_insert in H by done.
    assert (e ∈ E1 ⊎ E2) as He by (rewrite <-H; multiset_solver).
    apply gmultiset_elem_of_disj_union in He as [He|He].
    + destruct (IH (E1 ∖ {[+ e +]}) E2) as (M1 & M2 & -> & Hd & H1 & H2); [multiset_solver|].
      apply lookup_union_None in Hi as [Hi1 Hi2].
      exists (<[i := e]> M1), M2. split_and!.
      * by rewrite insert_union_l.
      * by apply map_disjoint_insert_l.
      * rewrite soup_insert, H1 by done. multiset_solver.
      * done.
    + destruct (IH E1 (E2 ∖ {[+ e +]})) as (M1 & M2 & -> & Hd & H1 & H2); [multiset_solver|].
      apply lookup_union_None in Hi as [Hi1 Hi2].
      exists M1, (<[i := e]> M2). split_and!.
      * by rewrite insert_union_r.
      * by apply map_disjoint_insert_r.
      * done.
      * rewrite soup_insert, H2 by done. multiset_solver.
Qed.

Lemma erase_two C i j e f : i ≠ j → erase (C, {[i := e]} ∪ {[j := f]}) = (C, {[+ e +]} ⊎ {[+ f +]}).
Proof.
  intros Hij. unfold erase. simpl. rewrite soup_union_c, !soup_one; [done|].
  apply map_disjoint_singleton_l. by rewrite lookup_singleton_ne.
Qed.

(** ** P-Connect and P-Join *)

Theorem lf_soup_connect η W Σ1 Σ2 ΣC C1 C2 E1 E2 T :
  lf_semk η W (Σ1 ∪ ΣC) (C1, E1) T →
  (∀ W', wext W W' → lf_semk η W' (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit) →
  (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
  (∀ o, o ∈ dom ΣC → edual o ∉ dom ΣC) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_semk η W (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.
Proof.
  intros Hl1 Hl2 Hts Hf H12 H1C H2C HC HC1 HC2 n.
  destruct (Hl1 n) as ([[C1' M1] K1 V1] & He1 & Hs1).
  unfold erase in He1. simpl in He1. injection He1 as -> <-.
  destruct Hs1 as (HV1 & A1 & U1 & H1). simpl in HV1, H1.
  set (k := S (max_list (elements (dom M1)))).
  destruct (Hl2 V1 HV1 n) as ([[C2' M2'] K2' V2] & He2 & Hs2).
  unfold erase in He2. simpl in He2. injection He2 as -> <-.
  destruct (soup_lift1 η V1 _ TUnit _ (C2, tshift k M2') n Hs2) as ([[C2'' M2] K2 V2'] & Hq & HWq & Hs2');
    [unfold erase; simpl; by rewrite soup_tshift|].
  simpl in Hq, HWq. injection Hq as -> ->. subst V2'.
  destruct Hs2' as (HV2 & A2 & U2 & H2). simpl in HV2, H2.
  assert (M1 ##ₘ tshift k M2') as HM.
  { apply tshift_disj. intros t Ht. subst k. apply Nat.lt_succ_r, max_list_elem_of_le.
    by apply elem_of_elements. }
  exists (LFState (C1 ∪ C2 ∪ chans_of ΣC, M1 ∪ tshift k M2') (K1 ∪ K2) V2). split.
  - unfold erase. simpl. by rewrite soup_union_c, soup_tshift.
  - split; [simpl; by eapply wext_trans|]. eexists _, _.
    eapply soup_connect; [exact (soup_invk_mono _ _ _ _ _ _ _ _ _ HV2 H1)|exact H2|exact Hts|done..].
Qed.


(** The composite world: the join is ranked by its own order, which is
    well-founded when the two sides are and their restrictions to the
    shared constants are together ([wf_join_iff]). *)
Lemma join_models W1 W2 :
  swf W1 → swf W2 →
  swf (swrestrict W1 (swshared W1 W2) ⊔ swrestrict W2 (swshared W1 W2)) →
  ∃ R, wranked R ∧ wmodels R (W1 ⊔ W2).
Proof.
  intros HS1 HS2 HS. apply wmodels_exists.
  by apply (wf_join_iff W1 W2).
Qed.

(** ** P-Term *)

Theorem lf_soup_term η W Σ ΘB C0 t T :
  tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → tfin (Some tt) (η o).2) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tnew (Some tt) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m'.1 m')) →
  (∀ n, Em live (Some (Some tt)) n W (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  lf_semk η W Σ (C0, {[+ t +]}) T.
Proof.
  intros Hp HB HΣ Htk Hd He n. exists (LFState (C0, {[0 := t]}) (kterm (tenv_ofk η Σ ∪ ΘB)) W).
  split.
  - unfold erase. simpl. by rewrite <-insert_empty, soup_insert, soup_empty, (left_id_L ∅ (⊎)).
  - split; [apply wext_refl|]. eexists _, _. by apply soup_term.
Qed.


(** ** The judgment: P_Ξ at a ranked world

    [lf_semx η R Σ q T]: at every level n the configuration q, whose
    threads carry names, is in P at mode [Some N] with held ends Ξ whose
    interface is Σ at the tickets of η. Ξ may depend on n. Under excluded
    middle and functional choice one Ξ serves every level
    ([lf_semx_uniform]). [lf_sems η W] reads it at every ranked world
    that models the static world W. The soup (soup/Soup.v) is no longer
    the judgment. It stays the engine of the closed results of
    soup/LFAdequacy.v. *)
Definition lf_semx (η : iann) (R : world) (Σ : senv) (q : config) (T : ty) : Prop :=
  ∀ n, ∃ Ξ, hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ Pm live (Some (Some tt)) n R Ξ T q.

Definition lf_sems (η : iann) (W : sworld) (Σ : senv) (q : config) (T : ty) : Prop :=
  ∀ R, wmodels R W → wranked R → lf_semx η R Σ q T.

Lemma lf_semx_intro η R Σ q T Ξ :
  hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) → (∀ n, Pm live (Some (Some tt)) n R Ξ T q) → lf_semx η R Σ q T.
Proof. intros E HP n. exists Ξ. split; [exact E|apply HP]. Qed.

(** One Ξ for every level, by [exist_prop]: P is downward closed in the
    level ([Pm_down]). *)
Lemma lf_semx_uniform (EM : excluded_middle) (FC : functional_choice) η R Σ q T :
  lf_semx η R Σ q T → ∃ Ξ, hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ ∀ n, Pm live (Some (Some tt)) n R Ξ T q.
Proof.
  intros H.
  destruct (ExProp.exist_prop EM FC held (λ Ξ n, hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ Pm live (Some (Some tt)) n R Ξ T q))
    as [Ξ HΞ].
  - intros Ξ a b Hab [E HP]. split; [exact E|]. exact (Pm_down live (Some (Some tt)) a b R Ξ T q Hab HP).
  - exact H.
  - exists Ξ. split; [exact (proj1 (HΞ ozero))|]. intros n. exact (proj2 (HΞ n)).
Qed.

Lemma lookup_tkmenv_ofk η Σ o :
  tkmenv (tenv_ofk η Σ) !! o = (λ e : sty * point, (e, ((η o).2.1, (η o).2))) <$> Σ !! o.
Proof. unfold tkmenv. rewrite lookup_fmap, lookup_tenv_ofk. by destruct (Σ !! o) as [[S x]|]. Qed.

Lemma mproj_tkmenv_ofk η Σ : mproj (tkmenv (tenv_ofk η Σ)) = Σ.
Proof. apply map_eq. intros o. rewrite lookup_mproj, lookup_tkmenv_ofk. by destruct (Σ !! o). Qed.

Lemma Pm_hok n R Ξ T q : olt ozero n → Pm live (Some (Some tt)) n R Ξ T q → Relation.hok T q Ξ.
Proof.
  intros Hn HP. destruct (Pm_clauses live (Some (Some tt)) n R Ξ T q Hn HP R (wext_refl R)) as (_ & _ & H & _).
  exact H.
Qed.

(** ** A cut up to subtyping ([cut_sub], compat/Connect.v) *)

Lemma cut_sub_dual ΣC : cut_sub ΣC (senv_dual ΣC).
Proof.
  split; [intros o; apply dom_senv_dual|].
  intros o S x H. exists (dual S). split; [by apply senv_dual_lookup|apply ssub_refl].
Qed.

Lemma conn_of_cut Σ1 Σ2 ΣC ΣD C1 C2 :
  cut_dual ΣC ΣD → pfree (Σ1 ∪ ΣC) → pfree (Σ2 ∪ ΣD) →
  C1 ## chans_of (Σ1 ∪ ΣC) → C2 ## chans_of (Σ2 ∪ ΣD) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  conn Σ1 ΣC C1 Σ2 ΣD C2.
Proof.
  intros Hcut F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2.
  pose proof (cut_dual_chans _ _ Hcut) as ED.
  pose proof (chans_disj_map _ _ H1C) as D1.
  assert (Σ2 ##ₘ ΣD) as D2 by (apply chans_disj_map; by rewrite ED).
  rewrite chans_of_union in K1, K2. rewrite ED in K2.
  constructor; try done.
  - eapply pfree_sub'; [|exact F1]. rewrite dom_union_L. set_solver.
  - eapply pfree_sub'; [|exact F2]. rewrite dom_union_L. set_solver.
  - exact (pfree_union_r _ _ F1).
  - clear -K1 HC1. set_solver.
  - clear -K2 HC2. set_solver.
Qed.

Section connect.
  Context (η : iann) (Σ1 Σ2 ΣC ΣD : senv) (q1 q2 : config) (Ξ1 Ξ2 : held).
  Context (Hcs : cut_sub ΣC ΣD).
  Context (E1 : hifc q1.1 Ξ1 = tkmenv (tenv_ofk η (Σ1 ∪ ΣC))).
  Context (E2 : hifc q2.1 Ξ2 = tkmenv (tenv_ofk η (Σ2 ∪ ΣD))).
  Context (Hd : dom Ξ1 ## dom Ξ2).
  Context (H12 : chans_of Σ1 ## chans_of Σ2) (H1C : chans_of Σ1 ## chans_of ΣC) (H2C : chans_of Σ2 ## chans_of ΣC).
  Context (HC : q1.1 ## q2.1) (HC1 : q1.1 ## chans_of Σ2 ∪ chans_of ΣC) (HC2 : q2.1 ## chans_of Σ1 ∪ chans_of ΣC).
  Context (HD1 : q1.1 ## chans_of Σ1) (HD2 : q2.1 ## chans_of Σ2).

  Local Lemma ifc1 o : ech o ∉ q1.1 → Relation.hview Ξ1 !! o = (λ e : sty * point, (e, ((η o).2.1, (η o).2))) <$> (Σ1 ∪ ΣC) !! o.
  Proof. intros Ho. rewrite lookup_hview, <-(lookup_hifc q1.1) by done. rewrite E1. apply lookup_tkmenv_ofk. Qed.
  Local Lemma ifc2 o : ech o ∉ q2.1 →
    Relation.hview Ξ2 !! o = (λ e : sty * point, (e, ((η o).2.1, (η o).2))) <$> (Σ2 ∪ ΣD) !! o.
  Proof. intros Ho. rewrite lookup_hview, <-(lookup_hifc q2.1) by done. rewrite E2. apply lookup_tkmenv_ofk. Qed.

  Local Lemma dchC o : o ∈ dom ΣD → ech o ∈ chans_of ΣC.
  Proof.
    intros Ho. apply (proj1 Hcs) in Ho.
    rewrite <-(ech_edual o). by apply elem_of_chans_of'.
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
      assert (ΣD !! o = None) as D0 by (apply not_elem_of_dom; intros D; apply NK; by apply dchC).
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

  Lemma comp_hcut : (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
    hcut (chans_of ΣC) Ξ1 Ξ2.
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
    destruct (ΣC !! o) as [[S x]|] eqn:C; [|by destruct (ΣD !! edual o)].
    destruct (proj2 Hcs o S x C) as (S' & LD & Hsub).
    rewrite LD in I2. simpl in I1, I2.
    injection I1 as E1'. injection I2 as E2'. left. unfold mpair. rewrite E1', E2'. simpl. split.
    + apply Hts. by eapply elem_of_dom_2.
    + exact Hsub.
  Qed.
End connect.

(** The rule P-Connect on P_Ξ: both components read at the one ranked
    world R, their thread names disjoint, the held ends united
    ([sem_pm_connect], compat/ConnectP.v). Ξ at level n comes from level
    n + 1, which gives the facts of [hok] ([Pm_hok]). The interface of
    held ends holds no dual pair ([hk_ifc]), so the cut ΣC holds none
    and the theorem asks no [pfree]. *)
Theorem lf_p_connect_sub η W1 W2 Σ1 Σ2 ΣC ΣD C1 C2 M1 M2 T :
  cut_sub ΣC ΣD →
  lf_sems η W1 (Σ1 ∪ ΣC) (C1, M1) T → lf_sems η W2 (Σ2 ∪ ΣD) (C2, M2) TUnit → M1 ##ₘ M2 →
  (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_sems η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, M1 ∪ M2) T.
Proof.
  intros Hcs H1 H2 HM Hts H12 H1C H2C HC HC1 HC2 R HR Hr n.
  destruct (H1 R ltac:(by eapply wmodels_ext; [apply swext_join_l|]) Hr (osucc n)) as (Ξ1 & EI1 & HS1).
  destruct (H2 R ltac:(by eapply wmodels_ext; [apply swext_join_r|]) Hr (osucc n)) as (Ξ2' & EI2' & HS2).
  simpl in EI1, EI2'.
  assert (olt ozero (osucc n)) as H0 by exact (proj2 (ole_succ_succ ozero n) I).
  pose proof (Pm_hok (osucc n) R Ξ1 T (C1, M1) H0 HS1) as Hk1.
  pose proof (Pm_hok (osucc n) R Ξ2' TUnit (C2, M2) H0 HS2) as Hk2.
  pose proof (Pm_down live (Some (Some tt)) n (osucc n) R Ξ1 T (C1, M1) (olt_ole _ _ (olt_succ n)) HS1) as HP1.
  pose proof (Pm_down live (Some (Some tt)) n (osucc n) R Ξ2' TUnit (C2, M2) (olt_ole _ _ (olt_succ n)) HS2) as HP2.
  assert (mproj (hifc C1 Ξ1) = Σ1 ∪ ΣC) as P1 by (by rewrite EI1, mproj_tkmenv_ofk).
  assert (mproj (hifc C2 Ξ2') = Σ2 ∪ ΣD) as P2 by (by rewrite EI2', mproj_tkmenv_ofk).
  assert (dchC : ∀ o, o ∈ dom ΣD → edual o ∈ dom ΣC) by (intros o; apply (proj1 Hcs)).
  assert (Hf : ∀ o, o ∈ dom ΣC → edual o ∉ dom ΣC).
  { intros o Ho Ho'. assert (pfree (Σ1 ∪ ΣC)) as Z by (rewrite <-P1; exact (hk_ifc Hk1)).
    apply (Z o); rewrite dom_union_L; set_solver. }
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
  assert (hconn (Some (Some tt)) Ξ1 (C1, M1) Ξ2' (C2, M2) Σ1 ΣC Σ2 ΣD) as Hm.
  { split_and!; [done|done|done| |].
    - apply conn_of_cut; [exact (cut_sub_cut _ _ Hcs)|rewrite <-P1; exact (hk_ifc Hk1)|rewrite <-P2; exact (hk_ifc Hk2)
        |rewrite <-P1; apply hifc_chans|rewrite <-P2; apply hifc_chans|done..].
    - apply cnt_intro. intros N' E. injection E as <-.
      eapply (comp_hcut η Σ1 Σ2 ΣC ΣD (C1, M1) (C2, M2) Ξ1 Ξ2'); eassumption. }
  exists (hforget (chans_of ΣC) (Ξ1 ∪ Ξ2')). split.
  - simpl. rewrite hifc_hforget; [|clear; set_solver]. eapply (comp_ifc η Σ1 Σ2 ΣC ΣD (C1, M1) (C2, M2) Ξ1 Ξ2'); eassumption.
  - exact (sem_pm_connect live (Some (Some tt)) n R Ξ1 Ξ2' _ _ Σ1 ΣC Σ2 ΣD T (hk_tfree Hk1) HP1 HP2 Hm).
Qed.

(** The exact cut Σ̄C. *)
Theorem lf_p_connect η W1 W2 Σ1 Σ2 ΣC C1 C2 M1 M2 T :
  lf_sems η W1 (Σ1 ∪ ΣC) (C1, M1) T → lf_sems η W2 (Σ2 ∪ senv_dual ΣC) (C2, M2) TUnit → M1 ##ₘ M2 →
  (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_sems η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, M1 ∪ M2) T.
Proof. intros H1 H2. exact (lf_p_connect_sub η W1 W2 Σ1 Σ2 ΣC (senv_dual ΣC) C1 C2 M1 M2 T (cut_sub_dual ΣC) H1 H2). Qed.

(** ** P-Term *)

(** The rule P-Term, given the thread in the one relation at mode
    [Some N] at its tickets, at every ranked world R that models the
    static world W and every level, the thread at any name i
    ([pm_term_lf], compat/PTermLF5.v). *)
Theorem lf_p_term_gen W η Σ ΘB C0 t T i :
  tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → tfin (Some tt) (η o).2) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tnew (Some tt) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m'.1 m')) →
  (∀ R, wmodels R W → wranked R → ∀ n,
     Em live (Some (Some tt)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  lf_sems η W Σ (C0, {[i := t]}) T.
Proof.
  intros Hp Hf HB HΣ Htk Hd Hth R HR Hr.
  destruct (pm_term_lf η R Σ ΘB C0 t T Hp Hf HB HΣ Htk Hd (Hth R HR Hr) i) as (Ξ & EI & HP).
  exact (lf_semx_intro η R Σ (C0, {[i := t]}) T Ξ EI HP).
Qed.

(** The rule P-Term at Some N from the typing derivation: the thread is
    in the one relation at every level of every model of W, every end at
    its tickets ([lf_thread], relation/MFund.v). *)
Theorem lf_p_term_i (EM : excluded_middle) W η Σ ΘB C0 t T c i :
  tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → tfin (Some tt) (η o).2) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tnew (Some tt) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m'.1 m')) →
  ityped W (Some tt) (tenv_ofk η Σ ∪ ΘB) t T c →
  lf_sems η W Σ (C0, {[i := t]}) T.
Proof.
  intros Hp Hf HB HΣ Htk Hd Hty.
  apply (lf_p_term_gen W η Σ ΘB C0 t T i); try done.
  intros R HR _ n. exact (lf_thread_inst EM W R _ t T c Hty HR n).
Qed.

(** The earlier P-Term at Some N, over the ends of the thread. *)
Theorem lf_p_term (EM : excluded_middle) W η Σ ΘB C0 t T c i :
  tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → tfin (Some tt) (η o).2) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tnew (Some tt) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m'.1 m')) →
  tenv_ofk η Σ ∪ ΘB ; hc_empty ; [] ⊢^(∅, None) _{W,(Some tt)} t : T ▷ c →
  lf_sems η W Σ (C0, {[i := t]}) T.
Proof.
  intros Hp Hf HB HΣ Htk Hd Hty.
  apply (lf_p_term_gen W η Σ ΘB C0 t T i); try done.
  intros R HR _ n. exact (lf_thread EM W R _ t T c Hty HR n).
Qed.

(** ** Adequacy at a static world

    A closed component at a well-founded static world is lock free: the
    rank function of its order gives the ranked world to start from, one
    Ξ serves every level ([lf_semx_uniform]), and P_Ξ at the empty
    interface gives lock freedom ([plf_adequacy], lockfree/PAdequacy.v). *)
Theorem lf_sems_adequacy (EM : excluded_middle) (FC : functional_choice) η W q T :
  swf W → lf_sems η W ∅ q T → lock_free (erase q).
Proof.
  intros HW Hs. destruct (wmodels_exists W HW) as (R & Hr & HR).
  destruct (lf_semx_uniform EM FC η R ∅ q T (Hs R HR Hr)) as (Ξ & EI & HP).
  apply (plf_adequacy EM FC T R Ξ q Hr); [|exact HP].
  rewrite EI. apply map_eq. intros o. rewrite lookup_tkmenv_ofk. by rewrite !lookup_empty.
Qed.

(** Two closed components over a cut, each at its own static world, are
    lock free when the two worlds are well-founded together at their
    shared constants. *)
Theorem lf_connect_adequacy (EM : excluded_middle) (FC : functional_choice) η W1 W2 ΣC C1 C2 M1 M2 T :
  lf_sems η W1 ΣC (C1, M1) T → lf_sems η W2 (senv_dual ΣC) (C2, M2) TUnit → M1 ##ₘ M2 →
  (∀ o, o ∈ dom ΣC → tpair (η o).2 (η (edual o)).2) →
  C1 ## C2 → C1 ## chans_of ΣC → C2 ## chans_of ΣC →
  swf W1 → swf W2 →
  swf (swrestrict W1 (swshared W1 W2) ⊔ swrestrict W2 (swshared W1 W2)) →
  lock_free (erase (C1 ∪ C2 ∪ chans_of ΣC, M1 ∪ M2)).
Proof.
  intros H1 H2 HM Hts HC HC1 HC2 HS1 HS2 HS.
  destruct (join_models W1 W2 HS1 HS2 HS) as (R & Hr & HR).
  pose proof (lf_p_connect η W1 W2 ∅ ∅ ΣC C1 C2 M1 M2 T) as Hc.
  assert (chans_of (∅ : senv) = ∅) as E0 by (unfold chans_of; by rewrite dom_empty_L, set_map_empty).
  rewrite E0, !(left_id_L ∅ (∪)) in Hc.
  pose proof (Hc H1 H2 HM Hts ltac:(set_solver) ltac:(set_solver) ltac:(set_solver) HC ltac:(set_solver) ltac:(set_solver) R HR Hr) as Hx.
  destruct (lf_semx_uniform EM FC η R ∅ _ T Hx) as (Ξ & EI & HP).
  apply (plf_adequacy EM FC T R Ξ _ Hr); [|exact HP].
  rewrite EI. apply map_eq. intros o. rewrite lookup_tkmenv_ofk. by rewrite !lookup_empty.
Qed.

(** ** One closed thread

    A closed thread of primitive type, typed at a finite N, is
    lock free, under excluded middle and functional choice. *)
Theorem lf_soundness_source (EM : excluded_middle) (FC : functional_choice) W t T c :
  swf W → tfree T →
  ∅ ; hc_empty ; [] ⊢^(∅, None) _{W,(Some tt)} t : T ▷ c →
  lock_free (∅, {[+ t +]}).
Proof.
  intros HW Hp Hty.
  assert (tenv_ofk (khalf None) ∅ ∪ ∅ = (∅ : tenv)) as E.
  { rewrite map_union_empty. apply map_eq. intros o. by rewrite lookup_tenv_ofk, !lookup_empty. }
  rewrite <-E in Hty.
  assert (∀ o, o ∈ dom (∅ : tenv) ↔ ech o ∈ (∅ : gset chan)) as HB by (intros o; rewrite dom_empty_L; set_solver).
  rewrite <-(erase_one ∅ 0 t). apply (lf_sems_adequacy EM FC (khalf None) W _ T HW).
  exact (lf_p_term EM W (khalf None) ∅ ∅ ∅ t T c 0 Hp pfree_empty HB ltac:(set_solver) ltac:(set_solver) ltac:(set_solver) Hty).
Qed.
