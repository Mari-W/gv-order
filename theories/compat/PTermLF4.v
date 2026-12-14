(** * P-Term at mode [Some N], the induction

    The induction over the steps of cost 0 of E, closed under renaming
    ([Em_ind_ren]), inside a strong induction on the level. A spawn splits
    the environment of the thread by O-Spawn: the channels with one end on
    each side are the cut of P-Connect, which composes the parent at
    thread i with the child at thread j at mode [Some N]
    ([sem_pm_connect]); the cut pairs come from the invariant [pth]. *)

From GV Require Export compat.PTermLF3.

(** Forgetting the restricted channels of two components with disjoint ends. *)
Lemma hforget_union_split K1 K2 (A B : held) : dom A ## dom B → (∀ k, k ∈ dom A → ech k ∉ K2) →
  (∀ k, k ∈ dom B → ech k ∉ K1) → hforget K1 A ∪ hforget K2 B = hforget (K1 ∪ K2) (A ∪ B).
Proof.
  intros Hd HA HB. apply map_eq. intros k. rewrite lookup_union, !lookup_hforget, lookup_union.
  destruct (A !! k) as [a|] eqn:EA, (B !! k) as [b|] eqn:EB; simpl.
  - exfalso. apply (Hd k); by eapply elem_of_dom_2.
  - pose proof (HA k (elem_of_dom_2 _ _ _ EA)) as N2. repeat case_decide; simpl; first [done|exfalso; set_solver].
  - pose proof (HB k (elem_of_dom_2 _ _ _ EB)) as N1. repeat case_decide; simpl; first [done|exfalso; set_solver].
  - done.
Qed.

Section node.
  Context (κ : ctable).
  Local Abbreviation NN := (Some tt : mode).
  Local Abbreviation cm := (Some NN : option mode).
  Context (n : Ix).

  Definition ΦtL : merel := λ W Θ T F d e, F = ∅ → d = None → tfree T → ∀ i C, pth C Θ →
    Pm κ cm n W (hforget C (tag i Θ)) T (C, {[i := e]}).
  Definition XtL : merel := λ W Θ T F d e, Em κ cm n W Θ T F d e ∧ Φren ΦtL W Θ T F d e.

  Lemma XtL_ren : merel_ren XtL.
  Proof.
    intros W Θ T F d e h Hk [H1 H2]. split; [by apply Em_rename|].
    intros g Hg. rewrite gren_gren by done. rewrite emap_emap. apply H2.
    apply (kinj_compose g h Θ (mren h Θ)); [by apply gren_renk|done|done].
  Qed.

  Lemma XtL_P W Θ T e i C : tfree T → pth C Θ → XtL W Θ T ∅ None e →
    Pm κ cm n W (hforget C (tag i Θ)) T (C, {[i := e]}).
  Proof.
    intros HT Hp [_ H]. pose proof (H id (kinj_id Θ)) as H'. rewrite mren_id_map, emap_id in H'.
    exact (H' eq_refl eq_refl HT i C Hp).
  Qed.

  Lemma XtL_E W Θ T F d e : MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) XtL W Θ T F d e → Em κ cm n W Θ T F d e.
  Proof. intros Hb. apply Em_iff. revert Hb. apply MEbody_mapX. by intros ? ? ? ? ? ? [? _]. Qed.

  Context (IH : ∀ j, olt j n → PTermLF κ j).

  (** A single thread is in P, given its spawns. *)
  Lemma node_gen W Θ T e :
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) XtL W Θ T ∅ None e →
    (∀ i C, tfree T → pth C Θ → ∀ W1, W ⊑ W1 → ∀ j v e', j ≠ i → tstep e (LSpawn v) e' →
       ∃ Ξ', hnext C (EvSolo i (LSpawn v) (PickChild j)) (hforget C (tag i Θ)) Ξ' ∧
         mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (C, <[j := App v EUnit]> {[i := e']})) →
    ΦtL W Θ T ∅ None e.
  Proof.
    intros Hb Hsp _ _ HT i C Hp. apply Pm_iff. intros Hn0. apply MPbody_intro. intros W1 HW1.
    pose proof (XtL_E _ _ _ _ _ _ Hb) as HE.
    exact (core κ n IH XtL XtL_ren XtL_P W Θ T e i C Hn0 HT Hp HE Hb (Hsp i C HT Hp) W1 HW1).
  Qed.

  (** A thread whose redex is a β-redex spawns nothing. *)
  Lemma node_beta W Θ T e : act e = Some ABeta →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) XtL W Θ T ∅ None e → ΦtL W Θ T ∅ None e.
  Proof.
    intros Ha Hb. apply node_gen; [done|]. intros i C _ _ W1 _ j v e' _ Hs. exfalso.
    destruct (act_step _ _ _ Hs) as (a & Ha' & Hoff). rewrite Ha in Ha'. injection Ha' as <-. done.
  Qed.

  (** The spawned thread. *)
  Lemma child W ΘM v CM j :
    MVarr κ cm n (Vm κ cm) (Em κ cm) (λ _ _ Ψ' w, Ψ' = ∅ ∧ w = EUnit)
      (λ _ W' Ψ' F' e0, XtL W' Ψ' TUnit F' None e0) TUnit TUnit UTop LBot None (Some 0) W ΘM v →
    pth CM ΘM → ∀ m, ole m n → Pm κ cm m W (hforget CM (tag j ΘM)) TUnit (CM, {[j := App v EUnit]}).
  Proof.
    intros (e1 & -> & _ & _ & Hv0) Hm m Hle.
    assert (cnt cm (λ _, ccall (Some 0) (mctr ΘM) (mctr ΘM))) as Hcc.
    { split; [done|]. intros o f f' H1 H2. rewrite H1 in H2. injection H2 as <-.
      split; [done|apply fsub_le]. }
    pose proof (λ W' j HW Hj, Hv0 W' j ΘM ∅ EUnit ∅ HW Hj (map_disjoint_empty_r _) eq_refl eq_refl Hcc) as Hv.
    simpl in Hv. clear Hv0.
    assert (tstep (App (Lam e1) EUnit) LBeta (subst1 EUnit e1)) as Hβ by (by apply tstep_head, t_act_app).
    assert (∀ W', W ⊑ W' → ¬ irred (App (Lam e1) EUnit) ∧ ready _ W'(mproj ΘM ∣ ∅, App (Lam e1) EUnit)) as Hrd.
    { intros W' _. split; [intros Hi; exact (Hi _ _ Hβ)|]. intros Hst. destruct (Hst _ _ Hβ) as [σ Hσ]. discriminate. }
    apply (Pm_down κ cm m n); [exact Hle|].
    refine (node_beta W ΘM TUnit (App (Lam e1) EUnit) eq_refl _ eq_refl eq_refl tfree_unit j CM Hm).
    apply MEbody_intro; [exact I|]. intros W' HW'. destruct (Hrd W' HW') as [Hni Hr].
    split; [intros Hi; by destruct Hni|split; [by intros _|unfold MEsteps_r; split_and!]].
    all: intros; match goal with H : tstep _ _ _ |- _ => apply app_thunk_step in H as [Hα ->] end; try discriminate.
    split.
    - intros Hc. assert (ole (oadd n (c_beta κ)) n) as Hn by (rewrite Hc; apply ole_refl).
      destruct (Hv W' n HW' Hn) as [_ B]. rewrite map_union_empty in B. by apply B.
    - intros Hc j' Hj. destruct (Hv W' j' HW' Hj) as [B _]. rewrite map_union_empty in B.
      apply B; [exact (oadd_lt _ _ _ Hc Hj)|by apply Vm_unit_iff].
  Qed.

  (** A spawn: the parent and the child compose over the cut of the
      channels with one end on each side (P-Connect). *)
  Lemma spawn_case W Θ T e i C : tfree T → pth C Θ →
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) XtL W Θ T ∅ None e →
    ∀ W1, W ⊑ W1 → ∀ j v e', j ≠ i → tstep e (LSpawn v) e' →
      ∃ Ξ', hnext C (EvSolo i (LSpawn v) (PickChild j)) (hforget C (tag i Θ)) Ξ' ∧
        mat_cost_P n (c_spawn κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (C, <[j := App v EUnit]> {[i := e']}).
  Proof.
    intros HT Hp Hb W1 HW1 j v e' Hji Hst. pose proof Hp as ((Σ & ΘB & Hs) & Hcap & Hdp).
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ (tfree_plain _ HT) Hb HW1) as (_ & _ & _ & _ & _ & H4 & _).
    destruct (H4 _ _ Hst) as (ΘM & Θr & Hd & HΘ & Hth & HA).
    assert (mproj ΘM ##ₘ mproj Θr) as Hd' by (by apply mdisj).
    assert (mproj Θ = mproj ΘM ∪ mproj Θr) as HΘ' by (by rewrite HΘ, mproj_union).
    destruct (spawn_split (mproj Θ) Σ ΘB C (mproj ΘM) (mproj Θr) Hs Hd' HΘ') as (Hr & HM & Hc & _ & HC).
    assert (ΘM ⊆ Θ ∧ Θr ⊆ Θ) as [SM Sr] by (rewrite HΘ; split; [apply map_union_subseteq_l|by apply map_union_subseteq_r]).
    assert (s_ch C (mproj Θr) ⊆ C ∧ s_ch C (mproj ΘM) ⊆ C) as [SCr SCM].
    { unfold s_ch. split; intros c Hc'; by apply elem_of_filter in Hc' as [_ ?]. }
    assert (pth (s_ch C (mproj Θr)) Θr) as Hp1.
    { split_and!; [by eexists _, _|exact (mcap_le _ _ Sr Hcap)|exact (mdp_sub _ _ _ _ SCr Sr Hdp)]. }
    assert (pth (s_ch C (mproj ΘM)) ΘM) as Hp2.
    { split_and!; [by eexists _, _|exact (mcap_le _ _ SM Hcap)|exact (mdp_sub _ _ _ _ SCM SM Hdp)]. }
    pose proof (ac_EP κ n IH XtL XtL_P W1 Θr T e' i (s_ch C (mproj Θr)) _ (hforget (s_ch C (mproj Θr)) (tag i Θr))
      HT Hp1 (hcup_refl _) HA) as [P1 P2].
    pose proof Hc as [_ _ [_ _] _ _ _ _ _ _ HCC HC1 HC2].
    assert (chans_of (s_cut C (mproj ΘM)) = chans_of (s_cut C (mproj Θr))) as HKD by (destruct Hc; by apply cut_dual_chans).
    assert (∀ k, k ∈ dom Θr → ech k ∉ s_ch C (mproj ΘM)) as AK.
    { intros k Hk Hk'. rewrite <-dom_mproj, (st_env _ _ _ _ Hr), dom_union_L in Hk. apply elem_of_union in Hk as [Hk|Hk].
      - apply (HC2 (ech k)); [done|]. rewrite dom_union_L in Hk. apply elem_of_union in Hk as [Hk|Hk];
          [apply elem_of_union_l, elem_of_union_l|apply elem_of_union_r]; by apply elem_of_chans_of.
      - apply (HCC (ech k)); [by apply (st_dom _ _ _ _ Hr)|done]. }
    assert (∀ k, k ∈ dom ΘM → ech k ∉ s_ch C (mproj Θr)) as BK.
    { intros k Hk Hk'. rewrite <-dom_mproj, (st_env _ _ _ _ HM), dom_union_L in Hk. apply elem_of_union in Hk as [Hk|Hk].
      - apply (HC1 (ech k)); [done|]. rewrite dom_union_L in Hk. apply elem_of_union in Hk as [Hk|Hk].
        + apply elem_of_union_l, elem_of_union_r. by apply elem_of_chans_of.
        + apply elem_of_union_r. rewrite <-HKD. by apply elem_of_chans_of.
      - apply (HCC (ech k)); [done|by apply (st_dom _ _ _ _ HM)]. }
    assert ({[i := e']} ##ₘ ({[j := App v EUnit]} : gmap nat expr)) as Hdm.
    { apply map_disjoint_singleton_l_2. by apply lookup_singleton_ne. }
    assert (hconn cm (hforget (s_ch C (mproj Θr)) (tag i Θr)) (s_ch C (mproj Θr), {[i := e']})
              (hforget (s_ch C (mproj ΘM)) (tag j ΘM)) (s_ch C (mproj ΘM), {[j := App v EUnit]})
              (s_if C (mproj Θr)) (s_cut C (mproj Θr)) (s_if C (mproj ΘM)) (s_cut C (mproj ΘM))) as Hcn.
    { split_and!; cbn [fst snd].
      - rewrite hifc_hforget by done. exact (iface_sth _ i _ _ _ Hr).
      - rewrite hifc_hforget by done. exact (iface_sth _ j _ _ _ HM).
      - exact Hdm.
      - exact Hc.
      - intros o he he' Ho H1 H2.
        rewrite hforget_lookup_ifc in H1 by (intros Z; apply (HC1 (ech o)); [done|by apply elem_of_union_r]).
        rewrite hforget_lookup_ifc in H2 by (rewrite ech_edual; intros Z; apply (HC2 (ech o)); [done|by apply elem_of_union_r]).
        apply lookup_tag_Some in H1 as (en & H1 & ->).
        apply lookup_tag_Some in H2 as (en' & H2 & ->). simpl.
        apply (Hdp o); [|by eapply lookup_weaken|by eapply lookup_weaken].
        apply chans_of_elem in Ho as (u & Hu & Eu). unfold s_cut in Hu.
        apply elem_of_dom_filter in Hu as (? & _ & [Hu _]). simpl in Hu. by rewrite <-Eu. }
    assert (∀ m, ole m n → Pm κ cm m W1 (hforget (s_ch C (mproj Θr)) (tag i Θr)) T (s_ch C (mproj Θr), {[i := e']}) →
              Pm κ cm m W1 (hforget C (tag i Θr ∪ tag j ΘM)) T (C, <[j := App v EUnit]> {[i := e']})) as Hcomp.
    { intros m Hm H1. pose proof (child W1 ΘM v _ j Hth Hp2 m Hm) as H2.
      pose proof (sem_pm_connect κ cm m W1 _ _ _ _ _ _ _ _ T HT H1 H2 Hcn) as H.
      unfold qconn in H. cbn [fst snd] in H.
      rewrite (hforget_union_split _ _ (tag i Θr) (tag j ΘM)), hforget_hforget in H.
      2:{ rewrite !dom_tag. by apply map_disjoint_dom. }
      2:{ intros k Hk. rewrite dom_tag in Hk. by apply AK. }
      2:{ intros k Hk. rewrite dom_tag in Hk. by apply BK. }
      replace (chans_of (s_cut C (mproj Θr)) ∪ (s_ch C (mproj Θr) ∪ s_ch C (mproj ΘM))) with C in H
        by (clear -HC; set_solver).
      rewrite <-HC in H.
      replace (<[j := App v EUnit]> {[i := e']}) with ({[i := e']} ∪ {[j := App v EUnit]} : gmap nat expr); [exact H|].
      rewrite insert_union_singleton_l. by apply map_union_comm. }
    exists (hforget C (tag i Θr ∪ tag j ΘM)). split.
    - simpl. exists (hforget C (tag i Θr ∪ tag j ΘM)). split; [|apply hghost_refl].
      exists (dom ΘM ∩ dom (hforget C (tag i Θ))). split.
      + intros k (_ & Hk)%elem_of_intersection. apply elem_of_dom in Hk as [[t en] Hk].
        destruct (ftag_Some _ _ _ _ _ _ Hk) as (-> & _). by exists en.
      + rewrite hown_inter, <-hforget_hown, HΘ, hown_split by done. done.
    - split.
      + intros Hc0. apply Hcomp; [apply ole_refl|]. by apply P1.
      + intros Hc0 j' Hj'. apply Hcomp; [exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj'))|]. by apply P2.
  Qed.

  Lemma node W Θ T e : MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) XtL W Θ T ∅ None e → ΦtL W Θ T ∅ None e.
  Proof.
    intros Hb. apply node_gen; [done|]. intros i C HT Hp. exact (spawn_case W Θ T e i C HT Hp Hb).
  Qed.
End node.

(** ** P-Term at mode [Some N] *)

Lemma pterm_lf_level κ n : (∀ j, olt j n → PTermLF κ j) → PTermLF κ n.
Proof.
  intros IH W Θ T t i C HT Hp Ht.
  assert (∀ W Θ T F d e, MEbody κ (Some (Some tt)) n (Vm κ (Some (Some tt))) (Em κ (Some (Some tt)))
            (Vm κ (Some (Some tt)) n)
            (λ W Θ T F d e, Em κ (Some (Some tt)) n W Θ T F d e ∧ Φren (ΦtL κ n) W Θ T F d e) W Θ T F d e →
            ΦtL κ n W Θ T F d e) as Hnode.
  { intros W' Θ' T' F d e Hb HF Hd. subst F d. exact (node κ n IH W' Θ' T' e Hb eq_refl eq_refl). }
  pose proof (Em_ind_ren κ (Some (Some tt)) n (ΦtL κ n) Hnode W Θ T ∅ None t Ht id (kinj_id Θ)) as H.
  rewrite mren_id_map, emap_id in H. exact (H eq_refl eq_refl HT i C Hp).
Qed.

Theorem pterm_lf_all κ m : PTermLF κ m.
Proof. induction m as [m IH] using oind. by apply pterm_lf_level. Qed.

(** P-Term at mode [Some N]: a single thread i in E at the empty future
    and frame ∞ over Θ, every credit finite and within its tickets, every
    ticket within N, the two ends of a restricted channel a pair, is in P
    over the held ends [tag i Θ]. *)
Theorem sem_pm_term_lf κ n W Θ T t i C :
  tfree T → pth C Θ → Em κ (Some (Some tt)) n W Θ T ∅ None t →
  Pm κ (Some (Some tt)) n W (hforget C (tag i Θ)) T (C, {[i := t]}).
Proof. intros HT Hp Ht. exact (pterm_lf_all κ n W Θ T t i C HT Hp Ht). Qed.
