(** * The fundamental theorems for processes and soundness (stage S5,
      Appendix A.3)

      fundamental_proc      : Σ ⊢_W p : T → sem_ptyped_sw κ_DF W Σ p T
      live_fundamental_proc : Σ ⊢_W p : T → sem_ptyped_sw κ_L W Σ p T
      soundness             : ∅ ⊢_W p : T → deadlock_free p
      live_soundness        : ∅ ⊢_W p : T →
                                deadlock_free p ∧ no_free_divergence p
      soundness_source      : sacyc W → tfree T → ∅ ; ∅ ; [] ⊢^(∅, None) _ W t : T →
                                deadlock_free (∅, {[+ t +]})

    One induction on [ptyped] for every cost table whose threads satisfy
    the term-level theorem ([proc_gen]). A component is read at the
    world of its derivation, at every strict world that models it
    ([sem_ptyped_sw]). P-Term holds by [sem_p_term], P-Connect by
    [sem_p_connect], whose side condition [conn] the premises of the
    rule give ([conn_of]). The results hold at every fuel N, ⊢_W is the
    instance N = ∞. An acyclic world has a strict world that models it,
    constructively ([dmodels_exists]), so soundness takes no excluded
    middle (.claude/notes/redesign/check-df-acyclic.md). *)

From GV Require Export compat.PTerm static.Fundamental static.Hiding.
From GV Require Import compat.Conv.


(** ** The side conditions of P-Connect from the typing premises *)

Lemma senv_dual_cut (ΣC : senv) : cut_dual ΣC (senv_dual ΣC).
Proof.
  split.
  - intros o. unfold senv_dual. rewrite dom_kmap_L by apply _. rewrite dom_fmap_L, elem_of_map. split.
    + intros (o' & -> & Ho'). by rewrite edual_edual.
    + intros Ho. exists (edual o). by rewrite edual_edual.
  - intros o S x Ho. exists (dual S). unfold senv_dual. rewrite (lookup_kmap edual), lookup_fmap, Ho.
    split; [done|]. apply seqv_refl.
Qed.

Lemma conn_of Σ1 Σ2 ΣC C1 C2 :
  pfree (Σ1 ∪ ΣC) → pfree (Σ2 ∪ senv_dual ΣC) →
  C1 ## chans_of (Σ1 ∪ ΣC) → C2 ## chans_of (Σ2 ∪ senv_dual ΣC) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  conn Σ1 ΣC C1 Σ2 (senv_dual ΣC) C2.
Proof.
  intros F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2.
  pose proof (chans_disj_map _ _ H1C) as D1. pose proof (chans_disj_map_dual _ _ H2C) as D2.
  rewrite chans_of_union in K1, K2.
  rewrite (cut_dual_chans _ _ (senv_dual_cut ΣC)) in K2.
  constructor; try done.
  - apply senv_dual_cut.
  - eapply pfree_sub'; [|exact F1]. rewrite dom_union_L. set_solver.
  - eapply pfree_sub'; [|exact F2]. rewrite dom_union_L. set_solver.
  - exact (pfree_union_r _ _ F1).
  - clear -K1 HC1. set_solver.
  - clear -K2 HC2. set_solver.
Qed.

(** ** The thread of P-Term *)

Lemma tenv_erase_ofk η Σ : tenv_erase (tenv_ofk η Σ) = Σ.
Proof.
  apply map_eq. intros o. unfold tenv_erase. rewrite lookup_fmap, lookup_tenv_ofk.
  by destruct (Σ !! o) as [[? ?]|].
Qed.

Lemma pterm_sth (N : mode) η Σ (ΘB : tenv) C0 :
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
  (∀ c, c ∈ C0 → ∃ S x m m', tpair m m' ∧ tfin N m ∧ tfin N m' ∧ scontr S ∧
     ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) →
  sth (tenv_erase (tenv_ofk η Σ ∪ ΘB)) Σ (tenv_erase ΘB) C0.
Proof.
  intros HB HΣ Hf Hd. constructor; [|intros o; unfold tenv_erase; rewrite dom_fmap_L; apply HB|done|done|].
  - unfold tenv_erase at 1. rewrite map_fmap_union. f_equal. apply tenv_erase_ofk.
  - intros o Ho. destruct (Hd (ech o) Ho) as (S & x & m & m' & _ & _ & _ & _ & H1 & H2). unfold tenv_erase.
    destruct o as [c|c]; cbn [ech] in H1, H2; simpl.
    + exists S, x, (dual S). rewrite !lookup_fmap, H1, H2. split_and!; [done|done|apply seqv_refl].
    + exists (dual S), x‾, S. rewrite !lookup_fmap, H1, H2. simpl. rewrite pt_dual_dual.
      split_and!; [done|done|]. unfold sdual. rewrite dual_involutive. apply seqv_refl.
Qed.

(** A thread typed by the merged judgment at the empty context, read in E
    at its erased environment, through the term theorem at N = ∞. *)
Lemma typed_E κ W Θ t T n :
  sem_typed κ W (tenv_df Θ) (lenv_df []) (∅, None) t (ty_df T) →
  t ∈ E[κ]^W _ n⟦tenv_erase Θ ⊢ T⟧^∅.
Proof.
  intros Hs. pose proof (Hs ∅ ltac:(by intros u Hu) n W ∅ Var (wext_refl _) (map_disjoint_empty_r _) eq_refl) as H.
  rewrite subst_ids, map_union_empty in H.
  assert (sf_den ∅ (∅, None) = ∅) as E.
  { unfold sf_den. simpl. set_solver. }
  rewrite E in H. apply (Erel_blind _ _ _ _ (ty_df T)); [apply ty_df_idem|].
  refine (Erel_conv _ _ _ _ _ _ _ _ _ H). intros o. unfold tenv_erase, tenv_df. rewrite !lookup_fmap.
  destruct (Θ !! o) as [te|]; constructor. split; [done|]. unfold seqv. simpl. rewrite sty_df_idem. apply sequiv_refl.
Qed.

(** A closing instance of a source term over the ends of Θ, read in E
    at the erased Θ: the closing substitution grounds the variables at
    the ends of Θ, each a value of its session type
    (experiment no-theta, 2026-12-20). *)
Lemma Grel_at κ n W os : NoDup os → ∀ Θ, (∀ o, o ∈ os ↔ o ∈ dom Θ) →
  Grel κ n W (tenv_erase (tenv_df Θ)) (lenv_df (lenv_at os Θ)) (ends_subst os).
Proof.
  induction 1 as [|o os Hn Hnd IH]; intros Θ Hos.
  - assert (Θ = ∅) as -> by (apply map_empty; intros o; apply not_elem_of_dom; rewrite <-Hos; set_solver).
    change (tenv_erase (tenv_df ∅) = ∅). by rewrite tenv_df_empty, tenv_erase_empty.
  - assert (o ∈ dom Θ) as Ho by (apply Hos; set_solver). apply elem_of_dom in Ho as [te Hte].
    assert (lenv_at os Θ = lenv_at os (delete o Θ)) as E.
    { unfold lenv_at. apply list_fmap_ext. intros i o' Ho'. rewrite lookup_delete_ne; [done|].
      intros Heq. apply Hn. rewrite Heq. by eapply list_elem_of_lookup_2. }
    change (lenv_df (lenv_at (o :: os) Θ)) with ((fmap ty_df (te_ty <$> Θ !! o)) :: lenv_df (lenv_at os Θ)).
    rewrite Hte, E. hnf.
    exists {[o := (sty_df (te_sty te), te_pt te)]}, (tenv_erase (tenv_df (delete o Θ))). split_and!.
    + apply map_disjoint_singleton_l. unfold tenv_erase, tenv_df. by rewrite !lookup_fmap, lookup_delete_eq.
    + rewrite <-(insert_delete_id Θ o te Hte) at 1. unfold tenv_erase, tenv_df. rewrite !fmap_insert.
      by rewrite insert_union_singleton_l.
    + apply Vrel_sess_iff. exists o, (sty_df (te_sty te)). split_and!; [done|done|apply seqv_refl].
    + apply (IH (delete o Θ)). intros o'. rewrite dom_delete_L, elem_of_difference, <-Hos.
      split; [intros Ho'; split; [apply elem_of_cons; by right|]; intros ->%elem_of_singleton; by apply Hn|].
      intros [Ho' Hne]. apply elem_of_cons in Ho' as [->|Ho']; [set_solver|done].
Qed.

Lemma ityped_E κ W Θ os e T n :
  NoDup os → (∀ o, o ∈ os ↔ o ∈ dom Θ) →
  sem_typed κ W (tenv_df ∅) (lenv_df (lenv_at os Θ)) (∅, None) e (ty_df T) →
  subst (ends_subst os) e ∈ E[κ]^W _ n⟦tenv_erase Θ ⊢ T⟧^∅.
Proof.
  intros Hnd Hos Hs.
  pose proof (Hs ∅ ltac:(by intros u Hu) n W (tenv_erase (tenv_df Θ)) (ends_subst os) (wext_refl _)
                ltac:(rewrite tenv_df_empty, tenv_erase_empty; apply map_disjoint_empty_l)
                (Grel_at κ n W os Hnd Θ Hos)) as H.
  rewrite tenv_df_empty, tenv_erase_empty, map_empty_union in H.
  assert (sf_den ∅ (∅, None) = ∅) as E.
  { unfold sf_den. simpl. set_solver. }
  rewrite E in H. apply (Erel_blind _ _ _ _ (ty_df T)); [apply ty_df_idem|].
  refine (Erel_conv _ _ _ _ _ _ _ _ _ H). intros o. unfold tenv_erase, tenv_df. rewrite !lookup_fmap.
  destruct (Θ !! o) as [te|]; constructor. split; [done|]. unfold seqv. simpl. rewrite sty_df_idem. apply sequiv_refl.
Qed.

(** ** P-Connect at static worlds

    The deadlock-free judgment composes the way the lock-free one does
    (soup/LFCompose.v, [lf_p_connect]). Each component is read at every
    strict world that models its own static world, and a strict world of
    the join models both. P holds a process itself at a strict world, with
    no starting state, so both components are read at that one world. *)
Definition sem_ptyped_sw (κ : ctable) (W : sworld) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∀ R, wmodels R W → wstrict R → sem_ptyped κ R Σ p T.

Lemma sem_p_connect_sw κ W1 W2 Σ1 ΣC Σ2 ΣD p1 p2 T :
  tfree T →
  sem_ptyped_sw κ W1 (Σ1 ∪ ΣC) p1 T → sem_ptyped_sw κ W2 (Σ2 ∪ ΣD) p2 TUnit →
  conn Σ1 ΣC p1.1 Σ2 ΣD p2.1 →
  sem_ptyped_sw κ (W1 ⊔ W2) (Σ1 ∪ Σ2) (pconn p1 p2 (chans_of ΣC)) T.
Proof.
  intros HT H1 H2 Hc R HR HS n. apply (sem_p_connect κ n R Σ1 ΣC Σ2 ΣD); [done| | |done].
  - apply H1; [|done]. by eapply wmodels_ext; [apply swext_join_l|].
  - apply H2; [|done]. by eapply wmodels_ext; [apply swext_join_r|].
Qed.

(** ** One induction for every cost table

    A component typed at a world W is read at W ([sem_ptyped_sw]).
    P-Term gives it by [sem_p_term], and P-Connect composes it at the
    join by [sem_p_connect_sw], whose side condition [conn] the premises
    of the rule give ([conn_of]). *)

Section proc.
  Context (κ : ctable).
  Context (Hthr : ∀ W R N Θ t T c, Θ ; hc_empty ; [] ⊢^(∅, None) _{W,N} t : T ▷ c →
                    wmodels R W → wstrict R → sem_typed κ R (tenv_df Θ) (lenv_df []) (∅, None) t (ty_df T)).

  (** P-Term at the whole world of the thread. *)
  Lemma sem_p_term_sw N η W Σ ΘB C0 t T c :
    tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ c, c ∈ C0 → ∃ S x m m', tpair m m' ∧ tfin N m ∧ tfin N m' ∧ scontr S ∧
       ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) →
    typed W N (tenv_ofk η Σ ∪ ΘB) hc_empty [] (∅, None) t T c →
    sem_ptyped_sw κ W Σ (C0, {[+ t +]}) T.
  Proof.
    intros Hp HB HΣ Hpf Hd Ht R HR HS n.
    apply (sem_p_term κ n R _ Σ (tenv_erase ΘB) C0 t T Hp (pterm_sth N η Σ ΘB C0 HB HΣ Hpf Hd)).
    apply typed_E. exact (Hthr W R N _ t T c Ht HR HS).
  Qed.

  Lemma proc_gen N η W Σ p T : ptyped N η W Σ p T → sem_ptyped_sw κ W Σ p T.
  Proof.
    induction 1 as [W' Σ' ΘB C0 t T' c Hp HB HΣ Hpf _ Hd _ Ht _
                   |W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' Hty1 IH1 Hty2 IH2 H12 H1C H2C HC HC1 HC2 _ _].
    - by eapply sem_p_term_sw.
    - pose proof (ptyped_pfree _ _ _ _ _ _ Hty1) as F1. pose proof (ptyped_pfree _ _ _ _ _ _ Hty2) as F2.
      pose proof (ptyped_chans _ _ _ _ _ _ Hty1) as K1. pose proof (ptyped_chans _ _ _ _ _ _ Hty2) as K2.
      simpl in K1, K2.
      exact (sem_p_connect_sw κ W1 W2 Σ1 ΣC Σ2 (senv_dual ΣC) (C1, E1) (C2, E2) T'
               (ptyped_tfree _ _ _ _ _ _ Hty1) IH1 IH2
               (conn_of Σ1 Σ2 ΣC C1 C2 F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2)).
  Qed.
End proc.

(** One closed thread of the DF judgment, with no creation constraint. *)
Theorem soundness_source W t T : sacyc W → tfree T →
  ∅ ; hc_empty ; [] ⊢^(∅, None) _ W t : T → deadlock_free (∅, {[+ t +]}).
Proof.
  intros HW HT Ht. destruct (dmodels_exists W HW) as (R & HS & HR).
  apply (adequacy R T _). intros n.
  pose proof (fundamental W R ∅ [] (∅, None) t T Ht HR HS ∅ ltac:(by intros u Hu) n R ∅ Var (wext_refl _)
                (map_disjoint_empty_r _) eq_refl) as H.
  rewrite subst_ids, map_union_empty, tenv_erase_empty in H.
  assert (sf_den ∅ (∅, None) = ∅) as E.
  { unfold sf_den. simpl. set_solver. }
  rewrite E in H. apply (sem_p_term κ_DF n R ∅ ∅ ∅ ∅ t T HT); [|exact H].
  constructor; [by rewrite map_union_empty|intros o; rewrite dom_empty_L; set_solver
    |unfold chans_of; rewrite dom_empty_L; set_solver|apply pfree_empty|intros o Ho; set_solver].
Qed.

(** ** The fundamental theorems and soundness

    A process typed at W is in the relation at every strict world that
    models W ([fundamental_proc], [live_fundamental_proc]). W is
    acyclic, so such a world exists ([dmodels_exists]), and adequacy
    gives deadlock freedom ([soundness], [live_soundness]). *)
Theorem fundamental_proc W Σ p T : Σ ⊢_W p : T → sem_ptyped_sw κ_DF W Σ p T.
Proof.
  exact (proc_gen κ_DF (λ W' R' N Θ t T' c Ht HR' HS',
    fundamental_typed W' R' N Θ [] (∅, None) t T' c Ht HR' HS') None (khalf None) W Σ p T).
Qed.

Theorem live_fundamental_proc W Σ p T : Σ ⊢_W p : T → sem_ptyped_sw κ_L W Σ p T.
Proof.
  exact (proc_gen κ_L (λ W' R' N Θ t T' c Ht HR' HS',
    live_fundamental_typed W' R' N Θ [] (∅, None) t T' c Ht HR' HS') None (khalf None) W Σ p T).
Qed.

Theorem adequacy_sw W p T : sacyc W → sem_ptyped_sw κ_DF W ∅ p T → deadlock_free p.
Proof.
  intros HW Hs. destruct (dmodels_exists W HW) as (R & HS & HR).
  apply (adequacy R T p). by apply Hs.
Qed.

Theorem live_adequacy_sw W p T : sacyc W → sem_ptyped_sw κ_L W ∅ p T →
  deadlock_free p ∧ no_free_divergence p.
Proof.
  intros HW Hs. destruct (dmodels_exists W HW) as (R & HS & HR).
  apply (live_adequacy R T p). by apply Hs.
Qed.

Theorem soundness W p T : ∅ ⊢_W p : T → deadlock_free p.
Proof.
  intros Hty. pose proof (ptyped_wf _ _ _ _ _ _ Hty) as HW.
  exact (adequacy_sw W p T HW (fundamental_proc W ∅ p T Hty)).
Qed.

(** A well-typed process at an interface Σ is deadlock free relative
    to the channels of Σ. *)
Theorem soundness_ifc W Σ p T : Σ ⊢_W p : T → deadlock_free_ifc (chans_of Σ) p.
Proof.
  intros Hty. pose proof (ptyped_wf _ _ _ _ _ _ Hty) as HW.
  destruct (dmodels_exists W HW) as (R & HS & HR).
  apply (adequacy_ifc_gen κ_DF R Σ T p). by apply (fundamental_proc W Σ p T Hty).
Qed.

Theorem live_soundness W p T : ∅ ⊢_W p : T → deadlock_free p ∧ no_free_divergence p.
Proof.
  intros Hty. pose proof (ptyped_wf _ _ _ _ _ _ Hty) as HW.
  exact (live_adequacy_sw W p T HW (live_fundamental_proc W ∅ p T Hty)).
Qed.

(** ** Instance P-Term (experiment no-theta, 2026-12-20)

    The process judgment [iptyped] (static/Instances.v) types a thread as
    a closing instance of a source term typed with no end of its own. Its
    soundness asks the term theorem only at Θ = ∅, over the context of
    the variables ([iproc_gen]). Every derivation of [ptyped] is one of
    [iptyped] ([ptyped_iptyped]). *)
Section iproc.
  Context (κ : ctable).
  Context (Hthr : ∀ W R N Δ e T c, ∅ ; hc_empty ; Δ ⊢^(∅, None) _{W,N} e : T ▷ c →
                    wmodels R W → wstrict R → sem_typed κ R (tenv_df ∅) (lenv_df Δ) (∅, None) e (ty_df T)).

  Lemma isem_p_term_sw N η W Σ ΘB C0 t T c :
    tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ c, c ∈ C0 → ∃ S x m m', tpair m m' ∧ tfin N m ∧ tfin N m' ∧ scontr S ∧
       ΘB !! (c⁺)%cend = Some (TE S x m.1 m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) x‾ m'.1 m')) →
    ityped W N (tenv_ofk η Σ ∪ ΘB) t T c →
    sem_ptyped_sw κ W Σ (C0, {[+ t +]}) T.
  Proof.
    intros Hp HB HΣ Hpf Hd (os & e & Hnd & Hos & _ & Ht & ->) R HR HS n.
    apply (sem_p_term κ n R _ Σ (tenv_erase ΘB) C0 _ T Hp (pterm_sth N η Σ ΘB C0 HB HΣ Hpf Hd)).
    apply ityped_E; [done|done|]. exact (Hthr W R N _ e T c Ht HR HS).
  Qed.

  Lemma iproc_gen N η W Σ p T : iptyped N η W Σ p T → sem_ptyped_sw κ W Σ p T.
  Proof.
    induction 1 as [W' Σ' ΘB C0 t T' c Hp HB HΣ Hpf _ Hd _ Ht _
                   |W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T' Hty1 IH1 Hty2 IH2 H12 H1C H2C HC HC1 HC2 _ _].
    - by eapply isem_p_term_sw.
    - pose proof (iptyped_pfree _ _ _ _ _ _ Hty1) as F1. pose proof (iptyped_pfree _ _ _ _ _ _ Hty2) as F2.
      pose proof (iptyped_chans _ _ _ _ _ _ Hty1) as K1. pose proof (iptyped_chans _ _ _ _ _ _ Hty2) as K2.
      simpl in K1, K2.
      exact (sem_p_connect_sw κ W1 W2 Σ1 ΣC Σ2 (senv_dual ΣC) (C1, E1) (C2, E2) T'
               (iptyped_tfree _ _ _ _ _ _ Hty1) IH1 IH2
               (conn_of Σ1 Σ2 ΣC C1 C2 F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2)).
  Qed.
End iproc.

Theorem ifundamental_proc W Σ p T : iptyped None (khalf None) W Σ p T → sem_ptyped_sw κ_DF W Σ p T.
Proof.
  exact (iproc_gen κ_DF (λ W' R' N Δ e T' c Ht HR' HS',
    fundamental_typed W' R' N ∅ Δ (∅, None) e T' c Ht HR' HS') None (khalf None) W Σ p T).
Qed.

Theorem ilive_fundamental_proc W Σ p T : iptyped None (khalf None) W Σ p T → sem_ptyped_sw κ_L W Σ p T.
Proof.
  exact (iproc_gen κ_L (λ W' R' N Δ e T' c Ht HR' HS',
    live_fundamental_typed W' R' N ∅ Δ (∅, None) e T' c Ht HR' HS') None (khalf None) W Σ p T).
Qed.

Theorem isoundness W p T : iptyped None (khalf None) W ∅ p T → deadlock_free p.
Proof.
  intros Hty. pose proof (iptyped_wf _ _ _ _ _ _ Hty) as HW.
  exact (adequacy_sw W p T HW (ifundamental_proc W ∅ p T Hty)).
Qed.

Theorem ilive_soundness W p T : iptyped None (khalf None) W ∅ p T → deadlock_free p ∧ no_free_divergence p.
Proof.
  intros Hty. pose proof (iptyped_wf _ _ _ _ _ _ Hty) as HW.
  exact (live_adequacy_sw W p T HW (ilive_fundamental_proc W ∅ p T Hty)).
Qed.

(** The earlier judgment through the new one. *)
Corollary soundness_via_instances W p T : ∅ ⊢_W p : T → deadlock_free p.
Proof. intros H. apply (isoundness W p T). by apply ptyped_iptyped. Qed.
