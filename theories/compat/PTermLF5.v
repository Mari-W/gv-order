(** * P-Term at mode [Some N] from the premises of the soup's P-Term

    A thread t in E at every level over Σ ∪ Θ_B, Σ the interface with the
    tickets of η and Θ_B both ends of each restricted channel of C0 at its
    tickets, is in P_Ξ at the configuration (C0, {0 ↦ t}) and the held
    ends of thread 0, whose interface is Σ's ([pm_term_lf]). The premises
    are those of [lf_soup_term] (soup/LFCompose.v) and [pfree Σ]. *)

From GV Require Export compat.PTermLF4.
From GV Require Import soup.SoupCompose.

Section term.
  Context (N : nat) (η : iann) (Σ : senv) (ΘB : tenv) (C0 : gset chan).
  Context (Hf : pfree Σ) (HB : ∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) (HΣ : chans_of Σ ## C0)
    (Htk : ∀ o, o ∈ dom Σ → fle (η o).2 (Some N))
    (Hd : ∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')).

  Local Lemma restrictedB o : ech o ∈ C0 →
    ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
      ΘB !! o = Some (TE S x m m) ∧ ΘB !! edual o = Some (TE (dual S) (pt_dual x) m' m').
  Proof.
    intros Hc. destruct (Hd (ech o) Hc) as (S & x & m & m' & Hm & H1 & H2). destruct o as [c|c]; simpl in *.
    - by exists S, x, m, m'.
    - exists (dual S), (pt_dual x), m', m. rewrite dual_involutive, pt_dual_dual.
      split_and!; [by apply tsum_ok_comm|done|done].
  Qed.

  Local Lemma tenv_ofk_None o : ech o ∈ C0 → tenv_ofk η Σ !! o = None.
  Proof.
    intros Hc. rewrite lookup_tenv_ofk. destruct (Σ !! o) eqn:E; [|done]. exfalso.
    apply (HΣ (ech o)); [|done]. apply compat.Fusion.chans_of_elem. exists o. split; [by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma ΘB_None o : ech o ∉ C0 → ΘB !! o = None.
  Proof. intros Hc. apply not_elem_of_dom. by rewrite HB. Qed.

  Local Lemma tkmenv_union A B : tkmenv (A ∪ B) = tkmenv A ∪ tkmenv B.
  Proof. apply map_fmap_union. Qed.

  Lemma lf_ifc i : hifc C0 (hforget C0 (tag i (tkmenv (tenv_ofk η Σ ∪ ΘB)))) = tkmenv (tenv_ofk η Σ).
  Proof.
    rewrite hifc_hforget, hifc_tag by done. apply map_eq. intros o. unfold mfiltC, tkmenv. rewrite map_lookup_filter, !lookup_fmap.
    destruct (decide (ech o ∈ C0)) as [Hc|Hc].
    - rewrite (tenv_ofk_None o Hc). destruct ((tenv_ofk η Σ ∪ ΘB) !! o); simpl; [|done].
      case_guard; simpl; [|done]. done.
    - rewrite lookup_union, (ΘB_None o Hc), (right_id_L None union).
      destruct (tenv_ofk η Σ !! o); simpl; [|done]. case_guard; simpl; done.
  Qed.

  Lemma lf_pth : pth (Some N) C0 (tkmenv (tenv_ofk η Σ ∪ ΘB)).
  Proof.
    split_and!.
    - exists (mproj (tkmenv (tenv_ofk η Σ))), (mproj (tkmenv ΘB)). constructor.
      + by rewrite tkmenv_union, mproj_union.
      + intros o. rewrite dom_mproj. unfold tkmenv. rewrite dom_fmap_L. apply HB.
      + intros c H1 H2. apply compat.Fusion.chans_of_elem in H1 as (o & Ho & <-). rewrite dom_mproj in Ho.
        unfold tkmenv in Ho. rewrite dom_fmap_L in Ho. apply elem_of_dom in Ho as [te Ho].
        by rewrite (tenv_ofk_None o H2) in Ho.
      + apply (pfree_sub' Σ); [|done]. rewrite dom_mproj. unfold tkmenv. rewrite dom_fmap_L.
        intros o Ho. apply elem_of_dom in Ho as [te Ho]. rewrite lookup_tenv_ofk in Ho.
        apply fmap_Some in Ho as ([S x] & Ho & _). by eapply elem_of_dom_2.
      + intros o Hc. destruct (restrictedB o Hc) as (S & x & m & m' & _ & H1 & H2).
        exists S, x, (dual S). unfold tkmenv. rewrite !lookup_mproj, !lookup_fmap, H1, H2. simpl.
        split_and!; [done|done|]. apply seqv_refl.
    - intros o en Ho. unfold tkmenv in Ho. rewrite lookup_fmap in Ho.
      destruct ((tenv_ofk η Σ ∪ ΘB) !! o) as [te|] eqn:E; [|done]. simpl in Ho. injection Ho as <-. simpl.
      assert (fle (te_tk te) (Some N)) as Hle.
      { apply lookup_union_Some_raw in E as [E|[E1 E]].
        - rewrite lookup_tenv_ofk in E. apply fmap_Some in E as ([S x] & E & ->). simpl.
          apply Htk. by eapply elem_of_dom_2.
        - assert (ech o ∈ C0) as Hc by (apply HB; by eapply elem_of_dom_2).
          destruct (restrictedB o Hc) as (S & x & m & m' & Hm & H1 & _). rewrite H1 in E. injection E as <-.
          exact (proj1 (tsum_le_l _ _ _ Hm)). }
      split_and!; [|apply fle_refl|done]. destruct (te_tk te); [by eexists|done].
    - intros o en en' Hc E1 E2. destruct (restrictedB o Hc) as (S & x & m & m' & Hm & H1 & H2).
      unfold tkmenv in E1, E2. rewrite lookup_fmap, lookup_union, (tenv_ofk_None o Hc), H1 in E1.
      rewrite lookup_fmap, lookup_union, (tenv_ofk_None (edual o) ltac:(by rewrite ech_edual)), H2 in E2.
      simpl in E1, E2. injection E1 as <-. injection E2 as <-. left. split; [done|]. simpl. apply ssub_refl.
  Qed.
End term.

(** P-Term at mode [Some N] (design §1.11): the premises of the soup's
    P-Term and [pfree Σ] give a configuration and held ends whose
    interface is Σ with the tickets of η, in P_Ξ at every level. *)
Theorem pm_term_lf N η R Σ ΘB C0 t T :
  tfree T → pfree Σ → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
  (∀ n, Em live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  ∃ q Ξ, erase q = (C0, {[+ t +]}) ∧ hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ ∀ n, Pm live (Some (Some N)) n R Ξ T q.
Proof.
  intros HT Hf HB HΣ Htk Hd He.
  exists (C0, {[0 := t]}), (hforget C0 (tag 0 (tkmenv (tenv_ofk η Σ ∪ ΘB)))). split_and!.
  - apply erase_one.
  - by eapply lf_ifc.
  - intros n. apply (sem_pm_term_lf live N n R _ T t 0 C0 HT); [by eapply lf_pth|exact (He n)].
Qed.
