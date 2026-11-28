(** * P-Term in the lock-free relation (P_LF v2, stage 3)

    The premises of P-Term at [Some N] put a single thread in the process
    relation at mode [Some N] over the interface of its free ends, each
    end at view and counter equal to its tickets. The run clauses of the
    same thread are in lockfree/OpenRun.v. *)

From GV Require Import soup.LFCompose lockfree.OpenRun compat.PTerm static.FundamentalProc.

Lemma tkmenv_union (Θ1 Θ2 : tenv) : tkmenv (Θ1 ∪ Θ2) = tkmenv Θ1 ∪ tkmenv Θ2.
Proof. unfold tkmenv. by rewrite map_fmap_union. Qed.

Lemma mproj_tkmenv (Θ : tenv) : mproj (tkmenv Θ) = tenv_erase Θ.
Proof. unfold mproj, tkmenv, tenv_erase. rewrite <-map_fmap_compose. by apply map_fmap_ext. Qed.

Section term_s.
  Context (N : nat) (η : iann) (Σ : senv) (ΘB : tenv) (C0 : gset chan).
  Context (HB : ∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) (HΣ : chans_of Σ ## C0) (Hf : pfree Σ)
    (Hd : ∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')).

  Local Lemma lookup_B' o : ech o ∈ C0 → (tenv_ofk η Σ ∪ ΘB) !! o = ΘB !! o.
  Proof.
    intros Hc. apply lookup_union_r. rewrite lookup_tenv_ofk.
    destruct (Σ !! o) eqn:E; [|done]. exfalso. apply (HΣ (ech o)); [|done].
    apply elem_of_chans_of'. by eapply elem_of_dom_2.
  Qed.

  (** An end of a restricted channel and its dual, at their entries. *)
  Local Lemma restricted' o : ech o ∈ C0 →
    ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
      ΘB !! o = Some (TE S x m m) ∧ ΘB !! edual o = Some (TE (dual S) (pt_dual x) m' m').
  Proof.
    intros Hc. destruct (Hd (ech o) Hc) as (S & x & m & m' & Hm & H1 & H2). destruct o as [c|c]; simpl in *.
    - by exists S, x, m, m'.
    - exists (dual S), (pt_dual x), m', m. rewrite dual_involutive, pt_dual_dual.
      split_and!; [by apply tsum_ok_comm|done|done].
  Qed.

  Lemma term_msth :
    msth (Some (Some N)) (tkmenv (tenv_ofk η Σ ∪ ΘB)) (tkmenv (tenv_ofk η Σ)) (tkmenv ΘB) C0.
  Proof.
    split_and!.
    - rewrite !mproj_tkmenv, tenv_erase_ofk. constructor; [|intros o; unfold tenv_erase; rewrite dom_fmap_L; apply HB|done|done|].
      + unfold tenv_erase at 1. rewrite map_fmap_union. f_equal. apply tenv_erase_ofk.
      + intros o Ho. destruct (restricted' o Ho) as (S & x & m & m' & _ & H1 & H2). unfold tenv_erase.
        exists S, x, (dual S). rewrite !lookup_fmap, H1, H2. split_and!; [done|done|apply seqv_refl].
    - apply tkmenv_union.
    - split.
      + intros o en Ho. unfold tkmenv in Ho. apply lookup_fmap_Some in Ho as (te & <- & _). apply fle_refl.
      + intros o en en' Hc H1 H2. destruct (restricted' o Hc) as (S & x & m & m' & Hm & E1 & E2).
        unfold tkmenv in H1, H2. rewrite lookup_fmap, lookup_B', E1 in H1 by done.
        rewrite lookup_fmap, lookup_B', E2 in H2 by (by rewrite ech_edual).
        injection H1 as <-. injection H2 as <-. split; [exact Hm|apply ssub_refl].
  Qed.
End term_s.

(** The (S) half of P-Term at [Some N]: the thread is in P at the
    interface of its free ends. The premise [pfree Σ] is a premise of the
    typing rule P-Term (static/Typing.v), and [msth] needs it. *)
Theorem lf_term_pm N η Σ ΘB C0 t T R :
  tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
  (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
     ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
  (∀ n, Em live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  ∀ n, Pm live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ)) T (C0, {[+ t +]}).
Proof.
  intros HT HB HΣ Hf Hd He n. apply (sem_pm_term live _ n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) _ (tkmenv ΘB) C0 t T HT); [|apply He].
  by apply term_msth.
Qed.
