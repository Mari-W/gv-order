(** * The run half of P-Term, up to the run clauses (P_LF v2, stage 3)

    [runs_of_oinv] at the soup invariant: P-Term's thread has [Runs] as
    soon as every open-fair run that carries a soup state at every
    position, following the events, satisfies (L1) and (L2)
    ([oruns_inv]). *)

From stdpp Require Import relations.
From GV Require Export soup.OpenSend soup.OpenTau soup.OpenInit.
From GV Require lockfree.FairRun.
From GV Require soup.SoupCompose soup.LFOpenAdequacy.

(** (L1) and (L2) along the runs that carry the soup. *)
Definition oruns_inv (N : nat) (T : ty) (R : world) (Ψ0 : menv) (p : proc) : Prop :=
  ∀ rr, orun_of live (Some N) (λ _ _ _ _, True) R Ψ0 p rr → ofair rr →
    ∀ sk : nat → lfstate, (∀ k, s_q (sk k) = or_q rr k) →
    (∀ k, ∃ A U, oinv N T (or_Ψ rr k) (or_W rr k) (sk k) A U) →
    (∀ k, osuccK (sk k) (or_l rr k) (s_K (sk (S k)))) → rl1 rr ∧ rl2 rr.

Section term.
  Context (EM : FairRun.excluded_middle) (FC : FairRun.functional_choice).

  Theorem lf_term_runs_of N η Σ ΘB C0 t T R :
    tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
    (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
    (∀ n, Em live (Some (Some N)) n R (SoupCompose.tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
    oruns_inv N T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}) →
    Runs live (Some N) T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}).
  Proof.
    intros HT HB HΣ Hf Htk Hd He HL.
    apply (runs_of_oinv EM FC N T R _ _).
    - intros Ψ W a A U ev q' Hi Hst Hd'. exact (otau_all EM FC N T Ψ W a A U ev q' Hi Hst Hd').
    - intros Ψ W a A U i o v q' Hi Hst. exact (osnd_all N T Ψ W a A U i o v q' Hi Hst).
    - intros Ψ W a A U i σ q' Kc Ψ' W' X Hi Hst Ho Hns. exact (ooff_all N T Ψ W a A U i σ q' Kc Ψ' W' X Hi Hst Ho Hns).
    - intros Ψ W a A U i o w q' Ψ' W' Kc X Hi Hst Ho. exact (recv_fresh N T Ψ W a A U i o w q' Ψ' W' Kc X Hi Hst Ho).
    - intros q Hq. exact (oinv_init N η Σ ΘB C0 t T R HT HB HΣ Hf Htk Hd He q Hq).
    - exact HL.
  Qed.
  (** P-Term in the lock-free relation, up to the run clauses. *)
  Theorem lf_term_plf_of N η Σ ΘB C0 t T R :
    tfree T → (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 → pfree Σ →
    (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
    (∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m')) →
    (∀ n, Em live (Some (Some N)) n R (SoupCompose.tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
    oruns_inv N T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}) →
    PLF live (Some N) T R (SoupCompose.tkmenv (tenv_ofk η Σ)) (C0, {[+ t +]}).
  Proof.
    intros HT HB HΣ Hf Htk Hd He HL. split.
    - exact (LFOpenAdequacy.lf_term_pm N η Σ ΘB C0 t T R HT HB HΣ Hf Hd He).
    - exact (lf_term_runs_of N η Σ ΘB C0 t T R HT HB HΣ Hf Htk Hd He HL).
  Qed.
End term.
