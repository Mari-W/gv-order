(** * The lock-free term relation as one set of clauses

      e ∈ E[live]^W _ n⟦Θ ⊢ U⟧^F ∧ e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ)

    The lock-free relation of a thread is two fixed points side by side,
    the live relation E[κ_L] and the counters FuelE^N (soup/State.v,
    [sp_rel] and [sp_fuel]). This file reads the pair as the clauses of
    E, each extended by the counter clause of the same kind, so that the
    paper shows one figure ([LFbody]).

      (stop)  an irreducible term is in V, and in V of the counters
      (ready) as in E
      (step)  each step meets the obligation of E and the obligation of
              FuelE of its label

    Each part reads its own fixed point at its own levels. The obligation
    of E reads E at the level the cost of the label leaves (and at the
    same level for a step of cost 0), the obligation of FuelE reads
    FuelE at every level below n.

    FuelE asks its clauses at every injective renaming of the held ends,
    which makes it closed under renaming ([FuelE_rename]). The clauses of
    [LFbody] are the instance at the identity. [lf_term_merge] states the
    exact equivalence with the renamed instances as one extra conjunct,
    and [lf_term_merge_l] the direction the figure needs. *)

From GV Require Export relation.Closure fuel.Fuel.

Section merged.
  Context (N : fuel).

  Local Abbreviation FE := (λ j N, FuelE N j).
  Local Abbreviation FV := (λ j N, Vfuel N j).

  (** The counter clauses of one term: a value is in V of the counters,
      and each step meets its counter obligation. *)
  Definition Fclauses (n : Ix) (σ : rty) (d : fuel) (Π : penv) (φ : cenv) (e : expr) : Prop :=
    (is_val e → Vres N FE FV n σ Π φ e) ∧
    (∀ α e', tstep e α e' → Fobl N FE FV n σ d Π φ α e').

  (** (stop) of the merged relation. *)
  Definition lf_stop (n : Ix) (W : world) (Θ : senv) (U : ty) (σ : rty) (Π : penv) (φ : cenv)
      (e : expr) : Prop :=
    Vrel κ_L n W Θ U e ∧ Vres N FE FV n σ Π φ e.

  (** The obligation of a label, of E and of the counters. *)
  Definition lf_obl (n : Ix) (W : world) (Θ : senv) (U : ty) (F : gset point) (σ : rty) (d : fuel)
      (Π : penv) (φ : cenv) (α : tlabel) (e' : expr) : Prop :=
    Eobl κ_L n (Vrel κ_L) (Erel κ_L) (Vrel κ_L n) (Erel κ_L n) W Θ U F α e' ∧
    Fobl N FE FV n σ d Π φ α e'.

  (** One unfolding of the merged relation, in every W1 ⊒ W. *)
  Definition LFbody (n : Ix) (W : world) (Θ : senv) (U : ty) (F : gset point) (σ : rty) (d : fuel)
      (Π : penv) (φ : cenv) (e : expr) : Prop :=
    ∀ W1, W ⊑ W1 →
      (irred e → lf_stop n W1 Θ U σ Π φ e) ∧                          (* (stop) *)
      (¬ irred e → ready _ W1(Θ ∣ F, e)) ∧                            (* (ready) *)
      (∀ α e', tstep e α e' → lf_obl n W1 Θ U F σ d Π φ α e').        (* (step) *)

  (** The counter clauses at every injective renaming of the held ends. *)
  Definition Fren (n : Ix) (σ : rty) (d : fuel) (Π : penv) (φ : cenv) (e : expr) : Prop :=
    ∀ g Π' φ', kinj g Π → kinj g φ → renk g Π Π' → renk g φ φ' → Fclauses n σ d Π' φ' (emap g e).

  Lemma FuelE_Fren n σ d Π φ e : e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ) ↔ Fren n σ d Π φ e.
  Proof.
    rewrite FuelE_eq. unfold Fdef, Fren, Fclauses. split.
    - intros H g Π' φ' H1 H2 H3 H4. destruct (H g Π' φ' H1 H2 H3 H4) as [Hv Hs]. split; [done|exact Hs].
    - intros H g Π' φ' H1 H2 H3 H4. destruct (H g Π' φ' H1 H2 H3 H4) as [Hv Hs]. split; [done|exact Hs].
  Qed.

  (** The identity instance of [Fren]. *)
  Lemma Fren_id n σ d Π φ e : Fren n σ d Π φ e → Fclauses n σ d Π φ e.
  Proof.
    intros H. rewrite <- (emap_id e).
    apply H; [apply kinj_id|apply kinj_id|apply renk_id|apply renk_id].
  Qed.

  (** The merged clauses with the renamed counter clauses are exactly
      the pair of the live relation and the counters. *)
  Theorem lf_term_merge n W Θ U F σ d Π φ e :
    (e ∈ E[κ_L]^W _ n⟦Θ ⊢ U⟧^F ∧ e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ)) ↔
    (LFbody n W Θ U F σ d Π φ e ∧ Fren n σ d Π φ e).
  Proof.
    rewrite Erel_iff, FuelE_Fren. split.
    - intros [HE HF]. split; [|exact HF].
      destruct (Fren_id _ _ _ _ _ _ HF) as [Hv Hs].
      intros W1 HW1. destruct (HE W1 HW1) as (Hstop & Hrd & Hst).
      split_and!; [|exact Hrd|].
      + intros Hirr. pose proof (Hstop Hirr) as HV. split; [exact HV|].
        apply Hv. exact (Vrel_val κ_L _ _ _ _ _ HV).
      + rewrite Esteps_iff in Hst. intros α e' Hs'. split; [exact (Hst α e' Hs')|].
        exact (Hs α e' Hs').
    - intros [HL HF]. split; [|exact HF].
      intros W1 HW1. destruct (HL W1 HW1) as (Hstop & Hrd & Hst).
      split_and!; [|exact Hrd|].
      + intros Hirr. exact (proj1 (Hstop Hirr)).
      + rewrite Esteps_iff. intros α e' Hs'. exact (proj1 (Hst α e' Hs')).
  Qed.

  (** The direction the figure needs: a term in both relations meets the
      merged clauses. *)
  Corollary lf_term_merge_l n W Θ U F σ d Π φ e :
    e ∈ E[κ_L]^W _ n⟦Θ ⊢ U⟧^F → e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ) →
    LFbody n W Θ U F σ d Π φ e.
  Proof. intros HE HF. exact (proj1 (proj1 (lf_term_merge n W Θ U F σ d Π φ e) (conj HE HF))). Qed.
End merged.
