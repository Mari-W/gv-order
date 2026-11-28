(** * The lock-free relation as one fixed point with two components

      LRelA n (inl a)  ↔  RelA κ_L n a        [LRel_inl]
      LRelA n (inr b)  ↔  FLevA n b           [LRel_inr]
      e ∈ LE^{N,W} _ n⟦Θ ⊢ U⟧^F⟦Π, φ ⊢ σ ▷ d⟧ ↔ LFbody …   [lf_unfold]

    [LRelA] is one step-indexed fixed point ([osfix]) whose argument is
    an argument of the relation at κ_L ([larg]) or an argument of the
    counter relation ([flarg]). Its components are the live relation
    E[κ_L], V[κ_L], P[κ_L] and the counters FuelE^N, Vfuel^N
    ([LRel_inl], [LRel_inr]). A term of the lock-free relation holds both
    components ([LE]), a value too ([LV]). The paper writes one E and one
    V with a shaded counter component, and each premise reads the
    component its arguments name.

    This file reads one unfolding of [LE] as the clauses of E, each
    extended by the counter clause of the same kind, so that the paper
    shows one figure ([LFbody], [lf_unfold]).

      (stop)  an irreducible term is in V, and in V of the counters
      (ready) as in E
      (step)  each step meets the obligation of E and the obligation of
              FuelE of its label

    Each component keeps its own index use. The obligation of E reads E
    at the level the cost of the label leaves (and at the same level for
    a step of cost 0), the obligation of FuelE reads FuelE at every level
    below n.

    FuelE asks its clauses at every injective renaming of the held ends.
    When the protocols and the counters have one domain, the clauses at
    the identity are enough ([FuelE_unfold], fuel/FuelUnfold.v), so
    [lf_unfold] and [lf_term_merge] read the identity clauses alone. *)

From GV Require Export relation.Closure fuel.FuelUnfold.

(** ** One fixed point *)

Definition mk_lfarg (R : Ix → larg + flarg → Prop) (n : Ix) (a : larg + flarg) : Prop :=
  match a with
  | inl b => mk_larg κ_L (λ j b, R j (inl b)) n b
  | inr b => mk_flarg (λ j b, R j (inr b)) n b
  end.

Definition LRelA : Ix → larg + flarg → Prop := osfix mk_lfarg.

Lemma LRel_unfold n a : LRelA n a ↔ mk_lfarg LRelA n a.
Proof.
  apply (osfix_unfold mk_lfarg). intros m R R' H [b|[N σ d Π φ e|N σ Π φ v]]; cbn [mk_lfarg mk_flarg].
  - apply mk_larg_ext. intros j Hj b'. by apply H.
  - apply Fdef_ext; intros j Hj; intros; cbn; by apply H.
  - apply Vres_ext; intros j Hj; intros; cbn; by apply H.
Qed.

(** The first component is the relation at κ_L. *)
Lemma LRel_inl n b : LRelA n (inl b) ↔ RelA κ_L n b.
Proof.
  revert b. induction n as [n IH] using oind. intros b.
  rewrite LRel_unfold, Rel_unfold. cbn [mk_lfarg]. apply mk_larg_ext. intros j Hj b'. by apply IH.
Qed.

(** The second component is the counter relation. *)
Lemma LRel_inr n b : LRelA n (inr b) ↔ FLevA n b.
Proof.
  revert b. induction n as [n IH] using oind. intros b.
  rewrite LRel_unfold, FLev_unfold. destruct b as [N σ d Π φ e|N σ Π φ v]; cbn [mk_lfarg mk_flarg].
  - apply Fdef_ext; intros j Hj; intros; cbn; by apply IH.
  - apply Vres_ext; intros j Hj; intros; cbn; by apply IH.
Qed.

(** A term of the lock-free relation and a value of it hold both
    components. *)
Definition LE (N : fuel) (n : Ix) (W : world) (Θ : senv) (U : ty) (F : gset point)
    (σ : rty) (d : fuel) (Π : penv) (φ : cenv) (e : expr) : Prop :=
  LRelA n (inl (LAE W Θ U F e)) ∧ LRelA n (inr (FAE N σ d Π φ e)).

Definition LV (N : fuel) (n : Ix) (W : world) (Θ : senv) (T : ty)
    (σ : rty) (Π : penv) (φ : cenv) (v : expr) : Prop :=
  LRelA n (inl (LAV W Θ T v)) ∧ LRelA n (inr (FAV N σ Π φ v)).

Local Transparent FuelE Vfuel.

Lemma LE_iff N n W Θ U F σ d Π φ e :
  LE N n W Θ U F σ d Π φ e ↔ e ∈ E[κ_L]^W _ n⟦Θ ⊢ U⟧^F ∧ e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ).
Proof. unfold LE. by rewrite LRel_inl, LRel_inr. Qed.

Lemma LV_iff N n W Θ T σ Π φ v :
  LV N n W Θ T σ Π φ v ↔ v ∈ V[κ_L]^W _ n⟦Θ ⊢ T⟧ ∧ v ∈ FV^N _ n⟦σ⟧(Π, φ).
Proof. unfold LV. by rewrite LRel_inl, LRel_inr. Qed.

Global Opaque FuelE Vfuel.

Section merged.
  Context (N : fuel).

  Local Abbreviation FE := (λ j N, FuelE N j).
  Local Abbreviation FV := (λ j N, Vfuel N j).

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

  (** The merged clauses are exactly the pair of the live relation and
      the counters, when the protocols and the counters have one domain. *)
  Theorem lf_term_merge n W Θ U F σ d Π φ e :
    dom Π = dom φ →
    (e ∈ E[κ_L]^W _ n⟦Θ ⊢ U⟧^F ∧ e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ)) ↔
    LFbody n W Θ U F σ d Π φ e.
  Proof.
    intros Hdom. rewrite Erel_iff, (FuelE_unfold N n σ d Π φ e Hdom). split.
    - intros [HE [Hv Hs]].
      intros W1 HW1. destruct (HE W1 HW1) as (Hstop & Hrd & Hst).
      split_and!; [|exact Hrd|].
      + intros Hirr. pose proof (Hstop Hirr) as HV. split; [exact HV|].
        apply Hv. exact (Vrel_val κ_L _ _ _ _ _ HV).
      + rewrite Esteps_iff in Hst. intros α e' Hs'. split; [exact (Hst α e' Hs')|].
        exact (Hs α e' Hs').
    - intros HL. split; [|split].
      + intros W1 HW1. destruct (HL W1 HW1) as (Hstop & Hrd & Hst).
        split_and!; [|exact Hrd|].
        * intros Hirr. exact (proj1 (Hstop Hirr)).
        * rewrite Esteps_iff. intros α e' Hs'. exact (proj1 (Hst α e' Hs')).
      + intros Hval. destruct (HL W (wext_refl W)) as (Hstop & _ & _).
        exact (proj2 (Hstop (val_irred e Hval))).
      + intros α e' Hs'. destruct (HL W (wext_refl W)) as (_ & _ & Hst).
        exact (proj2 (Hst α e' Hs')).
  Qed.

  (** The rule E of the figure with its shaded parts is one unfolding of
      the lock-free relation [LE]. *)
  Theorem lf_unfold n W Θ U F σ d Π φ e :
    dom Π = dom φ →
    LE N n W Θ U F σ d Π φ e ↔ LFbody n W Θ U F σ d Π φ e.
  Proof. intros Hdom. rewrite LE_iff. by apply lf_term_merge. Qed.

  (** The direction the figure needs: a term in both relations meets the
      merged clauses. *)
  Corollary lf_term_merge_l n W Θ U F σ d Π φ e :
    e ∈ E[κ_L]^W _ n⟦Θ ⊢ U⟧^F → e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ) →
    LFbody n W Θ U F σ d Π φ e.
  Proof.
    intros HE HF. rewrite Erel_iff in HE. pose proof (proj1 (FuelE_eq N n σ d Π φ e) HF) as HF'.
    destruct (HF' id Π φ (kinj_id _) (kinj_id _) (renk_id _) (renk_id _)) as [Hv Hs].
    rewrite emap_id in Hv, Hs.
    intros W1 HW1. destruct (HE W1 HW1) as (Hstop & Hrd & Hst).
    split_and!; [|exact Hrd|].
    - intros Hirr. pose proof (Hstop Hirr) as HV. split; [exact HV|].
      apply Hv. exact (Vrel_val κ_L _ _ _ _ _ HV).
    - rewrite Esteps_iff in Hst. intros α e' Hs'. split; [exact (Hst α e' Hs')|].
      exact (Hs α e' Hs').
  Qed.
End merged.
