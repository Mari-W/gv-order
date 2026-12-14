(** * The rules of the operators for the one relation at mode Some N

    Each rule reads its premise through [msem_op] (relation/MSem.v) and
    concludes by the redex lemma of relation/MRedex.v at the value, as
    compat/LiveRules.v does for the relation of mode None and
    cost/CostRules.v for the counters. An action costs one unit of the
    frame, so the rule of a session operator concludes at c0 + 1. *)

From GV Require Export relation.MSem.

Lemma fle_add_l a b : fle a (fadd a b).
Proof. destruct a, b; simpl; lia. Qed.

Lemma fle_one_after i c0 : fle (Some i) c0 → fle (Some 1) (fsub (fadd c0 (Some 1)) (Some i)).
Proof. destruct c0; simpl; lia. Qed.

Lemma fle_force_after i c0 c :
  fle (Some i) c0 → fle (fadd (Some 1) c) (fsub (fadd c0 (fadd (Some 1) c)) (Some i)).
Proof. destruct c0, c; simpl; lia. Qed.

Section mrules.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  Local Ltac lt_mono := intros; eapply w_lt_mono; [eassumption|]; auto.

  Lemma msem_send W Θ Δ F e S0 x m U S aS mS Tp Tp' c0 :
    unfoldS S0 = SSeq (SSnd m U) S → hbot (payload_at m U x) = false →
    (∀ y, y ∈ heads (payload_at m U x) → W ⊢ x ≺ y) → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    tage (Some 1) Tp Tp' →
    (∀ j W' Ψ' w, W ⊑ W' → V j W' Ψ' Tp' w → V j W' Ψ' (payload_at m U x) w) →
    msem κ N W Θ Δ F e (TProd Tp (TSess S0 x aS mS)) c0 →
    msem κ N W Θ Δ F (ESend e) (TSess S x⁺ mS.1 mS) (fadd c0 (Some 1)).
  Proof.
    intros Hu Hb Hh HF Hag Hsub. apply msem_op; [exact I|apply fle_add_l|].
    intros W' j Ψv v i HW Hi Hv.
    eapply Em_send; [done|done| | |by apply fle_one_after|exact Hag| |exact Hv]; [lt_mono|lt_mono|].
    intros j' W2 Ψ' w HW2 Hw. apply (Hsub j' W2 Ψ' w); [by eapply wext_trans|done].
  Qed.

  Lemma msem_recv W Θ Δ F e S0 x m U S a mS c0 :
    unfoldS S0 = SSeq (SRcv m U) S → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    msem κ N W Θ Δ F e (TSess S0 x a mS) c0 →
    msem κ N W Θ Δ F (ERecv e) (TProd (payload_at m U x) (TSess S x⁺ mS.1 mS)) (fadd c0 (Some 1)).
  Proof.
    intros Hu HF. apply msem_op; [exact I|apply fle_add_l|]. intros W' j Ψv v i HW Hi Hv.
    eapply Em_recv; [done| |by apply fle_one_after|exact Hv]. lt_mono.
  Qed.

  Lemma msem_close W Θ Δ F e S0 x a mS c0 :
    close_ok N S0 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    msem κ N W Θ Δ F e (TSess S0 x a mS) c0 →
    msem κ N W Θ Δ F (EClose e) TUnit (fadd c0 (Some 1)).
  Proof.
    intros Hu HF. apply msem_op; [exact I|apply fle_add_l|]. intros W' j Ψv v i HW Hi Hv.
    eapply Em_close; [done| |by apply fle_one_after|exact Hv]. lt_mono.
  Qed.

  Lemma msem_select (i : bool) W Θ Δ F e S0 x S1 S2 a mS c0 :
    unfoldS S0 = SPlus S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    msem κ N W Θ Δ F e (TSess S0 x a mS) c0 →
    msem κ N W Θ Δ F (ESel i e) (TSess (if i then S2 else S1) (sel_pt x i) mS.1 mS) (fadd c0 (Some 1)).
  Proof.
    intros Hu HF. apply msem_op; [exact I|apply fle_add_l|]. intros W' j Ψv v i' HW Hi Hv.
    eapply Em_select; [done| |by apply fle_one_after|exact Hv]. lt_mono.
  Qed.

  Lemma msem_branch W Θ Δ F e S0 x S1 S2 a mS c0 :
    unfoldS S0 = SWith S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    msem κ N W Θ Δ F e (TSess S0 x a mS) c0 →
    msem κ N W Θ Δ F (EBra e)
      (TSum (TSess S1 (bra_pt x false) mS.1 mS) (TSess S2 (bra_pt x true) mS.1 mS)) (fadd c0 (Some 1)).
  Proof.
    intros Hu HF. apply msem_op; [exact I|apply fle_add_l|]. intros W' j Ψv v i HW Hi Hv.
    eapply Em_branch; [done| |by apply fle_one_after|exact Hv]. lt_mono.
  Qed.

  Lemma msem_link W Θ Δ F e S x a1 m1 a2 m2 c0 :
    tlink a1 m2 → tlink a2 m1 →
    msem κ N W Θ Δ F e (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) c0 →
    msem κ N W Θ Δ F (ELink e) TUnit c0.
  Proof.
    intros H1 H2. apply msem_op; [exact I|apply fle_refl|]. intros W' j Ψv v i HW Hi Hv.
    exact (Em_link κ N j W' Ψv _ _ _ _ _ _ _ _ v H1 H2 Hv).
  Qed.

  Lemma msem_spawn W Θ Δ F e ub lb c' a c0 :
    msem κ N W Θ Δ F e (TLolli ub lb c' TUnit TUnit a) c0 →
    msem κ N W Θ Δ F (ESpawn e) TUnit c0.
  Proof.
    apply msem_op; [exact I|apply fle_refl|]. intros W' j Ψv v i HW Hi Hv. by eapply Em_spawn.
  Qed.

  Lemma msem_force W Θ Δ F e ub c U c0 :
    ub_lt W ub F →
    msem κ N W Θ Δ F e (TBox ub c U) c0 →
    msem κ N W Θ Δ F (EForce e) U (fadd c0 (fadd (Some 1) c)).
  Proof.
    intros Hub. apply msem_op; [exact I|apply fle_add_l|].
    intros W' j Ψv v i HW Hi Hv.
    eapply Em_force; [|by apply fle_force_after|exact Hv]. by eapply ub_lt_mono.
  Qed.

  Lemma msem_new W Δ F C S m1 m2 c :
    lenv_unl Δ → (∀ W', W ⊑ W' → wranked W' → excluded_middle) → new_sem W C → tnew N m1 m2 →
    msem κ N W ∅ Δ F ENew (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) c.
  Proof.
    intros HΔ HEM HC Htk n W' ΨΘ Ψγ γ HW HT Hd HG.
    rewrite (GrelM_unl κ N _ _ _ _ _ HΔ HG), (threal_empty _ HT), map_union_empty. simpl.
    apply Em_new_any; [by apply HEM|by eapply new_sem_mono|done].
  Qed.

  Lemma msem_new_fld W Δ F y S m1 m2 c :
    lenv_unl Δ → tnew N m1 m2 →
    msem κ N W ∅ Δ F ENew (TProd (TSess S y m1.1 m1) (TSess (dual S) y‾ m2.1 m2)) c.
  Proof.
    intros HΔ Htk n W' ΨΘ Ψγ γ HW HT Hd HG.
    rewrite (GrelM_unl κ N _ _ _ _ _ HΔ HG), (threal_empty _ HT), map_union_empty. simpl.
    by apply Em_new_fld.
  Qed.

  (** E-New at Иι. S_ι × S̄_ι̅ (2026-12-14, split-fresh). *)
  Lemma msem_new_fresh W Δ F S m1 m2 c :
    lenv_unl Δ → (∀ W', W ⊑ W' → wranked W' → excluded_middle) → tnew N m1 m2 →
    msem κ N W ∅ Δ F ENew (TFresh (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) c.
  Proof.
    intros HΔ HEM Htk n W' ΨΘ Ψγ γ HW HT Hd HG.
    rewrite (GrelM_unl κ N _ _ _ _ _ HΔ HG), (threal_empty _ HT), map_union_empty. simpl.
    apply Em_new_fresh; [|done]. intros W'' HW'' Hr. apply (HEM W''); [by eapply wext_trans|done].
  Qed.
End mrules.
