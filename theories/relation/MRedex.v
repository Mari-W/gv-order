(** * Redexes of the one relation (compat/Redex.v and cost/CostRedex.v)

    One unfolding of E from its three clauses ([Em_S_intro]), β and force
    steps ([Em_beta], [Em_fstep]) and application ([Em_app]), at every
    mode. *)

From GV Require Export relation.MSub relation.MBind compat.Redex.

Section mredex.
  Context (κ : ctable) (cm : option fuel).
  Local Abbreviation V := (Vm κ cm).
  Local Abbreviation E := (Em κ cm).

  (** One unfolding of E from its three clauses, in every later world. *)
  Lemma Em_S_intro n W Ψ T F d e :
    ¬ irred e →
    (∀ W1, W ⊑ W1 → ready _ W1(mproj Ψ ∣ F, e)) →
    (∀ W1 α e', W ⊑ W1 → tstep e α e' →
       MEobl κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W1 Ψ T F d α e') →
    E n W Ψ T F d e.
  Proof.
    intros Hni Hr Hs. apply Em_iff. intros W1 HW1. split_and!.
    - intros Hi. by destruct Hni.
    - intros _. by apply Hr.
    - apply MEsteps_iff. intros α e' Hst. by apply Hs.
  Qed.

  (** A value after a step of cost c. *)
  Lemma mat_cost_val n c W Ψ T F d v :
    V n W Ψ T v → mat_cost_E n c (Em κ cm) (Em κ cm n) W Ψ T F d v.
  Proof.
    intros HV. split; [intros _; by apply Vm_Em|]. intros _ j Hj. apply Vm_Em.
    eapply Vm_down; [|exact HV]. exact (oadd_le_l _ _ _ Hj).
  Qed.

  Lemma Em_beta n W Ψ T F d e e' :
    (∀ α e'', tstep e α e'' → α = LBeta ∧ e'' = e') → tstep e LBeta e' →
    (∀ j, ole (oadd j (c_beta κ)) n → E j W Ψ T F d e') → E n W Ψ T F d e.
  Proof.
    intros Hdet Hst HE. apply Em_S_intro.
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e'' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      split.
      + intros Hc. eapply Em_mono; [done|]. apply HE. rewrite Hc. apply ole_refl.
      + intros Hc j Hj. eapply Em_mono; [done|]. by apply HE.
  Qed.

  (** A force step, at cost κ(force). It spends one unit of every busy
      end and of the frame. *)
  Lemma Em_fstep n W Ψ T F d e e' :
    (∀ α e'', tstep e α e'' → α = LForce ∧ e'' = e') → tstep e LForce e' →
    cnt cm (λ _, fspare (mpen Ψ) (mctr Ψ) (dom Ψ) ∧ fle (Some 1) d) →
    (∀ j, ole (oadd j (c_force κ)) n → E j W (mtick Ψ) T F (ftick d) e') → E n W Ψ T F d e.
  Proof.
    intros Hdet Hst Hc HE. apply Em_S_intro.
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e'' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      split; [done|]. split.
      + intros Hc0. eapply Em_mono; [done|]. apply HE. rewrite Hc0. apply ole_refl.
      + intros Hc0 j Hj. eapply Em_mono; [done|]. by apply HE.
  Qed.

  (** A call reads the captured ends at their counters, which are at
      least their counters at creation minus the credit. *)
  Lemma ccall_refl a φ : ccall a φ φ.
  Proof. split; [done|]. intros o f f' H1 H2. rewrite H1 in H2. injection H2 as <-. split; [done|apply fsub_le]. Qed.

  Lemma Em_app n W Ψ1 Ψ2 ub lb c T1 U a2 F d f w :
    Ψ1 ##ₘ Ψ2 → ub_ltu W ub F → fle c d →
    V n W Ψ1 (TLolli ub lb c T1 U a2) f → V n W Ψ2 T1 w →
    E n W (Ψ1 ∪ Ψ2) U F d (App f w).
  Proof.
    intros Hd Hub Hcd (e & -> & _ & _ & _ & H)%Vm_lolli_iff Hw.
    pose proof (Vm_val κ cm _ _ _ _ _ Hw) as Hwv.
    apply (Em_beta _ _ _ _ _ _ _ (subst1 w e)).
    - intros α e'' Hs. assert (head_step (App (Lam e) w) α e'') as Hh by head_only.
      inversion Hh; by subst.
    - by apply tstep_head, t_act_app.
    - intros j Hj. eapply (Em_ty_mono κ cm j W U U c d); [by intros|done|].
      apply H; [apply wext_refl|exact Hj|done|done|done| |].
      + destruct cm; [exact (ccall_refl _ _)|exact I].
      + eapply Vm_down; [|exact Hw]. exact (oadd_le_l _ _ _ Hj).
  Qed.
End mredex.
