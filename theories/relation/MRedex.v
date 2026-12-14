(** * Redexes of the one relation (compat/Redex.v and cost/CostRedex.v)

    One unfolding of E from its three clauses ([Em_S_intro]), β and force
    steps ([Em_beta], [Em_fstep]) and application ([Em_app]), at every
    mode. *)

From GV Require Export relation.MSub relation.MBind compat.Redex.

Section mredex.
  Context (κ : ctable) (cm : option mode).
  Local Abbreviation V := (Vm κ cm).
  Local Abbreviation E := (Em κ cm).

  (** One unfolding of E from its three clauses, in every later world. *)
  Lemma Em_S_intro n W Ψ T F d e :
    plain T → ¬ irred e →
    (∀ W1, W ⊑ W1 → ready _ W1(mproj Ψ ∣ F, e)) →
    (∀ W1 α e', W ⊑ W1 → tstep e α e' →
       MEobl_r κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W1 Ψ T F d α e') →
    E n W Ψ T F d e.
  Proof.
    intros Hp Hni Hr Hs. apply Em_iff, MEbody_intro; [done|]. intros W1 HW1. split_and!.
    - intros Hi. by destruct Hni.
    - intros _. by apply Hr.
    - apply MEsteps_r_iff. intros α e' Hst. by apply Hs.
  Qed.

  (** A value after a step of cost c. *)
  Lemma mat_cost_val n c W Ψ T F d v :
    V n W Ψ T v → mat_cost_E n c (Em κ cm) (Em κ cm n) W Ψ T F d v.
  Proof.
    intros HV. split; [intros _; by apply Vm_Em|]. intros _ j Hj. apply Vm_Em.
    eapply Vm_down; [|exact HV]. exact (oadd_le_l _ _ _ Hj).
  Qed.

  Lemma Em_beta_plain n W Ψ T F d e e' :
    plain T →
    (∀ α e'', tstep e α e'' → α = LBeta ∧ e'' = e') → tstep e LBeta e' →
    (∀ j, ole (oadd j (c_beta κ)) n → E j W Ψ T F d e') → E n W Ψ T F d e.
  Proof.
    intros Hp Hdet Hst HE. apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e'' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      split.
      + intros Hc. eapply Em_mono; [done|]. apply HE. rewrite Hc. apply ole_refl.
      + intros Hc j Hj. eapply Em_mono; [done|]. by apply HE.
  Qed.

  (** At a И type a step continues at every placement (2026-12-14,
      split-fresh), by induction on the number of leading И. *)
  Lemma Em_beta n W Ψ T F d e e' :
    (∀ α e'', tstep e α e'' → α = LBeta ∧ e'' = e') → tstep e LBeta e' →
    (∀ j, ole (oadd j (c_beta κ)) n → E j W Ψ T F d e') → E n W Ψ T F d e.
  Proof.
    intros Hdet Hst. remember (fdepth T) as k eqn:Hk. revert W T Hk.
    induction k as [k IHk] using lt_wf_ind; intros W T Hk HE.
    destruct T as [| | | | | | | | | | |T0]; try (by eapply Em_beta_plain; [done|exact Hdet|exact Hst|exact HE]).
    apply Em_fresh_iff. intros W1 ρ HW1 Hρ. simpl in Hk.
    eapply (IHk (fdepth (placed T0 ρ))); [destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia|done|].
    intros j Hj. specialize (HE j Hj). rewrite Em_fresh_iff in HE. by apply HE.
  Qed.

  (** A force step, at cost κ(force). It spends one unit of every busy
      end and of the frame. *)
  Lemma Em_fstep_plain n W Ψ T F d e e' :
    plain T →
    (∀ α e'', tstep e α e'' → α = LForce ∧ e'' = e') → tstep e LForce e' →
    cnt cm (λ _, fspare (mpen Ψ) (mctr Ψ) (dom Ψ) ∧ fle (Some 1) d) →
    (∀ j, ole (oadd j (c_force κ)) n → E j W (mtick Ψ) T F (ftick d) e') → E n W Ψ T F d e.
  Proof.
    intros Hp Hdet Hst Hc HE. apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e'' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      split; [done|]. split.
      + intros Hc0. eapply Em_mono; [done|]. apply HE. rewrite Hc0. apply ole_refl.
      + intros Hc0 j Hj. eapply Em_mono; [done|]. by apply HE.
  Qed.

  Lemma Em_fstep n W Ψ T F d e e' :
    (∀ α e'', tstep e α e'' → α = LForce ∧ e'' = e') → tstep e LForce e' →
    cnt cm (λ _, fspare (mpen Ψ) (mctr Ψ) (dom Ψ) ∧ fle (Some 1) d) →
    (∀ j, ole (oadd j (c_force κ)) n → E j W (mtick Ψ) T F (ftick d) e') → E n W Ψ T F d e.
  Proof.
    intros Hdet Hst Hc. remember (fdepth T) as k eqn:Hk. revert W Ψ T Hk Hc.
    induction k as [k IHk] using lt_wf_ind; intros W Ψ T Hk Hc HE.
    destruct T as [| | | | | | | | | | |T0]; try (by eapply Em_fstep_plain; [done|exact Hdet|exact Hst|exact Hc|exact HE]).
    apply Em_fresh_iff. intros W1 ρ HW1 Hρ. simpl in Hk.
    eapply (IHk (fdepth (placed T0 ρ))); [destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia|done|done|].
    intros j Hj. specialize (HE j Hj). rewrite Em_fresh_iff in HE. by apply HE.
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
    intros Hd Hub Hcd (e & -> & _ & _ & H)%Vm_lolli_iff Hw.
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

(** ** Helpers on one environment *)

Lemma mtick_empty : mtick ∅ = ∅.
Proof. apply fmap_empty. Qed.

Lemma mtick_singleton o sx fm : mtick {[o := (sx, fm)]} = {[o := (sx, ctick fm)]}.
Proof. unfold mtick. by rewrite map_fmap_singleton. Qed.

Lemma mtick_mfsub Ψ : mtick Ψ = mfsub (Some 1) Ψ.
Proof. done. Qed.

(** An action on the end o of a value next to the ends Ψw, all of which
    have a unit to spare. *)
Lemma cact_union N Ψw o sx fm d :
  Ψw !! o = None → N = None ∨ unfoldS sx.1 ≠ SSkip → fle (Some 1) d → cabove (Some 1) (mpen Ψw) (mctr Ψw) →
  cact N d (mpen (Ψw ∪ {[o := (sx, fm)]})) (mctr (Ψw ∪ {[o := (sx, fm)]})) o.
Proof.
  intros Ho Hs Hd Hab. split_and!.
  - destruct Hs as [Hs|Hs]; [by left|right].
    intros (S' & HS & Hi). rewrite lookup_mpen, lookup_union_r, lookup_singleton_eq in HS by done.
    injection HS as <-. done.
  - rewrite dom_mctr, dom_union_L, dom_singleton_L. set_solver.
  - intros o' f' Ho' Hf' Hn. rewrite dom_mctr, dom_union_L, dom_singleton_L in Ho'.
    assert (o' ≠ o) as Hne by set_solver.
    rewrite mctr_union, lookup_union_l in Hf'; [|by rewrite lookup_mctr, lookup_singleton_ne].
    apply (Hab o' f' Hf'). intros (S' & HS & Hi). apply Hn. exists S'. split; [|done].
    rewrite mpen_union. apply lookup_union_Some_l. done.
  - done.
Qed.

Lemma cact_single N o sx fm d :
  N = None ∨ unfoldS sx.1 ≠ SSkip → fle (Some 1) d →
  cact N d (mpen {[o := (sx, fm)]}) (mctr {[o := (sx, fm)]}) o.
Proof.
  intros Hs Hd. rewrite <-(left_id_L ∅ (∪) {[o := (sx, fm)]}).
  apply cact_union; [apply lookup_empty|done|done|].
  intros o' f' Hf'. by rewrite lookup_mctr, lookup_empty in Hf'.
Qed.


(** ** Sessions up to ⊑, the protocol held below the type *)

Local Ltac shd_inv Hq Hu :=
  apply ssub_hd in Hq; unfold sub_step in Hq; rewrite (hd_of _ _ Hu) in Hq; simpl in Hq.

Lemma ssub_unfold_snd s S0 m T S :
  ssub s S0 → unfoldS S0 = SSeq (SSnd m T) S →
  ∃ T' S', unfoldS s = SSeq (SSnd m T') S' ∧ crT T T' ∧ ssub S' S.
Proof.
  intros Hq Hu. shd_inv Hq Hu.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_rcv s S0 m T S :
  ssub s S0 → unfoldS S0 = SSeq (SRcv m T) S →
  ∃ T' S', unfoldS s = SSeq (SRcv m T') S' ∧ crT T' T ∧ ssub S' S.
Proof.
  intros Hq Hu. shd_inv Hq Hu.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_plus s S0 S1 S2 :
  ssub s S0 → unfoldS S0 = SPlus S1 S2 →
  ∃ S1' S2', unfoldS s = SPlus S1' S2' ∧ ssub S1' S1 ∧ ssub S2' S2.
Proof.
  intros Hq Hu. shd_inv Hq Hu.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_with s S0 S1 S2 :
  ssub s S0 → unfoldS S0 = SWith S1 S2 →
  ∃ S1' S2', unfoldS s = SWith S1' S2' ∧ ssub S1' S1 ∧ ssub S2' S2.
Proof.
  intros Hq Hu. shd_inv Hq Hu.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

(** ** Session operators, creations and force at mode Some N *)

Section mredex_some.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  Lemma mat_cost_payload n c W Ψ T v :
    V n W Ψ T v → mat_cost_V n c (Vm κ (Some N)) (Vm κ (Some N) n) W Ψ T v.
  Proof.
    intros HV. split; [by intros _|]. intros _ j Hj _. eapply Vm_down; [|exact HV]. by apply olt_ole.
  Qed.

  Lemma Em_send n W Ψ m U S0 S x aS mS Tp Tp' F d v :
    unfoldS S0 = SSeq (SSnd m U) S → hbot (payload_at m U x) = false →
    (∀ y, y ∈ heads (payload_at m U x) → W ⊢ x ≺ y) → (∀ y, y ∈ F → W ⊢ x ≺ y) →
    fle (Some 1) d → tage (Some 1) Tp Tp' →
    (∀ j W' Ψ' w, W ⊑ W' → V j W' Ψ' Tp' w → V j W' Ψ' (payload_at m U x) w) →
    V n W Ψ (TProd Tp (TSess S0 x aS mS)) v →
    E n W Ψ (TSess S x⁺ mS.1 mS) F d (ESend v).
  Proof.
    intros Hu Hb Hh HF Hd Ha Hts HV.
    apply Vm_prod_iff in HV as (w & vo & Ψw & Ψo & -> & Hdj & -> & Hw & Ho).
    apply Vm_sess_iff in Ho as (o & s' & fm & -> & -> & Hs' & Hc). simpl in Hc.
    destruct Hc as (Hfm & Hsub & Hfa).
    destruct (seqv_unfold_snd _ _ _ _ _ Hs' Hu) as (U' & S' & Hu' & HU & HS).
    destruct (ssub_unfold_snd _ _ _ _ _ Hsub Hu) as (U'' & S'' & Hu'' & HU2 & HS2).
    rewrite Hu' in Hu''. injection Hu'' as E1 E2. subst U'' S''.
    pose proof (Vm_val κ (Some N) _ _ _ _ _ Hw) as Hwv.
    assert (V n W (mtick Ψw) (payload_at m U x) w) as Hw'.
    { apply Hts; [apply wext_refl|]. rewrite mtick_mfsub. exact (Vm_age κ N _ _ _ _ _ _ _ Ha Hw). }
    pose proof (Vm_age_above κ N _ _ _ _ _ _ _ Ha Hw) as Hab.
    assert (Ψw !! o = None) as Hwo by (eapply map_disjoint_Some_r; [exact Hdj|apply lookup_singleton_eq]).
    assert (mproj Ψw ##ₘ {[o := (s', x)]}) as Hdj'.
    { pose proof (proj1 (mdisj _ _) Hdj) as H. by rewrite mproj_singleton in H. }
    assert (tstep (ESend (Pair w (Chan o))) (LSess (SSend o w)) (Chan o)) as Hst
      by (by apply tstep_head, t_act_send).
    assert (∀ α e', tstep (ESend (Pair w (Chan o))) α e' →
              α = LSess (SSend o w) ∧ e' = Chan o) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|simpl; by rewrite andb_True].
      inversion Hs; by subst. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 HW1. rewrite mproj_union, mproj_singleton. simpl.
      eapply (ready_on _ _ _ _ o s' x); [simpl; tauto|eexists _, _; split; [exact Hst|simpl; set_solver]| | | |].
      + intros σ e' Hs. destruct (Hdet _ _ Hs) as [[= ->] _]. done.
      + apply lookup_union_Some_r; [done|apply lookup_singleton_eq].
      + intros o' S2 x' Hx' Hne. apply lookup_union_Some_raw in Hx' as [Hx'|[_ Hx']].
        * rewrite <-(mproj_mtick Ψw) in Hx'.
          destruct (Vm_heads κ (Some N) _ _ _ _ _ Hw' Hb o' S2 x' Hx') as (h & Hh' & Hle).
          eapply w_lt_mono; [exact HW1|].
          destruct Hle as [<-|Hlt]; [by apply Hh|eapply w_lt_trans; [by apply Hh|exact Hlt]].
        * by apply lookup_singleton_Some in Hx' as [? _].
      + intros y Hy. eapply w_lt_mono; [done|by apply HF].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      exists s', x, fm, m, U', S', Ψw, ∅. split_and!.
      + apply lookup_union_Some_r; [done|apply lookup_singleton_eq].
      + done.
      + apply map_disjoint_empty_r.
      + rewrite map_union_empty, delete_union, delete_singleton_eq, map_union_empty.
        by apply delete_id.
      + apply cact_union; [done|right; simpl; by rewrite Hu'|done|done].
      + apply mat_cost_payload. eapply Vm_mono; [exact HW1|].
        exact (Vm_payload_crT κ N m U U' x _ _ _ _ HU2 Hw').
      + rewrite mtick_empty, insert_empty. apply mat_cost_val.
        apply Vm_sess_intro; [done|]. simpl. rewrite Hfm. split_and!; [done|done|apply fle_refl].
  Qed.

  Lemma Em_recv n W Ψ m U S0 S x a mS F d v :
    unfoldS S0 = SSeq (SRcv m U) S → (∀ y, y ∈ F → W ⊢ x ≺ y) → fle (Some 1) d →
    V n W Ψ (TSess S0 x a mS) v →
    E n W Ψ (TProd (payload_at m U x) (TSess S x⁺ mS.1 mS)) F d (ERecv v).
  Proof.
    intros Hu HF Hd HV.
    apply Vm_sess_iff in HV as (o & s' & fm & -> & -> & Hs' & Hc). simpl in Hc.
    destruct Hc as (Hfm & Hsub & Hfa).
    destruct (seqv_unfold_rcv _ _ _ _ _ Hs' Hu) as (U' & S' & Hu' & HU & HS).
    destruct (ssub_unfold_rcv _ _ _ _ _ Hsub Hu) as (U'' & S'' & Hu'' & HU2 & HS2).
    rewrite Hu' in Hu''. injection Hu'' as E1 E2. subst U'' S''.
    assert (tstep (ERecv (Chan o)) (LSess (SRecv o EUnit)) (Pair EUnit (Chan o))) as Hst
      by (by apply tstep_head, t_act_recv).
    assert (∀ α e', tstep (ERecv (Chan o)) α e' →
              ∃ w, α = LSess (SRecv o w) ∧ e' = Pair w (Chan o) ∧ is_val w) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; subst; eauto. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 HW1. rewrite mproj_singleton. simpl.
      eapply (ready_on _ _ _ _ o s' x); [simpl; tauto|eexists _, _; split; [exact Hst|simpl; set_solver]| | | |].
      + intros σ e' Hs. by destruct (Hdet _ _ Hs) as (w & [= ->] & _).
      + apply lookup_singleton_eq.
      + intros o' Sx x' Hx' Hne. by apply lookup_singleton_Some in Hx' as [? _].
      + intros y Hy. eapply w_lt_mono; [done|by apply HF].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as (w & -> & -> & Hwv). simpl.
      exists s', x, fm, m, U', S'. split_and!; [apply lookup_singleton_eq|done| |].
      { apply cact_single; [right; simpl; by rewrite Hu'|done]. }
      intros j Ψin Hj Hdin Hw. apply Vm_Em.
      rewrite mtick_singleton, insert_singleton_eq.
      assert (Ψin !! o = None) as Hio
        by (eapply map_disjoint_Some_l; [exact Hdin|apply lookup_singleton_eq]).
      rewrite map_union_comm by (by apply map_disjoint_singleton_l).
      apply Vm_pair; [by apply map_disjoint_singleton_r|..].
      + exact (Vm_payload_crT κ N m U' U x _ _ _ _ HU2 Hw).
      + apply Vm_sess_intro; [done|]. simpl. rewrite Hfm. split_and!; [done|done|apply fle_refl].
  Qed.

  Lemma Em_close n W Ψ S0 x a mt F d v :
    close_ok N S0 → (∀ y, y ∈ F → W ⊢ x ≺ y) → fle (Some 1) d →
    V n W Ψ (TSess S0 x a mt) v → E n W Ψ TUnit F d (EClose v).
  Proof.
    intros Hu HF Hd HV.
    apply Vm_sess_iff in HV as (o & s' & fm & -> & -> & Hs' & Hc).
    pose proof (proj2 (close_ok_seqv _ _ _ Hs') Hu) as Hu'.
    assert (tstep (EClose (Chan o)) (LSess (SClose o)) EUnit) as Hst
      by (by apply tstep_head, t_act_close).
    assert (∀ α e', tstep (EClose (Chan o)) α e' → α = LSess (SClose o) ∧ e' = EUnit) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 HW1. rewrite mproj_singleton. simpl.
      eapply (ready_on _ _ _ _ o s' x); [simpl; tauto|eexists _, _; split; [exact Hst|simpl; set_solver]| | | |].
      + intros σ e' Hs. by destruct (Hdet _ _ Hs) as [[= ->] _].
      + apply lookup_singleton_eq.
      + intros o' Sx x' Hx' Hne. by apply lookup_singleton_Some in Hx' as [? _].
      + intros y Hy. eapply w_lt_mono; [done|by apply HF].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      exists s', x, fm. split_and!; [apply lookup_singleton_eq|done| |].
      + apply cact_single; [destruct Hu' as [Hu'|[-> _]]; [right; simpl; by rewrite Hu'|by left]|done].
      + rewrite delete_singleton_eq, mtick_empty. apply mat_cost_val. apply Vm_unit.
  Qed.

  Lemma Em_select (i : bool) n W Ψ S0 x S1 S2 a mS F d v :
    unfoldS S0 = SPlus S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) → fle (Some 1) d →
    V n W Ψ (TSess S0 x a mS) v →
    E n W Ψ (TSess (if i then S2 else S1) (sel_pt x i) mS.1 mS) F d (ESel i v).
  Proof.
    intros Hu HF Hd HV.
    apply Vm_sess_iff in HV as (o & s' & fm & -> & -> & Hs' & Hc). simpl in Hc.
    destruct Hc as (Hfm & Hsub & Hfa).
    destruct (seqv_unfold_plus _ _ _ _ Hs' Hu) as (S1' & S2' & Hu' & H1 & H2).
    destruct (ssub_unfold_plus _ _ _ _ Hsub Hu) as (S1'' & S2'' & Hu'' & G1 & G2).
    rewrite Hu' in Hu''. injection Hu'' as E1 E2. subst S1'' S2''.
    assert (tstep (ESel i (Chan o)) (LSess (SSel o i)) (Chan o)) as Hst
      by (by apply tstep_head, t_act_select).
    assert (∀ α e', tstep (ESel i (Chan o)) α e' → α = LSess (SSel o i) ∧ e' = Chan o) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 HW1. rewrite mproj_singleton. simpl.
      eapply (ready_on _ _ _ _ o s' x); [simpl; tauto|eexists _, _; split; [exact Hst|simpl; set_solver]| | | |].
      + intros σ e' Hs. by destruct (Hdet _ _ Hs) as [[= ->] _].
      + apply lookup_singleton_eq.
      + intros o' Sx x' Hx' Hne. by apply lookup_singleton_Some in Hx' as [? _].
      + intros y Hy. eapply w_lt_mono; [done|by apply HF].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      exists s', x, fm, S1', S2'. split_and!; [apply lookup_singleton_eq|done| |].
      + apply cact_single; [right; simpl; by rewrite Hu'|done].
      + rewrite mtick_singleton, insert_singleton_eq. apply mat_cost_val.
        apply Vm_sess_intro; [by destruct i|]. simpl. rewrite Hfm.
        split_and!; [done|by destruct i|apply fle_refl].
  Qed.

  Lemma Em_branch n W Ψ S0 x S1 S2 a mS F d v :
    unfoldS S0 = SWith S1 S2 → (∀ y, y ∈ F → W ⊢ x ≺ y) → fle (Some 1) d →
    V n W Ψ (TSess S0 x a mS) v →
    E n W Ψ (TSum (TSess S1 (bra_pt x false) mS.1 mS) (TSess S2 (bra_pt x true) mS.1 mS)) F d (EBra v).
  Proof.
    intros Hu HF Hd HV.
    apply Vm_sess_iff in HV as (o & s' & fm & -> & -> & Hs' & Hc). simpl in Hc.
    destruct Hc as (Hfm & Hsub & Hfa).
    destruct (seqv_unfold_with _ _ _ _ Hs' Hu) as (S1' & S2' & Hu' & H1 & H2).
    destruct (ssub_unfold_with _ _ _ _ Hsub Hu) as (S1'' & S2'' & Hu'' & G1 & G2).
    rewrite Hu' in Hu''. injection Hu'' as E1 E2. subst S1'' S2''.
    assert (tstep (EBra (Chan o)) (LSess (SBra o false)) (Inj false (Chan o))) as Hst
      by (by apply tstep_head, t_act_branch).
    assert (∀ α e', tstep (EBra (Chan o)) α e' →
              ∃ i, α = LSess (SBra o i) ∧ e' = Inj i (Chan o)) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; subst; eauto. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 HW1. rewrite mproj_singleton. simpl.
      eapply (ready_on _ _ _ _ o s' x); [simpl; tauto|eexists _, _; split; [exact Hst|simpl; set_solver]| | | |].
      + intros σ e' Hs. by destruct (Hdet _ _ Hs) as (i & [= ->] & _).
      + apply lookup_singleton_eq.
      + intros o' Sx x' Hx' Hne. by apply lookup_singleton_Some in Hx' as [? _].
      + intros y Hy. eapply w_lt_mono; [done|by apply HF].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as (i & -> & ->). simpl.
      exists s', x, fm, S1', S2'. split_and!; [apply lookup_singleton_eq|done| |].
      + apply cact_single; [right; simpl; by rewrite Hu'|done].
      + rewrite mtick_singleton, insert_singleton_eq. apply mat_cost_val.
        apply (Vm_inj κ (Some N) i). destruct i; simpl;
          (apply Vm_sess_intro; [done|]); simpl; rewrite Hfm; split_and!; try done; apply fle_refl.
  Qed.

  Lemma Em_link n W Ψ S x a1 m1 a2 m2 F d v :
    tlink a1 m2 → tlink a2 m1 →
    V n W Ψ (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) v → E n W Ψ TUnit F d (ELink v).
  Proof.
    intros Hl1 Hl2 HV.
    apply Vm_prod_iff in HV as (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
    apply Vm_sess_iff in H1 as (o1 & s1 & fm1 & -> & -> & Hs1 & Hc1).
    apply Vm_sess_iff in H2 as (o2 & s2 & fm2 & -> & -> & Hs2 & Hc2). simpl in Hc1, Hc2.
    destruct Hc1 as (Hm1 & Hq1 & Hf1), Hc2 as (Hm2 & Hq2 & Hf2).
    assert (o1 ≠ o2) as Hne.
    { intros ->. pose proof (map_disjoint_Some_l _ _ o2 _ Hd (lookup_singleton_eq _ _)) as Hc.
      by rewrite lookup_singleton_eq in Hc. }
    assert (tstep (ELink (Pair (Chan o1) (Chan o2))) (LSess (SLink ({[o1]} ∪ {[o2]}))) EUnit) as Hst
      by (by apply tstep_head, t_act_link).
    assert (∀ α e', tstep (ELink (Pair (Chan o1) (Chan o2))) α e' →
              α = LSess (SLink ({[o1]} ∪ {[o2]})) ∧ e' = EUnit) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _ Hs. split.
      + exists o1.
        split; [rewrite mproj_union, dom_union_L, !mproj_singleton, !dom_singleton_L; set_solver|].
        eexists _, _. split; [exact Hst|simpl; set_solver].
      + left. by eexists _, _.
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      exists o1, o2, s1, s2, x, fm1, fm2. split_and!; [done|done| | |by eapply sdual_of| |].
      + by apply lookup_union_Some_l, lookup_singleton_eq.
      + apply lookup_union_Some_r; [done|apply lookup_singleton_eq].
      + split.
        * exists o1, o2, s1, s2. split_and!; [done|done| | |].
          -- rewrite mpen_union. apply lookup_union_Some_l.
             by rewrite lookup_mpen, lookup_singleton_eq.
          -- rewrite mpen_union. apply lookup_union_Some_r.
             { apply map_disjoint_dom. rewrite !dom_mpen. by apply map_disjoint_dom. }
             by rewrite lookup_mpen, lookup_singleton_eq.
          -- pose proof (ssub_dual _ _ Hq2) as Hd2. rewrite dual_involutive in Hd2.
             eapply ssub_trans; [exact Hq1|exact Hd2].
        * intros p1 p2 q1 q2 Hos Hne' G1 G2.
          rewrite mctr_union in G1, G2.
          assert (Hl : ∀ o p, (mctr {[o1 := ((s1, x), fm1)]} ∪ mctr {[o2 := ((s2, x‾), fm2)]}) !! o = Some p →
                    (o = o1 ∧ p = fm1) ∨ (o = o2 ∧ p = fm2)).
          { intros o p Ho. rewrite !lookup_union, !lookup_mctr in Ho.
            destruct (decide (o = o1)) as [->|N1].
            - rewrite lookup_singleton_eq, (lookup_singleton_ne o2 o1) in Ho by done.
              simpl in Ho. injection Ho as <-. by left.
            - rewrite (lookup_singleton_ne o1 o) in Ho by done.
              destruct (decide (o = o2)) as [->|N2].
              + rewrite lookup_singleton_eq in Ho. simpl in Ho. injection Ho as <-. by right.
              + rewrite (lookup_singleton_ne o2 o) in Ho by done. simpl in Ho. done. }
          destruct (Hl _ _ G1) as [[-> ->]|[-> ->]], (Hl _ _ G2) as [[-> ->]|[-> ->]]; simpl; try done.
          -- rewrite Hm2, Hm1. split; [exact (tlink_mono _ _ _ Hf1 Hl1)|exact (tlink_mono _ _ _ Hf2 Hl2)].
          -- rewrite Hm2, Hm1. split; [exact (tlink_mono _ _ _ Hf2 Hl2)|exact (tlink_mono _ _ _ Hf1 Hl1)].
      + match goal with |- context [delete o1 (delete o2 ?m)] =>
          assert (delete o1 (delete o2 m) = ∅) as -> end.
        { apply map_eq. intros k. rewrite lookup_empty.
          destruct (decide (k = o1)) as [->|K1]; [by rewrite lookup_delete_eq|].
          rewrite lookup_delete_ne by done.
          destruct (decide (k = o2)) as [->|K2]; [by rewrite lookup_delete_eq|].
          rewrite lookup_delete_ne by done.
          apply lookup_union_None. split; by apply lookup_singleton_ne. }
        apply mat_cost_val. apply Vm_unit.
  Qed.

  (** F-Spawn: the thunk at (∗ ⊸^⊤_⊥ [∞] ∗)^0. A value at
      (∗ ⊸^ub_lb [c] ∗)^a is one, its body read at a frame that rises to ∞
      and at counters at least the current ones. *)
  Lemma Em_spawn n W Ψ ub lb c' a F d v :
    V n W Ψ (TLolli ub lb c' TUnit TUnit a) v → E n W Ψ TUnit F d (ESpawn v).
  Proof.
    intros HV. pose proof (Vm_val κ (Some N) _ _ _ _ _ HV) as Hv.
    assert (tstep (ESpawn v) (LSpawn v) EUnit) as Hst by (by apply tstep_head, t_act_spawn).
    assert (∀ α e', tstep (ESpawn v) α e' → α = LSpawn v ∧ e' = EUnit) as Hdet.
    { intros α e' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst. }
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e' HW1 Hs. destruct (Hdet _ _ Hs) as [-> ->]. simpl.
      exists Ψ, ∅. split_and!.
      + apply map_disjoint_empty_r.
      + by rewrite map_union_empty.
      + pose proof (Vm_mono κ (Some N) _ _ _ _ _ _ HW1 HV) as HV1.
        apply Vm_lolli_iff in HV1 as (e & -> & _ & Hab & H).
        exists e. split_and!; [done|done| |].
        { simpl. intros o f _ _. destruct f as [[f|] m]; simpl; [lia|done]. }
        intros W' j Ψ0 Ψ' w F0 HW Hj Hd Hub Hp Hc. simpl in Hub. subst F0.
        assert (cnt (Some N) (λ _, ccall a (mctr Ψ) (mctr Ψ0))) as Hc'.
        { simpl in Hc |- *. eapply ccall_anti; [|exact Hc]. destruct a; simpl; [lia|done]. }
        split.
        * intros Hjn Hw. eapply (Em_ty_mono κ (Some N) j W' TUnit TUnit c' None); [by intros|apply fle_inf|].
          apply H; [done|done|done|apply ub_ltu_empty|done|done|done].
        * intros Hb [-> ->]. eapply (Em_ty_mono κ (Some N) n W' TUnit TUnit c' None); [by intros|apply fle_inf|].
          apply H; [done|rewrite Hb, oadd_0; apply ole_refl|done|apply ub_ltu_empty|done|done|apply Vm_unit].
      + apply mat_cost_val. apply Vm_unit.
  Qed.

  Lemma Em_force n W Ψ ub c U F d v :
    ub_lt W ub F → fle (fadd (Some 1) c) d →
    V n W Ψ (TBox ub c U) v →
    E n W Ψ U F d (EForce v).
  Proof.
    intros Hub Hcd (-> & e & -> & H)%Vm_box_iff.
    apply (Em_fstep κ (Some N) _ _ _ _ _ _ _ (subst1 (EBox e) e)).
    - intros α e'' Hs. apply op_head_only in Hs; [|done]. inversion Hs; by subst.
    - by apply tstep_head, t_act_force.
    - simpl. split; [intros o f Ho; set_solver|]. destruct c, d; simpl in *; try done; lia.
    - intros j Hj. rewrite mtick_empty.
      eapply (Em_ty_mono κ (Some N) j W _ _ c (ftick d)); [by intros| |].
      + destruct c as [c|], d as [d|]; unfold ftick, fsub, fadd, fle in *; simpl in *; try done; lia.
      + apply (H W j F (wext_refl W) Hj). by apply ub_ltu_of.
  Qed.

  (** ** Creation *)

  Lemma Vm_newpair n W c S y m1 m2 :
    V n W (mnew c S y m1 m2 ∅) (TProd (TSess S y m1.1 m1) (TSess (dual S) y‾ m2.1 m2))
      (Pair (Chan c⁺) (Chan c⁻)).
  Proof.
    unfold mnew. rewrite insert_empty, insert_union_singleton_l.
    apply Vm_pair; [apply map_disjoint_singleton_l, lookup_singleton_ne; done| |].
    - apply Vm_sess_intro; [apply seqv_refl|]. simpl. split_and!; [done|apply ssub_refl|apply fle_refl].
    - apply Vm_sess_intro; [apply seqv_refl|]. simpl. split_and!; [done|apply ssub_refl|apply fle_refl].
  Qed.

  (** A creation at a field: the point is fixed, the world stays, the
      ends start at their tickets. *)
  Lemma Em_new_fld n W y S m1 m2 F d :
    tnew N m1 m2 →
    E n W ∅ (TProd (TSess S y m1.1 m1) (TSess (dual S) y‾ m2.1 m2)) F d ENew.
  Proof.
    intros Hm.
    assert (tstep ENew (LNew "") (Pair (Chan ""⁺) (Chan ""⁻))) as Hst
      by (by apply tstep_head, t_act_new).
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e' HW1 Hs. destruct (ENew_step _ _ Hs) as (c & -> & ->). simpl.
      intros _. exists S, y, W1, m1, m2. split_and!; [apply wext_refl|done|].
      apply mat_cost_val, Vm_newpair.
  Qed.

  (** A creation at a fresh base, from the creation of the relation at
      mode None, which picks the point and grows the world. The session
      type is the one of the type, and the ends start at their tickets. *)
  Lemma Em_new_of n W C S m1 m2 F d :
    (∀ n' F', Erel κ n' W ∅ (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2)))
                F' ENew) →
    tnew N m1 m2 →
    E n W ∅ (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) F d ENew.
  Proof.
    intros Hold Hm.
    assert (tstep ENew (LNew "") (Pair (Chan ""⁺) (Chan ""⁻))) as Hst
      by (by apply tstep_head, t_act_new).
    apply Em_S_intro; [done|..].
    - intros Hi. exact (Hi _ _ Hst).
    - intros W1 _. eapply ready_tau; [exact Hst|done].
    - intros W1 α e' HW1 Hs. destruct (ENew_step _ _ Hs) as (c & -> & ->). simpl.
      intros Hc. rewrite mproj_empty in Hc.
      pose proof (Hold (oadd n (c_new κ)) F) as HO. apply Erel_iff in HO.
      destruct (Erel_body_elim _ _ _ _ _ _ _ _ _ HO HW1) as (_ & _ & _ & _ & Hnew & _).
      assert (tstep ENew (LNew c) (Pair (Chan c⁺) (Chan c⁻))) as Hstc
        by (by apply tstep_head, t_act_new).
      destruct (Hnew c _ Hstc Hc) as (S' & π & W' & HW' & Hac).
      assert (Vrel κ n W' (new_env c S' π ∅)
                (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2)))
                (Pair (Chan c⁺) (Chan c⁻))) as HV.
      { destruct (decide (c_new κ = 0)) as [H0|H0].
        - pose proof (proj1 Hac H0) as HE. rewrite H0, oadd_0 in HE.
          apply (Erel_stop κ _ _ _ _ _ _ HE). by apply val_irred.
        - pose proof (proj2 Hac H0 n (ole_refl _)) as HE.
          apply (Erel_stop κ _ _ _ _ _ _ HE). by apply val_irred. }
      apply (Vrel_ex_iff _ _ _ _ LBot) in HV as (_ & xs & Hxs & HC & _).
      destruct xs as [|y [|]]; simpl in Hxs; try lia.
      exists S, y, W', m1, m2. split_and!; [done|done|].
      apply mat_cost_val. apply (Vm_ex_iff _ _ _ _ _ LBot). split; [done|].
      exists [y]. split_and!; [done|done|]. rewrite ty_inst_newpair. apply Vm_newpair.
  Qed.

  Lemma Em_new (EM : excluded_middle) n W C S m1 m2 F d :
    wranked W → gen_new_sem W C → tnew N m1 m2 →
    E n W ∅ (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) F d ENew.
  Proof. intros HR HG Hm. apply Em_new_of; [|done]. intros n' F'. by apply Erel_new. Qed.

  Lemma Em_new_acyc n W C S m1 m2 F d :
    wstrict W → acyc_new_sem W C → tnew N m1 m2 →
    E n W ∅ (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) F d ENew.
  Proof. intros HS HA Hm. apply Em_new_of; [|done]. intros n' F'. by apply Erel_new_acyc. Qed.

  Lemma Em_new_any n W C S m1 m2 F d :
    (wranked W → excluded_middle) → new_sem W C → tnew N m1 m2 →
    E n W ∅ (TEx LBot 1 C (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) F d ENew.
  Proof. intros HEM HN Hm. apply Em_new_of; [|done]. intros n' F'. by apply Erel_new_any. Qed.

  (** E-New (2026-12-14, split-fresh): a creation at every placement.
      At an existing point the world stays ([Em_new_fld]), at a fresh
      base under a constraint the world admits it grows ([Em_new_any]). *)
  Lemma Em_new_fresh n W S m1 m2 F d :
    (∀ W', W ⊑ W' → wranked W' → excluded_middle) → tnew N m1 m2 →
    E n W ∅ (TFresh (TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2))) F d ENew.
  Proof.
    intros HEM Hm. apply Em_fresh_iff. intros W1 [p|C] HW1 Hρ; simpl.
    - rewrite ty_inst_newpair. by apply Em_new_fld.
    - apply Em_new_any; [by apply HEM|done|done].
  Qed.
End mredex_some.
