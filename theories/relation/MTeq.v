(** * Types up to ≈ and lowered credits in the one relation, at every mode

    E reads its result type only through V ([Em_ty_mono]). At mode
    [Some N] V is invariant under ≈ of types ([Vm_teq]) and a payload
    moves to a type with lowered credits ([Vm_crT], [Vm_payload_crT]).
    The forms of a session subtype ([ssub_unfold_rcv_up], [pdual_snd]).
    Moved here from relation/MSub.v and soup/Sessions.v, so that P-Connect
    at every mode can read them. *)

From GV Require Export relation.MPClosure compat.Blind.

Lemma crT_pinst T : ∀ σ U, crT T U → crT (pinst_ty σ T) (pinst_ty σ U).
Proof.
  induction T as [|ub lb c T1 IH1 T2 IH2 a|T1 IH1 T2 IH2|T1 IH1 T2 IH2
                 |ub c U IHU|s x a mt|m T1 IHT|m T1 IHT|k T1 IHT|lb C T1 IHT ac|lb C T1 IHT|T1 IHT];
    intros σ [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|ub' c' U'|s' x' a' mt'|m' U1|m' U1|k' U1|lb' C' U1 ac'|lb' C' U1|U1] H;
    simpl in H |- *; try done; destruct_and?; subst; split_and?; auto using teq_pinst.
  - by apply (teq_pinst σ (TBox ub c U) (TBox ub' c' U')).
  - by apply (teq_pinst σ (TAllP m T1) (TAllP m' U1)).
  - by apply (teq_pinst σ (TAllS k T1) (TAllS k' U1)).
  - by apply (teq_pinst σ (TImp lb C T1 ac) (TImp lb' C' U1 ac')).
Qed.

Lemma teq_placed T T' ρ : teq T T' → teq (placed T ρ) (placed T' ρ).
Proof.
  intros H. destruct ρ as [p|C]; simpl; [by apply teq_pinst|].
  unfold teq in *. cbn. by split_and!.
Qed.

Lemma teq_plain T T' : teq T T' → plain T → plain T'.
Proof. intros H Hp. unfold teq in H. destruct T, T'; cbn in *; done. Qed.

(** ** E reads its result type only through V *)

Section ty_mono.
  Context (κ : ctable) (cm : option mode).

  Lemma Em_ty_mono_plain n : ∀ W0 T T' d d', plain T → plain T' →
    (∀ m W Ψ v, W0 ⊑ W → ole m n → Vm κ cm m W Ψ T v → Vm κ cm m W Ψ T' v) → fle d d' →
    ∀ Ψ F e, Em κ cm n W0 Ψ T F d e → Em κ cm n W0 Ψ T' F d' e.
  Proof.
    induction n as [n IHn] using oind. intros W0 T T' d d' HpT HpT' HV Hdd Ψ F e HE.
    revert Ψ F e HE.
    cut (∀ W Ψ T0 F d0 e, Em κ cm n W Ψ T0 F d0 e → W0 ⊑ W → T0 = T →
           ∀ d0', fle d0 d0' → Em κ cm n W Ψ T' F d0' e).
    { intros H Ψ F e HE. eapply H; [exact HE|apply wext_refl|done|done]. }
    refine (Em_ind κ cm n _ _). intros W Ψ T0 F d0 e H HW -> d0' Hd0. apply Em_iff, MEbody_intro; [done|]. intros W1 HW1.
    assert (W0 ⊑ W1) as HW01 by (by eapply wext_trans).
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ HpT H HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (∀ Wx c Ψ0 F0 d1 d1' e', W1 ⊑ Wx → fle d1 d1' →
      mat_cost_E n c (Em κ cm) (λ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e ∧
          (W0 ⊑ W → T0 = T → ∀ d', fle d d' → Em κ cm n W Ψ T' F d' e)) Wx Ψ0 T F0 d1 e' →
      mat_cost_E n c (Em κ cm) (Em κ cm n) Wx Ψ0 T' F0 d1' e') as HacW.
    { intros Wx c Ψ0 F0 d1 d1' e' HWx Hd1 [A1 A2]. assert (W0 ⊑ Wx) as HW0x by (by eapply wext_trans). split.
      - intros Hc. apply A1; done.
      - intros Hc j Hj. apply (IHn j (oadd_lt _ _ _ Hc Hj) Wx T T' d1 d1'); [done|done| |done|by apply A2].
        intros m W2 Ψ2 v HW2 Hm. apply HV; [by eapply wext_trans|exact (ole_trans _ _ _ Hm (oadd_le_l _ _ _ Hj))]. }
    assert (fle (ftick d0) (ftick d0')) as Ht by (unfold ftick; destruct d0, d0'; simpl in *; lia).
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - intros Hirr. apply HV; [done|apply ole_refl|]. by apply Hs.
    - done.
    - intros e' Hst. by eapply HacW; [apply wext_refl|exact Hd0|apply H1].
    - intros e' Hst. destruct (H3 e' Hst) as [A1 A2]. split.
      + destruct cm; cbn [cnt] in *; [|done]. destruct A1 as [A1 A1']. split; [done|exact (fle_trans _ _ _ A1' Hd0)].
      + by eapply HacW; [apply wext_refl|exact Ht|].
    - intros c e' Hst Hc. destruct (H2 c e' Hst Hc) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|]. by eapply HacW; [|exact Hd0|].
    - intros v e' Hst. destruct (H4 v e' Hst) as (ΨM & Ψr & A1 & A2 & A4 & A5).
      exists ΨM, Ψr. split_and!; [done|done| |by eapply HacW; [apply wext_refl|exact Hd0|]].
      revert A4. apply MVarr_mono; [by intros|by intros|by intros|]. by intros _ ? ? ? ? ? ? [? _].
    - intros o w e' Hst.
      destruct (H5 o w e' Hst) as (S0 & x & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      exists S0, x, fm, m', U, S, ΨM, Ψr. split_and!; [done..| |done|by eapply HacW; [apply wext_refl|exact Ht|]].
      unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A5 as (B1 & B2 & B3 & B4).
      split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A2' & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done| |].
      + unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A2' as (B1 & B2 & B3 & B4).
        split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
      + intros j Ψin Hj Hd Hw. pose proof (c_take_pos κ).
        apply (IHn j (c_take_lt κ n j Hj) W1 T T' (ftick d0) (ftick d0')); [done|done| |done|by apply A3].
        intros m W2 Ψ2 v HW2 Hm. apply HV; [by eapply wext_trans|exact (ole_trans _ _ _ Hm (oadd_le_l _ _ _ Hj))].
    - intros o e' Hst. destruct (H7 o e' Hst) as (S0 & x & fm & A1 & A2 & A2' & A3).
      exists S0, x, fm. split_and!; [done|done| |by eapply HacW; [apply wext_refl|exact Ht|]].
      unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A2' as (B1 & B2 & B3 & B4).
      split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
    - intros o i e' Hst. destruct (H8 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done| |by eapply HacW; [apply wext_refl|exact Ht|]].
      unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A2' as (B1 & B2 & B3 & B4).
      split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
    - intros o i e' Hst. destruct (H9 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done| |by eapply HacW; [apply wext_refl|exact Ht|]].
      unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A2' as (B1 & B2 & B3 & B4).
      split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
    - intros os e' Hst.
      destruct (H10 os e' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|by eapply HacW; [apply wext_refl|exact Hd0|]].
  Qed.

  (** At a И target the inclusion of values is vacuous, and E at the
      target is E at every placement, by induction on the number of
      leading И (2026-12-14, split-fresh). *)
  Lemma Em_ty_mono n : ∀ W0 T T' d d', plain T →
    (∀ m W Ψ v, W0 ⊑ W → ole m n → Vm κ cm m W Ψ T v → Vm κ cm m W Ψ T' v) → fle d d' →
    ∀ Ψ F e, Em κ cm n W0 Ψ T F d e → Em κ cm n W0 Ψ T' F d' e.
  Proof.
    intros W0 T T' d d' HpT. remember (fdepth T') as k eqn:Hk. revert W0 T' d d' Hk.
    induction k as [k IHk] using lt_wf_ind. intros W0 T' d d' Hk HV Hdd Ψ F e HE.
    destruct T' as [| | | | | | | | | | |T0']; try (by eapply Em_ty_mono_plain; [done|done|exact HV|done|exact HE]).
    apply Em_fresh_iff. intros W1 ρ HW1 Hρ. simpl in Hk.
    eapply (IHk (fdepth (placed T0' ρ))); [|done| |exact Hdd|by eapply Em_mono].
    - destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia.
    - intros m W2 Ψ2 v HW2 Hm Hv. exfalso. eapply (Vm_fresh_iff κ cm m W2 Ψ2 T0' v), HV; [|done|done].
      by eapply wext_trans.
  Qed.

  (** Fuel monotonicity at every type. *)
  Lemma Em_fle n W Ψ T F d d' e : fle d d' → Em κ cm n W Ψ T F d e → Em κ cm n W Ψ T F d' e.
  Proof.
    intros Hdd. remember (fdepth T) as k eqn:Hk. revert W T Hk.
    induction k as [k IHk] using lt_wf_ind; intros W T Hk HE.
    destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    { by eapply (Em_ty_mono_plain n W T T d d'); [done|done|intros ? ? ? ? ? ? Hv; exact Hv|exact Hdd|exact HE]. }
    pose proof (proj1 (Em_fresh_iff _ _ _ _ _ _ _ _ _) HE) as HE'. apply Em_fresh_iff. intros W1 ρ HW1 Hρ. simpl in Hk.
    eapply (IHk (fdepth (placed T0 ρ))); [destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia|done|by apply HE'].
  Qed.
End ty_mono.

Section some.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  (** E at types equal up to ≈, given V at every type of at most the
      size of T: at a И type, at every placement. *)
  Lemma Em_teq_desc n : ∀ T T', teq T T' →
    (∀ U U', tsize U ≤ tsize T → teq U U' → ∀ m W Ψ v, ole m n → V m W Ψ U v ↔ V m W Ψ U' v) →
    ∀ W Ψ F d e, E n W Ψ T F d e ↔ E n W Ψ T' F d e.
  Proof.
    intros T. remember (fdepth T) as k eqn:Hk. revert T Hk.
    induction k as [k IH] using lt_wf_ind. intros T -> T' Heq HV W Ψ F d e.
    destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    - pose proof (teq_plain _ _ Heq Hp) as Hp'. split.
      + apply (Em_ty_mono_plain _ _ n W T T' d d); [done|done| |apply fle_refl].
        intros m W2 Ψ2 v _ Hm. apply (proj1 (HV T T' (Nat.le_refl _) Heq m W2 Ψ2 v Hm)).
      + apply (Em_ty_mono_plain _ _ n W T' T d d); [done|done| |apply fle_refl].
        intros m W2 Ψ2 v _ Hm. apply (proj2 (HV T T' (Nat.le_refl _) Heq m W2 Ψ2 v Hm)).
    - destruct T' as [| | | | | | | | | | |T0']; try (by unfold teq in Heq; cbn in Heq).
      assert (∀ ρ W1 Ψ1 F1 d1 e1, E n W1 Ψ1 (placed T0 ρ) F1 d1 e1 ↔ E n W1 Ψ1 (placed T0' ρ) F1 d1 e1) as Hpl.
      { intros ρ. apply (IH (fdepth (placed T0 ρ)));
          [destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia|done|by apply teq_placed|].
        intros U U' HU. apply HV.
        pose proof (fdesc_tsize_le _ _ (fdesc_place _ _ ρ (fdesc_refl (TFresh T0)))). lia. }
      rewrite !Em_fresh_iff. split; intros H W1 ρ HW1 Hρ; apply Hpl; by apply H.
  Qed.

  (** Types equal up to ≈ of their session types. *)
  Lemma Vm_teq_k k : ∀ T T', tsize T ≤ k → teq T T' →
    ∀ n W Ψ v, V n W Ψ T v ↔ V n W Ψ T' v.
  Proof.
    induction k as [k IHk] using lt_wf_ind. intros T T' Hk Heq n W Ψ v.
    assert (∀ T1 T1', tsize T1 < tsize T → teq T1 T1' →
              ∀ n W Ψ v, V n W Ψ T1 v ↔ V n W Ψ T1' v) as IH.
    { intros T1 T1' H1 H2. apply (IHk (tsize T1)); [lia|lia|done]. }
    clear IHk.
    assert (∀ U U', tsize U < tsize T → teq U U' → ∀ j W Ψ F c e, E j W Ψ U F c e ↔ E j W Ψ U' F c e) as IHE.
    { intros U U' H1 H2 j W0 Ψ0 F0 c0 e0. apply Em_teq_desc; [done|].
      intros U0 U0' HU0 Heq0 m W2 Ψ2 v2 _. apply IH; [lia|done]. }
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1],
      T' as [|ub' lb' c' T1' U' a'|T1' U'|T1' U'|ub' c' U'|s' x' a' mt'|m' T1'|m' T1'|kk' T1'|lb' C' T1' ac'|lb' C' T1'|T1'];
      unfold teq in Heq; simpl in Heq; try done; destruct_and?; subst.
    - rewrite !Vm_lolli_iff. unfold MVarr_rel.
      assert (∀ j W Ψ w, V j W Ψ T1 w ↔ V j W Ψ T1' w) as E1.
      { intros. apply IH; [simpl; lia|done]. }
      assert (∀ j W Ψ F e, E j W Ψ U F c' e ↔ E j W Ψ U' F c' e) as E2.
      { intros. apply IHE; [simpl; lia|done]. }
      by setoid_rewrite E1; setoid_rewrite E2.
    - rewrite !Vm_prod_iff.
      assert (∀ W Ψ w, V n W Ψ T1 w ↔ V n W Ψ T1' w) as E1.
      { intros. apply IH; [simpl; lia|done]. }
      assert (∀ W Ψ w, V n W Ψ U w ↔ V n W Ψ U' w) as E2.
      { intros. apply IH; [simpl; lia|done]. }
      by setoid_rewrite E1; setoid_rewrite E2.
    - rewrite !Vm_sum_iff.
      assert (∀ W Ψ w, V n W Ψ T1 w ↔ V n W Ψ T1' w) as E1.
      { intros. apply IH; [simpl; lia|done]. }
      assert (∀ W Ψ w, V n W Ψ U w ↔ V n W Ψ U' w) as E2.
      { intros. apply IH; [simpl; lia|done]. }
      by setoid_rewrite E1; setoid_rewrite E2.
    - rewrite !Vm_box_iff.
      assert (∀ j W' Ψ0 F d e0, E j W' Ψ0 U F d e0 ↔ E j W' Ψ0 U' F d e0) as HE.
      { intros. apply IHE; [simpl; lia|done]. }
      split; intros (-> & e & -> & H); (split; [done|]); exists e; (split; [done|]);
        intros W' j F HW Hj Hub; apply HE; by apply H.
    - rewrite !Vm_sess_iff. split; intros (o & s0 & fm & -> & -> & Hs & Hc); exists o, s0, fm;
        split_and!; try done; simpl in Hc |- *.
      + unfold seqv in *. eapply sequiv_trans; [exact Hs|]. by apply sequiv_df.
      + destruct Hc as (? & ? & ?). split_and!; [done|by eapply ssub_sequiv_r|done].
      + unfold seqv in *. eapply sequiv_trans; [exact Hs|]. by apply sequiv_df, sequiv_sym.
      + destruct Hc as (? & ? & ?). split_and!; [done|eapply ssub_sequiv_r; [eassumption|by apply sequiv_sym]|done].
    - rewrite !Vm_exp_iff.
      assert (∀ xs W Ψ w, V n W Ψ (ty_inst xs T1) w ↔ V n W Ψ (ty_inst xs T1') w) as HE.
      { intros xs. apply IH; [unfold ty_inst; rewrite tsize_pinst; simpl; lia|].
        unfold ty_inst. by apply teq_pinst. }
      by setoid_rewrite HE.
    - rewrite !Vm_allp_iff.
      assert (∀ xs W Ψ w, V n W Ψ (ty_inst xs T1) w ↔ V n W Ψ (ty_inst xs T1') w) as HE.
      { intros xs. apply IH; [unfold ty_inst; rewrite tsize_pinst; simpl; lia|].
        unfold ty_inst. by apply teq_pinst. }
      by setoid_rewrite HE.
    - rewrite !Vm_alls_iff.
      match goal with Hm : match ?k with 0 => eqT sequiv ?A ?B | S _ => ?A = ?B end |- _ =>
        assert (∀ ss, length ss = k → teq (sinst_ty (slist ss) A) (sinst_ty (slist ss) B)) as Ht;
        [intros ss Hss; destruct k;
          [destruct ss; [|done]; by rewrite !sinst_ty_slist_nil
          |rewrite Hm; apply teq_refl]|] end.
      split; intros H ss Hss Hsc Hsi; specialize (H ss Hss Hsc Hsi).
      + refine (proj1 (IH _ _ _ (Ht ss Hss) _ _ _ _) H). rewrite tsize_sinst. simpl. lia.
      + refine (proj2 (IH _ _ _ (Ht ss Hss) _ _ _ _) H). rewrite tsize_sinst. simpl. lia.
    - rewrite !Vm_imp_iff.
      assert (∀ W Ψ w, V n W Ψ T1 w ↔ V n W Ψ T1' w) as HE.
      { intros. apply IH; [simpl; lia|done]. }
      by setoid_rewrite HE.
    - rewrite !Vm_and_iff.
      assert (∀ W Ψ w, V n W Ψ T1 w ↔ V n W Ψ T1' w) as HE.
      { intros. apply IH; [simpl; lia|done]. }
      by setoid_rewrite HE.
    - rewrite !Vm_fresh_iff. reflexivity.
  Qed.

  Lemma Vm_teq n W Ψ T T' v : teq T T' → V n W Ψ T v ↔ V n W Ψ T' v.
  Proof. intros H. by apply (Vm_teq_k (tsize T)). Qed.

  Lemma Em_teq n W Ψ T T' F d e : teq T T' → E n W Ψ T F d e ↔ E n W Ψ T' F d e.
  Proof.
    intros H. split; apply Em_ty_mono; try apply fle_refl; intros m W2 Ψ2 v _ _ Hv;
      [exact (proj1 (Vm_teq _ _ _ _ _ _ H) Hv)|exact (proj2 (Vm_teq _ _ _ _ _ _ H) Hv)].
  Qed.

  Lemma ccall_anti a a' φ φ0 : fle a' a → ccall a' φ φ0 → ccall a φ φ0.
  Proof.
    intros Ha [Hd H]. split; [done|]. intros o f f' Ho Ho'. destruct (H o f f' Ho Ho') as [E Hle].
    split; [done|]. eapply fle_trans; [by apply fsub_anti_r|exact Hle].
  Qed.

  Lemma cabove_anti a a' Π φ : fle a' a → cabove a Π φ → cabove a' Π φ.
  Proof. intros Ha H o f Ho Hi. eapply fle_trans; [exact Ha|]. by apply (H o). Qed.

  (** Payloads with lowered credits. *)
  Lemma Vm_crT T : ∀ U n W Ψ v, crT T U → V n W Ψ T v → V n W Ψ U v.
  Proof.
    induction T as [T IH] using tsize_ind.
    intros U n W Ψ v Hc.
    destruct T as [|ub lb c T1 T2 a|T1 T2|T1 T2|ub c U0|s x a mt|m T1|m T1|k T1|lb C T1 ac|lb C T1],
      U as [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|ub' c' U0'|s' x' a' mt'|m' U1|m' U1|k' U1|lb' C' U1 ac'|lb' C' U1];
      simpl in Hc; try done.
    - destruct_and!; subst. rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hab & H).
      exists e. split_and!; [done|done|by eapply cabove_anti|].
      intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hcc Hw.
      apply (proj1 (Em_teq _ _ _ T2 U2 _ _ _ ltac:(done))).
      apply H; [done..|by eapply ccall_anti|]. by apply (Vm_teq _ _ _ T1 U1); [|done].
    - destruct Hc as [H1 H2]. rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & Hv1 & Hv2).
      exists v1, v2, Ψ1, Ψ2. split_and!; [done|done|done|apply (IH T1)|apply (IH T2)]; try done; simpl; lia.
    - destruct Hc as [H1 H2]. rewrite !Vm_sum_iff. intros [(v' & -> & Hv)|(v' & -> & Hv)];
        [left|right]; exists v'; (split; [done|]); [apply (IH T1)|apply (IH T2)]; try done; simpl; lia.
    - intros Hv. by apply (Vm_teq _ _ _ _ _ _ Hc).
    - destruct_and!; subst. rewrite !Vm_sess_iff. intros (o & s0 & fm & -> & -> & Hs & Hcc).
      exists o, s0, fm. split_and!; [done|done| |].
      + unfold seqv in *. eapply sequiv_trans; [exact Hs|]. by apply sequiv_df.
      + simpl in *. destruct Hcc as (? & ? & ?). split_and!; [done|by eapply ssub_sequiv_r|by eapply fle_trans].
    - destruct_and!; subst. rewrite !Vm_exp_iff. intros (xs & Hxs & Hv).
      exists xs. split; [done|].
      apply (IH (ty_inst xs T1)); [unfold ty_inst; rewrite tsize_pinst; simpl; lia| |done].
      by apply crT_pinst.
    - intros Hv. by apply (Vm_teq _ _ _ _ _ _ Hc).
    - intros Hv. by apply (Vm_teq _ _ _ _ _ _ Hc).
    - intros Hv. by apply (Vm_teq _ _ _ _ _ _ Hc).
    - destruct_and!; subst. rewrite !Vm_and_iff. intros (Hlb & HC & Hv).
      split_and!; [done|done|]. apply (IH T1); [simpl; lia|done|done].
  Qed.

  (** A payload moves from the sender's type to the receiver's, whose
      credits are no higher. *)
  Lemma Vm_payload_crT m U U' x n W Ψ w :
    crT U U' → V n W Ψ (payload_at m U x) w → V n W Ψ (payload_at m U' x) w.
  Proof. intros H. apply Vm_crT. unfold payload_at, ty_inst. by apply crT_pinst. Qed.
End some.

(** At every mode. *)
Lemma Vm_teq_cm κ cm n W Ψ T T' v : teq T T' → Vm κ cm n W Ψ T v → Vm κ cm n W Ψ T' v.
Proof.
  intros H. destruct cm as [N|].
  - intros Hv. exact (proj1 (Vm_teq κ N n W Ψ T T' v H) Hv).
  - rewrite !Vm_none_rel. intros Hv. apply (proj1 (Vrel_teq κ _ _ _ _ _ _ (teq_df _ _ H))). exact Hv.
Qed.

Lemma Vm_payload_crT_cm κ cm m U U' x n W Ψ w :
  crT U U' → Vm κ cm n W Ψ (payload_at m U x) w → Vm κ cm n W Ψ (payload_at m U' x) w.
Proof.
  intros H. destruct cm as [N|].
  - by apply Vm_payload_crT.
  - rewrite !Vm_none_rel. intros Hv. refine (proj1 (Vrel_teq κ _ _ _ _ _ _ _) Hv). rewrite <-!payload_at_df.
    unfold payload_at, ty_inst. apply teq_pinst. apply (crT_df sequiv); [|done].
    intros s r Hs. by apply sequiv_df.
Qed.

(** ** Session subtypes by their head *)

Lemma ssub_unfold_rcv_up s S0 m U S :
  ssub S0 s → unfoldS S0 = SSeq (SRcv m U) S →
  ∃ U' S', unfoldS s = SSeq (SRcv m U') S' ∧ crT U U' ∧ ssub S S'.
Proof.
  intros Hq Hu. apply ssub_hd in Hq. unfold sub_step in Hq. rewrite (hd_of _ _ Hu) in Hq.
  simpl in Hq. destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_with_up s S0 S1 S2 :
  ssub S0 s → unfoldS S0 = SWith S1 S2 →
  ∃ S1' S2', unfoldS s = SWith S1' S2' ∧ ssub S1 S1' ∧ ssub S2 S2'.
Proof.
  intros Hq Hu. apply ssub_hd in Hq. unfold sub_step in Hq. rewrite (hd_of _ _ Hu) in Hq.
  simpl in Hq. destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!.
  eexists _, _. split_and!; [|done|done]. by rewrite unfoldS_unview, Hs.
Qed.

(** The two ends of a channel hold protocols P and P′ with dual P ⊑ P′.
    What one end sends, the other receives at a credit no higher. *)
Lemma pdual_snd P0 P0' m T P m' T' P' :
  ssub (dual P0) P0' → unfoldS P0 = SSeq (SSnd m T) P → unfoldS P0' = SSeq (SRcv m' T') P' →
  m' = m ∧ crT T T' ∧ ssub (dual P) P'.
Proof.
  intros Hd Hu Hu'.
  assert (unfoldS (dual P0) = SSeq (SRcv m T) (dual P)) as Hdu by (by rewrite <-dual_unfoldS, Hu).
  destruct (ssub_unfold_rcv_up _ _ _ _ _ Hd Hdu) as (T'' & P'' & Hu'' & HT & HP).
  rewrite Hu' in Hu''. simplify_eq. done.
Qed.

Lemma pdual_plus P0 P0' P1 P2 P1' P2' :
  ssub (dual P0) P0' → unfoldS P0 = SPlus P1 P2 → unfoldS P0' = SWith P1' P2' →
  ssub (dual P1) P1' ∧ ssub (dual P2) P2'.
Proof.
  intros Hd Hu Hu'.
  assert (unfoldS (dual P0) = SWith (dual P1) (dual P2)) as Hdu by (by rewrite <-dual_unfoldS, Hu).
  destruct (ssub_unfold_with_up _ _ _ _ Hd Hdu) as (R1 & R2 & Hu'' & H1 & H2).
  rewrite Hu' in Hu''. simplify_eq. done.
Qed.

Lemma pdual_sym P P' : ssub (dual P) P' → ssub (dual P') P.
Proof. intros H. apply ssub_dual in H. by rewrite dual_involutive in H. Qed.

(** The two ends of a link, P ⊑ dual P′. *)
Lemma plink_sym P P' : ssub P (dual P') → ssub P' (dual P).
Proof. intros H. apply ssub_dual in H. by rewrite dual_involutive in H. Qed.

Lemma pdual_link P1 P2 R1 R2 :
  ssub P1 (dual P2) → ssub (dual P1) R1 → ssub (dual P2) R2 → ssub (dual R1) R2.
Proof.
  intros H12 H1 H2. apply pdual_sym in H1.
  eapply ssub_trans; [exact H1|]. by eapply ssub_trans.
Qed.
