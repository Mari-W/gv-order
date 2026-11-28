(** * Types of values of the one relation (mode Some N)

    The counter clauses read the annotations of a type, so at mode
    [Some N] the relation tells apart types that differ in a credit or a
    ticket. These lemmas move a value between related types.

    - [Em_ty_mono]: E reads its result type only through V, and a larger
      frame asks less (every mode).
    - [Vm_teq]: types equal up to ≈ of their session types have the same
      values.
    - [Vm_crT]: a value keeps its place when the credits of its ends and
      closures fall ([crT]). With [crT_pinst] this moves a payload from
      the sender's type to the receiver's ([Vm_payload_crT]).
    - [Vm_tsub]: values follow the subtyping [tsub] of the typing
      judgment, read at a world that models the static world.
    - [Vm_age], [Vm_age_above]: aging by c lowers every counter of the
      value by c ([mfsub]) and needs every busy counter at least c.
    - [Vm_tfree_empty], [Vm_unl_empty], [Vm_heads], and the constructors
      [Vm_unit], [Vm_pair], [Vm_inj], [Vm_sess_intro]. *)

From GV Require Export relation.MClosure static.Fundamental static.PointSubstTyped.

(** Every counter c units less, truncated at 0. *)
Definition mfsub (c : fuel) (Ψ : menv) : menv :=
  (λ en : mentry, (en.1, (fsub en.2.1 c, en.2.2))) <$> Ψ.

Lemma mfsub_empty c : mfsub c ∅ = ∅.
Proof. apply fmap_empty. Qed.

Lemma mfsub_union c Ψ1 Ψ2 : mfsub c (Ψ1 ∪ Ψ2) = mfsub c Ψ1 ∪ mfsub c Ψ2.
Proof. apply map_fmap_union. Qed.

Lemma mfsub_singleton c o en : mfsub c {[o := en]} = {[o := (en.1, (fsub en.2.1 c, en.2.2))]}.
Proof. unfold mfsub. by rewrite map_fmap_singleton. Qed.

Lemma dom_mfsub c Ψ : dom (mfsub c Ψ) = dom Ψ.
Proof. apply dom_fmap_L. Qed.

Lemma mproj_mfsub c Ψ : mproj (mfsub c Ψ) = mproj Ψ.
Proof. apply map_eq. intros o. unfold mproj, mfsub. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

Lemma mpen_mfsub c Ψ : mpen (mfsub c Ψ) = mpen Ψ.
Proof. apply map_eq. intros o. unfold mpen, mfsub. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

Lemma lookup_mctr_mfsub c Ψ o : mctr (mfsub c Ψ) !! o = (λ p : fuel * fuel, (fsub p.1 c, p.2)) <$> mctr Ψ !! o.
Proof. unfold mctr, mfsub. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

Lemma mdisj_mfsub c Ψ1 Ψ2 : mfsub c Ψ1 ##ₘ mfsub c Ψ2 ↔ Ψ1 ##ₘ Ψ2.
Proof. by rewrite !map_disjoint_dom, !dom_mfsub. Qed.

(** Credit lowering commutes with an instance of the point variables. *)
Lemma crT_pinst T : ∀ σ U, crT T U → crT (pinst_ty σ T) (pinst_ty σ U).
Proof.
  induction T as [|ub lb c T1 IH1 T2 IH2 a|T1 IH1 T2 IH2|T1 IH1 T2 IH2
                 |m k C ub c U IHU|s x a mt|lb m C T1 IHT];
    intros σ [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|m' k' C' ub' c' U'|s' x' a' mt'|lb' m' C' U1] H;
    simpl in H |- *; try done; destruct_and?; subst; split_and?; auto using teq_pinst.
  - change (teq (pinst_ty σ (TBox m k C ub c U)) (pinst_ty σ (TBox m' k' C' ub' c' U'))).
    by apply teq_pinst.
Qed.

(** ** E reads its result type only through V *)

Section ty_mono.
  Context (κ : ctable) (cm : option fuel).

  Lemma Em_ty_mono n : ∀ W0 T T' d d',
    (∀ m W Ψ v, W0 ⊑ W → ole m n → Vm κ cm m W Ψ T v → Vm κ cm m W Ψ T' v) → fle d d' →
    ∀ Ψ F e, Em κ cm n W0 Ψ T F d e → Em κ cm n W0 Ψ T' F d' e.
  Proof.
    induction n as [n IHn] using oind. intros W0 T T' d d' HV Hdd Ψ F e HE.
    revert Ψ F e HE.
    cut (∀ W Ψ T0 F d0 e, Em κ cm n W Ψ T0 F d0 e → W0 ⊑ W → T0 = T →
           ∀ d0', fle d0 d0' → Em κ cm n W Ψ T' F d0' e).
    { intros H Ψ F e HE. eapply H; [exact HE|apply wext_refl|done|done]. }
    refine (Em_ind κ cm n _ _). intros W Ψ T0 F d0 e H HW -> d0' Hd0. apply Em_iff. intros W1 HW1.
    assert (W0 ⊑ W1) as HW01 by (by eapply wext_trans).
    destruct (H W1 HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (∀ Wx c Ψ0 F0 d1 d1' e', W1 ⊑ Wx → fle d1 d1' →
      mat_cost_E n c (Em κ cm) (λ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e ∧
          (W0 ⊑ W → T0 = T → ∀ d', fle d d' → Em κ cm n W Ψ T' F d' e)) Wx Ψ0 T F0 d1 e' →
      mat_cost_E n c (Em κ cm) (Em κ cm n) Wx Ψ0 T' F0 d1' e') as HacW.
    { intros Wx c Ψ0 F0 d1 d1' e' HWx Hd1 [A1 A2]. assert (W0 ⊑ Wx) as HW0x by (by eapply wext_trans). split.
      - intros Hc. apply A1; done.
      - intros Hc j Hj. apply (IHn j (oadd_lt _ _ _ Hc Hj) Wx T T' d1 d1'); [|done|by apply A2].
        intros m W2 Ψ2 v HW2 Hm. apply HV; [by eapply wext_trans|exact (ole_trans _ _ _ Hm (oadd_le_l _ _ _ Hj))]. }
    assert (fle (ftick d0) (ftick d0')) as Ht by (unfold ftick; destruct d0, d0'; simpl in *; lia).
    split; [|split; [|unfold MEsteps; split_and!]].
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
      destruct (H5 o w e' Hst) as (S0 & x & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A5' & A6 & A7).
      exists S0, x, fm, m', U, S, ΨM, Ψr. split_and!; [done..| | |done|by eapply HacW; [apply wext_refl|exact Ht|]].
      + unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A5 as (B1 & B2 & B3 & B4).
        split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
      + done.
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A2' & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done| |].
      + unfold mact in *. destruct cm; cbn [cnt] in *; [|done]. destruct A2' as (B1 & B2 & B3 & B4).
        split_and!; [done|done|done|exact (fle_trans _ _ _ B4 Hd0)].
      + intros j Ψin Hj Hd Hw. pose proof (c_take_pos κ).
        apply (IHn j (c_take_lt κ n j Hj) W1 T T' (ftick d0) (ftick d0')); [|done|by apply A3].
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

  (** A type without ends holds no end. *)
  Lemma Vm_tfree_empty n W Ψ T v : tfree T → Vm κ cm n W Ψ T v → Ψ = ∅.
  Proof.
    intros Hp. revert Ψ v. induction Hp as [|m k C ub c U|U V HU IHU HV IHV|U V HU IHU HV IHV];
      intros Ψ v.
    - by intros [-> _]%Vm_unit_iff.
    - by intros [-> _]%Vm_box_iff.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & -> & H1 & H2)%Vm_prod_iff.
      rewrite (IHU _ _ H1), (IHV _ _ H2). by rewrite (left_id_L ∅ (∪)).
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff; eauto.
  Qed.

  Lemma Vm_unl_empty n W Ψ U v : unlimited U → Vm κ cm n W Ψ U v → Ψ = ∅.
  Proof. intros Hu. apply Vm_tfree_empty. by apply unlimited_tfree. Qed.

  (** The heads of the ends of a value lie above the heads of its type
      when the type has no ⊥ flag. *)
  Lemma Vm_heads n W Ψ T v :
    Vm κ cm n W Ψ T v → hbot T = false →
    ∀ o S x, mproj Ψ !! o = Some (S, x) → ∃ h, h ∈ heads T ∧ w_le W h x‾.
  Proof.
    revert W Ψ v. induction T as [T IH] using tsize_ind. intros W Ψ v.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|m kk C ub c U|s x0 a mt|lb m C T1].
    - intros [-> ->]%Vm_unit_iff _ o S x Hx. by rewrite mproj_empty, lookup_empty in Hx.
    - intros (e & -> & _ & Hlb & _)%Vm_lolli_iff Hb o S x Hx.
      assert (x‾ ∈ senv_heads (mproj Ψ)) as Hh by (apply elem_of_senv_heads; eauto).
      destruct lb as [| |l]; simpl in Hlb, Hb |- *; try discriminate.
      + rewrite Hlb in Hh. set_solver.
      + exists l. split; [set_solver|by apply Hlb].
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & -> & H1 & H2)%Vm_prod_iff Hb o S x Hx.
      simpl in Hb. apply orb_false_iff in Hb as [Hb1 Hb2]. rewrite mproj_union in Hx.
      apply lookup_union_Some_raw in Hx as [Hx|[_ Hx]].
      + destruct (IH T1 ltac:(simpl; lia) _ _ _ H1 Hb1 o S x Hx) as (h0 & ? & ?).
        exists h0. simpl. set_solver.
      + destruct (IH U ltac:(simpl; lia) _ _ _ H2 Hb2 o S x Hx) as (h0 & ? & ?).
        exists h0. simpl. set_solver.
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff Hb o S x Hx;
        simpl in Hb; apply orb_false_iff in Hb as [Hb1 Hb2].
      + destruct (IH T1 ltac:(simpl; lia) _ _ _ H Hb1 o S x Hx) as (h0 & ? & ?).
        exists h0. simpl. set_solver.
      + destruct (IH U ltac:(simpl; lia) _ _ _ H Hb2 o S x Hx) as (h0 & ? & ?).
        exists h0. simpl. set_solver.
    - intros (-> & _)%Vm_box_iff _ o S x Hx. by rewrite mproj_empty, lookup_empty in Hx.
    - intros (o' & s' & fm & -> & -> & _)%Vm_sess_iff _ o S x Hx.
      rewrite mproj_singleton in Hx.
      apply lookup_singleton_Some in Hx as [-> Heq]. injection Heq as -> ->. exists x‾.
      split; [simpl; set_solver|by left].
    - intros (Hlb & _)%Vm_ex_iff Hb o S x Hx.
      assert (x‾ ∈ senv_heads (mproj Ψ)) as Hh by (apply elem_of_senv_heads; eauto).
      destruct lb as [| |l]; simpl in Hlb, Hb |- *; try done.
      + rewrite Hlb in Hh. set_solver.
      + exists l. split; [set_solver|by apply Hlb].
  Qed.

  (** ** Values from their parts *)

  Lemma Vm_unit n W : Vm κ cm n W ∅ TUnit EUnit.
  Proof. by apply Vm_unit_iff. Qed.

  Lemma Vm_pair n W T1 T2 Ψ1 Ψ2 u v :
    Ψ1 ##ₘ Ψ2 → Vm κ cm n W Ψ1 T1 u → Vm κ cm n W Ψ2 T2 v →
    Vm κ cm n W (Ψ1 ∪ Ψ2) (TProd T1 T2) (Pair u v).
  Proof. intros. apply Vm_prod_iff. exists u, v, Ψ1, Ψ2. by split_and!. Qed.

  Lemma Vm_inj (i : bool) n W T1 T2 Ψ u :
    Vm κ cm n W Ψ (if i then T2 else T1) u → Vm κ cm n W Ψ (TSum T1 T2) (Inj i u).
  Proof. intros. apply Vm_sum_iff. destruct i; [right|left]; eauto. Qed.

  Lemma Vm_sess_intro n W o s s' x a mt fm :
    seqv s' s → cnt cm (λ _, fm.2 = mt ∧ ssub s' s ∧ fle a fm.1) →
    Vm κ cm n W {[o := ((s', x), fm)]} (TSess s x a mt) (Chan o).
  Proof. intros. apply Vm_sess_iff. exists o, s', fm. by split_and!. Qed.
End ty_mono.

(** ** Types at mode Some N *)

Section some.
  Context (κ : ctable) (N : fuel).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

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
    { intros U U' H1 H2 j W0 Ψ0 F0 c0 e0. split; apply Em_ty_mono; try apply fle_refl;
        intros m W2 Ψ2 v2 _ _; apply (IH U U' H1 H2). }
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|m kk C ub c U|s x a mt|lb m C T1],
      T' as [|ub' lb' c' T1' U' a'|T1' U'|T1' U'|m' kk' C' ub' c' U'|s' x' a' mt'|lb' m' C' T1'];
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
      assert (∀ xs ss, length ss = kk' →
        ∀ j W' Ψ0 F e0, E j W' Ψ0 (sinst_ty (slist ss) (ty_inst xs U)) F c' e0 ↔
             E j W' Ψ0 (sinst_ty (slist ss) (ty_inst xs U')) F c' e0) as HE.
      { intros xs ss Hss j W0 Ψ0 F0 e0. apply IHE.
        { unfold ty_inst. rewrite tsize_sinst, tsize_pinst. simpl. lia. }
        destruct kk' as [|kk'].
        - destruct ss; [|done]. rewrite !sinst_ty_slist_nil. unfold ty_inst. by apply teq_pinst.
        - match goal with H : U = U' |- _ => rewrite H end. apply teq_refl. }
      split; intros (-> & e & -> & Hfe & H); (split; [done|]); exists e; (split; [done|]); (split; [done|]);
        intros W' xs ss j F HW Hxs Hss Hsc Hsi HC Hj Hub; specialize (H W' xs ss j F HW Hxs Hss Hsc Hsi HC Hj Hub);
        by apply HE.
    - rewrite !Vm_sess_iff. split; intros (o & s0 & fm & -> & -> & Hs & Hc); exists o, s0, fm;
        split_and!; try done; simpl in Hc |- *.
      + unfold seqv in *. eapply sequiv_trans; [exact Hs|]. by apply sequiv_df.
      + destruct Hc as (? & ? & ?). split_and!; [done|by eapply ssub_sequiv_r|done].
      + unfold seqv in *. eapply sequiv_trans; [exact Hs|]. by apply sequiv_df, sequiv_sym.
      + destruct Hc as (? & ? & ?). split_and!; [done|eapply ssub_sequiv_r; [eassumption|by apply sequiv_sym]|done].
    - rewrite !Vm_ex_iff.
      assert (∀ xs W Ψ w, V n W Ψ (ty_inst xs T1) w ↔ V n W Ψ (ty_inst xs T1') w) as HE.
      { intros xs. apply IH; [unfold ty_inst; rewrite tsize_pinst; simpl; lia|].
        unfold ty_inst. by apply teq_pinst. }
      by setoid_rewrite HE.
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
    destruct T as [|ub lb c T1 T2 a|T1 T2|T1 T2|m k C ub c U0|s x a mt|lb m C T1],
      U as [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|m' k' C' ub' c' U0'|s' x' a' mt'|lb' m' C' U1];
      simpl in Hc; try done.
    - destruct_and!; subst. rewrite !Vm_lolli_iff. intros (e & -> & Hfe & Hlb & Hab & H).
      exists e. split_and!; [done|done|done|by eapply cabove_anti|].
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
    - destruct_and!; subst. rewrite !Vm_ex_iff. intros (Hlb & xs & Hxs & HC & Hv).
      split; [done|]. exists xs. split_and!; [done|done|].
      apply (IH (ty_inst xs T1)); [unfold ty_inst; rewrite tsize_pinst; simpl; lia| |done].
      by apply crT_pinst.
  Qed.

  (** A payload moves from the sender's type to the receiver's, whose
      credits are no higher. *)
  Lemma Vm_payload_crT m U U' x n W Ψ w :
    crT U U' → V n W Ψ (payload_at m U x) w → V n W Ψ (payload_at m U' x) w.
  Proof. intros H. apply Vm_crT. unfold payload_at, ty_inst. by apply crT_pinst. Qed.

  (** ** Aging *)

  Lemma Vm_age_pinst c T T' : tage c T T' → ∀ σ n W Ψ v,
    V n W Ψ (pinst_ty σ T) v → V n W (mfsub c Ψ) (pinst_ty σ T') v.
  Proof.
    induction 1 as [T Hf|S x a mt Hle|S x a mt Hi|ub lb c0 T U a Hca
                   |T1 T2 T1' T2' H1 IH1 H2 IH2|T1 T2 T1' T2' H1 IH1 H2 IH2|lb m C T T' H1 IH1];
      intros σ n W Ψ v; simpl.
    - intros Hv. pose proof (Vm_tfree_empty κ (Some N) _ _ _ _ _ (tfree_pinst σ T Hf) Hv) as ->.
      by rewrite mfsub_empty.
    - rewrite !Vm_sess_iff. intros (o & s' & fm & -> & -> & Hs & Hcc). simpl in Hcc.
      destruct Hcc as (Hm & Hss & Hf).
      exists o, s', (fsub fm.1 c, fm.2). rewrite mfsub_singleton. split_and!; try done.
      simpl. split_and!; [done|done|by apply fsub_mono_l].
    - rewrite !Vm_sess_iff. intros (o & s' & fm & -> & -> & Hs & Hcc). simpl in Hcc.
      destruct Hcc as (Hm & Hss & Hf).
      exists o, s', (fsub fm.1 c, fm.2). rewrite mfsub_singleton. split_and!; try done.
      simpl. split_and!; [done|done|by apply fsub_mono_l].
    - rewrite !Vm_lolli_iff. intros (e & -> & Hfe & Hlb & Hab & H). exists e.
      split_and!; [done|by rewrite dom_mfsub|by rewrite mproj_mfsub| |].
      + simpl in *. rewrite mpen_mfsub. intros o f Ho Hi. rewrite lookup_mctr_mfsub in Ho.
        apply fmap_Some in Ho as (f0 & Ho & ->). simpl. apply fsub_mono_l. by apply (Hab o f0).
      + intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hcc Hw. rewrite mproj_mfsub in Hp.
        apply H; [done..| |done]. simpl in *. destruct Hcc as [Hdom Hcc]. split.
        * rewrite Hdom. unfold mctr. by rewrite !dom_fmap_L, dom_mfsub.
        * intros o f f' Ho Ho'. destruct (Hcc o (fsub f.1 c, f.2) f') as [E Hle].
          { by rewrite lookup_mctr_mfsub, Ho. }
          { done. }
          split; [done|]. eapply fle_trans; [by apply fsub_age|exact Hle].
    - rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & Hv1 & Hv2).
      exists v1, v2, (mfsub c Ψ1), (mfsub c Ψ2). split_and!; [done|by apply mdisj_mfsub|
        by rewrite mfsub_union|by apply IH1|by apply IH2].
    - rewrite !Vm_sum_iff. intros [(v' & -> & Hv)|(v' & -> & Hv)]; [left|right]; exists v';
        (split; [done|]); [by apply IH1|by apply IH2].
    - rewrite !Vm_ex_iff. intros (Hlb & xs & Hxs & HC & Hv). rewrite mproj_mfsub.
      split; [done|]. exists xs. split_and!; [done|done|].
      rewrite <-pclose_ty in Hv |- *. by apply IH1.
  Qed.

  Lemma Vm_age c T T' n W Ψ v : tage c T T' → V n W Ψ T v → V n W (mfsub c Ψ) T' v.
  Proof.
    intros Ha Hv. rewrite <-(pinst_ty_pvar T') . apply (Vm_age_pinst c T T' Ha pvar).
    by rewrite pinst_ty_pvar.
  Qed.

  (** Aging by c needs every busy counter of the value at least c. *)
  Lemma Vm_age_above_pinst c T T' : tage c T T' → ∀ σ n W Ψ v,
    V n W Ψ (pinst_ty σ T) v → cabove c (mpen Ψ) (mctr Ψ).
  Proof.
    induction 1 as [T Hf|S x a mt Hle|S x a mt Hi|ub lb c0 T U a Hle
                   |T1 T2 T1' T2' H1 IH1 H2 IH2|T1 T2 T1' T2' H1 IH1 H2 IH2|lb m C T T' H1 IH1];
      intros σ n W Ψ v; simpl.
    - intros Hv. pose proof (Vm_tfree_empty κ (Some N) _ _ _ _ _ (tfree_pinst σ T Hf) Hv) as ->.
      intros o f. unfold mctr. by rewrite fmap_empty, lookup_empty.
    - rewrite Vm_sess_iff. intros (o' & s' & fm & _ & -> & _ & Hcc) o f Ho _. simpl in Hcc.
      unfold mctr in Ho. rewrite map_fmap_singleton in Ho.
      apply lookup_singleton_Some in Ho as [<- <-]. simpl. destruct Hcc as (_ & _ & Hf). by eapply fle_trans.
    - rewrite Vm_sess_iff. intros (o' & s' & fm & _ & -> & Hs & Hcc) o f Ho Hn. simpl in Hcc.
      destruct Hcc as (_ & Hss & _).
      unfold mctr in Ho. rewrite map_fmap_singleton in Ho.
      apply lookup_singleton_Some in Ho as [<- <-]. exfalso. apply Hn.
      exists s'. unfold mpen. rewrite map_fmap_singleton, lookup_singleton_eq. split; [done|].
      by apply (idle_ssub _ _ Hss).
    - rewrite Vm_lolli_iff. intros (e & _ & _ & _ & Hab & _) o f Ho Hn. simpl in Hab.
      eapply fle_trans; [exact Hle|exact (Hab o f Ho Hn)].
    - rewrite Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & _ & Hd & -> & Hv1 & Hv2) o f Ho Hn.
      assert (Hd' : mpen Ψ1 ##ₘ mpen Ψ2) by (apply map_disjoint_dom; unfold mpen; rewrite !dom_fmap_L; by apply map_disjoint_dom).
      unfold mctr in Ho. rewrite map_fmap_union in Ho.
      unfold mpen in Hn. rewrite map_fmap_union in Hn.
      apply lookup_union_Some_raw in Ho as [Ho|[Ho' Ho]].
      + apply (IH1 _ _ _ _ _ Hv1 o f Ho). intros (S0 & HS0 & Hi0). apply Hn. exists S0. split; [|done].
        by apply lookup_union_Some_l.
      + apply (IH2 _ _ _ _ _ Hv2 o f Ho). intros (S0 & HS0 & Hi0). apply Hn. exists S0. split; [|done].
        apply lookup_union_Some_raw. right. split; [|done].
        rewrite lookup_fmap. rewrite lookup_fmap in Ho'. by destruct (Ψ1 !! o).
    - rewrite Vm_sum_iff. intros [(v' & _ & Hv)|(v' & _ & Hv)]; [exact (IH1 _ _ _ _ _ Hv)|exact (IH2 _ _ _ _ _ Hv)].
    - rewrite Vm_ex_iff. intros (_ & xs & _ & _ & Hv). rewrite <-pclose_ty in Hv. exact (IH1 _ _ _ _ _ Hv).
  Qed.

  Lemma Vm_age_above c T T' n W Ψ v : tage c T T' → V n W Ψ T v → cabove c (mpen Ψ) (mctr Ψ).
  Proof. intros Ha Hv. apply (Vm_age_above_pinst c T T' Ha pvar n W Ψ v). by rewrite pinst_ty_pvar. Qed.

  (** ** Subtyping

      A value of T is a value of T' when W ; Γ ⊢ T ≤ T' and the facts of
      Γ hold under σ (static/Fundamental.v, [Vrel_tsub]). A frame may
      rise, a credit may fall, and the bodies of the two existentials
      compare under Γ extended by the constraint. *)
  Lemma Vm_tsub W0 Γ T T' : tsub W0 Γ T T' → sworld_wf W0 → ∀ σ n W Ψ v,
    wmodels W W0 → hsat W σ Γ → V n W Ψ (pinst_ty σ T) v → V n W Ψ (pinst_ty σ T') v.
  Proof.
    induction 1 as [Γ
      |Γ ub lb c T1 U a c' T1' U' a' Hc Ha _ IH1 _ IH2
      |Γ T1 U T1' U' _ IH1 _ IH2
      |Γ T1 U T1' U' _ IH1 _ IH2
      |Γ m kk C ub c U U' c' Hc HU
      |Γ s s' x a a' mt Hss Ha
      |Γ lb lb' m C C' T T' Hhold Hlo _ IH]; intros Hwf σ n W Ψ v HW Hs; simpl.
    - done.
    - rewrite !Vm_lolli_iff. intros (e & -> & Hfe & Hlb & Hab & H).
      exists e. split_and!; [done|done|done|by eapply cabove_anti|].
      intros W' j Ψ0 Ψ' w F HW' Hj Hd Hub Hp Hcc Hw.
      eapply Em_ty_mono; [|exact Hc|apply H; [done..|by eapply ccall_anti|]].
      + intros m' W2 Ψ2 v' HW2 _. apply IH2; [done| |].
        * apply (wmodels_mono W). { by eapply wext_trans. } done.
        * apply (hsat_mono W). { by eapply wext_trans. } done.
      + apply IH1; [done|by apply (wmodels_mono W)|by apply (hsat_mono W)|done].
    - rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Ψ1, Ψ2. split_and!; eauto.
    - rewrite !Vm_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; eauto.
    - rewrite !Vm_box_iff. intros (-> & e & -> & Hfe & H). split; [done|]. exists e. split_and!; [done|done|].
      intros W' xs ss j F HW' Hxs Hss' Hsc Hsi HC Hj Hub.
      specialize (H W' xs ss j F HW' Hxs Hss' Hsc Hsi HC Hj Hub).
      eapply Em_ty_mono; [|exact Hc|exact H].
      intros m' W2 Ψ2 v' _ _ Hv. refine (proj1 (Vm_teq _ _ _ _ _ _ _) Hv).
      destruct kk as [|kk]; simpl in HU.
      2: { destruct HU as [->|(HU & HcU & HcU')]; [apply teq_refl|].
           unfold ty_inst. apply teq_sinst; [apply scontr_slist, Hsc|by rewrite !tcontr_pinst|by rewrite !tcontr_pinst|].
           by apply teq_pinst, teq_pinst. }
      destruct ss; [|simpl in Hss'; lia]. rewrite !sinst_ty_slist_nil.
      unfold ty_inst. by apply teq_pinst, teq_pinst.
    - rewrite !Vm_sess_iff. intros (o & s0 & fm & -> & -> & Hs0 & Hcc). exists o, s0, fm. split_and!; [done|done| |].
      + unfold seqv in *. eapply sequiv_trans; [exact Hs0|]. by apply ssub_df.
      + cbn [cnt] in *. destruct Hcc as (? & ? & ?). split_and!; [done|by eapply ssub_trans|by eapply fle_trans].
    - rewrite !Vm_ex_iff. intros (Hlb & xs & Hxs & HC & H).
      pose proof (hsat_open W σ Γ m C xs Hxs Hs HC) as Hs'.
      split.
      { destruct Hlo as [->|Hlo]; [done|].
        rewrite <-pclose_ty in H. pose proof (Vm_heads κ (Some N) n W Ψ _ v H) as Hh.
        rewrite hbot_pinst, heads_pinst in Hh.
        pose proof (pt_unshift _ σ m (pclose_shift xs m σ Hxs)) as Hu.
        destruct lb' as [| |x']; simpl in Hlo |- *; [|done|].
        - destruct Hlo as [Hht Hhb]. apply set_eq. intros y. split; [|set_solver].
          intros (o & S & x & Ho & ->)%elem_of_senv_heads. destruct (Hh Hhb o S x Ho) as (h & Hin & _).
          rewrite Hht in Hin. set_solver.
        - destruct Hlo as [Hle Hhb]. intros y (o & S & x & Ho & ->)%elem_of_senv_heads.
          destruct (Hh Hhb o S x Ho) as (h & Hin & Hhy).
          apply elem_of_map in Hin as (h0 & -> & Hh0).
          eapply w_le_trans; [|exact Hhy]. rewrite <-Hu.
          exact (sle_sem W0 W Hwf HW _ _ _ _ Hs' (Hle h0 Hh0)). }
      exists xs. split_and!; [done| |].
      + pose proof (hold_sem W0 W Hwf HW (pclose xs m σ) _ _ _ Hs' Hhold) as H2.
        by rewrite (bcs_unshift _ σ m (pclose_shift xs m σ Hxs)), (pclose_ids xs m σ Hxs) in H2.
      + rewrite <-!pclose_ty in H |- *. exact (IH Hwf (pclose xs m σ) n W Ψ v HW Hs' H).
  Qed.

  (** E follows subtyping in its result type and a rise of its frame. *)
  Lemma Em_tsub W0 Γ T T' σ n W Ψ F d d' e :
    tsub W0 Γ T T' → sworld_wf W0 → wmodels W W0 → hsat W σ Γ → fle d d' →
    E n W Ψ (pinst_ty σ T) F d e → E n W Ψ (pinst_ty σ T') F d' e.
  Proof.
    intros Hs Hwf HW Hh Hd. apply Em_ty_mono; [|done].
    intros m W2 Ψ2 v HW2 _. apply (Vm_tsub W0 Γ T T' Hs Hwf); [by apply (wmodels_mono W)|by apply (hsat_mono W)].
  Qed.
End some.
