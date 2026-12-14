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

From GV Require Export relation.MTeq static.Fundamental static.PointSubstTyped static.Sinst.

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

Lemma lookup_mctr_mfsub c Ψ o : mctr (mfsub c Ψ) !! o = (λ p : fuel * tix, (fsub p.1 c, p.2)) <$> mctr Ψ !! o.
Proof. unfold mctr, mfsub. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

Lemma mdisj_mfsub c Ψ1 Ψ2 : mfsub c Ψ1 ##ₘ mfsub c Ψ2 ↔ Ψ1 ##ₘ Ψ2.
Proof. by rewrite !map_disjoint_dom, !dom_mfsub. Qed.

(** Credit lowering commutes with an instance of the point variables. *)
(** ** E reads its result type only through V *)

Section ty_mono.
  Context (κ : ctable) (cm : option mode).


  (** A type without ends holds no end. *)
  Lemma Vm_tfree_empty n W Ψ T v : tfree T → Vm κ cm n W Ψ T v → Ψ = ∅.
  Proof.
    revert W Ψ v. induction T as [T IH] using tsize_ind. intros W Ψ v Hp.
    inversion Hp as [|ub c U|m T0 Hf0|k T0 Hf0|C T0 a0|U V HU HV|U V HU HV]; subst.
    - by intros [-> _]%Vm_unit_iff.
    - by intros [-> _]%Vm_box_iff.
    - intros H. rewrite Vm_allp_iff in H.
      eapply (IH (ty_inst (repeat (pvar 0) m) T0)); [unfold ty_inst; rewrite tsize_pinst; simpl; lia
        |by apply tfree_pinst|apply H, repeat_length].
    - intros H. rewrite Vm_alls_iff in H.
      eapply (IH (sinst_ty (slist (repeat SEnd k)) T0)); [rewrite tsize_sinst; simpl; lia|by apply tfree_sinst|].
      apply H; [apply repeat_length|apply (proj1 (sinsts_repeat_end None k))|apply cnt_sinsts_end].
    - intros (_ & Hl & _)%Vm_imp_iff. by apply senv_heads_mproj_empty.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & -> & H1 & H2)%Vm_prod_iff.
      rewrite (IH U ltac:(simpl; lia) _ _ _ HU H1), (IH V ltac:(simpl; lia) _ _ _ HV H2).
      by rewrite (left_id_L ∅ (∪)).
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff;
        [exact (IH U ltac:(simpl; lia) _ _ _ HU H)|exact (IH V ltac:(simpl; lia) _ _ _ HV H)].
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
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x0 a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1|T1].
    - intros [-> ->]%Vm_unit_iff _ o S x Hx. by rewrite mproj_empty, lookup_empty in Hx.
    - intros (e & -> & Hlb & _)%Vm_lolli_iff Hb o S x Hx.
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
    - intros (xs & Hxs & H)%Vm_exp_iff Hb o S x Hx. simpl in Hb. apply orb_false_iff in Hb as [Hb1 Hb2].
      destruct (IH (ty_inst xs T1) ltac:(unfold ty_inst; rewrite tsize_pinst; simpl; lia)
                  _ _ _ H ltac:(by unfold ty_inst; rewrite hbot_pinst) o S x Hx) as (h & Hh & Hle).
      exists h. split; [|done]. simpl. unfold ty_inst in Hh. rewrite heads_pinst in Hh.
      by rewrite <-(heads_down_plist m xs).
    - intros H Hb o S x Hx. rewrite Vm_allp_iff in H. simpl in Hb. apply orb_false_iff in Hb as [Hb1 Hb2].
      destruct (IH (ty_inst (repeat (pvar 0) m) T1) ltac:(unfold ty_inst; rewrite tsize_pinst; simpl; lia)
                  _ _ _ (H _ (repeat_length _ _)) ltac:(by unfold ty_inst; rewrite hbot_pinst) o S x Hx)
        as (h & Hh & Hle).
      exists h. split; [|done]. simpl. unfold ty_inst in Hh. rewrite heads_pinst in Hh.
      by rewrite <-(heads_down_plist m (repeat (pvar 0) m)) by (done || apply repeat_length).
    - intros H Hb o S x Hx. rewrite Vm_alls_iff in H. simpl in Hb.
      destruct (IH (sinst_ty (slist (repeat SEnd kk)) T1) ltac:(rewrite tsize_sinst; simpl; lia) _ _ _
                  (H _ (repeat_length _ _) (proj1 (sinsts_repeat_end None kk)) (cnt_sinsts_end _ _))
                  ltac:(by rewrite hbot_sinst) o S x Hx) as (h & Hh & Hle).
      exists h. split; [|done]. simpl. by rewrite heads_sinst in Hh.
    - intros (_ & Hlb & _)%Vm_imp_iff Hb o S x Hx.
      assert (x‾ ∈ senv_heads (mproj Ψ)) as Hh by (apply elem_of_senv_heads; eauto).
      destruct lb as [| |l]; simpl in Hlb, Hb |- *; try done.
      + rewrite Hlb in Hh. set_solver.
      + exists l. split; [set_solver|by apply Hlb].
    - intros (Hlb & _)%Vm_and_iff Hb o S x Hx.
      assert (x‾ ∈ senv_heads (mproj Ψ)) as Hh by (apply elem_of_senv_heads; eauto).
      destruct lb as [| |l]; simpl in Hlb, Hb |- *; try done.
      + rewrite Hlb in Hh. set_solver.
      + exists l. split; [set_solver|by apply Hlb].
    - intros H. by apply Vm_fresh_iff in H.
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
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).



  (** ** Aging *)

  (** Aging read at an instance of the point and the session variables. *)
  Lemma Vm_age_gen c T T' : tage c T T' → ∀ σ τ n W Ψ v,
    V n W Ψ (sinst_ty τ (pinst_ty σ T)) v → V n W (mfsub c Ψ) (sinst_ty τ (pinst_ty σ T')) v.
  Proof.
    induction 1 as [T Hf|S x a mt Hle|S x a mt Hi|ub lb c0 T U a Hca
                   |T1 T2 T1' T2' H1 IH1 H2 IH2|T1 T2 T1' T2' H1 IH1 H2 IH2|m T T' H1 IH1
                   |m T T' H1 IH1|kk T T' H1 IH1 Hok|lb C T ac Hlb0 Hca|lb C T T' H1 IH1|T T' H1 IH1];
      intros σ τ n W Ψ v; simpl.
    - intros Hv. pose proof (Vm_tfree_empty κ (Some N) _ _ _ _ _ (tfree_sinst τ _ (tfree_pinst σ T Hf)) Hv) as ->.
      by rewrite mfsub_empty.
    - rewrite !Vm_sess_iff. intros (o & s' & fm & -> & -> & Hs & Hcc). simpl in Hcc.
      destruct Hcc as (Hm & Hss & Hf).
      exists o, s', (fsub fm.1 c, fm.2). rewrite mfsub_singleton. split_and!; try done.
      simpl. split_and!; [done|done|by apply fsub_mono_l].
    - rewrite !Vm_sess_iff. intros (o & s' & fm & -> & -> & Hs & Hcc). simpl in Hcc.
      destruct Hcc as (Hm & Hss & Hf).
      exists o, s', (fsub fm.1 c, fm.2). rewrite mfsub_singleton. split_and!; try done.
      simpl. split_and!; [done|done|by apply fsub_mono_l].
    - rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hab & H). exists e.
      split_and!; [done|by rewrite mproj_mfsub| |].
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
    - rewrite !Vm_exp_iff. intros (xs & Hxs & Hv). exists xs. split; [done|].
      rewrite <-ty_inst_sinst, <-pclose_ty in Hv |- *. by apply IH1.
    - rewrite !Vm_allp_iff. intros H xs Hxs. specialize (H xs Hxs).
      rewrite <-ty_inst_sinst, <-pclose_ty in H |- *. by apply IH1.
    - rewrite !Vm_alls_iff. intros H ss Hss Hsc Hsi. specialize (H ss Hss Hsc Hsi).
      rewrite sinst_ty_sinst in H |- *. by apply IH1.
    - rewrite !Vm_imp_iff. intros (Hv & Hlb & Hab & H).
      split_and!; [done|by rewrite mproj_mfsub| |].
      + simpl in *. rewrite mpen_mfsub. intros o f Ho Hi. rewrite lookup_mctr_mfsub in Ho.
        apply fmap_Some in Ho as (f0 & Ho & ->). simpl. apply fsub_mono_l. by apply (Hab o f0).
      + intros W' Ψ0 HW HC Hp Hcc. rewrite mproj_mfsub in Hp.
        apply H; [done..|]. simpl in *. destruct Hcc as [Hdom Hcc]. split.
        * rewrite Hdom. unfold mctr. by rewrite !dom_fmap_L, dom_mfsub.
        * intros o f f' Ho Ho'. destruct (Hcc o (fsub f.1 c, f.2) f') as [E Hle].
          { by rewrite lookup_mctr_mfsub, Ho. }
          { done. }
          split; [done|]. eapply fle_trans; [by apply fsub_age|exact Hle].
    - rewrite !Vm_and_iff. intros (Hlb & HC & Hv). rewrite mproj_mfsub. split_and!; [done|done|by apply IH1].
      - intros H. by apply Vm_fresh_iff in H.
  Qed.

  Lemma Vm_age_pinst c T T' : tage c T T' → ∀ σ n W Ψ v,
    V n W Ψ (pinst_ty σ T) v → V n W (mfsub c Ψ) (pinst_ty σ T') v.
  Proof.
    intros Ha σ n W Ψ v Hv. rewrite <-(proj1 sinst_id_mut (pinst_ty σ T') SVar) by done.
    apply (Vm_age_gen c T T' Ha σ SVar). by rewrite (proj1 sinst_id_mut _ SVar).
  Qed.

  Lemma Vm_age c T T' n W Ψ v : tage c T T' → V n W Ψ T v → V n W (mfsub c Ψ) T' v.
  Proof.
    intros Ha Hv. rewrite <-(pinst_ty_pvar T') . apply (Vm_age_pinst c T T' Ha pvar).
    by rewrite pinst_ty_pvar.
  Qed.

  (** Aging by c needs every busy counter of the value at least c. *)
  Lemma Vm_age_above_gen c T T' : tage c T T' → ∀ σ τ n W Ψ v,
    V n W Ψ (sinst_ty τ (pinst_ty σ T)) v → cabove c (mpen Ψ) (mctr Ψ).
  Proof.
    induction 1 as [T Hf|S x a mt Hle|S x a mt Hi|ub lb c0 T U a Hle
                   |T1 T2 T1' T2' H1 IH1 H2 IH2|T1 T2 T1' T2' H1 IH1 H2 IH2|m T T' H1 IH1
                   |m T T' H1 IH1|kk T T' H1 IH1 Hok|lb C T ac Hlb0 Hle|lb C T T' H1 IH1|T T' H1 IH1];
      intros σ τ n W Ψ v; simpl.
    - intros Hv. pose proof (Vm_tfree_empty κ (Some N) _ _ _ _ _ (tfree_sinst τ _ (tfree_pinst σ T Hf)) Hv) as ->.
      intros o f. unfold mctr. by rewrite fmap_empty, lookup_empty.
    - rewrite Vm_sess_iff. intros (o' & s' & fm & _ & -> & _ & Hcc) o f Ho _. simpl in Hcc.
      unfold mctr in Ho. rewrite map_fmap_singleton in Ho.
      apply lookup_singleton_Some in Ho as [<- <-]. simpl. destruct Hcc as (_ & _ & Hf). by eapply fle_trans.
    - rewrite Vm_sess_iff. intros (o' & s' & fm & _ & -> & Hs & Hcc) o f Ho Hn. simpl in Hcc.
      destruct Hcc as (_ & Hss & _).
      unfold mctr in Ho. rewrite map_fmap_singleton in Ho.
      apply lookup_singleton_Some in Ho as [<- <-]. exfalso. apply Hn.
      exists s'. unfold mpen. rewrite map_fmap_singleton, lookup_singleton_eq. split; [done|].
      apply (idle_ssub _ _ Hss). by apply idle_sinst_any.
    - rewrite Vm_lolli_iff. intros (e & _ & _ & Hab & _) o f Ho Hn. simpl in Hab.
      eapply fle_trans; [exact Hle|exact (Hab o f Ho Hn)].
    - rewrite Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & _ & Hd & -> & Hv1 & Hv2) o f Ho Hn.
      assert (Hd' : mpen Ψ1 ##ₘ mpen Ψ2) by (apply map_disjoint_dom; unfold mpen; rewrite !dom_fmap_L; by apply map_disjoint_dom).
      unfold mctr in Ho. rewrite map_fmap_union in Ho.
      unfold mpen in Hn. rewrite map_fmap_union in Hn.
      apply lookup_union_Some_raw in Ho as [Ho|[Ho' Ho]].
      + apply (IH1 _ _ _ _ _ _ Hv1 o f Ho). intros (S0 & HS0 & Hi0). apply Hn. exists S0. split; [|done].
        by apply lookup_union_Some_l.
      + apply (IH2 _ _ _ _ _ _ Hv2 o f Ho). intros (S0 & HS0 & Hi0). apply Hn. exists S0. split; [|done].
        apply lookup_union_Some_raw. right. split; [|done].
        rewrite lookup_fmap. rewrite lookup_fmap in Ho'. by destruct (Ψ1 !! o).
    - rewrite Vm_sum_iff. intros [(v' & _ & Hv)|(v' & _ & Hv)]; [exact (IH1 _ _ _ _ _ _ Hv)|exact (IH2 _ _ _ _ _ _ Hv)].
    - rewrite Vm_exp_iff. intros (xs & _ & Hv). rewrite <-ty_inst_sinst, <-pclose_ty in Hv.
      exact (IH1 _ _ _ _ _ _ Hv).
    - rewrite Vm_allp_iff. intros H. specialize (H (repeat (pvar 0) m) (repeat_length _ _)).
      rewrite <-ty_inst_sinst, <-pclose_ty in H. exact (IH1 _ _ _ _ _ _ H).
    - rewrite Vm_alls_iff. intros H.
      specialize (H (repeat SEnd kk) (repeat_length _ _) (proj1 (sinsts_repeat_end None kk)) (sinsts_repeat_end N kk)).
      rewrite sinst_ty_sinst in H. exact (IH1 _ _ _ _ _ _ H).
    - rewrite Vm_imp_iff. intros (_ & _ & Hab & _) o f Ho Hn. simpl in Hab.
      eapply fle_trans; [exact Hle|exact (Hab o f Ho Hn)].
    - rewrite Vm_and_iff. intros (_ & _ & Hv). exact (IH1 _ _ _ _ _ _ Hv).
      - intros H. by apply Vm_fresh_iff in H.
  Qed.

  Lemma Vm_age_above_pinst c T T' : tage c T T' → ∀ σ n W Ψ v,
    V n W Ψ (pinst_ty σ T) v → cabove c (mpen Ψ) (mctr Ψ).
  Proof.
    intros Ha σ n W Ψ v Hv. apply (Vm_age_above_gen c T T' Ha σ SVar n W Ψ v).
    by rewrite (proj1 sinst_id_mut _ SVar).
  Qed.

  Lemma Vm_age_above c T T' n W Ψ v : tage c T T' → V n W Ψ T v → cabove c (mpen Ψ) (mctr Ψ).
  Proof. intros Ha Hv. apply (Vm_age_above_pinst c T T' Ha pvar n W Ψ v). by rewrite pinst_ty_pvar. Qed.

  (** ** Subtyping

      A value of T is a value of T' when W ; Γ ⊢ T ≤ T' and the facts of
      Γ hold under σ (static/Fundamental.v, [Vrel_tsub]). A frame may
      rise, a credit may fall, and the bodies of the two existentials
      compare under Γ extended by the constraint. *)
  (** Subtyping transfers V and E (2026-12-14, split-fresh), by induction on
      the sizes of the two types: the codomain of an arrow is read through E,
      which at Иι. T reads every placement (static/Fundamental.v, [Vtr_k]). *)
  Definition Vtr_m W0 Γ T T' : Prop := ∀ σ n W Ψ v,
    wmodels W W0 → hsat W σ Γ → V n W Ψ (pinst_ty σ T) v → V n W Ψ (pinst_ty σ T') v.
  Definition Etr_m W0 Γ T T' : Prop := ∀ σ n W Ψ F d d' e,
    wmodels W W0 → hsat W σ Γ → fle d d' → E n W Ψ (pinst_ty σ T) F d e → E n W Ψ (pinst_ty σ T') F d' e.

  Lemma Etr_of_Vtr_m W0 : ∀ T Γ T', tsub W0 Γ T T' →
    (∀ U U', tsize U + tsize U' ≤ tsize T + tsize T' → ∀ Γ', tsub W0 Γ' U U' → Vtr_m W0 Γ' U U') →
    Etr_m W0 Γ T T'.
  Proof.
    intros T. remember (fdepth T) as k eqn:Hk. revert T Hk.
    induction k as [k IHk] using lt_wf_ind; intros T -> Γ T' Hsub HV σ n W Ψ F d d' e HW Hs Hdd HE.
    destruct (plain_or_fresh T) as [Hp|(T0 & ->)].
    { eapply (Em_ty_mono κ (Some N) n W _ _ d d'); [by apply plain_pinst| |exact Hdd|exact HE].
      intros m W2 Ψ2 v HW2 _. apply (HV T T' (Nat.le_refl _) Γ Hsub σ m W2 Ψ2 v);
        [by apply (wmodels_mono W)|by apply (hsat_mono W)]. }
    inversion Hsub as [| | | | | | | | | | |Γ0 T0a T0' Hsub0]; subst.
    cbn [pinst_ty] in HE |- *. rewrite Em_fresh_iff in HE. apply Em_fresh_iff.
    intros W1 ρ HW1 Hρ. specialize (HE W1 ρ HW1 Hρ).
    assert (wmodels W1 W0) as HW1' by (by apply (wmodels_mono W)).
    destruct ρ as [p|C]; simpl in HE |- *.
    - rewrite <-!pclose_ty in HE |- *.
      refine (IHk (fdepth T0) _ T0 eq_refl _ T0' Hsub0 _ (pclose [p] 1 σ) n W1 Ψ F d d' e HW1' _ Hdd HE); [simpl; lia| |].
      + intros U U' HU Γ' Hs'. apply (HV U U'); [simpl; lia|done].
      + exact (hsat_open W1 σ Γ 1 bcs_true [p] eq_refl (hsat_mono _ _ _ _ HW1 Hs) (wholds_true W1 [p])).
    - eapply (Em_ty_mono κ (Some N) n W1 _ _ d d'); [| |exact Hdd|exact HE]; [done|]. intros m W2 Ψ2 v HW2 _ Hv.
      apply Vm_exp_iff in Hv as (xs & Hxs & Hv). apply Vm_exp_iff. exists xs. split; [done|].
      destruct xs as [|π [|]]; simpl in Hxs; try lia.
      unfold ty_inst in Hv |- *. cbn [pinst_ty] in Hv |- *.
      apply Vm_and_iff in Hv as (Hlb & HC & Hv). apply Vm_and_iff. split_and!; [done|done|].
      change (pinst_ty (plist [π]) (pinst_ty (pup 1 σ) T0)) with (ty_inst [π] (pinst_ty (pup 1 σ) T0)) in Hv.
      change (pinst_ty (plist [π]) (pinst_ty (pup 1 σ) T0')) with (ty_inst [π] (pinst_ty (pup 1 σ) T0')).
      rewrite <-!pclose_ty in Hv |- *.
      apply (HV T0 T0' ltac:(simpl; lia) (hc_open 1 bcs_true Γ) Hsub0 (pclose [π] 1 σ) m W2 Ψ2 v).
      + exact (wmodels_mono W1 W2 W0 HW2 HW1').
      + apply (hsat_open W2 σ Γ 1 bcs_true [π] eq_refl); [|apply wholds_true].
        apply (hsat_mono W); [eapply wext_trans; [exact HW1|exact HW2]|done].
      + exact Hv.
  Qed.

  Lemma Vtr_k_m W0 : ∀ k Γ T T', tsize T + tsize T' ≤ k → tsub W0 Γ T T' → Vtr_m W0 Γ T T'.
  Proof.
    induction k as [k IHk] using lt_wf_ind. intros Γ T T' Hk Hsub.
    assert (∀ U U', tsize U + tsize U' < tsize T + tsize T' → ∀ Γ', tsub W0 Γ' U U' → Vtr_m W0 Γ' U U') as IHV.
    { intros U U' HU Γ' Hs'. eapply (IHk (tsize U + tsize U')); [lia|apply Nat.le_refl|exact Hs']. }
    assert (∀ U U', tsize U + tsize U' < tsize T + tsize T' → ∀ Γ', tsub W0 Γ' U U' → Etr_m W0 Γ' U U') as IHE.
    { intros U U' HU Γ' Hs'. apply (Etr_of_Vtr_m W0 U Γ' U' Hs'). intros U0 U0' HU0 Γ'' Hs''. apply IHV; [lia|done]. }
    clear IHk. unfold Vtr_m in IHV |- *. unfold Etr_m in IHE.
    destruct Hsub as [Γ
      |Γ ub lb c T1 U a c' T1' U' a' Hc Ha Hs1 Hs2
      |Γ T1 U T1' U' Hs1 Hs2
      |Γ T1 U T1' U' Hs1 Hs2
      |Γ ub c U U' c' Hc HU
      |Γ s s' x a a' mt Hss Ha
      |Γ m T T' Hsub0
      |Γ m T T' Hsub|Γ kk T T' Hsub Hok|Γ lb C T T' ac ac' Hsub Hac|Γ lb lb' C C' T T' Hhold Hlo Hsub|Γ T T' Hsub]; intros σ n W Ψ v HW Hs; simpl.
    - done.
    - rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hab & H).
      exists e. split_and!; [done|done|by eapply cabove_anti|].
      intros W' j Ψ0 Ψ' w F HW' Hj Hd Hub Hp Hcc Hw.
      eapply (IHE U U' ltac:(simpl; lia) Γ Hs2 σ j W');
        [by apply (wmodels_mono W)|by apply (hsat_mono W)|exact Hc|apply H; [done..|by eapply ccall_anti|]].
      apply (IHV T1' T1 ltac:(simpl; lia) Γ Hs1 σ j W' Ψ' w); [by apply (wmodels_mono W)|by apply (hsat_mono W)|done].
    - rewrite !Vm_prod_iff.
      pose proof (IHV T1 T1' ltac:(simpl; lia) Γ Hs1) as IH1. pose proof (IHV U U' ltac:(simpl; lia) Γ Hs2) as IH2. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, Ψ1, Ψ2. split_and!; eauto.
    - rewrite !Vm_sum_iff.
      pose proof (IHV T1 T1' ltac:(simpl; lia) Γ Hs1) as IH1. pose proof (IHV U U' ltac:(simpl; lia) Γ Hs2) as IH2. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; eauto.
    - rewrite !Vm_box_iff. intros (-> & e & -> & H). split; [done|]. exists e. split_and!; [done|].
      intros W' j F HW' Hj Hub. specialize (H W' j F HW' Hj Hub).
      eapply (Em_fle κ (Some N)); [exact Hc|].
      refine (proj1 (Em_teq κ N _ _ _ _ _ _ _ _ _) H). by apply teq_pinst.
    - rewrite !Vm_sess_iff. intros (o & s0 & fm & -> & -> & Hs0 & Hcc). exists o, s0, fm. split_and!; [done|done| |].
      + unfold seqv in *. eapply sequiv_trans; [exact Hs0|]. by apply ssub_df.
      + cbn [cnt] in *. destruct Hcc as (? & ? & ?). split_and!; [done|by eapply ssub_trans|by eapply fle_trans].
    - rewrite !Vm_exp_iff.
      pose proof (IHV T T' ltac:(simpl; lia) _ Hsub0) as IH0. intros (xs & Hxs & H). exists xs. split; [done|].
      rewrite <-!pclose_ty in H |- *.
      exact (IH0 (pclose xs m σ) n W Ψ v HW (hsat_open W σ Γ m bcs_true xs Hxs Hs (wholds_true W xs)) H).
    - rewrite !Vm_allp_iff.
      pose proof (IHV T T' ltac:(simpl; lia) _ Hsub) as IH. intros H xs Hxs. specialize (H xs Hxs).
      rewrite <-!pclose_ty in H |- *.
      exact (IH (pclose xs m σ) n W Ψ v HW (hsat_open W σ Γ m bcs_true xs Hxs Hs (wholds_true W xs)) H).
    - rewrite !Vm_alls_iff.
      pose proof (IHV T T' ltac:(simpl; lia) _ Hsub) as IH. intros H ss Hss Hsc Hsi. specialize (H ss Hss Hsc Hsi).
      destruct Hok as [->|[->|[(Hq & HcT & HcT')|Hb]]].
      + destruct ss; [|simpl in Hss; lia]. rewrite !sinst_ty_slist_nil in H |- *.
        exact (IH σ n W Ψ v HW Hs H).
      + exact H.
      + refine (proj1 (Vm_teq κ N _ _ _ _ _ _ _) H).
        apply teq_sinst; [apply scontr_slist, Hsc|by rewrite !tcontr_pinst|by rewrite !tcontr_pinst|].
        by apply teq_pinst.
      + destruct T as [| | | |ub0 c0 U0| | | | | | | ], T' as [| | | |ub1 c1 U1| | | | | | | ]; try done.
        destruct Hb as [<- HU]. assert (fle c0 c1) as Hc01 by (by inversion Hsub).
        revert H. cbn [pinst_ty sinst_ty]. rewrite !Vm_box_iff.
        intros (-> & e & -> & He). split; [done|]. exists e. split; [done|].
        intros W'' j F HW'' Hj Hub. eapply (Em_fle κ (Some N)); [exact Hc01|].
        refine (proj1 (Em_teq κ N _ _ _ _ _ _ _ _ _) (He W'' j F HW'' Hj Hub)).
        destruct HU as [<-|(HU & HcU & HcU')]; [apply teq_refl|].
        apply teq_sinst; [apply scontr_slist, Hsc|by rewrite !tcontr_pinst|by rewrite !tcontr_pinst|].
        by apply teq_pinst.
    - rewrite !Vm_imp_iff.
      pose proof (IHV T T' ltac:(simpl; lia) _ Hsub) as IH. intros (Hv & Hlb & Hab & H). split_and!; [done|done|by eapply cabove_anti|].
      intros W' Ψ0 HW' HC Hp Hcc.
      specialize (H W' Ψ0 HW' HC Hp ltac:(by eapply ccall_anti)).
      pose proof (hsat_open W' σ Γ 0 C [] eq_refl (hsat_mono _ _ _ _ HW' Hs) HC) as Hs'.
      rewrite (pinst_ty_ext T σ (pclose [] 0 σ)) in H by (intros; symmetry; apply pclose_nil).
      rewrite (pinst_ty_ext T' σ (pclose [] 0 σ)) by (intros; symmetry; apply pclose_nil).
      exact (IH _ n W' Ψ0 v (wmodels_mono _ _ _ HW' HW) Hs' H).
    - rewrite !Vm_and_iff.
      pose proof (IHV T T' ltac:(simpl; lia) _ Hsub) as IH1. intros (Hlb & HC & H).
      pose proof (hsat_open W σ Γ 0 C [] eq_refl Hs HC) as Hs'.
      rewrite (pinst_ty_ext T σ (pclose [] 0 σ)) in H by (intros; symmetry; apply pclose_nil).
      split_and!.
      + destruct Hlo as [->|Hlo]; [done|].
        pose proof (Vm_heads κ (Some N) n W Ψ _ v H) as Hh.
        rewrite hbot_pinst, heads_pinst in Hh.
        pose proof (pt_unshift _ σ 0 (pclose_shift [] 0 σ eq_refl)) as Hu.
        destruct lb' as [| |x']; simpl in Hlo |- *; [|done|].
        * destruct Hlo as [Hht Hhb]. apply set_eq. intros y. split; [|set_solver].
          intros (o & S & x & Ho & ->)%elem_of_senv_heads. destruct (Hh Hhb o S x Ho) as (h & Hin & _).
          rewrite Hht in Hin. set_solver.
        * destruct Hlo as [Hle Hhb]. intros y (o & S & x & Ho & ->)%elem_of_senv_heads.
          destruct (Hh Hhb o S x Ho) as (h & Hin & Hhy).
          apply elem_of_map in Hin as (h0 & -> & Hh0).
          eapply w_le_trans; [|exact Hhy]. rewrite <-Hu.
          exact (sle_sem W0 W HW _ _ _ _ Hs' (Hle h0 Hh0)).
      + pose proof (hold_sem W0 W HW (pclose [] 0 σ) _ _ _ Hs' Hhold) as H2.
        by rewrite (bcs_unshift _ σ 0 (pclose_shift [] 0 σ eq_refl)), (pclose_ids [] 0 σ eq_refl) in H2.
      + rewrite (pinst_ty_ext T' σ (pclose [] 0 σ)) by (intros; symmetry; apply pclose_nil).
        exact (IH1 (pclose [] 0 σ) n W Ψ v HW Hs' H).
      - intros H. by apply Vm_fresh_iff in H.
  Qed.

  Lemma Vm_tsub W0 Γ T T' : tsub W0 Γ T T' → ∀ σ n W Ψ v,
    wmodels W W0 → hsat W σ Γ → V n W Ψ (pinst_ty σ T) v → V n W Ψ (pinst_ty σ T') v.
  Proof. intros H. exact (Vtr_k_m W0 (tsize T + tsize T') Γ T T' (Nat.le_refl _) H). Qed.

  (** E follows subtyping in its result type and a rise of its frame. *)
  Lemma Em_tsub W0 Γ T T' σ n W Ψ F d d' e :
    tsub W0 Γ T T' → wmodels W W0 → hsat W σ Γ → fle d d' →
    E n W Ψ (pinst_ty σ T) F d e → E n W Ψ (pinst_ty σ T') F d' e.
  Proof.
    intros Hs HW Hh Hd. apply (Etr_of_Vtr_m W0 T Γ T' Hs); [|done|done|done].
    intros U U' _ Γ' Hs'. exact (Vm_tsub W0 Γ' U U' Hs').
  Qed.
End some.
