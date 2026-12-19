(** * Closure of P at every mode (P_LF stage 1)

    The lemmas of relation/Closure.v for P[κ,cm]: monotone in the world
    ([Pm_mono]) and downward closed in the index ([Pm_down]). Q-Send
    names the payload environment Ψout, which holds exactly the ends of
    the payload ([mq_send_exact]). At mode None the lemmas are those of
    [Prel] through [Pm_none_rel]. *)

From GV Require Export relation.MClosure.

Section mpclosure.
  Context (κ : ctable) (cm : option mode).

  Lemma Pm_mono n W W' Ψ T p : W ⊑ W' → Pm κ cm n W Ψ T p → Pm κ cm n W' Ψ T p.
  Proof.
    intros HW. rewrite !Pm_iff.
    intros H H0. apply MPbody_intro. intros W1 HW1. apply (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ (H H0)). by eapply wext_trans.
  Qed.

  Lemma Pm_down m : ∀ n W Ξ T q, ole m n → Pm κ cm n W Ξ T q → Pm κ cm m W Ξ T q.
  Proof.
    induction m as [m IHm] using oind. intros n W Ξ T q Hmn HP.
    apply Pm_iff. intros Hm0. assert (olt ozero n) as Hn0 by exact (olt_trans_le _ _ _ Hm0 Hmn).
    revert W Ξ T q HP.
    refine (Pm_ind κ cm n (λ W Ξ T q, MPbody κ cm m (Vm κ cm) (Pm κ cm) (Vm κ cm m) (Pm κ cm m) W Ξ T q)
      Hn0 _).
    intros W Ξ T q H. apply MPbody_intro. intros W1 HW1.
    destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ H HW1) as (Hs & Hr & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    assert (∀ c W Ξ T0 q', mat_cost_P n c (Pm κ cm)
        (λ W Ξ T q, Pm κ cm n W Ξ T q ∧ MPbody κ cm m (Vm κ cm) (Pm κ cm) (Vm κ cm m) (Pm κ cm m) W Ξ T q)
        W Ξ T0 q' →
      mat_cost_P m c (Pm κ cm) (Pm κ cm m) W Ξ T0 q') as Hac.
    { intros c W0 Ξ0 T0 q' [A1 A2]. split.
      - intros Hc. apply Pm_iff. intros _. by apply A1.
      - intros Hc j Hj. apply (IHm j (oadd_lt _ _ _ Hc Hj) j); [apply ole_refl|].
        apply A2; [done|exact (ole_trans _ _ _ Hj Hmn)]. }
    split; [|split; [|split; [|unfold MPsteps; split_and!]]].
    - intros Hirr. destruct (Hs Hirr) as (v & E & Hq & Hv & HE). exists v, E.
      split_and!; [done| |done]. eapply Vm_down; [exact Hmn|exact Hv].
    - done.
    - done.
    - intros ev q' Hst Hτ Hnd Hd. destruct (H1 ev q' Hst Hτ Hnd Hd) as (Wn & Ξn & HWn & Hc & Hqn).
      exists Wn, Ξn. split_and!; [done|done|]. apply Hac. exact Hqn.
    - intros i o w q' Hst.
      destruct (H2 i o w q' Hst)
        as (S0 & x & fm & m' & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      exists S0, x, fm, m', U, S, Ψv, Ψr, Θe, Σe, Ψout, Ξ'. split_and!; [done..| |by apply Hac].
      eapply mat_cost_V_down; [exact Hmn|exact A10].
    - intros i o w q' Hst. destruct (H3 i o w q' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & AX & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done|done|].
      intros j Ψin Ξ' K Hj Hd Hok Heq Hwf Hw. apply (A3 _ Ψin Ξ' K); [exact (ole_trans _ _ _ Hj Hmn)|done..].
    - intros i o q' Hst. destruct (H4 i o q' Hst) as (S0 & x & fm & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hst. destruct (H5 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hst. destruct (H6 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i os q' Hst.
      destruct (H7 i os q' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o q' Hst. destruct (H8 i o q' Hst) as (A1 & Ξ' & A2 & A3 & A4).
      split; [done|]. exists Ξ'. split_and!; [done|done|by apply Hac].
  Qed.

  Lemma mat_cost_P_down n m c W Ψ T p :
    ole m n → mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ψ T p → mat_cost_P m c (Pm κ cm) (Pm κ cm m) W Ψ T p.
  Proof.
    intros Hmn [H1 H2]. split; intros Hc; [eapply Pm_down; [exact Hmn|by apply H1]|].
    intros j Hj. apply H2; [done|exact (ole_trans _ _ _ Hj Hmn)].
  Qed.

  (** The payload environment of Q-Send holds exactly the ends of the
      payload, at a positive level. *)
  Lemma Vm_tfree_nil n W Ψ T v : tfree T → Vm κ cm n W Ψ T v → Ψ = ∅.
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

End mpclosure.




(** The two ends of a channel, in either order. *)
Lemma mpair_sym en en' : mpair en en' → mpair en' en.
Proof.
  intros [H1 H2]. split; [by apply tpair_comm|].
  apply ssub_dual in H2. by rewrite dual_involutive in H2.
Qed.

(** A pair stays a pair when one end keeps its tickets and bound and
    moves up in ⊑. *)
Lemma mpair_mono en en1 en' : en1.2.2 = en.2.2 → ssub en.1.1 en1.1.1 → mpair en en' → mpair en1 en'.
Proof.
  intros Ht Hs [H1 H2]. split; [by rewrite Ht|].
  eapply ssub_trans; [apply ssub_dual; exact Hs|exact H2].
Qed.


(** A restricted entry is never idle. *)
Lemma sres_live : ¬ idle sres.
Proof. unfold idle, sres. by cbn. Qed.

(** ** Relabelling the threads (from soup/Relabel.v's [krelabel])

    Two liftings of one soup differ by a bijection of the thread
    identifiers ([rlb f g M1 M2]). P moves along it, with the holders of
    the held ends relabelled by f ([Pm_relabel]), so the choice of a
    lifting is immaterial. *)

(** [idle_dec] is in relation/Relation.v. *)

Definition hrelabel (f : nat → nat) (Ξ : held) : held := (λ he : hentry, (f he.1, he.2)) <$> Ξ.

(** Every holder of Ξ satisfies A. *)
Definition hth (Ξ : held) (A : nat → Prop) : Prop := ∀ o t en, Ξ !! o = Some (t, en) → A t.

Definition finj (f : nat → nat) (A : nat → Prop) : Prop := ∀ a b, A a → A b → f a = f b → a = b.

Definition rlb (f g : nat → nat) (M1 M2 : gmap nat expr) : Prop :=
  (∀ t e, M1 !! t = Some e → M2 !! f t = Some e ∧ g (f t) = t) ∧
  (∀ t' e, M2 !! t' = Some e → M1 !! g t' = Some e ∧ f (g t') = t').

Definition pick_rl (f : nat → nat) (k : pick) : pick :=
  match k with PickChild j => PickChild (f j) | _ => k end.

Definition ev_rl (f : nat → nat) (ev : event) : event :=
  match ev with
  | EvSolo i α k => EvSolo (f i) α (pick_rl f k)
  | EvSync i j σ => EvSync (f i) (f j) σ
  | EvOffer i σ => EvOffer (f i) σ
  end.

Section relabel_facts.
  Implicit Types (Ξ : held) (f g : nat → nat).

  Lemma hrelabel_Some f Ξ o t en : hrelabel f Ξ !! o = Some (t, en) ↔ ∃ t0, Ξ !! o = Some (t0, en) ∧ t = f t0.
  Proof.
    unfold hrelabel. rewrite lookup_fmap. split.
    - intros ([t0 en0] & E & [= -> ->])%fmap_Some. eauto.
    - intros (t0 & E & ->). by rewrite E.
  Qed.

  Lemma hrelabel_None f Ξ o : hrelabel f Ξ !! o = None ↔ Ξ !! o = None.
  Proof. unfold hrelabel. rewrite lookup_fmap. apply fmap_None. Qed.

  Lemma dom_hrelabel f Ξ : dom (hrelabel f Ξ) = dom Ξ.
  Proof. apply dom_fmap_L. Qed.

  Lemma hview_hrelabel f Ξ : hview (hrelabel f Ξ) = hview Ξ.
  Proof. unfold hview, hrelabel. rewrite <-map_fmap_compose. done. Qed.

  Lemma hifc_hrelabel f C Ξ : hifc C (hrelabel f Ξ) = hifc C Ξ.
  Proof. unfold hifc. by rewrite hview_hrelabel. Qed.

  Lemma hpt_hrelabel f Ξ o : hpt (hrelabel f Ξ) o = hpt Ξ o.
  Proof. unfold hpt, hrelabel. rewrite lookup_fmap. by destruct (Ξ !! o). Qed.

  Lemma hrelabel_ext f f' Ξ A : hth Ξ A → (∀ t, A t → f t = f' t) → hrelabel f Ξ = hrelabel f' Ξ.
  Proof.
    intros Hth Hf. apply map_eq. intros o. unfold hrelabel. rewrite !lookup_fmap.
    destruct (Ξ !! o) as [[t en]|] eqn:E; [|done]. simpl. rewrite (Hf t); [done|]. exact (Hth o t en E).
  Qed.

  Lemma hrelabel_inv f g Ξ A : hth Ξ A → (∀ t, A t → g (f t) = t) → hrelabel g (hrelabel f Ξ) = Ξ.
  Proof.
    intros Hth Hgf. apply map_eq. intros o. unfold hrelabel. rewrite !lookup_fmap.
    destruct (Ξ !! o) as [[t en]|] eqn:E; [|done]. simpl. rewrite (Hgf t); [done|]. exact (Hth o t en E).
  Qed.

  Lemma hth_hrelabel f Ξ A B : hth Ξ A → (∀ t, A t → B (f t)) → hth (hrelabel f Ξ) B.
  Proof. intros H HB o t en (t0 & E & ->)%hrelabel_Some. apply HB. exact (H o t0 en E). Qed.

  Lemma hth_mono Ξ A B : hth Ξ A → (∀ t, A t → B t) → hth Ξ B.
  Proof. intros H HB o t en E. apply HB. exact (H o t en E). Qed.

  Lemma hrelabel_insert f Ξ o t en : hrelabel f (<[o := (t, en)]> Ξ) = <[o := (f t, en)]> (hrelabel f Ξ).
  Proof. unfold hrelabel. by rewrite fmap_insert. Qed.

  Lemma hrelabel_delete f Ξ o : hrelabel f (delete o Ξ) = delete o (hrelabel f Ξ).
  Proof. unfold hrelabel. by rewrite fmap_delete. Qed.

  Lemma hrelabel_union f Ξ1 Ξ2 : hrelabel f (Ξ1 ∪ Ξ2) = hrelabel f Ξ1 ∪ hrelabel f Ξ2.
  Proof. unfold hrelabel. apply map_fmap_union. Qed.

  Lemma hrelabel_filter f Ξ (M : gset cend) :
    hrelabel f (filter (λ oe : cend * hentry, oe.1 ∉ M) Ξ) = filter (λ oe : cend * hentry, oe.1 ∉ M) (hrelabel f Ξ).
  Proof.
    apply map_eq. intros o. unfold hrelabel. rewrite lookup_fmap, !map_lookup_filter, lookup_fmap.
    destruct (Ξ !! o) as [he|]; simpl; [|done]. by destruct (decide (o ∈ M)) as [Ho|Ho];
      [rewrite !option_guard_False by (simpl; tauto)|rewrite !option_guard_True by done].
  Qed.

  Lemma hrelabel_kmapr f (g : cend → cend) Ξ : hrelabel f (kmapr g Ξ) = kmapr g (hrelabel f Ξ).
  Proof.
    unfold hrelabel, kmapr. rewrite <-list_to_map_fmap, map_to_list_fmap. f_equal.
    rewrite <-!list_fmap_compose. apply list_fmap_ext. by intros _ [o he] _.
  Qed.

  Lemma hrelabel_hown f (M : gset cend) j Ξ : hrelabel f (hown M j Ξ) = hown M (f j) (hrelabel f Ξ).
  Proof.
    apply map_eq. intros o. unfold hrelabel, hown. rewrite lookup_fmap, !map_lookup_imap, lookup_fmap.
    destruct (Ξ !! o) as [[t en]|]; simpl; [|done]. by destruct (decide (o ∈ M)).
  Qed.

  Lemma hrelabel_arrive f i (Ψin : menv) :
    hrelabel f ((λ en, (i, en)) <$> Ψin) = (λ en, (f i, en)) <$> Ψin.
  Proof. unfold hrelabel. by rewrite <-map_fmap_compose. Qed.

  (** The updates move along an injective relabelling. *)
  Lemma hlow_rl f A i X Ξ Ξ' : finj f A → hth Ξ A → A i →
    hlow i X Ξ Ξ' → hlow (f i) X (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi (Hd & Hk & Hdec). split_and!.
    - by rewrite !dom_hrelabel.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some Hc. simpl in Hc.
      apply hrelabel_Some. exists t0. split; [|done]. apply (Hk o (t0, en) E). simpl.
      destruct Hc as [Hc|Hc]; [left; intros ->; done|by right].
    - intros o en (t0 & E & Ht)%hrelabel_Some HO HM.
      assert (t0 = i) as -> by (apply Hinj; [exact (Hth o t0 en E)|done|by symmetry]).
      destruct (Hdec o en E HO HM) as [H1 H2]. split.
      + intros Hid. apply hrelabel_Some. exists i. by rewrite (H1 Hid).
      + intros Hid. destruct (H2 Hid) as (a' & E' & Ha). exists a'. split; [|done].
        apply hrelabel_Some. by exists i.
  Qed.

  Lemma hlow_hth i X Ξ Ξ' A : hlow i X Ξ Ξ' → hth Ξ A → hth Ξ' A.
  Proof.
    intros (Hd & Hk & Hdec) Hth o t en E.
    assert (o ∈ dom Ξ) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    apply elem_of_dom in Ho as [[t0 en0] E0].
    destruct (decide (t0 = i ∧ o ∉ X)) as [[Ht0 HX]|Hn]; [subst t0|].
    - destruct (Hdec o en0 E0 HX ltac:(set_solver)) as [H1 H2].
      destruct (decide (idle en0.1.1)) as [Hid|Hid].
      + rewrite (H1 Hid) in E. injection E as <- <-. exact (Hth o i en0 E0).
      + destruct (H2 Hid) as (a' & E' & _). rewrite E' in E. injection E as <- _. exact (Hth o i en0 E0).
    - rewrite (Hk o (t0, en0) E0) in E; [injection E as <- <-; exact (Hth o t0 en0 E0)|].
      simpl. destruct (decide (t0 = i)) as [Ht0|Ht]; [subst t0; right; destruct (decide (o ∈ X)); tauto|by left].
  Qed.

  Lemma hlow_holds i X Ξ Ξ' t o : hlow i X Ξ Ξ' → holds Ξ t o → holds Ξ' t o.
  Proof.
    intros (Hd & Hk & Hdec) [en E].
    destruct (decide (t = i ∧ o ∉ X)) as [[Ht0 HX]|Hn]; [subst t|].
    - destruct (Hdec o en E HX ltac:(set_solver)) as [H1 H2].
      destruct (decide (idle en.1.1)) as [Hid|Hid]; [exists en; by apply H1|].
      destruct (H2 Hid) as (a' & E' & _). by eexists.
    - exists en. apply (Hk o (t, en) E). simpl.
      destruct (decide (t = i)) as [Ht0|Ht]; [subst t; right; destruct (decide (o ∈ X)); tauto|by left].
  Qed.

  Lemma hmove_rl f A i j M Ξ Ξ' : finj f A → hth Ξ A → A i →
    hmove i j M Ξ Ξ' → hmove (f i) (f j) M (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi (Hd & Hk & Hmv). split_and!.
    - by rewrite !dom_hrelabel.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some Ho. apply hrelabel_Some. exists t0.
      split; [|done]. exact (Hk o (t0, en) E Ho).
    - intros o en Ho (t0 & E & Ht)%hrelabel_Some.
      assert (t0 = i) as -> by (apply Hinj; [exact (Hth o t0 en E)|done|by symmetry]).
      destruct (Hmv o en Ho E) as (a' & E' & Ha). exists a'. split; [|done]. apply hrelabel_Some. by exists j.
  Qed.

  Lemma hmove_hth i j M Ξ Ξ' A : hmove i j M Ξ Ξ' → hth Ξ A → A j →
    (∀ e, e ∈ M → e ∈ dom Ξ → holds Ξ i e) → hth Ξ' A.
  Proof.
    intros (Hd & Hk & Hmv) Hth Hj HM o t en E.
    assert (o ∈ dom Ξ) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    pose proof Ho as Ho'. apply elem_of_dom in Ho as [[t0 en0] E0].
    destruct (decide (o ∈ M)) as [HoM|HoM].
    - destruct (HM o HoM Ho') as [en1 E1]. destruct (Hmv o en1 HoM E1) as (a' & E' & _).
      rewrite E' in E. by injection E as <- _.
    - rewrite (Hk o _ E0 HoM) in E. injection E as <- <-. exact (Hth o t0 en0 E0).
  Qed.

  Lemma holds_rl f Ξ i o : holds Ξ i o → holds (hrelabel f Ξ) (f i) o.
  Proof. intros [en E]. exists en. apply hrelabel_Some. eauto. Qed.

  Lemma holds_hth Ξ A i o : hth Ξ A → holds Ξ i o → A i.
  Proof. intros H [en E]. exact (H o i en E). Qed.

  Lemma hth_insert Ξ A o t en : hth Ξ A → A t → hth (<[o := (t, en)]> Ξ) A.
  Proof.
    intros H Ht o' t' en' E. destruct (decide (o' = o)) as [->|Hne].
    - rewrite lookup_insert_eq in E. by injection E as <- _.
    - rewrite lookup_insert_ne in E by done. exact (H o' t' en' E).
  Qed.

  Lemma hth_delete Ξ A o : hth Ξ A → hth (delete o Ξ) A.
  Proof. intros H o' t' en' E. apply lookup_delete_Some in E as [_ E]. exact (H o' t' en' E). Qed.

  Lemma hth_filter Ξ A (M : gset cend) : hth Ξ A → hth (filter (λ oe : cend * hentry, oe.1 ∉ M) Ξ) A.
  Proof. intros H o' t' en' E. apply map_lookup_filter_Some in E as [E _]. exact (H o' t' en' E). Qed.

  Lemma hth_union Ξ1 Ξ2 A : hth Ξ1 A → hth Ξ2 A → hth (Ξ1 ∪ Ξ2) A.
  Proof.
    intros H1 H2 o t en E. apply lookup_union_Some_raw in E as [E|[_ E]]; [exact (H1 o t en E)|exact (H2 o t en E)].
  Qed.

  Lemma hth_kmapr (g : cend → cend) Ξ A : hth Ξ A → hth (kmapr g Ξ) A.
  Proof.
    intros H o t en E. unfold kmapr in E. apply elem_of_list_to_map_2 in E.
    apply list_elem_of_fmap in E as ([o0 [t0 en0]] & Heq & E). simpl in Heq. simplify_eq. apply elem_of_map_to_list in E.
    exact (H _ _ _ E).
  Qed.

  Lemma hth_hown Ξ A (M : gset cend) j : hth Ξ A → A j → hth (hown M j Ξ) A.
  Proof.
    intros H Hj o t en E. unfold hown in E. rewrite map_lookup_imap in E.
    destruct (Ξ !! o) as [[t0 en0]|] eqn:E0; simpl in E; [|done]. injection E as E.
    destruct (decide (o ∈ M)); injection E as <- <-; [done|exact (H o t0 en0 E0)].
  Qed.

  Lemma hth_arrive A i (Ψin : menv) : A i → hth ((λ en, (i, en)) <$> Ψin) A.
  Proof. intros Hi o t en E. rewrite lookup_fmap in E. apply fmap_Some in E as (en0 & _ & [= -> _]). done. Qed.

  Lemma hlinkok_rl f i o1 o2 Ξ : hlinkok i o1 o2 Ξ → hlinkok (f i) o1 o2 (hrelabel f Ξ).
  Proof.
    intros (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & H). exists S1, S2, x, a1, m1, a2, m2.
    split_and!; [apply hrelabel_Some; eauto|apply hrelabel_Some; eauto|apply H..].
  Qed.

  Lemma hrelabel_hsty1 f o S Ξ : hrelabel f (hsty1 o S Ξ) = hsty1 o S (hrelabel f Ξ).
  Proof.
    apply map_eq. intros o'. unfold hrelabel, hsty1. rewrite lookup_fmap.
    destruct (decide (o' = o)) as [->|Hne].
    - rewrite !lookup_alter_eq, lookup_fmap. destruct (Ξ !! o) as [[t [[S0 y] fm]]|]; reflexivity.
    - rewrite !lookup_alter_ne by done. by rewrite lookup_fmap.
  Qed.

  Lemma hreq_rl f C Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hreq C (hrelabel f Ξ1) (hrelabel f Ξ2).
  Proof.
    intros [Hd H]. split; [by rewrite !dom_hrelabel|].
    intros o [t1 en1] [t2 en2] (u1 & E1 & ->)%hrelabel_Some (u2 & E2 & ->)%hrelabel_Some.
    destruct (H o _ _ E1 E2) as (Ht & Hp & Hc & H4). simpl in *. subst u2.
    unfold hreq_at. simpl. split_and!; done.
  Qed.

  (** Filters on the keys of a map of held ends. *)
  Lemma hrelabel_filter_key f Ξ (P : cend * hentry → Prop) `{∀ x, Decision (P x)} :
    (∀ o he he', P (o, he) ↔ P (o, he')) → hrelabel f (filter P Ξ) = filter P (hrelabel f Ξ).
  Proof.
    intros HP. apply map_eq. intros o. unfold hrelabel. rewrite lookup_fmap, !map_lookup_filter, lookup_fmap.
    destruct (Ξ !! o) as [he|]; simpl; [|done].
    destruct (decide (P (o, he))) as [Ho|Ho].
    - rewrite (option_guard_True (P (o, he))) by done.
      rewrite (option_guard_True (P (o, _))) by (by apply (HP o he)). done.
    - rewrite (option_guard_False (P (o, he))) by done.
      rewrite (option_guard_False (P (o, _))) by (by rewrite <-(HP o he)). done.
  Qed.

  Lemma hth_filter_key Ξ A (P : cend * hentry → Prop) `{∀ x, Decision (P x)} : hth Ξ A → hth (filter P Ξ) A.
  Proof. intros Hh o' t' en' E. apply map_lookup_filter_Some in E as [E _]. exact (Hh o' t' en' E). Qed.

  (** The ghost release [hrel]. *)
  Lemma hrel_refl C Ξ : hrel C Ξ Ξ.
  Proof. exists ∅. split; [set_solver|]. symmetry. apply map_filter_id. intros o he _. simpl. set_solver. Qed.

  Lemma hrel_rl f C Ξ Ξ' : hrel C Ξ Ξ' → hrel C (hrelabel f Ξ) (hrelabel f Ξ').
  Proof. intros (R & HR & ->). exists R. split; [done|]. apply hrelabel_filter_key. intros; simpl; tauto. Qed.

  Lemma hth_hrel C Ξ Ξ' A : hrel C Ξ Ξ' → hth Ξ A → hth Ξ' A.
  Proof. intros (R & _ & ->). apply hth_filter_key. Qed.

  Lemma hrel_lookup C Ξ Ξ' o he : hrel C Ξ Ξ' → Ξ' !! o = Some he → Ξ !! o = Some he.
  Proof. intros (R & _ & ->) E. by apply map_lookup_filter_Some in E as [E _]. Qed.

  Lemma hrel_lookup_ifc C Ξ Ξ' o : hrel C Ξ Ξ' → ech o ∉ C → Ξ' !! o = Ξ !! o.
  Proof.
    intros (R & HR & ->) Ho. rewrite map_lookup_filter. destruct (Ξ !! o) as [he|]; simpl; [|done].
    rewrite option_guard_True; [done|]. simpl. set_solver.
  Qed.

  Lemma hrel_dom C Ξ Ξ' : hrel C Ξ Ξ' → dom Ξ' ⊆ dom Ξ.
  Proof. intros Hr o [he E]%elem_of_dom. apply elem_of_dom. exists he. by eapply hrel_lookup. Qed.

  (** A released end: its channel is restricted and its dual is released too. *)
  Lemma hrel_gone C Ξ Ξ' o : hrel C Ξ Ξ' → o ∈ dom Ξ → o ∉ dom Ξ' → ech o ∈ C ∧ edual o ∉ dom Ξ'.
  Proof.
    intros (R & HR & ->) [he E]%elem_of_dom Hn. rewrite elem_of_dom in Hn.
    rewrite map_lookup_filter, E in Hn. simpl in Hn.
    destruct (decide (ech o ∈ R)) as [HoR|HoR].
    - split; [set_solver|]. rewrite not_elem_of_dom, map_lookup_filter.
      destruct (Ξ !! edual o); simpl; [|done]. rewrite option_guard_False; [done|]. simpl. rewrite ech_edual. tauto.
    - exfalso. apply Hn. rewrite option_guard_True; [by eexists|done].
  Qed.

  (** An entry whose end or dual end stays after a release is kept. *)
  Lemma hrel_keep C Ξ Ξ' o he : hrel C Ξ Ξ' → Ξ !! o = Some he → o ∈ dom Ξ' ∨ edual o ∈ dom Ξ' →
    Ξ' !! o = Some he.
  Proof.
    intros Hr E Hd. destruct (decide (o ∈ dom Ξ')) as [Ho|Ho].
    - apply elem_of_dom in Ho as [he' E']. by rewrite (hrel_lookup C Ξ Ξ' o he' Hr E') in E; simplify_eq.
    - exfalso. destruct Hd as [?|Hd]; [done|]. apply (proj2 (hrel_gone C Ξ Ξ' o Hr ltac:(by apply elem_of_dom_2 in E) Ho)), Hd.
  Qed.

  Lemma hifc_hrel C Ξ Ξ' : hrel C Ξ Ξ' → hifc C Ξ' = hifc C Ξ.
  Proof.
    intros Hr. apply map_eq. intros o. unfold hifc, hview. rewrite !map_lookup_filter, !lookup_fmap.
    destruct (decide (ech o ∈ C)) as [Ho|Ho].
    - destruct (Ξ' !! o), (Ξ !! o); simpl; rewrite ?option_guard_False by (simpl; tauto); done.
    - by rewrite (hrel_lookup_ifc C Ξ Ξ' o Hr Ho).
  Qed.

  (** The forgetting [hforget] of the protocols of the channels K. *)
  Lemma lookup_hforget K Ξ o : hforget K Ξ !! o = Ξ !! o ≫= λ he,
    if decide (ech o ∈ K) then (if decide (idle he.2.1.1) then None else Some (he.1, ((sres, he.2.1.2), he.2.2)))
    else Some he.
  Proof. unfold hforget. apply map_lookup_imap. Qed.

  Lemma hforget_lookup_ifc K Ξ o : ech o ∉ K → hforget K Ξ !! o = Ξ !! o.
  Proof. intros Ho. rewrite lookup_hforget. destruct (Ξ !! o); simpl; [|done]. by rewrite decide_False. Qed.

  Lemma hforget_lookup_Some K Ξ o he' : hforget K Ξ !! o = Some he' ↔
    ∃ he, Ξ !! o = Some he ∧
      ((ech o ∉ K) ∧ he' = he ∨ (ech o ∈ K) ∧ ¬ idle he.2.1.1 ∧ he' = (he.1, ((sres, he.2.1.2), he.2.2))).
  Proof.
    rewrite lookup_hforget. destruct (Ξ !! o) as [he|]; simpl.
    - split.
      + intros Hs. exists he. split; [done|]. repeat case_decide; simplify_eq; [right; by split_and!|left; by split].
      + intros (he0 & [= <-] & [[Ho ->]|(Ho & Hi & ->)]); [by rewrite decide_False|by rewrite decide_True, decide_False].
    - split; [done|]. by intros (? & ? & _).
  Qed.

  Lemma hforget_lookup_None K Ξ o : hforget K Ξ !! o = None ↔
    Ξ !! o = None ∨ ∃ he, Ξ !! o = Some he ∧ ech o ∈ K ∧ idle he.2.1.1.
  Proof.
    rewrite lookup_hforget. destruct (Ξ !! o) as [he|]; simpl; [|split; [by left|done]].
    split.
    - intros Hn. right. exists he. split; [done|]. repeat case_decide; simplify_eq; by split.
    - intros [?|(he0 & [= <-] & Ho & Hi)]; [done|]. by rewrite decide_True, decide_True.
  Qed.

  Lemma hforget_empty Ξ : hforget ∅ Ξ = Ξ.
  Proof. apply map_eq. intros o. apply hforget_lookup_ifc. set_solver. Qed.

  Lemma dom_hforget K Ξ : dom (hforget K Ξ) ⊆ dom Ξ.
  Proof. intros o [he (he0 & E & _)%hforget_lookup_Some]%elem_of_dom. by apply elem_of_dom_2 in E. Qed.

  Lemma hforget_shape K Ξ o i S x fm : ech o ∈ K → hforget K Ξ !! o = Some (i, ((S, x), fm)) → S = sres.
  Proof. intros Ho (he & _ & [[? _]|(_ & _ & [= _ -> _ _])])%hforget_lookup_Some; [done|done]. Qed.

  Lemma hrelabel_hforget f K Ξ : hrelabel f (hforget K Ξ) = hforget K (hrelabel f Ξ).
  Proof.
    apply map_eq. intros o. unfold hrelabel. rewrite lookup_fmap, !lookup_hforget, lookup_fmap.
    destruct (Ξ !! o) as [he|]; simpl; [|done]. by repeat case_decide.
  Qed.

  Lemma hth_hforget K Ξ A : hth Ξ A → hth (hforget K Ξ) A.
  Proof.
    intros H o t en (he & E & [[_ <-]|(_ & _ & [= -> _])])%hforget_lookup_Some.
    - exact (H o t en E).
    - destruct he as [t0 en0]. exact (H o t0 en0 E).
  Qed.

  Lemma hifc_hforget C K Ξ : K ⊆ C → hifc C (hforget K Ξ) = hifc C Ξ.
  Proof.
    intros HK. apply map_eq. intros o. unfold hifc, hview. rewrite !map_lookup_filter, !lookup_fmap.
    destruct (decide (ech o ∈ C)) as [Ho|Ho].
    - destruct (hforget K Ξ !! o), (Ξ !! o); simpl; rewrite ?option_guard_False by (simpl; tauto); done.
    - rewrite hforget_lookup_ifc; [done|set_solver].
  Qed.

  (** A τ link [hlink] and the opening of an offered send [hopen]. *)
  Lemma hlink_rl f C i o1 o2 Ξ Ξ' : hlink C i o1 o2 Ξ Ξ' → hlink C (f i) o1 o2 (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros [(S1 & S2 & x & a1 & m1 & a2 & m2 & S' & E1 & E2 & L1 & L2 & H1 & H2 & ->)|(H0 & H1 & H2)].
    - left. exists S1, S2, x, a1, m1, a2, m2, S'. split_and!; [apply hrelabel_Some; eauto|apply hrelabel_Some; eauto
        |done..|]. by rewrite hrelabel_kmapr, hrelabel_delete, hrelabel_delete, hrelabel_hsty1.
    - right. rewrite !dom_hrelabel. split_and!; [done| |].
      + intros Hc. rewrite (H1 Hc). apply hrelabel_filter_key. intros; simpl; tauto.
      + intros Hc. destruct (H2 Hc) as (t & j & S2 & x & fm & S' & fm' & E & Hid & Hs & ->).
        exists (f t), (f j), S2, x, fm, S', fm'.
        split_and!; [apply hrelabel_Some; eauto|done..|by rewrite hrelabel_insert].
  Qed.

  (** The four cases of a τ link: both held; o1 released and o2
      restricted; o1 released and o2 an interface end; o1 held and o2
      released. Under the shape of [hk_restr] they are [hlink]
      ([hlink_iff4]). *)
  Definition hlink4 (C : gset chan) (i : nat) (o1 o2 : cend) (Ξ Ξ' : held) : Prop :=
    (∃ S1 S2 x a1 m1 a2 m2 S', Ξ !! o1 = Some (i, ((S1, x), (a1, m1))) ∧ Ξ !! o2 = Some (i, ((S2, x‾), (a2, m2))) ∧
       tlink a1 m2 ∧ tlink a2 m1 ∧ (ech o2 ∉ C → ssub S2 S') ∧ (ech o2 ∈ C → S' = sres) ∧
       Ξ' = kmapr (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) S' Ξ)))) ∨
    (o1 ∉ dom Ξ ∧ ech o2 ∈ C ∧ Ξ' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech o2) Ξ) ∨
    (o1 ∉ dom Ξ ∧ ech o2 ∉ C ∧ ∃ t j S2 x fm S' fm', Ξ !! o2 = Some (j, ((S2, x), fm)) ∧ idle S2 ∧ ssub S2 S' ∧
       Ξ' = <[o2 := (t, ((S', x), fm'))]> Ξ) ∨
    (o1 ∈ dom Ξ ∧ ech o2 ∈ C ∧ o2 ∉ dom Ξ ∧ Ξ' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1) Ξ).

  Lemma filter_two_chans_l (Ξ : held) o1 o2 : o1 ∉ dom Ξ → edual o1 ∉ dom Ξ →
    filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1 ∧ ech oe.1 ≠ ech o2) Ξ =
    filter (λ oe : cend * hentry, ech oe.1 ≠ ech o2) Ξ.
  Proof.
    intros N1 N2. apply map_filter_ext. intros k he E. simpl. split; [tauto|]. intros Hk. split; [|done].
    intros Ek. destruct o1, k; simpl in Ek; subst; apply elem_of_dom_2 in E; simpl in *; tauto.
  Qed.

  Lemma filter_two_chans_r (Ξ : held) o1 o2 : o2 ∉ dom Ξ → edual o2 ∉ dom Ξ →
    filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1 ∧ ech oe.1 ≠ ech o2) Ξ =
    filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1) Ξ.
  Proof.
    intros N1 N2. apply map_filter_ext. intros k he E. simpl. split; [tauto|]. intros Hk. split; [done|].
    intros Ek. destruct o2, k; simpl in Ek; subst; apply elem_of_dom_2 in E; simpl in *; tauto.
  Qed.

  Lemma hlink_iff4 C i o1 o2 Ξ Ξ' : ech o1 ∈ C → (∀ o, ech o ∈ C → o ∈ dom Ξ → edual o ∈ dom Ξ) →
    hlink C i o1 o2 Ξ Ξ' ↔ hlink4 C i o1 o2 Ξ Ξ'.
  Proof.
    intros Hc1 Hr.
    assert (∀ o, ech o ∈ C → o ∉ dom Ξ → edual o ∉ dom Ξ) as Hr'.
    { intros o Ho No Hd. apply No. rewrite <-(edual_edual o). apply Hr; [by rewrite ech_edual|done]. }
    split.
    - intros [H|(Hn & H1 & H2)]; [by left|right].
      destruct (decide (o1 ∈ dom Ξ)) as [Y1|N1].
      + assert (o2 ∉ dom Ξ) as N2 by (destruct Hn; tauto).
        destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
        * right; right. split_and!; [done|done|done|]. rewrite (H1 Hc2). apply filter_two_chans_r; [done|by apply Hr'].
        * exfalso. destruct (H2 Hc2) as (t & j & S2 & x & fm & S' & fm' & E & _). apply N2. by eapply elem_of_dom_2.
      + destruct (decide (ech o2 ∈ C)) as [Hc2|Hc2].
        * left. split_and!; [done|done|]. rewrite (H1 Hc2). apply filter_two_chans_l; [done|by apply Hr'].
        * right; left. split_and!; [done|done|]. exact (H2 Hc2).
    - intros [H|[(N1 & Hc2 & ->)|[(N1 & Hc2 & H)|(Y1 & Hc2 & N2 & ->)]]]; [by left|right..].
      + split_and!; [by left|intros _; symmetry; apply filter_two_chans_l; [done|by apply Hr']|done].
      + split_and!; [by left|done|intros _; exact H].
      + split_and!; [by right|intros _; symmetry; apply filter_two_chans_r; [done|by apply Hr']|done].
  Qed.

  (** The three releasing or acquiring cases of [hlink4], each a case of
      [hlink]. *)
  Lemma hlink_rel1 C i o1 o2 Ξ Ξ' : o1 ∉ dom Ξ → ech o2 ∈ C → edual o1 ∉ dom Ξ →
    Ξ' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech o2) Ξ → hlink C i o1 o2 Ξ Ξ'.
  Proof.
    intros N1 Hc N1' ->. right. split_and!; [by left|intros _; by rewrite filter_two_chans_l|by intros Hn].
  Qed.

  Lemma hlink_rel2 C i o1 o2 Ξ Ξ' : o1 ∈ dom Ξ → ech o2 ∈ C → o2 ∉ dom Ξ → edual o2 ∉ dom Ξ →
    Ξ' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1) Ξ → hlink C i o1 o2 Ξ Ξ'.
  Proof.
    intros _ Hc N2 N2' ->. right. split_and!; [by right|intros _; by rewrite filter_two_chans_r|by intros Hn].
  Qed.

  Lemma hlink_acq C i o1 o2 Ξ Ξ' : o1 ∉ dom Ξ → ech o2 ∉ C →
    (∃ t j S2 x fm S' fm', Ξ !! o2 = Some (j, ((S2, x), fm)) ∧ idle S2 ∧ ssub S2 S' ∧
       Ξ' = <[o2 := (t, ((S', x), fm'))]> Ξ) → hlink C i o1 o2 Ξ Ξ'.
  Proof. intros N1 Hc H. right. split_and!; [by left|by intros Hn|intros _; exact H]. Qed.

  Lemma hacq_keep K Ξ Ξ' o he : hacq K Ξ Ξ' → Ξ !! o = Some he → Ξ' !! o = Some he.
  Proof. intros [H _]. apply H. Qed.

  Lemma hacq_dom K Ξ Ξ' k : hacq K Ξ Ξ' → k ∈ dom Ξ' → k ∈ dom Ξ ∨ ech k ∈ K.
  Proof.
    intros [_ H] (he & Hk)%elem_of_dom. destruct (Ξ !! k) as [he0|] eqn:E; [left; by apply elem_of_dom_2 in E|].
    right. by destruct (H k he Hk E).
  Qed.

  Lemma hacq_refl K Ξ : hacq K Ξ Ξ.
  Proof. split; [done|]. intros o he E E'. by rewrite E in E'. Qed.

  Lemma hacq_rl f K Ξ Ξ' : hacq K Ξ Ξ' → hacq K (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros [H1 H2]. split.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some. apply hrelabel_Some. exists t0. split; [|done].
      exact (H1 o _ E).
    - intros o [t en] (t0 & E & ->)%hrelabel_Some Hn. apply hrelabel_None in Hn.
      destruct (H2 o _ E Hn) as (A1 & A2 & A3). split_and!; [done|by apply hrelabel_None|by rewrite dom_hrelabel].
  Qed.

  Lemma hopen_rl f C M Ξ Ξ' : hopen C M Ξ Ξ' → hopen C M (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros [H1 H2]. split.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some. destruct (H1 o _ E) as (S & E' & HS). exists S. split; [|done].
      apply hrelabel_Some. eauto.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some Hn. apply hrelabel_None in Hn. exact (H2 o _ E Hn).
  Qed.

  Lemma hreq_hth C Ξ1 Ξ2 A : hreq C Ξ1 Ξ2 → hth Ξ1 A → hth Ξ2 A.
  Proof.
    intros [Hd H] Hth o t en E.
    assert (o ∈ dom Ξ1) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    apply elem_of_dom in Ho as [[t0 en0] E0]. destruct (H o _ _ E0 E) as (Ht & _). simpl in Ht. subst t0.
    exact (Hth o t en0 E0).
  Qed.

  Lemma hsnd_rl f A C M i o Ξ Ξ' : finj f A → hth Ξ A → A i →
    hsnd C M i o Ξ Ξ' → hsnd C M (f i) o (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi (S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & E1 & U1 & Hw & H1 & Hq & ->).
    exists S0, x, a, m, ξ, U, S, (hrelabel f Ξ1), (hrelabel f Ξ2). split_and!.
    - apply hrelabel_Some. eauto.
    - done.
    - intros e He. destruct (Hw e He) as [Hh|[Hd0 Hc0]]; [left; by apply holds_rl|right].
      rewrite dom_hrelabel. done.
    - by apply (hlow_rl f A).
    - by apply hopen_rl.
    - by rewrite hrelabel_insert, hrelabel_filter.
  Qed.

  (** The update of an event, relabelled. The actors are in A, the
      holders of Ξ too, and f is injective on A. *)
  Lemma hstep_rl C f A ev Ξ Ξ' : finj f A → hth Ξ A →
    (∀ t, t ∈ ev_parts ev → A t) → (∀ i α j, ev = EvSolo i α (PickChild j) → A j) →
    hstep C ev Ξ Ξ' → hstep C (ev_rl f ev) (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hparts Hchild. destruct ev as [i α k|i j σ|i σ]; simpl in *.
    - assert (A i) as Hi by (apply Hparts; set_solver).
      destruct α as [| |c|v|σ|od]; [| | | |destruct σ|]; destruct k as [|j|o1 o2]; simpl; try (intros ->; done).
      + by apply (hlow_rl f A).
      + by apply (hlow_rl f A).
      + by apply (hlow_rl f A).
      + intros (π & m1 & m2 & ->); exists π, m1, m2; by rewrite !hrelabel_insert.
      + intros (π & m1 & m2 & ->); exists π, m1, m2; by rewrite !hrelabel_insert.
      + intros (π & m1 & m2 & ->); exists π, m1, m2; by rewrite !hrelabel_insert.
      + intros (M & HM & ->). exists M. split; [intros e He; by apply holds_rl, HM|]. apply hrelabel_hown.
      + apply hlink_rl.
      + intros (Ξo & H1o & H2o & H3o & ->). exists (hrelabel f Ξo). split_and!.
        * by rewrite dom_hrelabel.
        * intros Hn. rewrite (H2o Hn). apply fmap_empty.
        * intros k [t en] (t0 & E & ->)%hrelabel_Some. exact (H3o k _ E).
        * rewrite hrelabel_union, hrelabel_delete. by destruct (decide (ech od ∈ C)); rewrite ?hrelabel_delete.
      + intros (Ξo & H1o & H2o & H3o & ->). exists (hrelabel f Ξo). split_and!.
        * by rewrite dom_hrelabel.
        * intros Hn. rewrite (H2o Hn). apply fmap_empty.
        * intros k [t en] (t0 & E & ->)%hrelabel_Some. exact (H3o k _ E).
        * rewrite hrelabel_union, hrelabel_delete. by destruct (decide (ech od ∈ C)); rewrite ?hrelabel_delete.
      + intros (Ξo & H1o & H2o & H3o & ->). exists (hrelabel f Ξo). split_and!.
        * by rewrite dom_hrelabel.
        * intros Hn. rewrite (H2o Hn). apply fmap_empty.
        * intros k [t en] (t0 & E & ->)%hrelabel_Some. exact (H3o k _ E).
        * rewrite hrelabel_union, hrelabel_delete. by destruct (decide (ech od ∈ C)); rewrite ?hrelabel_delete.
    - assert (A i) as Hi by (apply Hparts; set_solver). assert (A j) as Hj by (apply Hparts; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (M & S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & Ξc &
          E1 & E2 & Hw & Ha & Hb & Hc & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha. pose proof (hlow_hth _ _ _ _ _ Hb Htha) as Hthb.
        exists M, S0, x, a, m, S0', x', a', m', (hrelabel f Ξa), (hrelabel f Ξb), (hrelabel f Ξc).
        split_and!.
        * apply hrelabel_Some. eauto.
        * apply hrelabel_Some. eauto.
        * intros e He. destruct (Hw e He) as [Hh|[Hd0 Hc0]]; [left; by apply holds_rl|right].
          rewrite dom_hrelabel. done.
        * by apply (hlow_rl f A).
        * by apply (hlow_rl f A).
        * by apply (hmove_rl f A).
        * by rewrite !hrelabel_insert.
      + intros (Ξa & Ξb & H1 & H2 & Ha & Hb & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha.
        exists (hrelabel f Ξa), (hrelabel f Ξb). split_and!; [by apply holds_rl|by apply holds_rl
          |by apply (hlow_rl f A)|by apply (hlow_rl f A)|by rewrite !hrelabel_delete].
      + intros (S0 & x & a & m & S0' & x' & a' & m' & Ξa & Ξb & E1 & E2 & Ha & Hb & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha.
        exists S0, x, a, m, S0', x', a', m', (hrelabel f Ξa), (hrelabel f Ξb). split_and!.
        * apply hrelabel_Some. eauto.
        * apply hrelabel_Some. eauto.
        * by apply (hlow_rl f A).
        * by apply (hlow_rl f A).
        * by rewrite !hrelabel_insert.
    - assert (A i) as Hi by (apply Hparts; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (M & HM). exists M. by apply (hsnd_rl f A).
      + intros (Ξ1 & H1 & H2 & ->). exists (hrelabel f Ξ1).
        split_and!; [by apply holds_rl|by apply (hlow_rl f A)|by rewrite hrelabel_delete].
      + intros (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & H1 & ->).
        exists S0, x, a, m, S1, S2, (hrelabel f Ξ1). split_and!; [apply hrelabel_Some; eauto|done
          |by apply (hlow_rl f A)|by rewrite hrelabel_insert].
      + intros (S0 & x & a & m & S1 & S2 & Ξ1 & E1 & U1 & H1 & ->).
        exists S0, x, a, m, S1, S2, (hrelabel f Ξ1). split_and!; [apply hrelabel_Some; eauto|done
          |by apply (hlow_rl f A)|by rewrite hrelabel_insert].
      + intros (o1 & o2 & E & Hne & Hl & ->). exists o1, o2. split_and!; [done|done|by apply hlinkok_rl|].
        by rewrite !hrelabel_delete.
  Qed.

  Lemma cpost_rl f C ev : cpost C (ev_rl f ev) = cpost C ev.
  Proof. destruct ev as [i α k|i j σ|i σ]; simpl; [|done|done]. by destruct α as [| | |v|σ|od]; [| | | |destruct σ|]; destruct k. Qed.

  Lemma cghost_rl f C ev : cghost C (ev_rl f ev) = cghost C ev.
  Proof. destruct ev as [i α k|i j σ|i σ]; simpl; [|done|done]. by destruct α as [| | |v|σ|od]; [| | | |destruct σ|]; destruct k. Qed.

  Lemma hghost_rl f K Ξ Ξ' : hghost K Ξ Ξ' → hghost K (hrelabel f Ξ) (hrelabel f Ξ').
  Proof. intros (Ξa & Hq & Hr). exists (hrelabel f Ξa). split; [by apply hacq_rl|by apply hrel_rl]. Qed.

  Lemma hnext_rl C f A ev Ξ Ξ' : finj f A → hth Ξ A →
    (∀ t, t ∈ ev_parts ev → A t) → (∀ i α j, ev = EvSolo i α (PickChild j) → A j) →
    hnext C ev Ξ Ξ' → hnext C (ev_rl f ev) (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hp Hc (Ξ0 & Hs & Hg). exists (hrelabel f Ξ0). split; [by apply (hstep_rl C f A)|].
    rewrite cghost_rl. by apply hghost_rl.
  Qed.

  Lemma hlmax_rl f A i X Ξ : finj f A → hth Ξ A → A i → hrelabel f (hlmax i X Ξ) = hlmax (f i) X (hrelabel f Ξ).
  Proof.
    intros Hinj Hth Hi. apply map_eq. intros o. unfold hrelabel, hlmax. rewrite lookup_fmap, !map_lookup_imap, lookup_fmap.
    destruct (Ξ !! o) as [[t en]|] eqn:E; simpl; [|done].
    assert (A t) as Ht by exact (Hth o t en E).
    destruct (decide (t = i ∧ o ∉ X ∧ ¬ idle en.1.1)) as [H|H];
      destruct (decide (f t = f i ∧ o ∉ X ∧ ¬ idle en.1.1)) as [H'|H']; simpl.
    - destruct H as (-> & _). done.
    - exfalso. apply H'. destruct H as (-> & ?). done.
    - exfalso. apply H. destruct H' as (Hf & ?). split; [|done]. by apply Hinj.
    - done.
  Qed.

  Lemma hrecv_rl f A K i o Ψin Ξ Ξ' : finj f A → hth Ξ A → A i →
    hrecv K i o Ψin Ξ Ξ' → hrecv K (f i) o Ψin (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & U1 & H1 & EΞ1 & ->).
    exists S0, x, a, m, ξ, U, S, (hrelabel f Ξ1). split_and!; [apply hrelabel_Some; eauto|done
      |by apply (hlow_rl f A)|by rewrite EΞ1, (hlmax_rl f A)|].
    by rewrite hrelabel_hforget, hrelabel_union, hrelabel_insert, hrelabel_arrive.
  Qed.

  Lemma hrecv_hth K i o Ψin Ξ Ξ' A : hrecv K i o Ψin Ξ Ξ' → hth Ξ A → A i → hth Ξ' A.
  Proof.
    intros (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & U1 & H1 & _ & ->) Hth Hi.
    apply hth_hforget, hth_union; [apply hth_insert; [by eapply hlow_hth|done]|by apply hth_arrive].
  Qed.

  Lemma hsend_out_rl f A C i Ξ Ψout : finj f A → hth Ξ A → A i →
    hsend_out C i Ξ Ψout → hsend_out C (f i) (hrelabel f Ξ) Ψout.
  Proof.
    intros Hinj Hth Hi H. intros e en (t0 & E & Ht)%hrelabel_Some He.
    assert (t0 = i) as -> by (apply Hinj; [exact (Hth e t0 en E)|done|by symmetry]). by apply H.
  Qed.
End relabel_facts.

Section rlb_facts.
  Implicit Types (f g : nat → nat).

  Lemma rlb_insert f g M1 M2 i1 i2 e : rlb f g M1 M2 → f i1 = i2 → g i2 = i1 →
    rlb f g (<[i1 := e]> M1) (<[i2 := e]> M2).
  Proof.
    intros [H1 H2] Hf Hg. split.
    - intros t e0 E. destruct (decide (t = i1)) as [->|Ht].
      + rewrite lookup_insert_eq in E. injection E as <-. rewrite Hf, lookup_insert_eq. by split.
      + rewrite lookup_insert_ne in E by done. destruct (H1 t e0 E) as [E' Hgf].
        rewrite lookup_insert_ne; [done|]. intros Heq. apply Ht. transitivity (g (f t)); [by rewrite Hgf|by rewrite <-Heq].
    - intros t e0 E. destruct (decide (t = i2)) as [->|Ht].
      + rewrite lookup_insert_eq in E. injection E as <-. rewrite Hg, lookup_insert_eq. by split.
      + rewrite lookup_insert_ne in E by done. destruct (H2 t e0 E) as [E' Hfg].
        rewrite lookup_insert_ne; [done|]. intros Heq. apply Ht. transitivity (f (g t)); [by rewrite Hfg|by rewrite <-Heq].
  Qed.

  Lemma rlb_fmap f g M1 M2 (φ : expr → expr) : rlb f g M1 M2 → rlb f g (φ <$> M1) (φ <$> M2).
  Proof.
    intros [H1 H2]. split.
    - intros t e E. rewrite lookup_fmap in E. apply fmap_Some in E as (e0 & E & ->).
      destruct (H1 t e0 E) as [E' Hgf]. rewrite lookup_fmap, E'. by split.
    - intros t e E. rewrite lookup_fmap in E. apply fmap_Some in E as (e0 & E & ->).
      destruct (H2 t e0 E) as [E' Hfg]. rewrite lookup_fmap, E'. by split.
  Qed.

  Lemma rlb_sym f g M1 M2 : rlb f g M1 M2 → rlb g f M2 M1.
  Proof. by intros [H1 H2]. Qed.

  Lemma rlb_finj f g M1 M2 : rlb f g M1 M2 → finj f (λ t, is_Some (M1 !! t)).
  Proof.
    intros [H1 _] a b [ea Ea] [eb Eb] E.
    destruct (H1 a ea Ea) as [_ Ha], (H1 b eb Eb) as [_ Hb]. by rewrite <-Ha, <-Hb, E.
  Qed.

  Lemma rlb_soup f g M1 M2 : rlb f g M1 M2 → soup M1 = soup M2.
  Proof.
    revert M2. induction M1 as [|i e M1 Hi IH] using map_ind; intros M2 [H1 H2].
    - assert (M2 = ∅) as ->; [|done].
      apply map_eq. intros t. rewrite lookup_empty. destruct (M2 !! t) as [e|] eqn:E; [|done].
      destruct (H2 t e E) as [E' _]. by rewrite lookup_empty in E'.
    - destruct (H1 i e ltac:(by rewrite lookup_insert_eq)) as [Ei Hgi].
      rewrite soup_insert by done. rewrite (soup_delete M2 (f i) e Ei).
      rewrite (IH (delete (f i) M2)); [done|]. split.
      + intros t e0 E. assert (t ≠ i) as Ht by (intros ->; congruence).
        destruct (H1 t e0 ltac:(by rewrite lookup_insert_ne)) as [E' Hgf].
        rewrite lookup_delete_ne; [by split|]. intros Heq. apply Ht. transitivity (g (f t)); [by rewrite Hgf|by rewrite <-Heq].
      + intros t e0 E. apply lookup_delete_Some in E as [Ht E].
        destruct (H2 t e0 E) as [E' Hfg]. assert (g t ≠ i) as Hgt by (intros Heq; apply Ht; by rewrite <-Hfg, Heq).
        rewrite lookup_insert_ne in E' by done. by split.
  Qed.

  Lemma rlb_spawn f g M1 M2 j1 j2 : rlb f g M1 M2 → M1 !! j1 = None → M2 !! j2 = None →
    rlb (λ t, if decide (t = j1) then j2 else f t) (λ t, if decide (t = j2) then j1 else g t) M1 M2.
  Proof.
    intros [H1 H2] Hj1 Hj2. split.
    - intros t e E. assert (t ≠ j1) as Ht by (intros ->; congruence).
      destruct (H1 t e E) as [E' Hgf]. rewrite decide_False by done.
      assert (f t ≠ j2) as Hft by (intros Heq; rewrite Heq in E'; congruence).
      rewrite decide_False by done. by split.
    - intros t e E. assert (t ≠ j2) as Ht by (intros ->; congruence).
      destruct (H2 t e E) as [E' Hfg]. rewrite decide_False by done.
      assert (g t ≠ j1) as Hgt by (intros Heq; rewrite Heq in E'; congruence).
      rewrite decide_False by done. by split.
  Qed.
End rlb_facts.

Lemma ev_cost_rl κ f ev : ev_cost κ (ev_rl f ev) = ev_cost κ ev.
Proof. by destruct ev. Qed.

Lemma ev_tau_rl f ev : ev_tau (ev_rl f ev) ↔ ev_tau ev.
Proof. by destruct ev. Qed.

Lemma ev_rl_offer f ev i2 σ : ev_rl f ev = EvOffer i2 σ → ∃ i1, ev = EvOffer i1 σ ∧ f i1 = i2.
Proof. destruct ev; simpl; try discriminate. intros [= <- <-]. eauto. Qed.

Lemma ev_dis_rl f ev : ev_dis (ev_rl f ev) ↔ ev_dis ev.
Proof. by destruct ev as [? [] []| |]. Qed.

Lemma ev_rl_dis f ev i2 o : ev_rl f ev = EvSolo i2 (LDiscard o) PickNone →
  ∃ i1, ev = EvSolo i1 (LDiscard o) PickNone ∧ f i1 = i2.
Proof. destruct ev as [i α k| |]; simpl; try discriminate. destruct k; simpl; try discriminate. intros [= <- -> ]. eauto. Qed.

(** A step of one lifting is a step of the other, relabelled. *)
Lemma istep_rl f g C M1 M2 ev2 q2' :
  rlb f g M1 M2 → istep (C, M2) ev2 q2' →
  ∃ ev1 q1' f' g', istep (C, M1) ev1 q1' ∧ q2'.1 = q1'.1 ∧ rlb f' g' q1'.2 q2'.2 ∧ ev2 = ev_rl f' ev1 ∧
    (∀ t, is_Some (M1 !! t) → f' t = f t) ∧ (∀ t, is_Some (M1 !! t) → is_Some (q1'.2 !! t)) ∧
    (∀ t, t ∈ ev_parts ev1 → is_Some (M1 !! t)) ∧
    (∀ i α j, ev1 = EvSolo i α (PickChild j) → is_Some (q1'.2 !! j)).
Proof.
  intros Hr Hs. pose proof Hr as [H1 H2].
  assert (∀ (M : gmap nat expr) i e t, is_Some (M !! t) → is_Some (<[i := e]> M !! t)) as Hins.
  { intros M i e t [e0 E]. destruct (decide (t = i)) as [->|Ht]; [by rewrite lookup_insert_eq|].
    rewrite lookup_insert_ne by done. by eexists. }
  inversion Hs as [C0 M0 i α e e' Hi Hst Hα|C0 M0 i e c e' Hi Hst HC Hc
    |C0 M0 i j e v e' Hi Hst Hj
    |C0 M0 i j o v e e' f0 f0' Hij Hi Hj He Hf|C0 M0 i j o e e' f0 f0' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f0 f0' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hst HC
    |C0 M0 i e σ e' Hi Hst HC|C0 M0 i e o e' Hi Hst]; subst.
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    eexists _, _, f, g. split_and!; [by eapply p_act_beta|done|simpl; by apply rlb_insert|simpl; by rewrite Hfg
      |done|intros t Ht; simpl; by apply Hins|intros t Ht; simpl in Ht; rewrite elem_of_singleton in Ht; subst; by eexists
      |done].
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    eexists _, _, f, g. split_and!; [eapply p_act_new; [done|done|done|by rewrite (rlb_soup _ _ _ _ Hr)]
      |done|simpl; by apply rlb_insert|simpl; by rewrite Hfg
      |done|intros t Ht; simpl; by apply Hins|intros t Ht; simpl in Ht; rewrite elem_of_singleton in Ht; subst; by eexists
      |done].
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    set (j1 := fresh (dom M1)).
    assert (M1 !! j1 = None) as Hj1 by (apply not_elem_of_dom, is_fresh).
    pose proof (rlb_spawn f g M1 M2 j1 j Hr Hj1 Hj) as Hr'.
    set (f' := λ t, if decide (t = j1) then j else f t). set (g' := λ t, if decide (t = j) then j1 else g t).
    assert (g i ≠ j1) as Hgi by (intros Heq; rewrite Heq in Hi1; congruence).
    assert (i ≠ j) as Hij by (intros ->; congruence).
    assert (f' (g i) = i) as Hf'i by (unfold f'; rewrite decide_False by done; done).
    assert (g' i = g i) as Hg'i by (unfold g'; rewrite decide_False by done; done).
    eexists _, _, f', g'. split_and!.
    + by eapply p_act_spawn.
    + done.
    + simpl. apply rlb_insert; [apply rlb_insert; [done|done|done]| |].
      * unfold f'. by rewrite decide_True.
      * unfold g'. by rewrite decide_True.
    + simpl. rewrite Hf'i. unfold f'. by rewrite decide_True.
    + intros t [e0 Et]. unfold f'. rewrite decide_False; [done|]. intros ->. congruence.
    + intros t Ht. simpl. by apply Hins, Hins.
    + intros t Ht. simpl in Ht. rewrite elem_of_singleton in Ht. subst. by eexists.
    + intros i0 α j0 [= <- <- <-]. simpl. by rewrite lookup_insert_eq.
  - destruct (H2 i e Hi) as [Hi1 Hfg]. destruct (H2 j f0 Hj) as [Hj1 Hfg'].
    assert (g i ≠ g j) as Hgij by (intros Heq; apply Hij; by rewrite <-Hfg, <-Hfg', Heq).
    eexists _, _, f, g. split_and!; [by eapply p_act_msg|done|simpl; apply rlb_insert; [by apply rlb_insert|done|]
      |simpl; by rewrite Hfg, Hfg'|done|intros t Ht; simpl; by apply Hins, Hins| |done].
    + destruct (H1 _ _ Hj1) as [_ ?]. done.
    + intros t Ht. simpl in Ht. apply elem_of_union in Ht as [Ht|Ht]; apply elem_of_singleton in Ht; subst; by eexists.
  - destruct (H2 i e Hi) as [Hi1 Hfg]. destruct (H2 j f0 Hj) as [Hj1 Hfg'].
    assert (g i ≠ g j) as Hgij by (intros Heq; apply Hij; by rewrite <-Hfg, <-Hfg', Heq).
    eexists _, _, f, g. split_and!; [by eapply p_act_close|done|simpl; apply rlb_insert; [by apply rlb_insert|done|]
      |simpl; by rewrite Hfg, Hfg'|done|intros t Ht; simpl; by apply Hins, Hins| |done].
    + destruct (H1 _ _ Hj1) as [_ ?]. done.
    + intros t Ht. simpl in Ht. apply elem_of_union in Ht as [Ht|Ht]; apply elem_of_singleton in Ht; subst; by eexists.
  - destruct (H2 i e Hi) as [Hi1 Hfg]. destruct (H2 j f0 Hj) as [Hj1 Hfg'].
    assert (g i ≠ g j) as Hgij by (intros Heq; apply Hij; by rewrite <-Hfg, <-Hfg', Heq).
    eexists _, _, f, g. split_and!; [by eapply p_act_choice|done|simpl; apply rlb_insert; [by apply rlb_insert|done|]
      |simpl; by rewrite Hfg, Hfg'|done|intros t Ht; simpl; by apply Hins, Hins| |done].
    + destruct (H1 _ _ Hj1) as [_ ?]. done.
    + intros t Ht. simpl in Ht. apply elem_of_union in Ht as [Ht|Ht]; apply elem_of_singleton in Ht; subst; by eexists.
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    eexists _, _, f, g. split_and!; [by eapply p_act_link|done|simpl; apply rlb_fmap; by apply rlb_insert
      |simpl; by rewrite Hfg|done| |intros t Ht; simpl in Ht; rewrite elem_of_singleton in Ht; subst; by eexists|done].
    intros t Ht. simpl. rewrite lookup_fmap. destruct (Hins M1 (g i) e' t Ht) as [x Hx]. rewrite Hx. by eexists.
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    eexists _, _, f, g. split_and!; [by eapply p_act_session|done|simpl; by apply rlb_insert|simpl; by rewrite Hfg
      |done|intros t Ht; simpl; by apply Hins|intros t Ht; simpl in Ht; rewrite elem_of_singleton in Ht; subst; by eexists
      |done].
  - destruct (H2 i e Hi) as [Hi1 Hfg].
    eexists _, _, f, g. split_and!; [by eapply p_act_discard|done|simpl; by apply rlb_insert|simpl; by rewrite Hfg
      |done|intros t Ht; simpl; by apply Hins|intros t Ht; simpl in Ht; rewrite elem_of_singleton in Ht; subst; by eexists
      |done].
Qed.

Section relabel_clauses.
  Context (f g : nat → nat) (C : gset chan) (M1 M2 : gmap nat expr) (Hr : rlb f g M1 M2).

  Local Abbreviation A := (λ t, is_Some (M1 !! t)).

  Lemma waits_rl s o : waits (C, M2) s o → waits (C, M1) (g s) o ∧ f (g s) = s.
  Proof.
    intros (e & σ & e' & E & Hst & Ho). destruct (proj2 Hr s e E) as [E' Hfg]. split; [|done].
    exists e, σ, e'. done.
  Qed.

  Lemma link_at_rl s e : M2 !! s = Some e → link_at (C, M1) (g s) → link_at (C, M2) s.
  Proof.
    intros Es (e0 & os & e' & E & Hst). destruct (proj2 Hr s e Es) as [E' _]. simpl in E.
    rewrite E' in E. injection E as <-. by exists e, os, e'.
  Qed.

  Lemma hok_rl T Ξ : hok T (C, M1) Ξ → hok T (C, M2) (hrelabel f Ξ).
  Proof.
    intros Hh. pose proof (hk_thread Hh) as Hth.
    constructor.
    - exact (hk_tfree Hh).
    - intros o i en (t0 & E & ->)%hrelabel_Some. destruct (Hth o t0 en E) as [e Ee].
      destruct (proj1 Hr t0 e Ee) as [E' _]. by eexists.
    - intros o Ho. rewrite !dom_hrelabel. exact (hk_restr Hh o Ho).
    - intros o i S x fm Ho (t0 & E & _)%hrelabel_Some. exact (hk_shape Hh o _ _ _ _ Ho E).
    - intros o i i' S x S' x' fm fm' Ho (t0 & E & _)%hrelabel_Some (t1 & E' & _)%hrelabel_Some.
      exact (hk_dual Hh o _ _ _ _ _ _ _ _ Ho E E').
    - rewrite hifc_hrelabel. exact (hk_ifc Hh).
    - rewrite hview_hrelabel. exact (hk_cap Hh).
    - rewrite hview_hrelabel. exact (hk_tsum Hh).
    - intros s o Hw Hor. destruct (waits_rl s o Hw) as [Hw' Hfg]. rewrite <-Hfg. apply holds_rl.
      apply (hk_redex Hh _ _ Hw'). rewrite dom_hrelabel in Hor. destruct Hor as [Ho|Hl]; [by left|right].
      intros Hl'. apply Hl. destruct Hw as (e1 & σ & e1' & E1 & _). by apply (link_at_rl _ e1).
    - intros s s' e e' f0 f' σ σ' o Ho Es Hst Hs Es' Hst' Hs'.
      destruct (proj2 Hr s e Es) as [E1 _]. destruct (proj2 Hr s' f0 Es') as [E2 _].
      exact (hk_fit Hh (g s) (g s') e e' f0 f' σ σ' o Ho E1 Hst Hs E2 Hst' Hs').
    - intros o i en (t0 & E & ->)%hrelabel_Some Hid. destruct (hk_busy Hh o t0 en E Hid) as (e & α & e' & Ee & Hst).
      destruct (proj1 Hr t0 e Ee) as [E' _]. by exists e, α, e'.
  Qed.

  Lemma hready_rl W Ξ : hth Ξ A → hready W (C, M1) Ξ → hready W (C, M2) (hrelabel f Ξ).
  Proof.
    intros Hth H s o Hw Hl e en (t0 & E & ->)%hrelabel_Some Hne Hid.
    destruct (waits_rl _ o Hw) as [Hw' Hfg].
    destruct (Hth e t0 en E) as [e0 E0]. destruct (proj1 Hr t0 e0 E0) as [_ Hgf].
    rewrite hpt_hrelabel. refine (H t0 o _ _ e en E Hne Hid); [by rewrite Hgf in Hw'|].
    intros Hl'. apply Hl. destruct Hw as (e1 & σ & e1' & E1 & _). simpl in E1.
    apply (link_at_rl _ e1); [done|]. by rewrite Hgf.
  Qed.
End relabel_clauses.

Section relabel.
  Context (κ : ctable).

  Theorem Pm_relabel cm n : ∀ W Ξ T C M1 M2 f g, rlb f g M1 M2 →
    Pm κ cm n W Ξ T (C, M1) → Pm κ cm n W (hrelabel f Ξ) T (C, M2).
  Proof.
    destruct cm as [N|].
    2:{ intros W Ξ T C M1 M2 f g Hr HP. apply (Pm_none κ n W Ξ _ T (C, M1)); [|by rewrite hifc_hrelabel|done].
        unfold erase. simpl. by rewrite (rlb_soup _ _ _ _ Hr). }
    induction n as [n IH] using oind. intros W Ξ T C M1 M2 f g Hr HP.
    apply Pm_iff. intros Hn0.
    set (Φ := λ W Ξ T (q : config), ∀ M2 f g, rlb f g q.2 M2 →
      MPbody κ (Some N) n (Vm κ (Some N)) (Pm κ (Some N)) (Vm κ (Some N) n) (Pm κ (Some N) n) W
        (hrelabel f Ξ) T (q.1, M2)).
    cut (Φ W Ξ T (C, M1)); [intros HΦ; exact (HΦ M2 f g Hr)|].
    revert W Ξ T HP. generalize (C, M1) as q0. clear C M1 M2 f g Hr. intros q0 W Ξ T HP.
    refine (Pm_ind κ (Some N) n Φ Hn0 _ W Ξ T q0 HP). clear W Ξ T q0 HP.
    intros W Ξ T q H M2 f g Hr. apply MPbody_intro. intros W1 HW1.
    destruct (Pm_body_elim _ _ _ _ _ _ _ _ _ _ _ H HW1) as (Hs & Hrd & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    simpl in Hh. pose proof (hk_thread Hh) as Hth.
    set (A := λ t, is_Some (q.2 !! t)).
    assert (hth Ξ A) as HthA by (intros o t en E; exact (Hth o t en E)).
    assert (erase (q.1, M2) = erase q) as Eq by (unfold erase; simpl; by rewrite (rlb_soup _ _ _ _ Hr)).
    assert (∀ c W' Ξ1' (q1' : config) M2' f' g', rlb f' g' q1'.2 M2' →
      mat_cost_P n c (Pm κ (Some N)) (λ W Ξ T q, Pm κ (Some N) n W Ξ T q ∧ Φ W Ξ T q) W' Ξ1' T q1' →
      mat_cost_P n c (Pm κ (Some N)) (Pm κ (Some N) n) W' (hrelabel f' Ξ1') T (q1'.1, M2')) as Hac.
    { intros c W' Ξ1' q1' M2' f' g' Hr' [B1 B2]. split.
      - intros Hc. apply Pm_iff. intros _. destruct (B1 Hc) as [_ HΦ]. exact (HΦ M2' f' g' Hr').
      - intros Hc j Hj. destruct q1' as [C1' M1']. eapply (IH j (oadd_lt _ _ _ Hc Hj)); [exact Hr'|].
        exact (B2 Hc j Hj). }
    (* the facts about a step of the relabelled configuration *)
    assert (∀ ev2 q2', istep (q.1, M2) ev2 q2' →
      ∃ ev1 q1' f' g', istep q ev1 q1' ∧ q2'.1 = q1'.1 ∧ rlb f' g' q1'.2 q2'.2 ∧ ev2 = ev_rl f' ev1 ∧
        hrelabel f Ξ = hrelabel f' Ξ ∧
        finj f' (λ t, is_Some (q1'.2 !! t)) ∧ hth Ξ (λ t, is_Some (q1'.2 !! t)) ∧
        (∀ t, t ∈ ev_parts ev1 → is_Some (q1'.2 !! t)) ∧
        (∀ i α j, ev1 = EvSolo i α (PickChild j) → is_Some (q1'.2 !! j))) as Hstep.
    { intros ev2 q2' Hst. destruct q as [C0 M0]. simpl in *.
      destruct (istep_rl f g C0 M0 M2 ev2 q2' Hr Hst)
        as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & -> & Hff & Hdom & Hparts & Hchild).
      exists ev1, q1', f', g'. split_and!; [done|done|done|done| | | | |done].
      - apply (hrelabel_ext _ _ Ξ A); [done|]. intros t Ht. by rewrite Hff.
      - exact (rlb_finj _ _ _ _ Hr').
      - apply (hth_mono _ A); [done|]. intros t Ht. by apply Hdom.
      - intros t Ht. by apply Hdom, Hparts. }
    unfold MPclauses, MPsteps. split_and!.
    - rewrite Eq. intros Hirr. destruct (Hs Hirr) as (v & E & Hq & Hv & HE). exists v, E.
      split_and!; [done| |done]. by rewrite hifc_hrelabel.
    - rewrite Eq, hifc_hrelabel. intros Hirr. destruct (Hrd Hirr) as [R1 R2]. split; [done|].
      simpl in R2 |- *. destruct q as [C0 M0]. by apply (hready_rl f g C0 M0 M2 Hr).
    - simpl. destruct q as [C0 M0]. by apply (hok_rl f g C0 M0 M2 Hr).
    - intros ev2 q2' Hst Hτ Hnd Hd.
      destruct (Hstep ev2 q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & -> & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      apply ev_tau_rl in Hτ. rewrite ev_dis_rl in Hnd. rewrite hifc_hrelabel in Hd.
      destruct (H1 ev1 q1' Hst1 Hτ Hnd Hd) as (W' & Ξ1' & HW' & Ht & A').
      exists W', (hrelabel f' Ξ1'). split_and!; [done| |].
      + simpl in Ht |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t))).
      + rewrite ev_cost_rl. by eapply Hac.
    - intros i2 o w q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H2 i1 o w q1' Hst1)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ1' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      assert (is_Some (q1'.2 !! i1)) as Hi1 by (apply Hp; simpl; set_solver).
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, (hrelabel f' Ξ1').
      rewrite !hifc_hrelabel. split_and!; [done..| | |by eapply (Hac _ _ _ (sscope (q.1, q1'.2) Θe))].
      + simpl in A9 |- *. destruct A9 as (B1 & B2 & B3 & B4 & B5 & B6). rewrite Ef. split_and!.
        * by apply (hsend_out_rl f' (λ t, is_Some (q1'.2 !! t))).
        * by apply (hsnd_rl f' (λ t, is_Some (q1'.2 !! t))).
        * done.
        * rewrite hview_hrelabel, dom_hrelabel. exact B4.
        * rewrite dom_hrelabel. exact B5.
        * rewrite dom_hrelabel. exact B6.
      + done.
    - intros i2 o w q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H3 i1 o w q1' Hst1) as (S0 & x & fm & m & U & S & A1 & A2 & AX & A3).
      assert (is_Some (q1'.2 !! i1)) as Hi1 by (apply Hp; simpl; set_solver).
      exists S0, x, fm, m, U, S. rewrite !hifc_hrelabel. split_and!; [done|done| |].
      { simpl in AX |- *. destruct AX as [Ξ1 HΞ1]. rewrite Ef. exists (hrelabel f' Ξ1).
        by apply (hlow_rl f' (λ t, is_Some (q1'.2 !! t))). }
      intros j Ψin Ξ2' K Hj Hd [-> Hok] Heq Hcnt Hw. simpl in Hcnt.
      destruct Hcnt as (Hwf & Hcap & Hmr & Hrv). rewrite hview_hrelabel in Hmr.
      set (B := λ t, is_Some (M2' !! t)).
      assert (hth (hrelabel f' Ξ) B) as HthB.
      { apply (hth_hrelabel _ _ _ _ Hth'). intros t [e Et]. destruct (proj1 Hr' t e Et) as [E' _]. by eexists. }
      assert (B (f' i1)) as Hi2.
      { destruct Hi1 as [e Ei]. destruct (proj1 Hr' i1 e Ei) as [E' _]. by eexists. }
      rewrite Ef in Hrv.
      pose proof (hrecv_hth _ _ _ _ _ _ B Hrv HthB Hi2) as HthB2.
      assert (hrelabel f' (hrelabel g' Ξ2') = Ξ2') as Einv.
      { apply (hrelabel_inv _ _ _ B); [done|]. intros t [e Et]. by destruct (proj2 Hr' t e Et). }
      assert (g' (f' i1) = i1) as Hgi1 by (destruct Hi1 as [e Ei]; by destruct (proj1 Hr' i1 e Ei)).
      assert (hrelabel g' (hrelabel f' Ξ) = Ξ) as EΞ.
      { apply (hrelabel_inv _ _ _ (λ t, is_Some (q1'.2 !! t))); [done|].
        intros t [e Et]. by destruct (proj1 Hr' t e Et). }
      pose proof (hrecv_rl g' B _ (f' i1) o Ψin _ _ (rlb_finj _ _ _ _ (rlb_sym _ _ _ _ Hr')) HthB Hi2 Hrv) as Hrv1.
      rewrite Hgi1, EΞ in Hrv1.
      rewrite <-Einv. destruct q1' as [C1' M1']. simpl in *.
      eapply (IH j (c_take_lt κ n j Hj)); [exact Hr'|].
      apply (A3 _ Ψin); [done|done|(split; done)| |done|done].
      by rewrite hifc_hrelabel.
    - intros i2 o q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H4 i1 o q1' Hst1) as (S0 & x & fm & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SClose o))).
    - intros i2 o b q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H5 i1 o b q1' Hst1) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SSel o b))).
    - intros i2 o b q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H6 i1 o b q1' Hst1) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SBra o b))).
    - intros i2 os q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H7 i1 os q1' Hst1) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ1' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A7 |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SLink os))).
    - intros i2 o q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_dis f' ev1 i2 o (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H8 i1 o q1' Hst1) as (A1 & Ξ1' & A2 & A3 & A4).
      split.
      { intros S0 x fm Hx. rewrite hifc_hrelabel in Hx. exact (A1 S0 x fm Hx). }
      exists (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done| |by eapply Hac].
      simpl in A3 |- *. rewrite Ef. by apply (hnext_rl q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvSolo i1 (LDiscard o) PickNone)).
  Qed.
End relabel.

(** ** Maps of held ends: restyling and key renaming *)

(** Ξ with the protocols of Ξs where Ξs has an entry. *)
Definition hrestyle (Ξs Ξ : held) : held :=
  map_imap (λ o he, Some (match Ξs !! o with
                          | Some hs => (he.1, ((hs.2.1.1, he.2.1.2), he.2.2))
                          | None => he end)) Ξ.

(** An update that keeps the protocol and point of every end. *)
Definition hkeep (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧ ∀ o he he', Ξ !! o = Some he → Ξ' !! o = Some he' → he'.2.1 = he.2.1.

Lemma hkmapr_lookup_inv {Y : Type} (g : cend → cend) (m : gmap cend Y) o' v :
  kmapr g m !! o' = Some v → ∃ o, o' = g o ∧ m !! o = Some v.
Proof.
  intros H. apply elem_of_list_to_map_2 in H.
  apply list_elem_of_fmap in H as ([o v'] & Heq & Hin). simpl in Heq. simplify_eq.
  apply elem_of_map_to_list in Hin. eauto.
Qed.

Lemma hkmapr_lookup {Y : Type} (g : cend → cend) (m : gmap cend Y) o v :
  kinj g m → m !! o = Some v → kmapr g m !! g o = Some v.
Proof.
  intros Hk Ho. apply elem_of_list_to_map_1.
  - assert (((λ p : cend * Y, (g p.1, p.2)) <$> map_to_list m).*1 =
            g <$> (map_to_list m).*1) as ->.
    { rewrite <-!list_fmap_compose. by apply list_fmap_ext. }
    apply NoDup_fmap_2_strong; [|apply NoDup_fst_map_to_list].
    intros o1 o2 (p1 & -> & Hp1)%list_elem_of_fmap (p2 & -> & Hp2)%list_elem_of_fmap Heq.
    destruct p1 as [o1 v1], p2 as [o2 v2]. apply elem_of_map_to_list in Hp1, Hp2.
    exact (Hk o1 o2 v1 v2 Hp1 Hp2 Heq).
  - apply list_elem_of_fmap. exists (o, v). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma hkinj_csub {Y : Type} o1 o2 (m : gmap cend Y) : o1 ∉ dom m → o2 ∉ dom m → kinj (csub o1 o2) m.
Proof.
  intros H1 H2 a b va vb Ea Eb. apply elem_of_dom_2 in Ea, Eb. unfold csub.
  repeat case_decide; intros Heq; subst; set_solver.
Qed.

