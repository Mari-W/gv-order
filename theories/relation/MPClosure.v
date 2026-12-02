(** * Closure of P at every mode (P_LF stage 1)

    The lemmas of relation/Closure.v for P[κ,cm]: monotone in the world
    ([Pm_mono]) and downward closed in the index ([Pm_down]). Q-Send
    names the payload environment Ψout, which holds exactly the ends of
    the payload ([mq_send_exact]). At mode None the lemmas are those of
    [Prel] through [Pm_none_rel]. *)

From GV Require Export relation.MClosure.

Section mpclosure.
  Context (κ : ctable) (cm : option fuel).

  Lemma Pm_mono n W W' Ψ T p : W ⊑ W' → Pm κ cm n W Ψ T p → Pm κ cm n W' Ψ T p.
  Proof.
    intros HW. rewrite !Pm_iff.
    intros H H0 W1 HW1. apply H; [done|]. by eapply wext_trans.
  Qed.

  Lemma Pm_down m : ∀ n W Ξ T q, ole m n → Pm κ cm n W Ξ T q → Pm κ cm m W Ξ T q.
  Proof.
    induction m as [m IHm] using oind. intros n W Ξ T q Hmn HP.
    apply Pm_iff. intros Hm0. assert (olt ozero n) as Hn0 by exact (olt_trans_le _ _ _ Hm0 Hmn).
    revert W Ξ T q HP.
    refine (Pm_ind κ cm n (λ W Ξ T q, MPbody κ cm m (Vm κ cm) (Pm κ cm) (Vm κ cm m) (Pm κ cm m) W Ξ T q)
      Hn0 _).
    intros W Ξ T q H. intros W1 HW1.
    destruct (H W1 HW1) as (Hs & Hr & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7).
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
    - intros ev q' Hst Hτ Hd. destruct (H1 ev q' Hst Hτ Hd) as (Wn & Ξn & HWn & Hc & Hqn).
      exists Wn, Ξn. split_and!; [done|done|]. apply Hac. exact Hqn.
    - intros i o w q' Hst.
      destruct (H2 i o w q' Hst)
        as (S0 & x & fm & m' & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      exists S0, x, fm, m', U, S, Ψv, Ψr, Θe, Σe, Ψout, Ξ'. split_and!; [done..| |by apply Hac].
      eapply mat_cost_V_down; [exact Hmn|exact A10].
    - intros i o w q' Hst. destruct (H3 i o w q' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & AX & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done|done|].
      intros j Ψin Ξ' Hj Hd Hok Heq Hwf Hw. apply A3; [exact (ole_trans _ _ _ Hj Hmn)|done..].
    - intros i o q' Hst. destruct (H4 i o q' Hst) as (S0 & x & fm & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hst. destruct (H5 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hst. destruct (H6 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i os q' Hst.
      destruct (H7 i os q' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, Ξ'. split_and!; [done..|by apply Hac].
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
    intros Hp. revert Ψ v. induction Hp as [|m k C ub c U|U V HU IHU HV IHV|U V HU IHU HV IHV];
      intros Ψ v.
    - by intros [-> _]%Vm_unit_iff.
    - by intros [-> _]%Vm_box_iff.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & _ & -> & H1 & H2)%Vm_prod_iff.
      rewrite (IHU _ _ H1), (IHV _ _ H2). by rewrite (left_id_L ∅ (∪)).
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff; eauto.
  Qed.

  Lemma mat_cost_V_exact n c W Ψ T v :
    olt ozero n → mat_cost_V n c (Vm κ cm) (Vm κ cm n) W Ψ T v → dom Ψ = fends v.
  Proof.
    intros Hn [H1 H2]. destruct (decide (c = 0)) as [->|Hc].
    - by eapply Vm_exact, H1.
    - eapply Vm_exact. apply (H2 Hc ozero Hn). by right.
  Qed.
End mpclosure.




(** The two ends of a channel, in either order. *)
Lemma mpair_sym N en en' : mpair N en en' → mpair N en' en.
Proof.
  intros [H1 H2]. split; [by apply tsum_ok_comm|].
  apply ssub_dual in H2. by rewrite dual_involutive in H2.
Qed.

(** A pair stays a pair when one end falls to lower tickets and moves up
    in ⊑. *)
Lemma mpair_mono N en en1 en' : fle en1.2.2 en.2.2 → ssub en.1.1 en1.1.1 → mpair N en en' → mpair N en1 en'.
Proof.
  intros Ht Hs [H1 H2]. split; [by eapply tsum_ok_mono; [exact Ht|apply fle_refl|]|].
  eapply ssub_trans; [apply ssub_dual; exact Hs|exact H2].
Qed.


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

  Lemma hmove_rl f A i j M Ξ Ξ' : finj f A → hth Ξ A → A i → (∀ e, e ∈ M → holds Ξ i e) →
    hmove i j M Ξ Ξ' → hmove (f i) (f j) M (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi HM (Hd & Hk & Hmv). split_and!.
    - by rewrite !dom_hrelabel.
    - intros o [t en] (t0 & E & ->)%hrelabel_Some Ho. apply hrelabel_Some. exists t0.
      split; [|done]. exact (Hk o (t0, en) E Ho).
    - intros o en Ho (t0 & E & Ht)%hrelabel_Some.
      assert (t0 = i) as -> by (apply Hinj; [exact (Hth o t0 en E)|done|by symmetry]).
      destruct (Hmv o en Ho E) as (a' & E' & Ha). exists a'. split; [|done]. apply hrelabel_Some. by exists j.
  Qed.

  Lemma hmove_hth i j M Ξ Ξ' A : hmove i j M Ξ Ξ' → hth Ξ A → A j → (∀ e, e ∈ M → holds Ξ i e) → hth Ξ' A.
  Proof.
    intros (Hd & Hk & Hmv) Hth Hj HM o t en E.
    assert (o ∈ dom Ξ) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    apply elem_of_dom in Ho as [[t0 en0] E0].
    destruct (decide (o ∈ M)) as [HoM|HoM].
    - destruct (HM o HoM) as [en1 E1]. destruct (Hmv o en1 HoM E1) as (a' & E' & _).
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

  Lemma hlinkok_rl N f i o1 o2 Ξ : hlinkok N i o1 o2 Ξ → hlinkok N (f i) o1 o2 (hrelabel f Ξ).
  Proof.
    intros (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & H). exists S1, S2, x, a1, m1, a2, m2.
    split_and!; [apply hrelabel_Some; eauto|apply hrelabel_Some; eauto|apply H..].
  Qed.

  Lemma hlinkok_tau_rl N f i o1 o2 Ξ : hlinkok_tau N i o1 o2 Ξ → hlinkok_tau N (f i) o1 o2 (hrelabel f Ξ).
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

  Lemma hrelink_rl f C o1 o2 S' Ξ : hrelink C o1 o2 S' Ξ → hrelink C o1 o2 S' (hrelabel f Ξ).
  Proof.
    intros [H1 H2]. split.
    - intros [t en] (t0 & E & ->)%hrelabel_Some. exact (H1 (t0, en) E).
    - intros Hc [t en] (t0 & E & ->)%hrelabel_Some. exact (H2 Hc (t0, en) E).
  Qed.

  Lemma hreq_rl f C Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hreq C (hrelabel f Ξ1) (hrelabel f Ξ2).
  Proof.
    intros [Hd H]. split; [by rewrite !dom_hrelabel|].
    intros o [t1 en1] [t2 en2] (u1 & E1 & ->)%hrelabel_Some (u2 & E2 & ->)%hrelabel_Some.
    destruct (H o _ _ E1 E2) as (Ht & Hp & Hc & H3 & H4). simpl in *. subst u2.
    unfold hreq_at. simpl. split_and!; done.
  Qed.

  Lemma hreq_hth C Ξ1 Ξ2 A : hreq C Ξ1 Ξ2 → hth Ξ1 A → hth Ξ2 A.
  Proof.
    intros [Hd H] Hth o t en E.
    assert (o ∈ dom Ξ1) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    apply elem_of_dom in Ho as [[t0 en0] E0]. destruct (H o _ _ E0 E) as (Ht & _). simpl in Ht. subst t0.
    exact (Hth o t en0 E0).
  Qed.

  (** The update of an event, relabelled. The actors are in A, the
      holders of Ξ too, and f is injective on A. *)
  Lemma hnext_rl N C f A ev Ξ Ξ' : finj f A → hth Ξ A →
    (∀ t, t ∈ ev_parts ev → A t) → (∀ i α j, ev = EvSolo i α (PickChild j) → A j) →
    hnext N C ev Ξ Ξ' → hnext N C (ev_rl f ev) (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hparts Hchild. destruct ev as [i α k|i j σ|i σ]; simpl in *.
    - assert (A i) as Hi by (apply Hparts; set_solver).
      destruct α as [| |c|v|σ]; [| | | |destruct σ]; destruct k as [|j|o1 o2]; simpl; try (intros ->; done).
      + by apply (hlow_rl f A).
      + by apply (hlow_rl f A).
      + by apply (hlow_rl f A).
      + intros (S & S' & π & m1 & m2 & Ht & Hi' & ->). exists S, S', π, m1, m2. split_and!; [done|done|].
        by rewrite !hrelabel_insert.
      + intros (S & S' & π & m1 & m2 & Ht & Hi' & ->). exists S, S', π, m1, m2. split_and!; [done|done|].
        by rewrite !hrelabel_insert.
      + intros (S & S' & π & m1 & m2 & Ht & Hi' & ->). exists S, S', π, m1, m2. split_and!; [done|done|].
        by rewrite !hrelabel_insert.
      + intros (M & HM & ->). exists M. split; [intros e He; by apply holds_rl, HM|]. apply hrelabel_hown.
      +
        intros [Hl (S' & Hrl & ->)]. split; [by apply hlinkok_tau_rl|]. exists S'. split; [by apply hrelink_rl|].
        by rewrite hrelabel_kmapr, hrelabel_delete, hrelabel_delete, hrelabel_hsty1.
    - assert (A i) as Hi by (apply Hparts; set_solver). assert (A j) as Hj by (apply Hparts; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (S0 & x & a & m & S0' & x' & a' & m' & S & S' & Ξa & Ξb & Ξc & Ξd &
          E1 & E2 & HS & Hw & Ha & Hb & Hc & Hq & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha. pose proof (hlow_hth _ _ _ _ _ Hb Htha) as Hthb.
        assert (∀ e, e ∈ fends w → holds Ξb i e) as Hwb.
        { intros e He. apply (hlow_holds _ _ _ _ _ _ Hb), (hlow_holds _ _ _ _ _ _ Ha), Hw, He. }
        exists S0, x, a, m, S0', x', a', m', S, S',
          (hrelabel f Ξa), (hrelabel f Ξb), (hrelabel f Ξc), (hrelabel f Ξd). split_and!.
        * apply hrelabel_Some. eauto.
        * apply hrelabel_Some. eauto.
        * done.
        * intros e He. by apply holds_rl, Hw.
        * by apply (hlow_rl f A).
        * by apply (hlow_rl f A).
        * by apply (hmove_rl f A).
        * by apply hreq_rl.
        * by rewrite !hrelabel_insert.
      + intros (Ξa & Ξb & H1 & H2 & Ha & Hb & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha.
        exists (hrelabel f Ξa), (hrelabel f Ξb). split_and!; [by apply holds_rl|by apply holds_rl
          |by apply (hlow_rl f A)|by apply (hlow_rl f A)|by rewrite !hrelabel_delete].
      + intros (S0 & x & a & m & S0' & x' & a' & m' & S & S' & Ξa & Ξb & E1 & E2 & HS & Ha & Hb & ->).
        pose proof (hlow_hth _ _ _ _ _ Ha Hth) as Htha.
        exists S0, x, a, m, S0', x', a', m', S, S', (hrelabel f Ξa), (hrelabel f Ξb). split_and!.
        * apply hrelabel_Some. eauto.
        * apply hrelabel_Some. eauto.
        * done.
        * by apply (hlow_rl f A).
        * by apply (hlow_rl f A).
        * by rewrite !hrelabel_insert.
    - assert (A i) as Hi by (apply Hparts; set_solver).
      destruct σ as [o w|o w|o|o b|o b|os]; simpl; try done.
      + intros (S0 & x & a & m & ξ & U & S & Ξ1 & Ξ2 & E1 & U1 & Hw & H1 & Hq & ->).
        exists S0, x, a, m, ξ, U, S, (hrelabel f Ξ1), (hrelabel f Ξ2). split_and!.
        * apply hrelabel_Some. eauto.
        * done.
        * intros e He. by apply holds_rl, Hw.
        * by apply (hlow_rl f A).
        * by apply hreq_rl.
        * by rewrite hrelabel_insert, hrelabel_filter.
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

  Lemma hrecv_rl f A i o Ψin Ξ Ξ' : finj f A → hth Ξ A → A i →
    hrecv i o Ψin Ξ Ξ' → hrecv (f i) o Ψin (hrelabel f Ξ) (hrelabel f Ξ').
  Proof.
    intros Hinj Hth Hi (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & U1 & H1 & EΞ1 & ->).
    exists S0, x, a, m, ξ, U, S, (hrelabel f Ξ1). split_and!; [apply hrelabel_Some; eauto|done
      |by apply (hlow_rl f A)|by rewrite EΞ1, (hlmax_rl f A)|].
    by rewrite hrelabel_union, hrelabel_insert, hrelabel_arrive.
  Qed.

  Lemma hrecv_hth i o Ψin Ξ Ξ' A : hrecv i o Ψin Ξ Ξ' → hth Ξ A → A i → hth Ξ' A.
  Proof.
    intros (S0 & x & a & m & ξ & U & S & Ξ1 & E1 & U1 & H1 & _ & ->) Hth Hi.
    apply hth_union; [apply hth_insert; [by eapply hlow_hth|done]|by apply hth_arrive].
  Qed.

  Lemma hsend_out_rl f A C i w Ξ Ψout : finj f A → hth Ξ A → A i →
    hsend_out C i w Ξ Ψout → hsend_out C (f i) w (hrelabel f Ξ) Ψout.
  Proof.
    intros Hinj Hth Hi [Hd H]. split; [done|]. intros e en (t0 & E & Ht)%hrelabel_Some He.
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
    |C0 M0 i j o v e e' f0 f0' Hij Hi Hj He Hf|C0 M0 i j o e e' f0 f0' Hij Hi Hj He Hf HC
    |C0 M0 i j o b e e' f0 f0' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hst HC
    |C0 M0 i e σ e' Hi Hst HC]; subst.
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

  Lemma hok_rl N T Ξ : hok N T (C, M1) Ξ → hok N T (C, M2) (hrelabel f Ξ).
  Proof.
    intros Hh. pose proof (hk_thread Hh) as Hth.
    constructor.
    - exact (hk_tfree Hh).
    - intros o i en (t0 & E & ->)%hrelabel_Some. destruct (Hth o t0 en E) as [e Ee].
      destruct (proj1 Hr t0 e Ee) as [E' _]. by eexists.
    - intros o Ho. rewrite !dom_hrelabel. exact (hk_restr Hh o Ho).
    - intros o i i' S x S' x' fm fm' Ho (t0 & E & _)%hrelabel_Some (t1 & E' & _)%hrelabel_Some.
      exact (hk_dual Hh o _ _ _ _ _ _ _ _ Ho E E').
    - rewrite hifc_hrelabel. exact (hk_ifc Hh).
    - rewrite hview_hrelabel. exact (hk_cap Hh).
    - rewrite hview_hrelabel. exact (hk_tsum Hh).
    - intros s o Hw. destruct (waits_rl s o Hw) as [Hw' Hfg]. rewrite <-Hfg. apply holds_rl.
      exact (hk_redex Hh _ _ Hw').
    - intros s o e σ e' en Es Hst Ho Hl. rewrite hview_hrelabel. destruct (proj2 Hr s e Es) as [E' _].
      exact (hk_wait Hh (g s) o e σ e' en E' Hst Ho Hl).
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
    intros W Ξ T q H M2 f g Hr W1 HW1.
    destruct (H W1 HW1) as (Hs & Hrd & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7).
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
    - intros ev2 q2' Hst Hτ Hd.
      destruct (Hstep ev2 q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & -> & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      apply ev_tau_rl in Hτ. rewrite hifc_hrelabel in Hd.
      destruct (H1 ev1 q1' Hst1 Hτ Hd) as (W' & Ξ1' & HW' & Ht & A').
      exists W', (hrelabel f' Ξ1'). split_and!; [done| |].
      + simpl in Ht |- *. rewrite Ef. by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t))).
      + rewrite ev_cost_rl. by eapply Hac.
    - intros i2 o w q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H2 i1 o w q1' Hst1)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ1' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      assert (is_Some (q1'.2 !! i1)) as Hi1 by (apply Hp; simpl; set_solver).
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, (hrelabel f' Ξ1').
      rewrite !hifc_hrelabel. split_and!; [done..| | |by eapply Hac].
      + simpl in A9 |- *. destruct A9 as (B1 & B2 & B3). rewrite Ef. split_and!.
        * by apply (hsend_out_rl f' (λ t, is_Some (q1'.2 !! t))).
        * by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SSend o w))).
        * done.
      + done.
    - intros i2 o w q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H3 i1 o w q1' Hst1) as (S0 & x & fm & m & U & S & A1 & A2 & AX & A3).
      assert (is_Some (q1'.2 !! i1)) as Hi1 by (apply Hp; simpl; set_solver).
      exists S0, x, fm, m, U, S. rewrite !hifc_hrelabel. split_and!; [done|done| |].
      { simpl in AX |- *. destruct AX as [Ξ1 HΞ1]. rewrite Ef. exists (hrelabel f' Ξ1).
        by apply (hlow_rl f' (λ t, is_Some (q1'.2 !! t))). }
      intros j Ψin Ξ2' Hj Hd Hok Heq Hcnt Hw. simpl in Hcnt.
      destruct Hcnt as (Hwf & Hcap & Hmr & Hrv). rewrite hview_hrelabel in Hmr.
      set (B := λ t, is_Some (M2' !! t)).
      assert (hth (hrelabel f' Ξ) B) as HthB.
      { apply (hth_hrelabel _ _ _ _ Hth'). intros t [e Et]. destruct (proj1 Hr' t e Et) as [E' _]. by eexists. }
      assert (B (f' i1)) as Hi2.
      { destruct Hi1 as [e Ei]. destruct (proj1 Hr' i1 e Ei) as [E' _]. by eexists. }
      rewrite Ef in Hrv.
      pose proof (hrecv_hth _ _ _ _ _ B Hrv HthB Hi2) as HthB2.
      assert (hrelabel f' (hrelabel g' Ξ2') = Ξ2') as Einv.
      { apply (hrelabel_inv _ _ _ B); [done|]. intros t [e Et]. by destruct (proj2 Hr' t e Et). }
      assert (g' (f' i1) = i1) as Hgi1 by (destruct Hi1 as [e Ei]; by destruct (proj1 Hr' i1 e Ei)).
      assert (hrelabel g' (hrelabel f' Ξ) = Ξ) as EΞ.
      { apply (hrelabel_inv _ _ _ (λ t, is_Some (q1'.2 !! t))); [done|].
        intros t [e Et]. by destruct (proj1 Hr' t e Et). }
      pose proof (hrecv_rl g' B (f' i1) o Ψin _ _ (rlb_finj _ _ _ _ (rlb_sym _ _ _ _ Hr')) HthB Hi2 Hrv) as Hrv1.
      rewrite Hgi1, EΞ in Hrv1.
      rewrite <-Einv. destruct q1' as [C1' M1']. simpl in *.
      eapply (IH j (c_take_lt κ n j Hj)); [exact Hr'|].
      apply A3; [done|done|done| |done|done].
      by rewrite hifc_hrelabel.
    - intros i2 o q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H4 i1 o q1' Hst1) as (S0 & x & fm & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SClose o))).
    - intros i2 o b q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H5 i1 o b q1' Hst1) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SSel o b))).
    - intros i2 o b q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H6 i1 o b q1' Hst1) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A4 |- *. rewrite Ef. by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SBra o b))).
    - intros i2 os q2' Hst.
      destruct (Hstep _ q2' Hst) as (ev1 & q1' & f' & g' & Hst1 & Hq1 & Hr' & Hev & Ef & Hinj & Hth' & Hp & Hc). destruct q2' as [C2' M2']; simpl in Hq1, Hr'; subst C2'.
      destruct (ev_rl_offer f' ev1 i2 _ (eq_sym Hev)) as (i1 & -> & <-).
      destruct (H7 i1 os q1' Hst1) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ1' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, (hrelabel f' Ξ1'). rewrite !hifc_hrelabel. split_and!; [done..| |by eapply Hac].
      simpl in A7 |- *. rewrite Ef. by apply (hnext_rl N q.1 f' (λ t, is_Some (q1'.2 !! t)) (EvOffer i1 (SLink os))).
  Qed.
End relabel.

(** ** P reads a restricted protocol only through its liveness

    [hreq C Ξ1 Ξ2]: Ξ2 is Ξ1 with other protocols on the ends of the
    restricted channels C, each end keeping its holder, point, credit,
    tickets and liveness. P is invariant under it ([Pm_reproto]). *)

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

Section reproto_facts.
  Implicit Types (Ξ : held) (C : gset chan).

  Lemma hreq_at_refl C o he : hreq_at C o he he.
  Proof. unfold hreq_at. split_and!; done. Qed.

  Lemma hreq_refl C Ξ : hreq C Ξ Ξ.
  Proof. split; [done|]. intros o he he' E E'. rewrite E in E'. injection E' as <-. apply hreq_at_refl. Qed.

  Lemma hreq_sym C Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hreq C Ξ2 Ξ1.
  Proof.
    intros [Hd H]. split; [done|]. intros o he he' E E'.
    destruct (H o he' he E' E) as (A1 & A2 & A3 & A4 & A5). unfold hreq_at. split_and!; [done|done|done| |].
    - intros Hc. symmetry. by apply A4.
    - intros Hc. symmetry. by apply A5.
  Qed.

  Lemma hreq_trans C Ξ1 Ξ2 Ξ3 : hreq C Ξ1 Ξ2 → hreq C Ξ2 Ξ3 → hreq C Ξ1 Ξ3.
  Proof.
    intros [Hd1 H1] [Hd2 H2]. split; [by rewrite Hd2|]. intros o he1 he3 E1 E3.
    assert (o ∈ dom Ξ2) as Ho by (rewrite Hd1; by apply elem_of_dom_2 in E1).
    apply elem_of_dom in Ho as [he2 E2].
    destruct (H1 o _ _ E1 E2) as (A1 & A2 & A3 & A4 & A5). destruct (H2 o _ _ E2 E3) as (B1 & B2 & B3 & B4 & B5).
    unfold hreq_at. split_and!; [congruence|congruence|congruence| |].
    - intros Hc. rewrite (A4 Hc). by apply B4.
    - intros Hc. rewrite (A5 Hc). by apply B5.
  Qed.

  Lemma hreq_dom C Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → dom Ξ1 = dom Ξ2.
  Proof. by intros [Hd _]. Qed.

  Lemma hreq_None C Ξ1 Ξ2 o : hreq C Ξ1 Ξ2 → Ξ1 !! o = None → Ξ2 !! o = None.
  Proof. intros [Hd _] E. apply not_elem_of_dom. rewrite Hd. by apply not_elem_of_dom. Qed.

  Lemma hreq_lookup C Ξ1 Ξ2 o he1 : hreq C Ξ1 Ξ2 → Ξ1 !! o = Some he1 →
    ∃ S, Ξ2 !! o = Some (he1.1, ((S, he1.2.1.2), he1.2.2)) ∧ (idle he1.2.1.1 ↔ idle S) ∧
      (ech o ∉ C → S = he1.2.1.1).
  Proof.
    intros [Hd H] E1. assert (o ∈ dom Ξ2) as Ho by (rewrite Hd; by apply elem_of_dom_2 in E1).
    apply elem_of_dom in Ho as [[t [[S y] fm]] E2]. destruct (H o _ _ E1 E2) as (A1 & A2 & A3 & A4 & A5).
    destruct he1 as [t1 [[S1 y1] fm1]]; simpl in *. subst. exists S. split_and!; [done| |].
    - destruct (decide (ech o ∈ C)) as [Hc|Hc]; [by apply A4|by rewrite (A5 Hc)].
    - intros Hc. by rewrite (A5 Hc).
  Qed.

  Lemma hreq_lookup_r C Ξ1 Ξ2 o he2 : hreq C Ξ1 Ξ2 → Ξ2 !! o = Some he2 →
    ∃ S, Ξ1 !! o = Some (he2.1, ((S, he2.2.1.2), he2.2.2)) ∧ (idle he2.2.1.1 ↔ idle S) ∧
      (ech o ∉ C → S = he2.2.1.1).
  Proof. intros Hq. by apply hreq_lookup, hreq_sym. Qed.

  Lemma hifc_hreq C Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hifc C Ξ1 = hifc C Ξ2.
  Proof.
    intros Hq. apply map_eq. intros o. unfold hifc, hview. rewrite !map_lookup_filter, !lookup_fmap.
    destruct (Ξ1 !! o) as [he1|] eqn:E1.
    - destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2 & _ & HS). rewrite E2. simpl.
      destruct (decide (ech o ∈ C)) as [Hc|Hc].
      + by rewrite !option_guard_False by (simpl; tauto).
      + rewrite (HS Hc). by destruct he1 as [t [[S1 y] fm]].
    - by rewrite (hreq_None C Ξ1 Ξ2 o Hq E1).
  Qed.

  Lemma hview_hreq_ifc C Ξ1 Ξ2 o : hreq C Ξ1 Ξ2 → ech o ∉ C → hview Ξ1 !! o = hview Ξ2 !! o.
  Proof.
    intros Hq Hc. unfold hview. rewrite !lookup_fmap. destruct (Ξ1 !! o) as [he1|] eqn:E1.
    - destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2 & _ & HS). rewrite E2, (HS Hc).
      by destruct he1 as [t [[S1 y] fm]].
    - by rewrite (hreq_None C Ξ1 Ξ2 o Hq E1).
  Qed.

  Lemma hview_hreq C Ξ1 Ξ2 o en2 : hreq C Ξ1 Ξ2 → hview Ξ2 !! o = Some en2 →
    ∃ S, hview Ξ1 !! o = Some ((S, en2.1.2), en2.2) ∧ (idle en2.1.1 ↔ idle S).
  Proof.
    intros Hq E. unfold hview in E. rewrite lookup_fmap in E. apply fmap_Some in E as (he2 & E & ->).
    destruct (hreq_lookup_r C Ξ1 Ξ2 o he2 Hq E) as (S & E1 & HI & _). exists S. unfold hview.
    rewrite lookup_fmap, E1. by split.
  Qed.

  Lemma hpt_hreq C Ξ1 Ξ2 o : hreq C Ξ1 Ξ2 → hpt Ξ1 o = hpt Ξ2 o.
  Proof.
    intros Hq. unfold hpt. destruct (Ξ1 !! o) as [he1|] eqn:E1.
    - destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2 & _). by rewrite E2.
    - by rewrite (hreq_None C Ξ1 Ξ2 o Hq E1).
  Qed.

  Lemma holds_hreq C Ξ1 Ξ2 i o : hreq C Ξ1 Ξ2 → holds Ξ1 i o → holds Ξ2 i o.
  Proof. intros Hq [en E]. destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E) as (S & E2 & _). by eexists. Qed.

  Lemma hreq_weaken C C' Ξ1 Ξ2 : (∀ k, k ∈ dom Ξ1 → ech k ∈ C → ech k ∈ C') →
    hreq C Ξ1 Ξ2 → hreq C' Ξ1 Ξ2.
  Proof.
    intros HC [Hd H]. split; [done|]. intros o he he' E E'.
    destruct (H o he he' E E') as (A1 & A2 & A3 & A4 & A5). unfold hreq_at. split_and!; [done|done|done| |].
    - intros _. destruct (decide (ech o ∈ C)) as [Hc|Hc]; [by apply A4|by rewrite (A5 Hc)].
    - intros Hc'. apply A5. intros Hc. apply Hc', (HC o); [by apply elem_of_dom_2 in E|done].
  Qed.

  Lemma hreq_sub C C' Ξ1 Ξ2 : C ⊆ C' → hreq C Ξ1 Ξ2 → hreq C' Ξ1 Ξ2.
  Proof. intros HC. apply hreq_weaken. set_solver. Qed.

  Lemma hreq_insert C Ξ1 Ξ2 o he : hreq C Ξ1 Ξ2 → hreq C (<[o := he]> Ξ1) (<[o := he]> Ξ2).
  Proof.
    intros [Hd H]. split; [by rewrite !dom_insert_L, Hd|]. intros o' he1 he2 E1 E2.
    destruct (decide (o' = o)) as [->|Hne].
    - rewrite lookup_insert_eq in E1, E2. injection E1 as <-. injection E2 as <-. apply hreq_at_refl.
    - rewrite lookup_insert_ne in E1, E2 by done. exact (H o' he1 he2 E1 E2).
  Qed.

  Lemma hreq_delete C Ξ1 Ξ2 o : hreq C Ξ1 Ξ2 → hreq C (delete o Ξ1) (delete o Ξ2).
  Proof.
    intros [Hd H]. split; [by rewrite !dom_delete_L, Hd|]. intros o' he1 he2 E1 E2.
    apply lookup_delete_Some in E1 as [_ E1]. apply lookup_delete_Some in E2 as [_ E2]. exact (H o' he1 he2 E1 E2).
  Qed.

  Lemma hreq_union_r C Ξ1 Ξ2 Y : hreq C Ξ1 Ξ2 → hreq C (Ξ1 ∪ Y) (Ξ2 ∪ Y).
  Proof.
    intros Hq. split; [by rewrite !dom_union_L, (hreq_dom C Ξ1 Ξ2 Hq)|]. intros o he1 he2 E1 E2.
    apply lookup_union_Some_raw in E1 as [E1|[N1 E1]].
    - destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2' & _).
      rewrite (lookup_union_Some_l _ _ _ _ E2') in E2. injection E2 as <-. apply (proj2 Hq o _ _ E1 E2').
    - rewrite lookup_union_r in E2 by exact (hreq_None C Ξ1 Ξ2 o Hq N1). rewrite E1 in E2. injection E2 as <-.
      apply hreq_at_refl.
  Qed.

  Lemma hreq_hsty1 C Ξ1 Ξ2 o S : hreq C Ξ1 Ξ2 → hreq C (hsty1 o S Ξ1) (hsty1 o S Ξ2).
  Proof.
    intros [Hd H]. split; [unfold hsty1; by rewrite !dom_alter_L, Hd|]. intros o' he1 he2 E1 E2.
    unfold hsty1 in E1, E2. destruct (decide (o' = o)) as [->|Hne].
    - rewrite lookup_alter_eq in E1, E2. apply fmap_Some in E1 as (h1 & F1 & ->). apply fmap_Some in E2 as (h2 & F2 & ->).
      destruct (H o h1 h2 F1 F2) as (A1 & A2 & A3 & A4 & A5). unfold hreq_at. simpl. split_and!; done.
    - rewrite lookup_alter_ne in E1, E2 by done. exact (H o' he1 he2 E1 E2).
  Qed.

  Lemma hown_hreq C M j Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hreq C (hown M j Ξ1) (hown M j Ξ2).
  Proof.
    intros Hq. split.
    - apply set_eq. intros o. rewrite !elem_of_dom. unfold hown. rewrite !map_lookup_imap.
      destruct (Ξ1 !! o) eqn:E1; simpl.
      + destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (S & E2 & _). rewrite E2. simpl. split; intros _; by eexists.
      + by rewrite (hreq_None C Ξ1 Ξ2 o Hq E1).
    - intros o he1 he2 E1 E2. unfold hown in E1, E2. rewrite map_lookup_imap in E1, E2.
      destruct (Ξ1 !! o) as [h1|] eqn:F1; [|done]. destruct (Ξ2 !! o) as [h2|] eqn:F2; [|done].
      simpl in E1, E2. injection E1 as <-. injection E2 as <-.
      destruct (proj2 Hq o h1 h2 F1 F2) as (A1 & A2 & A3 & A4 & A5).
      destruct (decide (o ∈ M)); unfold hreq_at; simpl; split_and!; done.
  Qed.

  Lemma hreq_kmapr C g Ξ1 Ξ2 : kinj g Ξ1 → dom Ξ1 = dom Ξ2 →
    (∀ a he1 he2, Ξ1 !! a = Some he1 → Ξ2 !! a = Some he2 → hreq_at C (g a) he1 he2) →
    hreq C (kmapr g Ξ1) (kmapr g Ξ2).
  Proof.
    intros Hk Hd H.
    assert (kinj g Ξ2) as Hk2.
    { intros a b va vb Ea Eb. apply elem_of_dom_2 in Ea, Eb. rewrite <-Hd in Ea, Eb.
      apply elem_of_dom in Ea as [va' Ea], Eb as [vb' Eb]. exact (Hk a b va' vb' Ea Eb). }
    split.
    - apply set_eq. intros o. rewrite !elem_of_dom. split.
      + intros [v Hv]. destruct (hkmapr_lookup_inv g Ξ2 o v Hv) as (a & -> & Ha).
        apply elem_of_dom_2 in Ha. rewrite <-Hd in Ha. apply elem_of_dom in Ha as [v1 Ha].
        exists v1. by apply hkmapr_lookup.
      + intros [v Hv]. destruct (hkmapr_lookup_inv g Ξ1 o v Hv) as (a & -> & Ha).
        apply elem_of_dom_2 in Ha. rewrite Hd in Ha. apply elem_of_dom in Ha as [v2 Ha].
        exists v2. by apply hkmapr_lookup.
    - intros o he1 he2 E1 E2.
      destruct (hkmapr_lookup_inv g Ξ1 o he1 E1) as (a & -> & Ha).
      destruct (hkmapr_lookup_inv g Ξ2 (g a) he2 E2) as (b & Hab & Hb).
      assert (b ∈ dom Ξ1) as Hb1 by (rewrite Hd; by apply elem_of_dom_2 in Hb).
      apply elem_of_dom in Hb1 as [vb Hb1]. assert (a = b) as <- by exact (Hk a b he1 vb Ha Hb1 Hab).
      exact (H a he1 he2 Ha Hb).
  Qed.

  Lemma dom_hrestyle Ξs Ξ : dom (hrestyle Ξs Ξ) = dom Ξ.
  Proof.
    apply set_eq. intros o. rewrite !elem_of_dom. unfold hrestyle. rewrite map_lookup_imap.
    destruct (Ξ !! o); simpl; [split; intros _; by eexists|done].
  Qed.

  Lemma hrestyle_lookup Ξs Ξ o : hrestyle Ξs Ξ !! o =
    (λ he, match Ξs !! o with Some hs => (he.1, ((hs.2.1.1, he.2.1.2), he.2.2)) | None => he end) <$> Ξ !! o.
  Proof. unfold hrestyle. rewrite map_lookup_imap. by destruct (Ξ !! o). Qed.

  (** An update keeping protocols, carried over to Ξ2. *)
  Lemma hreq_step C Ξ1 Ξ2 Ξ1' : hreq C Ξ1 Ξ2 → hkeep Ξ1 Ξ1' → hreq C Ξ1' (hrestyle Ξ2 Ξ1').
  Proof.
    intros Hq [Hd Hk]. split; [apply dom_hrestyle|].
    intros o he he' E E'. rewrite hrestyle_lookup, E in E'. simpl in E'.
    assert (o ∈ dom Ξ1) as Ho by (rewrite <-Hd; by apply elem_of_dom_2 in E).
    apply elem_of_dom in Ho as [he1 E1]. pose proof (Hk o he1 he E1 E) as Hs.
    destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2 & HI & HS). rewrite E2 in E'. simpl in E'.
    injection E' as <-. unfold hreq_at. simpl. split_and!; [done|done|done| |]; rewrite Hs.
    - intros _. exact HI.
    - intros Hc. symmetry. exact (HS Hc).
  Qed.

  Lemma hlow_keep i X Ξ Ξ' : hlow i X Ξ Ξ' → hkeep Ξ Ξ'.
  Proof.
    intros (Hd & Hk & Hdec). split; [done|]. intros o he he' E E'.
    destruct (decide (he.1 = i ∧ o ∉ X)) as [[Hi HX]|Hn].
    - destruct he as [t en]; simpl in *; subst t. destruct (Hdec o en E HX ltac:(set_solver)) as [H1 H2].
      destruct (decide (idle en.1.1)) as [Hid|Hid].
      + rewrite (H1 Hid) in E'. by injection E' as <-.
      + destruct (H2 Hid) as (a' & E2 & _). rewrite E2 in E'. by injection E' as <-.
    - rewrite (Hk o he E) in E'; [by injection E' as <-|].
      destruct (decide (he.1 = i)) as [Hi|Hi]; [right; destruct (decide (o ∈ X)); tauto|by left].
  Qed.

  Lemma hlow_hreq C i X Ξ1 Ξ2 Ξ1' : hreq C Ξ1 Ξ2 → hlow i X Ξ1 Ξ1' → hlow i X Ξ2 (hrestyle Ξ2 Ξ1').
  Proof.
    intros Hq (Hd & Hk & Hdec). split_and!.
    - by rewrite dom_hrestyle, Hd, (hreq_dom C Ξ1 Ξ2 Hq).
    - intros o he2 E2 Hc.
      destruct (hreq_lookup_r C Ξ1 Ξ2 o he2 Hq E2) as (S & E1 & _).
      rewrite hrestyle_lookup, (Hk o _ E1), E2; [|exact Hc]. simpl. by destruct he2 as [t [[S2 y] fm]].
    - intros o en2 E2 HX HM.
      destruct (hreq_lookup_r C Ξ1 Ξ2 o _ Hq E2) as (S & E1 & HI & _). simpl in E1, HI.
      destruct (Hdec o _ E1 HX HM) as [H1 H2]. simpl in H1, H2. split.
      + intros Hid. rewrite hrestyle_lookup, (H1 (proj1 HI Hid)), E2. simpl. by destruct en2 as [[S2 y] fm].
      + intros Hid. assert (¬ idle S) as Hid1 by (rewrite <-HI; done).
        destruct (H2 Hid1) as (a' & E' & Ha). exists a'. split; [|done].
        rewrite hrestyle_lookup, E', E2. simpl. by destruct en2 as [[S2 y] fm].
  Qed.

  Lemma hmove_keep i j M Ξ Ξ' : (∀ e, e ∈ M → holds Ξ i e) → hmove i j M Ξ Ξ' → hkeep Ξ Ξ'.
  Proof.
    intros HM (Hd & Hk & Hmv). split; [done|]. intros o he he' E E'.
    destruct (decide (o ∈ M)) as [Ho|Ho].
    - destruct (HM o Ho) as [en E0]. rewrite E0 in E. injection E as <-.
      destruct (Hmv o en Ho E0) as (a' & E2 & _). rewrite E2 in E'. by injection E' as <-.
    - rewrite (Hk o he E Ho) in E'. by injection E' as <-.
  Qed.

  Lemma hmove_hreq C i j M Ξ1 Ξ2 Ξ1' : hreq C Ξ1 Ξ2 → hmove i j M Ξ1 Ξ1' → hmove i j M Ξ2 (hrestyle Ξ2 Ξ1').
  Proof.
    intros Hq (Hd & Hk & Hmv). split_and!.
    - by rewrite dom_hrestyle, Hd, (hreq_dom C Ξ1 Ξ2 Hq).
    - intros o he2 E2 Ho.
      destruct (hreq_lookup_r C Ξ1 Ξ2 o he2 Hq E2) as (S & E1 & _).
      rewrite hrestyle_lookup, (Hk o _ E1 Ho), E2. simpl. by destruct he2 as [t [[S2 y] fm]].
    - intros o en2 Ho E2.
      destruct (hreq_lookup_r C Ξ1 Ξ2 o _ Hq E2) as (S & E1 & HI & _). simpl in E1, HI.
      destruct (Hmv o _ Ho E1) as (a' & E' & Ha). simpl in E', Ha. exists a'. split.
      + rewrite hrestyle_lookup, E', E2. simpl. by destruct en2 as [[S2 y] fm].
      + destruct Ha as [[Hid Ha]|Ha]; [left; split; [by apply HI|done]|by right].
  Qed.

  Lemma hlmax_hreq C i X Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hlmax i X Ξ2 = hrestyle Ξ2 (hlmax i X Ξ1).
  Proof.
    intros Hq. apply map_eq. intros o. unfold hlmax. rewrite hrestyle_lookup, !map_lookup_imap.
    destruct (Ξ1 !! o) as [he1|] eqn:E1.
    - destruct (hreq_lookup C Ξ1 Ξ2 o he1 Hq E1) as (S & E2 & HI & _). rewrite E2. simpl.
      destruct he1 as [t [[S1 y] [a m]]]; simpl in *.
      destruct (decide (t = i ∧ o ∉ X ∧ ¬ idle S)) as [H|H];
        destruct (decide (t = i ∧ o ∉ X ∧ ¬ idle S1)) as [H'|H']; simpl; try done; exfalso.
      + apply H'. destruct H as (? & ? & ?). split_and!; [done|done|by rewrite HI].
      + apply H. destruct H' as (? & ? & ?). split_and!; [done|done|by rewrite <-HI].
    - by rewrite (hreq_None C Ξ1 Ξ2 o Hq E1).
  Qed.

  Lemma hrecv_hreq C i o Ψin Ξ1 Ξ2 Ξ1' : hreq C Ξ1 Ξ2 → ech o ∉ C → hrecv i o Ψin Ξ1 Ξ1' →
    ∃ Ξ2', hrecv i o Ψin Ξ2 Ξ2' ∧ hreq C Ξ1' Ξ2'.
  Proof.
    intros Hq Ho (S0 & x & a & m & ξ & U & S & Ξa & E1 & U1 & Ha & EΞa & ->).
    destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (S0' & E2 & _ & HS). simpl in E2, HS. rewrite (HS Ho) in E2.
    exists (<[o := (i, ((S, x⁺), (m, m)))]> (hlmax i {[o]} Ξ2) ∪ ((λ en, (i, en)) <$> Ψin)). split.
    - exists S0, x, a, m, ξ, U, S, (hlmax i {[o]} Ξ2). split_and!; [done|done| |done|done].
      rewrite (hlmax_hreq C i {[o]} Ξ1 Ξ2 Hq), <-EΞa. exact (hlow_hreq C i {[o]} Ξ1 Ξ2 Ξa Hq Ha).
    - apply hreq_union_r, hreq_insert. rewrite (hlmax_hreq C i {[o]} Ξ1 Ξ2 Hq), <-EΞa.
      exact (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)).
  Qed.

  Lemma hsend_out_hreq C i w Ξ1 Ξ2 Ψout : hreq C Ξ1 Ξ2 → hsend_out C i w Ξ1 Ψout → hsend_out C i w Ξ2 Ψout.
  Proof.
    intros Hq [Hd H]. split; [done|]. intros e en2 E2 He.
    destruct (hreq_lookup_r C Ξ1 Ξ2 e _ Hq E2) as (S1 & E1 & HI & HS). simpl in E1, HI, HS.
    destruct (H e _ E1 He) as (S & a' & EΨ & H1 & H2 & H3). simpl in EΨ, H1, H2, H3.
    exists S, a'. destruct en2 as [[S2 y] fm]; simpl in *. split_and!; [done| | |].
    - intros Hc. rewrite (H1 Hc). by symmetry.
    - intros Hc. rewrite (H2 Hc). by rewrite (HS Hc).
    - destruct H3 as [[Hid Ha]|Ha]; [left; split; [by apply HI|done]|by right].
  Qed.

  Lemma hready_hreq W q Ξ1 Ξ2 : hreq q.1 Ξ1 Ξ2 → hready W q Ξ1 → hready W q Ξ2.
  Proof.
    intros Hq H s o Hw Hl e en2 E2 Hne Hid.
    destruct (hreq_lookup_r q.1 Ξ1 Ξ2 e _ Hq E2) as (S & E1 & HI & _). simpl in E1, HI.
    rewrite <-(hpt_hreq q.1 Ξ1 Ξ2 o Hq). refine (H s o Hw Hl e _ E1 Hne _). simpl. by rewrite <-HI.
  Qed.

  Lemma hok_hreq N T q Ξ1 Ξ2 : hreq q.1 Ξ1 Ξ2 → hok N T q Ξ1 → hok N T q Ξ2.
  Proof.
    intros Hq Hh. constructor.
    - exact (hk_tfree Hh).
    - intros o i en E2. destruct (hreq_lookup_r q.1 Ξ1 Ξ2 o _ Hq E2) as (S & E1 & _). exact (hk_thread Hh _ _ _ E1).
    - intros o Ho. rewrite <-(hreq_dom q.1 Ξ1 Ξ2 Hq). exact (hk_restr Hh o Ho).
    - intros o i i' S x S' x' fm fm' Ho E2 E2'.
      destruct (hreq_lookup_r q.1 Ξ1 Ξ2 o _ Hq E2) as (S1 & E1 & HI & _).
      destruct (hreq_lookup_r q.1 Ξ1 Ξ2 (edual o) _ Hq E2') as (S1' & E1' & HI' & _). simpl in *.
      destruct (hk_dual Hh o i i' S1 x S1' x' fm fm' Ho E1 E1') as [Hx HS]. split; [done|].
      by rewrite HI, HI'.
    - rewrite <-(hifc_hreq q.1 Ξ1 Ξ2 Hq). exact (hk_ifc Hh).
    - intros o en E. destruct (hview_hreq q.1 Ξ1 Ξ2 o en Hq E) as (S & E1 & _). exact (hk_cap Hh o _ E1).
    - intros o en en' Ho E E'. destruct (hview_hreq q.1 Ξ1 Ξ2 o en Hq E) as (S & E1 & _).
      destruct (hview_hreq q.1 Ξ1 Ξ2 (edual o) en' Hq E') as (S' & E1' & _). exact (hk_tsum Hh o _ _ Ho E1 E1').
    - intros s o Hw. exact (holds_hreq q.1 Ξ1 Ξ2 s o Hq (hk_redex Hh s o Hw)).
    - intros s o e σ e' en Es Hst Ho Hl E. destruct (hview_hreq q.1 Ξ1 Ξ2 o en Hq E) as (S & E1 & HI).
      rewrite HI. exact (hk_wait Hh s o e σ e' _ Es Hst Ho Hl E1).
    - exact (hk_fit Hh).
    - intros o i en E2 Hid. destruct (hreq_lookup_r q.1 Ξ1 Ξ2 o _ Hq E2) as (S & E1 & HI & _). simpl in *.
      apply (hk_busy Hh o i _ E1). simpl. by rewrite <-HI.
  Qed.

  Lemma mrecv_ok_hreq N C Ξ1 Ξ2 o en Ψin : hreq C Ξ1 Ξ2 → set_map ech (dom Ψin) ## C →
    mrecv_ok N (<[o := en]> (hview Ξ1)) Ψin → mrecv_ok N (<[o := en]> (hview Ξ2)) Ψin.
  Proof.
    intros Hq Hd H o' en1 en2 E1 E2. apply (H o' en1 en2 E1). rewrite <-E2. rewrite !lookup_union. f_equal.
    destruct (decide (o = edual o')) as [->|Hne]; [by rewrite !lookup_insert_eq|rewrite !lookup_insert_ne by done].
    apply (hview_hreq_ifc C); [done|]. rewrite ech_edual. intros Hc.
    apply (Hd (ech o')); [|done]. apply elem_of_map. exists o'. split; [done|]. by apply elem_of_dom_2 in E1.
  Qed.

  Lemma hlinkok_hreq N C i o1 o2 Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → ech o1 ∉ C → ech o2 ∉ C →
    hlinkok N i o1 o2 Ξ1 → hlinkok N i o1 o2 Ξ2.
  Proof.
    intros Hq H1 H2 (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & H).
    destruct (hreq_lookup C Ξ1 Ξ2 o1 _ Hq E1) as (S1' & F1 & _ & HS1).
    destruct (hreq_lookup C Ξ1 Ξ2 o2 _ Hq E2) as (S2' & F2 & _ & HS2). simpl in *.
    rewrite (HS1 H1) in F1. rewrite (HS2 H2) in F2. exists S1, S2, x, a1, m1, a2, m2. done.
  Qed.

  Lemma hlinkok_tau_hreq N C i o1 o2 Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hlinkok_tau N i o1 o2 Ξ1 → hlinkok_tau N i o1 o2 Ξ2.
  Proof.
    intros Hq (S1 & S2 & x & a1 & m1 & a2 & m2 & E1 & E2 & HI & H).
    destruct (hreq_lookup C Ξ1 Ξ2 o1 _ Hq E1) as (S1' & F1 & HI1 & _).
    destruct (hreq_lookup C Ξ1 Ξ2 o2 _ Hq E2) as (S2' & F2 & HI2 & _). simpl in *.
    exists S1', S2', x, a1, m1, a2, m2. split_and!; [done|done| |apply H..]. by rewrite <-HI1, <-HI2.
  Qed.

  Lemma hrelink_hreq C o1 o2 S' Ξ1 Ξ2 : hreq C Ξ1 Ξ2 → hrelink C o1 o2 S' Ξ1 → hrelink C o1 o2 S' Ξ2.
  Proof.
    intros Hq [H1 H2]. split.
    - intros he2 E2. destruct (hreq_lookup_r C Ξ1 Ξ2 _ _ Hq E2) as (S & E1 & HI & _).
      rewrite (H1 _ E1). simpl. by symmetry.
    - intros Hc he2 E2. destruct (hreq_lookup_r C Ξ1 Ξ2 _ _ Hq E2) as (S & E1 & _ & HS).
      rewrite <-(HS Hc). exact (H2 Hc _ E1).
  Qed.

  Lemma hnext_send_hreq N C i o w Ξ1 Ξ2 Ξ' : hreq C Ξ1 Ξ2 → ech o ∉ C →
    hnext N C (EvOffer i (SSend o w)) Ξ1 Ξ' → hnext N C (EvOffer i (SSend o w)) Ξ2 Ξ'.
  Proof.
    intros Hq Ho (S0 & x & a & m & ξ & U & S & Ξa & Ξr & E1 & U1 & Hw & Ha & Hr & ->).
    destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (S0' & E2 & _ & HS). simpl in *. rewrite (HS Ho) in E2.
    exists S0, x, a, m, ξ, U, S, (hrestyle Ξ2 Ξa), Ξr. split_and!; [done|done| | | |done].
    - intros e He. exact (holds_hreq C Ξ1 Ξ2 i e Hq (Hw e He)).
    - exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha).
    - apply (hreq_trans C _ Ξa); [apply hreq_sym, (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha))|done].
  Qed.

  Lemma istep_offer_subjs q i σ q' : istep q (EvOffer i σ) q' → subjs σ ## q.1.
  Proof. inversion 1; by subst. Qed.

  (** The step lemma: an update of Ξ1 is an update of Ξ2, with the results
      related over the restricted channels after the step. *)
  Lemma hnext_reproto N q ev q' Ξ1 Ξ1' Ξ2 : istep q ev q' → hreq q.1 Ξ1 Ξ2 → hnext N q.1 ev Ξ1 Ξ1' →
    ∃ Ξ2', hnext N q.1 ev Ξ2 Ξ2' ∧ hreq q'.1 Ξ1' Ξ2'.
  Proof.
    intros Hst. destruct Hst as [C M i α e e' HM Hs Hb|C M i e c e' HM Hs Hc1 Hc2|C M i j e v e' HM Hs Hj
      |C M i j o v e e' f f' Hij HM HMj Hs Hs'|C M i j o e e' f f' Hij HM HMj Hs Hs' Ho
      |C M i j o b e e' f f' Hij HM HMj Hs Hs'|C M i e o1 o2 e' HM Hs Ho1|C M i e σ e' HM Hs Hsj];
      simpl; intros Hq Hn.
    - destruct Hb as [->| ->]; simpl in Hn.
      + subst Ξ1'. by exists Ξ2.
      + exists (hrestyle Ξ2 Ξ1'). split; [exact (hlow_hreq C i ∅ Ξ1 Ξ2 Ξ1' Hq Hn)|].
        exact (hreq_step C Ξ1 Ξ2 Ξ1' Hq (hlow_keep _ _ _ _ Hn)).
    - destruct Hn as (S & S' & π & m1 & m2 & Ht & HS & ->).
      eexists. split; [exists S, S', π, m1, m2; split_and!; [done|done|reflexivity]|].
      apply (hreq_sub C); [set_solver|]. by apply hreq_insert, hreq_insert.
    - destruct Hn as (M0 & HM0 & ->). exists (hown M0 j Ξ2). split; [|by apply hown_hreq].
      exists M0. split; [|done]. intros e0 He0. exact (holds_hreq C Ξ1 Ξ2 i e0 Hq (HM0 e0 He0)).
    - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & S & S' & Ξa & Ξb & Ξc & Ξd &
        E1 & E1' & HS & Hw & Ha & Hb & Hc & Hd & ->).
      destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (T0 & F1 & _).
      destruct (hreq_lookup C Ξ1 Ξ2 (edual o) _ Hq E1') as (T0' & F1' & _). simpl in F1, F1'.
      pose proof (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)) as Qa.
      pose proof (hreq_step C Ξa _ Ξb Qa (hlow_keep _ _ _ _ Hb)) as Qb.
      assert (∀ e0, e0 ∈ fends v → holds Ξb i e0) as Hwb.
      { intros e0 He0. apply (hlow_holds _ _ _ _ _ _ Hb), (hlow_holds _ _ _ _ _ _ Ha), Hw, He0. }
      pose proof (hreq_step C Ξb _ Ξc Qb (hmove_keep _ _ _ _ _ Hwb Hc)) as Qc.
      exists (<[o := (i, ((S, x⁺), (m, m)))]> (<[edual o := (j, ((S', x'⁺), (m', m')))]> Ξd)). split.
      + exists T0, x, a, m, T0', x', a', m', S, S', (hrestyle Ξ2 Ξa), (hrestyle (hrestyle Ξ2 Ξa) Ξb),
          (hrestyle (hrestyle (hrestyle Ξ2 Ξa) Ξb) Ξc), Ξd. split_and!; [done|done|done| | | | | |reflexivity].
        * intros e0 He0. exact (holds_hreq C Ξ1 Ξ2 i e0 Hq (Hw e0 He0)).
        * exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha).
        * exact (hlow_hreq C j _ Ξa _ Ξb Qa Hb).
        * exact (hmove_hreq C i j _ Ξb _ Ξc Qb Hc).
        * exact (hreq_trans C _ Ξc _ (hreq_sym _ _ _ Qc) Hd).
      + apply hreq_refl.
    - destruct Hn as (Ξa & Ξb & H1 & H2 & Ha & Hb & ->).
      pose proof (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)) as Qa.
      pose proof (hreq_step C Ξa _ Ξb Qa (hlow_keep _ _ _ _ Hb)) as Qb.
      eexists. split.
      + exists (hrestyle Ξ2 Ξa), (hrestyle (hrestyle Ξ2 Ξa) Ξb). split_and!; [| |exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha)
          |exact (hlow_hreq C j _ Ξa _ Ξb Qa Hb)|reflexivity].
        * exact (holds_hreq C Ξ1 Ξ2 i o Hq H1).
        * exact (holds_hreq C Ξ1 Ξ2 j _ Hq H2).
      + apply (hreq_weaken C); [|by apply hreq_delete, hreq_delete].
        intros k Hk HC. rewrite !dom_delete_L in Hk. apply elem_of_difference. split; [done|].
        rewrite elem_of_singleton. intros Hk'. symmetry in Hk'.
        destruct (ech_eq _ _ Hk') as [Ek|Ek]; rewrite Ek in Hk; set_solver.
    - destruct Hn as (S0 & x & a & m & S0' & x' & a' & m' & S & S' & Ξa & Ξb &
        E1 & E1' & HS & Ha & Hb & ->).
      destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (T0 & F1 & _).
      destruct (hreq_lookup C Ξ1 Ξ2 (edual o) _ Hq E1') as (T0' & F1' & _). simpl in F1, F1'.
      pose proof (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)) as Qa.
      pose proof (hreq_step C Ξa _ Ξb Qa (hlow_keep _ _ _ _ Hb)) as Qb.
      eexists. split.
      + exists T0, x, a, m, T0', x', a', m', S, S', (hrestyle Ξ2 Ξa), (hrestyle (hrestyle Ξ2 Ξa) Ξb).
        split_and!; [done|done|done|exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha)|exact (hlow_hreq C j _ Ξa _ Ξb Qa Hb)
          |reflexivity].
      + by apply hreq_insert, hreq_insert.
    - destruct Hn as [Hl (S' & Hrl & ->)].
      eexists. split.
      + split; [exact (hlinkok_tau_hreq N C i o1 o2 Ξ1 Ξ2 Hq Hl)|]. exists S'.
        split; [exact (hrelink_hreq C o1 o2 S' Ξ1 Ξ2 Hq Hrl)|reflexivity].
      + pose proof (hreq_delete C _ _ o1 (hreq_delete C _ _ o2 (hreq_hsty1 C Ξ1 Ξ2 (edual o1) S' Hq))) as Q.
        apply hreq_kmapr; [apply hkinj_csub; rewrite ?dom_delete_L; set_solver|exact (hreq_dom _ _ _ Q)|].
        intros k he1 he2 E1 E2. destruct (proj2 Q k he1 he2 E1 E2) as (A1 & A2 & A3 & A4 & A5).
        apply lookup_delete_Some in E1 as [Hk1 E1]. apply lookup_delete_Some in E1 as [Hk2 E1].
        apply lookup_delete_Some in E2 as [_ E2]. apply lookup_delete_Some in E2 as [_ E2].
        unfold hreq_at. split_and!; [done|done|done| |].
        * intros _. destruct (decide (ech k ∈ C)) as [Hc|Hc]; [by apply A4|by rewrite (A5 Hc)].
        * intros Hc'. destruct (decide (k = edual o1)) as [->|Hne].
          -- unfold hsty1 in E1, E2. rewrite lookup_alter_eq in E1, E2.
             apply fmap_Some in E1 as (h1 & _ & ->). apply fmap_Some in E2 as (h2 & _ & ->). done.
          -- assert (ech k ≠ ech o1) as Hne1.
             { intros Hk. destruct (ech_eq _ _ Hk) as [Ek|Ek]; [by apply Hk1|].
               apply Hne. by rewrite Ek, edual_edual. }
             apply A5. rewrite csub_ne in Hc' by done. set_solver.
    - destruct σ as [o w|o w|o|o b|o b|os]; simpl in Hn, Hsj |- *.
      + exists Ξ1'. split; [|apply hreq_refl]. apply (hnext_send_hreq N C i o w Ξ1 Ξ2 Ξ1' Hq); [set_solver|done].
      + done.
      + destruct Hn as (Ξa & H1 & Ha & ->). eexists. split.
        * exists (hrestyle Ξ2 Ξa). split_and!; [exact (holds_hreq C Ξ1 Ξ2 i o Hq H1)
            |exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha)|reflexivity].
        * apply (hreq_sub C); [set_solver|]. apply hreq_delete, (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)).
      + destruct Hn as (S0 & x & a & m & S1 & S2 & Ξa & E1 & U1 & Ha & ->).
        destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (S0' & E2 & _ & HS). simpl in *.
        rewrite (HS ltac:(set_solver)) in E2. eexists. split.
        * exists S0, x, a, m, S1, S2, (hrestyle Ξ2 Ξa). split_and!; [done|done|exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha)
            |reflexivity].
        * apply (hreq_sub C); [set_solver|]. apply hreq_insert, (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)).
      + destruct Hn as (S0 & x & a & m & S1 & S2 & Ξa & E1 & U1 & Ha & ->).
        destruct (hreq_lookup C Ξ1 Ξ2 o _ Hq E1) as (S0' & E2 & _ & HS). simpl in *.
        rewrite (HS ltac:(set_solver)) in E2. eexists. split.
        * exists S0, x, a, m, S1, S2, (hrestyle Ξ2 Ξa). split_and!; [done|done|exact (hlow_hreq C i _ Ξ1 Ξ2 Ξa Hq Ha)
            |reflexivity].
        * apply (hreq_sub C); [set_solver|]. apply hreq_insert, (hreq_step C Ξ1 Ξ2 Ξa Hq (hlow_keep _ _ _ _ Ha)).
      + destruct Hn as (o1 & o2 & -> & Hne & Hl & ->). exists (delete o1 (delete o2 Ξ2)). split.
        * exists o1, o2. split_and!; [done|done| |done].
          apply (hlinkok_hreq N C i o1 o2 Ξ1 Ξ2 Hq); set_solver.
        * apply (hreq_sub C); [set_solver|]. by apply hreq_delete, hreq_delete.
  Qed.
End reproto_facts.

Section reproto.
  Context (κ : ctable).

  Theorem Pm_reproto cm n : ∀ W Ξ1 Ξ2 T q, hreq q.1 Ξ1 Ξ2 → Pm κ cm n W Ξ1 T q → Pm κ cm n W Ξ2 T q.
  Proof.
    destruct cm as [N|].
    2:{ intros W Ξ1 Ξ2 T q Hq HP. apply (Pm_none κ n W Ξ1 _ T q); [done|by rewrite (hifc_hreq _ _ _ Hq)|done]. }
    induction n as [n IH] using oind. intros W Ξ1 Ξ2 T q Hq HP.
    apply Pm_iff. intros Hn0.
    set (Φ := λ W Ξ T (q : config), ∀ Ξ2, hreq q.1 Ξ Ξ2 →
      MPbody κ (Some N) n (Vm κ (Some N)) (Pm κ (Some N)) (Vm κ (Some N) n) (Pm κ (Some N) n) W Ξ2 T q).
    cut (Φ W Ξ1 T q); [intros HΦ; exact (HΦ Ξ2 Hq)|].
    clear Ξ2 Hq. revert W Ξ1 T q HP.
    refine (Pm_ind κ (Some N) n Φ Hn0 _).
    intros W Ξ T q H Ξ2 Hq W1 HW1.
    destruct (H W1 HW1) as (Hs & Hrd & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    assert (∀ c W' Ξ1' Ξ2' (q' : config), hreq q'.1 Ξ1' Ξ2' →
      mat_cost_P n c (Pm κ (Some N)) (λ W Ξ T q, Pm κ (Some N) n W Ξ T q ∧ Φ W Ξ T q) W' Ξ1' T q' →
      mat_cost_P n c (Pm κ (Some N)) (Pm κ (Some N) n) W' Ξ2' T q') as Hac.
    { intros c W' Ξ1' Ξ2' q' Hq' [B1 B2]. split.
      - intros Hc. apply Pm_iff. intros _. destruct (B1 Hc) as [_ HΦ]. exact (HΦ Ξ2' Hq').
      - intros Hc j Hj. exact (IH j (oadd_lt _ _ _ Hc Hj) W' Ξ1' Ξ2' T q' Hq' (B2 Hc j Hj)). }
    unfold MPclauses, MPsteps. split_and!.
    - intros Hirr. destruct (Hs Hirr) as (v & E & Hq0 & Hv & HE). exists v, E. split_and!; [done| |done].
      by rewrite <-(hifc_hreq _ _ _ Hq).
    - rewrite <-(hifc_hreq _ _ _ Hq). intros Hirr. destruct (Hrd Hirr) as [R1 R2]. split; [done|].
      simpl in R2 |- *. by apply (hready_hreq W1 q Ξ).
    - simpl in Hh |- *. by apply (hok_hreq N T q Ξ).
    - intros ev q' Hst Hτ Hd. rewrite <-(hifc_hreq _ _ _ Hq) in Hd.
      destruct (H1 ev q' Hst Hτ Hd) as (W' & Ξ1' & HW' & Ht & A').
      simpl in Ht. destruct (hnext_reproto N q ev q' Ξ Ξ1' Ξ2 Hst Hq Ht) as (Ξ2' & Hn2 & Hq2).
      exists W', Ξ2'. split_and!; [done|done|]. exact (Hac _ _ _ _ _ Hq2 A').
    - intros i o w q' Hst.
      destruct (H2 i o w q' Hst)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      pose proof (istep_offer_subjs _ _ _ _ Hst) as Hsj. simpl in Hsj.
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, Ξ'. rewrite <-!(hifc_hreq _ _ _ Hq).
      split_and!; [done..| | |exact (Hac _ _ _ _ _ (hreq_refl _ _) A11)].
      + simpl in A9 |- *. destruct A9 as (B1 & B2 & B3).
        split_and!; [|exact (hnext_send_hreq N q.1 i o w Ξ Ξ2 Ξ' Hq ltac:(set_solver) B2)|done].
        exact (hsend_out_hreq q.1 i w Ξ Ξ2 Ψout Hq B1).
      + done.
    - intros i o w q' Hst.
      destruct (H3 i o w q' Hst) as (S0 & x & fm & m & U & S & A1 & A2 & AX & A3).
      pose proof (istep_offer_subjs _ _ _ _ Hst) as Hsj. simpl in Hsj.
      pose proof (istep_offer_chans _ _ _ _ Hst) as Hq'. simpl in Hq'.
      exists S0, x, fm, m, U, S. rewrite <-!(hifc_hreq _ _ _ Hq). split_and!; [done|done| |].
      { simpl in AX |- *. destruct AX as [Ξa Ha]. exists (hrestyle Ξ2 Ξa). exact (hlow_hreq _ _ _ _ _ _ Hq Ha). }
      intros j Ψin Ξ2' Hj Hd Hok Heq Hcnt Hw. simpl in Hcnt.
      destruct Hcnt as (Hwf & Hcap & Hmr & Hrv).
      destruct (hrecv_hreq q.1 i o Ψin Ξ2 Ξ Ξ2' (hreq_sym _ _ _ Hq) ltac:(set_solver) Hrv) as (Ξ1' & Hrv1 & Hq1).
      assert (hreq (q'.1 ∪ closed (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin)) Ξ1' Ξ2') as Hq2.
      { apply hreq_sym. apply (hreq_sub q.1); [rewrite Hq'; simpl; set_solver|done]. }
      apply (IH j (c_take_lt κ n j Hj) W1 Ξ1' Ξ2' T
        (q'.1 ∪ closed (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin), q'.2) Hq2).
      apply A3; [done|done|done| |split_and!|done].
      + by rewrite (hifc_hreq _ _ _ Hq2).
      + done.
      + done.
      + apply (mrecv_ok_hreq N q.1 Ξ2 Ξ); [by apply hreq_sym|done|done].
      + exact Hrv1.
    - intros i o q' Hst. destruct (H4 i o q' Hst) as (S0 & x & fm & Ξ1' & A1 & A2 & A3 & A4 & A5).
      simpl in A4. destruct (hnext_reproto N q _ q' Ξ Ξ1' Ξ2 Hst Hq A4) as (Ξ2' & Hn & Hq').
      exists S0, x, fm, Ξ2'. rewrite <-!(hifc_hreq _ _ _ Hq), <-(hifc_hreq _ _ _ Hq').
      split_and!; [done..|exact (Hac _ _ _ _ _ Hq' A5)].
    - intros i o b q' Hst. destruct (H5 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      simpl in A4. destruct (hnext_reproto N q _ q' Ξ Ξ1' Ξ2 Hst Hq A4) as (Ξ2' & Hn & Hq').
      exists S0, x, fm, S1, S2, Ξ2'. rewrite <-!(hifc_hreq _ _ _ Hq), <-(hifc_hreq _ _ _ Hq').
      split_and!; [done..|exact (Hac _ _ _ _ _ Hq' A5)].
    - intros i o b q' Hst. destruct (H6 i o b q' Hst) as (S0 & x & fm & S1 & S2 & Ξ1' & A1 & A2 & A3 & A4 & A5).
      simpl in A4. destruct (hnext_reproto N q _ q' Ξ Ξ1' Ξ2 Hst Hq A4) as (Ξ2' & Hn & Hq').
      exists S0, x, fm, S1, S2, Ξ2'. rewrite <-!(hifc_hreq _ _ _ Hq), <-(hifc_hreq _ _ _ Hq').
      split_and!; [done..|exact (Hac _ _ _ _ _ Hq' A5)].
    - intros i os q' Hst.
      destruct (H7 i os q' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ1' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      simpl in A7. destruct (hnext_reproto N q _ q' Ξ Ξ1' Ξ2 Hst Hq A7) as (Ξ2' & Hn & Hq').
      exists o1, o2, S1, S2, x, fm1, fm2, Ξ2'. rewrite <-!(hifc_hreq _ _ _ Hq), <-(hifc_hreq _ _ _ Hq').
      split_and!; [done..|exact (Hac _ _ _ _ _ Hq' A8)].
  Qed.
End reproto.
