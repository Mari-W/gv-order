(** * The credit skeleton of a derivation (fx-rejects, 2026-11-22)

    A rejection of a program that names no point reads credits, tickets
    and session types, and never a point, a fact or a future. The
    skeleton [skel T] of a type keeps exactly these. It drops every
    point, every bound of an arrow, the constraint of a box and every
    existential. [sktyped] is the typing judgment over skeletons. It keeps
    the cost premises of every rule, aging, the payload premise of E-Send,
    the tickets of E-Link and E-New, and drops Θ, Γ, the future and every
    premise on facts. E-Pack and E-Open leave the skeleton of their
    conclusion as it is, so [sktyped] has no rule for them. E-Eqv, the
    slack of E-App and E-Send, and the cost slack of E-Abs and E-Box
    become [sk_sub] over [skle], which contains the skeletons of ≈ and
    of [crT].

    - [typed_skel]: a derivation erases to a skeleton derivation.
    - [sk_occ]: an entry of Δ that is not unlimited occurs in the term.
    - the inversions [sk_*_inv]: a skeleton derivation of a term ends
      with the rule of its form under a stack of [sk_sub], which
      [skle_trans] folds into one step. *)

From GV Require Export static.Inversion.

(** ** Skeletons *)

Definition pd : point := pvar 0.
Definition bcs0 : bcs := BCs [] (λ _, False).

(** The skeleton of a lower bound: none, or a bound at an unknown point. *)
Definition skel_lb (lb : lbound) : lbound := match lb with LNone => LNone | _ => LBot end.

Fixpoint skel (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli _ _ c T1 U a => TLolli UNone LNone c (skel T1) (skel U) a
  | TProd T1 U => TProd (skel T1) (skel U)
  | TSum T1 U => TSum (skel T1) (skel U)
  | TBox _ c U => TBox None c (skel U)
  | TSess s _ a m => TSess s pd a m
  | TExP _ T1 => skel T1
  | TAllP _ T1 => skel T1
  | TAllS k T1 => TAllS k (skel T1)
  | TImp lb _ T1 a => TImp (skel_lb lb) bcs0 (skel T1) a
  | TAnd _ _ T1 => skel T1
  end.

(** The skeleton of a box □^u[c](∀ιs αs. C. U): ∀ιs and C are gone. *)
Notation sktbox k c U := (TImp LNone bcs0 (TAllS k (TBox None c U)) None) (only parsing).

Lemma skel_pinst σ T : skel (pinst_ty σ T) = skel T.
Proof. revert σ. induction T; intros σ; simpl; rewrite ?IHT1, ?IHT2, ?IHT; try done; by destruct lb. Qed.

Lemma skel_ty_inst xs T : skel (ty_inst xs T) = skel T.
Proof. apply skel_pinst. Qed.

Lemma skel_payload m T x : skel (payload_at m T x) = skel T.
Proof. apply skel_pinst. Qed.

Lemma skel_sinst σ T : skel (sinst_ty σ T) = sinst_ty σ (skel T).
Proof. revert σ. induction T; intros σ; simpl; by rewrite ?IHT1, ?IHT2, ?IHT. Qed.

Lemma tcontr_skel T : tcontr (skel T) = tcontr T.
Proof. induction T; simpl; try done; congruence. Qed.

Lemma unlimited_skel T : unlimited T → unlimited (skel T).
Proof. induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a|]; simpl; tauto. Qed.

Lemma tfree_skel T : tfree T → tfree (skel T).
Proof. induction 1; simpl; try constructor; auto. Qed.

Lemma eqT_skel ρ T : ∀ U, eqT ρ T U → eqT ρ (skel T) (skel U).
Proof.
  induction T as [|ub lb c T1 IH1 T2 IH2 a|T1 IH1 T2 IH2|T1 IH1 T2 IH2|ub c T1 IH1|s x a m|n T1 IH1|n T1 IH1|k T1 IH1|lb C T1 IH1 ac|lb C T1 IH1];
    intros [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|ub' c' U1|r y a' m'|n' U1|n' U1|k' U1|lb' C' U1 ac'|lb' C' U1] H; simpl in *; try done.
  - naive_solver.
  - naive_solver.
  - naive_solver.
  - naive_solver.
  - naive_solver.
  - destruct H as (-> & H). by apply IH1.
  - destruct H as (-> & H). by apply IH1.
  - destruct H as (-> & H). split; [done|]. destruct k'; [by apply IH1|by subst].
  - destruct H as (-> & -> & -> & H). split_and!; try done. by apply IH1.
  - destruct H as (-> & -> & H). by apply IH1.
Qed.

(** ** The order on skeletons *)

Definition boxeq (k : nat) (U U' : ty) : Prop :=
  match k with 0 => teq U U' | S _ => U = U' ∨ (teq U U' ∧ tcontr U ∧ tcontr U') end.

Inductive skle : ty → ty → Prop :=
  | skl_unit : skle TUnit TUnit
  | skl_arr ub lb c T1 U a c' T1' U' a' :
      fle c c' → fle a' a → skle T1' T1 → skle U U' →
      skle (TLolli ub lb c T1 U a) (TLolli ub lb c' T1' U' a')
  | skl_prod T1 U T1' U' : skle T1 T1' → skle U U' → skle (TProd T1 U) (TProd T1' U')
  | skl_sum T1 U T1' U' : skle T1 T1' → skle U U' → skle (TSum T1 U) (TSum T1' U')
  | skl_box ub c U U' c' :
      fle c c' → teq U U' → skle (TBox ub c U) (TBox ub c' U')
  | skl_sess s s' x a a' m : ssub s s' → fle a' a → skle (TSess s x a m) (TSess s' x a' m)
  | skl_exp n T T' : skle T T' → skle (TExP n T) (TExP n T')
  | skl_allp n T T' : skle T T' → skle (TAllP n T) (TAllP n T')
  | skl_alls k T T' : skle T T' → allsub_ok k T T' → skle (TAllS k T) (TAllS k T')
  | skl_imp lb C T T' a a' : skle T T' → fle a' a → skle (TImp lb C T a) (TImp lb C T' a')
  | skl_insts k T ss T' : length ss = k → sinsts (Some tt) ss →
      skle (sinst_ty (slist ss) T) T' → skle (TAllS k T) T'
  | skl_instc lb C T a T' : skle T T' → skle (TImp lb C T a) T'
  | skl_and lb C T T' : skle T T' → skle (TAnd lb C T) (TAnd lb C T').

Lemma teq_trans T U V : teq T U → teq U V → teq T V.
Proof. apply eqT_trans, sequiv_trans. Qed.

Lemma boxeq_refl k U : boxeq k U U.
Proof. destruct k; [apply teq_refl|by left]. Qed.

Lemma boxeq_trans k U U' U'' : boxeq k U U' → boxeq k U' U'' → boxeq k U U''.
Proof.
  destruct k; simpl; [apply teq_trans|].
  intros [<-|(H1 & HU & HU')] [<-|(H2 & HU2 & HU'')]; auto.
  right. split_and!; [by eapply teq_trans|done|done].
Qed.

Lemma skle_refl T : skle T T.
Proof.
  induction T.
  - constructor.
  - constructor; auto using fle_refl.
  - by constructor.
  - by constructor.
  - constructor; [apply fle_refl|apply teq_refl].
  - constructor; [apply ssub_refl|apply fle_refl].
  - by constructor.
  - by apply skl_allp.
  - apply skl_alls; [done|apply allsub_ok_refl].
  - apply skl_imp; [done|apply fle_refl].
  - by apply skl_and.
Qed.

(** [teq] is [skle] both ways. *)
Lemma teq_skle_both A : ∀ B, teq A B → skle A B ∧ skle B A.
Proof.
  induction A as [|ub lb c A1 IH1 A2 IH2 a|A1 IH1 A2 IH2|A1 IH1 A2 IH2|ub c A1 IH1|s x a m|n A1 IH1|n A1 IH1|k A1 IH1|lb C A1 IH1 ac|lb C A1 IH1];
    intros [|ub' lb' c' B1 B2 a'|B1 B2|B1 B2|ub' c' B1|s' x' a' m'|n' B1|n' B1|k' B1|lb' C' B1 ac'|lb' C' B1] H;
    unfold teq in H; simpl in H; try done.
  - split; constructor.
  - destruct H as (-> & -> & -> & -> & H1 & H2).
    destruct (IH1 _ H1), (IH2 _ H2). split; constructor; auto using fle_refl.
  - destruct H as [H1 H2]. destruct (IH1 _ H1), (IH2 _ H2). split; constructor; auto.
  - destruct H as [H1 H2]. destruct (IH1 _ H1), (IH2 _ H2). split; constructor; auto.
  - destruct H as (-> & -> & H). split; constructor; try apply fle_refl; [done|by apply teq_sym].
  - destruct H as (-> & -> & -> & H). split; constructor; auto using fle_refl, sequiv_ssub, sequiv_sym.
  - destruct H as (-> & H). destruct (IH1 _ H). split; by apply skl_exp.
  - destruct H as (-> & H). destruct (IH1 _ H). split; by apply skl_allp.
  - destruct H as (-> & H). destruct k'.
    + destruct (IH1 _ H). split; apply skl_alls; auto; by left.
    + subst. split; apply skle_refl.
  - destruct H as (-> & -> & -> & H). destruct (IH1 _ H). split; apply skl_imp; auto using fle_refl.
  - destruct H as (-> & -> & H). destruct (IH1 _ H). split; by apply skl_and.
Qed.

Lemma teq_skle A B : teq A B → skle A B.
Proof. intros H. exact (proj1 (teq_skle_both A B H)). Qed.

(** The size of a type, kept by session instantiation. *)
Fixpoint tsz (T : ty) : nat :=
  match T with
  | TUnit | TSess _ _ _ _ => 1
  | TLolli _ _ _ T1 U _ | TProd T1 U | TSum T1 U => S (tsz T1 + tsz U)
  | TBox _ _ U | TExP _ U | TAllP _ U | TAllS _ U | TImp _ _ U _ | TAnd _ _ U => S (tsz U)
  end.

Lemma tsz_sinst σ T : tsz (sinst_ty σ T) = tsz T.
Proof. revert σ. induction T; intros σ; simpl; auto. Qed.

Lemma teq_box_l ub c U T : teq (TBox ub c U) T → ∃ U', T = TBox ub c U' ∧ teq U U'.
Proof. destruct T; simpl; try done. intros (-> & -> & H). eauto. Qed.

Lemma allsub_ok_trans k T U V : allsub_ok k T U → allsub_ok k U V → allsub_ok k T V.
Proof.
  intros [->|[->|[(H1 & HT & HU)|H1]]] H2; [by left|done| |].
  - destruct H2 as [->|[->|[(H2 & _ & HV)|H2]]]; [by left|right; right; left; done| |].
    + right. right. left. split_and!; [by eapply teq_trans|done|done].
    + right. right. right. destruct U as [| | | |ub c U0| | | | | |]; try done.
      destruct (teq_box_l _ _ _ _ (teq_sym _ _ H1)) as (U1 & -> & HU1).
      destruct V as [| | | |ub' c' U2| | | | | |]; try done. destruct H2 as [<- H2]. simpl. split; [done|].
      simpl in HT, HU. right. split_and!; [|done|].
      * destruct H2 as [<-|(H2 & _ & _)]; [by apply teq_sym|]. eapply teq_trans; [apply teq_sym; exact HU1|done].
      * by destruct H2 as [<-|(_ & _ & ?)].
  - destruct H2 as [->|[->|[(H2 & HU & HV)|H2]]]; [by left|right; right; right; done| |].
    + right. right. right. destruct T as [| | | |ub c U0| | | | | |]; try done.
      destruct U as [| | | |ub1 c1 U1| | | | | |]; try done.
      destruct (teq_box_l _ _ _ _ H2) as (U2 & -> & HU2). destruct H1 as [<- H1]. simpl. split; [done|].
      simpl in HU, HV. right. split_and!; [|by destruct H1 as [<-|(_ & ? & _)]|done].
      destruct H1 as [<-|(H1 & _ & _)]; [done|by eapply teq_trans].
    + right. right. right. destruct T as [| | | |ub c U0| | | | | |]; try done.
      destruct U as [| | | |ub1 c1 U1| | | | | |]; try done. destruct V as [| | | |ub2 c2 U2| | | | | |]; try done.
      destruct H1 as [<- H1], H2 as [<- H2]. simpl. split; [done|].
      destruct H1 as [<-|(H1 & HcA & HcB)]; [done|].
      destruct H2 as [<-|(H2 & HcC & HcD)]; [right; auto|]. right. split_and!; [by eapply teq_trans|done|done].
Qed.

(** Session instances keep [skle] on the bodies of two ∀ types that
    [allsub_ok] relates. *)
Lemma allsub_skle_sinst k T T' ss : length ss = k → sinsts (Some tt) ss →
  skle T T' → allsub_ok k T T' → skle (sinst_ty (slist ss) T) (sinst_ty (slist ss) T').
Proof.
  intros Hl [[Hc _] _] H [->|[->|[(He & HT & HT')|Hb]]].
  - destruct ss; [|done]. rewrite !(proj1 sinst_id_mut _ (slist [])); [exact H| |];
      intros a; unfold slist; simpl; by rewrite Nat.sub_0_r.
  - apply skle_refl.
  - apply teq_skle. apply teq_sinst; [|done|done|done]. apply scontr_slist, Hc.
  - destruct T as [| | | |ub c U| | | | | |], T' as [| | | |ub' c' U'| | | | | |]; try done.
    destruct Hb as [<- HU]. inversion H; subst. simpl. constructor; [done|].
    destruct HU as [<-|(HU0 & HcA & HcB)]; [apply teq_refl|]. apply teq_sinst; [apply scontr_slist, Hc|done|done|done].
Qed.

Lemma skle_alls_l k T0 T :
  skle (TAllS k T0) T →
  (∃ T0', T = TAllS k T0' ∧ skle T0 T0' ∧ allsub_ok k T0 T0') ∨
  (∃ ss, length ss = k ∧ sinsts (Some tt) ss ∧ skle (sinst_ty (slist ss) T0) T).
Proof. inversion 1; subst; [left|right]; eauto 10. Qed.

Lemma skle_imp_l lb C T0 a T :
  skle (TImp lb C T0 a) T →
  (∃ T0' a', T = TImp lb C T0' a' ∧ skle T0 T0' ∧ fle a' a) ∨ skle T0 T.
Proof. inversion 1; subst; [left|right]; eauto 10. Qed.

Lemma skle_allp_l n T0 T : skle (TAllP n T0) T → ∃ T0', T = TAllP n T0' ∧ skle T0 T0'.
Proof. inversion 1; subst. eauto. Qed.

Lemma skle_trans_n n : ∀ U, tsz U < n → ∀ T V, skle T U → skle U V → skle T V.
Proof.
  induction n as [|n IHn]; intros U HU T V H1; [lia|]. revert V HU.
  induction H1 as [|ub lb c T1 U1 a c' T1' U1' a' Hc Ha H11 _ H12 _|T1 U1 T1' U1' H11 _ H12 _
    |T1 U1 T1' U1' H11 _ H12 _|ub c U1 U1' c' Hc Hq|s s' x a a' m Hs Ha|n0 T1 T1' H1 _
    |n0 T1 T1' H1 _|k T1 T1' H1 _ Hok|lb C T1 T1' a a' H1 _ Ha
    |k T1 ss T' Hl Hs H1 IH|lb C T1 a T' H1 IH|lb C T1 T1' H1 _]; intros V HU H2; simpl in HU.
  - inversion H2; subst. constructor.
  - inversion H2; subst. constructor; [by eapply fle_trans|by eapply fle_trans| |].
    + eapply (IHn T1'); [lia|done|done].
    + eapply (IHn U1'); [lia|done|done].
  - inversion H2; subst. constructor; [eapply (IHn T1')|eapply (IHn U1')]; first [lia|done].
  - inversion H2; subst. constructor; [eapply (IHn T1')|eapply (IHn U1')]; first [lia|done].
  - inversion H2; subst. constructor; [by eapply fle_trans|by eapply teq_trans].
  - inversion H2; subst. constructor; [by eapply ssub_trans|by eapply fle_trans].
  - inversion H2; subst. constructor. eapply (IHn T1'); [lia|done|done].
  - apply skle_allp_l in H2 as (T2 & -> & H21). constructor. eapply (IHn T1'); [lia|done|done].
  - apply skle_alls_l in H2 as [(T2 & -> & H21 & Hok2)|(ss & Hl & Hs & Hx)].
    + constructor; [eapply (IHn T1'); [lia|done|done]|by eapply allsub_ok_trans].
    + apply (skl_insts _ _ ss); [exact Hl|exact Hs|].
      eapply (IHn (sinst_ty (slist ss) T1')); [rewrite tsz_sinst; lia| |exact Hx].
      eapply allsub_skle_sinst; [exact Hl|exact Hs|done|done].
  - apply skle_imp_l in H2 as [(T2 & a2 & -> & H21 & Ha2)|Hx].
    + constructor; [eapply (IHn T1'); [lia|done|done]|by eapply fle_trans].
    + apply skl_instc. eapply (IHn T1'); [lia|done|done].
  - eapply skl_insts; [done|done|]. by apply IH.
  - apply skl_instc. by apply IH.
  - inversion H2; subst. constructor. eapply (IHn T1'); [lia|done|done].
Qed.

Lemma skle_trans T U V : skle T U → skle U V → skle T V.
Proof. apply (skle_trans_n (S (tsz U))). lia. Qed.

Lemma allsub_ok_skel k T T' : allsub_ok k T T' → allsub_ok k (skel T) (skel T').
Proof.
  apply (allsub_ok_map skel (λ _, None) id);
    [intros; by apply eqT_skel|intros; by rewrite tcontr_skel|intros; reflexivity].
Qed.

(** Credits that fall ([crT]) are a step of [skle] on skeletons. *)
Lemma crT_skle T : ∀ U, crT T U → skle (skel T) (skel U).
Proof.
  induction T as [|ub lb c T1 IH1 T2 IH2 a|T1 IH1 T2 IH2|T1 IH1 T2 IH2|ub c T1 IH1|s x a m|n T1 IH1|n T1 IH1|k T1 IH1|lb C T1 IH1 ac|lb C T1 IH1];
    intros [|ub' lb' c' U1 U2 a'|U1 U2|U1 U2|ub' c' U1|s' x' a' m'|n' U1|n' U1|k' U1|lb' C' U1 ac'|lb' C' U1] H;
    simpl in H; try contradiction.
  all: simpl.
  all: solve
    [ constructor
    | destruct H as (-> & -> & -> & Ha & H1 & H2); constructor;
        [apply fle_refl|exact Ha|exact (proj2 (teq_skle_both _ _ (eqT_skel _ _ _ H1)))|exact (teq_skle _ _ (eqT_skel _ _ _ H2))]
    | destruct H as [H1 H2]; constructor; auto
    | destruct H as (Hx & Ha & Hm & Hs); subst; constructor; [by apply sequiv_ssub|done]
    | destruct H as (-> & H); by apply IH1
    | destruct H as (-> & -> & H); by apply IH1
    | exact (teq_skle _ _ (eqT_skel _ (TBox _ _ _) (TBox _ _ _) H))
    | exact (teq_skle _ _ (eqT_skel _ (TAllP _ _) (TAllP _ _) H))
    | exact (teq_skle _ _ (eqT_skel _ (TAllS _ _) (TAllS _ _) H))
    | exact (teq_skle _ _ (eqT_skel _ (TImp _ _ _ _) (TImp _ _ _ _) H)) ].
Qed.

Lemma tage_skle c T T' : tage c T T' → skle T T'.
Proof.
  induction 1; try solve [constructor; auto using fsub_le, fle_refl, ssub_refl, skle_refl, teq_refl];
    try apply skle_refl.
  all: try (apply skl_imp; [apply skle_refl|apply fsub_le]).
  all: try (apply skl_alls; [assumption|];
    match goal with Hk : _ = 0 ∨ _ |- _ => destruct Hk as [-> | ->]; [by left|right; by left] end).
Qed.

Lemma tage_skel c T T' : tage c T T' → tage c (skel T) (skel T').
Proof.
  induction 1; simpl.
  - apply age_free. by apply tfree_skel.
  - by apply age_sess.
  - by apply age_idle.
  - by apply age_arr.
  - by apply age_prod.
  - by apply age_sum.
  - done.
  - done.
  - apply age_alls; [done|]. match goal with Hk : _ = 0 ∨ _ |- _ => destruct Hk as [-> | ->]; [by left|by right] end.
  - apply age_imp; [by destruct lb|done].
  - done.
Qed.

(** *** Views of [skle] *)

Lemma skle_sess_l s x a m T :
  skle (TSess s x a m) T → ∃ s' a', T = TSess s' x a' m ∧ ssub s s' ∧ fle a' a.
Proof. inversion 1; subst. eauto. Qed.

Lemma skle_sess_r s' x a' m T :
  skle T (TSess s' x a' m) → ¬ is_all T → ∃ s a, T = TSess s x a m ∧ ssub s s' ∧ fle a' a.
Proof. intros H Hn. inversion H; subst; try (exfalso; by apply Hn); eauto. Qed.

Lemma skle_prod_l T1 U T :
  skle (TProd T1 U) T → ∃ T1' U', T = TProd T1' U' ∧ skle T1 T1' ∧ skle U U'.
Proof. inversion 1; subst. eauto. Qed.

Lemma skle_prod_r T1' U' T :
  skle T (TProd T1' U') → ¬ is_all T → ∃ T1 U, T = TProd T1 U ∧ skle T1 T1' ∧ skle U U'.
Proof. intros H Hn. inversion H; subst; try (exfalso; by apply Hn); eauto. Qed.

Lemma skle_arr_l ub lb c T1 U a T :
  skle (TLolli ub lb c T1 U a) T → ∃ c' T1' U' a', T = TLolli ub lb c' T1' U' a' ∧
    fle c c' ∧ fle a' a ∧ skle T1' T1 ∧ skle U U'.
Proof. inversion 1; subst. eauto 10. Qed.

Lemma skle_arr_r ub lb c' T1' U' a' T :
  skle T (TLolli ub lb c' T1' U' a') → ¬ is_all T → ∃ c T1 U a, T = TLolli ub lb c T1 U a ∧
    fle c c' ∧ fle a' a ∧ skle T1' T1 ∧ skle U U'.
Proof. intros H Hn. inversion H; subst; try (exfalso; by apply Hn); eauto 10. Qed.

Lemma skle_box_l ub c U T :
  skle (TBox ub c U) T → ∃ c' U', T = TBox ub c' U' ∧ fle c c' ∧ teq U U'.
Proof. inversion 1; subst. eauto. Qed.

Lemma skle_box_r ub c' U' T :
  skle T (TBox ub c' U') → ¬ is_all T → ∃ c U, T = TBox ub c U ∧ fle c c' ∧ teq U U'.
Proof. intros H Hn. inversion H; subst; try (exfalso; by apply Hn); eauto. Qed.


Lemma skle_unit_r T : skle T TUnit → ¬ is_all T → T = TUnit.
Proof. intros H Hn. inversion H; subst; try (exfalso; by apply Hn); done. Qed.

(** ** Skeletons of contexts *)

Definition lskel (Δ : lenv) : lenv := fmap (M:=option) skel <$> Δ.

Lemma lskel_lookup Δ i : lskel Δ !! i = fmap (M:=option) skel <$> Δ !! i.
Proof. unfold lskel. by rewrite list_lookup_fmap. Qed.

Lemma lskel_pinst σ Δ : lskel (lenv_pinst σ Δ) = lskel Δ.
Proof. induction Δ as [|[T|] Δ IH]; simpl; [done| |by f_equal]. by rewrite skel_pinst, IH. Qed.

Lemma lenv_only_skel Δ x T : lenv_only Δ x T → lenv_only (lskel Δ) x (skel T).
Proof.
  intros [Hx Hy]. split; [by rewrite lskel_lookup, Hx|].
  intros y σ' Hne Hσ. rewrite lskel_lookup in Hσ.
  destruct (Δ !! y) as [[U|]|] eqn:E; simplify_eq/=. apply unlimited_skel. exact (Hy y U Hne E).
Qed.

Lemma lenv_split_skel Δ Δ1 Δ2 : lenv_split Δ Δ1 Δ2 → lenv_split (lskel Δ) (lskel Δ1) (lskel Δ2).
Proof.
  induction 1 as [|? ? ? _ IH|T ? ? ? _ IH|T ? ? ? _ IH|U ? ? ? HU _ IH];
    simpl; constructor; try done. by apply unlimited_skel.
Qed.

Lemma lenv_unl_skel Δ : lenv_unl Δ → lenv_unl (lskel Δ).
Proof.
  intros H o Ho. unfold lskel in Ho. apply list_elem_of_fmap in Ho as (o' & -> & Ho').
  destruct (H o' Ho') as [->|(U & -> & HU)]; [by left|right].
  eexists _. split; [done|]. by apply unlimited_skel.
Qed.

Lemma lage_skel c Δ Δ' : lage c Δ Δ' → lage c (lskel Δ) (lskel Δ').
Proof. induction 1; simpl; constructor; auto using tage_skel. Qed.

Lemma skel_ex_open T0 m C T : ex_open T0 m C T → skel T0 = skel T.
Proof. by destruct 1. Qed.

Lemma lskel_insert_ex Δ i T0 m C T :
  Δ !! i = Some (Some T0) → ex_open T0 m C T →
  lskel (<[i := Some T]> (lenv_pinst (pshift m) Δ)) = lskel Δ.
Proof.
  intros Hi Ho. unfold lskel at 1. rewrite list_fmap_insert. fold (lskel (lenv_pinst (pshift m) Δ)).
  rewrite lskel_pinst. apply list_insert_id. rewrite lskel_lookup, Hi. simpl. by rewrite (skel_ex_open _ _ _ _ Ho).
Qed.

(** ** The skeleton judgment *)

Inductive sktyped (N : mode) : lenv → expr → ty → fuel → Prop :=
  | sk_unit Δ : lenv_unl Δ → sktyped N Δ EUnit TUnit (Some 0)
  | sk_var Δ x T : lenv_only Δ x T → sktyped N Δ (Var x) T (Some 0)
  | sk_chan Δ o S a m : lenv_unl Δ → sktyped N Δ (Chan o) (TSess S pd a m) (Some 0)
  | sk_abs Δ Δh e T U c a :
      lage a Δ Δh → sktyped N (Some T :: Δh) e U c →
      sktyped N Δ (Lam e) (TLolli UNone LNone c T U a) (Some 0)
  | sk_app Δ Δ1 Δ2 Δ2' e1 e2 c T U a1 c1 c2 :
      lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e1 (TLolli UNone LNone c T U a1) c1 →
      lage c1 Δ2 Δ2' → sktyped N Δ2' e2 T c2 → fle c2 a1 →
      sktyped N Δ (App e1 e2) U (fadd c1 (fadd c2 c))
  | sk_pair Δ Δ1 Δ2 Δ2' e1 e2 T1 T1' T2 c1 c2 :
      lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e1 T1 c1 → lage c1 Δ2 Δ2' →
      sktyped N Δ2' e2 T2 c2 → tage c2 T1 T1' →
      sktyped N Δ (Pair e1 e2) (TProd T1' T2) (fadd c1 c2)
  | sk_letu Δ Δ1 Δ2 Δ2' e1 e2 T c1 c2 :
      lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e1 TUnit c1 → lage c1 Δ2 Δ2' →
      sktyped N Δ2' e2 T c2 → sktyped N Δ (LetU e1 e2) T (fadd c1 c2)
  | sk_letp Δ Δ1 Δ2 Δ2' e1 e2 T1 T2 T c1 c2 :
      lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e1 (TProd T1 T2) c1 → lage c1 Δ2 Δ2' →
      sktyped N (Some T2 :: Some T1 :: Δ2') e2 T c2 → sktyped N Δ (LetP e1 e2) T (fadd c1 c2)
  | sk_inj (i : bool) Δ e T U c :
      sktyped N Δ e (if i then U else T) c → sktyped N Δ (Inj i e) (TSum T U) c
  | sk_case Δ Δ1 Δ2 Δ2' e e1 e2 T1 T2 T c0 c1 c2 :
      lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e (TSum T1 T2) c0 → lage c0 Δ2 Δ2' →
      sktyped N (Some T1 :: Δ2') e1 T c1 → sktyped N (Some T2 :: Δ2') e2 T c2 →
      sktyped N Δ (Case e e1 e2) T (fadd c0 (fmax c1 c2))
  | sk_box Δ e c U :
      lenv_unl Δ → sktyped N (None :: Δ) e U c →
      sktyped N Δ (EBox e) (TBox None c U) (Some 0)
  | sk_force Δ e c U c0 :
      sktyped N Δ e (TBox None c U) c0 →
      sktyped N Δ (EForce e) U (fadd c0 (fadd (Some 1) c))
  | sk_send Δ e S0 m T S aS mS Tp Tp' c0 :
      unfoldS S0 = SSeq (SSnd m T) S →
      sktyped N Δ e (TProd Tp (TSess S0 pd aS mS)) c0 →
      tage (Some 1) Tp Tp' → skle Tp' (skel T) →
      sktyped N Δ (ESend e) (TSess S pd mS.1 mS) (fadd c0 (Some 1))
  | sk_recv Δ e S0 m T S a mS c0 :
      unfoldS S0 = SSeq (SRcv m T) S →
      sktyped N Δ e (TSess S0 pd a mS) c0 →
      sktyped N Δ (ERecv e) (TProd (skel T) (TSess S pd mS.1 mS)) (fadd c0 (Some 1))
  | sk_close Δ e S0 a mS c0 :
      unfoldS S0 = SEnd → sktyped N Δ e (TSess S0 pd a mS) c0 →
      sktyped N Δ (EClose e) TUnit (fadd c0 (Some 1))
  | sk_select (i : bool) Δ e S0 S1 S2 a mS c0 :
      unfoldS S0 = SPlus S1 S2 → sktyped N Δ e (TSess S0 pd a mS) c0 →
      sktyped N Δ (ESel i e) (TSess (if i then S2 else S1) pd mS.1 mS) (fadd c0 (Some 1))
  | sk_branch Δ e S0 S1 S2 a mS c0 :
      unfoldS S0 = SWith S1 S2 → sktyped N Δ e (TSess S0 pd a mS) c0 →
      sktyped N Δ (EBra e) (TSum (TSess S1 pd mS.1 mS) (TSess S2 pd mS.1 mS)) (fadd c0 (Some 1))
  | sk_link Δ e S a1 m1 a2 m2 c0 :
      sktyped N Δ e (TProd (TSess S pd a1 m1) (TSess (dual S) pd a2 m2)) c0 →
      tlink a1 m2 → tlink a2 m1 → sktyped N Δ (ELink e) TUnit c0
  | sk_discard Δ e S0 a mS c0 :
      idle S0 → sktyped N Δ e (TSess S0 pd a mS) c0 → sktyped N Δ (EDiscard e) TUnit c0
  | sk_spawn Δ e c' a c0 :
      sktyped N Δ e (TLolli UNone LNone c' TUnit TUnit a) c0 → sktyped N Δ (ESpawn e) TUnit c0
  | sk_new Δ S m1 m2 :
      lenv_unl Δ → tpair m1 m2 → tfin N m1 → tfin N m2 →
      sktyped N Δ ENew (TProd (TSess S pd m1.1 m1) (TSess (dual S) pd m2.1 m2)) (Some 0)
  | sk_sub Δ e T T' c c' :
      sktyped N Δ e T c → skle T T' → fle c c' → sktyped N Δ e T' c'
  | sk_gens Δ e k T c :
      is_abs e →
      (∀ ss, length ss = k → sinsts N ss → sktyped N Δ e (sinst_ty (slist ss) T) c) →
      sktyped N Δ e (TAllS k T) c
  | sk_genc Δ Δh e lb T a c :
      is_abs e → lage a Δ Δh → sktyped N Δh e T c → sktyped N Δ e (TImp lb bcs0 T a) c
  | sk_rec Δ e T c :
      lenv_unl Δ → sktyped N (Some T :: Δ) (EBox (rename S e)) T c →
      sktyped N Δ (EBox e) T c.

(** ** Erasure *)

Theorem typed_skel W N Θ Γ Δ F e T c :
  typed W N Θ Γ Δ F e T c → sktyped N (lskel Δ) e (skel T) c.
Proof.
  induction 1; simpl.
  - by apply sk_unit, lenv_unl_skel.
  - by apply sk_var, lenv_only_skel.
  - by apply sk_chan, lenv_unl_skel.
  - eapply sk_abs; [by apply lage_skel|eapply sk_sub; [exact IHtyped|apply skle_refl|done]].
  - eapply sk_app; [by apply lenv_split_skel|exact IHtyped1|by apply lage_skel| |done].
    eapply sk_sub; [exact IHtyped2|by apply crT_skle|apply fle_refl].
  - eapply sk_pair; [by apply lenv_split_skel|exact IHtyped1|by apply lage_skel|exact IHtyped2|by apply tage_skel].
  - eapply sk_letu; [by apply lenv_split_skel|exact IHtyped1|by apply lage_skel|exact IHtyped2].
  - eapply sk_letp; [by apply lenv_split_skel|exact IHtyped1|by apply lage_skel|exact IHtyped2].
  - apply sk_inj. by destruct i.
  - eapply sk_case; [by apply lenv_split_skel|exact IHtyped1|by apply lage_skel|exact IHtyped2|exact IHtyped3].
  - apply sk_box; [by apply lenv_unl_skel|eapply sk_sub; [exact IHtyped|apply skle_refl|done]].
  - by eapply sk_force.
  - eapply sk_send; [done|exact IHtyped|by apply tage_skel|].
    rewrite <-(skel_payload m T x). by apply crT_skle.
  - rewrite skel_payload. by eapply sk_recv.
  - by eapply sk_close.
  - by eapply sk_select.
  - by eapply sk_branch.
  - simpl in IHtyped. eapply sk_link; [exact IHtyped|done|done].
  - by eapply sk_discard.
  - simpl in IHtyped. eapply sk_spawn. exact IHtyped.
  - apply sk_new; [by apply lenv_unl_skel|done..].
  - apply sk_new; [by apply lenv_unl_skel|done..].
  - eapply sk_sub; [exact IHtyped|by apply teq_skle, eqT_skel|apply fle_refl].
  - rewrite skel_ty_inst in IHtyped. exact IHtyped.
  - rewrite (lskel_insert_ex _ _ _ _ _ _ H H0), skel_pinst in IHtyped. exact IHtyped.
  - rewrite skel_ty_inst. exact IHtyped.
  - rewrite skel_sinst. eapply sk_sub; [exact IHtyped| |apply fle_refl].
    eapply skl_insts; [done| |apply skle_refl]. split; [exact (proj1 H0)|done].
  - eapply sk_sub; [exact IHtyped|apply skl_instc, skle_refl|apply fle_refl].
  - rewrite lskel_pinst in IHtyped. exact IHtyped.
  - apply sk_gens; [done|]. intros ss Hl Hs. specialize (H2 ss Hl Hs).
    rewrite skel_sinst in H2. exact H2.
  - eapply sk_genc; [done|by apply lage_skel|]. rewrite lskel_pinst in IHtyped. exact IHtyped.
  - apply sk_rec; [by apply lenv_unl_skel|exact IHtyped].
  - exact IHtyped.
Qed.

(** ** Linearity: an entry that is not unlimited occurs *)

Fixpoint occurs (i : nat) (e : expr) : bool :=
  match e with
  | Var x => Nat.eqb x i
  | EUnit | Chan _ | ENew => false
  | Lam e | EBox e => occurs (S i) e
  | App e1 e2 | Pair e1 e2 | LetU e1 e2 => occurs i e1 || occurs i e2
  | LetP e1 e2 => occurs i e1 || occurs (S (S i)) e2
  | Inj _ e | Op _ e => occurs i e
  | Case e e1 e2 => occurs i e || occurs (S i) e1 || occurs (S i) e2
  end.

Lemma lenv_unl_lin Δ i T : lenv_unl Δ → Δ !! i = Some (Some T) → ¬ unlimited T → False.
Proof.
  intros H Hi HT. destruct (H (Some T)) as [?|(U & [= <-] & HU)]; [|done|done].
  by eapply list_elem_of_lookup_2.
Qed.

Lemma split_lin Δ Δ1 Δ2 i T : lenv_split Δ Δ1 Δ2 → Δ !! i = Some (Some T) → ¬ unlimited T →
  (Δ1 !! i = Some (Some T) ∧ Δ2 !! i = Some None) ∨ (Δ1 !! i = Some None ∧ Δ2 !! i = Some (Some T)).
Proof.
  intros H. revert i. induction H as [|Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|σ Δ Δ1 Δ2 _ IH|U Δ Δ1 Δ2 HU _ IH];
    intros [|i] Hi HT; simpl in *; simplify_eq; auto; exfalso; by apply HT.
Qed.

Lemma lage_lin c Δ Δ' i T : lage c Δ Δ' → Δ !! i = Some (Some T) →
  ∃ T', Δ' !! i = Some (Some T') ∧ tage c T T'.
Proof.
  intros H. revert i. induction H as [|Δ Δ' _ IH|σ σ' Δ Δ' Hs _ IH]; intros [|i] Hi; simpl in *; simplify_eq; eauto.
Qed.

Lemma lage_none c Δ Δ' i : lage c Δ Δ' → Δ !! i = Some None → Δ' !! i = Some None.
Proof.
  intros H. revert i. induction H as [|Δ Δ' _ IH|σ σ' Δ Δ' Hs _ IH]; intros [|i] Hi; simpl in *; simplify_eq; eauto.
Qed.

Lemma tage_lin c T T' : tage c T T' → ¬ unlimited T → ¬ unlimited T'.
Proof. intros H HT HT'. apply HT. by eapply tage_unl_r. Qed.

Local Ltac occ_split j T0 Hi HT :=
  match goal with Hs : lenv_split _ _ _, Ha : lage _ _ _ |- _ =>
    destruct (split_lin _ _ _ j T0 Hs Hi HT) as [[?Hl _]|[_ ?Hr]];
    [|destruct (lage_lin _ _ _ _ _ Ha Hr) as (?T' & ?Hi' & ?Ha')] end.

Theorem sk_occ N Δ e T c : sktyped N Δ e T c →
  ∀ i T0, Δ !! i = Some (Some T0) → ¬ unlimited T0 → occurs i e = true.
Proof.
  induction 1; intros j T0 Hi HT; simpl.
  - exfalso. by eapply lenv_unl_lin.
  - destruct H as [Hx Hy]. destruct (decide (j = x)) as [->|Hne]; [by apply Nat.eqb_refl|].
    exfalso. by apply HT, (Hy j T0).
  - exfalso. by eapply lenv_unl_lin.
  - destruct (lage_lin _ _ _ _ _ H Hi) as (T' & Hi' & Ha). apply (IHsktyped (S j) T'); [done|by eapply tage_lin].
  - apply orb_true_iff. occ_split j T0 Hi HT; [left; by eapply IHsktyped1|right].
    eapply IHsktyped2; [exact Hi'|by eapply tage_lin].
  - apply orb_true_iff. occ_split j T0 Hi HT; [left; by eapply IHsktyped1|right].
    eapply IHsktyped2; [exact Hi'|by eapply tage_lin].
  - apply orb_true_iff. occ_split j T0 Hi HT; [left; by eapply IHsktyped1|right].
    eapply IHsktyped2; [exact Hi'|by eapply tage_lin].
  - apply orb_true_iff. occ_split j T0 Hi HT; [left; by eapply IHsktyped1|right].
    apply (IHsktyped2 (S (S j)) T'); [exact Hi'|by eapply tage_lin].
  - by eapply IHsktyped.
  - apply orb_true_iff. occ_split j T0 Hi HT.
    + left. apply orb_true_iff. left. by eapply IHsktyped1.
    + right. apply (IHsktyped3 (S j) T'); [exact Hi'|by eapply tage_lin].
  - exfalso. by eapply lenv_unl_lin.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - by eapply IHsktyped.
  - exfalso. by eapply lenv_unl_lin.
  - by eapply IHsktyped.
  - destruct (sinsts_exist N k) as (ss & Hl & Hs). by apply (H1 ss Hl Hs j T0).
  - destruct (lage_lin _ _ _ _ _ H0 Hi) as (T' & Hi' & Ha). apply (IHsktyped j T'); [done|by eapply tage_lin].
  - exfalso. by eapply lenv_unl_lin.
Qed.

(** An entry that is not unlimited and does not occur in the first
    operand of a split goes to the second, aged by the cost of the
    first. *)
Lemma pass_r N Δ Δ1 Δ2 Δ2' e1 T1 c1 c i X :
  lenv_split Δ Δ1 Δ2 → sktyped N Δ1 e1 T1 c1 → occurs i e1 = false → lage c Δ2 Δ2' →
  Δ !! i = Some (Some X) → ¬ unlimited X →
  ∃ X', Δ2' !! i = Some (Some X') ∧ tage c X X'.
Proof.
  intros Hs H1 Ho Ha Hi HX. destruct (split_lin _ _ _ _ _ Hs Hi HX) as [[Hl _]|[_ Hr]].
  - exfalso. rewrite (sk_occ _ _ _ _ _ H1 i X Hl HX) in Ho. done.
  - by eapply lage_lin.
Qed.

(** An entry that is not unlimited and does not occur in the second
    operand, typed under [k] more binders, goes to the first. *)
Lemma pass_l N Δ Δ1 Δ2 Δ2' e2 T2 c2 c i X (Δx : lenv) :
  lenv_split Δ Δ1 Δ2 → lage c Δ2 Δ2' → sktyped N (Δx ++ Δ2') e2 T2 c2 →
  occurs (length Δx + i) e2 = false → Δ !! i = Some (Some X) → ¬ unlimited X →
  Δ1 !! i = Some (Some X).
Proof.
  intros Hs Ha H2 Ho Hi HX. destruct (split_lin _ _ _ _ _ Hs Hi HX) as [[Hl _]|[_ Hr]]; [done|].
  exfalso. destruct (lage_lin _ _ _ _ _ Ha Hr) as (X' & Hi' & Hx).
  rewrite (sk_occ _ _ _ _ _ H2 (length Δx + i) X') in Ho; [done| |by eapply tage_lin].
  by rewrite lookup_app_r, Nat.add_comm, Nat.add_sub by lia.
Qed.

(** ** Inversion of the skeleton judgment *)

(** ** Composition of agings *)

Lemma tage_tfree c T T' : tfree T → tage c T T' → T' = T.
Proof.
  intros Hf H. revert Hf. induction H; intros Hf; try done; inversion Hf; subst; try done.
  - by rewrite IHtage1, IHtage2.
  - by rewrite IHtage1, IHtage2.
  - by rewrite IHtage.
  - by rewrite IHtage.
Qed.

Lemma fle_fadd_fsub a b x : fle a x → fle b (fsub x a) → fle (fadd a b) x.
Proof. destruct a, b, x; simpl; lia. Qed.

Lemma fsub_fsub_fadd x a b : fsub (fsub x a) b = fsub x (fadd a b).
Proof. destruct a, b, x; simpl; try done; f_equal; lia. Qed.

Lemma tage_comp a b T T1 T2 : tage a T T1 → tage b T1 T2 → tage (fadd a b) T T2.
Proof.
  intros H1. revert T2. induction H1 as [T Hf|S x c0 mt Hle|S x c0 mt Hi|ub lb c1 T U c0 Hle
    |T1 T2 T1' T2' H1 IH1 H2 IH2|T1 T2 T1' T2' H1 IH1 H2 IH2|n T T' H IH
    |n T T' H IH|k T T' H IH Hok|lb C T c0 Hlb Hle|lb C T T' H IH];
    intros T3 H3.
  - rewrite (tage_tfree _ _ _ Hf H3). by apply age_free.
  - inversion H3; subst.
    + inversion H.
    + rewrite fsub_fsub_fadd. apply age_sess. by apply fle_fadd_fsub.
    + rewrite fsub_fsub_fadd. by apply age_idle.
  - inversion H3; subst; [inversion H| |]; rewrite fsub_fsub_fadd; by apply age_idle.
  - inversion H3; subst; [inversion H|]. rewrite fsub_fsub_fadd. apply age_arr. by apply fle_fadd_fsub.
  - inversion H3; subst.
    + inversion H; subst. apply age_prod; [apply IH1|apply IH2]; apply age_free; assumption.
    + apply age_prod; auto.
  - inversion H3; subst.
    + inversion H; subst. apply age_sum; [apply IH1|apply IH2]; apply age_free; assumption.
    + apply age_sum; auto.
  - inversion H3; subst; [inversion H0|]. apply age_exp. auto.
  - inversion H3; subst.
    + match goal with Hf : tfree (TAllP _ _) |- _ => inversion Hf; subst end.
      apply age_allp, IH, age_free. assumption.
    + apply age_allp. auto.
  - inversion H3; subst.
    + match goal with Hf : tfree (TAllS _ _) |- _ => inversion Hf; subst end.
      apply age_alls; [apply IH, age_free; assumption|done].
    + apply age_alls; [auto|naive_solver].
  - inversion H3; subst; [inversion H; subst; done|]. rewrite fsub_fsub_fadd.
    apply age_imp; [done|by apply fle_fadd_fsub].
  - inversion H3; subst; [inversion H0|]. apply age_and. auto.
Qed.

Lemma lage_comp a b Δ Δ1 Δ2 : lage a Δ Δ1 → lage b Δ1 Δ2 → lage (fadd a b) Δ Δ2.
Proof.
  intros H1. revert Δ2. induction H1; intros Δ3 H3; inversion H3; subst; constructor; eauto using tage_comp.
Qed.

Lemma lage_unl_eq a Δ Δh : lage a Δ Δh → lenv_unl Δh → Δh = Δ.
Proof.
  induction 1 as [|Δ Δ' _ IH|T T' Δ Δ' Ht _ IH]; intros Hu; [done| |].
  - f_equal. apply IH. intros o Ho. apply Hu. by right.
  - assert (lenv_unl Δ') as Hu' by (intros o Ho; apply Hu; by right).
    destruct (Hu (Some T') (list_elem_of_here _ _)) as [?|(U & [= <-] & HU)]; [done|].
    rewrite (IH Hu'). f_equal. f_equal. eapply tage_unl; [exact Ht|]. by eapply tage_unl_r.
Qed.

(** The cost of the box and of the arrow under the leading ∀. *)
Fixpoint boxcost (T : ty) : option fuel :=
  match T with TBox _ c _ => Some c | TAllS _ T0 | TImp _ _ T0 _ => boxcost T0 | _ => None end.
Fixpoint lcost (T : ty) : option fuel :=
  match T with TLolli _ _ c _ _ _ => Some c | TAllS _ T0 | TImp _ _ T0 _ => lcost T0 | _ => None end.

Lemma boxcost_sinst σ T : boxcost (sinst_ty σ T) = boxcost T.
Proof. revert σ. induction T; intros σ; simpl; auto. Qed.
Lemma lcost_sinst σ T : lcost (sinst_ty σ T) = lcost T.
Proof. revert σ. induction T; intros σ; simpl; auto. Qed.

Lemma skle_boxcost T T' : skle T T' → ∀ c, boxcost T = Some c → ∃ c', boxcost T' = Some c' ∧ fle c c'.
Proof.
  induction 1; intros c0 Hc; simpl in *; try discriminate.
  all: first [injection Hc as <-; by eauto | by apply IHskle | apply IHskle; by rewrite boxcost_sinst].
Qed.

Lemma skle_lcost T T' : skle T T' → ∀ c, lcost T = Some c → ∃ c', lcost T' = Some c' ∧ fle c c'.
Proof.
  induction 1; intros c0 Hc; simpl in *; try discriminate.
  all: first [injection Hc as <-; by eauto | by apply IHskle | apply IHskle; by rewrite lcost_sinst].
Qed.

Section sk_inversion.
  Context (N : mode).

  Local Ltac sk_gen_absurd :=
    match goal with H : Is_true (is_abs ?x), He : ?x = _ |- _ => rewrite He in H; destruct H end.

  Lemma sk_var_inv Δ i T c : sktyped N Δ (Var i) T c →
    ∃ T0, Δ !! i = Some (Some T0) ∧ skle T0 T.
  Proof.
    remember (Var i) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. destruct H as [Hx _]. eexists. split; [done|apply skle_refl].
    - destruct (IHsktyped He) as (T0 & Hi & Hl). exists T0. split; [done|by eapply skle_trans].
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  (** A λ under E-Gen: read at any instance below its type that is no ∀.
      The instances satisfy [sinsts N] at the lock-free modes ([HN]). *)
  Lemma sk_abs_inv Δ e T c : sktyped N Δ (Lam e) T c →
    (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
    ∀ T', skle T T' → ¬ is_all T' →
    ∃ Δh T1 U c1 a a', lage a' Δ Δh ∧ sktyped N (Some T1 :: Δh) e U c1 ∧
      skle (TLolli UNone LNone c1 T1 U a) T'.
  Proof.
    intros H HN. remember (Lam e) as e0 eqn:He. induction H; try discriminate; intros Tg HT' Hn.
    - injection He as <-. do 6 eexists. split_and!; [done|done|exact HT'].
    - apply IHsktyped; [done|by eapply skle_trans|done].
    - apply skle_alls_l in HT' as [(T0' & -> & _)|(ss & Hl & Hs & HT'')]; [by destruct Hn|].
      exact (H1 ss Hl (HN ss Hs) He Tg HT'' Hn).
    - apply skle_imp_l in HT' as [(T0' & a' & -> & _)|HT'']; [by destruct Hn|].
      destruct (IHsktyped He Tg HT'' Hn) as (Δh' & T1 & U & c1 & a1 & a2 & Ha & Hb & Hle).
      exists Δh', T1, U, c1, a1, (fadd a a2). split_and!; [by eapply lage_comp|done|done].
  Qed.

  Lemma sk_app_inv Δ e1 e2 T c : sktyped N Δ (App e1 e2) T c →
    ∃ Δ1 Δ2 Δ2' c0 T1 U a1 c1 c2, lenv_split Δ Δ1 Δ2 ∧
      sktyped N Δ1 e1 (TLolli UNone LNone c0 T1 U a1) c1 ∧ lage c1 Δ2 Δ2' ∧
      sktyped N Δ2' e2 T1 c2 ∧ fle c2 a1 ∧ skle U T.
  Proof.
    remember (App e1 e2) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <- <-. do 9 eexists. split_and!; try done. apply skle_refl.
    - destruct (IHsktyped He) as (Δ1 & Δ2 & Δ2' & cz & T1 & U & a1 & c1 & c2 & Hr).
      do 9 eexists. destruct_and! Hr. split_and!; try done. by eapply skle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_pair_inv Δ e1 e2 T c : sktyped N Δ (Pair e1 e2) T c →
    ∃ Δ1 Δ2 Δ2' T1 T1' T2 c1 c2, lenv_split Δ Δ1 Δ2 ∧ sktyped N Δ1 e1 T1 c1 ∧
      lage c1 Δ2 Δ2' ∧ sktyped N Δ2' e2 T2 c2 ∧ tage c2 T1 T1' ∧ skle (TProd T1' T2) T.
  Proof.
    remember (Pair e1 e2) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <- <-. do 8 eexists. split_and!; try done. apply skle_refl.
    - destruct (IHsktyped He) as (Δ1 & Δ2 & Δ2' & T1 & T1' & T2 & c1 & c2 & Hr).
      do 8 eexists. destruct_and! Hr. split_and!; try done. by eapply skle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_letu_inv Δ e1 e2 T c : sktyped N Δ (LetU e1 e2) T c →
    ∃ Δ1 Δ2 Δ2' T' c1 c2, lenv_split Δ Δ1 Δ2 ∧ sktyped N Δ1 e1 TUnit c1 ∧
      lage c1 Δ2 Δ2' ∧ sktyped N Δ2' e2 T' c2 ∧ skle T' T.
  Proof.
    remember (LetU e1 e2) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <- <-. do 6 eexists. split_and!; try done. apply skle_refl.
    - destruct (IHsktyped He) as (Δ1 & Δ2 & Δ2' & Tz & c1 & c2 & Hr).
      do 6 eexists. destruct_and! Hr. split_and!; try done. by eapply skle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_letp_inv Δ e1 e2 T c : sktyped N Δ (LetP e1 e2) T c →
    ∃ Δ1 Δ2 Δ2' T1 T2 T' c1 c2, lenv_split Δ Δ1 Δ2 ∧ sktyped N Δ1 e1 (TProd T1 T2) c1 ∧
      lage c1 Δ2 Δ2' ∧ sktyped N (Some T2 :: Some T1 :: Δ2') e2 T' c2 ∧ skle T' T.
  Proof.
    remember (LetP e1 e2) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <- <-. do 8 eexists. split_and!; try done. apply skle_refl.
    - destruct (IHsktyped He) as (Δ1 & Δ2 & Δ2' & T1 & T2 & Tz & c1 & c2 & Hr).
      do 8 eexists. destruct_and! Hr. split_and!; try done. by eapply skle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  (** A box at a type that some instance turns into a box: E-Box at the
      end of a stack of E-Eqv, the generalizations and E-Rec (2026-12-13,
      split-box). Without E-Rec on the way the body sees no self. The
      first E-Rec on the way fixes the type T1 of the self, the instance
      reaches T1 too, and the body sees the self at T1 behind the selves
      Ts of the later E-Rec, which the body never names. *)
  Lemma sk_box_at Δ e T c : sktyped N Δ (EBox e) T c →
    (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
    ∀ cb' U', skle T (TBox None cb' U') →
    lenv_unl Δ ∧
    ((∃ cb U, sktyped N (None :: Δ) e U cb ∧ fle cb cb' ∧ teq U U') ∨
     (∃ T1 c1 Ts cb U, unlimited T1 ∧ skle T1 (TBox None cb' U') ∧
        sktyped N (Some T1 :: Δ) (EBox (rename S e)) T1 c1 ∧ lenv_unl Ts ∧
        sktyped N (None :: Ts ++ Some T1 :: Δ) (rename (Nat.add (S (length Ts))) e) U cb ∧
        fle cb cb' ∧ teq U U')).
  Proof.
    intros H HN. remember (EBox e) as e0 eqn:He. revert e He.
    induction H; intros e0' He cb' U' Hle; try discriminate.
    - injection He as <-. apply skle_box_l in Hle as (? & ? & [= <- <-] & ? & ?).
      split; [done|]. left. eexists _, _. split_and!; eassumption.
    - apply (IHsktyped _ He). eapply skle_trans; eassumption.
    - apply skle_alls_l in Hle as [(? & ? & _)|(ss & Hl & Hs & Hle')]; [discriminate|].
      match goal with IH : ∀ ss, length ss = _ → sinsts N ss → ∀ e, _ = _ → _ |- _ =>
        exact (IH ss Hl (HN ss Hs) _ He _ _ Hle') end.
    - apply skle_imp_l in Hle as [(? & ? & ? & _)|Hle']; [discriminate|].
      destruct (IHsktyped _ He _ _ Hle') as [Hu Hr].
      match goal with Ha : lage _ _ _ |- _ => pose proof (lage_unl_eq _ _ _ Ha Hu) as E end.
      subst. split; [done|exact Hr].
    - injection He as <-.
      destruct (IHsktyped (rename S e) eq_refl _ _ Hle) as [Hu [(cb & U & Hb & Hc & Hq)|
        (T1 & c1 & Ts & cb & U & Hu1 & Hle1 & Hr1 & HTs & Hb & Hc & Hq)]].
      + assert (unlimited T) as HuT.
        { destruct (Hu (Some T) (list_elem_of_here _ _)) as [?|(U0 & [= <-] & HU0)]; done. }
        split; [done|]. right. exists T, c, [], cb, U.
        split; [exact HuT|]. split; [exact Hle|]. split; [assumption|].
        split; [intros o Ho; by apply elem_of_nil in Ho|]. split; [|split; [exact Hc|exact Hq]].
        erewrite rename_ext; [exact Hb|]. intros x. reflexivity.
      + assert (unlimited T) as HuT.
        { destruct (Hu (Some T) (list_elem_of_here _ _)) as [?|(U0 & [= <-] & HU0)]; done. }
        split; [done|]. right. exists T, c, (Ts ++ [Some T1]), cb, U.
        split; [exact HuT|]. split; [exact Hle|]. split; [assumption|].
        split; [intros o [Ho|Ho%list_elem_of_singleton]%elem_of_app; [by apply HTs|subst o; right; by exists T1]|].
        split; [|split; [exact Hc|exact Hq]].
        rewrite <-app_assoc. simpl. rewrite rename_rename in Hb. rewrite length_app. simpl.
        erewrite rename_ext; [exact Hb|]. intros x. simpl. lia.
  Qed.

  Lemma sk_abs_cost Δ e T c : sktyped N Δ (Lam e) T c →
    ∃ Δh T1 U c1, sktyped N (Some T1 :: Δh) e U c1 ∧ ∃ c', lcost T = Some c' ∧ fle c1 c'.
  Proof.
    remember (Lam e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. exists Δh, T, U, c. split; [done|]. exists c. split; [done|apply fle_refl].
    - destruct (IHsktyped He) as (Δh & T1 & U & c1 & Hb & c'' & Hc & Hle).
      destruct (skle_lcost _ _ H0 _ Hc) as (c3 & Hc3 & Hle3).
      exists Δh, T1, U, c1. split; [done|]. exists c3. split; [done|by eapply fle_trans].
    - destruct (sinsts_exist N k) as (ss & Hl & Hs).
      destruct (H1 ss Hl Hs He) as (Δh' & T1 & U & c1 & Hb & c'' & Hc & Hle).
      exists Δh', T1, U, c1. split; [done|]. exists c''. split; [|done].
      simpl. by rewrite lcost_sinst in Hc.
    - destruct (IHsktyped He) as (Δh' & T1 & U & c1 & Hb & c'' & Hc & Hle).
      exists Δh', T1, U, c1. split; [done|]. exists c''. by split.
  Qed.

  Lemma sk_force_inv Δ e T c : sktyped N Δ (EForce e) T c →
    ∃ cb U c0, sktyped N Δ e (TBox None cb U) c0 ∧ skle U T.
  Proof.
    remember (EForce e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. do 3 eexists. split; [done|apply skle_refl].
    - destruct (IHsktyped He) as (cb & U & cz & Hr). do 3 eexists. destruct_and! Hr.
      split; [done|by eapply skle_trans].
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_send_inv Δ e T c : sktyped N Δ (ESend e) T c →
    ∃ S0 m T0 S aS mS Tp Tp' c0, unfoldS S0 = SSeq (SSnd m T0) S ∧
      sktyped N Δ e (TProd Tp (TSess S0 pd aS mS)) c0 ∧ tage (Some 1) Tp Tp' ∧ skle Tp' (skel T0) ∧
      skle (TSess S pd mS.1 mS) T ∧ fle (fadd c0 (Some 1)) c.
  Proof.
    remember (ESend e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. do 9 eexists. split_and!; try done; [apply skle_refl|apply fle_refl].
    - destruct (IHsktyped He) as (S0 & m & T0 & S & aS & mS & Tp & Tp' & cz & Hr). do 9 eexists.
      destruct_and! Hr. split_and!; try done; [by eapply skle_trans|by eapply fle_trans].
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_recv_inv Δ e T c : sktyped N Δ (ERecv e) T c →
    ∃ S0 m T0 S a mS c0, unfoldS S0 = SSeq (SRcv m T0) S ∧
      sktyped N Δ e (TSess S0 pd a mS) c0 ∧
      skle (TProd (skel T0) (TSess S pd mS.1 mS)) T ∧ fle (fadd c0 (Some 1)) c.
  Proof.
    remember (ERecv e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. do 7 eexists. split_and!; try done; [apply skle_refl|apply fle_refl].
    - destruct (IHsktyped He) as (S0 & m & T0 & S & a & mS & cz & Hr). do 7 eexists.
      destruct_and! Hr. split_and!; try done; [by eapply skle_trans|by eapply fle_trans].
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_close_inv Δ e T c : sktyped N Δ (EClose e) T c →
    ∃ S0 a mS c0, unfoldS S0 = SEnd ∧ sktyped N Δ e (TSess S0 pd a mS) c0 ∧ fle (fadd c0 (Some 1)) c.
  Proof.
    remember (EClose e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. do 4 eexists. split_and!; try done. apply fle_refl.
    - destruct (IHsktyped He) as (S0 & a & mS & cz & Hr). do 4 eexists.
      destruct_and! Hr. split_and!; try done. by eapply fle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_link_inv Δ e T c : sktyped N Δ (ELink e) T c →
    ∃ S a1 m1 a2 m2 c0, sktyped N Δ e (TProd (TSess S pd a1 m1) (TSess (dual S) pd a2 m2)) c0 ∧
      tlink a1 m2 ∧ tlink a2 m1.
  Proof.
    remember (ELink e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. do 6 eexists. split_and!; done.
    - by apply IHsktyped.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_discard_inv Δ e T c : sktyped N Δ (EDiscard e) T c →
    ∃ S0 a mS c0, idle S0 ∧ sktyped N Δ e (TSess S0 pd a mS) c0.
  Proof.
    remember (EDiscard e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. by do 4 eexists.
    - by apply IHsktyped.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_spawn_inv Δ e T c : sktyped N Δ (ESpawn e) T c →
    ∃ c' a c0, sktyped N Δ e (TLolli UNone LNone c' TUnit TUnit a) c0.
  Proof.
    remember (ESpawn e) as e0 eqn:He. induction 1; try discriminate.
    - injection He as <-. by do 3 eexists.
    - by apply IHsktyped.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_new_inv Δ T c : sktyped N Δ ENew T c →
    ∃ S m1 m2, lenv_unl Δ ∧ tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2 ∧
      skle (TProd (TSess S pd m1.1 m1) (TSess (dual S) pd m2.1 m2)) T.
  Proof.
    remember ENew as e0 eqn:He. induction 1; try discriminate.
    - do 3 eexists. split_and!; try done. apply skle_refl.
    - destruct (IHsktyped He) as (S & m1 & m2 & Hr). do 3 eexists. destruct_and! Hr.
      split_and!; try done. by eapply skle_trans.
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.

  Lemma sk_unit_inv Δ T c : sktyped N Δ EUnit T c → lenv_unl Δ ∧ skle TUnit T.
  Proof.
    remember EUnit as e0 eqn:He. induction 1; try discriminate.
    - split; [done|apply skle_refl].
    - destruct (IHsktyped He). split; [done|by eapply skle_trans].
    - sk_gen_absurd.
    - sk_gen_absurd.
  Qed.
End sk_inversion.

(** ** Sessions up to ≈ *)

Lemma sequiv_unfold_snd' s S0 m T S :
  sequiv s S0 → unfoldS S0 = SSeq (SSnd m T) S →
  ∃ T' S', unfoldS s = SSeq (SSnd m T') S' ∧ teq T' T.
Proof.
  intros Hq Hu. apply sequiv_step in Hq. unfold eq_step in Hq. rewrite (hd_of _ _ Hu) in Hq. simpl in Hq.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split; [|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma sequiv_unfold_rcv' s S0 m T S :
  sequiv s S0 → unfoldS S0 = SSeq (SRcv m T) S →
  ∃ T' S', unfoldS s = SSeq (SRcv m T') S' ∧ teq T' T.
Proof.
  intros Hq Hu. apply sequiv_step in Hq. unfold eq_step in Hq. rewrite (hd_of _ _ Hu) in Hq. simpl in Hq.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split; [|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_snd' s S0 m T S :
  ssub s S0 → unfoldS S0 = SSeq (SSnd m T) S →
  ∃ T' S', unfoldS s = SSeq (SSnd m T') S' ∧ crT T T'.
Proof.
  intros Hq Hu. apply ssub_hd in Hq. unfold sub_step in Hq. rewrite (hd_of _ _ Hu) in Hq. simpl in Hq.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split; [|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma ssub_unfold_rcv' s S0 m T S :
  ssub s S0 → unfoldS S0 = SSeq (SRcv m T) S →
  ∃ T' S', unfoldS s = SSeq (SRcv m T') S' ∧ crT T' T.
Proof.
  intros Hq Hu. apply ssub_hd in Hq. unfold sub_step in Hq. rewrite (hd_of _ _ Hu) in Hq. simpl in Hq.
  destruct (hd s) eqn:Hs; simpl in Hq; try done. destruct_and!; subst.
  eexists _, _. split; [|done]. by rewrite unfoldS_unview, Hs.
Qed.

Lemma idle_dual_iff S : idle (dual S) ↔ idle S.
Proof.
  rewrite !idle_hd, hd_dual. destruct (hd S); done.
Qed.

Lemma end_not_idle S : unfoldS S = SEnd → ¬ idle S.
Proof. unfold idle. by intros ->. Qed.

(** Two box results related by [boxeq] stay related at an instance. *)
Lemma boxeq_sinst N k U U' ss : boxeq k U U' → length ss = k → sinsts N ss →
  teq (sinst_ty (slist ss) U) (sinst_ty (slist ss) U').
Proof.
  intros Hb Hl [[Hc _] _]. destruct k as [|k]; simpl in Hb.
  - destruct ss; [|done]. rewrite !(proj1 sinst_id_mut _ (slist [])); [done| |];
      intros a; unfold slist; simpl; by rewrite Nat.sub_0_r.
  - destruct Hb as [->|(Ht & H1 & H2)]; [apply teq_refl|].
    apply teq_sinst; [|done|done|done].
    intros a. unfold slist. destruct (ss !! a) as [s|] eqn:E; [|done].
    eapply Forall_lookup_1 in Hc; [exact Hc|exact E].
Qed.

(** ** Ancestors of an entry

    [anc Δ i X]: the entry i of Δ lies below X in [skle]. An entry of a
    context in a derivation goes back to an entry of each enclosing
    context, through splits, which copy it, and agings, which lower it
    ([anc_split_l], [anc_split_r], [anc_lage]). A use of a variable
    gives an ancestor at its own context ([sk_var_anc]), and [climb]
    walks it out to the context where the variable is bound. *)

Definition anc (Δ : lenv) (i : nat) (X : ty) : Prop := ∃ X0, Δ !! i = Some (Some X0) ∧ skle X0 X.

Lemma anc_le Δ i X Y : anc Δ i X → skle X Y → anc Δ i Y.
Proof. intros (X0 & Hi & Hl) H. exists X0. split; [done|by eapply skle_trans]. Qed.

Lemma split_back_l Δ Δ1 Δ2 i X : lenv_split Δ Δ1 Δ2 → Δ1 !! i = Some (Some X) → Δ !! i = Some (Some X).
Proof.
  intros H. revert i. induction H; intros [|i] Hi; simpl in *; simplify_eq; eauto.
Qed.

Lemma split_back_r Δ Δ1 Δ2 i X : lenv_split Δ Δ1 Δ2 → Δ2 !! i = Some (Some X) → Δ !! i = Some (Some X).
Proof.
  intros H. revert i. induction H; intros [|i] Hi; simpl in *; simplify_eq; eauto.
Qed.

Lemma lage_back c Δ Δ' i X' : lage c Δ Δ' → Δ' !! i = Some (Some X') →
  ∃ X, Δ !! i = Some (Some X) ∧ tage c X X'.
Proof.
  intros H. revert i. induction H as [|Δ Δ' _ IH|σ σ' Δ Δ' Hs _ IH]; intros [|i] Hi; simpl in *; simplify_eq; eauto.
Qed.

Lemma anc_split_l Δ Δ1 Δ2 i X : lenv_split Δ Δ1 Δ2 → anc Δ1 i X → anc Δ i X.
Proof. intros Hs (X0 & Hi & Hl). exists X0. split; [by eapply split_back_l|done]. Qed.

Lemma anc_split_r Δ Δ1 Δ2 i X : lenv_split Δ Δ1 Δ2 → anc Δ2 i X → anc Δ i X.
Proof. intros Hs (X0 & Hi & Hl). exists X0. split; [by eapply split_back_r|done]. Qed.

Lemma anc_lage c Δ Δ' i X : lage c Δ Δ' → anc Δ' i X → anc Δ i X.
Proof.
  intros Ha (X0 & Hi & Hl). destruct (lage_back _ _ _ _ _ Ha Hi) as (X1 & Hi1 & Hx).
  exists X1. split; [done|]. eapply skle_trans; [by eapply tage_skle|done].
Qed.

Lemma anc_cons o Δ i X : anc (o :: Δ) (S i) X → anc Δ i X.
Proof. done. Qed.

Lemma anc_top X0 Δ X : anc (Some X0 :: Δ) 0 X → skle X0 X.
Proof. intros (X1 & [= ->] & Hl). done. Qed.

Lemma sk_var_anc N Δ i T c : sktyped N Δ (Var i) T c → anc Δ i T.
Proof. intros H. by apply sk_var_inv in H. Qed.

Ltac climb1 H :=
  lazymatch type of H with
  | anc ?G _ _ =>
      first
        [ match goal with Hs : lenv_split _ G _ |- _ => apply (anc_split_l _ _ _ _ _ Hs) in H end
        | match goal with Hs : lenv_split _ _ G |- _ => apply (anc_split_r _ _ _ _ _ Hs) in H end
        | match goal with Ha : lage _ _ G |- _ => apply (anc_lage _ _ _ _ _ Ha) in H end
        | lazymatch G with _ :: _ => idtac end;
          lazymatch type of H with anc _ (S _) _ => apply anc_cons in H end ]
  end.

Ltac climb H := repeat climb1 H.

(** [climb_to H G] stops at the context G. *)
Ltac climb_to H G :=
  repeat (lazymatch type of H with anc G _ _ => fail | _ => climb1 H end).

(** ** Views of [teq] and of instances *)

Lemma teq_lolli_l ub lb c A B a U :
  teq (TLolli ub lb c A B a) U → ∃ A' B', U = TLolli ub lb c A' B' a ∧ teq A A' ∧ teq B B'.
Proof.
  intros H. destruct U; simpl in H; try done. destruct H as (-> & -> & -> & -> & HA & HB). eauto.
Qed.

Lemma teq_prod_l A B U : teq (TProd A B) U → ∃ A' B', U = TProd A' B' ∧ teq A A' ∧ teq B B'.
Proof. intros H. destruct U; simpl in H; try done. destruct H as [HA HB]. eauto. Qed.

Lemma teq_sess_l s x a m U : teq (TSess s x a m) U → ∃ s', U = TSess s' x a m ∧ sequiv s s'.
Proof. intros H. destruct U; simpl in H; try done. destruct H as (-> & -> & -> & Hs). eauto. Qed.

Lemma boxeq_teq k U U' : boxeq k U U' → teq U U'.
Proof. destruct k; simpl; [done|]. intros [->|[H _]]; [apply teq_refl|done]. Qed.

Lemma sinst_inv_lolli σ U ub lb c A B a : sinst_ty σ U = TLolli ub lb c A B a →
  ∃ A0 B0, U = TLolli ub lb c A0 B0 a ∧ A = sinst_ty σ A0 ∧ B = sinst_ty σ B0.
Proof. destruct U; simpl; intros H; simplify_eq. eauto. Qed.

Lemma sinst_inv_prod σ U A B : sinst_ty σ U = TProd A B →
  ∃ A0 B0, U = TProd A0 B0 ∧ A = sinst_ty σ A0 ∧ B = sinst_ty σ B0.
Proof. destruct U; simpl; intros H; simplify_eq. eauto. Qed.

Lemma sinst_inv_sess σ U s x a m : sinst_ty σ U = TSess s x a m →
  ∃ s0, U = TSess s0 x a m ∧ s = sinst σ s0.
Proof. destruct U; simpl; intros H; simplify_eq. eauto. Qed.

(** ** The parameter of an arrow under ∀

    [lcore T] is the parameter of the arrow under the leading ∀ of T.
    An arrow above T in [skle] has a parameter below an instance of it,
    and T lies below the arrow at exactly that instance ([skle_lcore]).
    A recursive box is called at an instance of its result ([callbox_gen]). *)
Fixpoint lcore (T : ty) : option ty :=
  match T with
  | TLolli _ _ _ A _ _ => Some A
  | TAllS _ T0 | TImp _ _ T0 _ => lcore T0
  | _ => None
  end.

Lemma lcore_sinst_inv T : ∀ σ A', lcore (sinst_ty σ T) = Some A' →
  ∃ A τ, lcore T = Some A ∧ A' = sinst_ty τ A.
Proof.
  induction T; intros σ A' H; simpl in H; try discriminate.
  all: first
    [ injection H as <-; eexists _, σ; split; reflexivity
    | destruct (IHT _ _ H) as (A & τ & HA & ->); by exists A, τ ].
Qed.

Lemma skle_lcore T T' : skle T T' → ∀ ub lb c A' B' a', T' = TLolli ub lb c A' B' a' →
  ∃ A τ ub2 lb2 c2 B2 a2, lcore T = Some A ∧
    skle T (TLolli ub2 lb2 c2 (sinst_ty τ A) B2 a2) ∧ skle A' (sinst_ty τ A).
Proof.
  induction 1; intros ub0 lb0 c0 A' B' a0 E; try discriminate.
  - injection E; intros; subst. eexists _, SVar, _, _, _, _, _.
    rewrite (proj1 sinst_id_mut _ SVar (λ _, eq_refl)). split_and!; [reflexivity|apply skle_refl|done].
  - destruct (IHskle _ _ _ _ _ _ E) as (A1 & τ1 & ub2 & lb2 & c2 & B2 & a2 & HA1 & Hle & HA').
    apply lcore_sinst_inv in HA1 as (A & τ0 & HA & ->). rewrite sinst_ty_sinst in Hle, HA'.
    exists A, (sinst τ1 ∘ τ0), ub2, lb2, c2, B2, a2. split_and!; [exact HA|by eapply skl_insts|exact HA'].
  - destruct (IHskle _ _ _ _ _ _ E) as (A1 & τ1 & ub2 & lb2 & c2 & B2 & a2 & HA1 & Hle & HA').
    exists A1, τ1, ub2, lb2, c2, B2, a2. split_and!; [exact HA1|by apply skl_instc|exact HA'].
Qed.

Lemma lcore_sinst_some T : ∀ σ, is_Some (lcore T) → is_Some (lcore (sinst_ty σ T)).
Proof. induction T; intros σ [A H]; simpl in *; try discriminate; eauto. Qed.

(** T lies below the arrow of its parameter at some instance. *)
Lemma lcore_inst T : ∀ σ A, lcore T = Some A →
  ∃ τ ub lb c B a, skle (sinst_ty σ T) (TLolli ub lb c (sinst_ty τ A) B a).
Proof.
  induction T; intros σ A0 H; simpl in H; try discriminate.
  - injection H as <-. eexists σ, _, _, _, _, _. simpl. apply skle_refl.
  - destruct (IHT (sinst (slist (repeat SEnd k)) ∘ Nat.iter k sty_up σ) A0 H)
      as (τ & ub & lb' & c & B & a' & Hle).
    exists τ, ub, lb', c, B, a'. simpl. eapply skl_insts; [apply repeat_length|apply sinsts_repeat_end|].
    by rewrite sinst_ty_sinst.
  - destruct (IHT σ A0 H) as (τ & ub & lb' & c & B & a' & Hle).
    exists τ, ub, lb', c, B, a'. simpl. by apply skl_instc.
Qed.

Lemma skle_lcore_some T T' : skle T T' → is_Some (lcore T) → is_Some (lcore T').
Proof.
  induction 1; intros HS; simpl in *; try done; try (destruct HS; discriminate).
  all: first [by apply IHskle | apply IHskle; by apply lcore_sinst_some].
Qed.

Lemma sk_lam_lcore N Δ e T c : sktyped N Δ (Lam e) T c → is_Some (lcore T).
Proof.
  remember (Lam e) as e0 eqn:He. induction 1; try discriminate.
  - simpl. eauto.
  - eapply skle_lcore_some; [eassumption|by apply IHsktyped].
  - destruct (sinsts_exist N k) as (ss & Hl & Hs).
    destruct (H1 ss Hl Hs He) as [A' HA']. apply lcore_sinst_inv in HA' as (A & τ & HA & _).
    simpl. by exists A.
  - simpl. by apply IHsktyped.
Qed.

(** The box under the leading ∀ᾱ and constraints of a skeleton. *)
Fixpoint bcore (T : ty) : option (fuel * ty) :=
  match T with
  | TBox _ c U => Some (c, U)
  | TAllS _ T0 | TImp _ _ T0 _ => bcore T0
  | _ => None
  end.

Lemma bcore_sinst_inv σ T p : bcore (sinst_ty σ T) = Some p →
  ∃ c U τ, bcore T = Some (c, U) ∧ p = (c, sinst_ty τ U).
Proof.
  revert σ. induction T; intros σ Hb; simpl in Hb; try discriminate.
  all: first
    [ injection Hb as <-; do 3 eexists; split; reflexivity
    | destruct (IHT _ Hb) as (c0 & U0 & τ & HT & ->); do 3 eexists; split; [exact HT|reflexivity] ].
Qed.

(** An instance of a skeleton that turns it into a box reads the box
    under its leading ∀ᾱ and constraints at an instance τ. *)
Lemma callbox_gen T cb' U' :
  skle T (TBox None cb' U') → ∃ c U τ, bcore T = Some (c, U) ∧ fle c cb' ∧ teq (sinst_ty τ U) U'.
Proof.
  remember (TBox None cb' U') as Tb eqn:E. intros H. revert cb' U' E.
  induction H; intros cb0 U0 E; try discriminate.
  - injection E as -> -> ->. eexists _, _, SVar. split_and!; [reflexivity|done|].
    by rewrite (proj1 sinst_id_mut _ SVar (λ _, eq_refl)).
  - destruct (IHskle _ _ E) as (c & U & τ & Hb & Hc & Hq).
    destruct (bcore_sinst_inv _ _ _ Hb) as (c1 & U1 & τ1 & Hb1 & [= -> ->]).
    exists c1, U1, (sinst τ ∘ τ1). split_and!; [exact Hb1|exact Hc|].
    by rewrite <-sinst_ty_sinst.
  - destruct (IHskle _ _ E) as (c & U & τ & Hb & Hc & Hq). exists c, U, τ. by split_and!.
Qed.

(** The instances of the lock-free modes. *)
Lemma sinsts_tt_some n ss : sinsts (Some tt) ss → sinsts (Some n) ss.
Proof. intros [H _]. split; [done|discriminate]. Qed.

(** ** The body of a box at an instance

    [sk_box_body] reads the body of a box at an instance U' of its type
    in one form for both cases of [sk_box_at]. The body is typed at a
    context Γb, at the term renamed by ρ, and at an instance of a core
    UB that agrees with U'. The outer entry i of the box sits at ρ (S i)
    in Γb and the self at ρ 0. The self has a type T1 only behind an
    E-Rec, the first E-Rec on the way fixes it, and UB is the core of T1.
    A box has an instance at the cost of its [bcore] ([sk_box_inst]). *)

Lemma anc_app Ts Γ i X : anc (Ts ++ Γ) (length Ts + i) X ↔ anc Γ i X.
Proof. induction Ts as [|o Ts IH]; simpl; [done|exact IH]. Qed.

Lemma sk_box_body N Δ e T c :
  (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
  sktyped N Δ (EBox e) T c → ∀ cb' U', skle T (TBox None cb' U') →
  lenv_unl Δ ∧ ∃ Γb ρ cb UB τ, sktyped N Γb (rename ρ e) (sinst_ty τ UB) cb ∧ fle cb cb' ∧
    teq (sinst_ty τ UB) U' ∧
    (∀ i X, anc Γb (ρ (S i)) X → anc Δ i X) ∧
    (∀ X, anc Γb (ρ 0) X → ∃ T1 c1 cS, unlimited T1 ∧ bcore T1 = Some (cS, UB) ∧
       skle T1 (TBox None cb' U') ∧ sktyped N (Some T1 :: Δ) (EBox (rename S e)) T1 c1 ∧
       skle T1 X).
Proof.
  intros HN H cb' U' Hle.
  destruct (sk_box_at _ _ _ _ _ H HN _ _ Hle) as [Hu [(cb & U & Hb & Hc & Hq)|
    (T1 & c1 & Ts & cb & U & Hu1 & Hle1 & Hr1 & HTs & Hb & Hc & Hq)]]; (split; [done|]).
  - exists (None :: Δ), id, cb, U', SVar.
    rewrite (proj1 sinst_id_mut _ SVar (λ _, eq_refl)).
    assert (rename id e = e) as ->.
    { rewrite <-(subst_ids (rename id e)), subst_rename. apply subst_ids. }
    split_and!; [|done|apply teq_refl| |].
    + eapply sk_sub; [exact Hb|by apply teq_skle|apply fle_refl].
    + intros i X HX. exact HX.
    + intros X (X0 & HX0 & _). discriminate.
  - destruct (callbox_gen _ _ _ Hle1) as (cS & UB & τ & HB & _ & HqB).
    exists (None :: Ts ++ Some T1 :: Δ), (Nat.add (S (length Ts))), cb, UB, τ.
    split_and!; [|done|done| |].
    + eapply sk_sub; [exact Hb| |apply fle_refl].
      eapply skle_trans; [by apply teq_skle|]. exact (proj2 (teq_skle_both _ _ HqB)).
    + intros i X HX. assert (anc (Ts ++ Some T1 :: Δ) (length Ts + S i) X) as HX' by exact HX.
      apply (proj1 (anc_app Ts _ _ _)) in HX'. exact HX'.
    + intros X HX. assert (anc (Ts ++ Some T1 :: Δ) (length Ts + 0) X) as HX' by exact HX.
      apply (proj1 (anc_app Ts _ _ _)) in HX'. exists T1, c1, cS.
      split_and!; [done|done|done|done|exact (anc_top _ _ _ HX')].
Qed.

(** A box sits at a box type without a bound. *)
Lemma sk_box_ub N Δ e T c :
  (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
  sktyped N Δ (EBox e) T c → ∀ ub cb' U', skle T (TBox ub cb' U') → ub = None.
Proof.
  intros HN H. remember (EBox e) as e0 eqn:He. revert e He.
  induction H; intros e0' He ub' cb' U' Hle; try discriminate.
  - apply skle_box_l in Hle as (? & ? & E & _). by injection E.
  - eapply IHsktyped; [exact He|]. eapply skle_trans; eassumption.
  - apply skle_alls_l in Hle as [(? & ? & _)|(ss & Hl & Hs & Hle')]; [discriminate|].
    match goal with IH : ∀ ss, length ss = _ → sinsts N ss → ∀ e, _ = _ → _ |- _ =>
      exact (IH ss Hl (HN ss Hs) _ He _ _ _ Hle') end.
  - apply skle_imp_l in Hle as [(? & ? & ? & _)|Hle']; [discriminate|].
    exact (IHsktyped _ He _ _ _ Hle').
  - injection He as <-. exact (IHsktyped _ eq_refl _ _ _ Hle).
Qed.

Lemma bcore_sinst_some T : ∀ σ, is_Some (bcore T) → is_Some (bcore (sinst_ty σ T)).
Proof. induction T; intros σ [p H]; simpl in *; try discriminate; eauto. Qed.

Lemma skle_bcore_some T T' : skle T T' → is_Some (bcore T) → is_Some (bcore T').
Proof.
  induction 1; intros HS; simpl in *; try done; try (destruct HS; discriminate).
  all: first [by apply IHskle | apply IHskle; by apply bcore_sinst_some].
Qed.

Lemma sk_box_bcore N Δ e T c : sktyped N Δ (EBox e) T c → is_Some (bcore T).
Proof.
  intros H. remember (EBox e) as e0 eqn:He. revert e He.
  induction H; intros e0' He; try discriminate.
  - simpl. eauto.
  - eapply skle_bcore_some; [eassumption|by eapply IHsktyped].
  - destruct (sinsts_exist N k) as (ss & Hl & Hs).
    match goal with IH : ∀ ss, length ss = _ → sinsts N ss → ∀ e, _ = _ → _ |- _ =>
      destruct (IH ss Hl Hs _ He) as [p Hp] end.
    apply bcore_sinst_inv in Hp as (c0 & U0 & τ & HT & _). simpl. by exists (c0, U0).
  - simpl. by eapply IHsktyped.
  - injection He as <-. by eapply IHsktyped.
Qed.

Lemma bcore_inst T : ∀ σ c U, bcore T = Some (c, U) →
  ∃ τ ub, skle (sinst_ty σ T) (TBox ub c (sinst_ty τ U)).
Proof.
  induction T; intros σ c0 U0 H; simpl in H; try discriminate.
  all: first
    [ injection H as <- <-; eexists σ, _; simpl; apply skle_refl
    | destruct (IHT (sinst (slist (repeat SEnd k)) ∘ Nat.iter k sty_up σ) _ _ H) as (τ & ub & Hle);
      exists τ, ub; simpl; eapply skl_insts; [apply repeat_length|apply sinsts_repeat_end|];
      by rewrite sinst_ty_sinst
    | destruct (IHT σ _ _ H) as (τ & ub & Hle); exists τ, ub; simpl; by apply skl_instc ].
Qed.

Lemma sk_box_inst N Δ e T c :
  (∀ ss, sinsts (Some tt) ss → sinsts N ss) →
  sktyped N Δ (EBox e) T c →
  ∃ cb U τ, bcore T = Some (cb, U) ∧ skle T (TBox None cb (sinst_ty τ U)).
Proof.
  intros HN H. destruct (sk_box_bcore _ _ _ _ _ H) as [[cb U] HT].
  destruct (bcore_inst T SVar _ _ HT) as (τ & ub & Hle).
  rewrite (proj1 sinst_id_mut _ SVar (λ _, eq_refl)) in Hle.
  pose proof (sk_box_ub _ _ _ _ _ HN H _ _ _ Hle) as ->. by exists cb, U, τ.
Qed.
