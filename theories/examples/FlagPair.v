(** * Two threads that branch on one flag

      fp_case a b z = case z of inl _ ⇒ close a; close b
                              | inr _ ⇒ close b; close a

    Thread A runs [fp_case a b] on its ends a at x and b at y, thread B
    runs [fp_case ā b̄] on the dual ends ā at x̄ and b̄ at ȳ. Both
    branch on a flag that a third party sends them, the same flag to
    both, so in every run they close in the same order and the process
    is deadlock free. Only internal channels are involved, so the process
    relation P asks nothing more than deadlock freedom of it.

    The route through E at the payload type ∗ ⊕ ∗ rejects it. A flag
    received from the environment is any value of V at ∗ ⊕ ∗, so each
    thread must be in E for both flags. A with the flag inl closes a while it holds b and asks
    x ≺ ȳ. B with the flag inr closes b̄ while it holds ā and asks
    ȳ ≺ x. No ranked world holds both, and P-Connect composes the two
    threads at one ranked world.

    - [fp_gate]           : a thread in E at close a; close b with b held
                            asks the point of a below the dual point of b.
    - [fp_unrealizable]   : A and B in E at one ranked world W for both
                            flags contradict the irreflexivity of W.
    - [ptyped_threads]    : every thread of a process derivation is typed
                            at a world below the world of the derivation,
                            with the two ends of a channel at dual points.
    - [fp_df_typed]       : the static system types the closed process of
                            A, B and a sender (2026-12-19, open-split).
                            The flag has the type ∗ + (C ∧ ∗), and the arm
                            that never runs opens its binder by E-Open-And.
                            Until then no bound, annotation or world typed
                            it.

    The theorem plays the part [db_component_unrealizable] played for the
    dispatcher of theories/examples/DataBranch.v, at the end points of
    the redesign. One thread alone is not outside the relation, its two
    arms ask x ≺ ȳ and y ≺ x̄, which one ranked world can hold. *)

From GV Require Export examples.SemBranch.

(** ** The program *)

Definition fp_case (a b : cend) (z : expr) : expr := Case z (cl2 a b) (cl2 b a).

Definition fp_env (a b : cend) (x y : point) : senv := {[a := (SEnd, x)]} ∪ {[b := (SEnd, y)]}.

(** ** Steps *)

Lemma fp_close_step o α e' : tstep (EClose (Chan o)) α e' → α = LSess (SClose o) ∧ e' = EUnit.
Proof. intros Hs. apply op_head_only in Hs; [|done]. by inversion Hs. Qed.

Lemma fp_cl2_step a b α e' :
  tstep (cl2 a b) α e' → α = LSess (SClose a) ∧ e' = LetU EUnit (EClose (Chan b)).
Proof.
  intros Hs. unfold cl2 in Hs.
  change (LetU (EClose (Chan a)) (EClose (Chan b))) with
    (fill_frame (FLetU (EClose (Chan b))) (EClose (Chan a))) in Hs.
  destruct (tstep_fill_inv (FLetU (EClose (Chan b))) (EClose (Chan a)) _ _ I ltac:(intros []) Hs) as (e0 & Hs0 & ->).
  destruct (fp_close_step _ _ _ Hs0) as [-> ->]. done.
Qed.

Lemma fp_cl2_close a b : tstep (cl2 a b) (LSess (SClose a)) (LetU EUnit (EClose (Chan b))).
Proof.
  unfold cl2.
  change (LetU (EClose (Chan a)) (EClose (Chan b))) with
    (fill_frame (FLetU (EClose (Chan b))) (EClose (Chan a))).
  apply (tstep_fill (FLetU _)); [done|apply tstep_head, t_act_close].
Qed.

(** ** The gate of close a; close b *)

Lemma fp_gate κ n W a b x y :
  a ≠ b → Erel κ n W (fp_env a b x y) TUnit ∅ (cl2 a b) → W ⊢ x ≺ y‾.
Proof.
  intros Hab HE.
  assert (¬ irred (cl2 a b)) as Hnr by (intros Hi; exact (Hi _ _ (fp_cl2_close a b))).
  pose proof (Erel_ready κ n W _ TUnit ∅ _ HE Hnr) as Hr.
  assert (stable_t (cl2 a b)) as Hst.
  { intros α e' Hs. destruct (fp_cl2_step _ _ _ _ Hs) as [-> _]. by eexists. }
  destruct (Hr Hst) as [_ [Hl|Hb]].
  { destruct Hl as (os & t' & Hs). destruct (fp_cl2_step _ _ _ _ Hs) as [Heq _]. discriminate. }
  assert (offered_t (fp_env a b x y) (cl2 a b) a) as Ha.
  { split; [unfold fp_env; rewrite dom_union_L, !dom_singleton_L; set_solver|].
    exists (SClose a), (LetU EUnit (EClose (Chan b))). split; [apply fp_cl2_close|simpl; set_solver]. }
  assert (¬ offered_t (fp_env a b x y) (cl2 a b) b) as Hnb.
  { intros (_ & σ & t' & Hs & Hin). destruct (fp_cl2_step _ _ _ _ Hs) as [Heq _].
    injection Heq as ->. simpl in Hin. set_solver. }
  assert (fp_env a b x y !! a = Some (SEnd, x)) as La.
  { unfold fp_env. apply lookup_union_Some_l, lookup_singleton_eq. }
  assert (fp_env a b x y !! b = Some (SEnd, y)) as Lb.
  { unfold fp_env. rewrite lookup_union_r by (by rewrite lookup_singleton_ne).
    apply lookup_singleton_eq. }
  destruct (Hb a SEnd x Ha La) as [H _]. exact (H b SEnd y Lb Hnb ltac:(intros Hi; unfold idle in Hi; simpl in Hi; discriminate)).
Qed.

(** ** One case step *)

Lemma fp_case_E κ n W a b x y (i : bool) :
  Erel κ (oadd n (c_beta κ)) W (fp_env a b x y) TUnit ∅ (fp_case a b (Inj i EUnit)) →
  Erel κ n W (fp_env a b x y) TUnit ∅ (if i then cl2 b a else cl2 a b).
Proof.
  intros HE. unfold fp_case in HE.
  assert (tstep (Case (Inj i EUnit) (cl2 a b) (cl2 b a)) LBeta (if i then cl2 b a else cl2 a b)) as Hs.
  { destruct i; apply tstep_head; constructor; done. }
  pose proof (Erel_step κ _ W W _ TUnit ∅ _ _ _ HE (wext_refl W) Hs) as H. cbn [Eobl_r] in H.
  unfold o_beta, at_cost_E in H.
  destruct (decide (c_beta κ = 0)) as [H0|H0].
  - rewrite H0 in H. exact (proj1 H eq_refl).
  - exact (proj2 H H0 n (ole_refl _)).
Qed.

(** ** No ranked world takes both threads *)

Definition fp_a : cend := EPos "a".
Definition fp_b : cend := EPos "b".

Theorem fp_unrealizable κ n W x y :
  (∀ i, Erel κ (oadd n (c_beta κ)) W (fp_env fp_a fp_b x y) TUnit ∅ (fp_case fp_a fp_b (Inj i EUnit))) →
  (∀ i, Erel κ (oadd n (c_beta κ)) W (fp_env (edual fp_a) (edual fp_b) (x‾) (y‾)) TUnit ∅
           (fp_case (edual fp_a) (edual fp_b) (Inj i EUnit))) →
  False.
Proof.
  intros HA HB.
  pose proof (fp_case_E _ _ _ _ _ _ _ false (HA false)) as HA'. cbn iota in HA'.
  pose proof (fp_case_E _ _ _ _ _ _ _ true (HB true)) as HB'. cbn iota in HB'.
  assert (fp_env (edual fp_a) (edual fp_b) (x‾) (y‾) = fp_env (edual fp_b) (edual fp_a) (y‾) (x‾)) as E.
  { unfold fp_env. apply map_union_comm. apply map_disjoint_singleton_l, lookup_singleton_ne. done. }
  rewrite E in HB'.
  pose proof (fp_gate _ _ _ fp_a fp_b _ _ ltac:(done) HA') as G1.
  pose proof (fp_gate _ _ _ (edual fp_b) (edual fp_a) _ _ ltac:(done) HB') as G2.
  rewrite pt_dual_dual in G2.
  apply (w_lt_irrefl W x). eapply w_lt_trans; [exact G1|exact G2].
Qed.

(** ** The typed form of the program

    The typed form of the program binds the flag. Thread A receives z on
    its end f, closes the continuation, and branches on z. Each arm reads
    its binder before it closes, as in [sbv_thread], because a payload of
    type ∗ is linear in Δ. Thread B does the same on g with the dual
    ends, and a third thread sends inj₁ ∗ on both f̄ and ḡ.

      fpv_case a b z = case z of inl w ⇒ let ∗ = w in close a; close b
                               | inr w ⇒ let ∗ = w in close b; close a
      fpv_thread f a b = let ⟨z, f′⟩ = recv f in let ∗ = close f′ in fpv_case a b z

    E-Case types both arms under one context and one world. At a payload
    whose arms carry no conjunction, A asks x ≺ ȳ and y ≺ x̄, and B asks
    x̄ ≺ y and ȳ ≺ x, so the world holds x ≺ ȳ ≺ x. Since 2026-12-19
    (open-split) the payload of A may be ∗ + ((y ≺ x̄) ∧ ∗), whose second
    arm E-Open-And opens, and the static system types the process
    ([fp_df_typed]). *)

From GV Require Import static.Inversion static.Exact.

Definition fpv_case (a b : cend) (z : expr) : expr :=
  Case z (LetU (Var 0) (cl2 a b)) (LetU (Var 0) (cl2 b a)).

Definition fpv_thread (f a b : cend) : expr :=
  LetP (ERecv (Chan f)) (LetU (EClose (Var 0)) (fpv_case a b (Var 1))).

Definition fp_sender : expr :=
  LetU (EClose (ESend (Pair (Inj false EUnit) (Chan (ENeg "f")))))
       (EClose (ESend (Pair (Inj false EUnit) (Chan (ENeg "g"))))).

Definition fp_A : expr := fpv_thread (EPos "f") (EPos "a") (EPos "b").
Definition fp_B : expr := fpv_thread (EPos "g") (ENeg "a") (ENeg "b").

Definition fp_config : proc :=
  (({["a"]} ∪ {["b"]} ∪ {["f"]} ∪ {["g"]}), {[+ fp_A +]} ⊎ {[+ fp_B +]} ⊎ {[+ fp_sender +]}).

(** *** The threads of a derivation

    A point of every end, given by a point [f c] of the positive end of
    each channel c, the negative end at its dual. Every thread of a
    derivation is typed at a world below the world of the derivation,
    with its ends at these points, and the interface agrees with them. *)

Definition pof (f : chan → point) (o : cend) : point :=
  match o with EPos c => f c | ENeg c => (f c)‾ end.

Lemma pof_dual f o : pof f (edual o) = (pof f o)‾.
Proof. destruct o; simpl; [done|by rewrite pt_dual_dual]. Qed.

Lemma pof_ext f g o : f (ech o) = g (ech o) → pof f o = pof g o.
Proof. destruct o; simpl; by intros ->. Qed.

Lemma pof_agree f g o : pof f o = pof g o → f (ech o) = g (ech o).
Proof.
  destruct o; simpl; [done|]. intros E. by rewrite <-(pt_dual_dual (f c)), E, pt_dual_dual.
Qed.

Definition pt0 : point := MkPt (NConst 0) true 0.

Lemma ptyped_threads N η W Σ p T :
  ptyped N η W Σ p T →
  ∃ f, (∀ o S x, Σ !! o = Some (S, x) → pof f o = x) ∧
    ∀ t, t ∈ p.2 → ∃ W' Θ T' c, W' ⊑ₛ W ∧
      typed W' N Θ hc_empty [] (∅, None) t T' c ∧
      ∀ o e, Θ !! o = Some e → ech o ∈ p.1 ∪ chans_of Σ ∧ te_pt e = pof f o.
Proof.
  induction 1 as [W Σ ΘB C0 t T c _ HB HC Hpf _ HBs _ Ht _|
    W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T H1 (f1 & HΣ1 & Ht1) H2 (f2 & HΣ2 & Ht2) D12 D1C D2C DC12 DC1 DC2 _ _].
  - set (f := λ c, match Σ !! EPos c with
                  | Some (_, x) => x
                  | None => match Σ !! ENeg c with
                            | Some (_, x) => x‾
                            | None => match ΘB !! EPos c with Some e => te_pt e | None => pt0 end
                            end
                  end).
    assert (HΣ : ∀ o S x, Σ !! o = Some (S, x) → pof f o = x).
    { intros [c'|c'] S x Ho; simpl; unfold f.
      - by rewrite Ho.
      - assert (Σ !! EPos c' = None) as ->.
        { apply not_elem_of_dom. intros Hc. apply (Hpf (EPos c')); [done|]. simpl. by apply elem_of_dom. }
        by rewrite Ho, pt_dual_dual. }
    exists f. split; [exact HΣ|]. intros t' Ht'. simpl in Ht'. apply gmultiset_elem_of_singleton in Ht' as ->.
    exists W, (tenv_ofk η Σ ∪ ΘB), T, c. split_and!; [apply swext_refl|done|].
    intros o e He. apply lookup_union_Some_raw in He as [He|[Hn He]].
    + rewrite lookup_tenv_ofk in He. destruct (Σ !! o) as [[S x]|] eqn:Ho; [|done].
      injection He as <-. simpl. split; [apply elem_of_union_r, elem_of_chans_of'; by apply elem_of_dom|].
      symmetry. by apply (HΣ o S).
    + assert (ech o ∈ C0) as Hc by (apply HB; by apply elem_of_dom).
      split; [simpl; set_solver|].
      rewrite lookup_tenv_ofk in Hn. destruct (Σ !! o) eqn:Ho; [done|].
      assert (∀ o', ech o' = ech o → Σ !! o' = None) as Hno.
      { intros o' E. apply not_elem_of_dom. intros Hd. apply (HC (ech o)); [|done].
        rewrite <-E. by apply elem_of_chans_of'. }
      destruct (HBs _ Hc) as (S & x & m & m' & _ & _ & _ & _ & Hp & Hm).
      destruct o as [c'|c']; simpl in *; unfold f;
        rewrite (Hno (EPos c') eq_refl), (Hno (ENeg c') eq_refl), Hp.
      * rewrite Hp in He. by injection He as <-.
      * rewrite Hm in He. by injection He as <-.
  - set (L := C1 ∪ chans_of (Σ1 ∪ ΣC)).
    set (f := λ c, if decide (c ∈ L) then f1 c else f2 c).
    assert (Hf1 : ∀ o, ech o ∈ L → pof f o = pof f1 o).
    { intros o Ho. apply pof_ext. unfold f. by rewrite decide_True. }
    assert (Hf2 : ∀ o, ech o ∉ L → pof f o = pof f2 o).
    { intros o Ho. apply pof_ext. unfold f. by rewrite decide_False. }
    assert (Hcut : ∀ o, o ∈ dom ΣC → pof f1 o = pof f2 o).
    { intros o Ho. apply elem_of_dom in Ho as [[S x] Ho].
      rewrite (HΣ1 o S x) by (apply lookup_union_Some_r; [by apply chans_disj_map|done]).
      assert ((Σ2 ∪ senv_dual ΣC) !! edual o = Some (dual S, x‾)) as Hd.
      { apply lookup_union_Some_r; [by apply chans_disj_map_dual|by apply sdual_lookup]. }
      apply HΣ2 in Hd. rewrite pof_dual in Hd. by rewrite <-(pt_dual_dual (pof f2 o)), Hd, pt_dual_dual. }
    exists f. split.
    + intros o S x Ho. apply lookup_union_Some in Ho as [Ho|Ho]; [| |by apply chans_disj_map].
      * rewrite Hf1; [apply (HΣ1 o S); by apply lookup_union_Some_l|].
        unfold L. rewrite chans_of_union. apply elem_of_union_r, elem_of_union_l, elem_of_chans_of'.
        by apply elem_of_dom.
      * assert (ech o ∈ chans_of Σ2) as Hc by (apply elem_of_chans_of'; by apply elem_of_dom).
        rewrite Hf2; [apply (HΣ2 o S); by apply lookup_union_Some_l|].
        unfold L. rewrite chans_of_union. set_solver.
    + intros t Ht. simpl in Ht. apply gmultiset_elem_of_disj_union in Ht as [Ht|Ht].
      * destruct (Ht1 t Ht) as (W' & Θ & T' & c & Hle & Hty & Hpt).
        exists W', Θ, T', c. split_and!; [eapply swext_trans; [exact Hle|apply swext_join_l]|done|].
        intros o e He. destruct (Hpt o e He) as [Hc Hp]. simpl in Hc.
        rewrite chans_of_union in Hc.
        rewrite Hf1 by (unfold L; rewrite chans_of_union; set_solver). split; [|done].
        rewrite !chans_of_union. simpl. set_solver.
      * destruct (Ht2 t Ht) as (W' & Θ & T' & c & Hle & Hty & Hpt).
        exists W', Θ, T', c. split_and!; [eapply swext_trans; [exact Hle|apply swext_join_r]|done|].
        intros o e He. destruct (Hpt o e He) as [Hc Hp]. simpl in Hc.
        rewrite chans_of_union, chans_of_senv_dual in Hc.
        split; [rewrite !chans_of_union; simpl; set_solver|].
        destruct (decide (ech o ∈ chans_of ΣC)) as [HcC|HcC].
        -- rewrite Hf1 by (unfold L; rewrite chans_of_union; set_solver).
           unfold chans_of in HcC. apply elem_of_map in HcC as (o' & Eo & Ho').
           pose proof (pof_agree _ _ _ (Hcut o' Ho')) as E. rewrite <-Eo in E.
           rewrite Hp. symmetry. by apply pof_ext.
        -- rewrite Hf2; [done|]. unfold L. rewrite chans_of_union. set_solver.
Qed.



(** ** The static typing (2026-12-19, open-split)

    Each thread receives its flag at a type whose second side is a
    conjunction. A receives ∗ + ((y ≺ x̄) ∧ ∗) on f, B receives
    ∗ + ((ȳ ≺ x) ∧ ∗) on g, and the sender sends inj₁ ∗ on both, which
    needs no value of the conjunction. The arm of A that never runs opens
    its binder by E-Open-And and closes b while it holds a under
    y ≺ x̄, and B does the same under ȳ ≺ x. The world holds x ≺ ȳ for
    the arm of A that runs, x̄ ≺ y for that of B, and the facts of the
    receives and the sends, all rising in the constant of the points
    ([fp_df_typed]). *)

From GV Require Import examples.Tools2.

Definition fpp : point := MkPt (NConst 0) true 0.
Definition fpq : point := MkPt (NConst 1) true 0.
Definition fpx : point := MkPt (NConst 2) true 0.
Definition fpy : point := MkPt (NConst 3) true 0.

(** y ≺ x̄ and ȳ ≺ x. *)
Definition fp_CA : bcs := BCs (fpy :: fpx‾ :: []) (λ f, f = FLt (pvar 0) (pvar 1)).
Definition fp_CB : bcs := BCs (fpy‾ :: fpx :: []) (λ f, f = FLt (pvar 0) (pvar 1)).
Definition fp_AvA : ty := TAnd LNone fp_CA TUnit.
Definition fp_AvB : ty := TAnd LNone fp_CB TUnit.
Definition fp_PA : ty := TSum TUnit fp_AvA.
Definition fp_PB : ty := TSum TUnit fp_AvB.
Definition fp_SA : sty := SSeq (SRcv 0 fp_PA) SEnd.
Definition fp_SB : sty := SSeq (SRcv 0 fp_PB) SEnd.

Definition fp_facts (g : fact) : Prop :=
  g = FLt fpp (fpx‾) ∨ g = FLt fpp (fpy‾) ∨ g = FLt (fpp⁺) (fpx‾) ∨ g = FLt (fpp⁺) (fpy‾) ∨
  g = FLt fpx (fpy‾) ∨
  g = FLt fpq fpx ∨ g = FLt fpq fpy ∨ g = FLt (fpq⁺) fpx ∨ g = FLt (fpq⁺) fpy ∨
  g = FLt (fpx‾) fpy ∨
  g = FLt (fpp‾) fpq ∨ g = FLt (fpp‾⁺) fpq.

Lemma fp_facts_in : facts_in ({[0]} ∪ {[1]} ∪ {[2]} ∪ {[3]}) fp_facts.
Proof.
  intros x y H. unfold fp_facts in H.
  repeat destruct H as [H|H]; injection H as -> ->; split; eexists; (split; [reflexivity|set_solver]).
Qed.

Definition W_fp : sworld := mk_sworld ({[0]} ∪ {[1]} ∪ {[2]} ∪ {[3]}) fp_facts fp_facts_in.

Lemma fp_rk x y : fp_facts (FLt x y) → rk x < rk y.
Proof.
  intros H. unfold fp_facts in H.
  repeat destruct H as [H|H]; injection H as -> ->; unfold rk, fpp, fpq, fpx, fpy, pt_dual, pt_shift; simpl; lia.
Qed.

Lemma W_fp_swf : swf ((W_fp ⊔ W_fp) ⊔ W_fp).
Proof. apply swf_rank. intros x y [[H|H]|H]; by apply fp_rk. Qed.

Lemma W_fp2_swf : swf (W_fp ⊔ W_fp).
Proof. apply swf_rank. intros x y [H|H]; by apply fp_rk. Qed.

Lemma fp_lt Γ x y : fp_facts (FLt x y) → slt W_fp Γ x y.
Proof. intros H. apply sl_w, sw_lt_fact. exact H. Qed.

Ltac fp_fact := apply fp_lt; unfold fp_facts;
  repeat (first [left; reflexivity | right]); reflexivity.

(** ** Contexts *)

Lemma tenv_heads_two o1 o2 e1 e2 : o1 ≠ o2 →
  tenv_heads ({[o1 := e1]} ∪ {[o2 := e2]}) = {[(te_pt e1)‾]} ∪ {[(te_pt e2)‾]}.
Proof.
  intros Hne. apply set_eq. intros y. rewrite elem_of_tenv_heads. split.
  - intros (o & e & Ho & ->). apply lookup_union_Some_raw in Ho as [Ho|[_ Ho]];
      apply lookup_singleton_Some in Ho as [_ <-]; set_solver.
  - intros Hy. apply elem_of_union in Hy as [Hy|Hy]; apply elem_of_singleton in Hy as ->.
    + exists o1, e1. split; [apply lookup_union_Some_l, lookup_singleton_eq|done].
    + exists o2, e2. split; [|done]. rewrite lookup_union_r; [apply lookup_singleton_eq|].
      by rewrite lookup_singleton_ne.
Qed.

Lemma tsplit_two o1 o2 e1 e2 : o1 ≠ o2 → tsplit ({[o1 := e1]} ∪ {[o2 := e2]}) {[o1 := e1]} {[o2 := e2]}.
Proof. intros Hne. split; [by apply map_disjoint_singleton_l_2; rewrite lookup_singleton_ne|reflexivity]. Qed.

Lemma tsplit_l0 (Θ : tenv) : tsplit Θ ∅ Θ.
Proof. split; [apply map_disjoint_empty_l|by rewrite (left_id_L ∅ (∪))]. Qed.

Lemma tsplit_r0 (Θ : tenv) : tsplit Θ Θ ∅.
Proof. split; [apply map_disjoint_empty_r|by rewrite (right_id_L ∅ (∪))]. Qed.

Lemma tsplit_three o1 o2 o3 e1 e2 e3 : o1 ≠ o2 → o1 ≠ o3 →
  tsplit ({[o1 := e1]} ∪ ({[o2 := e2]} ∪ {[o3 := e3]})) {[o1 := e1]} ({[o2 := e2]} ∪ {[o3 := e3]}).
Proof.
  intros H2 H3. split; [|reflexivity].
  apply map_disjoint_union_r. split; by apply map_disjoint_singleton_l_2; rewrite lookup_singleton_ne.
Qed.

Lemma payload0 T x : payload_at 0 T x = T.
Proof.
  unfold payload_at, ty_inst. simpl. rewrite <-(pinst_ty_pvar T) at 2. apply pinst_ty_ext. intros a.
  unfold plist. simpl. f_equal. lia.
Qed.

Lemma Forall_pscoped_const k xs : Forall (λ x, ∃ n, pt_root x = NConst n) xs → Forall (pt_pscoped k) xs.
Proof. intros H. eapply Forall_impl; [|exact H]. intros x [n Hn] a Ha. congruence. Qed.

Lemma fp_PA_scoped : pscoped 0 fp_PA.
Proof.
  cbn. split; [done|]. split; [by intros ? ?|]. split; [|done].
  apply Forall_pscoped_const. repeat constructor; eexists; reflexivity.
Qed.

Lemma fp_PB_scoped : pscoped 0 fp_PB.
Proof.
  cbn. split; [done|]. split; [by intros ? ?|]. split; [|done].
  apply Forall_pscoped_const. repeat constructor; eexists; reflexivity.
Qed.

Lemma fp_CA_slt W : slt W (hc_open 0 fp_CA hc_empty) fpy (fpx‾).
Proof.
  apply fl_h. exists (bcs_inst (pshift 0) fp_CA), (ids 0). split.
  - unfold hc_open. simpl. first [by left|apply elem_of_app; right; by left].
  - rewrite bcs_inst_pshift0. apply bcs_at_iff. exists (FLt (pvar 0) (pvar 1)).
    split_and!; [reflexivity|cbn; split; lia|reflexivity].
Qed.

Lemma fp_CB_slt W : slt W (hc_open 0 fp_CB hc_empty) (fpy‾) fpx.
Proof.
  apply fl_h. exists (bcs_inst (pshift 0) fp_CB), (ids 0). split.
  - unfold hc_open. simpl. first [by left|apply elem_of_app; right; by left].
  - rewrite bcs_inst_pshift0. apply bcs_at_iff. exists (FLt (pvar 0) (pvar 1)).
    split_and!; [reflexivity|cbn; split; lia|reflexivity].
Qed.

(** ** The threads *)

Definition ef : cend := EPos "f".
Definition eg : cend := EPos "g".
Definition ea : cend := EPos "a".
Definition eb : cend := EPos "b".

Definition Θfa : tenv := {[ef := TE fp_SA fpp None tinf]}.
Definition Θab : tenv := {[ea := TE SEnd fpx None tinf]} ∪ {[eb := TE SEnd fpy None tinf]}.
Definition Θgb : tenv := {[eg := TE fp_SB fpq None tinf]}.
Definition Θab' : tenv := {[edual ea := TE SEnd (fpx‾) None tinf]} ∪ {[edual eb := TE SEnd (fpy‾) None tinf]}.

(** One thread: receive a flag at the type ∗ + (C ∧ ∗) on o at p, close
    the continuation, and branch. The arm that runs closes a before b,
    the other closes b before a under C. *)
Lemma fp_thread_typed o a b p xa xb C :
  o ≠ a → o ≠ b → a ≠ b →
  slt W_fp hc_empty p (xa‾) → slt W_fp hc_empty p (xb‾) →
  slt W_fp hc_empty (p⁺) (xa‾) → slt W_fp hc_empty (p⁺) (xb‾) →
  slt W_fp hc_empty xa (xb‾) → slt W_fp (hc_open 0 C hc_empty) xb (xa‾) →
  Forall (λ x, ∃ n, pt_root x = NConst n) (bc_env C) →
  dftyped W_fp ({[o := TE (SSeq (SRcv 0 (TSum TUnit (TAnd LNone C TUnit))) SEnd) p None tinf]} ∪
                ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}))
    hc_empty [] (∅, None) (fpv_thread o a b) TUnit.
Proof.
  intros Hoa Hob Hab Hpa Hpb Hpa' Hpb' Hrun Hdead Hsc.
  unfold fpv_thread.
  eapply (d_letp W_fp _ _ ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) hc_empty [] [] []
    (∅, None) _ _ (TSum TUnit (TAnd LNone C TUnit)) (TSess SEnd (p⁺) None tinf) TUnit).
  - apply tsplit_three; done.
  - apply lsplit_nil.
  - assert (dftyped W_fp {[o := TE (SSeq (SRcv 0 (TSum TUnit (TAnd LNone C TUnit))) SEnd) p None tinf]}
      hc_empty [] (sf_unionb (∅, None)
        (tenv_heads ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) ∪ lenv_heads []) (lenv_bot []))
      (ERecv (Chan o))
      (TProd (payload_at 0 (TSum TUnit (TAnd LNone C TUnit)) p) (TSess SEnd (p⁺) None tinf))) as Hr.
    { eapply d_recv with (x := p) (m := 0) (T := TSum TUnit (TAnd LNone C TUnit))
        (S0 := SSeq (SRcv 0 (TSum TUnit (TAnd LNone C TUnit))) SEnd) (S := SEnd);
        [done| |apply ub_below_nil; [done|]|apply d_chan; apply spare_unl; spare_tac].
      + cbn. split; [done|]. split; [by intros ? ?|]. split; [|done].
        by apply Forall_pscoped_const.
      + intros y Hy. rewrite tenv_heads_two in Hy by done. cbn in Hy.
        set_unfold in Hy. destruct_or! Hy; try contradiction; subst; done. }
    rewrite payload0 in Hr. exact Hr.
  - eapply (d_letu W_fp ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) ∅
      ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) hc_empty _
      (Some (TSess SEnd (p⁺) None tinf) :: None :: []) (None :: Some (TSum TUnit (TAnd LNone C TUnit)) :: [])).
    + apply tsplit_l0.
    + apply lsplit_l, lsplit_r, lsplit_nil.
    + eapply d_close with (S0 := SEnd) (x := p⁺); [reflexivity| |eapply d_var'; [reflexivity|spare_tac]].
      apply ub_below_nil; [done|]. intros y Hy. rewrite tenv_heads_two in Hy by done.
      cbn in Hy. set_unfold in Hy. destruct_or! Hy; try contradiction; subst; done.
    + unfold fpv_case.
      eapply (d_case W_fp ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) ∅
        ({[a := TE SEnd xa None tinf]} ∪ {[b := TE SEnd xb None tinf]}) hc_empty
        (None :: Some (TSum TUnit (TAnd LNone C TUnit)) :: []) (None :: Some (TSum TUnit (TAnd LNone C TUnit)) :: [])
        (None :: None :: []) (∅, None) _ _ _ TUnit (TAnd LNone C TUnit) TUnit).
      * apply tsplit_l0.
      * apply lsplit_none, lsplit_l, lsplit_nil.
      * eapply d_var'; [reflexivity|spare_tac].
      * eapply (d_letu W_fp _ ∅ _ hc_empty _ (Some TUnit :: None :: None :: []) (nones 3)).
        -- apply tsplit_l0.
        -- apply lsplit_l, lsplit_none, lsplit_none, lsplit_nil.
        -- eapply d_var'; [reflexivity|spare_tac].
        -- apply cl2_typed_n; [exact Hab|exact Hrun].
      * eapply (d_open W_fp _ hc_empty (Some (TAnd LNone C TUnit) :: None :: None :: []) (∅, None) _ 0
          (TAnd LNone C TUnit) 0 C TUnit TUnit); [done|apply exo_and|simpl; tauto|].
        rewrite tenv_pinst_pshift0, sf_pinst_pshift0, lenv_pinst_pshift0.
        change (<[0 := Some TUnit]> (Some (TAnd LNone C TUnit) :: None :: None :: [])) with (Some TUnit :: None :: None :: []).
        change (pinst_ty (pshift 0) TUnit) with TUnit.
        eapply (d_letu W_fp _ ∅ _ _ _ (Some TUnit :: None :: None :: []) (nones 3)).
        -- apply tsplit_l0.
        -- apply lsplit_l, lsplit_none, lsplit_none, lsplit_nil.
        -- eapply d_var'; [reflexivity|spare_tac].
        -- rewrite map_union_comm by (apply map_disjoint_singleton_l, lookup_singleton_ne; congruence).
           apply cl2_typed_n; [congruence|exact Hdead].
Unshelve. all: try first [exact None|exact tinf].
Qed.

Lemma fpA_typed : dftyped W_fp (Θfa ∪ Θab) hc_empty [] (∅, None) fp_A TUnit.
Proof.
  unfold fp_A, Θfa, Θab, fp_SA, fp_PA, fp_AvA.
  apply fp_thread_typed; [done|done|done|fp_fact|fp_fact|fp_fact|fp_fact|fp_fact|apply fp_CA_slt|].
  repeat constructor; eexists; reflexivity.
Qed.

Lemma fpB_typed : dftyped W_fp (Θgb ∪ Θab') hc_empty [] (∅, None) fp_B TUnit.
Proof.
  unfold fp_B, Θgb, Θab', fp_SB, fp_PB, fp_AvB, ea, eb. cbn [edual].
  apply fp_thread_typed; [done|done|done|fp_fact|fp_fact|fp_fact|fp_fact|fp_fact|apply fp_CB_slt|].
  repeat constructor; eexists; reflexivity.
Qed.

Definition Θsend : tenv :=
  {[edual ef := TE (dual fp_SA) (fpp‾) None tinf]} ∪ {[edual eg := TE (dual fp_SB) (fpq‾) None tinf]}.

Lemma fp_sender_typed : dftyped W_fp Θsend hc_empty [] (∅, None) fp_sender TUnit.
Proof.
  unfold fp_sender, Θsend.
  eapply d_letu; [apply tsplit_two; done|apply lsplit_nil| |].
  - eapply d_close with (S0 := SEnd) (x := fpp‾⁺); [reflexivity| |].
    { apply ub_below_nil; [done|]. intros y Hy. rewrite tenv_heads_one' in Hy. cbn in Hy.
      set_unfold in Hy. destruct Hy as [->|[]]. fp_fact. }
    eapply d_send with (x := fpp‾) (m := 0) (T := fp_PA) (S0 := dual fp_SA);
      [done|apply fp_PA_scoped|done|rewrite payload0; cbn; set_solver| |].
    { apply ub_below_nil; [done|]. intros y Hy. rewrite tenv_heads_one' in Hy. cbn in Hy.
      set_unfold in Hy. destruct Hy as [->|[]]. fp_fact. }
    eapply d_pair; [apply tsplit_l0|apply lsplit_nil| |].
    + rewrite payload0. apply (d_inj W_fp false); [contr_tac|]. apply d_unit'. spare_tac.
    + apply d_chan. apply spare_unl. spare_tac.
  - eapply d_close with (S0 := SEnd) (x := fpq‾⁺); [reflexivity|apply ub_below_empty|].
    eapply d_send with (x := fpq‾) (m := 0) (T := fp_PB) (S0 := dual fp_SB);
      [done|apply fp_PB_scoped|done|rewrite payload0; cbn; set_solver|apply ub_below_empty|].
    eapply d_pair; [apply tsplit_l0|apply lsplit_nil| |].
    + rewrite payload0. apply (d_inj W_fp false); [contr_tac|]. apply d_unit'. spare_tac.
    + apply d_chan. apply spare_unl. spare_tac.
Unshelve. all: try first [exact None|exact tinf].
Qed.

(** ** The process *)

Definition ΣAf : senv := {[ef := (fp_SA, fpp)]}.
Definition ΣBg : senv := {[eg := (fp_SB, fpq)]}.
Definition ΣCab : senv := {[ea := (SEnd, fpx)]} ∪ {[eb := (SEnd, fpy)]}.

Lemma senv_dual_two o1 o2 S1 S2 x1 x2 :
  senv_dual ({[o1 := (S1, x1)]} ∪ {[o2 := (S2, x2)]}) =
  {[edual o1 := (dual S1, x1‾)]} ∪ {[edual o2 := (dual S2, x2‾)]}.
Proof.
  unfold senv_dual. rewrite !map_fmap_union, kmap_union, !map_fmap_singleton, !kmap_singleton.
  all: first [reflexivity|apply _].
Qed.

Lemma chans_of_one (o : cend) (e : sty * point) : chans_of {[o := e]} = {[ech o]}.
Proof. unfold chans_of. by rewrite dom_singleton_L, set_map_singleton_L. Qed.

Lemma pfree_two (o1 o2 : cend) e1 e2 : o2 ≠ edual o1 → pfree ({[o1 := e1]} ∪ {[o2 := e2]} : senv).
Proof.
  intros Hne o Ho Hn. rewrite dom_union_L, !dom_singleton_L in Ho, Hn.
  set_unfold in Ho; set_unfold in Hn. destruct Ho as [->| ->], Hn as [Hn|Hn].
  - destruct o1; simpl in Hn; discriminate.
  - apply Hne. by rewrite <-Hn.
  - apply Hne. rewrite <-Hn. by rewrite edual_edual.
  - destruct o2; simpl in Hn; discriminate.
Qed.

Lemma scontr_fp_SA : scontr fp_SA.
Proof. contr_tac. Qed.
Lemma scontr_fp_SB : scontr fp_SB.
Proof. contr_tac. Qed.

Lemma fp_A_term : ptyped None (khalf None) W_fp (ΣAf ∪ ΣCab) (∅, {[+ fp_A +]}) TUnit.
Proof.
  destruct fpA_typed as [c Ht].
  apply (p_term_half None W_fp (ΣAf ∪ ΣCab) ∅ ∅ fp_A TUnit c).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - set_solver.
  - intros o Ho Hn. unfold ΣAf, ΣCab in *. rewrite !dom_union_L, !dom_singleton_L in Ho, Hn.
    set_unfold in Ho; set_unfold in Hn. unfold ef, ea, eb in *.
    destruct Ho as [->|[->| ->]]; simpl in Hn; destruct Hn as [Hn|[Hn|Hn]]; discriminate.
  - intros o e He. unfold ΣAf, ΣCab in He.
    repeat (apply lookup_union_Some_raw in He as [He|[_ He]]); apply lookup_singleton_Some in He as [_ <-];
      first [apply scontr_fp_SA|done].
  - set_solver.
  - cbn [fhalf fmode fmap option_fmap option_map].
    assert (tenv_of None None (ΣAf ∪ ΣCab) ∪ ∅ = Θfa ∪ Θab) as ->.
    { unfold tenv_of, ΣAf, ΣCab, Θfa, Θab. by rewrite map_union_empty, !map_fmap_union, !map_fmap_singleton. }
    assert (tenv_df (Θfa ∪ Θab) = Θfa ∪ Θab) as E.
    { unfold tenv_df, Θfa, Θab. by rewrite !map_fmap_union, !map_fmap_singleton. }
    rewrite E in Ht. exact Ht.
  - apply swf_wok. apply swf_rank. intros x y H. by apply fp_rk.
Qed.

Lemma fp_B_term : ptyped None (khalf None) W_fp (ΣBg ∪ senv_dual ΣCab) (∅, {[+ fp_B +]}) TUnit.
Proof.
  unfold ΣCab. rewrite senv_dual_two.
  destruct fpB_typed as [c Ht].
  apply (p_term_half None W_fp _ ∅ ∅ fp_B TUnit c).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - set_solver.
  - intros o Ho Hn. unfold ΣBg in *. rewrite !dom_union_L, !dom_singleton_L in Ho, Hn.
    set_unfold in Ho; set_unfold in Hn. unfold eg, ea, eb in *.
    destruct Ho as [->|[->| ->]]; simpl in Hn; destruct Hn as [Hn|[Hn|Hn]]; discriminate.
  - intros o e He. unfold ΣBg in He.
    repeat (apply lookup_union_Some_raw in He as [He|[_ He]]); apply lookup_singleton_Some in He as [_ <-];
      first [apply scontr_fp_SB|done].
  - set_solver.
  - cbn [fhalf fmode fmap option_fmap option_map].
    assert (tenv_of None None (ΣBg ∪ ({[edual ea := (dual SEnd, fpx‾)]} ∪ {[edual eb := (dual SEnd, fpy‾)]})) ∪ ∅
            = Θgb ∪ Θab') as ->.
    { unfold tenv_of, ΣBg, Θgb, Θab'. by rewrite map_union_empty, !map_fmap_union, !map_fmap_singleton. }
    assert (tenv_df (Θgb ∪ Θab') = Θgb ∪ Θab') as E.
    { unfold tenv_df, Θgb, Θab'. by rewrite !map_fmap_union, !map_fmap_singleton. }
    rewrite E in Ht. exact Ht.
  - apply swf_wok. apply swf_rank. intros x y H. by apply fp_rk.
Qed.

Lemma fp_S_term : ptyped None (khalf None) W_fp (senv_dual (ΣAf ∪ ΣBg)) (∅, {[+ fp_sender +]}) TUnit.
Proof.
  unfold ΣAf, ΣBg. rewrite senv_dual_two.
  destruct fp_sender_typed as [c Ht].
  apply (p_term_half None W_fp _ ∅ ∅ fp_sender TUnit c).
  - constructor.
  - intros o. rewrite dom_empty_L. set_solver.
  - set_solver.
  - apply pfree_two. done.
  - intros o e He.
    apply lookup_union_Some_raw in He as [He|[_ He]]; apply lookup_singleton_Some in He as [_ <-]; simpl; contr_tac.
  - set_solver.
  - cbn [fhalf fmode fmap option_fmap option_map].
    assert (tenv_of None None ({[edual ef := (dual fp_SA, fpp‾)]} ∪ {[edual eg := (dual fp_SB, fpq‾)]}) ∪ ∅
            = Θsend) as ->.
    { unfold tenv_of, Θsend. by rewrite map_union_empty, !map_fmap_union, !map_fmap_singleton. }
    assert (tenv_df Θsend = Θsend) as E.
    { unfold tenv_df, Θsend. by rewrite !map_fmap_union, !map_fmap_singleton. }
    rewrite E in Ht. exact Ht.
  - apply swf_wok. apply swf_rank. intros x y H. by apply fp_rk.
Qed.

(** The static system types the closed process of the three threads. *)
Theorem fp_df_typed : ∅ ⊢_((W_fp ⊔ W_fp) ⊔ W_fp) fp_config : TUnit.
Proof.
  assert (chans_of ΣAf = {["f"]}) as Ef by (apply chans_of_one).
  assert (chans_of ΣBg = {["g"]}) as Eg by (apply chans_of_one).
  assert (chans_of ΣCab = {["a"]} ∪ {["b"]}) as Eab by (unfold ΣCab; by rewrite chans_of_union, !chans_of_one).
  pose proof (p_connect_half None W_fp W_fp ΣAf ΣBg ΣCab ∅ ∅ {[+ fp_A +]} {[+ fp_B +]} TUnit
    fp_A_term fp_B_term) as H1.
  rewrite Ef, Eg, Eab in H1.
  assert (ptyped None (khalf None) (W_fp ⊔ W_fp) (ΣAf ∪ ΣBg) ({["a"]} ∪ {["b"]}, {[+ fp_A +]} ⊎ {[+ fp_B +]}) TUnit)
    as H2.
  { replace ({["a"]} ∪ {["b"]} : gset chan) with ((∅ ∪ ∅ ∪ ({["a"]} ∪ {["b"]})) : gset chan) by set_solver.
    apply H1; first [set_solver | apply wok_overlap_join, swf_wok, W_fp2_swf]. }
  clear H1.
  pose proof (p_connect_half None (W_fp ⊔ W_fp) W_fp ∅ ∅ (ΣAf ∪ ΣBg) ({["a"]} ∪ {["b"]}) ∅
    ({[+ fp_A +]} ⊎ {[+ fp_B +]}) {[+ fp_sender +]} TUnit) as H3.
  assert (chans_of (∅ : senv) = ∅) as E0 by (unfold chans_of; by rewrite dom_empty_L, set_map_empty).
  rewrite !(left_id_L ∅ (∪)) in H3. rewrite chans_of_union, Ef, Eg, E0 in H3.
  unfold fp_config.
  replace ({["a"]} ∪ {["b"]} ∪ {["f"]} ∪ {["g"]} : gset chan)
    with (({["a"]} ∪ {["b"]}) ∪ ∅ ∪ ({["f"]} ∪ {["g"]}) : gset chan) by set_solver.
  apply H3; first [exact H2 | exact fp_S_term | set_solver | apply wok_overlap_join, swf_wok, W_fp_swf].
Qed.

Theorem fp_deadlock_free : deadlock_free fp_config.
Proof. exact (soundness _ _ _ fp_df_typed). Qed.

Print Assumptions fp_df_typed.
Print Assumptions fp_deadlock_free.
