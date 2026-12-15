(** * Annotated terms and the split by occurrence

    The algorithmic layer types annotated terms [aexpr]. An annotation
    records a choice that the declarative judgment [typed] makes and the
    term does not show. [erase] removes every annotation and gives the
    term of lang/Syntax.v that [typed] reads. Annotations live only here.
    No program, no rule of [typed] and no theorem outside
    theories/algorithmic mentions them.

    - [ANew S m1 m2] is plain [new] at the protocol S with tickets m1,
      m2 (E-New). It synthesizes Иι. S_ι × S̄_ι̅.
    - [AAt p t] places the new point of t at the point p (E-At), and
      [AFresh C t] at a fresh base under the constraint C (E-Fresh).
      The creation of the earlier development at a fresh base is
      [AFresh C (ANew S m1 m2)] and the one at a field x·κ is
      [AAt (x·κ) (ANew S m1 m2)] ([ANewC], [ANewF]).
    - [AInstP xs t] is t at the point instance xs (E-Inst-Pt),
      [AInstS ss t] at the session instance ss (E-Inst-Sess), and
      [AInstC t] is t with its constraint discharged (E-Inst-Imp).
    - [AGenP t], [AGenS t] and [AGenC t] generalize the abstraction t
      over points, over session types and under a constraint (E-Gen-Pt,
      E-Gen-Sess, E-Gen-Imp).
    - [AAsc T c t] is t at the type T and the cost c (E-Sub).
    - [APack xs t] packs t at the witness xs (E-Pack), and [AConj t]
      is t under a conjunction (E-Conj).
    - [AOpen b i U t] opens the entry of the variable i around t, with
      the result type U (E-Open). The flag b selects the view of
      [ex_open]. With b false the open takes ∃ιs alone. With b true it
      eliminates a conjunction, alone or right below ∃ιs. Inside t the
      opened point variables are 0, …, m − 1 and every other point
      variable is shifted by m, as in the premise of E-Open, so
      annotations in t can name the opened points. [AOpenC b i t] is
      the same open in checking position, at the expected type, with
      no result annotation.
    - [ARec T t] is the box t whose binder is the box itself, at the
      type T (E-Rec). t types with the box as the outer variable 0, so
      the box of t leaves its own binder unused, and [derec] turns the
      outer variable 0 into that binder.

    The other forms are those of [expr]. A λ, an injection, a case, a
    box, a generalization, a pack and a conjunction carry no type and
    are typed against an expected type.

    The split of a binary rule is computed from the first subterm
    ([tpart], [lpart]). An end goes to the first premise when the first
    subterm mentions it. A linear variable goes to the first premise when
    the first subterm mentions it. An unlimited variable goes to both. *)

From GV Require Export static.Sinst static.Exact.

Inductive aexpr :=
  | AVar (x : nat)
  | AUnit
  | AChan (o : cend)
  | ALam (t : aexpr)
  | AApp (t1 t2 : aexpr)
  | APair (t1 t2 : aexpr)
  | ALetU (t1 t2 : aexpr)
  | ALetP (t1 t2 : aexpr)
  | AInj (b : bool) (t : aexpr)
  | ACase (t t1 t2 : aexpr)
  | ABox (t : aexpr)
  | ANew (S : sty) (m1 m2 : tix)
  | AAt (p : point) (t : aexpr)
  | AFresh (C : bcs) (t : aexpr)
  | AOp (k : prim) (t : aexpr)
  | AForce (t : aexpr)
  | AInstP (xs : list point) (t : aexpr)
  | AInstS (ss : list sty) (t : aexpr)
  | AInstC (t : aexpr)
  | AGenP (t : aexpr)
  | AGenS (t : aexpr)
  | AGenC (t : aexpr)
  | AAsc (T : ty) (c : fuel) (t : aexpr)
  | APack (xs : list point) (t : aexpr)
  | AConj (t : aexpr)
  | AOpen (b : bool) (i : nat) (U : ty) (t : aexpr)
  | ARec (T : ty) (t : aexpr)
  | AOpenC (b : bool) (i : nat) (t : aexpr).

(** The creations of the earlier development: at a fresh base under a
    constraint, and at a field. *)
Notation ANewC C S m1 m2 := (AFresh C (ANew S m1 m2)) (only parsing).
Notation ANewF x κ S m1 m2 := (AAt (x·κ) (ANew S m1 m2)) (only parsing).

(** E-Rec reads the box [EBox (rename S e)], whose own binder is unused,
    with the box itself as the outer variable 0, and concludes [EBox e].
    [derec] goes back from the premise term to the conclusion term, and
    [recable e] states that e has the form of the premise term. *)
Definition derec (e : expr) : expr :=
  match e with EBox b => EBox (subst (Var 0 .: Var) b) | _ => e end.

Definition recable (e : expr) : Prop := ∃ b, e = EBox (rename S b).

Lemma derec_subst_rename b : subst (Var 0 .: Var) (rename S b) = b.
Proof. rewrite subst_rename. rewrite <-(subst_ids b) at 2. by apply subst_ext. Qed.

Lemma derec_rename b : derec (EBox (rename S b)) = EBox b.
Proof. simpl. by rewrite derec_subst_rename. Qed.

Global Instance recable_dec e : Decision (recable e).
Proof.
  destruct e as [| | | | | | | | | |b| |];
    try (right; intros [b' Hb]; discriminate Hb).
  destruct (decide (b = rename S (subst (Var 0 .: Var) b))) as [E|E].
  - left. exists (subst (Var 0 .: Var) b). by rewrite <-E.
  - right. intros [b' Hb]. injection Hb as ->. apply E. by rewrite derec_subst_rename.
Defined.

Fixpoint erase (t : aexpr) : expr :=
  match t with
  | AVar x => Var x
  | AUnit => EUnit
  | AChan o => Chan o
  | ALam t => Lam (erase t)
  | AApp t1 t2 => App (erase t1) (erase t2)
  | APair t1 t2 => Pair (erase t1) (erase t2)
  | ALetU t1 t2 => LetU (erase t1) (erase t2)
  | ALetP t1 t2 => LetP (erase t1) (erase t2)
  | AInj b t => Inj b (erase t)
  | ACase t t1 t2 => Case (erase t) (erase t1) (erase t2)
  | ABox t => EBox (erase t)
  | ANew _ _ _ => ENew
  | AOp k t => Op k (erase t)
  | AForce t => EForce (erase t)
  | AAt _ t | AFresh _ t
  | AInstP _ t | AInstS _ t | AInstC t | AGenP t | AGenS t | AGenC t
  | AAsc _ _ t | APack _ t | AConj t | AOpen _ _ _ t | AOpenC _ _ t => erase t
  | ARec _ t => derec (erase t)
  end.

(** [AAsc T c t] erases to the ascription (erase t : T) of
    static/Conservativity.v, which is erase t itself. *)
Lemma erase_asc T c t : erase (AAsc T c t) = EAsc (erase t) T.
Proof. done. Qed.

(** ** Free variables, decided *)

Fixpoint occb (x : nat) (e : expr) : bool :=
  match e with
  | Var y => bool_decide (x = y)
  | EUnit | Chan _ | ENew => false
  | Lam e | EBox e => occb (S x) e
  | App e1 e2 | Pair e1 e2 | LetU e1 e2 => occb x e1 || occb x e2
  | LetP e1 e2 => occb x e1 || occb (S (S x)) e2
  | Inj _ e | Op _ e => occb x e
  | Case e e1 e2 => occb x e || occb (S x) e1 || occb (S x) e2
  end.

Lemma occb_spec e : ∀ x, occb x e = true ↔ freevar x e.
Proof.
  induction e; intros n; simpl;
    rewrite ?orb_true_iff, ?IHe, ?IHe1, ?IHe2, ?IHe3; try done.
  - by rewrite bool_decide_eq_true.
  - tauto.
Qed.

(** ** The split by occurrence *)

Definition tpart (e : expr) (Θ : tenv) : tenv * tenv :=
  (filter (λ oe : cend * tentry, oe.1 ∈ fends e) Θ,
   filter (λ oe : cend * tentry, oe.1 ∉ fends e) Θ).

Fixpoint unlb (T : ty) : bool :=
  match T with
  | TBox _ _ _ => true
  | TAllP _ T1 | TAllS _ T1 | TImp LNone _ T1 _ => unlb T1
  | _ => false
  end.

Lemma unlb_spec T : unlb T = true ↔ unlimited T.
Proof. induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a| |]; simpl; done. Qed.

Fixpoint lpart_at (e : expr) (n : nat) (Δ : lenv) : lenv * lenv :=
  match Δ with
  | [] => ([], [])
  | None :: Δ' => let p := lpart_at e (S n) Δ' in (None :: p.1, None :: p.2)
  | Some T :: Δ' =>
      let p := lpart_at e (S n) Δ' in
      if unlb T then (Some T :: p.1, Some T :: p.2)
      else if occb n e then (Some T :: p.1, None :: p.2)
      else (None :: p.1, Some T :: p.2)
  end.

Definition lpart (e : expr) (Δ : lenv) : lenv * lenv := lpart_at e 0 Δ.

Lemma tpart_split e Θ : tsplit Θ (tpart e Θ).1 (tpart e Θ).2.
Proof.
  unfold tpart; simpl. split.
  - apply map_disjoint_spec. intros o x y. rewrite !map_lookup_filter_Some. simpl. naive_solver.
  - symmetry. apply map_filter_union_complement.
Qed.

(** A split whose first part has the ends of e is the computed one. *)
Lemma tpart_eq e Θ Θ1 Θ2 : tsplit Θ Θ1 Θ2 → dom Θ1 = fends e → tpart e Θ = (Θ1, Θ2).
Proof.
  intros [Hd ->] Hdom. unfold tpart. f_equal; apply map_eq; intros o.
  - destruct (Θ1 !! o) as [x|] eqn:E1.
    + apply map_lookup_filter_Some. split; [by apply lookup_union_Some_l|].
      simpl. rewrite <-Hdom. by eapply elem_of_dom_2.
    + apply map_lookup_filter_None. right. intros x Hx. simpl. rewrite <-Hdom.
      rewrite not_elem_of_dom. done.
  - destruct (Θ2 !! o) as [x|] eqn:E2.
    + assert (Θ1 !! o = None) as E1 by (by eapply map_disjoint_Some_r).
      apply map_lookup_filter_Some. split; [by rewrite lookup_union_r|].
      simpl. rewrite <-Hdom. by apply not_elem_of_dom.
    + apply map_lookup_filter_None. right. intros x Hx. simpl. rewrite <-Hdom.
      apply lookup_union_Some_raw in Hx as [Hx|[_ Hx]]; [|congruence].
      intros Hn. apply Hn. by eapply elem_of_dom_2.
Qed.

Lemma lpart_at_split e n Δ : lenv_split Δ (lpart_at e n Δ).1 (lpart_at e n Δ).2.
Proof.
  revert n. induction Δ as [|[T|] Δ IH]; intros n; simpl; [constructor| |constructor; apply IH].
  destruct (unlb T) eqn:Eu; [apply lsplit_unl; [by apply unlb_spec|apply IH]|].
  destruct (occb n e); [apply lsplit_l, IH|apply lsplit_r, IH].
Qed.

Lemma lpart_split e Δ : lenv_split Δ (lpart e Δ).1 (lpart e Δ).2.
Proof. apply lpart_at_split. Qed.

Lemma tpart_tsplit e Θ Θ1 Θ2 : tpart e Θ = (Θ1, Θ2) → tsplit Θ Θ1 Θ2.
Proof. intros E. pose proof (tpart_split e Θ) as H. by rewrite E in H. Qed.

Lemma lpart_lsplit e Δ Δ1 Δ2 : lpart e Δ = (Δ1, Δ2) → lenv_split Δ Δ1 Δ2.
Proof. intros E. pose proof (lpart_split e Δ) as H. by rewrite E in H. Qed.

(** ** Weakening by unlimited entries *)

Lemma lenv_wk_refl Δ : lenv_wk Δ Δ.
Proof. induction Δ; constructor; done. Qed.

Lemma lenv_wk_heads Δ Δ' : lenv_wk Δ Δ' → lenv_heads Δ' = lenv_heads Δ ∧ lenv_bot Δ' = lenv_bot Δ.
Proof.
  induction 1 as [|[T|] Δ Δ' _ [IH1 IH2]|U Δ Δ' HU _ [IH1 IH2]]; simpl; try done.
  - by rewrite IH1, IH2.
  - rewrite unlimited_heads, unlimited_hbot by done. rewrite IH1, IH2. split; [set_solver|done].
Qed.

Lemma lenv_wk_unl Δ Δ' : lenv_wk Δ Δ' → lenv_unl Δ → lenv_unl Δ'.
Proof.
  induction 1 as [|o Δ Δ' _ IH|U Δ Δ' HU _ IH]; intros H o' Ho'.
  - by apply H.
  - apply elem_of_cons in Ho' as [->|Ho'].
    + apply H, list_elem_of_here.
    + apply IH; [intros o'' Ho''; apply H, list_elem_of_further, Ho''|done].
  - apply elem_of_cons in Ho' as [->|Ho'].
    + right. eauto.
    + apply IH; [intros o'' Ho''; apply H, list_elem_of_further, Ho''|done].
Qed.

Lemma lenv_wk_only Δ Δ' x T : lenv_wk Δ Δ' → lenv_only Δ x T → lenv_only Δ' x T.
Proof.
  intros Hw [Hx Hy]. split; [by eapply lenv_wk_sub|]. intros y σ Hne Hσ.
  destruct (unlb σ) eqn:E; [by apply unlb_spec|].
  apply (Hy y σ Hne). eapply lenv_wk_lin; [exact Hw|exact Hσ|].
  rewrite <-unlb_spec, E. done.
Qed.

Lemma lenv_wk_contr Δ Δ' : lenv_wk Δ Δ' → lenv_contr Δ' → lenv_contr Δ.
Proof. intros Hw H i T Hi. apply (H i). by eapply lenv_wk_sub. Qed.

Lemma lenv_wk_pinst σ Δ Δ' : lenv_wk Δ Δ' → lenv_wk (lenv_pinst σ Δ) (lenv_pinst σ Δ').
Proof. induction 1; simpl; constructor; try done. by apply unlimited_pinst. Qed.

Lemma lenv_wk_insert Δ Δ' i X T :
  lenv_wk Δ Δ' → Δ !! i = Some (Some X) → lenv_wk (<[i := Some T]> Δ) (<[i := Some T]> Δ').
Proof.
  intros Hw. revert i. induction Hw as [|o Δ Δ' Hw0 IH|U Δ Δ' HU Hw0 IH]; intros [|i] Hi; simpl in *.
  - done.
  - done.
  - by constructor.
  - constructor. by apply IH.
  - done.
  - constructor; [done|by apply IH].
Qed.

Lemma lenv_wk_lage c Δ Δa Δ' :
  lenv_wk Δ Δ' → lage c Δ Δa → ∃ Δa', lage c Δ' Δa' ∧ lenv_wk Δa Δa'.
Proof.
  intros Hw. revert Δa. induction Hw as [|o Δ Δ' _ IH|U Δ Δ' HU _ IH]; intros Δa Ha.
  - inversion Ha; subst. exists []. split; constructor.
  - inversion Ha as [|? Δa0 Ha'|σ σ' ? Δa0 Hσ Ha']; subst;
      destruct (IH _ Ha') as (Δa' & H1 & H2).
    + exists (None :: Δa'). split; constructor; done.
    + exists (Some σ' :: Δa'). split; constructor; done.
  - inversion Ha as [|? Δa0 Ha'|]; subst. destruct (IH _ Ha') as (Δa' & H1 & H2).
    exists (Some U :: Δa'). split; [constructor; [by apply age_free, unlimited_tfree|done]|].
    by constructor.
Qed.

(** The computed split of a weakened context weakens the declarative
    split, when the first part holds exactly the variables that its
    term mentions, up to unlimited ones. *)
Lemma lpart_at_wk e n Δ Δ' Δ1 Δ2 :
  lenv_wk Δ Δ' → lenv_split Δ Δ1 Δ2 →
  (∀ x U, Δ1 !! x = Some (Some U) → ¬ unlimited U → freevar (n + x) e) →
  (∀ x, freevar (n + x) e → ∃ σ, Δ1 !! x = Some (Some σ)) →
  lenv_wk Δ1 (lpart_at e n Δ').1 ∧ lenv_wk Δ2 (lpart_at e n Δ').2.
Proof.
  intros Hw. revert n Δ1 Δ2. induction Hw as [|o Δ Δ' _ IH|U Δ Δ' HU _ IH];
    intros n Δ1 Δ2 Hs Hl Hf.
  - inversion Hs; subst. split; constructor.
  - assert (∀ o1 Δ1', (∀ x U, (o1 :: Δ1') !! x = Some (Some U) → ¬ unlimited U → freevar (n + x) e) →
              ∀ x U, Δ1' !! x = Some (Some U) → ¬ unlimited U → freevar (S n + x) e) as Hl'.
    { intros o1 Δ1' H x U' Hx Hu. replace (S n + x) with (n + S x) by lia. by apply (H (S x) U'). }
    assert (∀ (o1 : option ty) Δ1', (∀ x, freevar (n + x) e → ∃ σ, (o1 :: Δ1') !! x = Some (Some σ)) →
              ∀ x, freevar (S n + x) e → ∃ σ, Δ1' !! x = Some (Some σ)) as Hf'.
    { intros o1 Δ1' H x Hx. replace (S n + x) with (n + S x) in Hx by lia. by apply (H (S x)). }
    inversion Hs as [|Δ0 Δ10 Δ20 Hs'|σ Δ0 Δ10 Δ20 Hs'|σ Δ0 Δ10 Δ20 Hs'|U' Δ0 Δ10 Δ20 HU' Hs']; subst; simpl.
    + destruct (IH (S n) _ _ Hs' (Hl' _ _ Hl) (Hf' _ _ Hf)) as [H1 H2]. split; by constructor.
    + destruct (IH (S n) _ _ Hs' (Hl' _ _ Hl) (Hf' _ _ Hf)) as [H1 H2].
      destruct (unlb σ) eqn:Eu; [split; [by constructor|by apply lwk_drop; [apply unlb_spec|]]|].
      assert (occb n e = true) as ->.
      { apply occb_spec. replace n with (n + 0) by lia. apply (Hl 0 σ); [done|].
        rewrite <-unlb_spec, Eu. done. }
      split; by constructor.
    + destruct (IH (S n) _ _ Hs' (Hl' _ _ Hl) (Hf' _ _ Hf)) as [H1 H2].
      destruct (unlb σ) eqn:Eu; [split; [by apply lwk_drop; [apply unlb_spec|]|by constructor]|].
      assert (occb n e = false) as ->.
      { apply not_true_iff_false. rewrite occb_spec. intros Hx.
        replace n with (n + 0) in Hx by lia. destruct (Hf 0 Hx) as [? ?]. done. }
      split; by constructor.
    + destruct (IH (S n) _ _ Hs' (Hl' _ _ Hl) (Hf' _ _ Hf)) as [H1 H2].
      apply unlb_spec in HU'. rewrite HU'. split; by constructor.
  - inversion Hs as [|Δ0 Δ10 Δ20 Hs'| | |]; subst; simpl.
    assert (∀ x U, Δ10 !! x = Some (Some U) → ¬ unlimited U → freevar (S n + x) e) as Hl'.
    { intros x U' Hx Hu. replace (S n + x) with (n + S x) by lia. by apply (Hl (S x) U'). }
    assert (∀ x, freevar (S n + x) e → ∃ σ, Δ10 !! x = Some (Some σ)) as Hf'.
    { intros x Hx. replace (S n + x) with (n + S x) in Hx by lia. by apply (Hf (S x)). }
    destruct (IH (S n) _ _ Hs' Hl' Hf') as [H1 H2].
    apply unlb_spec in HU as HU'. rewrite HU'. split; by apply lwk_drop.
Qed.

Lemma lpart_wk e Δ Δ' Δ1 Δ2 :
  lenv_wk Δ Δ' → lenv_split Δ Δ1 Δ2 → vfacts Δ1 (λ x, freevar x e) →
  lenv_wk Δ1 (lpart e Δ').1 ∧ lenv_wk Δ2 (lpart e Δ').2.
Proof. intros Hw Hs [Hf Hl]. apply lpart_at_wk with (Δ := Δ); [done|done|exact Hl|exact Hf]. Qed.

(** ** Session variables of a generalization

    A generalization over k session variables is checked at one
    instance, the k variables at the fresh variables M, …, M + k − 1
    above every free session variable of its contexts. *)
Definition box_inst (M k : nat) : list sty := (λ i, SVar (M + i)) <$> seq 0 k.

(** The base clears the type, Δ and the ends of Θ. It reads the
    contexts of the conclusion, before aging and shifting. *)
Definition gen_base (k : nat) (T : ty) (Θ : tenv) (Δ : lenv) : nat :=
  ((tfv T - k) `max` lfv Δ) `max` tefv Θ.

Lemma foldr_max_lub (l : list nat) b : (∀ x, x ∈ l → x ≤ b) → foldr max 0 l ≤ b.
Proof.
  induction l as [|y l IH]; intros H; simpl; [lia|].
  assert (y ≤ b) by (apply H, list_elem_of_here).
  assert (foldr max 0 l ≤ b) by (apply IH; intros x Hx; apply H, list_elem_of_further, Hx).
  lia.
Qed.

Lemma tefv_le Θ' Θ :
  (∀ o e', Θ' !! o = Some e' → ∃ e, Θ !! o = Some e ∧ sfv (te_sty e') ≤ sfv (te_sty e)) →
  tefv Θ' ≤ tefv Θ.
Proof.
  intros H. apply foldr_max_lub. intros x Hx.
  apply list_elem_of_fmap in Hx as (e' & -> & He').
  apply list_elem_of_fmap in He' as ([o e0] & -> & Ho). apply elem_of_map_to_list in Ho.
  destruct (H o e0 Ho) as (e & He & Hle). simpl. pose proof (tefv_lookup Θ o e He). lia.
Qed.

Lemma tefv_gen σ c Θ Θh : thage c Θ Θh → tefv (tenv_pinst σ Θh) ≤ tefv Θ.
Proof.
  intros Hth. apply tefv_le. intros o e' He'. unfold tenv_pinst in He'. rewrite lookup_fmap in He'.
  specialize (Hth o). destruct (Θh !! o) as [eh|]; [|done]. simpl in He'. injection He' as <-.
  destruct (Θ !! o) as [e|]; [|done]. exists e. split; [done|].
  destruct Hth as (Hs & _). simpl. unfold pinst_sty. by rewrite Hs.
Qed.

Lemma tfv_tage c T T' : tage c T T' → tfv T' = tfv T.
Proof. induction 1; simpl; congruence. Qed.

Lemma lfv_lage c Δ Δ' : lage c Δ Δ' → lfv Δ' = lfv Δ.
Proof. induction 1; simpl; [done|done|]. by rewrite (tfv_tage _ _ _ H), IHlage. Qed.

Lemma box_inst_length M k : length (box_inst M k) = k.
Proof. unfold box_inst. by rewrite length_fmap, length_seq. Qed.

Lemma box_inst_lookup M k i : i < k → box_inst M k !! i = Some (SVar (M + i)).
Proof. intros Hi. unfold box_inst. rewrite list_lookup_fmap, lookup_seq_lt by done. done. Qed.

Lemma sinsts_box_inst N M k : sinsts N (box_inst M k).
Proof.
  unfold box_inst. split; [split|intros _]; apply Forall_fmap, Forall_forall; intros i _; done.
Qed.
