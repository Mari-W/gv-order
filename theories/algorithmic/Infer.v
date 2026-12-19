(** * Constraint inference for channel creation

    A surface term [iexpr] is an annotated term in which a let-bound
    creation [SLetNew S m1 m2 U s] carries no constraint. It stands for

      newopen C S m1 m2 U t = let ⟨x, ∗⟩ = ⟨new[C, S, m1, m2], ∗⟩ in
                              open∃[U] x in open∧ x in t

    for a constraint C that the inference computes.

      isyn d Θ Δ F s t T c Q P        ichk d Θ Δ F s t T c Q P

    reads like [syn] and [chk] of algorithmic/Algo.v with Γ removed. t is
    the elaborated annotated term, d the number of point variables in
    scope. Q collects the facts the derivation asks of Γ, the emissions,
    and P every other premise that reads Γ, the post-checks. A premise
    that asks [slt] becomes an emission, the other premises are those of
    the algorithmic rule. The inference never decides a fact.

    At [SLetNew] the body's emissions live under the new base, variable
    0. A fact one of whose points lies in the tree of variable 0 goes into
    the inferred constraint [infC]. Every other fact is the shift of an
    outer fact and travels outward ([pass]), and so do the bridges of the
    inferred constraint ([bq]), which makes the opening conservative.
    The creation opens its existential by E-Open-Ex and its conjunction
    by E-Open-And, and the body sees the context [hc_new C Γ], which
    derives what [hc_open 1 C Γ] derives ([slt_gen_box_iff]).

    An open of a conjunction elsewhere ([SOpen true]) adds a constraint
    to Γ that no outer context needs to derive (E-Open-And, 2026-12-19,
    open-split). Its facts stay post-checks under the extended context
    and emit nothing, so the emissions of a creation do not see the
    facts its body asks under such an open.

    - [infer_sound]: an inferred term types under every Γ that entails the
      emissions and passes the post-checks.
    - [infer_complete]: whenever some choice of constraints types the
      surface term, the inference succeeds with the same type and cost,
      and Γ entails every emission.
    - [infer_det]: the inference is a partial function of its inputs.
    - [letnew_principal], [infC_principal]: every fact of an inferred
      constraint holds under any constraint C′ that types the creation.
    - [infC_cons_open], [infer_acyc_principal], [infC_new_ok_df]: the
      bridge condition of an inferred constraint follows from the
      emissions, and acyclicity follows from any irreflexive context
      that entails the inferred facts.

    Design: .claude/notes/redesign/infer-new-2026-12-10.md. *)

From GV Require Export algorithmic.Decide.
From GV Require Import static.PointSubst static.PointSubstTyped.

(** ** Emissions *)

Definition holds (W : sworld) (Γ : hctx) (Q : fact → Prop) : Prop :=
  ∀ x y, Q (FLt x y) → slt W Γ x y.

Definition qnil : fact → Prop := λ _, False.
Definition qor (Q1 Q2 : fact → Prop) : fact → Prop := λ g, Q1 g ∨ Q2 g.
Definition ptrue : hctx → Prop := λ _, True.
Definition pand (P1 P2 : hctx → Prop) : hctx → Prop := λ Γ, P1 Γ ∧ P2 Γ.

Lemma holds_nil W Γ : holds W Γ qnil.
Proof. by intros ? ? []. Qed.

Lemma holds_or W Γ Q1 Q2 : holds W Γ (qor Q1 Q2) ↔ holds W Γ Q1 ∧ holds W Γ Q2.
Proof.
  split.
  - intros H. split; intros x y Hq; apply H; [by left|by right].
  - intros [H1 H2] x y [Hq|Hq]; [by apply H1|by apply H2].
Qed.

(** {u} ≺ F: the facts u ≺ y for the points of F and u ≺ v for the rest
    above v unless u = v. The rest "everything" admits no point. *)
Definition e_ubs (ub : option point) (F : sfuture) : fact → Prop :=
  λ g, match ub with
       | None => False
       | Some x => (∃ y, y ∈ F.1 ∧ g = FLt x y) ∨ (∃ u, F.2 = Some (RAbove u) ∧ x ≠ u ∧ g = FLt x u)
       end.

Definition s_ubs (ub : option point) (F : sfuture) : Prop := ub = None ∨ F.2 ≠ Some RAll.

Lemma ub_below_s_iff W Γ ub F : ub_below_s W Γ ub F ↔ s_ubs ub F ∧ holds W Γ (e_ubs ub F).
Proof.
  destruct ub as [x|]; simpl.
  - split.
    + intros [H1 H2]. split.
      * right. intros E. exact (H2 RAll E).
      * intros a b [(y & Hy & E)|(u & Hu & Hne & E)]; injection E as <- <-; [by apply H1|].
        destruct (H2 _ Hu) as [->|H]; [done|exact H].
    + intros [Hs Hh]. split.
      * intros y Hy. apply Hh. left. by exists y.
      * intros [u|] Hr; simpl.
        -- destruct (decide (x = u)) as [->|Hne]; [by left|right]. apply Hh. right. by exists u.
        -- destruct Hs as [Hs|Hs]; [discriminate|contradiction].
  - split; [|done]. intros _. split; [by left|apply holds_nil].
Qed.

Definition e_ubu (ub : ubound) (F : sfuture) : fact → Prop :=
  match ub with UPt x => e_ubs (Some x) F | _ => qnil end.

Definition s_ubu (ub : ubound) (F : sfuture) : Prop :=
  match ub with UNone => True | UPt x => s_ubs (Some x) F | UTop => F = (∅, None) end.

Lemma ub_below_u_iff W Γ ub F : ub_below_u W Γ ub F ↔ s_ubu ub F ∧ holds W Γ (e_ubu ub F).
Proof.
  destruct ub as [|x|]; simpl.
  - split; [intros _; split; [done|apply holds_nil]|done].
  - exact (ub_below_s_iff W Γ (Some x) F).
  - split; [intros H; split; [done|apply holds_nil]|by intros [H _]].
Qed.

Definition e_bty (x : point) (T : ty) : fact → Prop := λ g, ∃ y, y ∈ heads T ∧ g = FLt x y.

Lemma below_ty_iff W Γ x T : below_ty W Γ x T ↔ hbot T = false ∧ holds W Γ (e_bty x T).
Proof.
  unfold below_ty. split.
  - intros [Hb H]. split; [done|]. intros a b (y & Hy & E). injection E as <- <-. by apply H.
  - intros [Hb H]. split; [done|]. intros y Hy. apply H. by exists y.
Qed.

Definition e_lbx (lb : lbound) (H : gset point) : fact → Prop :=
  λ g, match lb with LPt x => ∃ y, y ∈ H ∧ x ≠ y ∧ g = FLt x y | _ => False end.

Definition s_lbx (lb : lbound) (H : gset point) (b : bool) : Prop :=
  match lb with LBot => True | LNone => H = ∅ ∧ b = false | LPt _ => b = false end.

Lemma lbx_below_h_iff W Γ lb H b :
  lbx_below_h W Γ lb H b ↔ s_lbx lb H b ∧ holds W Γ (e_lbx lb H).
Proof.
  destruct lb as [| |x0]; simpl.
  - split; [intros Hl; split; [done|intros ? ? []]|by intros [? _]].
  - split; [intros _; split; [done|intros ? ? []]|done].
  - split.
    + intros [Hl Hb]. split; [done|]. intros a c (y0 & Hy & Hne & E). injection E as E1 E2. subst.
      by destruct (Hl y0 Hy) as [?|?].
    + intros [Hb Hh]. split; [|done]. intros y0 Hy.
      destruct (decide (x0 = y0)) as [E|Hne]; [by left|right]. apply Hh. by exists y0.
Qed.

(** ** Scopes

    A fact touches the tree of the m new variables when one of its
    points does. A fact that does not is the shift of an outer fact. *)
Definition tfact (m : nat) (g : fact) : Prop :=
  match g with FLt x y => in_tree m x ∨ in_tree m y end.

Definition pass (m : nat) (Q : fact → Prop) : fact → Prop :=
  λ g, Q (fact_map (pt_inst (pshift m)) g).

Definition treeq (m : nat) (Q : fact → Prop) : fact → Prop := λ g, Q g ∧ tfact m g.

Lemma holds_open_split W Γ m C Q :
  holds W Γ (pass m Q) → holds W (hc_open m C Γ) (treeq m Q) → holds W (hc_open m C Γ) Q.
Proof.
  intros Hp Ht x y Hq.
  destruct (in_tree_dec m x) as [Hx|Hx]; [apply Ht; split; [done|by left]|].
  destruct (in_tree_dec m y) as [Hy|Hy]; [apply Ht; split; [done|by right]|].
  rewrite <-(unb_shift m x Hx), <-(unb_shift m y Hy).
  apply slt_open_shift. apply Hp. unfold pass. simpl. by rewrite !unb_shift.
Qed.

Lemma pass_holds W Γ m C Q :
  cons_open W Γ m C → holds W (hc_open m C Γ) Q → holds W Γ (pass m Q).
Proof. intros Hc HQ x y Hq. apply (cons_open_conservative W Γ m C Hc). by apply HQ. Qed.

(** The context of the body of a creation, after E-Open-Ex and
    E-Open-And. *)
Definition hc_new (C : bcs) (Γ : hctx) : hctx := hc_open 0 (bcs_bind 1 C) (hc_open 1 bcs_true Γ).

Lemma holds_hc_new W Γ C Q : holds W (hc_new C Γ) Q ↔ holds W (hc_open 1 C Γ) Q.
Proof.
  unfold hc_new, holds. split; intros H x y Hq; apply slt_gen_box_iff; by apply H.
Qed.

(** ** The inferred constraint

    The facts of the body that touch the tree of the new base and that
    the environment [ids d] of the d outer points can state. *)
Definition infC (d : nat) (Q : fact → Prop) : bcs :=
  BCs (ids d) (λ g, Q g ∧ tfact 1 g ∧ fact_scoped (1 + d) g).

(** Tree facts the environment cannot state: a post-check. *)
Definition stuck (d : nat) (Q : fact → Prop) : fact → Prop :=
  λ g, Q g ∧ tfact 1 g ∧ ¬ fact_scoped (1 + d) g.

(** The bridges of C, read as facts between outer points. *)
Definition bq (C : bcs) : fact → Prop :=
  λ g, ∃ z y, bridge_at 1 C z y ∧ g = FLt (outer_pt 1 C z) (outer_pt 1 C y).

Global Instance infer_pn_vb_dec k p : Decision (pn_vb k p).
Proof. induction p; simpl; apply _. Defined.

Global Instance infer_fact_scoped_dec k g : Decision (fact_scoped k g).
Proof. destruct g; simpl; apply _. Defined.

Lemma pvar_eq a b : a = b → pvar a = pvar b.
Proof. by intros ->. Qed.

(** The hypothesis of [hc_open 1 (infC d Q) Γ] reads a scoped fact back
    as itself. *)
Lemma infC_pt d z : pn_vb (1 + d) (pt_name z) →
  pt_inst (plist (ids 1)) (pt_inst (pup 1 (plist (pt_inst (pshift 1) <$> ids d))) z) = z.
Proof.
  intros Hz. rewrite pt_inst_comp. transitivity (pt_inst pvar z); [|apply pt_inst_pvar].
  apply pt_inst_ext_root. intros a Ha. apply pn_vb_root in Hz as (a' & Ha' & Hlt).
  unfold pt_root in Ha. rewrite Ha in Ha'. injection Ha' as <-.
  unfold compose, pup. destruct (decide (a < 1)) as [H0|H0].
  - rewrite pt_inst_pvar_at. unfold plist. rewrite ids_lookup by lia.
    apply pvar_eq. lia.
  - unfold plist at 2. rewrite list_lookup_fmap, ids_lookup by lia. simpl.
    rewrite pt_inst_pvar_at. unfold pshift. rewrite !pt_inst_pvar_at.
    unfold plist. rewrite lookup_ge_None_2 by (rewrite length_ids; lia).
    rewrite length_ids. apply pvar_eq. lia.
Qed.

Lemma infC_slt W Γ d Q x y :
  bc_facts (infC d Q) (FLt x y) → slt W (hc_open 1 (infC d Q) Γ) x y.
Proof.
  intros (Hq & Ht & Hs). apply fl_h. exists (bcs_inst (pshift 1) (infC d Q)), (ids 1). split.
  - unfold hc_open. simpl. apply elem_of_app. right. by left.
  - exists (fact_map (pt_inst (pup 1 (plist (pt_inst (pshift 1) <$> ids d)))) (FLt x y)). split.
    + exists (FLt x y). split; [done|]. split; [|done].
      cbn [bc_env bcs_inst infC]. rewrite length_fmap, length_ids, length_ids. exact Hs.
    + destruct Hs as [Hx Hy]. cbn [fact_map]. by rewrite !infC_pt.
Qed.

(** An outer point of the inferred constraint is the shift of its outer
    reading. *)
Lemma infC_outer d Q z : ¬ in_tree 1 z → pn_vb (1 + d) (pt_name z) →
  pt_inst (pshift 1) (outer_pt 1 (infC d Q) z) = z.
Proof.
  intros Hn Hz. unfold outer_pt. cbn [bc_env infC]. rewrite pt_inst_comp.
  transitivity (pt_inst pvar z); [|apply pt_inst_pvar].
  apply pt_inst_ext_root. intros a Ha. apply pn_vb_root in Hz as (a' & Ha' & Hlt).
  unfold pt_root in Ha. rewrite Ha in Ha'. injection Ha' as <-.
  assert (1 ≤ a) as H1.
  { destruct (decide (1 ≤ a)) as [|Hlt1]; [done|]. exfalso. apply Hn, in_tree_root.
    exists a. split; [done|lia]. }
  unfold compose, plist. rewrite lookup_app_r by (rewrite length_ids; lia).
  rewrite length_ids, ids_lookup by lia. rewrite pt_inst_pvar_at. unfold pshift.
  apply pvar_eq. lia.
Qed.

(** An inferred constraint without exits has no bridge. *)
Lemma bq_infC_noexit d Q g :
  (∀ x y, bc_facts (infC d Q) (FLt x y) → in_tree 1 x → in_tree 1 y) → ¬ bq (infC d Q) g.
Proof.
  intros Hx (z & y & (Hz & Hy & Hp) & _).
  destruct Hp as [[(_ & Ht & _) _]|(v & u & _ & _ & _ & [Huy _])].
  - by destruct Ht.
  - pose proof Huy as Hf. destruct Huy as (_ & [Hu|Hy'] & _); [by apply Hy, (Hx u y Hf)|done].
Qed.

Lemma infC_cons_open W Γ d Q : holds W Γ (bq (infC d Q)) → cons_open W Γ 1 (infC d Q).
Proof. intros H z y Hb. apply H. by exists z, y. Qed.

Lemma holds_letnew_body W Γ d Q :
  holds W Γ (pass 1 Q) → holds W (hc_new (infC d Q) Γ) (stuck d Q) →
  holds W (hc_new (infC d Q) Γ) Q.
Proof.
  rewrite !holds_hc_new. intros Hp Hs. apply holds_open_split; [done|]. intros x y [Hq Ht].
  destruct (decide (fact_scoped (1 + d) (FLt x y))) as [Hsc|Hsc].
  - by apply infC_slt.
  - by apply Hs.
Qed.

(** The emissions of a creation hold under any C′ that types it. *)
Lemma letnew_holds W Γ C' d Q :
  cons_open W Γ 1 C' → holds W (hc_new C' Γ) Q → holds W Γ (qor (pass 1 Q) (bq (infC d Q))).
Proof.
  rewrite holds_hc_new. intros Hc HQ. apply holds_or. split; [by apply (pass_holds W Γ 1 C')|].
  intros a b (z & y & (Hz & Hy & Hp) & E). injection E as -> ->.
  assert (pn_vb (1 + d) (pt_name z) ∧ pn_vb (1 + d) (pt_name y)) as [Hzs Hys].
  { destruct Hp as [[_ [Hzs Hys]]|(v & u & [_ [Hzs _]] & _ & _ & [_ [_ Hys]])];
      cbn [bc_env infC] in *; rewrite length_ids in *; done. }
  assert (slt W (hc_open 1 C' Γ) z y) as Hzy.
  { destruct Hp as [[Hf _]|(v & u & [Hzv _] & Hv & Hvu & [Huy _])].
    - apply HQ. exact (proj1 Hf).
    - eapply sl_trans; [apply HQ; exact (proj1 Hzv)|].
      clear -HQ Hvu Huy. induction Hvu as [v|v w u Hs _ IH].
      + apply HQ. exact (proj1 Huy).
      + eapply sl_trans; [|apply IH; exact Huy].
        destruct Hs as (_ & _ & [[Hf _]|[->| ->]]); [apply HQ; exact (proj1 Hf)|apply sl_po|].
        apply sl_w, sw_lt_dpo. }
  apply (cons_open_conservative W Γ 1 C' Hc). by rewrite !infC_outer.
Qed.

(** Every fact of the inferred constraint holds under C′. *)
Lemma infC_principal W Γ' d Q :
  holds W Γ' Q → ∀ x y, bc_facts (infC d Q) (FLt x y) → slt W Γ' x y.
Proof. intros HQ x y [Hq _]. by apply HQ. Qed.

(** Acyclicity of the inferred constraint follows from any context that
    entails its facts and is irreflexive on the tree of the new base. *)
Lemma infer_acyc_principal W Γ' C :
  (∀ x y, bc_facts C (FLt x y) → slt W Γ' x y) →
  (∀ x, in_tree0 x → ¬ slt W Γ' x x) → tree_acyclic C.
Proof.
  intros HC Hirr x Hx Hc. apply (Hirr x Hx).
  assert (∀ a b, new_step C a b → slt W Γ' a b) as Hs.
  { intros a b (_ & _ & [[Hf _]|[->| ->]]); [by apply HC|apply sl_po|apply sl_w, sw_lt_dpo]. }
  assert (∀ a b, tc (new_step C) a b → slt W Γ' a b) as Ht.
  { intros a b Hab. induction Hab as [a b H|a b c H _ IH].
    - exact (Hs a b H).
    - eapply sl_trans; [exact (Hs a b H)|exact IH]. }
  exact (Ht x x Hc).
Qed.

(** In the deadlock-free mode the only post-check of an inferred
    creation that the emissions leave open is acyclicity. *)
Lemma infC_new_ok_df W Γ d Q :
  holds W Γ (bq (infC d Q)) → tree_acyclic (infC d Q) → new_ok None W Γ (infC d Q).
Proof. intros Hb Ht. apply acyc_new_ok. split; [done|by apply infC_cons_open]. Qed.

(** ** Surface terms *)

Inductive iexpr :=
  | SVr (x : nat)
  | SUnit
  | SChan (o : cend)
  | SLam (s : iexpr)
  | SApp (s1 s2 : iexpr)
  | SPair (s1 s2 : iexpr)
  | SLetU (s1 s2 : iexpr)
  | SLetP (s1 s2 : iexpr)
  | SInj (b : bool) (s : iexpr)
  | SCase (s s1 s2 : iexpr)
  | SBox (s : iexpr)
  | SNewC (C : bcs) (S : sty) (m1 m2 : tix)
  | SNewAt (y : point) (S : sty) (m1 m2 : tix)
  | SOp (k : prim) (s : iexpr)
  | SForce (s : iexpr)
  | SInstP (xs : list point) (s : iexpr)
  | SInstS (ss : list sty) (s : iexpr)
  | SInstC (s : iexpr)
  | SGenP (s : iexpr)
  | SGenS (s : iexpr)
  | SGenC (s : iexpr)
  | SAsc (T : ty) (c : fuel) (s : iexpr)
  | SPack (xs : list point) (s : iexpr)
  | SConj (s : iexpr)
  | SOpen (b : bool) (i : nat) (U : ty) (s : iexpr)
  | SLetNew (S : sty) (m1 m2 : tix) (U : ty) (s : iexpr)
  | SRec (T : ty) (s : iexpr).

Definition newopen (C : bcs) (S : sty) (m1 m2 : tix) (U : ty) (t : aexpr) : aexpr :=
  ALetP (APair (ANew C S m1 m2) AUnit) (AOpen false 1 U (AOpenC true 1 t)).

Definition newpair (S : sty) (m1 m2 : tix) : ty :=
  TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2).

(** t elaborates s with some constraint at each let-bound creation. *)
Inductive sel : iexpr → aexpr → Prop :=
  | sel_var x : sel (SVr x) (AVar x)
  | sel_unit : sel SUnit AUnit
  | sel_chan o : sel (SChan o) (AChan o)
  | sel_lam s t : sel s t → sel (SLam s) (ALam t)
  | sel_app s1 s2 t1 t2 : sel s1 t1 → sel s2 t2 → sel (SApp s1 s2) (AApp t1 t2)
  | sel_pair s1 s2 t1 t2 : sel s1 t1 → sel s2 t2 → sel (SPair s1 s2) (APair t1 t2)
  | sel_letu s1 s2 t1 t2 : sel s1 t1 → sel s2 t2 → sel (SLetU s1 s2) (ALetU t1 t2)
  | sel_letp s1 s2 t1 t2 : sel s1 t1 → sel s2 t2 → sel (SLetP s1 s2) (ALetP t1 t2)
  | sel_inj b s t : sel s t → sel (SInj b s) (AInj b t)
  | sel_case s s1 s2 t t1 t2 : sel s t → sel s1 t1 → sel s2 t2 → sel (SCase s s1 s2) (ACase t t1 t2)
  | sel_box s t : sel s t → sel (SBox s) (ABox t)
  | sel_newc C S m1 m2 : sel (SNewC C S m1 m2) (ANew C S m1 m2)
  | sel_newat y S m1 m2 : sel (SNewAt y S m1 m2) (ANewAt y S m1 m2)
  | sel_op k s t : sel s t → sel (SOp k s) (AOp k t)
  | sel_force s t : sel s t → sel (SForce s) (AForce t)
  | sel_instp xs s t : sel s t → sel (SInstP xs s) (AInstP xs t)
  | sel_insts ss s t : sel s t → sel (SInstS ss s) (AInstS ss t)
  | sel_instc s t : sel s t → sel (SInstC s) (AInstC t)
  | sel_genp s t : sel s t → sel (SGenP s) (AGenP t)
  | sel_gens s t : sel s t → sel (SGenS s) (AGenS t)
  | sel_genc s t : sel s t → sel (SGenC s) (AGenC t)
  | sel_asc T c s t : sel s t → sel (SAsc T c s) (AAsc T c t)
  | sel_pack xs s t : sel s t → sel (SPack xs s) (APack xs t)
  | sel_conj s t : sel s t → sel (SConj s) (AConj t)
  | sel_open b i U s t : sel s t → sel (SOpen b i U s) (AOpen b i U t)
  | sel_letnew C S m1 m2 U s t : sel s t → sel (SLetNew S m1 m2 U s) (newopen C S m1 m2 U t)
  | sel_rec T s t : sel s t → sel (SRec T s) (ARec T t).



Lemma sel_by_sub s t t' : sel s t → sel s t' → by_syn t = by_syn t'.
Proof. intros H H'. destruct H; inversion H'; subst; done. Qed.

(** The erasure of a surface term, the erasure of each elaboration. *)
Fixpoint surf_erase (s : iexpr) : expr :=
  match s with
  | SVr x => Var x
  | SUnit => EUnit
  | SChan o => Chan o
  | SLam s => Lam (surf_erase s)
  | SApp s1 s2 => App (surf_erase s1) (surf_erase s2)
  | SPair s1 s2 => Pair (surf_erase s1) (surf_erase s2)
  | SLetU s1 s2 => LetU (surf_erase s1) (surf_erase s2)
  | SLetP s1 s2 => LetP (surf_erase s1) (surf_erase s2)
  | SInj b s => Inj b (surf_erase s)
  | SCase s s1 s2 => Case (surf_erase s) (surf_erase s1) (surf_erase s2)
  | SBox s => EBox (surf_erase s)
  | SNewC _ _ _ _ | SNewAt _ _ _ _ => ENew
  | SOp k s => Op k (surf_erase s)
  | SForce s => EForce (surf_erase s)
  | SInstP _ s | SInstS _ s | SInstC s | SGenP s | SGenS s | SGenC s
  | SAsc _ _ s | SPack _ s | SConj s | SOpen _ _ _ s => surf_erase s
  | SLetNew _ _ _ _ s => LetP (Pair ENew EUnit) (surf_erase s)
  | SRec _ s => derec (surf_erase s)
  end.

Lemma sel_surf_erase s t : sel s t → erase t = surf_erase s.
Proof. induction 1; unfold newopen; simpl; congruence. Qed.

Lemma sel_erase s t t' : sel s t → sel s t' → erase t = erase t'.
Proof. intros H H'. by rewrite (sel_surf_erase _ _ H), (sel_surf_erase _ _ H'). Qed.

(** The constraints of the creations of an annotated term, in order. *)
Fixpoint anews (t : aexpr) : list bcs :=
  match t with
  | ANew C _ _ _ => C :: nil
  | ALam t | AInj _ t | ABox t | AOp _ t | AForce t | AInstP _ t | AInstS _ t | AInstC t
  | AGenP t | AGenS t | AGenC t | AAsc _ _ t
  | APack _ t | AConj t | AOpen _ _ _ t | ARec _ t | AOpenC _ _ t => anews t
  | AApp t1 t2 | APair t1 t2 | ALetU t1 t2 | ALetP t1 t2 => anews t1 ++ anews t2
  | ACase t t1 t2 => anews t ++ anews t1 ++ anews t2
  | _ => []
  end.

Lemma lenv_open1 Pr Tx Δ :
  <[1 := Some Pr]> (lenv_pinst (pshift 1) (Some TUnit :: Some Tx :: Δ)) =
  Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ.
Proof. done. Qed.

Lemma ie_dom_single (Θ : tenv) o e : dom Θ = {[o]} → Θ !! o = Some e → Θ = {[o := e]}.
Proof.
  intros Hd He. apply map_eq. intros o'. destruct (decide (o' = o)) as [->|Hne].
  - by rewrite lookup_singleton_eq.
  - rewrite lookup_singleton_ne by done. apply not_elem_of_dom. rewrite Hd. set_solver.
Qed.

(** ** The inference *)

Section infer.
  Context (W : sworld) (N : mode).

  (** The post-check of an inferred creation and its body. *)
  Definition p_new (d : nat) (Q : fact → Prop) (P : hctx → Prop) : hctx → Prop :=
    λ Γ, new_ok N W Γ (infC d Q) ∧ holds W (hc_new (infC d Q) Γ) (stuck d Q) ∧
         P (hc_new (infC d Q) Γ).

  Definition q_new (d : nat) (Q : fact → Prop) : fact → Prop := qor (pass 1 Q) (bq (infC d Q)).

  Inductive isyn : nat → tenv → lenv → sfuture → iexpr → aexpr → ty → fuel →
                   (fact → Prop) → (hctx → Prop) → Prop :=
    | i_unit d Δ F :
        lenv_unl Δ →
        isyn d ∅ Δ F SUnit AUnit TUnit (Some 0) qnil ptrue
    | i_var d Δ F x T :
        lenv_only Δ x T →
        isyn d ∅ Δ F (SVr x) (AVar x) T (Some 0) qnil ptrue
    | i_chan d Θ Δ F o S x a m :
        Θ !! o = Some (TE S x a m) → dom Θ = {[o]} → lenv_unl Δ → fle a m.1 →
        isyn d Θ Δ F (SChan o) (AChan o) (TSess S x a m) (Some 0) qnil ptrue
    | i_app d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 ub lb c T U a1 c1 c2 T2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 (TLolli ub lb c T U a1) c1 Q1 P1 →
        s_ubu ub F →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        isyn d Θ2' Δ2' (sf_unionb F (lb_heads lb) (lb_bot lb)) s2 t2 T2 c2 Q2 P2 → crT T2 T →
        fle c2 a1 →
        isyn d Θ Δ F (SApp s1 s2) (AApp t1 t2) U (fadd c1 (fadd c2 c))
          (qor (qor Q1 Q2) (e_ubu ub F)) (pand P1 P2)
    | i_pair d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T1 T1' T2 c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 T1 c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        isyn d Θ2' Δ2' (sf_unionb F (heads T1) (hbot T1)) s2 t2 T2 c2 Q2 P2 →
        tage c2 T1 T1' →
        isyn d Θ Δ F (SPair s1 s2) (APair t1 t2) (TProd T1' T2) (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_letu d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        ichk d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 TUnit c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        isyn d Θ2' Δ2' F s2 t2 T c2 Q2 P2 →
        isyn d Θ Δ F (SLetU s1 s2) (ALetU t1 t2) T (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_letp d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T1 T2 T c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 (TProd T1 T2) c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        isyn d Θ2' (Some T2 :: Some T1 :: Δ2') F s2 t2 T c2 Q2 P2 →
        isyn d Θ Δ F (SLetP s1 s2) (ALetP t1 t2) T (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_force d Θ Δ F s t ub c U c0 Q P :
        isyn d Θ Δ F s t (TBox ub c U) c0 Q P →
        s_ubs ub F →
        isyn d Θ Δ F (SForce s) (AForce t) U (fadd c0 (fadd (Some 1) c)) (qor Q (e_ubs ub F)) P
    | i_instp d Θ Δ F s t m T xs c Q P :
        isyn d Θ Δ F s t (TAllP m T) c Q P → length xs = m →
        isyn d Θ Δ F (SInstP xs s) (AInstP xs t) (ty_inst xs T) c Q P
    | i_insts d Θ Δ F s t k T ss c Q P :
        isyn d Θ Δ F s t (TAllS k T) c Q P → length ss = k → sinsts N ss →
        isyn d Θ Δ F (SInstS ss s) (AInstS ss t) (sinst_ty (slist ss) T) c Q P
    | i_instc d Θ Δ F s t lb C T a c Q P :
        isyn d Θ Δ F s t (TImp lb C T a) c Q P →
        isyn d Θ Δ F (SInstC s) (AInstC t) T c (qor Q (bcs_at C [])) P
    | i_send d Θ Δ F s t S0 x m T S aS mS Tp Tp' c0 Q P :
        isyn d Θ Δ F s t (TProd Tp (TSess S0 x aS mS)) c0 Q P →
        unfoldS S0 = SSeq (SSnd m T) S → pscoped m T → hbot (payload_at m T x) = false →
        s_ubs (Some x) F →
        tage (Some 1) Tp Tp' →
        isyn d Θ Δ F (SOp PSend s) (AOp PSend t) (TSess S x⁺ mS.1 mS) (fadd c0 (Some 1))
          (qor (qor Q (e_bty x (payload_at m T x))) (e_ubs (Some x) F))
          (pand P (λ _, crT Tp' (payload_at m T x)))
    | i_recv d Θ Δ F s t S0 x m T S a mS c0 Q P :
        isyn d Θ Δ F s t (TSess S0 x a mS) c0 Q P →
        unfoldS S0 = SSeq (SRcv m T) S → pscoped m T →
        s_ubs (Some x) F →
        isyn d Θ Δ F (SOp PRecv s) (AOp PRecv t) (TProd (payload_at m T x) (TSess S x⁺ mS.1 mS))
          (fadd c0 (Some 1)) (qor Q (e_ubs (Some x) F)) P
    | i_close d Θ Δ F s t S0 x a mS c0 Q P :
        isyn d Θ Δ F s t (TSess S0 x a mS) c0 Q P →
        unfoldS S0 = SEnd →
        s_ubs (Some x) F →
        isyn d Θ Δ F (SOp PClose s) (AOp PClose t) TUnit (fadd c0 (Some 1)) (qor Q (e_ubs (Some x) F)) P
    | i_select (i : bool) d Θ Δ F s t S0 x S1 S2 a mS c0 Q P :
        isyn d Θ Δ F s t (TSess S0 x a mS) c0 Q P →
        unfoldS S0 = SPlus S1 S2 →
        s_ubs (Some x) F →
        isyn d Θ Δ F (SOp (PSel i) s) (AOp (PSel i) t) (TSess (if i then S2 else S1) (sel_pt x i) mS.1 mS)
          (fadd c0 (Some 1)) (qor Q (e_ubs (Some x) F)) P
    | i_branch d Θ Δ F s t S0 x S1 S2 a mS c0 Q P :
        isyn d Θ Δ F s t (TSess S0 x a mS) c0 Q P →
        unfoldS S0 = SWith S1 S2 →
        s_ubs (Some x) F →
        isyn d Θ Δ F (SOp PBra s) (AOp PBra t)
          (TSum (TSess S1 (bra_pt x false) mS.1 mS) (TSess S2 (bra_pt x true) mS.1 mS))
          (fadd c0 (Some 1)) (qor Q (e_ubs (Some x) F)) P
    | i_link d Θ Δ F s t S x a1 m1 a2 m2 c0 Q P :
        isyn d Θ Δ F s t (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) c0 Q P →
        tlink a1 m2 → tlink a2 m1 → lhead S →
        isyn d Θ Δ F (SOp PLink s) (AOp PLink t) TUnit c0 Q P
    | i_discard d Θ Δ F s t S0 x a mS c0 Q P :
        isyn d Θ Δ F s t (TSess S0 x a mS) c0 Q P →
        idle S0 →
        isyn d Θ Δ F (SOp PDiscard s) (AOp PDiscard t) TUnit c0 Q P
    | i_spawn d Θ Δ F s t ub lb c' a c0 Q P :
        isyn d Θ Δ F s t (TLolli ub lb c' TUnit TUnit a) c0 Q P →
        isyn d Θ Δ F (SOp PSpawn s) (AOp PSpawn t) TUnit c0 Q P
    | i_new d Δ F C S m1 m2 :
        lenv_unl Δ → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
        isyn d ∅ Δ F (SNewC C S m1 m2) (ANew C S m1 m2) (TEx LBot 1 C (newpair S m1 m2)) (Some 0)
          qnil (λ Γ, new_ok N W Γ C)
    | i_new_at d Δ F y S m1 m2 :
        lenv_unl Δ → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
        isyn d ∅ Δ F (SNewAt y S m1 m2) (ANewAt y S m1 m2)
          (TProd (TSess S y m1.1 m1) (TSess (dual S) y‾ m2.1 m2)) (Some 0) qnil ptrue
    | i_asc d Θ Δ F s t T c c' Q P :
        ichk d Θ Δ F s t T c Q P → fle c c' →
        isyn d Θ Δ F (SAsc T c' s) (AAsc T c' t) T c Q P
    | i_open d Θ Δ F s t b i T0 m C T U c Q P :
        Δ !! i = Some (Some T0) → aopen b T0 m C T → ¬ unlimited T →
        ichk (m + d) (tenv_pinst (pshift m) Θ) (<[i := Some T]> (lenv_pinst (pshift m) Δ))
          (sf_pinst (pshift m) F) s t (pinst_ty (pshift m) U) c Q P →
        isyn d Θ Δ F (SOpen b i U s) (AOpen b i U t) U c (if b then qnil else pass m Q)
          (λ Γ, holds W (hc_open m C Γ) (if b then Q else treeq m Q) ∧ P (hc_open m C Γ))
    | i_letnew d Θ Θ1 Θ2 Θ12 Θ2' Δ Δ1 Δ2 Δ11 Δ12 Δ12' Δ2' F S m1 m2 U s t Pr c2 Q P :
        tpart (Pair ENew EUnit) Θ = (Θ1, Θ2) → lpart (Pair ENew EUnit) Δ = (Δ1, Δ2) →
        tpart ENew Θ1 = (∅, Θ12) → lpart ENew Δ1 = (Δ11, Δ12) →
        lenv_unl Δ11 → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
        thage (Some 0) Θ12 ∅ → lage (Some 0) Δ12 Δ12' → lenv_unl Δ12' →
        tage (Some 0) (newpair S m1 m2) Pr → ¬ unlimited Pr →
        thage (fadd (Some 0) (Some 0)) Θ2 Θ2' → lage (fadd (Some 0) (Some 0)) Δ2 Δ2' →
        ichk (1 + d) (tenv_pinst (pshift 1) Θ2') (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ2')
          (sf_pinst (pshift 1) F) s t (pinst_ty (pshift 1) U) c2 Q P →
        isyn d Θ Δ F (SLetNew S m1 m2 U s) (newopen (infC d Q) S m1 m2 U t) U
          (fadd (fadd (Some 0) (Some 0)) c2) (q_new d Q) (p_new d Q P)
    | i_rec d Δ F s t T c Q P :
        lenv_unl Δ → tcontr T → recable (surf_erase s) →
        ichk d ∅ (Some T :: Δ) F s t T c Q P →
        isyn d ∅ Δ F (SRec T s) (ARec T t) T c Q P

  with ichk : nat → tenv → lenv → sfuture → iexpr → aexpr → ty → fuel →
              (fact → Prop) → (hctx → Prop) → Prop :=
    | i_lam d Θ Θh Δ Δh F s t T U ub lb c a c0 Q P :
        s_lbx lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh → tcontr T →
        ichk d Θh (Some T :: Δh) (abs_fut ub) s t U c0 Q P → fle c0 c →
        ichk d Θ Δ F (SLam s) (ALam t) (TLolli ub lb c T U a) (Some 0)
          (qor Q (e_lbx lb (tenv_heads Θ ∪ lenv_heads Δ))) P
    | i_inj (i : bool) d Θ Δ F s t T U c Q P :
        tcontr (TSum T U) →
        ichk d Θ Δ F s t (if i then U else T) c Q P →
        ichk d Θ Δ F (SInj i s) (AInj i t) (TSum T U) c Q P
    | i_case d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s s1 s2 t t1 t2 T1 T2 T c0 c1 c2 Q Q1 Q2 P P1 P2 :
        tpart (surf_erase s) Θ = (Θ1, Θ2) → lpart (surf_erase s) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s t (TSum T1 T2) c0 Q P →
        thage c0 Θ2 Θ2' → lage c0 Δ2 Δ2' →
        ichk d Θ2' (Some T1 :: Δ2') F s1 t1 T c1 Q1 P1 →
        ichk d Θ2' (Some T2 :: Δ2') F s2 t2 T c2 Q2 P2 →
        ichk d Θ Δ F (SCase s s1 s2) (ACase t t1 t2) T (fadd c0 (fmax c1 c2))
          (qor Q (qor Q1 Q2)) (pand P (pand P1 P2))
    | i_box d Δ F s t ub c U c0 Q P :
        lenv_unl Δ → tcontr U →
        ichk d ∅ (None :: Δ) (∅, Some (rest_of ub)) s t U c0 Q P →
        fle c0 c →
        ichk d ∅ Δ F (SBox s) (ABox t) (TBox ub c U) (Some 0) Q P
    | i_genp d Θ Δ F s t m T c Q P :
        is_abs (surf_erase s) →
        ichk (m + d) (tenv_pinst (pshift m) Θ) (lenv_pinst (pshift m) Δ) (sf_pinst (pshift m) F) s t T c Q P →
        ichk d Θ Δ F (SGenP s) (AGenP t) (TAllP m T) c qnil
          (λ Γ, holds W (hc_open m bcs_true Γ) Q ∧ P (hc_open m bcs_true Γ))
    | i_gens d Θ Δ F s t k T c Q P :
        is_abs (surf_erase s) → tcontr T → tenv_contr Θ → lenv_contr Δ →
        ichk d Θ Δ F s t (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c Q P →
        ichk d Θ Δ F (SGenS s) (AGenS t) (TAllS k T) c Q P
    | i_genc d Θ Θh Δ Δh F s t lb C T a c Q P :
        is_abs (surf_erase s) → s_lbx lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        ichk d (tenv_pinst (pshift 0) Θh) (lenv_pinst (pshift 0) Δh) (sf_pinst (pshift 0) F) s t T c Q P →
        ichk d Θ Δ F (SGenC s) (AGenC t) (TImp lb C T a) c
          (e_lbx lb (tenv_heads Θ ∪ lenv_heads Δ))
          (λ Γ, holds W (hc_open 0 C Γ) Q ∧ P (hc_open 0 C Γ))
    | i_genp_lam d Θ Δ F s t m T c Q P :
        ichk (m + d) (tenv_pinst (pshift m) Θ) (lenv_pinst (pshift m) Δ) (sf_pinst (pshift m) F)
          (SLam s) (ALam t) T c Q P →
        ichk d Θ Δ F (SLam s) (ALam t) (TAllP m T) c qnil
          (λ Γ, holds W (hc_open m bcs_true Γ) Q ∧ P (hc_open m bcs_true Γ))
    | i_gens_lam d Θ Δ F s t k T c Q P :
        tcontr T → tenv_contr Θ → lenv_contr Δ →
        ichk d Θ Δ F (SLam s) (ALam t) (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c Q P →
        ichk d Θ Δ F (SLam s) (ALam t) (TAllS k T) c Q P
    | i_genc_lam d Θ Θh Δ Δh F s t lb C T a c Q P :
        s_lbx lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        ichk d (tenv_pinst (pshift 0) Θh) (lenv_pinst (pshift 0) Δh) (sf_pinst (pshift 0) F)
          (SLam s) (ALam t) T c Q P →
        ichk d Θ Δ F (SLam s) (ALam t) (TImp lb C T a) c
          (e_lbx lb (tenv_heads Θ ∪ lenv_heads Δ))
          (λ Γ, holds W (hc_open 0 C Γ) Q ∧ P (hc_open 0 C Γ))
    | i_genp_box d Θ Δ F s t m T c Q P :
        ichk (m + d) (tenv_pinst (pshift m) Θ) (lenv_pinst (pshift m) Δ) (sf_pinst (pshift m) F)
          (SBox s) (ABox t) T c Q P →
        ichk d Θ Δ F (SBox s) (ABox t) (TAllP m T) c qnil
          (λ Γ, holds W (hc_open m bcs_true Γ) Q ∧ P (hc_open m bcs_true Γ))
    | i_gens_box d Θ Δ F s t k T c Q P :
        tcontr T → tenv_contr Θ → lenv_contr Δ →
        ichk d Θ Δ F (SBox s) (ABox t) (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c Q P →
        ichk d Θ Δ F (SBox s) (ABox t) (TAllS k T) c Q P
    | i_genc_box d Θ Θh Δ Δh F s t lb C T a c Q P :
        s_lbx lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        ichk d (tenv_pinst (pshift 0) Θh) (lenv_pinst (pshift 0) Δh) (sf_pinst (pshift 0) F)
          (SBox s) (ABox t) T c Q P →
        ichk d Θ Δ F (SBox s) (ABox t) (TImp lb C T a) c
          (e_lbx lb (tenv_heads Θ ∪ lenv_heads Δ))
          (λ Γ, holds W (hc_open 0 C Γ) Q ∧ P (hc_open 0 C Γ))
    | i_pack d Θ Δ F s t m T xs c Q P :
        length xs = m →
        ichk d Θ Δ F s t (ty_inst xs T) c Q P →
        ichk d Θ Δ F (SPack xs s) (APack xs t) (TExP m T) c Q P
    | i_conj d Θ Δ F s t lb C T c Q P :
        s_lbx lb (heads T) (hbot T) →
        ichk d Θ Δ F s t T c Q P →
        ichk d Θ Δ F (SConj s) (AConj t) (TAnd lb C T) c
          (qor (qor Q (bcs_at C [])) (e_lbx lb (heads T))) P
    | i_letu_c d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        ichk d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 TUnit c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        ichk d Θ2' Δ2' F s2 t2 T c2 Q2 P2 →
        ichk d Θ Δ F (SLetU s1 s2) (ALetU t1 t2) T (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_letp_c d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T1 T2 T c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 (TProd T1 T2) c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        ichk d Θ2' (Some T2 :: Some T1 :: Δ2') F s2 t2 T c2 Q2 P2 →
        ichk d Θ Δ F (SLetP s1 s2) (ALetP t1 t2) T (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_letnew_c d Θ Θ1 Θ2 Θ12 Θ2' Δ Δ1 Δ2 Δ11 Δ12 Δ12' Δ2' F S m1 m2 U T s t Pr c2 Q P :
        tpart (Pair ENew EUnit) Θ = (Θ1, Θ2) → lpart (Pair ENew EUnit) Δ = (Δ1, Δ2) →
        tpart ENew Θ1 = (∅, Θ12) → lpart ENew Δ1 = (Δ11, Δ12) →
        lenv_unl Δ11 → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
        thage (Some 0) Θ12 ∅ → lage (Some 0) Δ12 Δ12' → lenv_unl Δ12' →
        tage (Some 0) (newpair S m1 m2) Pr → ¬ unlimited Pr →
        thage (fadd (Some 0) (Some 0)) Θ2 Θ2' → lage (fadd (Some 0) (Some 0)) Δ2 Δ2' →
        ichk (1 + d) (tenv_pinst (pshift 1) Θ2') (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ2')
          (sf_pinst (pshift 1) F) s t (pinst_ty (pshift 1) U) c2 Q P →
        (tcontr U → tcontr T) →
        ichk d Θ Δ F (SLetNew S m1 m2 U s) (newopen (infC d Q) S m1 m2 U t) T
          (fadd (fadd (Some 0) (Some 0)) c2) (q_new d Q) (pand (p_new d Q P) (λ _, teq U T))
    | i_pair_c d Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F s1 s2 t1 t2 T1 T1' T2 c1 c2 Q1 Q2 P1 P2 :
        tpart (surf_erase s1) Θ = (Θ1, Θ2) → lpart (surf_erase s1) Δ = (Δ1, Δ2) →
        isyn d Θ1 Δ1 (fut1 F Θ2 Δ2) s1 t1 T1 c1 Q1 P1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        ichk d Θ2' Δ2' (sf_unionb F (heads T1) (hbot T1)) s2 t2 T2 c2 Q2 P2 →
        tage c2 T1 T1' →
        ichk d Θ Δ F (SPair s1 s2) (APair t1 t2) (TProd T1' T2) (fadd c1 c2) (qor Q1 Q2) (pand P1 P2)
    | i_eqv d Θ Δ F s t T0 T c Q P :
        isyn d Θ Δ F s t T0 c Q P → by_syn t = true → (tcontr T0 → tcontr T) →
        ichk d Θ Δ F s t T c Q (pand P (λ _, teq T0 T)).

  Scheme isyn_mut := Induction for isyn Sort Prop
    with ichk_mut := Induction for ichk Sort Prop.
  Combined Scheme isyn_ichk_mut from isyn_mut, ichk_mut.

  Lemma isyn_sel :
    (∀ d Θ Δ F s t T c Q P, isyn d Θ Δ F s t T c Q P → sel s t) ∧
    (∀ d Θ Δ F s t T c Q P, ichk d Θ Δ F s t T c Q P → sel s t).
  Proof.
    apply isyn_ichk_mut; intros; cbv beta in *.
    all: first [assumption | constructor; assumption | constructor
               | unfold newopen; apply sel_letnew; assumption].
  Qed.

  Local Ltac fix_serase :=
    repeat match goal with
    | Hi : isyn _ _ _ _ ?s ?t _ _ _ _, H : context [surf_erase ?s] |- _ =>
        rewrite <-(sel_surf_erase s t (proj1 isyn_sel _ _ _ _ _ _ _ _ _ _ Hi)) in H
    | Hi : ichk _ _ _ _ ?s ?t _ _ _ _, H : context [surf_erase ?s] |- _ =>
        rewrite <-(sel_surf_erase s t (proj2 isyn_sel _ _ _ _ _ _ _ _ _ _ Hi)) in H
    end.

  Local Ltac hsplit :=
    cbv beta in *;
    repeat match goal with
    | H : holds _ _ (qor _ _) |- _ => apply holds_or in H as [? ?]
    | H : pand _ _ _ |- _ => destruct H as [? ?]
    | H : p_new _ _ _ _ |- _ => destruct H as (? & ? & ?)
    | H : _ ∧ _ |- _ => destruct H
    end; cbv beta in *.

  (** ** Soundness *)

  (** The body of a creation opens the existential by E-Open-Ex and the
      conjunction by E-Open-And. *)
  Lemma newopen_open Θ Γ Δ F C lb Pr t U c :
    ¬ unlimited Pr →
    chk W N (tenv_pinst (pshift 1) Θ) (hc_new C Γ)
      (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ) (sf_pinst (pshift 1) F) t
      (pinst_ty (pshift 1) U) c →
    syn W N Θ Γ (Some TUnit :: Some (TExP 1 (TAnd lb (bcs_bind 1 C) Pr)) :: Δ) F
      (AOpen false 1 U (AOpenC true 1 t)) U c.
  Proof.
    intros Hun Hb. eapply a_open; [reflexivity|apply aop_ex|cbn; tauto|].
    eapply c_open; [reflexivity|apply aop_and|exact Hun|].
    rewrite tenv_pinst_pshift0, sf_pinst_pshift0, pinst_ty_pshift0, lenv_pinst_pshift0, list_insert_insert_eq,
      lenv_open1.
    exact Hb.
  Qed.

  Lemma letnew_syn d Θ Θ1 Θ2 Θ12 Θ2' Γ Δ Δ1 Δ2 Δ11 Δ12 Δ12' Δ2' F S m1 m2 U t Pr c2 Q :
    tpart (Pair ENew EUnit) Θ = (Θ1, Θ2) → lpart (Pair ENew EUnit) Δ = (Δ1, Δ2) →
    tpart ENew Θ1 = (∅, Θ12) → lpart ENew Δ1 = (Δ11, Δ12) →
    lenv_unl Δ11 → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
    thage (Some 0) Θ12 ∅ → lage (Some 0) Δ12 Δ12' → lenv_unl Δ12' →
    tage (Some 0) (newpair S m1 m2) Pr → ¬ unlimited Pr →
    thage (fadd (Some 0) (Some 0)) Θ2 Θ2' → lage (fadd (Some 0) (Some 0)) Δ2 Δ2' →
    new_ok N W Γ (infC d Q) → holds W Γ (q_new d Q) →
    chk W N (tenv_pinst (pshift 1) Θ2') (hc_new (infC d Q) Γ)
      (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ2') (sf_pinst (pshift 1) F) t
      (pinst_ty (pshift 1) U) c2 →
    syn W N Θ Γ Δ F (newopen (infC d Q) S m1 m2 U t) U (fadd (fadd (Some 0) (Some 0)) c2).
  Proof.
    intros Ht Hl Ht1 Hl1 Hu Hp Hf1 Hf2 Hs Ha0 Hl0 Hu0 Hage Hun Ha Hla Hnew Hq Hb.
    unfold newopen. eapply a_letp; [exact Ht|exact Hl| |exact Ha|exact Hla|].
    - eapply a_pair; [exact Ht1|exact Hl1| |exact Ha0|exact Hl0| |].
      + apply a_new; done.
      + by apply a_unit.
      + apply age_ex. exact Hage.
    - by apply newopen_open.
  Qed.

  Theorem infer_sound :
    (∀ d Θ Δ F s t T c Q P, isyn d Θ Δ F s t T c Q P →
       ∀ Γ, holds W Γ Q → P Γ → syn W N Θ Γ Δ F t T c) ∧
    (∀ d Θ Δ F s t T c Q P, ichk d Θ Δ F s t T c Q P →
       ∀ Γ, holds W Γ Q → P Γ → chk W N Θ Γ Δ F t T c).
  Proof.
    apply isyn_ichk_mut; intros; hsplit; fix_serase.
    - by apply a_unit.
    - by apply a_var.
    - match goal with H1 : _, H2 : _ |- _ => rewrite (ie_dom_single _ _ _ H1 H2) end. by apply a_chan.
    - eapply a_app; eauto. apply ub_below_u_iff; split; assumption.
    - eapply a_pair; eauto.
    - eapply a_letu; eauto.
    - eapply a_letp; eauto.
    - eapply a_force; eauto. apply ub_below_s_iff; split; assumption.
    - eapply a_instp; eauto.
    - eapply a_insts; eauto.
    - eapply a_instc; eauto.
    - eapply a_send; eauto; [apply below_ty_iff; split; assumption|apply ub_below_s_iff; split; assumption].
    - eapply a_recv; eauto. apply ub_below_s_iff; split; assumption.
    - eapply a_close; eauto. apply ub_below_s_iff; split; assumption.
    - eapply a_select; eauto. apply ub_below_s_iff; split; assumption.
    - eapply a_branch; eauto. apply ub_below_s_iff; split; assumption.
    - eapply a_link; eauto.
    - eapply a_discard; eauto.
    - eapply a_spawn; eauto.
    - by apply a_new.
    - by apply a_new_at.
    - eapply a_asc; eauto.
    - eapply a_open; eauto.
      match goal with IH : ∀ Γ, holds W Γ ?Q → _ → chk _ _ _ _ _ _ _ _ _ |- _ =>
        apply IH; [|done] end.
      destruct b; [done|by apply holds_open_split].
    - match goal with Hq : holds _ _ (q_new _ _) |- _ =>
        pose proof Hq as Hq'; apply holds_or in Hq' as [Hp _] end.
      eapply letnew_syn; eauto.
      match goal with IH : ∀ Γ, holds W Γ ?Q → _ → chk _ _ _ _ _ _ _ _ _ |- _ =>
        apply IH; [by apply holds_letnew_body|done] end.
    - eapply a_rec; eauto.
    - eapply c_lam; eauto. apply lbx_below_h_iff; split; assumption.
    - eapply c_inj; eauto.
    - eapply c_case; eauto.
    - eapply c_box; eauto.
    - eapply c_genp; eauto.
    - eapply c_gens; eauto.
    - eapply c_genc; eauto. apply lbx_below_h_iff; split; assumption.
    - eapply c_genp_lam; eauto.
    - eapply c_gens_lam; eauto.
    - eapply c_genc_lam; eauto. apply lbx_below_h_iff; split; assumption.
    - eapply c_genp_box; eauto.
    - eapply c_gens_box; eauto.
    - eapply c_genc_box; eauto. apply lbx_below_h_iff; split; assumption.
    - eapply c_pack; eauto.
    - eapply c_conj; [eassumption|apply lbx_below_h_iff; split; assumption|eauto].
    - eapply c_letu; eauto.
    - eapply c_letp; eauto.
    - match goal with Hq : holds _ _ (q_new _ _) |- _ =>
        pose proof Hq as Hq'; apply holds_or in Hq' as [Hp Hbq] end.
      unfold newopen. eapply c_letp; [eassumption|eassumption| | | |].
      + eapply a_pair; [eassumption|eassumption| |eassumption|eassumption| |].
        * apply a_new; done.
        * by apply a_unit.
        * apply age_ex. eassumption.
      + eassumption.
      + eassumption.
      + eapply c_eqv; [reflexivity| |done|done].
        apply newopen_open; [done|].
        match goal with IH : ∀ Γ, holds W Γ ?Q → _ → chk _ _ _ _ _ _ _ _ _ |- _ =>
          apply IH; [by apply holds_letnew_body|done] end.
    - eapply c_pair; eauto.
    - eapply c_eqv; eauto.
  Qed.

  (** ** Inversion of an elaborated creation *)

  (** The aging of ∃ι. (C ∧ T) ages T, and the open of the creation
      reads back its constraint. *)
  Local Ltac inv_ex_age :=
    match goal with Ha : tage _ (TExP _ _) _ |- _ => inversion Ha; subst; clear Ha end;
      try (match goal with Hf : tfree (TExP _ _) |- _ => inversion Hf end);
    match goal with Ha : tage _ (TAnd _ _ _) _ |- _ => inversion Ha; subst; clear Ha end;
      try (match goal with Hf : tfree (TAnd _ _ _) |- _ => inversion Hf end).

  Local Ltac inv_open1 :=
    match goal with Hl : _ !! 1 = Some (Some _) |- _ => cbn in Hl; injection Hl; intros; subst end;
    match goal with Ho : aopen false _ _ _ _ |- _ =>
      apply aopen_inv in Ho; cbn [aopen_at] in Ho; destruct Ho as (-> & -> & ->) end;
    match goal with Ho : chk _ _ _ _ _ _ (AOpenC _ _ _) _ _ |- _ => inversion Ho; subst; clear Ho; try discriminate end;
    match goal with Hl : _ !! 1 = Some (Some _) |- _ => cbn in Hl; injection Hl; intros; subst end;
    match goal with Ho : aopen true _ _ _ _ |- _ =>
      apply aopen_inv in Ho; cbn [aopen_at] in Ho; destruct Ho as (-> & -> & ->) end;
    match goal with Hn : new_ok _ _ _ _ |- _ => pose proof (proj2 (proj1 Hn)) end;
    match goal with Hb : chk _ _ _ _ _ _ _ _ _ |- _ =>
      rewrite tenv_pinst_pshift0, sf_pinst_pshift0, pinst_ty_pshift0, lenv_pinst_pshift0,
        list_insert_insert_eq in Hb end.

  Lemma letnew_inv Θ Γ Δ F C' S m1 m2 U t' T c :
    syn W N Θ Γ Δ F (newopen C' S m1 m2 U t') T c →
    ∃ Θ1 Θ2 Θ12 Θ2' Δ1 Δ2 Δ11 Δ12 Δ12' Δ2' Pr c2,
      tpart (Pair ENew EUnit) Θ = (Θ1, Θ2) ∧ lpart (Pair ENew EUnit) Δ = (Δ1, Δ2) ∧
      tpart ENew Θ1 = (∅, Θ12) ∧ lpart ENew Δ1 = (Δ11, Δ12) ∧
      lenv_unl Δ11 ∧ tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2 ∧ scontr S ∧
      thage (Some 0) Θ12 ∅ ∧ lage (Some 0) Δ12 Δ12' ∧ lenv_unl Δ12' ∧
      tage (Some 0) (newpair S m1 m2) Pr ∧ ¬ unlimited Pr ∧
      thage (fadd (Some 0) (Some 0)) Θ2 Θ2' ∧ lage (fadd (Some 0) (Some 0)) Δ2 Δ2' ∧
      cons_open W Γ 1 C' ∧ T = U ∧ c = fadd (fadd (Some 0) (Some 0)) c2 ∧
      chk W N (tenv_pinst (pshift 1) Θ2') (hc_new C' Γ)
        (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ2') (sf_pinst (pshift 1) F) t'
        (pinst_ty (pshift 1) U) c2.
  Proof.
    unfold newopen. intros H. inversion H; subst; clear H.
    match goal with Hp : syn _ _ _ _ _ _ (APair _ _) _ _ |- _ => inversion Hp; subst; clear Hp end.
    match goal with Hn : syn _ _ _ _ _ _ (ANew _ _ _ _) _ _ |- _ => inversion Hn; subst; clear Hn end.
    match goal with Hn : syn _ _ _ _ _ _ AUnit _ _ |- _ => inversion Hn; subst; clear Hn end.
    inv_ex_age.
    match goal with Ho : syn _ _ _ _ _ _ (AOpen _ _ _ _) _ _ |- _ => inversion Ho; subst; clear Ho end.
    inv_open1.
    match goal with Hb : chk _ _ _ _ _ _ _ _ _ |- _ => rewrite lenv_open1 in Hb end.
    do 12 eexists. split_and!; try eassumption; reflexivity.
  Qed.

  Lemma letnew_inv_c Θ Γ Δ F C' S m1 m2 U t' T c :
    chk W N Θ Γ Δ F (newopen C' S m1 m2 U t') T c →
    ∃ Θ1 Θ2 Θ12 Θ2' Δ1 Δ2 Δ11 Δ12 Δ12' Δ2' Pr c2,
      tpart (Pair ENew EUnit) Θ = (Θ1, Θ2) ∧ lpart (Pair ENew EUnit) Δ = (Δ1, Δ2) ∧
      tpart ENew Θ1 = (∅, Θ12) ∧ lpart ENew Δ1 = (Δ11, Δ12) ∧
      lenv_unl Δ11 ∧ tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2 ∧ scontr S ∧
      thage (Some 0) Θ12 ∅ ∧ lage (Some 0) Δ12 Δ12' ∧ lenv_unl Δ12' ∧
      tage (Some 0) (newpair S m1 m2) Pr ∧ ¬ unlimited Pr ∧
      thage (fadd (Some 0) (Some 0)) Θ2 Θ2' ∧ lage (fadd (Some 0) (Some 0)) Δ2 Δ2' ∧
      cons_open W Γ 1 C' ∧ teq U T ∧ (tcontr U → tcontr T) ∧
      c = fadd (fadd (Some 0) (Some 0)) c2 ∧
      chk W N (tenv_pinst (pshift 1) Θ2') (hc_new C' Γ)
        (Some TUnit :: Some Pr :: lenv_pinst (pshift 1) Δ2') (sf_pinst (pshift 1) F) t'
        (pinst_ty (pshift 1) U) c2.
  Proof.
    unfold newopen. intros H. inversion H; subst; clear H; [|discriminate].
    match goal with Hp : syn _ _ _ _ _ _ (APair _ _) _ _ |- _ => inversion Hp; subst; clear Hp end.
    match goal with Hn : syn _ _ _ _ _ _ (ANew _ _ _ _) _ _ |- _ => inversion Hn; subst; clear Hn end.
    match goal with Hn : syn _ _ _ _ _ _ AUnit _ _ |- _ => inversion Hn; subst; clear Hn end.
    inv_ex_age.
    match goal with Ho : chk _ _ _ _ _ _ (AOpen _ _ _ _) _ _ |- _ => inversion Ho; subst; clear Ho end.
    match goal with Ho : syn _ _ _ _ _ _ (AOpen _ _ _ _) _ _ |- _ => inversion Ho; subst; clear Ho end.
    inv_open1.
    match goal with Hb : chk _ _ _ _ _ _ _ _ _ |- _ => rewrite lenv_open1 in Hb end.
    do 12 eexists. split_and!; try eassumption; reflexivity.
  Qed.

  (** ** Completeness *)

  Definition icomplete_syn (s : iexpr) : Prop :=
    ∀ d Θ Γ Δ F t' T c, sel s t' → syn W N Θ Γ Δ F t' T c →
      ∃ t Q P, sel s t ∧ isyn d Θ Δ F s t T c Q P ∧ holds W Γ Q.

  Definition icomplete_chk (s : iexpr) : Prop :=
    ∀ d Θ Γ Δ F t' T c, sel s t' → chk W N Θ Γ Δ F t' T c →
      ∃ t Q P, sel s t ∧ ichk d Θ Δ F s t T c Q P ∧ holds W Γ Q.

  Local Ltac ih_syn IH d :=
    match goal with
    | Hs : sel _ ?t', Hd : syn _ _ _ _ _ _ ?t' _ _ |- _ =>
        let t := fresh "t" in let Q := fresh "Q" in let P := fresh "P" in
        let Hst := fresh "Hst" in let Hi := fresh "Hi" in let Hq := fresh "Hq" in
        destruct (proj1 IH d _ _ _ _ _ _ _ Hs Hd) as (t & Q & P & Hst & Hi & Hq);
        clear Hd; try rewrite (sel_surf_erase _ _ Hs) in *; clear Hs
    end.

  Local Ltac ih_chk IH d :=
    match goal with
    | Hs : sel _ ?t', Hd : chk _ _ _ _ _ _ ?t' _ _ |- _ =>
        let t := fresh "t" in let Q := fresh "Q" in let P := fresh "P" in
        let Hst := fresh "Hst" in let Hi := fresh "Hi" in let Hq := fresh "Hq" in
        destruct (proj2 IH d _ _ _ _ _ _ _ Hs Hd) as (t & Q & P & Hst & Hi & Hq);
        clear Hd; try rewrite (sel_surf_erase _ _ Hs) in *; clear Hs
    end.

  Local Ltac emis :=
    repeat match goal with
    | H : ub_below_u _ _ _ _ |- _ => apply ub_below_u_iff in H as [? ?]
    | H : ub_below_s _ _ _ _ |- _ => apply ub_below_s_iff in H as [? ?]
    | H : below_ty _ _ _ _ |- _ => apply below_ty_iff in H as [? ?]
    | H : lbx_below_h _ _ _ _ _ |- _ => apply lbx_below_h_iff in H as [? ?]
    end.

  Local Ltac hsolve :=
    repeat match goal with |- holds _ _ (qor _ _) => apply (proj2 (holds_or _ _ _ _)); split end;
    try apply holds_nil; try eassumption.

  Local Ltac fin :=
    eexists _, _, _; split_and!; [econstructor; eassumption|econstructor; first [eassumption|reflexivity]|hsolve].

  Local Ltac b_sub Hsyn d :=
    match goal with
    | Hs : sel _ ?t', Hd : syn _ _ _ _ _ _ ?t' _ _, Hb : by_syn ?t' = true |- _ =>
        let t := fresh "t" in let Q := fresh "Q" in let P := fresh "P" in
        let Hst := fresh "Hst" in let Hi := fresh "Hi" in let Hq := fresh "Hq" in
        destruct (Hsyn d _ _ _ _ _ _ _ Hs Hd) as (t & Q & P & Hst & Hi & Hq);
        eexists t, Q, _; split_and!;
        [exact Hst|eapply i_eqv; [exact Hi|rewrite (sel_by_sub _ _ _ Hst Hs); exact Hb|assumption]|exact Hq]
    end.

  Local Ltac chk_by_sub Hsyn :=
    split; [exact Hsyn|]; let d := fresh "d" in let Hs := fresh "Hs" in let H := fresh "H" in
    intros d ? ? ? ? ? ? ? Hs H; inversion Hs; subst; inversion H; subst;
    b_sub Hsyn d.

  (** The induction hypothesis of a Gen rule on a λ or a box, at the
      same term. The elaboration it gives is again a λ or a box. *)
  Local Ltac abs_ih k :=
    first
      [ match goal with IHc : ∀ _ : nat, _ = _ → _ |- _ =>
          destruct (IHc k eq_refl) as (t1 & Q1 & P1 & Hst1 & Hi1 & Hq1) end
      | match goal with IHc : sel _ _ → ∀ _ : nat, _ = _ → _, Hsl : sel _ _ |- _ =>
          destruct (IHc Hsl k eq_refl) as (t1 & Q1 & P1 & Hst1 & Hi1 & Hq1) end ];
    inversion Hst1; subst.

  Theorem infer_complete s : icomplete_syn s ∧ icomplete_chk s.
  Proof.
    induction s as [x| |o|s IH|s1 IH1 s2 IH2|s1 IH1 s2 IH2|s1 IH1 s2 IH2|s1 IH1 s2 IH2|b s IH
                   |s IH s1 IH1 s2 IH2|s IH|C S m1 m2|y S m1 m2|k s IH|s IH|xs s IH|ss s IH|s IH
                   |s IH|s IH|s IH|T c0 s IH
                   |xs s IH|s IH|b i U s IH|S m1 m2 U s IH|T s IH].
    - (* SVr *)
      assert (Hsyn : icomplete_syn (SVr x)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst. fin. }
      chk_by_sub Hsyn.
    - (* SUnit *)
      assert (Hsyn : icomplete_syn SUnit).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst. fin. }
      chk_by_sub Hsyn.
    - (* SChan *)
      assert (Hsyn : icomplete_syn (SChan o)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        eexists _, _, _; split_and!; [constructor| |apply holds_nil].
        eapply i_chan; [apply lookup_singleton_eq|apply dom_singleton_L|done|done]. }
      chk_by_sub Hsyn.
    - (* SLam *)
      split; [intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H|].
      intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst.
      match goal with Hb : sel s ?tb |- _ => remember (ALam tb) as tl eqn:Et end.
      revert d Et. induction H; intros d Et; try discriminate Et.
      + injection Et as ->. ih_chk IH d. emis. fin.
      + injection Et as ->. abs_ih (m + d).
        eexists _, _, _; split_and!; [exact Hst1|eapply i_genp_lam; exact Hi1|apply holds_nil].
      + injection Et as ->. abs_ih d.
        eexists _, _, _; split_and!; [exact Hst1|eapply i_gens_lam; [done|done|done|exact Hi1]|exact Hq1].
      + injection Et as ->. abs_ih d. emis.
        eexists _, _, _; split_and!; [exact Hst1|eapply i_genc_lam; eassumption|eassumption].
      + subst. match goal with Hb : by_syn _ = true |- _ => discriminate Hb end.
    - (* SApp *)
      assert (Hsyn : icomplete_syn (SApp s1 s2)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        ih_syn IH1 d. ih_syn IH2 d. emis. fin. }
      chk_by_sub Hsyn.
    - (* SPair *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; try discriminate.
      + ih_syn IH1 d. ih_syn IH2 d. fin.
      + ih_syn IH1 d. ih_chk IH2 d. fin.
    - (* SLetU *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; try discriminate.
      + ih_chk IH1 d. ih_syn IH2 d. fin.
      + ih_chk IH1 d. ih_chk IH2 d. fin.
    - (* SLetP *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; try discriminate.
      + ih_syn IH1 d. ih_syn IH2 d. fin.
      + ih_syn IH1 d. ih_chk IH2 d. fin.
    - (* SInj *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_chk IH d. fin.
    - (* SCase *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_syn IH d. ih_chk IH1 d. ih_chk IH2 d. fin.
    - (* SBox *)
      split; [intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H|].
      intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst.
      match goal with Hb : sel s ?tb |- _ => remember (ABox tb) as tl eqn:Et end.
      revert d Et. induction H; intros d Et; try discriminate Et.
      + injection Et as ->. ih_chk IH d. fin.
      + injection Et as ->. abs_ih (m + d).
        eexists _, _, _; split_and!; [exact Hst1|eapply i_genp_box; exact Hi1|apply holds_nil].
      + injection Et as ->. abs_ih d.
        eexists _, _, _; split_and!; [exact Hst1|eapply i_gens_box; [done|done|done|exact Hi1]|exact Hq1].
      + injection Et as ->. abs_ih d. emis.
        eexists _, _, _; split_and!; [exact Hst1|eapply i_genc_box; eassumption|eassumption].
      + subst. match goal with Hb : by_syn _ = true |- _ => discriminate Hb end.
    - (* SNewC *)
      assert (Hsyn : icomplete_syn (SNewC C S m1 m2)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst. fin. }
      chk_by_sub Hsyn.
    - (* SNewAt *)
      assert (Hsyn : icomplete_syn (SNewAt y S m1 m2)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst. fin. }
      chk_by_sub Hsyn.
    - (* SOp *)
      assert (Hsyn : icomplete_syn (SOp k s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst;
          ih_syn IH d; emis; fin. }
      chk_by_sub Hsyn.
    - (* SForce *)
      assert (Hsyn : icomplete_syn (SForce s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        ih_syn IH d. emis. fin. }
      chk_by_sub Hsyn.
    - (* SInstP *)
      assert (Hsyn : icomplete_syn (SInstP xs s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        ih_syn IH d. fin. }
      chk_by_sub Hsyn.
    - (* SInstS *)
      assert (Hsyn : icomplete_syn (SInstS ss s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        ih_syn IH d. fin. }
      chk_by_sub Hsyn.
    - (* SInstC *)
      assert (Hsyn : icomplete_syn (SInstC s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        ih_syn IH d. fin. }
      chk_by_sub Hsyn.
    - (* SGenP *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      match goal with |- ∃ _ _ _, _ ∧ ichk _ _ _ _ _ _ (TAllP ?m _) _ _ _ ∧ _ =>
        ih_chk IH (m + d) end.
      eexists _, _, _; split_and!; [econstructor; eassumption|econstructor; first [eassumption|reflexivity]|apply holds_nil].
    - (* SGenS *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_chk IH d. fin.
    - (* SGenC *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_chk IH d. emis. fin.
    - (* SAsc *)
      assert (Hsyn : icomplete_syn (SAsc T c0 s)).
      { intros d ? ? ? ? ? ? ? Hs H. inversion Hs; subst. inversion H; subst.
        ih_chk IH d. fin. }
      chk_by_sub Hsyn.
    - (* SPack *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_chk IH d. fin.
    - (* SConj *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst; inversion H; subst; [|discriminate].
      ih_chk IH d. emis. fin.
    - (* SOpen *)
      assert (Hsyn : icomplete_syn (SOpen b i U s)).
      { intros d Θ Γ Δ F t' T c Hs H. inversion Hs; subst. inversion H; subst.
        match goal with Ha : aopen _ _ ?m _ _ |- _ => ih_chk IH (m + d) end.
        eexists _, _, _; split_and!; [econstructor; eassumption|econstructor; first [eassumption|reflexivity]|].
        destruct b; [apply holds_nil|]. eapply pass_holds; [|eassumption].
        match goal with Ha : aopen false _ _ _ _ |- _ => inversion Ha; subst end.
        apply cons_open_true. }
      chk_by_sub Hsyn.
    - (* SLetNew *)
      split; intros d Θ Γ Δ F t' T c Hs H; inversion Hs; subst.
      + destruct (letnew_inv _ _ _ _ _ _ _ _ _ _ _ _ H)
          as (Θ1 & Θ2 & Θ12 & Θ2' & Δ1 & Δ2 & Δ11 & Δ12 & Δ12' & Δ2' & Pr & c2 & Ht & Hl & Ht1 & Hl1
              & Hu & Hp & Hf1 & Hf2 & Hsc & Ha0 & Hl0 & Hu0 & Hag & Hun & Ha & Hla & Hc & -> & -> & Hb).
        lazymatch goal with Hs0 : sel s _ |- _ =>
          pose proof (proj2 IH (1 + d) _ _ _ _ _ _ _ Hs0 Hb) as Hcomp end.
        destruct Hcomp as (ti & Qi & Pi & Hst & Hi & Hq).
        exists (newopen (infC d Qi) S m1 m2 U ti), (q_new d Qi), (p_new d Qi Pi). split_and!.
        * by constructor.
        * eapply i_letnew; eassumption.
        * by eapply letnew_holds.
      + destruct (letnew_inv_c _ _ _ _ _ _ _ _ _ _ _ _ H)
          as (Θ1 & Θ2 & Θ12 & Θ2' & Δ1 & Δ2 & Δ11 & Δ12 & Δ12' & Δ2' & Pr & c2 & Ht & Hl & Ht1 & Hl1
              & Hu & Hp & Hf1 & Hf2 & Hsc & Ha0 & Hl0 & Hu0 & Hag & Hun & Ha & Hla & Hc & Hsub & Hct & -> & Hb).
        lazymatch goal with Hs0 : sel s _ |- _ =>
          pose proof (proj2 IH (1 + d) _ _ _ _ _ _ _ Hs0 Hb) as Hcomp end.
        destruct Hcomp as (ti & Qi & Pi & Hst & Hi & Hq).
        exists (newopen (infC d Qi) S m1 m2 U ti), (q_new d Qi),
          (pand (p_new d Qi Pi) (λ _, teq U T)). split_and!.
        * by constructor.
        * eapply i_letnew_c; eassumption.
        * by eapply letnew_holds.
    - (* SRec *)
      assert (Hsyn : icomplete_syn (SRec T s)).
      { intros d Θ Γ Δ F t' T' c Hs H. inversion Hs; subst. inversion H; subst.
        ih_chk IH d. fin. }
      chk_by_sub Hsyn.
  Qed.

  (** ** Principality at a creation

      Whatever constraint C′ types a let-bound creation, the inference
      succeeds on it with the same type and cost, its emissions hold in
      the outer context, and C′ with the outer context entails every fact
      of the inferred constraint. *)
  Theorem letnew_principal d Θ Γ Δ F S m1 m2 U s C' t' T c :
    sel s t' → syn W N Θ Γ Δ F (newopen C' S m1 m2 U t') T c →
    ∃ t Q P, isyn d Θ Δ F (SLetNew S m1 m2 U s) (newopen (infC d Q) S m1 m2 U t) T c
               (q_new d Q) (p_new d Q P) ∧
             holds W Γ (q_new d Q) ∧
             ∀ x y, bc_facts (infC d Q) (FLt x y) → slt W (hc_open 1 C' Γ) x y.
  Proof.
    intros Hs H.
    destruct (letnew_inv _ _ _ _ _ _ _ _ _ _ _ _ H)
      as (Θ1 & Θ2 & Θ12 & Θ2' & Δ1 & Δ2 & Δ11 & Δ12 & Δ12' & Δ2' & Pr & c2 & Ht & Hl & Ht1 & Hl1
          & Hu & Hp & Hf1 & Hf2 & Hsc & Ha0 & Hl0 & Hu0 & Hag & Hun & Ha & Hla & Hc & -> & -> & Hb).
    destruct (proj2 (infer_complete s) (1 + d) _ _ _ _ _ _ _ Hs Hb) as (t & Q & P & Hst & Hi & Hq).
    exists t, Q, P. split_and!.
    - eapply i_letnew; eassumption.
    - by eapply letnew_holds.
    - intros x y Hf. apply (holds_hc_new W Γ C' Q) in Hq. by apply (infC_principal W _ d Q Hq).
  Qed.

  (** ** Determinism

      The inference is syntax-directed: a surface term and its inputs fix
      the elaborated term, the type, the cost, the emissions and the
      post-checks. So "the" inferred constraint of a creation is well
      defined. *)
  Local Ltac det_eqs :=
    repeat match goal with
    | H1 : pt_inst (pshift ?m) <$> bc_env ?C0 = pt_inst (pshift ?m) <$> bc_env ?C,
      H2 : bc_facts ?C0 = bc_facts ?C |- _ =>
        let Hb := fresh "Hb" in
        assert (bcs_bind m C0 = bcs_bind m C) as Hb
          by (destruct C0, C; unfold bcs_bind; simpl in *; congruence);
        apply (f_equal (bcs_unbind m)) in Hb; rewrite !bcs_unbind_bind in Hb;
        subst; clear H1 H2
    | H1 : lenv_only ?Δ ?x ?A, H2 : lenv_only ?Δ ?x ?B |- _ =>
        destruct H1 as [H1 _]; destruct H2 as [H2 _]; rewrite H1 in H2;
        injection H2; intros; subst; clear H2
    | H1 : ?Δ !! ?i = Some _, H2 : ?Δ !! ?i = Some _ |- _ =>
        rewrite H1 in H2; injection H2; intros; subst; clear H2
    | H1 : aopen ?b ?T0 _ _ _, H2 : aopen ?b ?T0 _ _ _ |- _ =>
        destruct (aopen_det _ _ _ _ _ _ _ _ H1 H2) as (? & ? & ?); clear H2; subst
    | H : {[?o := _]} = {[?o := _]} |- _ =>
        apply (f_equal (lookup o)) in H; rewrite !lookup_singleton_eq in H; simplify_eq
    | H1 : unfoldS ?S0 = _, H2 : unfoldS ?S0 = _ |- _ =>
        rewrite H1 in H2; injection H2; intros; subst; clear H2
    | H1 : tpart ?e ?Θ = _, H2 : tpart ?e ?Θ = _ |- _ =>
        rewrite H1 in H2; injection H2; intros; subst; clear H2
    | H1 : lpart ?e ?Δ = _, H2 : lpart ?e ?Δ = _ |- _ =>
        rewrite H1 in H2; injection H2; intros; subst; clear H2
    | H1 : thage ?c ?Θ ?A, H2 : thage ?c ?Θ ?B |- _ =>
        apply thage_f_spec in H1; apply thage_f_spec in H2; rewrite H1 in H2;
        injection H2; intros; subst; clear H2
    | H1 : lage ?c ?Δ ?A, H2 : lage ?c ?Δ ?B |- _ =>
        apply lage_f_spec in H1; apply lage_f_spec in H2; rewrite H1 in H2;
        injection H2; intros; subst; clear H2
    | H1 : tage ?c ?T ?A, H2 : tage ?c ?T ?B |- _ =>
        apply tage_f_spec in H1; apply tage_f_spec in H2; rewrite H1 in H2;
        injection H2; intros; subst; clear H2
    | IH : ∀ t' T' c' Q' P', isyn ?d ?Θ ?Δ ?F ?s t' T' c' Q' P' → _,
      H : isyn ?d ?Θ ?Δ ?F ?s _ _ _ _ _ |- _ =>
        destruct (IH _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; simplify_eq
    | IH : ∀ t' c' Q' P', ichk ?d ?Θ ?Δ ?F ?s t' ?T c' Q' P' → _,
      H : ichk ?d ?Θ ?Δ ?F ?s _ ?T _ _ _ |- _ =>
        destruct (IH _ _ _ _ H) as (? & ? & ? & ?); clear H; simplify_eq
    end.

  Local Ltac det_kill :=
    repeat match goal with
    | H : by_syn _ = true |- _ => discriminate H
    | H : isyn _ _ _ _ (SLam _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SInj _ _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SCase _ _ _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SBox _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SGenP _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SGenS _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SGenC _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SPack _ _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ (SConj _) _ _ _ _ _ |- _ => inversion H
    | H : isyn _ _ _ _ ?s ?t _ _ _ _, Hb : by_syn ?t = true |- _ =>
        lazymatch s with
        | SPair _ _ => inversion H; subst; clear H
        | SLetU _ _ => inversion H; subst; clear H
        | SLetP _ _ => inversion H; subst; clear H
        | SLetNew _ _ _ _ _ => inversion H; subst; clear H
        end
    end.

  Theorem infer_det :
    (∀ d Θ Δ F s t T c Q P, isyn d Θ Δ F s t T c Q P →
       ∀ t' T' c' Q' P', isyn d Θ Δ F s t' T' c' Q' P' →
         t = t' ∧ T = T' ∧ c = c' ∧ Q = Q' ∧ P = P') ∧
    (∀ d Θ Δ F s t T c Q P, ichk d Θ Δ F s t T c Q P →
       ∀ t' c' Q' P', ichk d Θ Δ F s t' T c' Q' P' → t = t' ∧ c = c' ∧ Q = Q' ∧ P = P').
  Proof.
    apply isyn_ichk_mut; intros;
      match goal with
      | H' : isyn _ _ _ _ _ ?t' _ _ _ _ |- _ = ?t' ∧ _ ∧ _ ∧ _ ∧ _ => inversion H'; subst; clear H'
      | H' : ichk _ _ _ _ _ ?t' _ _ _ _ |- _ = ?t' ∧ _ ∧ _ ∧ _ => inversion H'; subst; clear H'
      end;
      det_kill; det_eqs; split_and!; reflexivity.
  Qed.

  (** The inferred term types under Γ exactly when Γ entails the
      emissions and passes the post-checks, and it is accepted by the
      algorithm of algorithmic/Decide.v and by the declarative judgment. *)
  Corollary infer_typed d Θ Γ Δ F s t T c Q P :
    isyn d Θ Δ F s t T c Q P → holds W Γ Q → P Γ →
    typed W N Θ Γ Δ F (erase t) T c.
  Proof.
    intros Hi Hq Hp. apply (proj1 (algo_sound W N)).
    exact (proj1 infer_sound _ _ _ _ _ _ _ _ _ _ Hi Γ Hq Hp).
  Qed.
End infer.
