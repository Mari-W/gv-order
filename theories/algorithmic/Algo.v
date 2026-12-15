(** * The algorithmic judgment

    Two judgments over annotated terms, both with the inputs W, N, Θ,
    Γ, Δ and F of [typed].

      Θ ; Γ ; Δ ⊢^F t ⇒ T ▷ c        [syn], T and c are outputs
      Θ ; Γ ; Δ ⊢^F t ⇐ T ▷ c        [chk], T is an input, c an output

    Every rule is fixed by the form of t and, in checking, by the form
    of t alone as well: a λ, an injection, a case and a box are checked
    by their own rules, a pair synthesizes its first component and
    checks its second ([c_pair]), a let checks its body, and every other form is
    checked by synthesis followed by subtyping ([c_sub]). The split of a
    binary rule is the split by occurrence of algorithmic/Annot.v. No
    rule guesses a type, a split, an instance, a position or a place to
    open, and the premises are the premises of the declarative rules,
    which the oracles of algorithmic/Decide.v decide.

    E-Sub, E-Open and the three instantiations are the annotation
    nodes [AAsc], [AOpen], [AInstP], [AInstS] and [AInstC]. E-Pack and
    E-Conj are the nodes [APack xs] and [AConj], checked against ∃ιs
    and against a conjunction. [AOpen b] selects the view of
    [ex_open] by its flag b ([aopen]). In checking position the node
    [AOpenC b i t] opens at the expected type and carries no result
    type ([c_open]). E-Box checks its body with the box binder untyped. E-Rec
    is the node [ARec T t]. It synthesizes T and checks t at T with the
    box as the outer variable 0. Its side condition [recable] asks that
    the erasure of t is a box whose body leaves its own binder unused,
    and [recable_dec] of algorithmic/Annot.v decides it by comparing
    terms. E-Gen-Sess, the node [AGenS], checks its abstraction once, at
    the fresh instance [box_inst] above [gen_base] of
    algorithmic/Annot.v, and asks its contexts contractive, which makes
    the check sound for every instance ([typed_sinst], static/Sinst.v).
    E-Gen-Pt and E-Gen-Imp, the nodes [AGenP] and [AGenC], check their
    abstraction once under the fresh points or the constraint. A λ or
    a box checked against ∀ιs, ∀αs or a constraint introduces the
    quantifier itself, by the premises of E-Gen-Pt, E-Gen-Sess and
    E-Gen-Imp with no Gen node ([c_genp_lam], [c_genp_box], [c_gens_lam],
    [c_gens_box], [c_genc_lam], [c_genc_box]). The nodes
    remain for every other abstraction. E-New,
    E-At and E-Fresh are the nodes [ANew], [AAt p] and [AFresh C]. A
    creation synthesizes Иι. [newpair], and the two placements read the
    И off the synthesized type. The [plain] premises of E-Abs, E-App,
    E-Pair, E-Inj, E-Pack and E-Conj are premises of [c_lam], [a_app],
    [a_pair], [c_inj], [c_pack] and [c_conj]. *)

From GV Require Export algorithmic.Annot.

(** The pair a creation synthesizes under Иι, the point ι being the
    variable 0. *)
Definition newpair (S : sty) (m1 m2 : tix) : ty :=
  TProd (TSess S (pvar 0) m1.1 m1) (TSess (dual S) (pvar 0)‾ m2.1 m2).

Lemma newpair_at y S m1 m2 :
  ty_inst [y] (newpair S m1 m2) = TProd (TSess S y m1.1 m1) (TSess (dual S) y‾ m2.1 m2).
Proof. apply ty_inst_newpair. Qed.

(** The forms checked by synthesis and subtyping. *)
Definition by_sub (t : aexpr) : bool :=
  match t with
  | ALam _ | AInj _ _ | ACase _ _ _ | ABox _ | AGenP _ | AGenS _ | AGenC _ | APack _ _ | AConj _
  | APair _ _ | ALetU _ _ | ALetP _ _ | AOpenC _ _ _ => false
  | _ => true
  end.

(** The abstractions that introduce a quantifier without a Gen node
    ([c_genp_lam], …, [c_genc_box]). *)
Definition abs_node (t : aexpr) : bool :=
  match t with ALam _ | ABox _ => true | _ => false end.

Lemma abs_node_is_abs t : abs_node t = true → is_abs (erase t).
Proof. destruct t; simpl; done. Qed.

(** ** The views of E-Open

    The flag of [AOpen b] fixes the view of [ex_open]. With b false
    the open takes ∃ιs alone. With b true it eliminates a conjunction,
    alone or right below ∃ιs. Given b and the entry, the view is unique
    ([aopen_det]). *)
Inductive aopen : bool → ty → nat → bcs → ty → Prop :=
  | aop_ex m T : aopen false (TExP m T) m bcs_true T
  | aop_and lb C T : aopen true (TAnd lb C T) 0 C T
  | aop_exand m lb C T : aopen true (TExP m (TAnd lb (bcs_bind m C) T)) m C T.

Lemma aopen_ex_open b T0 m C T : aopen b T0 m C T → ex_open T0 m C T.
Proof. destruct 1; constructor. Qed.

Lemma ex_open_aopen T0 m C T : ex_open T0 m C T → ∃ b, aopen b T0 m C T.
Proof. destruct 1; eexists; constructor. Qed.

Definition aopen_at (b : bool) (T0 : ty) (m : nat) (C : bcs) (T : ty) : Prop :=
  match b, T0 with
  | false, TExP m0 T1 => m = m0 ∧ C = bcs_true ∧ T = T1
  | true, TAnd _ C0 T1 => m = 0 ∧ C = C0 ∧ T = T1
  | true, TExP m0 (TAnd _ Cb T1) => m = m0 ∧ Cb = bcs_bind m C ∧ T = T1
  | _, _ => False
  end.

Lemma aopen_inv b T0 m C T : aopen b T0 m C T → aopen_at b T0 m C T.
Proof. destruct 1; simpl; done. Qed.

Lemma aopen_at_aopen b T0 m C T : aopen_at b T0 m C T → aopen b T0 m C T.
Proof.
  destruct b, T0 as [| | | | | |m0 T1| | | |lb C0 T1|]; simpl; try done.
  - destruct T1; try done. intros (-> & -> & ->). constructor.
  - intros (-> & -> & ->). constructor.
  - intros (-> & -> & ->). constructor.
Qed.

Lemma aopen_det b T0 m C T m' C' T' :
  aopen b T0 m C T → aopen b T0 m' C' T' → m = m' ∧ C = C' ∧ T = T'.
Proof.
  intros H1 H2. apply aopen_inv in H1, H2.
  destruct b, T0 as [| | | | | |m0 T1| | | |lb C0 T1|]; simpl in *; try done.
  - destruct T1; try done. destruct H1 as (-> & E1 & ->), H2 as (-> & E2 & ->).
    split_and!; [done| |done]. rewrite E1 in E2.
    apply (f_equal (bcs_unbind m0)) in E2. by rewrite !bcs_unbind_bind in E2.
  - naive_solver.
  - naive_solver.
Qed.

(** The future of the first premise of a binary rule. *)
Definition fut1 (F : sfuture) (Θ2 : tenv) (Δ2 : lenv) : sfuture :=
  sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2).

Section algo.
  Context (W : sworld) (N : mode).

  Inductive syn : tenv → hctx → lenv → sfuture → aexpr → ty → fuel → Prop :=
    | a_unit Γ Δ F :
        lenv_unl Δ →
        syn ∅ Γ Δ F AUnit TUnit (Some 0)
    | a_var Γ Δ F x T :
        lenv_only Δ x T →
        syn ∅ Γ Δ F (AVar x) T (Some 0)
    | a_chan Γ Δ F o S x a m :
        lenv_unl Δ → fle a m.1 →
        syn {[o := TE S x a m]} Γ Δ F (AChan o) (TSess S x a m) (Some 0)
    | a_app Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 ub lb c T U a1 c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 (TLolli ub lb c T U a1) c1 →
        ub_below_u W Γ ub F → plain T →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        chk Θ2' Γ Δ2' (sf_unionb F (lb_heads lb) (lb_bot lb)) t2 T c2 →
        fle c2 a1 →
        syn Θ Γ Δ F (AApp t1 t2) U (fadd c1 (fadd c2 c))
    | a_pair Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T1 T1' T2 c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 T1 c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        syn Θ2' Γ Δ2' (sf_unionb F (heads T1) (hbot T1)) t2 T2 c2 →
        tage c2 T1 T1' → plain T1 → plain T2 →
        syn Θ Γ Δ F (APair t1 t2) (TProd T1' T2) (fadd c1 c2)
    | a_letu Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        chk Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 TUnit c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        syn Θ2' Γ Δ2' F t2 T c2 →
        syn Θ Γ Δ F (ALetU t1 t2) T (fadd c1 c2)
    | a_letp Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T1 T2 T c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 (TProd T1 T2) c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        syn Θ2' Γ (Some T2 :: Some T1 :: Δ2') F t2 T c2 →
        syn Θ Γ Δ F (ALetP t1 t2) T (fadd c1 c2)
    | a_force Θ Γ Δ F t ub c U c0 :
        syn Θ Γ Δ F t (TBox ub c U) c0 →
        ub_below_s W Γ ub F →
        syn Θ Γ Δ F (AForce t) U (fadd c0 (fadd (Some 1) c))
    | a_instp Θ Γ Δ F t m T xs c :
        syn Θ Γ Δ F t (TAllP m T) c → length xs = m →
        syn Θ Γ Δ F (AInstP xs t) (ty_inst xs T) c
    | a_insts Θ Γ Δ F t k T ss c :
        syn Θ Γ Δ F t (TAllS k T) c → length ss = k → sinsts N ss →
        syn Θ Γ Δ F (AInstS ss t) (sinst_ty (slist ss) T) c
    | a_instc Θ Γ Δ F t lb C T a c :
        syn Θ Γ Δ F t (TImp lb C T a) c → hold_at W Γ C [] →
        syn Θ Γ Δ F (AInstC t) T c
    | a_send Θ Γ Δ F t S0 x m T S aS mS Tp Tp' c0 :
        syn Θ Γ Δ F t (TProd Tp (TSess S0 x aS mS)) c0 →
        unfoldS S0 = SSeq (SSnd m T) S → pscoped m T → below_ty W Γ x (payload_at m T x) →
        ub_below_s W Γ (Some x) F →
        tage (Some 1) Tp Tp' → tsub W Γ Tp' (payload_at m T x) →
        syn Θ Γ Δ F (AOp PSend t) (TSess S x⁺ mS.1 mS) (fadd c0 (Some 1))
    | a_recv Θ Γ Δ F t S0 x m T S a mS c0 :
        syn Θ Γ Δ F t (TSess S0 x a mS) c0 →
        unfoldS S0 = SSeq (SRcv m T) S → pscoped m T →
        ub_below_s W Γ (Some x) F →
        syn Θ Γ Δ F (AOp PRecv t) (TProd (payload_at m T x) (TSess S x⁺ mS.1 mS)) (fadd c0 (Some 1))
    | a_close Θ Γ Δ F t S0 x a mS c0 :
        syn Θ Γ Δ F t (TSess S0 x a mS) c0 →
        close_ok N S0 →
        ub_below_s W Γ (Some x) F →
        syn Θ Γ Δ F (AOp PClose t) TUnit (fadd c0 (Some 1))
    | a_select (i : bool) Θ Γ Δ F t S0 x S1 S2 a mS c0 :
        syn Θ Γ Δ F t (TSess S0 x a mS) c0 →
        unfoldS S0 = SPlus S1 S2 →
        ub_below_s W Γ (Some x) F →
        syn Θ Γ Δ F (AOp (PSel i) t) (TSess (if i then S2 else S1) (sel_pt x i) mS.1 mS) (fadd c0 (Some 1))
    | a_branch Θ Γ Δ F t S0 x S1 S2 a mS c0 :
        syn Θ Γ Δ F t (TSess S0 x a mS) c0 →
        unfoldS S0 = SWith S1 S2 →
        ub_below_s W Γ (Some x) F →
        syn Θ Γ Δ F (AOp PBra t)
          (TSum (TSess S1 (bra_pt x false) mS.1 mS) (TSess S2 (bra_pt x true) mS.1 mS)) (fadd c0 (Some 1))
    | a_link Θ Γ Δ F t S x a1 m1 a2 m2 c0 :
        syn Θ Γ Δ F t (TProd (TSess S x a1 m1) (TSess (dual S) x‾ a2 m2)) c0 →
        tlink a1 m2 → tlink a2 m1 →
        syn Θ Γ Δ F (AOp PLink t) TUnit c0
    | a_spawn Θ Γ Δ F t ub lb c' a c0 :
        syn Θ Γ Δ F t (TLolli ub lb c' TUnit TUnit a) c0 →
        syn Θ Γ Δ F (AOp PSpawn t) TUnit c0
    | a_new Γ Δ F S m1 m2 :
        lenv_unl Δ → tpair m1 m2 → tfin N m1 → tfin N m2 → scontr S →
        syn ∅ Γ Δ F (ANew S m1 m2) (TFresh (newpair S m1 m2)) (Some 0)
    | a_at Θ Γ Δ F t T p c :
        syn Θ Γ Δ F t (TFresh T) c →
        syn Θ Γ Δ F (AAt p t) (ty_inst [p] T) c
    | a_fresh Θ Γ Δ F t T C c :
        new_ok N W Γ C → syn Θ Γ Δ F t (TFresh T) c →
        syn Θ Γ Δ F (AFresh C t) (TEx LBot 1 C T) c
    | a_asc Θ Γ Δ F t T c c' :
        chk Θ Γ Δ F t T c → fle c c' →
        syn Θ Γ Δ F (AAsc T c' t) T c'
    | a_open Θ Γ Δ F t b i T0 m C T U c :
        Δ !! i = Some (Some T0) → aopen b T0 m C T → ¬ unlimited T → cons_open W Γ m C →
        chk (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
          (<[i := Some T]> (lenv_pinst (pshift m) Δ))
          (sf_pinst (pshift m) F) t (pinst_ty (pshift m) U) c →
        syn Θ Γ Δ F (AOpen b i U t) U c
    | a_rec Γ Δ F t T c :
        lenv_unl Δ → tcontr T → recable (erase t) →
        chk ∅ Γ (Some T :: Δ) F t T c →
        syn ∅ Γ Δ F (ARec T t) T c

  with chk : tenv → hctx → lenv → sfuture → aexpr → ty → fuel → Prop :=
    | c_lam Θ Θh Γ Δ Δh F t T U ub lb c a c0 :
        lbx_below_h W Γ lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh → tcontr T → plain T →
        chk Θh Γ (Some T :: Δh) (abs_fut ub) t U c0 → fle c0 c →
        chk Θ Γ Δ F (ALam t) (TLolli ub lb c T U a) (Some 0)
    | c_inj (i : bool) Θ Γ Δ F t T U c :
        tcontr (TSum T U) → plain T → plain U →
        chk Θ Γ Δ F t (if i then U else T) c →
        chk Θ Γ Δ F (AInj i t) (TSum T U) c
    | c_case Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t t1 t2 T1 T2 T c0 c1 c2 :
        tpart (erase t) Θ = (Θ1, Θ2) → lpart (erase t) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t (TSum T1 T2) c0 →
        thage c0 Θ2 Θ2' → lage c0 Δ2 Δ2' →
        chk Θ2' Γ (Some T1 :: Δ2') F t1 T c1 →
        chk Θ2' Γ (Some T2 :: Δ2') F t2 T c2 →
        chk Θ Γ Δ F (ACase t t1 t2) T (fadd c0 (fmax c1 c2))
    | c_box Γ Δ F t ub c U c0 :
        lenv_unl Δ → tcontr U →
        chk ∅ Γ (None :: Δ) (∅, Some (rest_of ub)) t U c0 →
        fle c0 c →
        chk ∅ Γ Δ F (ABox t) (TBox ub c U) (Some 0)
    | c_genp Θ Γ Δ F t m T c :
        is_abs (erase t) →
        chk (tenv_pinst (pshift m) Θ) (hc_open m bcs_true Γ) (lenv_pinst (pshift m) Δ)
          (sf_pinst (pshift m) F) t T c →
        chk Θ Γ Δ F (AGenP t) (TAllP m T) c
    | c_gens Θ Γ Δ F t k T c :
        is_abs (erase t) → tcontr T → tenv_contr Θ → lenv_contr Δ →
        chk Θ Γ Δ F t (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c →
        chk Θ Γ Δ F (AGenS t) (TAllS k T) c
    | c_genc Θ Θh Γ Δ Δh F t lb C T a c :
        is_abs (erase t) → lbx_below_h W Γ lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        chk (tenv_pinst (pshift 0) Θh) (hc_open 0 C Γ) (lenv_pinst (pshift 0) Δh)
          (sf_pinst (pshift 0) F) t T c →
        chk Θ Γ Δ F (AGenC t) (TImp lb C T a) c
    | c_genp_lam Θ Γ Δ F t m T c :
        chk (tenv_pinst (pshift m) Θ) (hc_open m bcs_true Γ) (lenv_pinst (pshift m) Δ)
          (sf_pinst (pshift m) F) (ALam t) T c →
        chk Θ Γ Δ F (ALam t) (TAllP m T) c
    | c_gens_lam Θ Γ Δ F t k T c :
        tcontr T → tenv_contr Θ → lenv_contr Δ →
        chk Θ Γ Δ F (ALam t) (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c →
        chk Θ Γ Δ F (ALam t) (TAllS k T) c
    | c_genc_lam Θ Θh Γ Δ Δh F t lb C T a c :
        lbx_below_h W Γ lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        chk (tenv_pinst (pshift 0) Θh) (hc_open 0 C Γ) (lenv_pinst (pshift 0) Δh)
          (sf_pinst (pshift 0) F) (ALam t) T c →
        chk Θ Γ Δ F (ALam t) (TImp lb C T a) c
    | c_genp_box Θ Γ Δ F t m T c :
        chk (tenv_pinst (pshift m) Θ) (hc_open m bcs_true Γ) (lenv_pinst (pshift m) Δ)
          (sf_pinst (pshift m) F) (ABox t) T c →
        chk Θ Γ Δ F (ABox t) (TAllP m T) c
    | c_gens_box Θ Γ Δ F t k T c :
        tcontr T → tenv_contr Θ → lenv_contr Δ →
        chk Θ Γ Δ F (ABox t) (sinst_ty (slist (box_inst (gen_base k T Θ Δ) k)) T) c →
        chk Θ Γ Δ F (ABox t) (TAllS k T) c
    | c_genc_box Θ Θh Γ Δ Δh F t lb C T a c :
        lbx_below_h W Γ lb (tenv_heads Θ ∪ lenv_heads Δ) (lenv_bot Δ) →
        thage a Θ Θh → lage a Δ Δh →
        chk (tenv_pinst (pshift 0) Θh) (hc_open 0 C Γ) (lenv_pinst (pshift 0) Δh)
          (sf_pinst (pshift 0) F) (ABox t) T c →
        chk Θ Γ Δ F (ABox t) (TImp lb C T a) c
    | c_pack Θ Γ Δ F t m T xs c :
        length xs = m → plain T →
        chk Θ Γ Δ F t (ty_inst xs T) c →
        chk Θ Γ Δ F (APack xs t) (TExP m T) c
    | c_conj Θ Γ Δ F t lb C T c :
        hold_at W Γ C [] → lbx_below_h W Γ lb (heads T) (hbot T) → plain T →
        chk Θ Γ Δ F t T c →
        chk Θ Γ Δ F (AConj t) (TAnd lb C T) c
    | c_letu Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        chk Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 TUnit c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        chk Θ2' Γ Δ2' F t2 T c2 →
        chk Θ Γ Δ F (ALetU t1 t2) T (fadd c1 c2)
    | c_letp Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T1 T2 T c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 (TProd T1 T2) c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        chk Θ2' Γ (Some T2 :: Some T1 :: Δ2') F t2 T c2 →
        chk Θ Γ Δ F (ALetP t1 t2) T (fadd c1 c2)
    | c_pair Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F t1 t2 T1 T1' T2 c1 c2 :
        tpart (erase t1) Θ = (Θ1, Θ2) → lpart (erase t1) Δ = (Δ1, Δ2) →
        syn Θ1 Γ Δ1 (fut1 F Θ2 Δ2) t1 T1 c1 →
        thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
        chk Θ2' Γ Δ2' (sf_unionb F (heads T1) (hbot T1)) t2 T2 c2 →
        tage c2 T1 T1' → plain T1 → plain T2 →
        chk Θ Γ Δ F (APair t1 t2) (TProd T1' T2) (fadd c1 c2)
    | c_open Θ Γ Δ F t b i T0 m C T U c :
        Δ !! i = Some (Some T0) → aopen b T0 m C T → ¬ unlimited T → cons_open W Γ m C →
        chk (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
          (<[i := Some T]> (lenv_pinst (pshift m) Δ))
          (sf_pinst (pshift m) F) t (pinst_ty (pshift m) U) c →
        chk Θ Γ Δ F (AOpenC b i t) U c
    | c_sub Θ Γ Δ F t T0 T c :
        by_sub t = true →
        syn Θ Γ Δ F t T0 c → tsub W Γ T0 T → (tcontr T0 → tcontr T) →
        chk Θ Γ Δ F t T c.

  Scheme syn_mut := Induction for syn Sort Prop
    with chk_mut := Induction for chk Sort Prop.
  Combined Scheme syn_chk_mut from syn_mut, chk_mut.
End algo.
