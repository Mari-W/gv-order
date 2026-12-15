(** * Surface terms: the annotations the algorithm infers

    The algorithmic judgment of algorithmic/Algo.v reads every choice of
    the declarative judgment off an annotation. Three of them are
    inferred here, so the surface syntax [sexpr] drops them.

    - The tickets and bounds of [new]. A new channel takes tickets and
      bounds t1, t2 with [tpair t1 t2], finite tickets at the mode
      Some n. No rule bounds them by n, so the algorithm tries the finite
      set [tk_cands] of the pairs whose numbers are at most n, bounds
      ∞ included. It contains the tickets of main at the bound N = n
      ([tk_cands_at]). At the mode None a new channel takes ∞ tickets
      and bound. Tickets outside the candidates stay an annotation, and
      the deadlock-free instance never needs one ([styped_iff_df]).
    - The instance of an instantiation that binds no point, or no
      session variable. The list is then empty.
    - The witness of [pack] when the existential binds no point.

    A creation at a fresh base under a constraint is [INew C S tk] and
    one at a field is [INewF x κ S tk], as in the earlier development.
    They stand for [AFresh C (ANew S m1 m2)] and
    [AAt (x·κ) (ANew S m1 m2)]. The bare creation [INewB S tk] and the
    placements [IAt p u] and [IFresh C u] cover the other annotated
    terms, so that every annotated term strips to a surface term.

    [elabs N u] lists the annotated terms of algorithmic/Annot.v that a
    surface term stands for. It is finite. [ssyn] and [schk] hold when
    one of them synthesizes or checks, and [ssyn_dec], [schk_dec] decide
    them by running [alg] on each, relative to the oracles of
    algorithmic/Oracles.v. [strip N t] removes the inferable annotations
    of an annotated term, and every derivation of t gives one of
    [strip N t] ([elabs_strip]). So the agreement with [typed] carries
    over ([styped_iff_any]), with no ticket annotation at a finite mode
    when every [new] takes candidate tickets ([styped_iff]).

    At N = ∞ the annotations carry no number at all. [syn_df] moves a
    derivation at any N to N = ∞ with every number of the annotations at
    ∞ ([t_df]), and [styped_iff_df] states the deadlock-free instance
    over surface terms whose annotations are those of N = ∞
    ([df_annot]). *)

From GV Require Export algorithmic.Decide.

(** ** Surface terms *)

Inductive sexpr :=
  | IVar (x : nat)
  | IUnit
  | IChan (o : cend)
  | ILam (u : sexpr)
  | IApp (u1 u2 : sexpr)
  | IPair (u1 u2 : sexpr)
  | ILetU (u1 u2 : sexpr)
  | ILetP (u1 u2 : sexpr)
  | IInj (b : bool) (u : sexpr)
  | ICase (u u1 u2 : sexpr)
  | IBox (u : sexpr)
  | INew (C : bcs) (S : sty) (tk : option (tix * tix))
  | INewF (x : point) (κ : field) (S : sty) (tk : option (tix * tix))
  | INewB (S : sty) (tk : option (tix * tix))
  | IAt (p : point) (u : sexpr)
  | IFresh (C : bcs) (u : sexpr)
  | IOp (k : prim) (u : sexpr)
  | IForce (u : sexpr)
  | IInstP (xs : option (list point)) (u : sexpr)
  | IInstS (ss : option (list sty)) (u : sexpr)
  | IInstC (u : sexpr)
  | IGenP (u : sexpr)
  | IGenS (u : sexpr)
  | IGenC (u : sexpr)
  | IAsc (T : ty) (c : fuel) (u : sexpr)
  | IPack (xs : option (list point)) (u : sexpr)
  | IConj (u : sexpr)
  | IOpen (b : bool) (i : nat) (U : ty) (u : sexpr)
  | IRec (T : ty) (u : sexpr)
  | IOpenC (b : bool) (i : nat) (u : sexpr).

Fixpoint serase (u : sexpr) : expr :=
  match u with
  | IVar x => Var x
  | IUnit => EUnit
  | IChan o => Chan o
  | ILam u => Lam (serase u)
  | IApp u1 u2 => App (serase u1) (serase u2)
  | IPair u1 u2 => Pair (serase u1) (serase u2)
  | ILetU u1 u2 => LetU (serase u1) (serase u2)
  | ILetP u1 u2 => LetP (serase u1) (serase u2)
  | IInj b u => Inj b (serase u)
  | ICase u u1 u2 => Case (serase u) (serase u1) (serase u2)
  | IBox u => EBox (serase u)
  | INew _ _ _ | INewF _ _ _ _ | INewB _ _ => ENew
  | IOp k u => Op k (serase u)
  | IForce u => EForce (serase u)
  | IAt _ u | IFresh _ u
  | IInstP _ u | IInstS _ u | IInstC u | IGenP u | IGenS u | IGenC u
  | IAsc _ _ u | IPack _ u | IConj u | IOpen _ _ _ u | IOpenC _ _ u => serase u
  | IRec _ u => derec (serase u)
  end.

(** ** Elaboration *)

(** The bounds up to n, and ∞. *)
Definition fuel_upto (n : nat) : list fuel := None :: (Some <$> seq 0 (S n)).

Lemma elem_of_fuel_upto n u : u ∈ fuel_upto n ↔ u = None ∨ ∃ k, u = Some k ∧ k ≤ n.
Proof.
  unfold fuel_upto. rewrite elem_of_cons, list_elem_of_fmap. setoid_rewrite elem_of_seq.
  split; [intros [->|(k & -> & Hk)]; [by left|right; exists k; split; [done|lia]]|].
  intros [->|(k & -> & Hk)]; [by left|right; exists k; split; [done|lia]].
Qed.

(** The tickets and bounds a [new] may take. At the mode N = Some n the
    candidates are the pairs t1, t2 with [tpair t1 t2], finite tickets
    at most n and bounds at most n or ∞. At the mode None the one
    candidate is ∞ everywhere. *)
Definition tk_cands (N : fuel) (tk : option (tix * tix)) : list (tix * tix) :=
  match tk with
  | Some p => [p]
  | None =>
      match N with
      | Some n =>
          filter (λ p : tix * tix, tpair p.1 p.2)
            (seq 0 (S n) ≫= λ i, seq 0 (S n) ≫= λ j, fuel_upto n ≫= λ u1,
               (λ u2, ((Some i, u1), (Some j, u2))) <$> fuel_upto n)
      | None => [(tinf, tinf)]
      end
  end.

Lemma elem_of_tk_cands n t1 t2 :
  (t1, t2) ∈ tk_cands (Some n) None ↔
  tpair t1 t2 ∧ (∃ i, t1.1 = Some i ∧ i ≤ n) ∧ (∃ j, t2.1 = Some j ∧ j ≤ n) ∧
  t1.2 ∈ fuel_upto n ∧ t2.2 ∈ fuel_upto n.
Proof.
  cbn [tk_cands]. rewrite list_elem_of_filter. split.
  - intros [Hp Hin]. split; [done|].
    repeat (apply list_elem_of_bind in Hin as (? & Hin & ?)).
    apply list_elem_of_fmap in Hin as (? & [= -> ->] & ?). cbn [fst snd].
    repeat match goal with H : _ ∈ seq _ _ |- _ => apply elem_of_seq in H end.
    split_and!; [eexists; split; [done|lia]|eexists; split; [done|lia]|done|done].
  - destruct t1 as [m1 u1], t2 as [m2 u2]. cbn [fst snd].
    intros (Hp & (i & -> & Hi) & (j & -> & Hj) & Hu1 & Hu2). split; [done|].
    apply list_elem_of_bind. exists i. split; [|apply elem_of_seq; lia].
    apply list_elem_of_bind. exists j. split; [|apply elem_of_seq; lia].
    apply list_elem_of_bind. exists u1. split; [|done].
    apply list_elem_of_fmap. by exists u2.
Qed.

(** The tickets of the bound N = n of main (static/Embed.v) are
    candidates: tickets i and j with i + j ≤ n, both bounds n. *)
Lemma tk_cands_at n i j : i + j ≤ n → ((Some i, Some n), (Some j, Some n)) ∈ tk_cands (Some n) None.
Proof.
  intros H. apply elem_of_tk_cands. split_and!.
  - apply tpair_at. unfold tsum_ok. simpl. lia.
  - eexists; split; [done|lia].
  - eexists; split; [done|lia].
  - apply elem_of_fuel_upto. right. by exists n.
  - apply elem_of_fuel_upto. right. by exists n.
Qed.

Definition lmap2 {A B C} (f : A → B → C) (l1 : list A) (l2 : list B) : list C :=
  l1 ≫= λ a, f a <$> l2.

Lemma elem_of_lmap2 {A B C} (f : A → B → C) l1 l2 c :
  c ∈ lmap2 f l1 l2 ↔ ∃ a b, c = f a b ∧ a ∈ l1 ∧ b ∈ l2.
Proof.
  unfold lmap2. rewrite list_elem_of_bind. split.
  - intros (a & Hc & Ha). apply list_elem_of_fmap in Hc as (b & -> & Hb). eauto.
  - intros (a & b & -> & Ha & Hb). exists a. split; [|done]. apply list_elem_of_fmap. eauto.
Qed.

Fixpoint elabs (N : fuel) (u : sexpr) : list aexpr :=
  match u with
  | IVar x => [AVar x]
  | IUnit => [AUnit]
  | IChan o => [AChan o]
  | ILam u => ALam <$> elabs N u
  | IApp u1 u2 => lmap2 AApp (elabs N u1) (elabs N u2)
  | IPair u1 u2 => lmap2 APair (elabs N u1) (elabs N u2)
  | ILetU u1 u2 => lmap2 ALetU (elabs N u1) (elabs N u2)
  | ILetP u1 u2 => lmap2 ALetP (elabs N u1) (elabs N u2)
  | IInj b u => AInj b <$> elabs N u
  | ICase u u1 u2 => lmap2 (λ t t12, ACase t t12.1 t12.2) (elabs N u) (lmap2 pair (elabs N u1) (elabs N u2))
  | IBox u => ABox <$> elabs N u
  | INew C Sp tk => (λ p, AFresh C (ANew Sp p.1 p.2)) <$> tk_cands N tk
  | INewF x κ Sp tk => (λ p, AAt (x·κ) (ANew Sp p.1 p.2)) <$> tk_cands N tk
  | INewB Sp tk => (λ p, ANew Sp p.1 p.2) <$> tk_cands N tk
  | IAt p u => AAt p <$> elabs N u
  | IFresh C u => AFresh C <$> elabs N u
  | IOp k u => AOp k <$> elabs N u
  | IForce u => AForce <$> elabs N u
  | IInstP None u => AInstP [] <$> elabs N u
  | IInstP (Some xs) u => AInstP xs <$> elabs N u
  | IInstS None u => AInstS [] <$> elabs N u
  | IInstS (Some ss) u => AInstS ss <$> elabs N u
  | IInstC u => AInstC <$> elabs N u
  | IGenP u => AGenP <$> elabs N u
  | IGenS u => AGenS <$> elabs N u
  | IGenC u => AGenC <$> elabs N u
  | IAsc T c u => AAsc T c <$> elabs N u
  | IPack None u => APack [] <$> elabs N u
  | IPack (Some xs) u => APack xs <$> elabs N u
  | IConj u => AConj <$> elabs N u
  | IOpen b i U u => AOpen b i U <$> elabs N u
  | IRec T u => ARec T <$> elabs N u
  | IOpenC b i u => AOpenC b i <$> elabs N u
  end.

Lemma elabs_erase N u t : t ∈ elabs N u → erase t = serase u.
Proof.
  revert t. induction u as [| | |u IH|u1 IH1 u2 IH2|u1 IH1 u2 IH2|u1 IH1 u2 IH2|u1 IH1 u2 IH2|b u IH
                           |u IH u1 IH1 u2 IH2|u IH|C Sp tk|x κ Sp tk|Sp tk|p u IH|C u IH|k u IH|u IH|[xs|] u IH|[ss|] u IH
                           |u IH|u IH|u IH|u IH|T c u IH
                           |[xs|] u IH|u IH|b i U u IH|T u IH|b i u IH]; intros t Ht; simpl in Ht;
    repeat match goal with
    | H : _ ∈ [_] |- _ => apply list_elem_of_singleton in H; subst
    | H : _ ∈ _ <$> _ |- _ => apply list_elem_of_fmap in H as (? & -> & ?)
    | H : _ ∈ lmap2 _ _ _ |- _ => apply elem_of_lmap2 in H as (? & ? & -> & ? & ?)
    end; simpl; try done; f_equal; eauto.
Qed.

(** ** The surface judgments *)

Definition ssyn (W : sworld) (N : fuel) Θ Γ Δ F (u : sexpr) (T : ty) (c : fuel) : Prop :=
  ∃ t, t ∈ elabs N u ∧ syn W (fmode N) Θ Γ Δ F t T c.

Definition schk (W : sworld) (N : fuel) Θ Γ Δ F (u : sexpr) (T : ty) (c : fuel) : Prop :=
  ∃ t, t ∈ elabs N u ∧ chk W (fmode N) Θ Γ Δ F t T c.

Theorem ssyn_sound W N Θ Γ Δ F u T c :
  ssyn W N Θ Γ Δ F u T c → typed W (fmode N) Θ Γ Δ F (serase u) T c.
Proof.
  intros (t & Ht & Hs). rewrite <-(elabs_erase N u t Ht). by apply (proj1 (algo_sound W (fmode N))).
Qed.

Theorem schk_sound W N Θ Γ Δ F u T c :
  schk W N Θ Γ Δ F u T c → typed W (fmode N) Θ Γ Δ F (serase u) T c.
Proof.
  intros (t & Ht & Hs). rewrite <-(elabs_erase N u t Ht). by apply (proj2 (algo_sound W (fmode N))).
Qed.

(** ** Decidability *)

Section dec.
  Context `{SltOracle, HoldOracle, ConsOracle, NewOracle, BcsOracle, SequivOracle, SsubOracle}.
  Context (W : sworld) (N : fuel).

  Fixpoint find_syn (l : list aexpr) Θ Γ Δ F : option (ty * fuel) :=
    match l with
    | [] => None
    | t :: l' => match (alg W (fmode N) t).1 Θ Γ Δ F with Some Tc => Some Tc | None => find_syn l' Θ Γ Δ F end
    end.

  Fixpoint find_chk (l : list aexpr) Θ Γ Δ F T : option fuel :=
    match l with
    | [] => None
    | t :: l' => match (alg W (fmode N) t).2 Θ Γ Δ F T with Some c => Some c | None => find_chk l' Θ Γ Δ F T end
    end.

  Lemma find_syn_spec l Θ Γ Δ F :
    (∀ Tc, find_syn l Θ Γ Δ F = Some Tc → ∃ t, t ∈ l ∧ syn W (fmode N) Θ Γ Δ F t Tc.1 Tc.2) ∧
    (find_syn l Θ Γ Δ F = None → ∀ t T c, t ∈ l → ¬ syn W (fmode N) Θ Γ Δ F t T c).
  Proof.
    induction l as [|t l IH]; simpl.
    - split; [done|]. intros _ t T c Ht. by apply elem_of_nil in Ht.
    - destruct ((alg W (fmode N) t).1 Θ Γ Δ F) as [[T c]|] eqn:E.
      + split; [|done]. intros Tc [= <-]. exists t. split; [apply list_elem_of_here|].
        by apply (proj1 (alg_sound W (fmode N) t)).
      + destruct IH as [IH1 IH2]. split.
        * intros Tc HTc. destruct (IH1 Tc HTc) as (t' & Ht' & Hs). exists t'. split; [by right|done].
        * intros Hn t' T c Ht' Hs. apply elem_of_cons in Ht' as [->|Ht'].
          -- apply (proj1 (alg_complete W (fmode N))) in Hs. congruence.
          -- by eapply IH2.
  Qed.

  Lemma find_chk_spec l Θ Γ Δ F T :
    (∀ c, find_chk l Θ Γ Δ F T = Some c → ∃ t, t ∈ l ∧ chk W (fmode N) Θ Γ Δ F t T c) ∧
    (find_chk l Θ Γ Δ F T = None → ∀ t c, t ∈ l → ¬ chk W (fmode N) Θ Γ Δ F t T c).
  Proof.
    induction l as [|t l IH]; simpl.
    - split; [done|]. intros _ t c Ht. by apply elem_of_nil in Ht.
    - destruct ((alg W (fmode N) t).2 Θ Γ Δ F T) as [c|] eqn:E.
      + split; [|done]. intros c' [= <-]. exists t. split; [apply list_elem_of_here|].
        by apply (proj2 (alg_sound W (fmode N) t)).
      + destruct IH as [IH1 IH2]. split.
        * intros c' Hc. destruct (IH1 c' Hc) as (t' & Ht' & Hs). exists t'. split; [by right|done].
        * intros Hn t' c Ht' Hs. apply elem_of_cons in Ht' as [->|Ht'].
          -- apply (proj2 (alg_complete W (fmode N))) in Hs. congruence.
          -- by eapply IH2.
  Qed.

  Theorem ssyn_dec Θ Γ Δ F u :
    {Tc | ssyn W N Θ Γ Δ F u Tc.1 Tc.2} + {∀ T c, ¬ ssyn W N Θ Γ Δ F u T c}.
  Proof.
    destruct (find_syn (elabs N u) Θ Γ Δ F) as [Tc|] eqn:E.
    - left. exists Tc. by apply (proj1 (find_syn_spec _ _ _ _ _)).
    - right. intros T c (t & Ht & Hs). by eapply (proj2 (find_syn_spec _ _ _ _ _)).
  Defined.

  Theorem schk_dec Θ Γ Δ F u T :
    {c | schk W N Θ Γ Δ F u T c} + {∀ c, ¬ schk W N Θ Γ Δ F u T c}.
  Proof.
    destruct (find_chk (elabs N u) Θ Γ Δ F T) as [c|] eqn:E.
    - left. exists c. by apply (proj1 (find_chk_spec _ _ _ _ _ _)).
    - right. intros c (t & Ht & Hs). by eapply (proj2 (find_chk_spec _ _ _ _ _ _)).
  Defined.

  (** A surface term has finitely many typings, the results of [alg] on
      its elaborations. *)
  Theorem ssyn_all Θ Γ Δ F u T c :
    ssyn W N Θ Γ Δ F u T c ↔ ∃ t, t ∈ elabs N u ∧ (alg W (fmode N) t).1 Θ Γ Δ F = Some (T, c).
  Proof.
    split.
    - intros (t & Ht & Hs). exists t. split; [done|]. by apply (proj1 (alg_complete W (fmode N))).
    - intros (t & Ht & Hs). exists t. split; [done|]. by apply (proj1 (alg_sound W (fmode N) t)).
  Qed.
End dec.

(** ** Removing the inferable annotations *)

(** A [new] keeps its tickets exactly when they are no candidate. *)
Definition strip_tk (N : fuel) (m1 m2 : tix) : option (tix * tix) :=
  if decide ((m1, m2) ∈ tk_cands N None) then None else Some (m1, m2).
Arguments strip_tk : simpl never.

Lemma strip_tk_inf : strip_tk None tinf tinf = None.
Proof. unfold strip_tk. rewrite decide_True; [done|apply list_elem_of_here]. Qed.

(** A placement of a bare creation strips to the creation of the
    earlier development, at a field ([INewF]) or at a fresh base
    ([INew]). Any other placement keeps its node. u is the stripped
    body. *)
Definition strip_at (N : fuel) (p : point) (t : aexpr) (u : sexpr) : sexpr :=
  match p, t with
  | MkPt (NField q b κ) true 0, ANew Sp m1 m2 => INewF (MkPt q true b) κ Sp (strip_tk N m1 m2)
  | _, _ => IAt p u
  end.
Arguments strip_at : simpl never.

Definition strip_fresh (N : fuel) (C : bcs) (t : aexpr) (u : sexpr) : sexpr :=
  match t with
  | ANew Sp m1 m2 => INew C Sp (strip_tk N m1 m2)
  | _ => IFresh C u
  end.
Arguments strip_fresh : simpl never.

Fixpoint strip (N : fuel) (t : aexpr) : sexpr :=
  match t with
  | AVar x => IVar x
  | AUnit => IUnit
  | AChan o => IChan o
  | ALam t => ILam (strip N t)
  | AApp t1 t2 => IApp (strip N t1) (strip N t2)
  | APair t1 t2 => IPair (strip N t1) (strip N t2)
  | ALetU t1 t2 => ILetU (strip N t1) (strip N t2)
  | ALetP t1 t2 => ILetP (strip N t1) (strip N t2)
  | AInj b t => IInj b (strip N t)
  | ACase t t1 t2 => ICase (strip N t) (strip N t1) (strip N t2)
  | ABox t => IBox (strip N t)
  | ANew Sp m1 m2 => INewB Sp (strip_tk N m1 m2)
  | AAt p t => strip_at N p t (strip N t)
  | AFresh C t => strip_fresh N C t (strip N t)
  | AOp k t => IOp k (strip N t)
  | AForce t => IForce (strip N t)
  | AInstP xs t => IInstP (match xs with [] => None | _ => Some xs end) (strip N t)
  | AInstS ss t => IInstS (match ss with [] => None | _ => Some ss end) (strip N t)
  | AInstC t => IInstC (strip N t)
  | AGenP t => IGenP (strip N t)
  | AGenS t => IGenS (strip N t)
  | AGenC t => IGenC (strip N t)
  | AAsc T c t => IAsc T c (strip N t)
  | APack xs t => IPack (match xs with [] => None | _ => Some xs end) (strip N t)
  | AConj t => IConj (strip N t)
  | AOpen b i U t => IOpen b i U (strip N t)
  | ARec T t => IRec T (strip N t)
  | AOpenC b i t => IOpenC b i (strip N t)
  end.

Lemma serase_strip_at N p t u : serase u = erase t → serase (strip_at N p t u) = erase t.
Proof. intros E. unfold strip_at. destruct p as [[a|a|q b κ] [|] [|n]], t; simpl; done. Qed.

Lemma serase_strip_fresh N C t u : serase u = erase t → serase (strip_fresh N C t u) = erase t.
Proof. intros E. unfold strip_fresh. destruct t; simpl; done. Qed.

Lemma serase_strip N t : serase (strip N t) = erase t.
Proof.
  induction t; simpl; try destruct xs; try destruct ss; simpl; try congruence.
  - by apply serase_strip_at.
  - by apply serase_strip_fresh.
Qed.

(** Every [new] of t takes tickets within both bounds, finite in the
    lock-free mode. *)
Fixpoint tk_ok (N : mode) (t : aexpr) : Prop :=
  match t with
  | AVar _ | AUnit | AChan _ => True
  | ANew _ m1 m2 => tpair m1 m2 ∧ tfin N m1 ∧ tfin N m2
  | AAt _ t | AFresh _ t
  | ALam t | AInj _ t | ABox t | AOp _ t | AForce t | AInstP _ t | AInstS _ t | AInstC t
  | AGenP t | AGenS t | AGenC t | AAsc _ _ t | APack _ t | AConj t
  | AOpen _ _ _ t | ARec _ t | AOpenC _ _ t =>
      tk_ok N t
  | AApp t1 t2 | APair t1 t2 | ALetU t1 t2 | ALetP t1 t2 => tk_ok N t1 ∧ tk_ok N t2
  | ACase t t1 t2 => tk_ok N t ∧ tk_ok N t1 ∧ tk_ok N t2
  end.

Lemma syn_chk_tk_ok W N :
  (∀ Θ Γ Δ F t T c, syn W N Θ Γ Δ F t T c → tk_ok N t) ∧
  (∀ Θ Γ Δ F t T c, chk W N Θ Γ Δ F t T c → tk_ok N t).
Proof. apply syn_chk_mut; intros; simpl; try done; split_and!; done. Qed.

Lemma tk_cands_strip N m1 m2 : (m1, m2) ∈ tk_cands N (strip_tk N m1 m2).
Proof. unfold strip_tk. case_decide; [done|apply list_elem_of_here]. Qed.

Lemma elabs_strip_at N p t u : t ∈ elabs N u → AAt p t ∈ elabs N (strip_at N p t u).
Proof.
  intros Ht. unfold strip_at. destruct p as [[a|a|q b κ] [|] [|n]], t as [| | | | | | | | | | | Sp m1 m2 | | | | | | | | | | | | | | | |]; simpl;
    first [ (apply list_elem_of_fmap; exists (m1, m2); split; [reflexivity|apply tk_cands_strip])
          | (apply list_elem_of_fmap; eexists; split; [reflexivity|exact Ht]) ].
Qed.

Lemma elabs_strip_fresh N C t u : t ∈ elabs N u → AFresh C t ∈ elabs N (strip_fresh N C t u).
Proof.
  intros Ht. unfold strip_fresh. destruct t as [| | | | | | | | | | | Sp m1 m2 | | | | | | | | | | | | | | | |]; simpl;
    first [ (apply list_elem_of_fmap; exists (m1, m2); split; [reflexivity|apply tk_cands_strip])
          | (apply list_elem_of_fmap; eexists; split; [reflexivity|exact Ht]) ].
Qed.

Lemma elabs_strip N t : tk_ok (fmode N) t → t ∈ elabs N (strip N t).
Proof.
  induction t as [| | |t IH|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|b t IH
                 |t IH t1 IH1 t2 IH2|t IH|Sp m1 m2|p t IH|C t IH|k t IH|t IH|xs t IH|ss t IH
                 |t IH|t IH|t IH|t IH|T c t IH
                 |xs t IH|t IH|b i U t IH|T t IH|b i t IH]; simpl; intros Hok; destruct_and?;
    try apply list_elem_of_here;
    try (apply list_elem_of_fmap; eexists; split; [reflexivity|by auto]);
    try (apply elem_of_lmap2; do 2 eexists; split; [reflexivity|split; by auto]).
  - apply elem_of_lmap2. exists t, (t1, t2). split; [done|]. split; [by auto|].
    apply elem_of_lmap2. exists t1, t2. auto.
  - apply list_elem_of_fmap. exists (m1, m2). split; [done|]. by apply tk_cands_strip.
  - by apply elabs_strip_at, IH.
  - by apply elabs_strip_fresh, IH.
  - destruct xs; simpl; apply list_elem_of_fmap; eexists; (split; [reflexivity|by auto]).
  - destruct ss; simpl; apply list_elem_of_fmap; eexists; (split; [reflexivity|by auto]).
  - destruct xs; simpl; apply list_elem_of_fmap; eexists; (split; [reflexivity|by auto]).
Qed.

Theorem ssyn_strip W N Θ Γ Δ F t T c :
  syn W (fmode N) Θ Γ Δ F t T c → ssyn W N Θ Γ Δ F (strip N t) T c.
Proof.
  intros H. exists t. split; [|done]. apply elabs_strip. by eapply (proj1 (syn_chk_tk_ok W (fmode N))).
Qed.

Theorem schk_strip W N Θ Γ Δ F t T c :
  chk W (fmode N) Θ Γ Δ F t T c → schk W N Θ Γ Δ F (strip N t) T c.
Proof.
  intros H. exists t. split; [|done]. apply elabs_strip. by eapply (proj2 (syn_chk_tk_ok W (fmode N))).
Qed.

(** No [new] carries tickets. *)
Fixpoint tk_free (u : sexpr) : Prop :=
  match u with
  | IVar _ | IUnit | IChan _ => True
  | INew _ _ tk | INewF _ _ _ tk | INewB _ tk => tk = None
  | IAt _ u | IFresh _ u
  | ILam u | IInj _ u | IBox u | IOp _ u | IForce u | IInstP _ u | IInstS _ u | IInstC u
  | IGenP u | IGenS u | IGenC u | IAsc _ _ u | IPack _ u | IConj u
  | IOpen _ _ _ u | IRec _ u | IOpenC _ _ u =>
      tk_free u
  | IApp u1 u2 | IPair u1 u2 | ILetU u1 u2 | ILetP u1 u2 => tk_free u1 ∧ tk_free u2
  | ICase u u1 u2 => tk_free u ∧ tk_free u1 ∧ tk_free u2
  end.

(** Every [new] of t takes candidate tickets. *)
Fixpoint tk_in (N : fuel) (t : aexpr) : Prop :=
  match t with
  | AVar _ | AUnit | AChan _ => True
  | ANew _ m1 m2 => (m1, m2) ∈ tk_cands N None
  | AAt _ t | AFresh _ t
  | ALam t | AInj _ t | ABox t | AOp _ t | AForce t | AInstP _ t | AInstS _ t | AInstC t
  | AGenP t | AGenS t | AGenC t | AAsc _ _ t | APack _ t | AConj t
  | AOpen _ _ _ t | ARec _ t | AOpenC _ _ t =>
      tk_in N t
  | AApp t1 t2 | APair t1 t2 | ALetU t1 t2 | ALetP t1 t2 => tk_in N t1 ∧ tk_in N t2
  | ACase t t1 t2 => tk_in N t ∧ tk_in N t1 ∧ tk_in N t2
  end.

Lemma strip_tk_free_at n p t u : tk_in (Some n) t → tk_free u → tk_free (strip_at (Some n) p t u).
Proof.
  intros Ht Hu. unfold strip_at. destruct p as [[a|a|q b κ] [|] [|m]], t; simpl; try done.
  simpl in Ht. unfold strip_tk. by rewrite decide_True.
Qed.

Lemma strip_tk_free_fresh n C t u : tk_in (Some n) t → tk_free u → tk_free (strip_fresh (Some n) C t u).
Proof.
  intros Ht Hu. unfold strip_fresh. destruct t; simpl; try done.
  simpl in Ht. unfold strip_tk. by rewrite decide_True.
Qed.

Lemma strip_tk_free n t : tk_in (Some n) t → tk_free (strip (Some n) t).
Proof.
  induction t as [| | |t IH|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|b t IH
                 |t IH t1 IH1 t2 IH2|t IH|Sp m1 m2|p t IH|C t IH|k t IH|t IH|xs t IH|ss t IH
                 |t IH|t IH|t IH|t IH|T c t IH
                 |xs t IH|t IH|b i U t IH|T t IH|b i t IH];
    simpl; intros Hk; destruct_and?; try destruct xs; try destruct ss; simpl; split_and?; auto.
  - unfold strip_tk. by rewrite decide_True.
  - by apply strip_tk_free_at; [|apply IH].
  - by apply strip_tk_free_fresh; [|apply IH].
Qed.

Lemma elabs_tk_in N u t : tk_free u → t ∈ elabs N u → tk_in N t.
Proof.
  revert t. induction u as [| | |u IH|u1 IH1 u2 IH2|u1 IH1 u2 IH2|u1 IH1 u2 IH2|u1 IH1 u2 IH2|b u IH
                           |u IH u1 IH1 u2 IH2|u IH|C Sp tk|x κ Sp tk|Sp tk|p u IH|C u IH|k u IH|u IH|[xs|] u IH|[ss|] u IH
                           |u IH|u IH|u IH|u IH|T c u IH
                           |[xs|] u IH|u IH|b i U u IH|T u IH|b i u IH]; intros t Hf Ht; simpl in Hf, Ht; destruct_and?;
    repeat match goal with
    | H : _ ∈ [_] |- _ => apply list_elem_of_singleton in H; subst
    | H : _ ∈ _ <$> _ |- _ => apply list_elem_of_fmap in H as (? & -> & ?)
    | H : _ ∈ lmap2 _ _ _ |- _ => apply elem_of_lmap2 in H as (? & ? & -> & ? & ?)
    end; simpl; split_and?; eauto;
    match goal with H : ?p ∈ tk_cands _ _ |- _ => destruct p; subst; exact H end.
Qed.

(** ** Agreement with the declarative judgment *)

(** At a finite mode no [new] needs its tickets when they are
    candidates ([tk_cands]). The tickets of the bound N = n of main are
    candidates ([tk_cands_at]). *)
Theorem styped_iff W n Θ Γ Δ F e T c :
  tenv_contr Θ → lenv_contr Δ →
  (∃ t, erase t = e ∧ tk_in (Some n) t ∧ syn W (Some tt) Θ Γ Δ F t T c) ↔
  ∃ u, serase u = e ∧ tk_free u ∧ ssyn W (Some n) Θ Γ Δ F u T c.
Proof.
  intros HΘ HΔ. split.
  - intros (t & <- & Hk & Ht).
    exists (strip (Some n) t). split_and!; [apply serase_strip|by apply strip_tk_free|by apply ssyn_strip].
  - intros (u & <- & Hf & t & Hu & Ht). exists t. split_and!; [by eapply elabs_erase|by eapply elabs_tk_in|done].
Qed.

(** At any bound, with tickets kept where N = ∞ meets finite tickets. *)
Theorem styped_iff_any W N Θ Γ Δ F e T c :
  tenv_contr Θ → lenv_contr Δ →
  typed W (fmode N) Θ Γ Δ F e T c ↔ ∃ u, serase u = e ∧ ssyn W N Θ Γ Δ F u T c.
Proof.
  intros HΘ HΔ. split.
  - intros H. destruct (algo_complete_at W (fmode N) _ _ _ _ _ _ _ H HΘ HΔ) as (t & <- & Ht).
    exists (strip N t). split; [apply serase_strip|by apply ssyn_strip].
  - intros (u & <- & Hs). by apply ssyn_sound.
Qed.

(** ** N = ∞: annotations without numbers *)

Fixpoint t_df (t : aexpr) : aexpr :=
  match t with
  | AVar x => AVar x
  | AUnit => AUnit
  | AChan o => AChan o
  | ALam t => ALam (t_df t)
  | AApp t1 t2 => AApp (t_df t1) (t_df t2)
  | APair t1 t2 => APair (t_df t1) (t_df t2)
  | ALetU t1 t2 => ALetU (t_df t1) (t_df t2)
  | ALetP t1 t2 => ALetP (t_df t1) (t_df t2)
  | AInj b t => AInj b (t_df t)
  | ACase t t1 t2 => ACase (t_df t) (t_df t1) (t_df t2)
  | ABox t => ABox (t_df t)
  | ANew Sp _ _ => ANew (sty_df Sp) tinf tinf
  | AAt p t => AAt p (t_df t)
  | AFresh C t => AFresh C (t_df t)
  | AOp k t => AOp k (t_df t)
  | AForce t => AForce (t_df t)
  | AInstP xs t => AInstP xs (t_df t)
  | AInstS ss t => AInstS (sty_df <$> ss) (t_df t)
  | AInstC t => AInstC (t_df t)
  | AGenP t => AGenP (t_df t)
  | AGenS t => AGenS (t_df t)
  | AGenC t => AGenC (t_df t)
  | AAsc T _ t => AAsc (ty_df T) None (t_df t)
  | APack xs t => APack xs (t_df t)
  | AConj t => AConj (t_df t)
  | AOpen b i U t => AOpen b i (ty_df U) (t_df t)
  | ARec T t => ARec (ty_df T) (t_df t)
  | AOpenC b i t => AOpenC b i (t_df t)
  end.

Lemma erase_t_df t : erase (t_df t) = erase t.
Proof. induction t; simpl; congruence. Qed.

Lemma by_sub_df t : by_sub (t_df t) = by_sub t.
Proof. by destruct t. Qed.

Lemma tpart_df e Θ : tpart e (tenv_df Θ) = (tenv_df (tpart e Θ).1, tenv_df (tpart e Θ).2).
Proof.
  unfold tpart, tenv_df. simpl. f_equal; apply map_eq; intros o;
    rewrite ?lookup_fmap, !map_lookup_filter, ?lookup_fmap;
    destruct (Θ !! o); simpl; try done; unfold guard; simpl;
    repeat case_decide; simpl; done.
Qed.

Lemma unlb_df T : unlb (ty_df T) = unlb T.
Proof. induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a| |]; simpl; done. Qed.

Lemma ty_df_newpair S m1 m2 : ty_df (newpair S m1 m2) = newpair (sty_df S) tinf tinf.
Proof. unfold newpair. simpl. by rewrite sty_df_dual. Qed.

Lemma lpart_at_df e n Δ :
  lpart_at e n (lenv_df Δ) = (lenv_df (lpart_at e n Δ).1, lenv_df (lpart_at e n Δ).2).
Proof.
  revert n. induction Δ as [|[T|] Δ IH]; intros n; [done| |].
  - rewrite lenv_df_cons. simpl. rewrite IH, unlb_df.
    destruct (unlb T), (occb n e); simpl; by rewrite ?lenv_df_cons.
  - rewrite lenv_df_cons. simpl. rewrite IH. simpl. by rewrite ?lenv_df_cons.
Qed.

Lemma lpart_df e Δ : lpart e (lenv_df Δ) = (lenv_df (lpart e Δ).1, lenv_df (lpart e Δ).2).
Proof. apply lpart_at_df. Qed.

Lemma tfv_df_mut : (∀ T, tfv (ty_df T) = tfv T) ∧ (∀ s, sfv (sty_df s) = sfv s).
Proof. apply ty_sty_mut_ind; intros; simpl; congruence. Qed.

Lemma lfv_df Δ : lfv (lenv_df Δ) = lfv Δ.
Proof.
  induction Δ as [|[T|] Δ IH]; [done| |]; rewrite lenv_df_cons; simpl; by rewrite ?(proj1 tfv_df_mut), IH.
Qed.

Lemma lenv_contr_df Δ : lenv_contr Δ → lenv_contr (lenv_df Δ).
Proof.
  intros H i T Hi. rewrite lenv_df_lookup in Hi.
  destruct (Δ !! i) as [[T0|]|] eqn:E; simplify_eq/=. rewrite tcontr_df. by apply (H i).
Qed.

Lemma tenv_contr_df Θ : tenv_contr Θ → tenv_contr (tenv_df Θ).
Proof.
  intros H o e He. unfold tenv_df in He. rewrite lookup_fmap in He.
  destruct (Θ !! o) as [e0|] eqn:E; simplify_eq/=. rewrite scontr_df. by apply (H o e0).
Qed.

Lemma tefv_df Θ : tefv (tenv_df Θ) = tefv Θ.
Proof.
  apply Nat.le_antisymm; apply tefv_le; intros o e' He'; unfold tenv_df in *.
  - rewrite lookup_fmap in He'. destruct (Θ !! o) as [e|] eqn:E; simplify_eq/=.
    exists e. split; [done|]. simpl. by rewrite (proj2 tfv_df_mut).
  - exists (tentry_df e'). rewrite lookup_fmap, He'. split; [done|]. simpl. by rewrite (proj2 tfv_df_mut).
Qed.

Lemma gen_base_df k T Θ Δ : gen_base k (ty_df T) (tenv_df Θ) (lenv_df Δ) = gen_base k T Θ Δ.
Proof. unfold gen_base. by rewrite (proj1 tfv_df_mut), lfv_df, tefv_df. Qed.

Lemma box_inst_df M k : sty_df <$> box_inst M k = box_inst M k.
Proof. unfold box_inst. rewrite <-list_fmap_compose. done. Qed.

Lemma fadd_mono a b a' b' : fle a a' → fle b b' → fle (fadd a b) (fadd a' b').
Proof. destruct a, b, a', b'; simpl; lia. Qed.

Lemma fmax_mono a b a' b' : fle a a' → fle b b' → fle (fmax a b) (fmax a' b').
Proof. destruct a, b, a', b'; simpl; lia. Qed.

Lemma fle_fadd_inf c a b : fle c (fadd a (fadd b None)).
Proof. destruct a, b, c; done. Qed.

Local Ltac hdf := rewrite ?tenv_heads_df, ?lenv_heads_df, ?lenv_bot_df, ?heads_df, ?hbot_df.

Lemma aopen_df b T0 m C T : aopen b T0 m C T → aopen b (ty_df T0) m C (ty_df T).
Proof. destruct 1; cbn [ty_df]; constructor. Qed.

Lemma fut1_df F Θ2 Δ2 : fut1 F (tenv_df Θ2) (lenv_df Δ2) = fut1 F Θ2 Δ2.
Proof. unfold fut1. by hdf. Qed.

(** A derivation at any bound gives one at N = ∞ with the annotations of
    N = ∞, at a cost no smaller. *)
Theorem syn_df W N :
  (∀ Θ Γ Δ F t T c, syn W N Θ Γ Δ F t T c →
     ∃ c', fle c c' ∧ syn W None (tenv_df Θ) Γ (lenv_df Δ) F (t_df t) (ty_df T) c') ∧
  (∀ Θ Γ Δ F t T c, chk W N Θ Γ Δ F t T c →
     ∃ c', fle c c' ∧ chk W None (tenv_df Θ) Γ (lenv_df Δ) F (t_df t) (ty_df T) c').
Proof.
  apply syn_chk_mut; intros; rewrite ?lenv_df_cons in *; rewrite ?tenv_df_empty, ?tenv_df_singleton; cbn [ty_df t_df];
    repeat match goal with
    | H : ∃ _, _ |- _ => destruct H as (? & ? & ?)
    | H : tpart (erase ?t) ?Θ = (?A, ?B) |- _ =>
        lazymatch A with
        | tenv_df _ => fail
        | _ => assert (tpart (erase (t_df t)) (tenv_df Θ) = (tenv_df A, tenv_df B))
                 by (by rewrite erase_t_df, tpart_df, H); clear H
        end
    | H : lpart (erase ?t) ?Δ = (?A, ?B) |- _ =>
        lazymatch A with
        | lenv_df _ => fail
        | _ => assert (lpart (erase (t_df t)) (lenv_df Δ) = (lenv_df A, lenv_df B))
                 by (by rewrite erase_t_df, lpart_df, H); clear H
        end
    | H : thage _ ?Θ ?Θ' |- _ =>
        let E := fresh in pose proof (thage_df_eq _ _ _ H) as E; rewrite ?E in *; clear H
    | H : lage _ ?Δ ?Δ' |- _ =>
        let E := fresh in pose proof (lage_df_eq _ _ _ H) as E; rewrite ?E in *; clear H
    end; rewrite ?lenv_df_cons in *; cbn [ty_df fmap option_fmap option_map] in *.
  - eexists. split; [apply fle_refl|]. by apply a_unit, lenv_unl_df.
  - eexists. split; [apply fle_refl|]. by apply a_var, lenv_only_df.
  - eexists. split; [apply fle_refl|]. apply a_chan; [by apply lenv_unl_df|done].
  - (* app *)
    eexists. split; [|eapply a_app; [eassumption|eassumption| |done|by apply plain_df|apply thage_df|apply lage_df| |apply fle_inf]].
    + apply fle_fadd_inf.
    + rewrite fut1_df. eassumption.
    + eassumption.
  - (* pair *)
    match goal with Ha : tage _ _ _ |- _ => rewrite (tage_df_eq _ _ _ Ha) end.
    eexists. split; [by apply fadd_mono|].
    eapply a_pair; [eassumption|eassumption| |apply thage_df|apply lage_df| |apply tage_df|by apply plain_df|by apply plain_df].
    + rewrite fut1_df. eassumption.
    + hdf. eassumption.
  - (* letu *)
    eexists. split; [by apply fadd_mono|].
    eapply a_letu; [eassumption|eassumption| |apply thage_df|apply lage_df|eassumption].
    rewrite fut1_df. eassumption.
  - (* letp *)
    eexists. split; [by apply fadd_mono|].
    eapply a_letp; [eassumption|eassumption| |apply thage_df|apply lage_df|eassumption].
    rewrite fut1_df. eassumption.
  - (* force *)
    eexists. split; [|eapply a_force; [eassumption|done]]. apply fle_fadd_inf.
  - (* instp *)
    rewrite <-ty_inst_df.
    eexists. split; [eassumption|eapply a_instp; [eassumption|done]].
  - (* insts *)
    rewrite ty_df_sinst_map.
    eexists. split; [eassumption|eapply a_insts; [eassumption|by rewrite length_fmap|by eapply sinsts_df]].
  - (* instc *)
    eexists. split; [eassumption|eapply a_instc; [eassumption|done]].
  - (* send *)
    match goal with Ha : tage _ ?Tp _ |- _ => rewrite <-(tage_df_eq _ _ _ Ha) in * end.
    eexists. split; [apply fadd_mono; [done|apply fle_refl]|].
    eapply a_send with (T := ty_df T) (S := sty_df S) (mS := tinf);
      [eassumption|by rewrite unfoldS_df, e|by apply pscoped_df| |done|apply tage_df|].
    + destruct b as [Hb Hh]. split; [by rewrite payload_at_df, hbot_df|by rewrite payload_at_df, heads_df].
    + rewrite payload_at_df. by apply tsub_df.
  - (* recv *)
    rewrite <-payload_at_df. eexists. split; [apply fadd_mono; [done|apply fle_refl]|].
    eapply a_recv with (T := ty_df T) (mS := tinf); [eassumption|by rewrite unfoldS_df, e|by apply pscoped_df|done].
  - eexists. split; [apply fadd_mono; [done|apply fle_refl]|].
    eapply a_close; [eassumption|by eapply close_ok_df|done].
  - destruct i; eexists; (split; [apply fadd_mono; [done|apply fle_refl]|]).
    + eapply (a_select W None true) with (S1 := sty_df S1) (S2 := sty_df S2) (mS := tinf);
        [eassumption|by rewrite unfoldS_df, e|done].
    + eapply (a_select W None false) with (S1 := sty_df S1) (S2 := sty_df S2) (mS := tinf);
        [eassumption|by rewrite unfoldS_df, e|done].
  - eexists. split; [apply fadd_mono; [done|apply fle_refl]|].
    eapply a_branch with (mS := tinf); [eassumption|by rewrite unfoldS_df, e|done].
  - (* link *)
    eexists. split; [done|]. eapply a_link; [|apply tlink_inf|apply tlink_inf].
    rewrite <-sty_df_dual. eassumption.
  - eexists. split; [done|]. eapply a_spawn. eassumption.
  - (* new *)
    eexists. split; [apply fle_refl|]. rewrite ty_df_newpair.
    apply a_new; [by apply lenv_unl_df|apply tpair_inf|apply tfin_none|apply tfin_none|by rewrite scontr_df].
  - (* at *)
    eexists. split; [eassumption|]. rewrite <-ty_inst_df. eapply a_at. eassumption.
  - (* fresh *)
    eexists. split; [eassumption|].
    eapply a_fresh; [by eapply acyc_new_ok, new_ok_acyc|eassumption].
  - (* asc *)
    eexists. split; [apply fle_inf|]. eapply a_asc; [eassumption|apply fle_inf].
  - (* open *)
    eexists. split; [eassumption|].
    match goal with Hl : _ !! _ = Some (Some _), Ha : aopen _ _ _ _ _ |- _ =>
      eapply a_open; [by rewrite lenv_df_lookup, Hl|exact (aopen_df _ _ _ _ _ Ha)|by rewrite unlimited_df|done|]
    end.
    rewrite <-tenv_df_pinst, <-lenv_df_pinst, <-ty_df_pinst.
    rewrite lenv_df_insert in *. eassumption.
  - (* rec *)
    eexists. split; [eassumption|].
    apply a_rec; [by apply lenv_unl_df|by rewrite tcontr_df|by rewrite erase_t_df|eassumption].
  - (* lam *)
    eexists. split; [apply fle_refl|].
    eapply c_lam; [hdf; done|apply thage_df|apply lage_df|by rewrite tcontr_df|by apply plain_df|eassumption|apply fle_inf].
  - (* inj *)
    eexists. split; [eassumption|].
    apply c_inj; [change (tcontr (ty_df (TSum T U))); by rewrite tcontr_df|by apply plain_df|by apply plain_df|].
    destruct i; eassumption.
  - (* case *)
    eexists. split; [apply fadd_mono; [done|by apply fmax_mono]|].
    eapply c_case; [eassumption|eassumption| |apply thage_df|apply lage_df|eassumption|eassumption].
    rewrite fut1_df. eassumption.
  - (* box *)
    eexists. split; [apply fle_refl|].
    eapply c_box; [by apply lenv_unl_df|by rewrite tcontr_df|eassumption|apply fle_inf].
  - (* genp *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst in Hc;
      eapply c_genp; [by rewrite erase_t_df|exact Hc] end.
  - (* gens *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite ty_df_sinst_map, box_inst_df in Hc;
      eapply c_gens; [by rewrite erase_t_df|by rewrite tcontr_df|by apply tenv_contr_df|by apply lenv_contr_df|];
      rewrite gen_base_df; exact Hc end.
  - (* genc *)
    eexists. split; [eassumption|].
    match goal with
    | E1 : tenv_df _ = tenv_df _, E2 : lenv_df _ = lenv_df _, Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst, E1, E2 in Hc;
      eapply c_genc; [by rewrite erase_t_df|hdf; done|apply thage_df|apply lage_df|exact Hc]
    end.
  - (* genp on a λ *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst in Hc;
      first [eapply c_genp_lam|eapply c_genp_box]; exact Hc end.
  - (* gens on a λ *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite ty_df_sinst_map, box_inst_df in Hc;
      first [eapply c_gens_lam|eapply c_gens_box];
        [by rewrite tcontr_df|by apply tenv_contr_df|by apply lenv_contr_df|];
      rewrite gen_base_df; exact Hc end.
  - (* genc on a λ *)
    eexists. split; [eassumption|].
    match goal with
    | E1 : tenv_df _ = tenv_df _, E2 : lenv_df _ = lenv_df _, Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst, E1, E2 in Hc;
      first [eapply c_genc_lam|eapply c_genc_box]; [hdf; done|apply thage_df|apply lage_df|exact Hc]
    end.
  - (* genp on a box *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst in Hc;
      first [eapply c_genp_lam|eapply c_genp_box]; exact Hc end.
  - (* gens on a box *)
    eexists. split; [eassumption|].
    match goal with Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite ty_df_sinst_map, box_inst_df in Hc;
      first [eapply c_gens_lam|eapply c_gens_box];
        [by rewrite tcontr_df|by apply tenv_contr_df|by apply lenv_contr_df|];
      rewrite gen_base_df; exact Hc end.
  - (* genc on a box *)
    eexists. split; [eassumption|].
    match goal with
    | E1 : tenv_df _ = tenv_df _, E2 : lenv_df _ = lenv_df _, Hc : chk _ _ _ _ _ _ (t_df _) _ _ |- _ =>
      rewrite tenv_df_pinst, lenv_df_pinst, E1, E2 in Hc;
      first [eapply c_genc_lam|eapply c_genc_box]; [hdf; done|apply thage_df|apply lage_df|exact Hc]
    end.
  - (* pack *)
    eexists. split; [eassumption|]. eapply c_pack; [done|by apply plain_df|]. rewrite ty_inst_df. eassumption.
  - (* conj *)
    eexists. split; [eassumption|]. apply c_conj; [done|hdf; done|by apply plain_df|eassumption].
  - eexists. split; [by apply fadd_mono|].
    eapply c_letu; [eassumption|eassumption| |apply thage_df|apply lage_df|eassumption].
    rewrite fut1_df. eassumption.
  - eexists. split; [by apply fadd_mono|].
    eapply c_letp; [eassumption|eassumption| |apply thage_df|apply lage_df|eassumption].
    rewrite fut1_df. eassumption.
  - (* pair, checked *)
    match goal with Ha : tage _ _ _ |- _ => rewrite (tage_df_eq _ _ _ Ha) end.
    eexists. split; [by apply fadd_mono|].
    eapply c_pair; [eassumption|eassumption| |apply thage_df|apply lage_df| |apply tage_df|by apply plain_df|by apply plain_df].
    + rewrite fut1_df. eassumption.
    + hdf. eassumption.
  - (* open, checked *)
    eexists. split; [eassumption|].
    match goal with Hl : _ !! _ = Some (Some _), Ha : aopen _ _ _ _ _ |- _ =>
      eapply c_open; [by rewrite lenv_df_lookup, Hl|exact (aopen_df _ _ _ _ _ Ha)|by rewrite unlimited_df|done|]
    end.
    rewrite <-tenv_df_pinst, <-lenv_df_pinst, <-ty_df_pinst.
    rewrite lenv_df_insert in *. eassumption.
  - (* sub *)
    eexists. split; [eassumption|]. eapply c_sub; [by rewrite by_sub_df|eassumption|by apply tsub_df|].
    rewrite !tcontr_df. done.
Qed.

(** The annotations of N = ∞: no ticket, every number ∞. *)
Fixpoint df_annot (u : sexpr) : Prop :=
  match u with
  | IVar _ | IUnit | IChan _ => True
  | INew _ Sp tk | INewF _ _ Sp tk | INewB Sp tk => sty_df Sp = Sp ∧ tk = None
  | IAt _ u | IFresh _ u => df_annot u
  | ILam u | IInj _ u | IBox u | IOp _ u | IPack _ u | IConj u | IOpen _ _ _ u | IOpenC _ _ u => df_annot u
  | IForce u | IGenP u | IGenS u | IGenC u | IInstP _ u | IInstC u => df_annot u
  | IInstS ann u => match ann with Some ss => sty_df <$> ss = ss | None => True end ∧ df_annot u
  | IAsc T c u => ty_df T = T ∧ c = None ∧ df_annot u
  | IRec T u => ty_df T = T ∧ df_annot u
  | IApp u1 u2 | IPair u1 u2 | ILetU u1 u2 | ILetP u1 u2 => df_annot u1 ∧ df_annot u2
  | ICase u u1 u2 => df_annot u ∧ df_annot u1 ∧ df_annot u2
  end.

Lemma sty_df_list_idem (ss : list sty) : sty_df <$> (sty_df <$> ss) = sty_df <$> ss.
Proof. induction ss as [|s ss IH]; [done|]. cbn [fmap list_fmap]. by rewrite sty_df_idem, IH. Qed.

Lemma df_annot_strip_at p t u :
  df_annot u → (∀ Sp m1 m2, t = ANew Sp m1 m2 → sty_df Sp = Sp ∧ m1 = tinf ∧ m2 = tinf) →
  df_annot (strip_at None p t u).
Proof.
  intros Hu Hn. unfold strip_at. destruct p as [[a|a|q b κ] [|] [|n]], t; simpl; try done.
  destruct (Hn _ _ _ eq_refl) as (-> & -> & ->). split; [done|apply strip_tk_inf].
Qed.

Lemma df_annot_strip_fresh C t u :
  df_annot u → (∀ Sp m1 m2, t = ANew Sp m1 m2 → sty_df Sp = Sp ∧ m1 = tinf ∧ m2 = tinf) →
  df_annot (strip_fresh None C t u).
Proof.
  intros Hu Hn. unfold strip_fresh. destruct t; simpl; try done.
  destruct (Hn _ _ _ eq_refl) as (-> & -> & ->). split; [done|apply strip_tk_inf].
Qed.

Lemma t_df_new t Sp m1 m2 : t_df t = ANew Sp m1 m2 → sty_df Sp = Sp ∧ m1 = tinf ∧ m2 = tinf.
Proof. destruct t; intros E; simplify_eq/=. split_and!; [apply sty_df_idem|done|done]. Qed.

Lemma df_annot_strip t : df_annot (strip None (t_df t)).
Proof.
  induction t as [| | |t IH|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|t1 IH1 t2 IH2|b t IH
                 |t IH t1 IH1 t2 IH2|t IH|Sp m1 m2|p t IH|C t IH|k t IH|t IH|xs t IH|ss t IH
                 |t IH|t IH|t IH|t IH|T c t IH
                 |xs t IH|t IH|b i U t IH|T t IH|b i t IH]; simpl; split_and?; try done; try apply sty_df_idem;
    try apply ty_df_idem; try apply strip_tk_inf.
  - apply df_annot_strip_at; [exact IH|apply t_df_new].
  - apply df_annot_strip_fresh; [exact IH|apply t_df_new].
  - destruct ss; cbn [fmap list_fmap]; try done; try (f_equal; [apply sty_df_idem|apply sty_df_list_idem]).
Qed.

(** The deadlock-free instance over surface terms whose annotations carry
    no number. *)
Theorem styped_iff_df W Θ Γ Δ F e T :
  tenv_contr Θ → lenv_contr Δ →
  dftyped W Θ Γ Δ F e T ↔
  ∃ u, serase u = e ∧ df_annot u ∧ ssyn W None (tenv_df Θ) Γ (lenv_df Δ) F u (ty_df T) None.
Proof.
  intros HΘ HΔ. split.
  - intros H. apply (algo_iff_df W Θ Γ Δ F e T HΘ HΔ) in H as (t & <- & Ht).
    destruct (proj1 (syn_df W None) _ _ _ _ _ _ _ Ht) as (c' & Hc & Ht').
    destruct c'; [done|]. rewrite tenv_df_idem, lenv_df_idem, ty_df_idem in Ht'.
    exists (strip None (t_df t)). split_and!.
    + by rewrite serase_strip, erase_t_df.
    + apply df_annot_strip.
    + by apply ssyn_strip.
  - intros (u & <- & _ & t & Hu & Ht). apply (algo_iff_df W Θ Γ Δ F _ T HΘ HΔ).
    exists t. split; [by eapply elabs_erase|done].
Qed.
