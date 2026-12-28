(** * The generic relation R^κ (stage S3, proposal §2.8)

    One step-indexed relation, parametric in a cost table κ, gives the
    deadlock-freedom relation (κ_DF) and the live relation (κ_L).

      v ∈ V[κ]^W _ α⟦Θ ⊢ T⟧       [Vrel κ α W Θ T v]
      e ∈ E[κ]^W _ α⟦Θ ⊢ T⟧^F     [Erel κ α W Θ T F e]
      p ∈ P[κ]^W _ α⟦Σ ⊢ T⟧       [Prel κ α W Σ T p]

    The step index α is an ordinal ([Ix], relation/Ord.v). A step of
    cost c taken at level α carries its obligation at every level β
    with β + c ≤ α. At a successor that is the level α − c, at a limit
    every level below it. A step of cost 0 is read inductively inside
    the level: E and P are least fixpoints over those steps ([Eind],
    [Pind]). κ_DF has no step of cost 0. In κ_L the steps of cost 0
    are the τ steps β, new, spawn and link. The arrow reads its body at every level β with
    β + κ(β) ≤ α. For κ_L that includes α itself, so V at level α is
    defined together with E at every level β ≤ α, by fuel on the size
    of the type ([Vbody]). The step index itself is one fixpoint by
    well-founded recursion on the ordinals ([osfix], relation/Ord.v).

    Every unfolding of E and of P holds in every world W1 ⊒ W (decision
    Q9), so E and P are monotone in the world by definition. A world is
    ranked (types/Worlds.v), so its order is well-founded and needs no
    strictness premise. O-New lets the creation pick the point of the new
    channel and a grown world, which ranks the bases it needs.

    The relation reads no syntax of a term but the labels of its steps,
    and from a label only the value a send or a spawn moves. No clause
    reads the ends of that value. O-Spawn and O-Send choose the split of
    the environment, and Q-Send chooses the ends Θe of restricted
    channels it gives away and continues at [sscope (p.1, p'.2) Θe]. Its
    environments map an end to a session type at a
    point ([senv]) and carry no credit. The relation reads no annotation
    of a type. A session type is compared after erasing its annotations
    ([seqv]), and costs, credits and tickets are never read.
    The session types of the environments keep their annotations, so the
    fuel layer of stage S6 reads each end's cost protocol from the
    environment of the live relation at the same index. *)

From GV Require Export relation.Ord relation.Counters relation.CostTable relation.Readiness.

Local Set Warnings "-register-all".

(** ** Sizes of types

    The size counts the constructors outside session types. A box counts
    three, so that V of a box can read V of its thunk type ∗ ⊸ U. *)
Fixpoint tsize (T : ty) : nat :=
  match T with
  | TUnit | TSess _ _ _ _ => 1
  | TLolli _ _ _ T1 U _ | TProd T1 U | TSum T1 U => S (tsize T1 + tsize U)
  | TBox _ _ U => 3 + tsize U
  | TExP _ T1 | TAllP _ T1 | TAllS _ T1 | TImp _ _ T1 _ | TAnd _ _ T1 => S (tsize T1)
  end.

Lemma tsize_pos T : 1 ≤ tsize T.
Proof. destruct T; simpl; lia. Qed.

Lemma tsize_pinst σ T : tsize (pinst_ty σ T) = tsize T.
Proof. induction T in σ |- *; simpl; auto. Qed.

Lemma tsize_sinst σ T : tsize (sinst_ty σ T) = tsize T.
Proof. induction T in σ |- *; simpl; auto. Qed.

(** The type of a thunk ∗ ⊸^u U, with the annotations of N = ∞, which
    the relation does not read. *)
Definition tthunk (ub : option point) (U : ty) : ty :=
  TLolli (ubound_of ub) LNone None TUnit U None.

Lemma tsize_tthunk ub U : tsize (tthunk ub U) = 2 + tsize U.
Proof. simpl. lia. Qed.

(** The thunk a box !e stands for. Applied to ∗ it unrolls once. *)
Definition thunk (e : expr) : expr := Lam (rename S (subst1 (EBox e) e)).

Lemma thunk_app w e : subst1 w (rename S (subst1 (EBox e) e)) = subst1 (EBox e) e.
Proof.
  unfold subst1 at 1. rewrite subst_rename. rewrite <-(subst_ids (subst1 _ e)) at 2.
  by apply subst_ext.
Qed.

(** ** Environments *)

(** Session types up to annotations. *)
Definition seqv (S S' : sty) : Prop := sequiv (sty_df S) (sty_df S').

(** S' is the dual of S, up to annotations. *)
Definition sdual (S S' : sty) : Prop := seqv S' (dual S).

(** ≈ up to annotations, and duality up to annotations, keep an end at
    Skip at Skip. *)
Lemma idle_seqv S S' : seqv S S' → idle S ↔ idle S'.
Proof.
  unfold seqv. intros H. apply idle_sequiv in H.
  rewrite !idle_hd, !hd_df in H. rewrite !idle_hd.
  destruct (hd S), (hd S'); simpl in H |- *; naive_solver.
Qed.

Lemma idle_sdual S S' : sdual S S' → idle S ↔ idle S'.
Proof.
  unfold sdual, seqv. intros H. apply idle_sequiv in H.
  rewrite !idle_hd, !hd_df, hd_dual in H. rewrite !idle_hd.
  destruct (hd S), (hd S'); simpl in H |- *; naive_solver.
Qed.

(** The two ends a link joins: dual up to annotations, and not at Skip.
    Two ends at Skip are discarded, not linked. A link of two free ends
    is an offer, and the end a discard leaves behind is free, so a link of
    two such ends would wait for the environment. *)
Definition ldual (S S' : sty) : Prop := sdual S S' ∧ ¬ idle S.

Lemma ldual_sdual S S' : ldual S S' → sdual S S'.
Proof. by intros [? _]. Qed.

(** The continuation of branch i. *)
Definition bsel (i : bool) (S1 S2 : sty) : sty := if i then S2 else S1.

(** The two ends of a new channel c at x and x‾. *)
Definition new_env (c : chan) (S : sty) (x : point) (Θ : senv) : senv :=
  <[EPos c := (S, x)]> (<[ENeg c := (dual S, x‾)]> Θ).

(** A discard event. *)
Definition ev_dis (ev : event) : Prop :=
  match ev with EvSolo _ (LDiscard _) _ => True | _ => False end.

Global Instance ev_dis_dec ev : Decision (ev_dis ev).
Proof. destruct ev as [? [| | | | |] ?| |]; simpl; apply _. Defined.

(** The interface after a discard of o over the restricted channels C.
    An interface end o leaves it. When the channel of o is restricted,
    it is released, and its other end o‾, if some thread holds it, joins
    the interface at Skip: no partner waits on it, and its holder can
    only discard it. *)
Definition dis_env {Y : Type} (C : gset chan) (o : cend) (idl : Y → Prop) (Σ Σ' : gmap cend Y) : Prop :=
  ∃ Σo : gmap cend Y, dom Σo ⊆ {[edual o]} ∧ (ech o ∉ C → Σo = ∅) ∧
    (∀ o' y, Σo !! o' = Some y → idl y) ∧ Σ' = Σo ∪ delete o Σ.

Definition cfresh (c : chan) (Θ : senv) : Prop := (EPos c ∉ dom Θ) ∧ (ENeg c ∉ dom Θ).


(** The environment of the relation for a typing environment. The
    credits go. *)
Definition tenv_erase (Θ : tenv) : senv := (λ e, (te_sty e, te_pt e)) <$> Θ.

(** ** Renamings and fusions of held ends (decision Q16, refined)

    A map h of ends renames an environment ([kren h Θ], the paper's
    kmap h Θ, for an h injective on the ends of Θ) and a process
    ([pmap h p], its restricted channels through [gch h]). A fusion
    renames by h and restricts the channels D, whose two ends h makes
    a dual pair of the interface ([pfuse h D p], [sdrop D Σ]). [fuse_ok]
    asks h to commute with duality, to be injective on the held ends
    (the ends of Σ and both ends of every restricted channel) and to
    create dual pairs only on D. D = ∅ is a renaming ([pren_ok]),
    h = id internalizes pairs of Σ. These notions are no part of P. The
    closure of P under them is the theorem [Prel_gfuse]
    (compat/Fusion.v). *)

(** The channel of the image of c⁺. *)
Definition gch (g : cend → cend) (c : chan) : chan := ech (g (EPos c)).

(** g commutes with duality. *)
Definition dcomm (g : cend → cend) : Prop := ∀ o, g (edual o) = edual (g o).

Definition kren (h : cend → cend) (Θ : senv) : senv :=
  list_to_map ((λ p : cend * (sty * point), (h p.1, p.2)) <$> map_to_list Θ).

Definition pmap (h : cend → cend) (p : proc) : proc := (set_map (gch h) p.1, emapE h p.2).

(** The held ends of a process with interface Σ. *)
Definition pheld (Σ : senv) (p : proc) (o : cend) : Prop := o ∈ dom Σ ∨ ech o ∈ p.1.

(** A renaming: injective on the held ends, and no two held ends
    become dual unless they are. *)
Definition pren_ok (h : cend → cend) (Σ : senv) (p : proc) : Prop :=
  dcomm h ∧ (∀ o1 o2, pheld Σ p o1 → pheld Σ p o2 → h o1 = h o2 → o1 = o2) ∧
  (∀ o1 o2, pheld Σ p o1 → pheld Σ p o2 → h o2 = edual (h o1) → o2 = edual o1).

(** The interface without the ends of the channels D. *)
Definition sdrop (D : gset chan) (Σ : senv) : senv :=
  filter (λ oe : cend * (sty * point), ech oe.1 ∉ D) Σ.

Definition pfuse (h : cend → cend) (D : gset chan) (p : proc) : proc :=
  (set_map (gch h) p.1 ∪ D, emapE h p.2).

(** The two ends of every channel of D are a dual pair at dual points. *)
Definition dpairs (D : gset chan) (Σ : senv) : Prop :=
  ∀ o, ech o ∈ D → ∃ S x S', Σ !! o = Some (S, x) ∧ Σ !! edual o = Some (S', x‾) ∧ sdual S S'.

Definition fuse_ok (h : cend → cend) (D : gset chan) (Σ : senv) (p : proc) : Prop :=
  dcomm h ∧ (∀ o1 o2, pheld Σ p o1 → pheld Σ p o2 → h o1 = h o2 → o1 = o2) ∧
  (∀ o1 o2, pheld Σ p o1 → pheld Σ p o2 → h o2 = edual (h o1) → o2 = edual o1 ∨ ech (h o1) ∈ D) ∧
  D ## set_map (gch h) p.1 ∧ dpairs D (kren h Σ).

Lemma kren_empty (h : cend → cend) : kren h ∅ = (∅ : senv).
Proof. unfold kren. by rewrite map_to_list_empty. Qed.

Lemma kren_id_map (Θ : senv) : kren id Θ = Θ.
Proof.
  unfold kren. rewrite <-(list_to_map_to_list Θ) at 2. f_equal.
  etrans; [|apply list_fmap_id]. apply list_fmap_ext. by intros i [o v] _.
Qed.

Lemma emapE_id_map (E : gmultiset expr) : emapE id E = E.
Proof.
  induction E as [|e E IH] using gmultiset_ind; [apply gmultiset_map_empty|].
  by rewrite emapE_disj_union, emapE_singleton, IH, emap_id.
Qed.

Lemma pmap_id (p : proc) : pmap id p = p.
Proof.
  destruct p as [C E]. unfold pmap. simpl. rewrite emapE_id_map. f_equal.
  apply set_eq. intros c. rewrite elem_of_map. unfold gch. simpl. split; [by intros (? & -> & ?)|eauto].
Qed.

Lemma sdrop_empty (Σ : senv) : sdrop ∅ Σ = Σ.
Proof. unfold sdrop. apply map_filter_id. intros i x _. simpl. set_solver. Qed.

Lemma pfuse_empty (h : cend → cend) (p : proc) : pfuse h ∅ p = pmap h p.
Proof. unfold pfuse, pmap. by rewrite (right_id_L ∅ (∪)). Qed.

Lemma fuse_ok_id (Σ : senv) (p : proc) : fuse_ok id ∅ Σ p.
Proof.
  split_and!; [done|by intros ? ? _ _|by intros ? ? _ _ ?; left|apply disjoint_empty_l|].
  intros o Ho. set_solver.
Qed.

Lemma dpairs_empty D : dpairs D ∅ → D = ∅.
Proof.
  intros H. apply set_eq. intros c. split; [|set_solver]. intros Hc.
  destruct (H (EPos c) Hc) as (S & x & S' & Hl & _). by rewrite lookup_empty in Hl.
Qed.

Lemma fuse_ok_empty h D p : fuse_ok h D ∅ p → D = ∅.
Proof. intros (_ & _ & _ & _ & H). apply dpairs_empty. by rewrite kren_empty in H. Qed.

Lemma pren_fuse_ok h Σ p : pren_ok h Σ p → fuse_ok h ∅ Σ p.
Proof.
  intros (Hd & Hi & Hp). split_and!; [done|done| |apply disjoint_empty_l|intros o Ho; set_solver].
  intros o1 o2 H1 H2 H. left. by apply Hp.
Qed.

(** ** Messages at the process level

    Q-Send. Θe holds the ends of restricted channels that leave with the
    message, and Σe the dual ends of those of them whose dual end stays.
    Those dual ends join the interface, at the dual type and point. The
    offer extrudes every restricted channel the message mentions
    (P-Act-Session). The continuation reads the threads after the step
    under the restricted channels before it minus those of Θe, the mirror
    of the channels K that Q-Recv hides. *)
Definition sscope {A} (q : gset chan * A) (Θe : senv) : gset chan * A :=
  (q.1 ∖ set_map ech (dom Θe), q.2).

Definition ifc_send (Σ Σe Θe : senv) : Prop :=
  (∀ o, o ∈ dom Θe → (o ∉ dom Σ) ∧ (edual o ∉ dom Σ)) ∧
  (∀ o, o ∈ dom Σe ↔ edual o ∈ dom Θe ∧ (o ∉ dom Θe)) ∧
  (∀ o S y, Θe !! o = Some (S, y) →
     ∃ S', (Σe ∪ Θe) !! edual o = Some (S', y‾) ∧ sdual S S').

(** Q-Recv. The ends Θ2 a message brings are new to the receiver, and
    those whose dual end the receiver holds or receives with them are
    dual to it. The receiver then holds both ends of the channels
    [ifc_closed], which become restricted, and their ends leave the
    interface. [ifc_recv Σ Θ2 K] is the condition of Q-Recv. K is the
    set of closed channels and the arrivals match the interface. *)
Definition ifc_matches (Σ Θ2 : senv) : Prop :=
  (∀ o, o ∈ dom Θ2 → o ∉ dom Σ) ∧
  (∀ o S y S' y', Θ2 !! o = Some (S, y) → (Σ ∪ Θ2) !! edual o = Some (S', y') →
     y' = y‾ ∧ sdual S S').

Definition ifc_closed (Σ Θ2 : senv) : gset chan :=
  set_map ech (filter (λ o, edual o ∈ dom Σ ∨ edual o ∈ dom Θ2) (dom Θ2)).

Definition ifc_recv (Σ Θ2 : senv) (K : gset chan) : Prop :=
  K = ifc_closed Σ Θ2 ∧ ifc_matches Σ Θ2.

Definition recv_env (Σ Θ2 : senv) : senv :=
  filter (λ oe : cend * (sty * point), edual oe.1 ∉ dom Θ2) Σ ∪
  filter (λ oe : cend * (sty * point), (edual oe.1 ∉ dom Σ) ∧ (edual oe.1 ∉ dom Θ2)) Θ2.

(** ** Readers

    The bodies below are stated over readers: [Vl j], [El j], [Pl j] the
    relations at a level j < n, [VN] the value relation at level n
    itself, and [X] the least fixpoint being defined. Levels are
    ordinals, n j : Ix. *)

(** The relation after a step of cost c at level n is X at cost 0 and
    the relation at every level j with j + c ≤ n otherwise. They are
    stated as two implications, so that X occurs strictly positively.
    A value is read below n at every such level and at level 0, the
    truncated level n − c of finite step indices, so that its ends are
    known at every positive level n. *)
Definition at_cost_V (n : Ix) (c : nat) (Vl : Ix → vrel) (VN : vrel)
    (W : world) (Θ : senv) (T : ty) (v : expr) : Prop :=
  (c = 0 → VN W Θ T v) ∧
  (c ≠ 0 → ∀ j, olt j n → ole (oadd j c) n ∨ j = ozero → Vl j W Θ T v).

Definition at_cost_E (n : Ix) (c : nat) (El : Ix → erel) (X : erel)
    (W : world) (Θ : senv) (T : ty) (F : gset point) (e : expr) : Prop :=
  (c = 0 → X W Θ T F e) ∧ (c ≠ 0 → ∀ j, ole (oadd j c) n → El j W Θ T F e).

Definition at_cost_P (n : Ix) (c : nat) (Pl : Ix → prel) (X : prel)
    (W : world) (Σ : senv) (T : ty) (p : proc) : Prop :=
  (c = 0 → X W Σ T p) ∧ (c ≠ 0 → ∀ j, ole (oadd j c) n → Pl j W Σ T p).

Section bodies.
  Context (κ : ctable).

  (** The arrow T1 ⊸^ub_lb U at level n. Its body is read at every level
      j with j + κ(β) ≤ n, below n through [Vl] and [El], and, when β
      is free, at every j ≤ n through [VNa j] and [ENb j], which
      unfold the relation at j from the readers below n. The
      environment is any split the caller chooses, and the relation reads no
      end of the body. *)
  Definition Varr (n : Ix) (Vl : Ix → vrel) (El : Ix → erel)
      (VNa : Ix → world → senv → expr → Prop) (ENb : Ix → world → senv → gset point → expr → Prop)
      (T1 U : ty) (ub : ubound) (lb : lbound) (W : world) (Θ : senv) (v : expr) : Prop :=
    ∃ e, v = Lam e ∧ lbx_le W lb (senv_heads Θ) ∧
      ∀ W' j Θ' w F, W ⊑ W' → ole (oadd j (c_beta κ)) n → Θ ##ₘ Θ' → ub_ltu W' ub F →
        (olt j n → Vl j W' Θ' T1 w → El j W' (Θ ∪ Θ') U F (subst1 w e)) ∧
        (c_beta κ = 0 → VNa j W' Θ' w → ENb j W' (Θ ∪ Θ') F (subst1 w e)).

  (** ** The obligations of the steps of a term (§2.8)

      One per label, at level n, for the step e --α--> e' in Θ with
      future F. A session step on o at x asks the order condition
      [below_end]: x lies below the dual point of every other live end
      of Θ and below F. A link step and the τ steps ask none. *)
  Section obligations.
    Context (n : Ix) (Vl : Ix → vrel) (El : Ix → erel) (VN : vrel) (X : erel)
      (W : world) (Θ : senv) (T : ty) (F : gset point).

    Definition o_beta (e' : expr) : Prop :=
      at_cost_E n (c_beta κ) El X W Θ T F e'.

    Definition o_force (e' : expr) : Prop :=
      at_cost_E n (c_force κ) El X W Θ T F e'.

    Definition o_new (c : chan) (e' : expr) : Prop :=
      cfresh c Θ → ∃ S π W', W ⊑ W' ∧
        at_cost_E n (c_new κ) El X W' (new_env c S π Θ) T F e'.

    Definition o_spawn (v e' : expr) : Prop :=
      ∃ ΘM Θr, ΘM ##ₘ Θr ∧ Θ = ΘM ∪ Θr ∧
        Varr n Vl El (λ _ _ Θ' w, Θ' = ∅ ∧ w = EUnit) (λ _ W' Θ' F' e0, X W' Θ' TUnit F' e0)
          TUnit TUnit UTop LBot W ΘM v ∧
        at_cost_E n (c_spawn κ) El X W Θr T F e'.

    Definition o_send (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x m U S ΘM Θr, Θ !! o = Some (S0, x) ∧ below_end W Θ o x F ∧
        unfoldS S0 = SSeq (SSnd m U) S ∧
        ΘM ##ₘ Θr ∧ delete o Θ = ΘM ∪ Θr ∧
        at_cost_V n (c_give κ) Vl VN W ΘM (payload_at m U x) w ∧
        at_cost_E n (c_give κ) El X W (<[o := (S, x⁺)]> Θr) T F e'.

    Definition o_recv (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x m U S, Θ !! o = Some (S0, x) ∧ below_end W Θ o x F ∧
        unfoldS S0 = SSeq (SRcv m U) S ∧
        ∀ j Θin, ole (oadd j (c_take κ)) n → Θ ##ₘ Θin →
          Vl j W Θin (payload_at m U x) w →
          El j W (<[o := (S, x⁺)]> Θ ∪ Θin) T F e'.

    Definition o_close (o : cend) (e' : expr) : Prop :=
      ∃ S0 x, Θ !! o = Some (S0, x) ∧ below_end W Θ o x F ∧ unfoldS S0 = SEnd ∧
        at_cost_E n (c_give κ) El X W (delete o Θ) T F e'.

    Definition o_select (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x S1 S2, Θ !! o = Some (S0, x) ∧ below_end W Θ o x F ∧ unfoldS S0 = SPlus S1 S2 ∧
        at_cost_E n (c_give κ) El X W (<[o := (bsel i S1 S2, sel_pt x i)]> Θ) T F e'.

    Definition o_branch (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x S1 S2, Θ !! o = Some (S0, x) ∧ below_end W Θ o x F ∧ unfoldS S0 = SWith S1 S2 ∧
        at_cost_E n (c_take κ) El X W (<[o := (bsel i S1 S2, bra_pt x i)]> Θ) T F e'.

    Definition o_link (os : gset cend) (e' : expr) : Prop :=
      ∃ o1 o2 S1 S2 x, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
        Θ !! o1 = Some (S1, x) ∧ Θ !! o2 = Some (S2, x‾) ∧ ldual S1 S2 ∧
        at_cost_E n (c_link κ) El X W (delete o1 (delete o2 Θ)) T F e'.

    (** A discard asks its end at Skip and nothing of the order. *)
    Definition o_discard (o : cend) (e' : expr) : Prop :=
      ∃ S0 x, Θ !! o = Some (S0, x) ∧ idle S0 ∧
        at_cost_E n (c_link κ) El X W (delete o Θ) T F e'.

    (** All of them, read off the label. *)
    Definition Eobl (α : tlabel) (e' : expr) : Prop :=
      match α with
      | LBeta => o_beta e'
      | LForce => o_force e'
      | LNew c => o_new c e'
      | LSpawn v => o_spawn v e'
      | LSess (SSend o w) => o_send o w e'
      | LSess (SRecv o w) => o_recv o w e'
      | LSess (SClose o) => o_close o e'
      | LSess (SSel o i) => o_select o i e'
      | LSess (SBra o i) => o_branch o i e'
      | LSess (SLink os) => o_link os e'
      | LDiscard o => o_discard o e'
      end.

    (** The step clause, one conjunct per label, so that X occurs
        strictly positively. *)
    Definition Esteps (e : expr) : Prop :=
      (∀ e', tstep e LBeta e' → o_beta e') ∧                          (* O-Beta *)
      (∀ e', tstep e LForce e' → o_force e') ∧                        (* O-Force *)
      (∀ c e', tstep e (LNew c) e' → o_new c e') ∧                    (* O-New *)
      (∀ v e', tstep e (LSpawn v) e' → o_spawn v e') ∧              (* O-Spawn *)
      (∀ o w e', tstep e (LSess (SSend o w)) e' → o_send o w e') ∧  (* O-Send *)
      (∀ o w e', tstep e (LSess (SRecv o w)) e' → o_recv o w e') ∧    (* O-Recv *)
      (∀ o e', tstep e (LSess (SClose o)) e' → o_close o e') ∧        (* O-Close *)
      (∀ o i e', tstep e (LSess (SSel o i)) e' → o_select o i e') ∧   (* O-Select *)
      (∀ o i e', tstep e (LSess (SBra o i)) e' → o_branch o i e') ∧   (* O-Branch *)
      (∀ os e', tstep e (LSess (SLink os)) e' → o_link os e') ∧      (* O-Link *)
      (∀ o e', tstep e (LDiscard o) e' → o_discard o e').             (* O-Discard *)

    Lemma Esteps_iff e : Esteps e ↔ ∀ α e', tstep e α e' → Eobl α e'.
    Proof.
      split.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11) α e' Hst.
        destruct α as [| |c|v|[o w|o w|o|o i|o i|os]|o]; simpl; eauto.
      - intros H. split_and!; intros; match goal with Hs : tstep _ ?α ?e' |- _ => exact (H α e' Hs) end.
    Qed.

    (** The obligations without the order condition, the form of E with
        a separate readiness clause. E is equivalent to it
        ([Ebody_intro], [Ebody_elim]). *)
    Definition o_send_r (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x m U S ΘM Θr, Θ !! o = Some (S0, x) ∧ unfoldS S0 = SSeq (SSnd m U) S ∧
        ΘM ##ₘ Θr ∧ delete o Θ = ΘM ∪ Θr ∧
        at_cost_V n (c_give κ) Vl VN W ΘM (payload_at m U x) w ∧
        at_cost_E n (c_give κ) El X W (<[o := (S, x⁺)]> Θr) T F e'.

    Definition o_recv_r (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x m U S, Θ !! o = Some (S0, x) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
        ∀ j Θin, ole (oadd j (c_take κ)) n → Θ ##ₘ Θin →
          Vl j W Θin (payload_at m U x) w →
          El j W (<[o := (S, x⁺)]> Θ ∪ Θin) T F e'.

    Definition o_close_r (o : cend) (e' : expr) : Prop :=
      ∃ S0 x, Θ !! o = Some (S0, x) ∧ unfoldS S0 = SEnd ∧
        at_cost_E n (c_give κ) El X W (delete o Θ) T F e'.

    Definition o_select_r (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x S1 S2, Θ !! o = Some (S0, x) ∧ unfoldS S0 = SPlus S1 S2 ∧
        at_cost_E n (c_give κ) El X W (<[o := (bsel i S1 S2, sel_pt x i)]> Θ) T F e'.

    Definition o_branch_r (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x S1 S2, Θ !! o = Some (S0, x) ∧ unfoldS S0 = SWith S1 S2 ∧
        at_cost_E n (c_take κ) El X W (<[o := (bsel i S1 S2, bra_pt x i)]> Θ) T F e'.

    Definition Eobl_r (α : tlabel) (e' : expr) : Prop :=
      match α with
      | LBeta => o_beta e'
      | LForce => o_force e'
      | LNew c => o_new c e'
      | LSpawn v => o_spawn v e'
      | LSess (SSend o w) => o_send_r o w e'
      | LSess (SRecv o w) => o_recv_r o w e'
      | LSess (SClose o) => o_close_r o e'
      | LSess (SSel o i) => o_select_r o i e'
      | LSess (SBra o i) => o_branch_r o i e'
      | LSess (SLink os) => o_link os e'
      | LDiscard o => o_discard o e'
      end.

    Definition Esteps_r (e : expr) : Prop :=
      (∀ e', tstep e LBeta e' → o_beta e') ∧
      (∀ e', tstep e LForce e' → o_force e') ∧
      (∀ c e', tstep e (LNew c) e' → o_new c e') ∧
      (∀ v e', tstep e (LSpawn v) e' → o_spawn v e') ∧
      (∀ o w e', tstep e (LSess (SSend o w)) e' → o_send_r o w e') ∧
      (∀ o w e', tstep e (LSess (SRecv o w)) e' → o_recv_r o w e') ∧
      (∀ o e', tstep e (LSess (SClose o)) e' → o_close_r o e') ∧
      (∀ o i e', tstep e (LSess (SSel o i)) e' → o_select_r o i e') ∧
      (∀ o i e', tstep e (LSess (SBra o i)) e' → o_branch_r o i e') ∧
      (∀ os e', tstep e (LSess (SLink os)) e' → o_link os e') ∧
      (∀ o e', tstep e (LDiscard o) e' → o_discard o e').

    Lemma Esteps_r_iff e : Esteps_r e ↔ ∀ α e', tstep e α e' → Eobl_r α e'.
    Proof.
      split.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11) α e' Hst.
        destruct α as [| |c|v|[o w|o w|o|o i|o i|os]|o]; simpl; eauto.
      - intros H. split_and!; intros; match goal with Hs : tstep _ ?α ?e' |- _ => exact (H α e' Hs) end.
    Qed.

    (** Readiness is a consequence of the step conditions. *)
    Lemma Esteps_ready e : ¬ irred e → Esteps e → ready _ W(Θ ∣ F, e).
    Proof.
      intros Hni (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _).
      apply ready_of_steps; [done| |].
      - intros os e' Hs. destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & -> & _ & L1 & _).
        exists o1. split; [set_solver|by eapply elem_of_dom_2].
      - intros σ e' o Hs Ho. destruct σ as [o0 w|o0 w|o0|o0 i|o0 i|os]; simpl in Ho;
          try discriminate; injection Ho as <-.
        + destruct (H5 _ _ _ Hs) as (S0 & x & _ & _ & _ & _ & _ & L & B & _). eauto.
        + destruct (H6 _ _ _ Hs) as (S0 & x & _ & _ & _ & L & B & _). eauto.
        + destruct (H7 _ _ Hs) as (S0 & x & L & B & _). eauto.
        + destruct (H8 _ _ _ Hs) as (S0 & x & _ & _ & L & B & _). eauto.
        + destruct (H9 _ _ _ Hs) as (S0 & x & _ & _ & L & B & _). eauto.
    Qed.

    (** The step conditions drop to the obligations without the order
        condition, and come back from them with readiness. *)
    Lemma Esteps_unfold e : Esteps e → Esteps_r e.
    Proof.
      intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      split_and!; [exact H1|exact H3|exact H2|exact H4| | | | | |exact H10|exact H11].
      - intros o w e' Hs. destruct (H5 o w e' Hs) as (S0 & x & m & U & S & ΘM & Θr & A1 & _ & A).
        exists S0, x, m, U, S, ΘM, Θr. split; [exact A1|exact A].
      - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & m & U & S & A1 & _ & A).
        exists S0, x, m, U, S. split; [exact A1|exact A].
      - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & A1 & _ & A).
        exists S0, x. split; [exact A1|exact A].
      - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & S1 & S2 & A1 & _ & A).
        exists S0, x, S1, S2. split; [exact A1|exact A].
      - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & S1 & S2 & A1 & _ & A).
        exists S0, x, S1, S2. split; [exact A1|exact A].
    Qed.

    Lemma Esteps_fold e : ready _ W(Θ ∣ F, e) → Esteps_r e → Esteps e.
    Proof.
      intros Hr (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      split_and!; [exact H1|exact H3|exact H2|exact H4| | | | | |exact H10|exact H11].
      - intros o w e' Hs. destruct (H5 o w e' Hs) as (S0 & x & m & U & S & ΘM & Θr & A1 & A).
        exists S0, x, m, U, S, ΘM, Θr. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W Θ F e (SSend o w) e' o S0 x Hr Hs eq_refl A1).
      - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & m & U & S & A1 & A).
        exists S0, x, m, U, S. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W Θ F e (SRecv o w) e' o S0 x Hr Hs eq_refl A1).
      - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & A1 & A).
        exists S0, x. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W Θ F e (SClose o) e' o S0 x Hr Hs eq_refl A1).
      - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & S1 & S2 & A1 & A).
        exists S0, x, S1, S2. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W Θ F e (SSel o i) e' o S0 x Hr Hs eq_refl A1).
      - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & S1 & S2 & A1 & A).
        exists S0, x, S1, S2. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W Θ F e (SBra o i) e' o S0 x Hr Hs eq_refl A1).
    Qed.
  End obligations.

  (** One unfolding of E at level n, in two cases. An irreducible term
      is a value at W. A reducible term meets its step obligations in
      every W1 ⊒ W. Readiness is a consequence of the order conditions of
      the session steps ([Esteps_ready]). *)
  Definition Ebody (n : Ix) (Vl : Ix → vrel) (El : Ix → erel) (VN : vrel) (X : erel)
      (W : world) (Θ : senv) (T : ty) (F : gset point) (e : expr) : Prop :=
    (irred e → VN W Θ T e) ∧                                    (* (stop) *)
    (¬ irred e → ∀ W1, W ⊑ W1 → Esteps n Vl El VN X W1 Θ T F e). (* (step) *)

  (** ** The obligations of the steps of a process

      One per kind of step, at level n, for the step p → p' with
      interface Σ. *)
  Section qobligations.
    Context (n : Ix) (Vl : Ix → vrel) (Pl : Ix → prel) (VN : vrel) (X : prel)
      (W : world) (Σ : senv) (T : ty) (p : proc).

    (** Q-Admin and Q-Comm. A τ step keeps the interface. A creation
        among them may grow the world. *)
    Definition q_tau (ev : event) (p' : proc) : Prop :=
      p'.1 ## chans_of Σ → ∃ W', W ⊑ W' ∧ at_cost_P n (ev_cost κ ev) Pl X W' Σ T p'.

    Definition q_send (o : cend) (w : expr) (p' : proc) : Prop :=
      ∃ S0 x m U S Σv Σr Θe Σe, Σ !! o = Some (S0, x) ∧
        unfoldS S0 = SSeq (SSnd m U) S ∧
        Σv ##ₘ Σr ∧ delete o Σ = Σv ∪ Σr ∧
        (∀ o', o' ∈ dom Θe → ech o' ∈ p.1) ∧
        ifc_send Σ Σe Θe ∧
        at_cost_V n (c_give κ) Vl VN W (Σv ∪ Θe) (payload_at m U x) w ∧
        at_cost_P n (c_give κ) Pl X W (<[o := (S, x⁺)]> (Σr ∪ Σe)) T (sscope (p.1, p'.2) Θe).

    Definition q_recv (o : cend) (w : expr) (p' : proc) : Prop :=
      ∃ S0 x m U S, Σ !! o = Some (S0, x) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
        ∀ j Θ2 K, ole (oadd j (c_take κ)) n → set_map ech (dom Θ2) ## p.1 →
          ifc_recv (<[o := (S, x⁺)]> Σ) Θ2 K → Vl j W Θ2 (payload_at m U x) w →
          Pl j W (recv_env (<[o := (S, x⁺)]> Σ) Θ2) T
            (p'.1 ∪ K, p'.2).

    Definition q_close (o : cend) (p' : proc) : Prop :=
      ∃ S0 x, Σ !! o = Some (S0, x) ∧ unfoldS S0 = SEnd ∧
        at_cost_P n (c_give κ) Pl X W (delete o Σ) T p'.

    Definition q_select (o : cend) (i : bool) (p' : proc) : Prop :=
      ∃ S0 x S1 S2, Σ !! o = Some (S0, x) ∧ unfoldS S0 = SPlus S1 S2 ∧
        at_cost_P n (c_give κ) Pl X W (<[o := (bsel i S1 S2, sel_pt x i)]> Σ) T p'.

    Definition q_branch (o : cend) (i : bool) (p' : proc) : Prop :=
      ∃ S0 x S1 S2, Σ !! o = Some (S0, x) ∧ unfoldS S0 = SWith S1 S2 ∧
        at_cost_P n (c_take κ) Pl X W (<[o := (bsel i S1 S2, bra_pt x i)]> Σ) T p'.

    Definition q_link (os : gset cend) (p' : proc) : Prop :=
      ∃ o1 o2 S1 S2 x, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
        Σ !! o1 = Some (S1, x) ∧ Σ !! o2 = Some (S2, x‾) ∧ ldual S1 S2 ∧
        at_cost_P n (c_link κ) Pl X W (delete o1 (delete o2 Σ)) T p'.

    (** Q-Discard. The discarded end is restricted or an interface end
        at Skip. An interface end leaves the interface. A restricted
        channel is released, and its other end may join the interface at
        Skip ([dis_env]). *)
    Definition q_discard (o : cend) (p' : proc) : Prop :=
      (ech o ∈ p.1 ∨ ∃ S x, Σ !! o = Some (S, x) ∧ idle S) ∧
      ∃ Σ', dis_env p.1 o (λ sx : sty * point, idle sx.1) Σ Σ' ∧
        at_cost_P n (c_link κ) Pl X W Σ' T p'.

    (** All of them, read off the event. *)
    Definition Pobl (ev : event) (p' : proc) : Prop :=
      match ev with
      | EvOffer _ (SSend o w) => q_send o w p'
      | EvOffer _ (SRecv o w) => q_recv o w p'
      | EvOffer _ (SClose o) => q_close o p'
      | EvOffer _ (SSel o i) => q_select o i p'
      | EvOffer _ (SBra o i) => q_branch o i p'
      | EvOffer _ (SLink os) => q_link os p'
      | EvSolo _ (LDiscard o) _ => q_discard o p'
      | _ => q_tau ev p'
      end.

    (** The step clause, one conjunct per kind of step. *)
    Definition Psteps : Prop :=
      (∀ q ev q', erase q = p → istep q ev q' → ev_tau ev → ¬ ev_dis ev → q_tau ev (erase q')) ∧
      (∀ q i o w q', erase q = p → istep q (EvOffer i (SSend o w)) q' →
         q_send o w (erase q')) ∧                                    (* Q-Send *)
      (∀ q i o w q', erase q = p → istep q (EvOffer i (SRecv o w)) q' →
         q_recv o w (erase q')) ∧                                      (* Q-Recv *)
      (∀ q i o q', erase q = p → istep q (EvOffer i (SClose o)) q' →
         q_close o (erase q')) ∧                                       (* Q-Close *)
      (∀ q i o b q', erase q = p → istep q (EvOffer i (SSel o b)) q' →
         q_select o b (erase q')) ∧                                    (* Q-Select *)
      (∀ q i o b q', erase q = p → istep q (EvOffer i (SBra o b)) q' →
         q_branch o b (erase q')) ∧                                    (* Q-Branch *)
      (∀ q i os q', erase q = p → istep q (EvOffer i (SLink os)) q' →
         q_link os (erase q')) ∧                                       (* Q-Link *)
      (∀ q i o q', erase q = p → istep q (EvSolo i (LDiscard o) PickNone) q' →
         q_discard o (erase q')).                                      (* Q-Discard *)

  End qobligations.

  (** The clauses of P at level n in the world W1. *)
  Definition Pclauses (n : Ix) (Vl : Ix → vrel) (Pl : Ix → prel) (VN : vrel) (X : prel)
      (W1 : world) (Σ : senv) (T : ty) (p : proc) : Prop :=
    (pirred p → ∃ v E, p = (∅, {[+ v +]} ⊎ E) ∧ VN W1 Σ T v ∧    (* P-Stop *)
                       ∀ e, e ∈ E → e = EUnit) ∧
    (¬ pirred p → ready _ W1(Σ, p)) ∧                           (* P-Ready *)
    Psteps n Vl Pl VN X W1 Σ T p.                               (* P-Step *)

  (** One unfolding of P at level n, in two cases as E: an irreducible
      process stops at W, a reducible one is ready and meets its step
      obligations in every W1 ⊒ W ([Pbody_intro], [Pbody_elim] relate it
      to [Pclauses] in every W1 ⊒ W). Every ranked world
      is acyclic, so the strictness premise of S4.15 is gone. The clauses
      are read at Σ and p themselves. Renaming the held ends and
      internalizing dual pairs are theorems (compat/Fusion.v), no part of
      the definition. *)
  Definition Pbody (n : Ix) (Vl : Ix → vrel) (Pl : Ix → prel) (VN : vrel) (X : prel)
      (W : world) (Σ : senv) (T : ty) (p : proc) : Prop :=
    (pirred p → ∃ v E, p = (∅, {[+ v +]} ⊎ E) ∧ VN W Σ T v ∧      (* P-Stop *)
                       ∀ e, e ∈ E → e = EUnit) ∧
    (¬ pirred p → ∀ W1, W ⊑ W1 →
       ready _ W1(Σ, p) ∧                                         (* P-Ready *)
       Psteps n Vl Pl VN X W1 Σ T p).                             (* P-Step *)

  Inductive Pind (n : Ix) (Vl : Ix → vrel) (Pl : Ix → prel) (VN : vrel) : prel :=
    | PIntro W Σ T p :
        Pbody n Vl Pl VN (Pind n Vl Pl VN) W Σ T p → Pind n Vl Pl VN W Σ T p.

  (** P at a level with nothing below it holds every process, as P at
      level 0 of finite step indices. *)
  Definition Ptop (n : Ix) (Vl : Ix → vrel) (Pl : Ix → prel) (VN : vrel) : prel :=
    λ W Σ T p, olt ozero n → Pind n Vl Pl VN W Σ T p.

End bodies.

(** ** Maps of one unfolding in the fixpoint

    Transparent, so that the guard checker sees through them in the
    induction principles [Eind_ind'] and [Pind_ind']. *)

Section maps.
  Context (κ : ctable).

  Definition Varr_mapB n Vl El VNa (B1 B2 : Ix → world → senv → gset point → expr → Prop)
      (f : ∀ j W Θ F e, B1 j W Θ F e → B2 j W Θ F e) T1 U ub lb W Θ v :
    Varr κ n Vl El VNa B1 T1 U ub lb W Θ v → Varr κ n Vl El VNa B2 T1 U ub lb W Θ v.
  Proof.
    intros (e & Hv & Hlb & H). exists e. split; [exact Hv|].
    split; [exact Hlb|].
    intros W' j Θ' w F HW Hj Hd Hub. destruct (H W' j Θ' w F HW Hj Hd Hub) as [H1 H2].
    split; [exact H1|]. intros Hjn Hw. exact (f _ _ _ _ _ (H2 Hjn Hw)).
  Defined.

  Definition at_cost_E_map n c El (X1 X2 : erel) W Θ T F e
      (f : X1 W Θ T F e → X2 W Θ T F e) :
    at_cost_E n c El X1 W Θ T F e → at_cost_E n c El X2 W Θ T F e.
  Proof. intros [H1 H2]. split; [intros Hc; exact (f (H1 Hc))|exact H2]. Defined.

  Definition at_cost_P_map n c Pl (X1 X2 : prel) W Σ T p
      (f : X1 W Σ T p → X2 W Σ T p) :
    at_cost_P n c Pl X1 W Σ T p → at_cost_P n c Pl X2 W Σ T p.
  Proof. intros [H1 H2]. split; [intros Hc; exact (f (H1 Hc))|exact H2]. Defined.

  Definition Esteps_mapX n Vl El VN (X1 X2 : erel)
      (f : ∀ W Θ T F e, X1 W Θ T F e → X2 W Θ T F e) W Θ T F e :
    Esteps κ n Vl El VN X1 W Θ T F e → Esteps κ n Vl El VN X2 W Θ T F e.
  Proof.
    intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    split; [intros e' Hs; exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) (H1 e' Hs))|].
    split; [intros e' Hs; exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) (H3 e' Hs))|].
    split.
    { intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & HW & HS).
      exists S, π, W'. split; [exact HW|]. exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) HS). }
    split.
    { intros v e' Hs. destruct (H4 v e' Hs) as (ΘM & Θr & A1 & A2 & A4 & A5).
      exists ΘM, Θr. split; [exact A1|]. split; [exact A2|].
      split; [exact (Varr_mapB _ _ _ _ _ _ (λ _ W Θ F e, f W Θ TUnit F e) _ _ _ _ _ _ _ A4)|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A5). }
    split.
    { intros o w e' Hs.
      destruct (H5 o w e' Hs) as (S0 & x & m & U & S & ΘM & Θr & A1 & Hbe & A2 & A3 & A4 & A6 & A7).
      exists S0, x, m, U, S, ΘM, Θr. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|].
      split; [exact A3|]. split; [exact A4|]. split; [exact A6|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A7). }
    split; [exact H6|].
    split.
    { intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & A1 & Hbe & A2 & A3).
      exists S0, x. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A3). }
    split.
    { intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
      exists S0, x, S1, S2. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A3). }
    split.
    { intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
      exists S0, x, S1, S2. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A3). }
    split.
    { intros os e' Hs. destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      split; [exact A4|]. split; [exact A5|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A6). }
    { intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split; [exact A1|]. split; [exact A2|].
      exact (at_cost_E_map _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _) A3). }
  Defined.

  Definition Ebody_mapX n Vl El VN (X1 X2 : erel)
      (f : ∀ W Θ T F e, X1 W Θ T F e → X2 W Θ T F e) W Θ T F e :
    Ebody κ n Vl El VN X1 W Θ T F e → Ebody κ n Vl El VN X2 W Θ T F e.
  Proof.
    intros [A B]. split; [exact A|]. intros Hni W1 HW.
    exact (Esteps_mapX n Vl El VN X1 X2 f W1 Θ T F e (B Hni W1 HW)).
  Defined.


  Definition Psteps_mapX n Vl Pl VN (X1 X2 : prel)
      (f : ∀ W Σ T p, X1 W Σ T p → X2 W Σ T p) W Σ T p :
    Psteps κ n Vl Pl VN X1 W Σ T p → Psteps κ n Vl Pl VN X2 W Σ T p.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    split.
    { intros q ev q' Hq Hs Hτ Hnd Hd.
      destruct (H1 q ev q' Hq Hs Hτ Hnd Hd) as (W' & HW' & A).
      exists W'. split; [exact HW'|]. exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A). }
    split.
    { intros q i o w q' Hq Hs.
      destruct (H2 q i o w q' Hq Hs)
        as (S0 & x & m & U & S & Σv & Σr & Θe & Σe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A9).
      exists S0, x, m, U, S, Σv, Σr, Θe, Σe. split; [exact A1|]. split; [exact A2|].
      split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
      split; [exact A7|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A9). }
    split; [exact H3|].
    split.
    { intros q i o q' Hq Hs. destruct (H4 q i o q' Hq Hs) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split; [exact A1|]. split; [exact A2|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A3). }
    split.
    { intros q i o b q' Hq Hs. destruct (H5 q i o b q' Hq Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split; [exact A1|]. split; [exact A2|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A3). }
    split.
    { intros q i o b q' Hq Hs. destruct (H6 q i o b q' Hq Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split; [exact A1|]. split; [exact A2|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A3). }
    split.
    { intros q i os q' Hq Hs.
      destruct (H7 q i os q' Hq Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      split; [exact A4|]. split; [exact A5|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A6). }
    { intros q i o q' Hq Hs. destruct (H8 q i o q' Hq Hs) as (A1 & Σ' & A2 & A3).
      split; [exact A1|]. exists Σ'. split; [exact A2|].
      exact (at_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A3). }
  Defined.

  Definition Pbody_mapX n Vl Pl VN (X1 X2 : prel)
      (f : ∀ W Σ T p, X1 W Σ T p → X2 W Σ T p) W Σ T p :
    Pbody κ n Vl Pl VN X1 W Σ T p → Pbody κ n Vl Pl VN X2 W Σ T p.
  Proof.
    intros [A B]. split; [exact A|]. intros Hni W1 HW. destruct (B Hni W1 HW) as [R C].
    split; [exact R|]. exact (Psteps_mapX n Vl Pl VN X1 X2 f W1 Σ T p C).
  Defined.

  Lemma Pind_ind' n Vl Pl VN (Φ : prel) :
    (∀ W Σ T p,
       Pbody κ n Vl Pl VN (λ W Σ T p, Pind κ n Vl Pl VN W Σ T p ∧ Φ W Σ T p) W Σ T p →
       Φ W Σ T p) →
    ∀ W Σ T p, Pind κ n Vl Pl VN W Σ T p → Φ W Σ T p.
  Proof.
    intros Hind. fix IH 5. intros W Σ T p H. destruct H as [W Σ T p H].
    apply Hind. refine (Pbody_mapX n Vl Pl VN _ _ _ W Σ T p H).
    intros ? ? ? ? HX. exact (conj HX (IH _ _ _ _ HX)).
  Qed.
End maps.

(** ** Monotonicity of one unfolding in its readers

    The readers below n are read at j < n only, the value relation at
    level n at the type of the term and, when a send is free, at a
    payload, and the fixpoint at the type of the term and at ∗ (the
    spawned thunk). *)

Section mono.
  Context (κ : ctable).

  Lemma c_take_lt n j : ole (oadd j (c_take κ)) n → olt j n.
  Proof. apply oadd_lt. pose proof (c_take_pos κ). lia. Qed.

  Lemma Varr_mono n Vl1 Vl2 El1 El2 VNa1 VNa2 (B1 B2 : Ix → world → senv → gset point → expr → Prop)
      T1 U ub lb W Θ v :
    (∀ j, olt j n → ∀ W Θ T v, Vl2 j W Θ T v → Vl1 j W Θ T v) →
    (∀ j, olt j n → ∀ W Θ T F e, El1 j W Θ T F e → El2 j W Θ T F e) →
    (c_beta κ = 0 → ∀ j, ole j n → ∀ W Θ w, VNa2 j W Θ w → VNa1 j W Θ w) →
    (c_beta κ = 0 → ∀ j, ole j n → ∀ W Θ F e, B1 j W Θ F e → B2 j W Θ F e) →
    Varr κ n Vl1 El1 VNa1 B1 T1 U ub lb W Θ v → Varr κ n Vl2 El2 VNa2 B2 T1 U ub lb W Θ v.
  Proof.
    intros HVl HEl HVa HB (e & -> & Hlb & H). exists e. split_and!; [done|done|].
    intros W' j Θ' w F HW Hj Hd Hub. destruct (H W' j Θ' w F HW Hj Hd Hub) as [H1 H2].
    split.
    - intros Hjn Hw. apply HEl; [done|]. apply H1; [done|]. by apply HVl.
    - intros Hb Hw. rewrite Hb in Hj. simpl in Hj.
      apply HB; [done|done|]. apply H2; [done|]. by apply HVa.
  Qed.

  (** An arrow is an arrow at upper point ⊤ and lower point ⊥: ⊥ claims
      no bound, and ⊤ admits only the empty future, which lies above
      every upper point. O-Spawn reads its thunk there (entry 12). *)
  Lemma Varr_top n Vl El VNa ENb T1 U ub lb W Θ v :
    Varr κ n Vl El VNa ENb T1 U ub lb W Θ v → Varr κ n Vl El VNa ENb T1 U UTop LBot W Θ v.
  Proof.
    intros (e & -> & _ & H). exists e. split_and!; [done|done|].
    intros W' j Θ' w F HW Hj Hd Hub. simpl in Hub. subst F.
    apply H; [done|done|done|apply ub_ltu_empty].
  Qed.

  Lemma at_cost_E_mono n c El1 El2 X1 X2 W Θ T F e :
    (∀ j, olt j n → El1 j W Θ T F e → El2 j W Θ T F e) →
    (X1 W Θ T F e → X2 W Θ T F e) →
    at_cost_E n c El1 X1 W Θ T F e → at_cost_E n c El2 X2 W Θ T F e.
  Proof.
    intros HEl HX [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply HEl; [exact (oadd_lt j c n Hc Hj)|auto].
  Qed.

  Lemma at_cost_P_mono n c Pl1 Pl2 X1 X2 W Σ T p :
    (∀ j, olt j n → Pl1 j W Σ T p → Pl2 j W Σ T p) →
    (X1 W Σ T p → X2 W Σ T p) →
    at_cost_P n c Pl1 X1 W Σ T p → at_cost_P n c Pl2 X2 W Σ T p.
  Proof.
    intros HPl HX [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply HPl; [exact (oadd_lt j c n Hc Hj)|auto].
  Qed.

  Lemma at_cost_V_mono n c Vl1 Vl2 VN1 VN2 W Θ T v :
    (∀ j, olt j n → Vl1 j W Θ T v → Vl2 j W Θ T v) →
    (c = 0 → VN1 W Θ T v → VN2 W Θ T v) →
    at_cost_V n c Vl1 VN1 W Θ T v → at_cost_V n c Vl2 VN2 W Θ T v.
  Proof.
    intros HVl HV [H1 H2]. split; [auto|]. intros Hc j Hj Hj'.
    apply HVl; [exact Hj|auto].
  Qed.

  Lemma Esteps_mono n Vl1 Vl2 El1 El2 VN1 VN2 X1 X2 W Θ T F e :
    (∀ j, olt j n → ∀ W Θ T v, Vl1 j W Θ T v ↔ Vl2 j W Θ T v) →
    (∀ j, olt j n → ∀ W Θ T F e, El1 j W Θ T F e → El2 j W Θ T F e) →
    (c_give κ = 0 → ∀ W Θ T v, VN1 W Θ T v → VN2 W Θ T v) →
    (∀ W Θ F e, X1 W Θ T F e → X2 W Θ T F e) →
    (∀ W Θ F e, X1 W Θ TUnit F e → X2 W Θ TUnit F e) →
    Esteps κ n Vl1 El1 VN1 X1 W Θ T F e → Esteps κ n Vl2 El2 VN2 X2 W Θ T F e.
  Proof.
    intros HVl HEl HVN HX HXu (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    assert (∀ c W Θ F e, at_cost_E n c El1 X1 W Θ T F e → at_cost_E n c El2 X2 W Θ T F e) as Hac.
    { intros c W0 Θ0 F0 e0. apply at_cost_E_mono; [|apply HX]. intros j Hj. by apply HEl. }
    split_and!.
    - intros e' Hs. apply Hac, H1, Hs.
    - intros e' Hs. apply Hac, H3, Hs.
    - intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & HW & HS).
      exists S, π, W'. split; [done|]. by apply Hac.
    - intros v e' Hs. destruct (H4 v e' Hs) as (ΘM & Θr & A1 & A2 & A4 & A5).
      exists ΘM, Θr. split_and!; [done|done| |by apply Hac].
      revert A4. apply Varr_mono.
      + intros j Hj W0 Θ0 T0 v0. by apply HVl.
      + intros j Hj. by apply HEl.
      + by intros.
      + intros _ j _ W0 Θ0 F0 e0. apply HXu.
    - intros o w e' Hs.
      destruct (H5 o w e' Hs) as (S0 & x & m & U & S & ΘM & Θr & A1 & Hbe & A2 & A3 & A4 & A6 & A7).
      exists S0, x, m, U, S, ΘM, Θr. split_and!; [done..| |by apply Hac].
      eapply at_cost_V_mono; [|intros; by apply HVN|exact A6].
      intros j Hj. by apply HVl.
    - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & m & U & S & A1 & Hbe & A2 & A3).
      exists S0, x, m, U, S. split_and!; [done|done|done|].
      intros j Θin Hj Hd Hw. pose proof (c_take_lt n j Hj) as Hjn. apply HEl; [done|].
      apply A3; [done|done|]. apply HVl; [done|done].
    - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & A1 & Hbe & A2 & A3).
      exists S0, x. split_and!; [done|done|done|by apply Hac].
    - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|done|by apply Hac].
    - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|done|by apply Hac].
    - intros os e' Hs. destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split_and!; [done..|by apply Hac].
    - intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split_and!; [done|done|by apply Hac].
  Qed.

  Lemma Ebody_mono n Vl1 Vl2 El1 El2 VN1 VN2 X1 X2 W Θ T F e :
    (∀ j, olt j n → ∀ W Θ T v, Vl1 j W Θ T v ↔ Vl2 j W Θ T v) →
    (∀ j, olt j n → ∀ W Θ T F e, El1 j W Θ T F e → El2 j W Θ T F e) →
    (∀ W Θ v, VN1 W Θ T v → VN2 W Θ T v) →
    (c_give κ = 0 → ∀ W Θ T v, VN1 W Θ T v → VN2 W Θ T v) →
    (∀ W Θ F e, X1 W Θ T F e → X2 W Θ T F e) →
    (∀ W Θ F e, X1 W Θ TUnit F e → X2 W Θ TUnit F e) →
    Ebody κ n Vl1 El1 VN1 X1 W Θ T F e → Ebody κ n Vl2 El2 VN2 X2 W Θ T F e.
  Proof.
    intros HVl HEl HVT HVN HX HXu [A B]. split; [auto|].
    intros Hni W1 HW. eapply Esteps_mono; [done..|exact (B Hni W1 HW)].
  Qed.

  (** ** E in the form with a Kripke quantifier over all three clauses

      An irreducible term has no steps, so the step clause holds
      unguarded. The value case at every W1 ⊒ W follows from the value
      case at W when VN is monotone in the world. *)
  Lemma Esteps_r_red n Vl El VN X W Θ T F e :
    (¬ irred e → Esteps_r κ n Vl El VN X W Θ T F e) → Esteps_r κ n Vl El VN X W Θ T F e.
  Proof.
    intros H. apply Esteps_r_iff. intros α e' Hs.
    specialize (H (λ Hi, Hi _ _ Hs)). rewrite Esteps_r_iff in H. by apply H.
  Qed.

  (** E is equivalent to the form with a readiness clause and the
      obligations without the order condition, both read in every
      W1 ⊒ W: [Ebody_intro] from that form, [Ebody_elim] back to it when
      VN is monotone in the world. *)
  Lemma Ebody_intro n Vl El VN X W Θ T F e :
    (∀ W1, W ⊑ W1 →
       (irred e → VN W1 Θ T e) ∧ (¬ irred e → ready _ W1(Θ ∣ F, e)) ∧
       Esteps_r κ n Vl El VN X W1 Θ T F e) →
    Ebody κ n Vl El VN X W Θ T F e.
  Proof.
    intros H. split.
    - intros Hi. destruct (H W (wext_refl W)) as (A & _). by apply A.
    - intros Hni W1 HW1. destruct (H W1 HW1) as (_ & A & B).
      exact (Esteps_fold _ _ _ _ _ _ _ _ _ _ _ (A Hni) B).
  Qed.

  Lemma Ebody_elim n Vl El VN X W Θ T F e :
    (∀ W1, W ⊑ W1 → VN W Θ T e → VN W1 Θ T e) →
    Ebody κ n Vl El VN X W Θ T F e →
    ∀ W1, W ⊑ W1 →
      (irred e → VN W1 Θ T e) ∧ (¬ irred e → ready _ W1(Θ ∣ F, e)) ∧
      Esteps_r κ n Vl El VN X W1 Θ T F e.
  Proof.
    intros HV [A B] W1 HW1. split_and!.
    - intros Hi. apply HV; [done|by apply A].
    - intros Hni. exact (Esteps_ready _ _ _ _ _ _ _ _ _ _ _ Hni (B Hni W1 HW1)).
    - apply Esteps_r_red. intros Hni. exact (Esteps_unfold _ _ _ _ _ _ _ _ _ _ _ (B Hni W1 HW1)).
  Qed.

  Lemma Psteps_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 X1 X2 W Σ T p :
    (∀ j, olt j n → ∀ W Θ T v, Vl1 j W Θ T v ↔ Vl2 j W Θ T v) →
    (∀ j, olt j n → ∀ W Σ T p, Pl1 j W Σ T p → Pl2 j W Σ T p) →
    (∀ W Θ T v, VN1 W Θ T v → VN2 W Θ T v) →
    (∀ W Σ p, X1 W Σ T p → X2 W Σ T p) →
    Psteps κ n Vl1 Pl1 VN1 X1 W Σ T p → Psteps κ n Vl2 Pl2 VN2 X2 W Σ T p.
  Proof.
    intros HVl HPl HVN HX (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    assert (∀ c W Σ p, at_cost_P n c Pl1 X1 W Σ T p → at_cost_P n c Pl2 X2 W Σ T p) as Hac.
    { intros c W0 Σ0 p0. apply at_cost_P_mono; [|apply HX]. intros j Hj. by apply HPl. }
    split_and!.
    - intros q ev q' Hq Hs Hτ Hnd Hd. destruct (H1 q ev q' Hq Hs Hτ Hnd Hd) as (W' & HW' & A).
      exists W'. split; [done|]. by apply Hac.
    - intros q i o w q' Hq Hs.
      destruct (H2 q i o w q' Hq Hs)
        as (S0 & x & m & U & S & Σv & Σr & Θe & Σe & A1 & A2 & A3 & A4 & A5 & A7 & A8 & A9).
      exists S0, x, m, U, S, Σv, Σr, Θe, Σe. split_and!; [done..| |by apply Hac].
      eapply at_cost_V_mono; [|intros; by apply HVN|exact A8].
      intros j Hj. by apply HVl.
    - intros q i o w q' Hq Hs. destruct (H3 q i o w q' Hq Hs) as (S0 & x & m & U & S & A1 & A2 & A3).
      exists S0, x, m, U, S. split_and!; [done|done|].
      intros j Θ2 K Hj Hd Hok Hw. pose proof (c_take_lt n j Hj) as Hjn. apply HPl; [done|].
      apply (A3 _ Θ2 K); [done|done|done|]. apply HVl; [done|done].
    - intros q i o q' Hq Hs. destruct (H4 q i o q' Hq Hs) as (S0 & x & A1 & A2 & A3).
      exists S0, x. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hs. destruct (H5 q i o b q' Hq Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i o b q' Hq Hs. destruct (H6 q i o b q' Hq Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      exists S0, x, S1, S2. split_and!; [done|done|by apply Hac].
    - intros q i os q' Hq Hs.
      destruct (H7 q i os q' Hq Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      exists o1, o2, S1, S2, x. split_and!; [done..|by apply Hac].
    - intros q i o q' Hq Hs. destruct (H8 q i o q' Hq Hs) as (A1 & Σ' & A2 & A3).
      split; [done|]. exists Σ'. split; [done|by apply Hac].
  Qed.

  Lemma Pbody_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 X1 X2 W Σ T p :
    (∀ j, olt j n → ∀ W Θ T v, Vl1 j W Θ T v ↔ Vl2 j W Θ T v) →
    (∀ j, olt j n → ∀ W Σ T p, Pl1 j W Σ T p → Pl2 j W Σ T p) →
    (∀ W Θ T v, VN1 W Θ T v → VN2 W Θ T v) →
    (∀ W Σ p, X1 W Σ T p → X2 W Σ T p) →
    Pbody κ n Vl1 Pl1 VN1 X1 W Σ T p → Pbody κ n Vl2 Pl2 VN2 X2 W Σ T p.
  Proof.
    intros HVl HPl HVN HX [A B]. split.
    - intros Hirr. destruct (A Hirr) as (v & E & Hp & Hv & HE).
      exists v, E. split_and!; [done|by apply HVN|done].
    - intros Hni W1 HW. destruct (B Hni W1 HW) as [R C]. split; [done|by eapply Psteps_mono].
  Qed.

  (** An irreducible process has no steps. *)
  Lemma Psteps_red n Vl Pl VN X W Σ T p :
    (¬ pirred p → Psteps κ n Vl Pl VN X W Σ T p) → Psteps κ n Vl Pl VN X W Σ T p.
  Proof.
    intros H.
    assert (∀ q ev q', erase q = p → istep q ev q' → ¬ pirred p) as Hn.
    { intros q ev q' <- Hs Hi. exact (Hi _ _ (istep_erase _ _ _ Hs)). }
    split_and!.
    - intros q ev q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (A & _). exact (A q ev q' Hq Hs).
    - intros q i o w q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & A & _). exact (A q i o w q' Hq Hs).
    - intros q i o w q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & A & _). exact (A q i o w q' Hq Hs).
    - intros q i o q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & _ & A & _). exact (A q i o q' Hq Hs).
    - intros q i o b q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & _ & _ & A & _). exact (A q i o b q' Hq Hs).
    - intros q i o b q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & _ & _ & _ & A & _). exact (A q i o b q' Hq Hs).
    - intros q i os q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & _ & _ & _ & _ & A & _). exact (A q i os q' Hq Hs).
    - intros q i o q' Hq Hs. destruct (H (Hn _ _ _ Hq Hs)) as (_ & _ & _ & _ & _ & _ & _ & A). exact (A q i o q' Hq Hs).
  Qed.

  (** P is equivalent to its clauses in every W1 ⊒ W, the second
      direction when VN is monotone in the world. *)
  Lemma Pbody_intro n Vl Pl VN X W Σ T p :
    (∀ W1, W ⊑ W1 → Pclauses κ n Vl Pl VN X W1 Σ T p) → Pbody κ n Vl Pl VN X W Σ T p.
  Proof.
    intros H. split.
    - intros Hi. destruct (H W (wext_refl W)) as (A & _). exact (A Hi).
    - intros Hni W1 HW1. destruct (H W1 HW1) as (_ & B & C). split; [exact (B Hni)|exact C].
  Qed.

  Lemma Pbody_elim n Vl Pl VN X W Σ T p :
    (∀ W1 v, W ⊑ W1 → VN W Σ T v → VN W1 Σ T v) →
    Pbody κ n Vl Pl VN X W Σ T p → ∀ W1, W ⊑ W1 → Pclauses κ n Vl Pl VN X W1 Σ T p.
  Proof.
    intros HV [A B] W1 HW1. split_and!.
    - intros Hi. destruct (A Hi) as (v & E & Hp & Hv & HE).
      exists v, E. split_and!; [done|by apply HV|done].
    - intros Hni. by destruct (B Hni W1 HW1).
    - apply Psteps_red. intros Hni. by destruct (B Hni W1 HW1).
  Qed.

End mono.

Section ptop.
  Context (κ : ctable).

  Lemma Ptop_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 W Σ T p :
    (∀ j, olt j n → ∀ W Θ T v, Vl1 j W Θ T v ↔ Vl2 j W Θ T v) →
    (∀ j, olt j n → ∀ W Σ T p, Pl1 j W Σ T p → Pl2 j W Σ T p) →
    (∀ W Θ T v, VN1 W Θ T v → VN2 W Θ T v) →
    Ptop κ n Vl1 Pl1 VN1 W Σ T p → Ptop κ n Vl2 Pl2 VN2 W Σ T p.
  Proof.
    intros HVl HPl HVN. unfold Ptop. intros H Hz. specialize (H Hz). revert W Σ T p H.
    refine (Pind_ind' κ n Vl1 Pl1 VN1 _ _).
    intros W0 Σ0 T0 p0 H0. constructor. revert H0. apply Pbody_mono; [done|done|done|].
    by intros ? ? ? [_ ?].
  Qed.
End ptop.

(** ** The one relation

    One step-indexed fixpoint [MRelA κ] carries the value, term and
    process relations and an optional counter component. The mode
    [cm : option mode] is an argument of V and E: [None] is the relation
    of deadlock freedom and of liveness, [Some μ] the relation at the
    typing mode μ, lock freedom at [Some (Some tt)]. There is one environment Ψ. Each held
    end o has one entry o : S_x^{f,m}, its protocol S with its
    annotations, its point x, its counter f and its tickets m ([menv]).
    A term carries in addition its frame d. Every condition on counters,
    tickets and the frame is wrapped in [cnt cm], which holds at [None],
    so at [None] the relation reads the protocols and points alone
    ([mproj Ψ]). V and E recurse into the relation at their own mode, and
    P reads V at mode [None].

      v ∈ V[κ,cm]^W _ n⟦Ψ ⊢ T⟧           [Vm κ cm n W Ψ T v]
      e ∈ E[κ,cm]^W _ n⟦Ψ ⊢ T ! d⟧^F     [Em κ cm n W Ψ T F d e]

    The counter conditions ride in the clauses of E, at its index use:
    a step of cost 0 keeps the level, a costly one goes below (one
    index). A receive, a closure argument, a box instance and a spawned
    thunk quantify once over values of the one relation (joint
    quantifiers). A creation picks the session type, the point, the
    world and the tickets of its two ends by one existential. A thread
    is a term of result type ∗, which returns holding no end. *)

Definition cnt (cm : option mode) (P : mode → Prop) : Prop :=
  match cm with None => True | Some N => P N end.

(** ** One environment *)

Abbreviation mentry := ((sty * point) * (fuel * tix))%type.
Abbreviation menv := (gmap cend mentry).

(** The protocols and points, the protocols, and the counters with
    their tickets. *)
Definition mproj (Ψ : menv) : senv := fst <$> Ψ.
Definition mpen (Ψ : menv) : penv := (λ en : mentry, en.1.1) <$> Ψ.
Definition mctr (Ψ : menv) : cenv := snd <$> Ψ.

(** An environment of the counter-free reading, at counter and tickets ∞. *)
Definition mlift (Θ : senv) : menv := (λ sx, (sx, (None, tinf))) <$> Θ.

(** Every counter ticks. *)
Definition mtick (Ψ : menv) : menv := (λ en : mentry, (en.1, ctick en.2)) <$> Ψ.

(** The two ends of a new channel c at x and x‾, at their tickets. *)
Definition mnew (c : chan) (S : sty) (x : point) (m1 m2 : tix) (Ψ : menv) : menv :=
  <[EPos c := ((S, x), (m1.1, m1))]> (<[ENeg c := ((dual S, x‾), (m2.1, m2))]> Ψ).

Abbreviation mvrel := (world → menv → ty → expr → Prop).
Abbreviation merel := (world → menv → ty → gset point → fuel → expr → Prop).

Definition mat_cost_V (n : Ix) (c : nat) (Vl : Ix → mvrel) (VN : mvrel)
    (W : world) (Ψ : menv) (T : ty) (v : expr) : Prop :=
  (c = 0 → VN W Ψ T v) ∧
  (c ≠ 0 → ∀ j, olt j n → ole (oadd j c) n ∨ j = ozero → Vl j W Ψ T v).

Definition mat_cost_E (n : Ix) (c : nat) (El : Ix → merel) (X : merel)
    (W : world) (Ψ : menv) (T : ty) (F : gset point) (d : fuel) (e : expr) : Prop :=
  (c = 0 → X W Ψ T F d e) ∧ (c ≠ 0 → ∀ j, ole (oadd j c) n → El j W Ψ T F d e).

Section mbodies.
  Context (κ : ctable) (cm : option mode).

  (** The arrow T1 ⊸^ub_lb U of frame c and credit a. A call reads the
      captured ends at their protocols and points, with counters at least
      their counters at creation minus a, and the argument w with its own
      ends. *)
  Definition MVarr (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel)
      (VNa : Ix → world → menv → expr → Prop)
      (ENb : Ix → world → menv → gset point → expr → Prop)
      (T1 U : ty) (ub : ubound) (lb : lbound) (c a : fuel)
      (W : world) (Ψ : menv) (v : expr) : Prop :=
    ∃ e, v = Lam e ∧ lbx_le W lb (senv_heads (mproj Ψ)) ∧
      cnt cm (λ _, cabove a (mpen Ψ) (mctr Ψ)) ∧
      ∀ W' j Ψ0 Ψ' w F, W ⊑ W' → ole (oadd j (c_beta κ)) n → Ψ0 ##ₘ Ψ' → ub_ltu W' ub F →
        mproj Ψ0 = mproj Ψ → cnt cm (λ _, ccall a (mctr Ψ) (mctr Ψ0)) →
        (olt j n → Vl j W' Ψ' T1 w → El j W' (Ψ0 ∪ Ψ') U F c (subst1 w e)) ∧
        (c_beta κ = 0 → VNa j W' Ψ' w → ENb j W' (Ψ0 ∪ Ψ') F (subst1 w e)).

  Section mobligations.
    Context (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) (VN : mvrel) (X : merel)
      (W : world) (Ψ : menv) (T : ty) (F : gset point) (d : fuel).

    (** An action on o: o is held and busy, every other busy end and the
        frame have a unit to spare. *)
    Definition mact (o : cend) : Prop := cnt cm (λ _, cact d (mpen Ψ) (mctr Ψ) o).

    Definition mo_beta (e' : expr) : Prop :=
      mat_cost_E n (c_beta κ) El X W Ψ T F d e'.

    Definition mo_force (e' : expr) : Prop :=
      cnt cm (λ _, fspare (mpen Ψ) (mctr Ψ) (dom Ψ) ∧ fle (Some 1) d) ∧
      mat_cost_E n (c_force κ) El X W (mtick Ψ) T F (ftick d) e'.

    Definition mo_new (c : chan) (e' : expr) : Prop :=
      cfresh c (mproj Ψ) →
      ∃ S π W' m1 m2, W ⊑ W' ∧ cnt cm (λ N, tnew N m1 m2) ∧
        mat_cost_E n (c_new κ) El X W' (mnew c S π m1 m2 Ψ) T F d e'.

    Definition mo_spawn (v e' : expr) : Prop :=
      ∃ ΨM Ψr, ΨM ##ₘ Ψr ∧ Ψ = ΨM ∪ Ψr ∧
        MVarr n Vl El (λ _ _ Ψ' w, Ψ' = ∅ ∧ w = EUnit)
          (λ _ W' Ψ' F' e0, X W' Ψ' TUnit F' None e0)
          TUnit TUnit UTop LBot None (Some 0) W ΨM v ∧
        mat_cost_E n (c_spawn κ) El X W Ψr T F d e'.

    Definition mo_send (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x fm m U S ΨM Ψr, Ψ !! o = Some ((S0, x), fm) ∧ below_end W (mproj Ψ) o x F ∧
        unfoldS S0 = SSeq (SSnd m U) S ∧
        ΨM ##ₘ Ψr ∧ delete o Ψ = ΨM ∪ Ψr ∧
        mact o ∧
        mat_cost_V n (c_give κ) Vl VN W (mtick ΨM) (payload_at m U x) w ∧
        mat_cost_E n (c_give κ) El X W (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψr)) T F
          (ftick d) e'.

    Definition mo_recv (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x fm m U S, Ψ !! o = Some ((S0, x), fm) ∧ below_end W (mproj Ψ) o x F ∧
        unfoldS S0 = SSeq (SRcv m U) S ∧
        mact o ∧
        ∀ j Ψin, ole (oadd j (c_take κ)) n → Ψ ##ₘ Ψin →
          Vl j W Ψin (payload_at m U x) w →
          El j W (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψin) T F (ftick d) e'.

    Definition mo_close (o : cend) (e' : expr) : Prop :=
      ∃ S0 x fm, Ψ !! o = Some ((S0, x), fm) ∧ below_end W (mproj Ψ) o x F ∧
        unfoldS S0 = SEnd ∧ mact o ∧
        mat_cost_E n (c_give κ) El X W (mtick (delete o Ψ)) T F (ftick d) e'.

    Definition mo_select (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ below_end W (mproj Ψ) o x F ∧
        unfoldS S0 = SPlus S1 S2 ∧ mact o ∧
        mat_cost_E n (c_give κ) El X W (<[o := ((bsel i S1 S2, sel_pt x i), (fm.2.1, fm.2))]> (mtick Ψ))
          T F (ftick d) e'.

    Definition mo_branch (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ below_end W (mproj Ψ) o x F ∧
        unfoldS S0 = SWith S1 S2 ∧ mact o ∧
        mat_cost_E n (c_take κ) El X W (<[o := ((bsel i S1 S2, bra_pt x i), (fm.2.1, fm.2))]> (mtick Ψ))
          T F (ftick d) e'.

    Definition mo_link (os : gset cend) (e' : expr) : Prop :=
      ∃ o1 o2 S1 S2 x fm1 fm2, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
        Ψ !! o1 = Some ((S1, x), fm1) ∧ Ψ !! o2 = Some ((S2, x‾), fm2) ∧ ldual S1 S2 ∧
        cnt cm (λ _, plink (mpen Ψ) os ∧ lok (mctr Ψ) os) ∧
        mat_cost_E n (c_link κ) El X W (delete o1 (delete o2 Ψ)) T F d e'.

    (** A discard asks its end at Skip, no order and no counter. *)
    Definition mo_discard (o : cend) (e' : expr) : Prop :=
      ∃ S0 x fm, Ψ !! o = Some ((S0, x), fm) ∧ idle S0 ∧
        mat_cost_E n (c_link κ) El X W (delete o Ψ) T F d e'.

    Definition MEobl (α : tlabel) (e' : expr) : Prop :=
      match α with
      | LBeta => mo_beta e'
      | LForce => mo_force e'
      | LNew c => mo_new c e'
      | LSpawn v => mo_spawn v e'
      | LSess (SSend o w) => mo_send o w e'
      | LSess (SRecv o w) => mo_recv o w e'
      | LSess (SClose o) => mo_close o e'
      | LSess (SSel o i) => mo_select o i e'
      | LSess (SBra o i) => mo_branch o i e'
      | LSess (SLink os) => mo_link os e'
      | LDiscard o => mo_discard o e'
      end.

    Definition MEsteps (e : expr) : Prop :=
      (∀ e', tstep e LBeta e' → mo_beta e') ∧
      (∀ e', tstep e LForce e' → mo_force e') ∧
      (∀ c e', tstep e (LNew c) e' → mo_new c e') ∧
      (∀ v e', tstep e (LSpawn v) e' → mo_spawn v e') ∧
      (∀ o w e', tstep e (LSess (SSend o w)) e' → mo_send o w e') ∧
      (∀ o w e', tstep e (LSess (SRecv o w)) e' → mo_recv o w e') ∧
      (∀ o e', tstep e (LSess (SClose o)) e' → mo_close o e') ∧
      (∀ o i e', tstep e (LSess (SSel o i)) e' → mo_select o i e') ∧
      (∀ o i e', tstep e (LSess (SBra o i)) e' → mo_branch o i e') ∧
      (∀ os e', tstep e (LSess (SLink os)) e' → mo_link os e') ∧
      (∀ o e', tstep e (LDiscard o) e' → mo_discard o e').

    Lemma MEsteps_iff e : MEsteps e ↔ ∀ α e', tstep e α e' → MEobl α e'.
    Proof.
      split.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11) α e' Hst.
        destruct α as [| |c|v|[o w|o w|o|o i|o i|os]|o]; simpl; eauto.
      - intros H. split_and!; intros; match goal with Hs : tstep _ ?α ?e' |- _ => exact (H α e' Hs) end.
    Qed.

    (** The obligations without the order condition ([MEbody_intro],
        [MEbody_elim]). *)
    Definition mo_send_r (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x fm m U S ΨM Ψr, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SSnd m U) S ∧
        ΨM ##ₘ Ψr ∧ delete o Ψ = ΨM ∪ Ψr ∧
        mact o ∧
        mat_cost_V n (c_give κ) Vl VN W (mtick ΨM) (payload_at m U x) w ∧
        mat_cost_E n (c_give κ) El X W (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψr)) T F
          (ftick d) e'.

    Definition mo_recv_r (o : cend) (w e' : expr) : Prop :=
      ∃ S0 x fm m U S, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
        mact o ∧
        ∀ j Ψin, ole (oadd j (c_take κ)) n → Ψ ##ₘ Ψin →
          Vl j W Ψin (payload_at m U x) w →
          El j W (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψin) T F (ftick d) e'.

    Definition mo_close_r (o : cend) (e' : expr) : Prop :=
      ∃ S0 x fm, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd ∧ mact o ∧
        mat_cost_E n (c_give κ) El X W (mtick (delete o Ψ)) T F (ftick d) e'.

    Definition mo_select_r (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2 ∧ mact o ∧
        mat_cost_E n (c_give κ) El X W (<[o := ((bsel i S1 S2, sel_pt x i), (fm.2.1, fm.2))]> (mtick Ψ))
          T F (ftick d) e'.

    Definition mo_branch_r (o : cend) (i : bool) (e' : expr) : Prop :=
      ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2 ∧ mact o ∧
        mat_cost_E n (c_take κ) El X W (<[o := ((bsel i S1 S2, bra_pt x i), (fm.2.1, fm.2))]> (mtick Ψ))
          T F (ftick d) e'.

    Definition MEobl_r (α : tlabel) (e' : expr) : Prop :=
      match α with
      | LBeta => mo_beta e'
      | LForce => mo_force e'
      | LNew c => mo_new c e'
      | LSpawn v => mo_spawn v e'
      | LSess (SSend o w) => mo_send_r o w e'
      | LSess (SRecv o w) => mo_recv_r o w e'
      | LSess (SClose o) => mo_close_r o e'
      | LSess (SSel o i) => mo_select_r o i e'
      | LSess (SBra o i) => mo_branch_r o i e'
      | LSess (SLink os) => mo_link os e'
      | LDiscard o => mo_discard o e'
      end.

    Definition MEsteps_r (e : expr) : Prop :=
      (∀ e', tstep e LBeta e' → mo_beta e') ∧
      (∀ e', tstep e LForce e' → mo_force e') ∧
      (∀ c e', tstep e (LNew c) e' → mo_new c e') ∧
      (∀ v e', tstep e (LSpawn v) e' → mo_spawn v e') ∧
      (∀ o w e', tstep e (LSess (SSend o w)) e' → mo_send_r o w e') ∧
      (∀ o w e', tstep e (LSess (SRecv o w)) e' → mo_recv_r o w e') ∧
      (∀ o e', tstep e (LSess (SClose o)) e' → mo_close_r o e') ∧
      (∀ o i e', tstep e (LSess (SSel o i)) e' → mo_select_r o i e') ∧
      (∀ o i e', tstep e (LSess (SBra o i)) e' → mo_branch_r o i e') ∧
      (∀ os e', tstep e (LSess (SLink os)) e' → mo_link os e') ∧
      (∀ o e', tstep e (LDiscard o) e' → mo_discard o e').

    Lemma MEsteps_r_iff e : MEsteps_r e ↔ ∀ α e', tstep e α e' → MEobl_r α e'.
    Proof.
      split.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11) α e' Hst.
        destruct α as [| |c|v|[o w|o w|o|o i|o i|os]|o]; simpl; eauto.
      - intros H. split_and!; intros; match goal with Hs : tstep _ ?α ?e' |- _ => exact (H α e' Hs) end.
    Qed.

    Local Lemma mlookup_proj o S x fm : Ψ !! o = Some ((S, x), fm) → mproj Ψ !! o = Some (S, x).
    Proof. intros H. unfold mproj. by rewrite lookup_fmap, H. Qed.

    (** Readiness is a consequence of the step conditions. *)
    Lemma MEsteps_ready e : ¬ irred e → MEsteps e → ready _ W(mproj Ψ ∣ F, e).
    Proof.
      intros Hni (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _).
      apply ready_of_steps; [done| |].
      - intros os e' Hs. destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & _ & L1 & _).
        exists o1. split; [set_solver|]. apply mlookup_proj in L1. by eapply elem_of_dom_2.
      - intros σ e' o Hs Ho. destruct σ as [o0 w|o0 w|o0|o0 i|o0 i|os]; simpl in Ho;
          try discriminate; injection Ho as <-.
        + destruct (H5 _ _ _ Hs) as (S0 & x & fm & _ & _ & _ & _ & _ & L & B & _).
          apply mlookup_proj in L. eauto.
        + destruct (H6 _ _ _ Hs) as (S0 & x & fm & _ & _ & _ & L & B & _).
          apply mlookup_proj in L. eauto.
        + destruct (H7 _ _ Hs) as (S0 & x & fm & L & B & _). apply mlookup_proj in L. eauto.
        + destruct (H8 _ _ _ Hs) as (S0 & x & fm & _ & _ & L & B & _). apply mlookup_proj in L. eauto.
        + destruct (H9 _ _ _ Hs) as (S0 & x & fm & _ & _ & L & B & _). apply mlookup_proj in L. eauto.
    Qed.

    Lemma MEsteps_unfold e : MEsteps e → MEsteps_r e.
    Proof.
      intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      split_and!; [exact H1|exact H3|exact H2|exact H4| | | | | |exact H10|exact H11].
      - intros o w e' Hs. destruct (H5 o w e' Hs) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & _ & A).
        exists S0, x, fm, m, U, S, ΨM, Ψr. split; [exact A1|exact A].
      - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & fm & m & U & S & A1 & _ & A).
        exists S0, x, fm, m, U, S. split; [exact A1|exact A].
      - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & fm & A1 & _ & A).
        exists S0, x, fm. split; [exact A1|exact A].
      - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & _ & A).
        exists S0, x, fm, S1, S2. split; [exact A1|exact A].
      - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & _ & A).
        exists S0, x, fm, S1, S2. split; [exact A1|exact A].
    Qed.

    Lemma MEsteps_fold e : ready _ W(mproj Ψ ∣ F, e) → MEsteps_r e → MEsteps e.
    Proof.
      intros Hr (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      split_and!; [exact H1|exact H3|exact H2|exact H4| | | | | |exact H10|exact H11].
      - intros o w e' Hs. destruct (H5 o w e' Hs) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & A).
        exists S0, x, fm, m, U, S, ΨM, Ψr. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W _ F e (SSend o w) e' o S0 x Hr Hs eq_refl (mlookup_proj _ _ _ _ A1)).
      - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & fm & m & U & S & A1 & A).
        exists S0, x, fm, m, U, S. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W _ F e (SRecv o w) e' o S0 x Hr Hs eq_refl (mlookup_proj _ _ _ _ A1)).
      - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & fm & A1 & A).
        exists S0, x, fm. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W _ F e (SClose o) e' o S0 x Hr Hs eq_refl (mlookup_proj _ _ _ _ A1)).
      - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & A).
        exists S0, x, fm, S1, S2. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W _ F e (SSel o i) e' o S0 x Hr Hs eq_refl (mlookup_proj _ _ _ _ A1)).
      - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & A).
        exists S0, x, fm, S1, S2. split; [exact A1|]. split; [|exact A].
        exact (ready_below_end W _ F e (SBra o i) e' o S0 x Hr Hs eq_refl (mlookup_proj _ _ _ _ A1)).
    Qed.
  End mobligations.

  (** One unfolding of E at level n, in two cases as [Ebody]. *)
  Definition MEbody (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) (VN : mvrel) (X : merel)
      (W : world) (Ψ : menv) (T : ty) (F : gset point) (d : fuel) (e : expr) : Prop :=
    (irred e → VN W Ψ T e) ∧                                    (* (stop) *)
    (¬ irred e → ∀ W1, W ⊑ W1 → MEsteps n Vl El VN X W1 Ψ T F d e). (* (step) *)

  Inductive MEind (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) (VN : mvrel) : merel :=
    | MEIntro W Ψ T F d e :
        MEbody n Vl El VN (MEind n Vl El VN) W Ψ T F d e → MEind n Vl El VN W Ψ T F d e.

  (** V at level n by fuel on the size of the type. *)
  Fixpoint MVbody (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) (k : nat)
      (W : world) (Ψ : menv) (T : ty) (v : expr) {struct k} : Prop :=
    match k with
    | 0 => False
    | S k' =>
      match T with
      | TUnit => Ψ = ∅ ∧ v = EUnit
      | TSess s x a mt =>
          ∃ o s' fm, v = Chan o ∧ Ψ = {[o := ((s', x), fm)]} ∧ seqv s' s ∧
            cnt cm (λ _, fm.2 = mt ∧ ssub s' s ∧ fle a fm.1)
      | TLolli ub lb c T1 U a =>
          MVarr n Vl El (λ j W' Ψ' w, MVbody j Vl El k' W' Ψ' T1 w)
            (λ j W' Ψ' F e, MEind j Vl El (MVbody j Vl El k') W' Ψ' U F c e)
            T1 U ub lb c a W Ψ v
      | TProd T1 U =>
          ∃ v1 v2 Ψ1 Ψ2, v = Pair v1 v2 ∧ Ψ1 ##ₘ Ψ2 ∧ Ψ = Ψ1 ∪ Ψ2 ∧
            MVbody n Vl El k' W Ψ1 T1 v1 ∧ MVbody n Vl El k' W Ψ2 U v2
      | TSum T1 U =>
          (∃ v', v = Inj false v' ∧ MVbody n Vl El k' W Ψ T1 v') ∨
          (∃ v', v = Inj true v' ∧ MVbody n Vl El k' W Ψ U v')
      | TBox ub c U =>
          Ψ = ∅ ∧ ∃ e, v = EBox e ∧
            ∀ W' j F, W ⊑ W' → ole (oadd j (c_force κ)) n → ub_ltu W' (ubound_of ub) F →
              El j W' ∅ U F c (subst1 (EBox e) e)
      | TAllP m T1 =>
          ∀ xs, length xs = m → MVbody n Vl El k' W Ψ (ty_inst xs T1) v
      | TAllS kk T1 =>
          ∀ ss, length ss = kk → Forall contractive ss ∧ Forall sscoped ss → cnt cm (λ N, sinsts N ss) →
            MVbody n Vl El k' W Ψ (sinst_ty (slist ss) T1) v
      | TImp lb C T1 a =>
          is_val v ∧ lbx_le W lb (senv_heads (mproj Ψ)) ∧ cnt cm (λ _, cabove a (mpen Ψ) (mctr Ψ)) ∧
            ∀ W' Ψ0, W ⊑ W' → wholds W' C [] → mproj Ψ0 = mproj Ψ →
              cnt cm (λ _, ccall a (mctr Ψ) (mctr Ψ0)) → MVbody n Vl El k' W' Ψ0 T1 v
      | TExP m T1 =>
          ∃ xs, length xs = m ∧ MVbody n Vl El k' W Ψ (ty_inst xs T1) v
      | TAnd lb C T1 =>
          lbx_le W lb (senv_heads (mproj Ψ)) ∧ wholds W C [] ∧ MVbody n Vl El k' W Ψ T1 v
      end
    end.

  Definition MVtop (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) : mvrel :=
    λ W Ψ T v, MVbody n Vl El (S (tsize T)) W Ψ T v.
End mbodies.

(** ** The process relation at a mode (P_Ξ)

    P is read over a configuration q, threads with identifiers, and a
    map Ξ of held ends. An entry of Ξ names the thread holding the end
    and the end type with its credit and tickets, o ↦ (i, S_x^{a,m})
    ([held]). The interface is the part of Ξ on the channels that are
    not restricted ([hifc]). At mode None the relation reads the
    protocols and points of the interface alone ([Pm_none_rel]). At mode
    [Some μ] the clauses ask the consistency of Ξ (P-Held, [hok]), the
    readiness of every thread over the points of its held ends
    ([hready]), and update Ξ along every event ([hnext]): a channel
    action of a thread lowers the credit of each other non-idle end it
    holds, a sent or spawned end moves to the receiver or the child, a
    creation adds both ends to the creator, a link removes its two ends
    and renames the dual of the removed channel. After a τ step the
    points of restricted ends may be chosen again ([hrepoint]), the end a
    thread waits on at its point or below. Every condition on Ξ is
    stated through the step labels, [waits], and the ends of a sent or
    spawned value. *)

(** *** Held ends *)

Abbreviation hentry := (nat * mentry)%type.          (* holding thread, ((S, x), (a, m)) *)
Abbreviation held := (gmap cend hentry).

(** The entries, and the interface: the entries on unrestricted channels. *)
Definition hview (Ξ : held) : menv := snd <$> Ξ.
Definition hifc (C : gset chan) (Ξ : held) : menv :=
  filter (λ oe : cend * mentry, ech oe.1 ∉ C) (hview Ξ).
Definition holds (Ξ : held) (i : nat) (o : cend) : Prop := ∃ en, Ξ !! o = Some (i, en).
Definition hpt (Ξ : held) (o : cend) : point := default (pvar 0) ((λ e : hentry, e.2.1.2) <$> Ξ !! o).

(** A renaming of the keys of a map (the link case of the ownership
    update of the soup). *)
Definition kmapr {Y : Type} (g : cend → cend) (m : gmap cend Y) : gmap cend Y :=
  list_to_map ((λ p : cend * Y, (g p.1, p.2)) <$> map_to_list m).

(** Thread t has its redex on o; thread t has a link redex. *)
Definition waits (q : config) (t : nat) (o : cend) : Prop :=
  ∃ e σ e', q.2 !! t = Some e ∧ tstep e (LSess σ) e' ∧ o ∈ sends σ.

Definition link_at (q : config) (t : nat) : Prop :=
  ∃ e os e', q.2 !! t = Some e ∧ tstep e (LSess (SLink os)) e'.

(** A strict decrease of a credit, a' + 1 ≤ a. *)
Definition flt (a' a : fuel) : Prop := fle (fadd a' (Some 1)) a.

(** The kind of a session step against the protocol of its end. *)
Definition skind (σ : slabel) (S0 : sty) : Prop :=
  match σ with
  | SSend _ _ => ∃ m U S, unfoldS S0 = SSeq (SSnd m U) S
  | SRecv _ _ => ∃ m U S, unfoldS S0 = SSeq (SRcv m U) S
  | SClose _ => unfoldS S0 = SEnd
  | SSel _ _ => ∃ S1 S2, unfoldS S0 = SPlus S1 S2
  | SBra _ _ => ∃ S1 S2, unfoldS S0 = SWith S1 S2
  | SLink _ => True
  end.

(** Two pending actions on the two ends of a channel fit: a send meets a
    receive, a close a close, a selection a branch, and a link fits
    every action. *)
Definition lfit (σ σ' : slabel) : Prop :=
  match σ, σ' with
  | SSend _ _, SRecv _ _ | SRecv _ _, SSend _ _ | SClose _, SClose _
  | SSel _ _, SBra _ _ | SBra _ _, SSel _ _ => True
  | SLink _, _ | _, SLink _ => True
  | _, _ => False
  end.

(** A link label. *)
Definition slink (σ : slabel) : Prop := match σ with SLink _ => True | _ => False end.

(** The entry of an end of a restricted channel carries no protocol. The
    Rocq keeps the field of the entry type and fills it with the constant
    [sres] ([hk_shape]). A restricted end is never idle, so every action
    of its holder lowers its credit. *)
Definition sres : sty := SEnd.

(** The ghost releases restricted channels: Ξ' is Ξ without the entries
    of some channels of C, both ends together. *)
Definition hrel (C : gset chan) (Ξ Ξ' : held) : Prop :=
  ∃ R, R ⊆ C ∧ Ξ' = filter (λ oe : cend * hentry, ech oe.1 ∉ R) Ξ.


(** *** P-Held, the consistency of Ξ

    An entry of a restricted end carries no protocol ([hk_shape]). A
    restricted channel is held with both ends or released with both
    ([hk_restr]), and an action other than a link needs its end held
    ([hk_redex]). *)

Inductive hok (T : ty) (q : config) (Ξ : held) : Prop :=
  HOk :
    tfree T →                                                           (* hk_tfree *)
    (∀ o i en, Ξ !! o = Some (i, en) → is_Some (q.2 !! i)) →            (* hk_thread *)
    (∀ o, ech o ∈ q.1 → o ∈ dom Ξ → edual o ∈ dom Ξ) →                  (* hk_restr *)
    (∀ o i S x fm, ech o ∈ q.1 → Ξ !! o = Some (i, ((S, x), fm)) → S = sres) →  (* hk_shape *)
    (∀ o i i' S x S' x' fm fm', ech o ∈ q.1 →                           (* hk_dual *)
       Ξ !! o = Some (i, ((S, x), fm)) → Ξ !! edual o = Some (i', ((S', x'), fm')) → x' = x‾) →
    pfree (mproj (hifc q.1 Ξ)) →                                        (* hk_ifc *)
    (∀ o en, hview Ξ !! o = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1) →  (* hk_cap *)
    (∀ o en en', ech o ∈ q.1 → hview Ξ !! o = Some en → hview Ξ !! edual o = Some en' →     (* hk_tsum *)
       tpair en.2.2 en'.2.2) →
    (∀ s o, waits q s o → o ∈ dom Ξ ∨ ¬ link_at q s → holds Ξ s o) →    (* hk_redex *)
    (∀ s s' e e' f f' σ σ' o, ech o ∈ q.1 →                              (* hk_fit *)
       q.2 !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ →
       q.2 !! s' = Some f → tstep f (LSess σ') f' → edual o ∈ sends σ' → lfit σ σ') →
    (∀ o i en, Ξ !! o = Some (i, en) → ¬ idle en.1.1 →                  (* hk_busy *)
       ∃ e α e', q.2 !! i = Some e ∧ tstep e α e') →
    hok T q Ξ.

Section hok_fields.
  Context {T : ty} {q : config} {Ξ : held} (H : hok T q Ξ).
  Lemma hk_tfree : tfree T.
  Proof. by destruct H. Qed.
  Lemma hk_thread : ∀ o i en, Ξ !! o = Some (i, en) → is_Some (q.2 !! i).
  Proof. by destruct H. Qed.
  Lemma hk_restr : ∀ o, ech o ∈ q.1 → o ∈ dom Ξ → edual o ∈ dom Ξ.
  Proof. by destruct H. Qed.
  Lemma hk_shape : ∀ o i S x fm, ech o ∈ q.1 → Ξ !! o = Some (i, ((S, x), fm)) → S = sres.
  Proof. by destruct H. Qed.
  Lemma hk_dual : ∀ o i i' S x S' x' fm fm', ech o ∈ q.1 →
    Ξ !! o = Some (i, ((S, x), fm)) → Ξ !! edual o = Some (i', ((S', x'), fm')) → x' = x‾.
  Proof. by destruct H. Qed.
  Lemma hk_ifc : pfree (mproj (hifc q.1 Ξ)).
  Proof. by destruct H. Qed.
  Lemma hk_cap : ∀ o en, hview Ξ !! o = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1.
  Proof. by destruct H. Qed.
  Lemma hk_tsum : ∀ o en en', ech o ∈ q.1 → hview Ξ !! o = Some en → hview Ξ !! edual o = Some en' →
    tpair en.2.2 en'.2.2.
  Proof. by destruct H. Qed.
  Lemma hk_redex : ∀ s o, waits q s o → o ∈ dom Ξ ∨ ¬ link_at q s → holds Ξ s o.
  Proof. by destruct H. Qed.
  Lemma hk_fit : ∀ s s' e e' f f' σ σ' o, ech o ∈ q.1 →
    q.2 !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ →
    q.2 !! s' = Some f → tstep f (LSess σ') f' → edual o ∈ sends σ' → lfit σ σ'.
  Proof. by destruct H. Qed.
  Lemma hk_busy : ∀ o i en, Ξ !! o = Some (i, en) → ¬ idle en.1.1 →
    ∃ e α e', q.2 !! i = Some e ∧ tstep e α e'.
  Proof. by destruct H. Qed.
End hok_fields.

(** *** The held ends after an event *)

(** The decrement of one actor i, acting on the ends O, with the moved
    ends M: every other non-idle end of i loses a unit at least. *)
Definition hdec (i : nat) (O M : gset cend) (Ξ Ξ' : held) : Prop :=
  ∀ o en, Ξ !! o = Some (i, en) → o ∉ O → o ∉ M →
    (idle en.1.1 → Ξ' !! o = Some (i, en)) ∧
    (¬ idle en.1.1 → ∃ a', Ξ' !! o = Some (i, (en.1, (a', en.2.2))) ∧ flt a' en.2.1).

(** Ξ' is Ξ with the decrement of the actor i outside X, every other
    entry kept. *)
Definition hlow (i : nat) (X : gset cend) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧
  (∀ o he, Ξ !! o = Some he → he.1 ≠ i ∨ o ∈ X → Ξ' !! o = Some he) ∧
  hdec i X ∅ Ξ Ξ'.

(** The ends M of a message go from i to j, each non-idle one at a
    lower credit, each idle one within its tickets. *)
Definition hmove (i j : nat) (M : gset cend) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧
  (∀ o he, Ξ !! o = Some he → o ∉ M → Ξ' !! o = Some he) ∧
  (∀ o en, o ∈ M → Ξ !! o = Some (i, en) →
     ∃ a', Ξ' !! o = Some (j, (en.1, (a', en.2.2))) ∧ (idle en.1.1 ∧ fle a' en.2.2.1 ∨ flt a' en.2.1)).

(** A spawn hands ends M of the spawner to the child j. Which ends, the
    relation chooses (Q-Tau is existential in Ξ'). *)
Definition hown (M : gset cend) (j : nat) (Ξ : held) : held :=
  map_imap (λ (o : cend) (he : hentry), Some (if decide (o ∈ M) then (j, he.2) else he)) Ξ.

(** An offered link of the interface ends o1 and o2 by i: both held by i
    at dual points, the annotated protocols dual, and the credits exceed
    what the bound leaves the dual of the other end. *)
Definition hlinkok (i : nat) (o1 o2 : cend) (Ξ : held) : Prop :=
  ∃ S1 S2 x a1 m1 a2 m2, Ξ !! o1 = Some (i, ((S1, x), (a1, m1))) ∧ Ξ !! o2 = Some (i, ((S2, x‾), (a2, m2))) ∧
    ssub S1 (dual S2) ∧ tlink a1 m2 ∧ tlink a2 m1.

(** The protocol of the entry of o set to S, everything else kept. *)
Definition hsty1 (o : cend) (S : sty) (Ξ : held) : held :=
  alter (λ he : hentry, (he.1, ((S, he.2.1.2), he.2.2))) o Ξ.

(** A τ link by i of the restricted o1 with o2, the dual of o1 renamed to
    o2. Both held: both by i at dual points, the credits exceed what the
    bound leaves the dual of the other end, and the renamed entry takes
    a protocol above that of o2 when o2 is an interface end. Otherwise
    the restricted channels among those of o1 and o2 are released, and an
    interface o2 is idle and is acquired again at its point, under a
    chosen holder, protocol above its own, credit and tickets. P-Held at
    the result bounds the credit and the tickets ([hk_cap]). *)
Definition hlink (C : gset chan) (i : nat) (o1 o2 : cend) (Ξ Ξ' : held) : Prop :=
  (∃ S1 S2 x a1 m1 a2 m2 S', Ξ !! o1 = Some (i, ((S1, x), (a1, m1))) ∧ Ξ !! o2 = Some (i, ((S2, x‾), (a2, m2))) ∧
     tlink a1 m2 ∧ tlink a2 m1 ∧ (ech o2 ∉ C → ssub S2 S') ∧ (ech o2 ∈ C → S' = sres) ∧
     Ξ' = kmapr (csub o1 o2) (delete o1 (delete o2 (hsty1 (edual o1) S' Ξ)))) ∨
  ((o1 ∉ dom Ξ ∨ o2 ∉ dom Ξ) ∧
     (ech o2 ∈ C → Ξ' = filter (λ oe : cend * hentry, ech oe.1 ≠ ech o1 ∧ ech oe.1 ≠ ech o2) Ξ) ∧
     (ech o2 ∉ C → ∃ t j S2 x fm S' fm', Ξ !! o2 = Some (j, ((S2, x), fm)) ∧ idle S2 ∧ ssub S2 S' ∧
        Ξ' = <[o2 := (t, ((S', x), fm'))]> Ξ)).

(** Ξ' is Ξ with other protocols on restricted ends, each end keeping its
    holder, point, credit and tickets. *)
Definition hreq_at (C : gset chan) (o : cend) (he he' : hentry) : Prop :=
  he.1 = he'.1 ∧ he.2.1.2 = he'.2.1.2 ∧ he.2.2 = he'.2.2 ∧ (ech o ∉ C → he.2.1.1 = he'.2.1.1).

Definition hreq (C : gset chan) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧ ∀ o he he', Ξ !! o = Some he → Ξ' !! o = Some he' → hreq_at C o he he'.

(** The channels of a set of ends. *)
Definition mchans (M : gset cend) : gset chan := set_map ech M.

Lemma elem_of_mchans c M : c ∈ mchans M ↔ ∃ o, o ∈ M ∧ ech o = c.
Proof. unfold mchans. rewrite elem_of_map. naive_solver. Qed.

Lemma ech_mchans k M : ech k ∈ mchans M ↔ k ∈ M ∨ edual k ∈ M.
Proof.
  rewrite elem_of_mchans. split.
  - intros (o' & Ho' & E). apply ech_eq in E as [<-| ->]; [by left|]. right. by rewrite edual_edual.
  - intros [H|H]; [by exists k|]. exists (edual k). by rewrite ech_edual.
Qed.

Lemma mchans_out k M : ech k ∈ mchans M → k ∉ M → edual k ∈ M.
Proof. rewrite ech_mchans. tauto. Qed.

Lemma mchans_fends w : mchans (fends w) = fchans w.
Proof. done. Qed.

(** The restricted channels that an offered send of w opens: a held end
    that stays takes a protocol, and a released channel whose end stays
    is acquired again, at a chosen holder, point, protocol, credit and
    tickets. P-Held at the result bounds the credit and the tickets
    ([hk_cap]), and Q-Send pairs the tickets with those of the sent end. *)
Definition hopen (C : gset chan) (M : gset cend) (Ξ Ξ' : held) : Prop :=
  (∀ o he, Ξ !! o = Some he → ∃ S, Ξ' !! o = Some (he.1, ((S, he.2.1.2), he.2.2)) ∧
     ((ech o ∈ C ∧ edual o ∈ M ∧ o ∉ M) ∨ S = he.2.1.1)) ∧
  (∀ o he', Ξ' !! o = Some he' → Ξ !! o = None →
     ech o ∈ C ∧ edual o ∈ M ∧ o ∉ M).

(** The ends that a synchronised send acquires again: ends, not held
    before, of restricted channels that the message M carries. P-Held
    at the result fixes the rest, as for [hopen]. *)
Definition hacqs (C : gset chan) (M : gset cend) (Ξ Ξn : held) : Prop :=
  ∀ k, k ∈ dom Ξn → ech k ∈ C ∧ ech k ∈ mchans M ∧ k ∉ dom Ξ.

Lemma hacqs_empty C M Ξ : hacqs C M Ξ ∅.
Proof. intros k Hk. rewrite dom_empty_L in Hk. set_solver. Qed.

(** An offered send on o by i that moves the ends M: the ends of M held
    by i leave with the value, the others of M are released restricted
    ends, and the restricted channels of M whose other end stays open. *)
Definition hsnd (C : gset chan) (M : gset cend) (i : nat) (o : cend) (Ξ Ξ' : held) : Prop :=
  ∃ S0 x a m ξ U S Ξ1 Ξ2, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ unfoldS S0 = SSeq (SSnd ξ U) S ∧
    (∀ e, e ∈ M → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C)) ∧ hlow i ({[o]} ∪ M) Ξ Ξ1 ∧
    hopen C M Ξ1 Ξ2 ∧
    Ξ' = <[o := (i, ((S, x⁺), (m.1, m)))]> (filter (λ oe : cend * hentry, oe.1 ∉ M) Ξ2).

(** The restricted channels after an event, as in the P-Act rules. *)
Definition cpost (C : gset chan) (ev : event) : gset chan :=
  match ev with
  | EvSolo _ (LNew c) _ => C ∪ {[c]}
  | EvSolo _ (LSess (SLink _)) (PickLink o1 _) => C ∖ {[ech o1]}
  | EvSync _ _ (SClose o) => C ∖ {[ech o]}
  | EvOffer _ σ => C ∖ sentc σ
  | EvSolo _ (LDiscard o) _ => C ∖ {[ech o]}
  | _ => C
  end.

(** The ghost step after an internal step other than a link: it releases
    channels of K. It acquires nothing. *)
Definition hghost (K : gset chan) (Ξ Ξ' : held) : Prop := hrel K Ξ Ξ'.

(** The update of the event itself, by cases, over the restricted channels
    C. A β step acts on nothing, a force lowers every live end of its
    thread, a creation adds both ends at chosen tickets (P-Held bounds
    their sum after the ghost step, [hk_tsum], unless it releases the
    channel), a send acquires again released channels whose ends it
    carries ([hacqs]), at entries that P-Held at the result checks. *)
Definition hstep (C : gset chan) (ev : event) (Ξ Ξ' : held) : Prop :=
  match ev with
  | EvSolo i LForce _ => hlow i ∅ Ξ Ξ'
  | EvSolo i (LNew c) _ =>
      ∃ π m1 m2,
        Ξ' = <[EPos c := (i, ((sres, π), (m1.1, m1)))]> (<[ENeg c := (i, ((sres, π‾), (m2.1, m2)))]> Ξ)
  | EvSolo i (LSpawn _) (PickChild j) => ∃ M, (∀ e, e ∈ M → holds Ξ i e) ∧ Ξ' = hown M j Ξ
  | EvSolo i (LSess (SLink _)) (PickLink o1 o2) => hlink C i o1 o2 Ξ Ξ'
  | EvSolo _ (LDiscard o) _ =>
      ∃ Ξo : held, dom Ξo ⊆ {[edual o]} ∧ (ech o ∉ C → Ξo = ∅) ∧ (∀ k he, Ξo !! k = Some he → idle he.2.1.1) ∧
        Ξ' = Ξo ∪ delete o (if decide (ech o ∈ C) then delete (edual o) Ξ else Ξ)
  | EvSolo _ _ _ => Ξ' = Ξ
  | EvSync i j (SSend o _) =>
      ∃ M S0 x a m S0' x' a' m' Ξa Ξb Ξc,
        Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ Ξ !! edual o = Some (j, ((S0', x'), (a', m'))) ∧
        (∀ e, e ∈ M → holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C)) ∧
        hlow i ({[o]} ∪ M) Ξ Ξa ∧ hlow j {[edual o]} Ξa Ξb ∧ hmove i j M Ξb Ξc ∧
        ∃ Ξn, hacqs C M Ξ Ξn ∧
        Ξ' = <[o := (i, ((sres, x⁺), (m.1, m)))]> (<[edual o := (j, ((sres, x'⁺), (m'.1, m')))]> (Ξc ∪ Ξn))
  | EvSync i j (SClose o) =>
      ∃ Ξa Ξb, holds Ξ i o ∧ holds Ξ j (edual o) ∧
        hlow i {[o]} Ξ Ξa ∧ hlow j {[edual o]} Ξa Ξb ∧ Ξ' = delete o (delete (edual o) Ξb)
  | EvSync i j (SSel o b) =>
      ∃ S0 x a m S0' x' a' m' Ξa Ξb,
        Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ Ξ !! edual o = Some (j, ((S0', x'), (a', m'))) ∧
        hlow i {[o]} Ξ Ξa ∧ hlow j {[edual o]} Ξa Ξb ∧
        Ξ' = <[o := (i, ((sres, sel_pt x b), (m.1, m)))]> (<[edual o := (j, ((sres, bra_pt x' b), (m'.1, m')))]> Ξb)
  | EvSync _ _ _ => False
  | EvOffer i (SSend o _) => ∃ M, hsnd C M i o Ξ Ξ'
  | EvOffer _ (SRecv _ _) => False
  | EvOffer i (SClose o) => ∃ Ξ1, holds Ξ i o ∧ hlow i {[o]} Ξ Ξ1 ∧ Ξ' = delete o Ξ1
  | EvOffer i (SSel o b) =>
      ∃ S0 x a m S1 S2 Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ unfoldS S0 = SPlus S1 S2 ∧
        hlow i {[o]} Ξ Ξ1 ∧ Ξ' = <[o := (i, ((bsel b S1 S2, sel_pt x b), (m.1, m)))]> Ξ1
  | EvOffer i (SBra o b) =>
      ∃ S0 x a m S1 S2 Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ unfoldS S0 = SWith S1 S2 ∧
        hlow i {[o]} Ξ Ξ1 ∧ Ξ' = <[o := (i, ((bsel b S1 S2, bra_pt x b), (m.1, m)))]> Ξ1
  | EvOffer i (SLink os) =>
      ∃ o1 o2, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧ hlinkok i o1 o2 Ξ ∧ Ξ' = delete o1 (delete o2 Ξ)
  end.

(** The channels the ghost step may touch after an event: none after an
    offer or a link, the restricted channels after the event otherwise. *)
Definition cghost (C : gset chan) (ev : event) : gset chan :=
  match ev with
  | EvOffer _ _ | EvSolo _ (LSess (SLink _)) _ => ∅
  | _ => cpost C ev
  end.

(** The update of an event: its own update, then the ghost step. *)
Definition hnext (C : gset chan) (ev : event) (Ξ Ξ' : held) : Prop :=
  ∃ Ξ0, hstep C ev Ξ Ξ0 ∧ hghost (cghost C ev) Ξ0 Ξ'.

(** Whether an end is idle is decided by the head of its unfolding. *)
Global Instance idle_dec S : Decision (idle S).
Proof. unfold idle. destruct (unfoldS S); first [left; reflexivity|right; discriminate]. Defined.

(** The channels K become restricted: an idle end leaves Ξ, any other
    entry forgets its protocol. *)
Definition hforget (K : gset chan) (Ξ : held) : held :=
  map_imap (λ (o : cend) (he : hentry),
    if decide (ech o ∈ K) then (if decide (idle he.2.1.1) then None
                                else Some (he.1, ((sres, he.2.1.2), he.2.2)))
    else Some he) Ξ.

(** The largest decrement of i outside X: every non-idle end of i other
    than those of X loses exactly one unit. *)
Definition fpred (a : fuel) : fuel := match a with Some k => Some (k - 1) | None => None end.

Definition hlmax (i : nat) (X : gset cend) (Ξ : held) : held :=
  map_imap (λ o he, Some (if decide (he.1 = i ∧ o ∉ X ∧ ¬ idle he.2.1.1)
                          then (i, (he.2.1, (fpred he.2.2.1, he.2.2.2))) else he)) Ξ.

(** i can pay its decrement outside X. *)
Definition hpay (i : nat) (X : gset cend) (Ξ : held) : Prop :=
  ∀ o en, Ξ !! o = Some (i, en) → o ∉ X → ¬ idle en.1.1 → ∃ a1, flt a1 en.2.1.

(** An offered receive on o by i with arriving entries Ψin: the decrement
    of i (one unit off each other non-idle end, the receiver's choice and
    not the environment's, X10), o at its next protocol and point back at
    its tickets, and the arrivals held by i. The channels K that the
    receive closes become restricted ([hforget]). *)
Definition hrecv (K : gset chan) (i : nat) (o : cend) (Ψin : menv) (Ξ Ξ' : held) : Prop :=
  ∃ S0 x a m ξ U S Ξ1, Ξ !! o = Some (i, ((S0, x), (a, m))) ∧ unfoldS S0 = SSeq (SRcv ξ U) S ∧
    hlow i {[o]} Ξ Ξ1 ∧ Ξ1 = hlmax i {[o]} Ξ ∧
    Ξ' = hforget K (<[o := (i, ((S, x⁺), (m.1, m)))]> Ξ1 ∪ ((λ en, (i, en)) <$> Ψin)).

(** The payload environment of an offered send: exactly the ends of the
    value, each held end of the sender at its point and tickets, a
    non-idle one at a lower credit, an idle one within its tickets. An
    interface end keeps its protocol, a restricted one takes a chosen
    protocol. A released end of the value is not held and is not read. *)
Definition hsend_out (C : gset chan) (i : nat) (Ξ : held) (Ψout : menv) : Prop :=
  ∀ e en, Ξ !! e = Some (i, en) → e ∈ dom Ψout →
    ∃ S a', Ψout !! e = Some ((S, en.1.2), (a', en.2.2)) ∧
      (ech e ∉ C → S = en.1.1) ∧
      (idle en.1.1 ∧ fle a' en.2.2.1 ∨ flt a' en.2.1).

(** *** P-Ready over Ξ: a thread whose redex is on o, holding a non-idle
    e at x, has pt(o) ≺ x‾. A link redex compares no points. *)
Definition hready (W : world) (q : config) (Ξ : held) : Prop :=
  ∀ s o, waits q s o → ¬ link_at q s →
    ∀ e en, Ξ !! e = Some (s, en) → e ≠ o → ¬ idle en.1.1 →
      W ⊢ hpt Ξ o ≺ (en.1.2)‾.

(** The points after a τ step may be chosen again: Ξ' is Ξ with other
    points on ends of restricted channels of q, each end keeping its
    holder, protocol, credit and tickets, and the end a thread waits on
    keeping its point or taking one below it in W. The dual points of a
    restricted channel are tied by P-Held at q ([hk_dual]). The identity
    is a re-choice ([hrepoint_refl]). *)
Definition hrepoint_at (W : world) (q : config) (o : cend) (he he' : hentry) : Prop :=
  he.1 = he'.1 ∧ he.2.1.1 = he'.2.1.1 ∧ he.2.2 = he'.2.2 ∧
  (ech o ∉ q.1 → he.2.1.2 = he'.2.1.2) ∧
  (∀ s, waits q s o → w_le W he'.2.1.2 he.2.1.2).

Definition hrepoint (W : world) (q : config) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧ ∀ o he he', Ξ !! o = Some he → Ξ' !! o = Some he' → hrepoint_at W q o he he'.

Lemma hrepoint_refl W q Ξ : hrepoint W q Ξ Ξ.
Proof.
  split; [done|]. intros o he he' H H'. rewrite H in H'. injection H' as <-.
  split_and!; [done..|]. intros s _. by left.
Qed.

(** A τ step to q': the same interface at mode None, the update and a
    re-choice of points in W at mode [Some μ]. *)
Definition htau (cm : option mode) (W : world) (ev : event) (q q' : config) (Ξ Ξ' : held) : Prop :=
  match cm with
  | None => mproj (hifc q'.1 Ξ') = mproj (hifc q.1 Ξ)
  | Some _ => ∃ Ξ0, hnext q.1 ev Ξ Ξ0 ∧ hrepoint W q' Ξ0 Ξ'
  end.

(** An update with the identity re-choice is a τ step at mode [Some μ]. *)
Lemma htau_some μ W ev q q' Ξ Ξ' : hnext q.1 ev Ξ Ξ' → htau (Some μ) W ev q q' Ξ Ξ'.
Proof. intros H. exists Ξ'. split; [done|apply hrepoint_refl]. Qed.

(** Without restricted ends a re-choice is the identity. *)
Lemma hrepoint_id W q Ξ Ξ' : hrepoint W q Ξ Ξ' → (∀ o, o ∈ dom Ξ → ech o ∉ q.1) → Ξ' = Ξ.
Proof.
  intros [Hd H] Hc. apply map_eq. intros o.
  destruct (Ξ !! o) as [he|] eqn:Ho.
  - assert (o ∈ dom Ξ') as Ho' by (rewrite Hd; by eapply elem_of_dom_2).
    apply elem_of_dom in Ho' as [he' Ho']. rewrite Ho'.
    destruct (H o he he' Ho Ho') as (E1 & E2 & E3 & E4 & _).
    specialize (E4 (Hc o ltac:(by eapply elem_of_dom_2))).
    destruct he as [i [[S x] fm]], he' as [i' [[S' x'] fm']]. simpl in *. by subst.
  - apply not_elem_of_dom. rewrite Hd. by apply not_elem_of_dom.
Qed.

Abbreviation mprel := (world → held → ty → config → Prop).

Definition mat_cost_P (n : Ix) (c : nat) (Pl : Ix → mprel) (X : mprel)
    (W : world) (Ξ : held) (T : ty) (q : config) : Prop :=
  (c = 0 → X W Ξ T q) ∧ (c ≠ 0 → ∀ j, ole (oadd j c) n → Pl j W Ξ T q).

(** The entries of the two ends of a channel: their tickets within both bounds, and
    their protocols dual up to ⊑ with annotations (as the soup pairs the
    two ends of an internal channel). *)
Definition mpair (en en' : mentry) : Prop := tpair en.2.2 en'.2.2 ∧ ssub (dual en.1.1) en'.1.1.

(** Q-Recv at mode [Some μ]: an arriving end whose dual end the receiver
    holds makes a pair with it. *)
Definition mpairi (en en' : mentry) : Prop := mpair en en' ∨ (idle en.1.1 ∧ idle en'.1.1).

Definition mrecv_ok (Ψ Ψin : menv) : Prop :=
  ∀ o en en', Ψin !! o = Some en → (Ψ ∪ Ψin) !! edual o = Some en' → mpairi en en'.

(** Every counter is at most its tickets. Q-Recv receives only
    environments of this kind. *)
Definition mwf (Ψ : menv) : Prop := ∀ o en, Ψ !! o = Some en → fle en.2.1 en.2.2.1.

Section mpbodies.
  Context (κ : ctable) (cm : option mode).

  Section mqobligations.
    Context (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel) (VN : mvrel) (X : mprel)
      (W : world) (Ξ : held) (T : ty) (q : config).

    Definition mq_tau (ev : event) (q' : config) : Prop :=
      q'.1 ## chans_of (mproj (hifc q.1 Ξ)) → ∃ W' Ξ', W ⊑ W' ∧
        htau cm W' ev q q' Ξ Ξ' ∧ mat_cost_P n (ev_cost κ ev) Pl X W' Ξ' T q'.

    Definition mq_send (i : nat) (o : cend) (w : expr) (q' : config) : Prop :=
      ∃ S0 x fm m U S Ψv Ψr Θe Σe Ψout Ξ', hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧
        unfoldS S0 = SSeq (SSnd m U) S ∧
        Ψv ##ₘ Ψr ∧ delete o (hifc q.1 Ξ) = Ψv ∪ Ψr ∧
        (∀ o', o' ∈ dom Θe → ech o' ∈ q.1) ∧
        ifc_send (mproj (hifc q.1 Ξ)) Σe Θe ∧
        mproj Ψout = (mproj Ψv) ∪ Θe ∧
        mproj (hifc (sscope (q.1, q'.2) Θe).1 Ξ') = <[o := (S, x⁺)]> (mproj Ψr ∪ Σe) ∧
        cnt cm (λ _, hsend_out q.1 i Ξ Ψout ∧ hsnd q.1 (dom Ψout) i o Ξ Ξ' ∧
          (∀ e S y S' y', Θe !! e = Some (S, y) → (Σe ∪ Θe) !! edual e = Some (S', y') → ssub (dual S) S') ∧
          (∀ e en en', ech e ∈ q.1 → e ∈ dom Ξ → Ψout !! e = Some en → (hview Ξ' ∪ Ψout) !! edual e = Some en' →
            tpair en.2.2 en'.2.2) ∧
          (∀ e en, ech e ∈ q.1 → e ∉ dom Ξ → Ψout !! e = Some en → fle en.2.1 en.2.2.1 ∧ is_Some en.2.2.1) ∧
          ∀ e en, ech e ∈ q.1 → e ∉ dom Ξ → Ψout !! e = Some en → idle en.1.1 ∨
            ∀ en', (hview Ξ' ∪ Ψout) !! edual e = Some en' → tpair en.2.2 en'.2.2) ∧
        mat_cost_V n (c_give κ) Vl VN W Ψout (payload_at m U x) w ∧
        mat_cost_P n (c_give κ) Pl X W Ξ' T (sscope (q.1, q'.2) Θe).

    Definition mq_recv (i : nat) (o : cend) (w : expr) (q' : config) : Prop :=
      ∃ S0 x fm m U S, hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
        cnt cm (λ _, ∃ Ξ1, hlow i {[o]} Ξ Ξ1) ∧
        ∀ j Ψin Ξ' K, ole (oadd j (c_take κ)) n → set_map ech (dom Ψin) ## q.1 →
          ifc_recv (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin) K →
          mproj (hifc (q'.1 ∪ K) Ξ') =
            recv_env (<[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) (mproj Ψin) →
          cnt cm (λ _, mwf Ψin ∧ (∀ o' en, Ψin !! o' = Some en → is_Some en.2.2.1) ∧
                       mrecv_ok (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (hview Ξ)) Ψin ∧
                       hrecv K i o Ψin Ξ Ξ') →
          Vl j W Ψin (payload_at m U x) w →
          Pl j W Ξ' T (q'.1 ∪ K, q'.2).

    Definition mq_close (i : nat) (o : cend) (q' : config) : Prop :=
      ∃ S0 x fm Ξ', hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd ∧
        mproj (hifc q'.1 Ξ') = delete o (mproj (hifc q.1 Ξ)) ∧
        cnt cm (λ _, hnext q.1 (EvOffer i (SClose o)) Ξ Ξ') ∧
        mat_cost_P n (c_give κ) Pl X W Ξ' T q'.

    Definition mq_select (i : nat) (o : cend) (b : bool) (q' : config) : Prop :=
      ∃ S0 x fm S1 S2 Ξ', hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2 ∧
        mproj (hifc q'.1 Ξ') = <[o := (bsel b S1 S2, sel_pt x b)]> (mproj (hifc q.1 Ξ)) ∧
        cnt cm (λ _, hnext q.1 (EvOffer i (SSel o b)) Ξ Ξ') ∧
        mat_cost_P n (c_give κ) Pl X W Ξ' T q'.

    Definition mq_branch (i : nat) (o : cend) (b : bool) (q' : config) : Prop :=
      ∃ S0 x fm S1 S2 Ξ', hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2 ∧
        mproj (hifc q'.1 Ξ') = <[o := (bsel b S1 S2, bra_pt x b)]> (mproj (hifc q.1 Ξ)) ∧
        cnt cm (λ _, hnext q.1 (EvOffer i (SBra o b)) Ξ Ξ') ∧
        mat_cost_P n (c_take κ) Pl X W Ξ' T q'.

    Definition mq_link (i : nat) (os : gset cend) (q' : config) : Prop :=
      ∃ o1 o2 S1 S2 x fm1 fm2 Ξ', os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
        hifc q.1 Ξ !! o1 = Some ((S1, x), fm1) ∧ hifc q.1 Ξ !! o2 = Some ((S2, x‾), fm2) ∧ ldual S1 S2 ∧
        mproj (hifc q'.1 Ξ') = delete o1 (delete o2 (mproj (hifc q.1 Ξ))) ∧
        cnt cm (λ _, hnext q.1 (EvOffer i (SLink os)) Ξ Ξ') ∧
        mat_cost_P n (c_link κ) Pl X W Ξ' T q'.

    (** Q-Discard: an interface end at Skip leaves the interface, and the
        other end of a released restricted channel may join it at Skip. *)
    Definition mq_discard (i : nat) (o : cend) (q' : config) : Prop :=
      (ech o ∈ q.1 ∨ ∃ S0 x fm, hifc q.1 Ξ !! o = Some ((S0, x), fm) ∧ idle S0) ∧
      ∃ Ξ', dis_env q.1 o (λ sx : sty * point, idle sx.1) (mproj (hifc q.1 Ξ)) (mproj (hifc q'.1 Ξ')) ∧
        cnt cm (λ _, hnext q.1 (EvSolo i (LDiscard o) PickNone) Ξ Ξ') ∧
        mat_cost_P n (c_link κ) Pl X W Ξ' T q'.

    Definition MPsteps : Prop :=
      (∀ ev q', istep q ev q' → ev_tau ev → ¬ ev_dis ev → mq_tau ev q') ∧  (* Q-Tau *)
      (∀ i o w q', istep q (EvOffer i (SSend o w)) q' → mq_send i o w q') ∧   (* Q-Send *)
      (∀ i o w q', istep q (EvOffer i (SRecv o w)) q' → mq_recv i o w q') ∧   (* Q-Recv *)
      (∀ i o q', istep q (EvOffer i (SClose o)) q' → mq_close i o q') ∧      (* Q-Close *)
      (∀ i o b q', istep q (EvOffer i (SSel o b)) q' → mq_select i o b q') ∧ (* Q-Select *)
      (∀ i o b q', istep q (EvOffer i (SBra o b)) q' → mq_branch i o b q') ∧ (* Q-Branch *)
      (∀ i os q', istep q (EvOffer i (SLink os)) q' → mq_link i os q') ∧    (* Q-Link *)
      (∀ i o q', istep q (EvSolo i (LDiscard o) PickNone) q' → mq_discard i o q').  (* Q-Discard *)
  End mqobligations.

  Definition MPclauses (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel) (VN : mvrel) (X : mprel)
      (W1 : world) (Ξ : held) (T : ty) (q : config) : Prop :=
    (pirred (erase q) → ∃ v E, erase q = (∅, {[+ v +]} ⊎ E) ∧ VN W1 (hifc q.1 Ξ) T v ∧  (* P-Stop *)
                             ∀ e, e ∈ E → e = EUnit) ∧
    (¬ pirred (erase q) → ready _ W1(mproj (hifc q.1 Ξ), erase q) ∧              (* P-Ready *)
                          cnt cm (λ _, hready W1 q Ξ)) ∧
    cnt cm (λ _, hok T q Ξ) ∧                                                (* P-Held *)
    MPsteps n Vl Pl VN X W1 Ξ T q.                                             (* P-Step *)

  (** One unfolding of P at level n, in two cases next to P-Held, which
      reads no world. *)
  Definition MPbody (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel) (VN : mvrel) (X : mprel)
      (W : world) (Ξ : held) (T : ty) (q : config) : Prop :=
    cnt cm (λ _, hok T q Ξ) ∧                                                (* P-Held *)
    (pirred (erase q) → ∃ v E, erase q = (∅, {[+ v +]} ⊎ E) ∧ VN W (hifc q.1 Ξ) T v ∧  (* P-Stop *)
                             ∀ e, e ∈ E → e = EUnit) ∧
    (¬ pirred (erase q) → ∀ W1, W ⊑ W1 →
       (ready _ W1(mproj (hifc q.1 Ξ), erase q) ∧ cnt cm (λ _, hready W1 q Ξ)) ∧  (* P-Ready *)
       MPsteps n Vl Pl VN X W1 Ξ T q).                                         (* P-Step *)

  Inductive MPind (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel) (VN : mvrel) : mprel :=
    | MPIntro W Ξ T q :
        MPbody n Vl Pl VN (MPind n Vl Pl VN) W Ξ T q → MPind n Vl Pl VN W Ξ T q.

  Definition MPtop (n : Ix) (Vl : Ix → mvrel) (Pl : Ix → mprel) (VN : mvrel) : mprel :=
    λ W Ξ T q, olt ozero n → MPind n Vl Pl VN W Ξ T q.
End mpbodies.

(** ** The fixpoint *)

Inductive marg :=
  | MAV (cm : option mode) (W : world) (Ψ : menv) (T : ty) (v : expr)
  | MAE (cm : option mode) (W : world) (Ψ : menv) (T : ty) (F : gset point) (d : fuel) (e : expr)
  | MAP (cm : option mode) (W : world) (Ξ : held) (T : ty) (q : config)
  | MAR (W : world) (Σ : senv) (T : ty) (p : proc).

Definition rV (R : Ix → marg → Prop) (cm : option mode) (j : Ix) : mvrel :=
  λ W Ψ T v, R j (MAV cm W Ψ T v).
Definition rE (R : Ix → marg → Prop) (cm : option mode) (j : Ix) : merel :=
  λ W Ψ T F d e, R j (MAE cm W Ψ T F d e).
Definition rP (R : Ix → marg → Prop) (cm : option mode) (j : Ix) : mprel :=
  λ W Ξ T q, R j (MAP cm W Ξ T q).
Definition rR (R : Ix → marg → Prop) (j : Ix) : prel :=
  λ W Σ T p, R j (MAR W Σ T p).

Section mfix.
  Context (κ : ctable).

  (** One level from the levels below it. P reads V at its own mode. The
      relation of deadlock freedom on soups, [MAR], reads V at mode None
      (the counter-free clauses of [Ptop]). *)
  Definition mk_marg (R : Ix → marg → Prop) (n : Ix) (a : marg) : Prop :=
    match a with
    | MAV cm W Ψ T v => MVtop κ cm n (rV R cm) (rE R cm) W Ψ T v
    | MAE cm W Ψ T F d e =>
        MEind κ cm n (rV R cm) (rE R cm) (MVtop κ cm n (rV R cm) (rE R cm)) W Ψ T F d e
    | MAP cm W Ξ T q =>
        MPtop κ cm n (rV R cm) (rP R cm) (MVtop κ cm n (rV R cm) (rE R cm)) W Ξ T q
    | MAR W Σ T p =>
        Ptop κ n (λ j W Θ T v, rV R None j W (mlift Θ) T v) (rR R)
          (λ W Θ T v, MVtop κ None n (rV R None) (rE R None) W (mlift Θ) T v) W Σ T p
    end.

  Definition MRelA : Ix → marg → Prop := osfix mk_marg.
End mfix.

Definition Vm (κ : ctable) (cm : option mode) (n : Ix) : mvrel := rV (MRelA κ) cm n.
Definition Em (κ : ctable) (cm : option mode) (n : Ix) : merel := rE (MRelA κ) cm n.

(** The relation of deadlock freedom and of liveness is the mode None,
    at counters and tickets ∞ and frame ∞. On processes it is read over
    a soup and an interface Σ ([Prel]); P at mode None over a
    configuration and held ends is [Prel] at the erasure and the
    protocols and points of the interface ([Pm_none_rel]). *)
Definition Vrel (κ : ctable) (n : Ix) : vrel := λ W Θ T v, Vm κ None n W (mlift Θ) T v.
Definition Erel (κ : ctable) (n : Ix) : erel := λ W Θ T F e, Em κ None n W (mlift Θ) T F None e.
Definition Pm (κ : ctable) (cm : option mode) (n : Ix) : mprel := rP (MRelA κ) cm n.
Definition Prel (κ : ctable) (n : Ix) : prel := rR (MRelA κ) n.

(** ** Facts about the one environment *)

Section menv_facts.
  Implicit Types (Ψ : menv) (Θ : senv).

  Lemma lookup_mproj Ψ o : mproj Ψ !! o = fst <$> Ψ !! o.
  Proof. unfold mproj. by rewrite lookup_fmap. Qed.

  Lemma lookup_mproj_Some Ψ o sx : mproj Ψ !! o = Some sx ↔ ∃ fm, Ψ !! o = Some (sx, fm).
  Proof.
    rewrite lookup_mproj. split.
    - intros (en & Hen & ->)%fmap_Some. exists en.2. by destruct en.
    - intros (fm & H). by rewrite H.
  Qed.

  Lemma dom_mproj Ψ : dom (mproj Ψ) = dom Ψ.
  Proof. apply dom_fmap_L. Qed.

  Lemma dom_mlift Θ : dom (mlift Θ) = dom Θ.
  Proof. apply dom_fmap_L. Qed.

  Lemma mproj_mlift Θ : mproj (mlift Θ) = Θ.
  Proof. apply map_eq. intros o. unfold mproj, mlift. rewrite !lookup_fmap. by destruct (Θ !! o). Qed.

  Lemma mproj_empty : mproj ∅ = ∅.
  Proof. apply fmap_empty. Qed.

  Lemma mlift_empty : mlift ∅ = ∅.
  Proof. apply fmap_empty. Qed.

  Lemma mproj_empty_iff Ψ : mproj Ψ = ∅ ↔ Ψ = ∅.
  Proof. apply fmap_empty_iff. Qed.

  Lemma mlift_empty_iff Θ : mlift Θ = ∅ ↔ Θ = ∅.
  Proof. apply fmap_empty_iff. Qed.

  Lemma mproj_union Ψ1 Ψ2 : mproj (Ψ1 ∪ Ψ2) = mproj Ψ1 ∪ mproj Ψ2.
  Proof. apply map_fmap_union. Qed.

  Lemma mlift_union Θ1 Θ2 : mlift (Θ1 ∪ Θ2) = mlift Θ1 ∪ mlift Θ2.
  Proof. apply map_fmap_union. Qed.

  Lemma mproj_delete Ψ o : mproj (delete o Ψ) = delete o (mproj Ψ).
  Proof. apply fmap_delete. Qed.

  Lemma mproj_insert Ψ o en : mproj (<[o := en]> Ψ) = <[o := en.1]> (mproj Ψ).
  Proof. unfold mproj. by rewrite fmap_insert. Qed.

  Lemma mproj_singleton o en : mproj {[o := en]} = {[o := en.1]}.
  Proof. unfold mproj. by rewrite map_fmap_singleton. Qed.

  Lemma mlift_singleton o sx : mlift {[o := sx]} = {[o := (sx, (None, tinf))]}.
  Proof. unfold mlift. by rewrite map_fmap_singleton. Qed.

  Lemma mproj_mtick Ψ : mproj (mtick Ψ) = mproj Ψ.
  Proof. unfold mproj, mtick. rewrite <-map_fmap_compose. apply map_fmap_ext. by intros o [] _. Qed.

  Lemma dom_mtick Ψ : dom (mtick Ψ) = dom Ψ.
  Proof. apply dom_fmap_L. Qed.

  Lemma mproj_mnew c S x m1 m2 Ψ : mproj (mnew c S x m1 m2 Ψ) = new_env c S x (mproj Ψ).
  Proof. unfold mnew, new_env. by rewrite !mproj_insert. Qed.

  Lemma mdisj Ψ1 Ψ2 : Ψ1 ##ₘ Ψ2 ↔ mproj Ψ1 ##ₘ mproj Ψ2.
  Proof. rewrite !map_disjoint_dom, !dom_mproj. done. Qed.

  Lemma mdisj_lift Ψ Θ : Ψ ##ₘ mlift Θ ↔ mproj Ψ ##ₘ Θ.
  Proof. by rewrite mdisj, mproj_mlift. Qed.

  Lemma mproj_singleton_inv Ψ o sx : mproj Ψ = {[o := sx]} → ∃ fm, Ψ = {[o := (sx, fm)]}.
  Proof.
    intros H. destruct (map_fmap_singleton_inv _ _ _ _ H) as ([sx' fm] & -> & ->). by exists fm.
  Qed.

  (** A split of the protocols and points is a split of the environment. *)
  Lemma msplit Ψ Θ1 Θ2 :
    Θ1 ##ₘ Θ2 → mproj Ψ = Θ1 ∪ Θ2 →
    ∃ Ψ1 Ψ2, Ψ = Ψ1 ∪ Ψ2 ∧ Ψ1 ##ₘ Ψ2 ∧ mproj Ψ1 = Θ1 ∧ mproj Ψ2 = Θ2.
  Proof.
    intros Hd HΨ.
    exists (filter (λ kv : cend * mentry, kv.1 ∈ dom Θ1) Ψ), (filter (λ kv : cend * mentry, kv.1 ∉ dom Θ1) Ψ).
    split; [symmetry; apply map_filter_union_complement|].
    split; [apply map_disjoint_filter_complement|].
    split; apply map_eq; intros o; rewrite !lookup_mproj, map_lookup_filter.
    - destruct (Ψ !! o) as [en|] eqn:E; simpl.
      + assert ((Θ1 ∪ Θ2) !! o = Some en.1) as HΘ by (by rewrite <-HΨ, lookup_mproj, E).
        destruct (decide (o ∈ dom Θ1)) as [Ho|Ho].
        * rewrite option_guard_True by done. simpl.
          apply elem_of_dom in Ho as [y Hy]. rewrite (lookup_union_Some_l _ _ _ _ Hy) in HΘ.
          by rewrite Hy.
        * rewrite option_guard_False by done. symmetry. by apply not_elem_of_dom.
      + assert ((Θ1 ∪ Θ2) !! o = None) as HΘ by (by rewrite <-HΨ, lookup_mproj, E).
        apply lookup_union_None in HΘ as [-> _]. done.
    - destruct (Ψ !! o) as [en|] eqn:E; simpl.
      + assert ((Θ1 ∪ Θ2) !! o = Some en.1) as HΘ by (by rewrite <-HΨ, lookup_mproj, E).
        destruct (decide (o ∈ dom Θ1)) as [Ho|Ho].
        * rewrite option_guard_False by (simpl; tauto). symmetry.
          apply elem_of_dom in Ho as [y Hy]. by eapply map_disjoint_Some_l.
        * rewrite option_guard_True by done. simpl.
          apply not_elem_of_dom in Ho. by rewrite lookup_union_r in HΘ.
      + assert ((Θ1 ∪ Θ2) !! o = None) as HΘ by (by rewrite <-HΨ, lookup_mproj, E).
        apply lookup_union_None in HΘ as [_ ->]. done.
  Qed.

  (** Two environments with the same protocols and points split alike. *)
  Lemma msplit_same Ψ Ψ' Ψ1 Ψ2 :
    mproj Ψ = mproj Ψ' → Ψ = Ψ1 ∪ Ψ2 → Ψ1 ##ₘ Ψ2 →
    ∃ Ψ1' Ψ2', Ψ' = Ψ1' ∪ Ψ2' ∧ Ψ1' ##ₘ Ψ2' ∧ mproj Ψ1' = mproj Ψ1 ∧ mproj Ψ2' = mproj Ψ2.
  Proof.
    intros HΨ -> Hd. apply msplit; [by apply mdisj|]. by rewrite <-HΨ, mproj_union.
  Qed.

  (** A filter that reads the protocols and points commutes with the
      projection. *)
  Lemma mproj_filter (P : cend * mentry → Prop) (Q : cend * (sty * point) → Prop)
      `{∀ x, Decision (P x)} `{∀ x, Decision (Q x)} Ψ :
    (∀ o en, P (o, en) ↔ Q (o, en.1)) → mproj (filter P Ψ) = filter Q (mproj Ψ).
  Proof.
    intros HPQ. unfold mproj. rewrite map_filter_fmap. f_equal.
    apply map_filter_ext. intros o en _. simpl. apply HPQ.
  Qed.

  (** *** Held ends *)

  Lemma lookup_hview (Ξ : held) o : hview Ξ !! o = snd <$> Ξ !! o.
  Proof. unfold hview. by rewrite lookup_fmap. Qed.

  Lemma dom_hview (Ξ : held) : dom (hview Ξ) = dom Ξ.
  Proof. apply dom_fmap_L. Qed.

  Lemma lookup_hifc_Some C (Ξ : held) o en :
    hifc C Ξ !! o = Some en ↔ ech o ∉ C ∧ ∃ i, Ξ !! o = Some (i, en).
  Proof.
    unfold hifc. rewrite map_lookup_filter_Some, lookup_hview. simpl. split.
    - intros [(he & Hhe & ->)%fmap_Some Hc]. split; [done|]. exists he.1. by destruct he.
    - intros [Hc (i & Hi)]. rewrite Hi. by split.
  Qed.

  Lemma lookup_hifc_None C (Ξ : held) o :
    hifc C Ξ !! o = None ↔ ech o ∈ C ∨ Ξ !! o = None.
  Proof.
    unfold hifc. rewrite map_lookup_filter_None, lookup_hview. simpl.
    destruct (Ξ !! o) as [he|] eqn:E; simpl.
    - split.
      + intros [H|H]; [done|]. left. destruct (decide (ech o ∈ C)) as [Hc|Hc]; [done|].
        exfalso. exact (H he.2 eq_refl Hc).
      + intros [H|H]; [|done]. right. intros x _ Hn. exact (Hn H).
    - split; intros _; [by right|by left].
  Qed.

  Lemma lookup_hifc C (Ξ : held) o : ech o ∉ C → hifc C Ξ !! o = snd <$> Ξ !! o.
  Proof.
    intros Hc. destruct (Ξ !! o) as [[i en]|] eqn:E; simpl.
    - apply lookup_hifc_Some. eauto.
    - apply lookup_hifc_None. by right.
  Qed.

  Lemma dom_hifc C (Ξ : held) o : o ∈ dom (hifc C Ξ) ↔ ech o ∉ C ∧ o ∈ dom Ξ.
  Proof.
    rewrite !elem_of_dom. split.
    - intros [en (Hc & i & Hi)%lookup_hifc_Some]. split; [done|]. by eexists.
    - intros [Hc [[i en] Hi]]. exists en. apply lookup_hifc_Some. eauto.
  Qed.

  Lemma hifc_empty C : hifc C ∅ = ∅.
  Proof. unfold hifc, hview. by rewrite fmap_empty, map_filter_empty. Qed.
End menv_facts.

(** The held ends of an interface Θ, all held by thread 0. *)
Definition hlift (Θ : senv) : held := (λ en, (0, en)) <$> mlift Θ.

Section held_facts.
  Implicit Types (Ξ : held) (Θ : senv).

  Lemma hview_hlift Θ : hview (hlift Θ) = mlift Θ.
  Proof.
    unfold hview, hlift. rewrite <-map_fmap_compose. apply map_eq. intros o.
    rewrite lookup_fmap. by destruct (mlift Θ !! o).
  Qed.

  Lemma hifc_hlift C Θ : C ## chans_of Θ → hifc C (hlift Θ) = mlift Θ.
  Proof.
    intros HC. unfold hifc. rewrite hview_hlift. apply map_filter_id.
    intros o en Ho. simpl. intros Hin. assert (o ∈ dom Θ) as Hd.
    { rewrite <-dom_mlift. by apply elem_of_dom_2 in Ho. }
    apply (HC (ech o)); [done|]. unfold chans_of. by apply elem_of_map_2.
  Qed.

  Lemma mproj_hifc_hlift C Θ : C ## chans_of Θ → mproj (hifc C (hlift Θ)) = Θ.
  Proof. intros HC. by rewrite hifc_hlift, mproj_mlift. Qed.

  (** The interface avoids the restricted channels. *)
  Lemma hifc_chans C Ξ : C ## chans_of (mproj (hifc C Ξ)).
  Proof.
    intros c Hc Hc'. unfold chans_of in Hc'. apply elem_of_map in Hc' as (o & -> & Ho).
    rewrite dom_mproj in Ho. apply dom_hifc in Ho as [Ho _]. done.
  Qed.
End held_facts.

(** ** Notations (Appendix A) *)

Notation "v ∈ V[ κ ]^ W '_' n ⟦ Θ ⊢ T ⟧" := (Vrel κ n W Θ T v)
  (at level 70, W at level 0, n at level 0, Θ at level 60,
   format "v  ∈  V[ κ ]^ W  '_'  n ⟦ Θ  ⊢  T ⟧").
Notation "e ∈ E[ κ ]^ W '_' n ⟦ Θ ⊢ T ⟧^ F" := (Erel κ n W Θ T F e)
  (at level 70, W at level 0, n at level 0, F at level 0, Θ at level 60,
   format "e  ∈  E[ κ ]^ W  '_'  n ⟦ Θ  ⊢  T ⟧^ F").
Notation "p ∈ P[ κ ]^ W '_' n ⟦ Σ ⊢ T ⟧" := (Prel κ n W Σ T p)
  (at level 70, W at level 0, n at level 0, Σ at level 60,
   format "p  ∈  P[ κ ]^ W  '_'  n ⟦ Σ  ⊢  T ⟧").

(** κ_DF is omitted. *)
Notation "v ∈ V^ W '_' n ⟦ Θ ⊢ T ⟧" := (Vrel κ_DF n W Θ T v)
  (at level 70, W at level 0, n at level 0, Θ at level 60,
   format "v  ∈  V^ W  '_'  n ⟦ Θ  ⊢  T ⟧").
Notation "e ∈ E^ W '_' n ⟦ Θ ⊢ T ⟧^ F" := (Erel κ_DF n W Θ T F e)
  (at level 70, W at level 0, n at level 0, F at level 0, Θ at level 60,
   format "e  ∈  E^ W  '_'  n ⟦ Θ  ⊢  T ⟧^ F").
Notation "p ∈ P^ W '_' n ⟦ Σ ⊢ T ⟧" := (Prel κ_DF n W Σ T p)
  (at level 70, W at level 0, n at level 0, Σ at level 60,
   format "p  ∈  P^ W  '_'  n ⟦ Σ  ⊢  T ⟧").

(** ** Maps of one unfolding in the fixpoint of the one relation *)

Section mmaps.
  Context (κ : ctable) (cm : option mode).

  Definition MVarr_mapB n Vl El VNa (B1 B2 : Ix → world → menv → gset point → expr → Prop)
      (f : ∀ j W Ψ F e, B1 j W Ψ F e → B2 j W Ψ F e) T1 U ub lb c a W Ψ v :
    MVarr κ cm n Vl El VNa B1 T1 U ub lb c a W Ψ v → MVarr κ cm n Vl El VNa B2 T1 U ub lb c a W Ψ v.
  Proof.
    intros (e & Hv & Hlb & Hc & H). exists e. split; [exact Hv|].
    split; [exact Hlb|]. split; [exact Hc|].
    intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc'. destruct (H W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc') as [H1 H2].
    split; [exact H1|]. intros Hjn Hw. exact (f _ _ _ _ _ (H2 Hjn Hw)).
  Defined.

  Definition mat_cost_E_map n c El (X1 X2 : merel) W Ψ T F d e
      (f : X1 W Ψ T F d e → X2 W Ψ T F d e) :
    mat_cost_E n c El X1 W Ψ T F d e → mat_cost_E n c El X2 W Ψ T F d e.
  Proof. intros [H1 H2]. split; [intros Hc; exact (f (H1 Hc))|exact H2]. Defined.

  Definition MEsteps_mapX n Vl El VN (X1 X2 : merel)
      (f : ∀ W Ψ T F d e, X1 W Ψ T F d e → X2 W Ψ T F d e) W Ψ T F d e :
    MEsteps κ cm n Vl El VN X1 W Ψ T F d e → MEsteps κ cm n Vl El VN X2 W Ψ T F d e.
  Proof.
    intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    split; [intros e' Hs; exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) (H1 e' Hs))|].
    split.
    { intros e' Hs. destruct (H3 e' Hs) as [A1 A2]. split; [exact A1|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A2). }
    split.
    { intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & m1 & m2 & HW & Hm & HS).
      exists S, π, W', m1, m2. split; [exact HW|]. split; [exact Hm|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) HS). }
    split.
    { intros v e' Hs. destruct (H4 v e' Hs) as (ΨM & Ψr & A1 & A2 & A4 & A5).
      exists ΨM, Ψr. split; [exact A1|]. split; [exact A2|].
      split; [exact (MVarr_mapB _ _ _ _ _ _ (λ _ W Ψ F e, f W Ψ TUnit F None e) _ _ _ _ _ _ _ _ _ A4)|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A5). }
    split.
    { intros o w e' Hs.
      destruct (H5 o w e' Hs) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & Hbe & A2 & A3 & A4 & A5 & A6 & A7).
      exists S0, x, fm, m, U, S, ΨM, Ψr. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|].
      split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A7). }
    split; [exact H6|].
    split.
    { intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & fm & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|]. split; [exact A2'|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A3). }
    split.
    { intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|]. split; [exact A2'|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A3). }
    split.
    { intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split; [exact A1|]. split; [exact Hbe|]. split; [exact A2|]. split; [exact A2'|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A3). }
    split.
    { intros os e' Hs.
      destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      exists o1, o2, S1, S2, x, fm1, fm2. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      split; [exact A4|]. split; [exact A5|]. split; [exact A5'|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A6). }
    { intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & fm & A1 & A2 & A3).
      exists S0, x, fm. split; [exact A1|]. split; [exact A2|].
      exact (mat_cost_E_map _ _ _ _ _ _ _ _ _ _ _ (f _ _ _ _ _ _) A3). }
  Defined.

  Definition MEbody_mapX n Vl El VN (X1 X2 : merel)
      (f : ∀ W Ψ T F d e, X1 W Ψ T F d e → X2 W Ψ T F d e) W Ψ T F d e :
    MEbody κ cm n Vl El VN X1 W Ψ T F d e → MEbody κ cm n Vl El VN X2 W Ψ T F d e.
  Proof.
    intros [A B]. split; [exact A|]. intros Hni W1 HW.
    exact (MEsteps_mapX n Vl El VN X1 X2 f W1 Ψ T F d e (B Hni W1 HW)).
  Defined.

  Lemma MEind_ind' n Vl El VN (Φ : merel) :
    (∀ W Ψ T F d e,
       MEbody κ cm n Vl El VN (λ W Ψ T F d e, MEind κ cm n Vl El VN W Ψ T F d e ∧ Φ W Ψ T F d e)
         W Ψ T F d e →
       Φ W Ψ T F d e) →
    ∀ W Ψ T F d e, MEind κ cm n Vl El VN W Ψ T F d e → Φ W Ψ T F d e.
  Proof.
    intros Hind. fix IH 7. intros W Ψ T F d e H. destruct H as [W Ψ T F d e H].
    apply Hind. refine (MEbody_mapX n Vl El VN _ _ _ W Ψ T F d e H).
    intros ? ? ? ? ? ? HX. exact (conj HX (IH _ _ _ _ _ _ HX)).
  Qed.
End mmaps.

(** ** Monotonicity of one unfolding in its readers *)

Section mmono.
  Context (κ : ctable) (cm : option mode).

  Lemma mat_cost_E_mono n c El1 El2 X1 X2 W Ψ1 Ψ2 T F d1 d2 e :
    (∀ j, olt j n → El1 j W Ψ1 T F d1 e → El2 j W Ψ2 T F d2 e) →
    (X1 W Ψ1 T F d1 e → X2 W Ψ2 T F d2 e) →
    mat_cost_E n c El1 X1 W Ψ1 T F d1 e → mat_cost_E n c El2 X2 W Ψ2 T F d2 e.
  Proof.
    intros HEl HX [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply HEl; [exact (oadd_lt j c n Hc Hj)|auto].
  Qed.

  Lemma mat_cost_V_mono n c Vl1 Vl2 VN1 VN2 W Ψ1 Ψ2 T v :
    (∀ j, olt j n → Vl1 j W Ψ1 T v → Vl2 j W Ψ2 T v) →
    (c = 0 → VN1 W Ψ1 T v → VN2 W Ψ2 T v) →
    mat_cost_V n c Vl1 VN1 W Ψ1 T v → mat_cost_V n c Vl2 VN2 W Ψ2 T v.
  Proof.
    intros HVl HV [H1 H2]. split; [auto|]. intros Hc j Hj Hj'.
    apply HVl; [exact Hj|auto].
  Qed.

  Lemma MVarr_mono n Vl1 Vl2 El1 El2 VNa1 VNa2 B1 B2 T1 U ub lb c a W Ψ v :
    (∀ j, olt j n → ∀ W Ψ T v, Vl2 j W Ψ T v → Vl1 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ψ T F d e, El1 j W Ψ T F d e → El2 j W Ψ T F d e) →
    (c_beta κ = 0 → ∀ j, ole j n → ∀ W Ψ w, VNa2 j W Ψ w → VNa1 j W Ψ w) →
    (c_beta κ = 0 → ∀ j, ole j n → ∀ W Ψ F e, B1 j W Ψ F e → B2 j W Ψ F e) →
    MVarr κ cm n Vl1 El1 VNa1 B1 T1 U ub lb c a W Ψ v → MVarr κ cm n Vl2 El2 VNa2 B2 T1 U ub lb c a W Ψ v.
  Proof.
    intros HVl HEl HVa HB (e & -> & Hlb & Hc & H). exists e. split_and!; [done..|].
    intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc'. destruct (H W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc') as [H1 H2].
    split.
    - intros Hjn Hw. apply HEl; [done|]. apply H1; [done|]. by apply HVl.
    - intros Hb Hw. rewrite Hb in Hj. rewrite oadd_0 in Hj.
      apply HB; [done|done|]. apply H2; [done|]. by apply HVa.
  Qed.

  Lemma MEsteps_mono n Vl1 Vl2 El1 El2 VN1 VN2 X1 X2 W Ψ T F d e :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ψ T F d e, El1 j W Ψ T F d e → El2 j W Ψ T F d e) →
    (c_give κ = 0 → ∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (∀ W Ψ F d e, X1 W Ψ T F d e → X2 W Ψ T F d e) →
    (∀ W Ψ F e, X1 W Ψ TUnit F None e → X2 W Ψ TUnit F None e) →
    MEsteps κ cm n Vl1 El1 VN1 X1 W Ψ T F d e → MEsteps κ cm n Vl2 El2 VN2 X2 W Ψ T F d e.
  Proof.
    intros HVl HEl HVN HX HXu (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    assert (∀ c W Ψ F d e, mat_cost_E n c El1 X1 W Ψ T F d e → mat_cost_E n c El2 X2 W Ψ T F d e) as Hac.
    { intros c W0 Ψ0 F0 d0 e0. apply mat_cost_E_mono; [|apply HX]. intros j Hj. by apply HEl. }
    split_and!.
    - intros e' Hs. apply Hac, H1, Hs.
    - intros e' Hs. destruct (H3 e' Hs) as [A1 A2]. split; [done|by apply Hac].
    - intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & m1 & m2 & HW & Hm & HS).
      exists S, π, W', m1, m2. split_and!; [done|done|by apply Hac].
    - intros v e' Hs. destruct (H4 v e' Hs) as (ΨM & Ψr & A1 & A2 & A4 & A5).
      exists ΨM, Ψr. split_and!; [done|done| |by apply Hac].
      revert A4. apply MVarr_mono.
      + intros j Hj W0 Ψ0 T0 v0. by apply HVl.
      + intros j Hj. by apply HEl.
      + by intros.
      + intros _ j _ W0 Ψ0 F0 e0. apply HXu.
    - intros o w e' Hs.
      destruct (H5 o w e' Hs) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & Hbe & A2 & A3 & A4 & A5 & A6 & A7).
      exists S0, x, fm, m, U, S, ΨM, Ψr. split_and!; [done..| |by apply Hac].
      eapply mat_cost_V_mono; [|intros; by apply HVN|exact A6].
      intros j Hj. by apply HVl.
    - intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & fm & m & U & S & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm, m, U, S. split_and!; [done|done|done|done|].
      intros j Ψin Hj Hd Hw. pose proof (c_take_lt κ n j Hj) as Hjn. apply HEl; [done|].
      apply A3; [done|done|]. apply HVl; [done|done].
    - intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & fm & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm. split_and!; [done|done|done|done|by apply Hac].
    - intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|done|by apply Hac].
    - intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|done|by apply Hac].
    - intros os e' Hs.
      destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|by apply Hac].
    - intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & fm & A1 & A2 & A3).
      exists S0, x, fm. split_and!; [done|done|by apply Hac].
  Qed.

  Lemma MEbody_mono n Vl1 Vl2 El1 El2 VN1 VN2 X1 X2 W Ψ T F d e :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ψ T F d e, El1 j W Ψ T F d e → El2 j W Ψ T F d e) →
    (∀ W Ψ v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (c_give κ = 0 → ∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (∀ W Ψ F d e, X1 W Ψ T F d e → X2 W Ψ T F d e) →
    (∀ W Ψ F e, X1 W Ψ TUnit F None e → X2 W Ψ TUnit F None e) →
    MEbody κ cm n Vl1 El1 VN1 X1 W Ψ T F d e → MEbody κ cm n Vl2 El2 VN2 X2 W Ψ T F d e.
  Proof.
    intros HVl HEl HVT HVN HX HXu [A B]. split; [auto|].
    intros Hni W1 HW. eapply MEsteps_mono; [done..|exact (B Hni W1 HW)].
  Qed.

  (** ** E in the form with a Kripke quantifier over all three clauses *)
  Lemma MEsteps_r_red n Vl El VN X W Ψ T F d e :
    (¬ irred e → MEsteps_r κ cm n Vl El VN X W Ψ T F d e) → MEsteps_r κ cm n Vl El VN X W Ψ T F d e.
  Proof.
    intros H. apply MEsteps_r_iff. intros α e' Hs.
    specialize (H (λ Hi, Hi _ _ Hs)). rewrite MEsteps_r_iff in H. by apply H.
  Qed.

  (** E is equivalent to the form with a readiness clause and the
      obligations without the order condition ([Ebody_intro],
      [Ebody_elim]). *)
  Lemma MEbody_intro n Vl El VN X W Ψ T F d e :
    (∀ W1, W ⊑ W1 →
       (irred e → VN W1 Ψ T e) ∧ (¬ irred e → ready _ W1(mproj Ψ ∣ F, e)) ∧
       MEsteps_r κ cm n Vl El VN X W1 Ψ T F d e) →
    MEbody κ cm n Vl El VN X W Ψ T F d e.
  Proof.
    intros H. split.
    - intros Hi. destruct (H W (wext_refl W)) as (A & _). by apply A.
    - intros Hni W1 HW1. destruct (H W1 HW1) as (_ & A & B).
      exact (MEsteps_fold _ _ _ _ _ _ _ _ _ _ _ _ _ (A Hni) B).
  Qed.

  Lemma MEbody_elim n Vl El VN X W Ψ T F d e :
    (∀ W1, W ⊑ W1 → VN W Ψ T e → VN W1 Ψ T e) →
    MEbody κ cm n Vl El VN X W Ψ T F d e →
    ∀ W1, W ⊑ W1 →
      (irred e → VN W1 Ψ T e) ∧ (¬ irred e → ready _ W1(mproj Ψ ∣ F, e)) ∧
      MEsteps_r κ cm n Vl El VN X W1 Ψ T F d e.
  Proof.
    intros HV [A B] W1 HW1. split_and!.
    - intros Hi. apply HV; [done|by apply A].
    - intros Hni. exact (MEsteps_ready _ _ _ _ _ _ _ _ _ _ _ _ _ Hni (B Hni W1 HW1)).
    - apply MEsteps_r_red. intros Hni. exact (MEsteps_unfold _ _ _ _ _ _ _ _ _ _ _ _ _ (B Hni W1 HW1)).
  Qed.

  (** E at level n depends on V at level n only at its type, at ∗ and,
      when a send is free, at payloads. *)
  Lemma MEtop_mono n Vl1 Vl2 El1 El2 VN1 VN2 W Ψ T F d e :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ψ T F d e, El1 j W Ψ T F d e → El2 j W Ψ T F d e) →
    (∀ W Ψ v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (∀ W Ψ v, VN1 W Ψ TUnit v → VN2 W Ψ TUnit v) →
    (c_give κ = 0 → ∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    MEind κ cm n Vl1 El1 VN1 W Ψ T F d e → MEind κ cm n Vl2 El2 VN2 W Ψ T F d e.
  Proof.
    intros HVl HEl HVT HVu HVN H.
    assert (∀ W Ψ T' F d e, MEind κ cm n Vl1 El1 VN1 W Ψ T' F d e →
              (T' = T ∨ T' = TUnit) → MEind κ cm n Vl2 El2 VN2 W Ψ T' F d e) as Hgen.
    2: { by apply Hgen; [|left]. }
    refine (MEind_ind' κ cm n Vl1 El1 VN1
      (λ W Ψ T' F d e, (T' = T ∨ T' = TUnit) → MEind κ cm n Vl2 El2 VN2 W Ψ T' F d e) _).
    intros W0 Ψ0 T' F0 d0 e0 H0 HT'. constructor.
    revert H0. apply MEbody_mono; [done|done| |done| |].
    - intros W1 Ψ1 v1. destruct HT' as [->| ->]; auto.
    - intros W1 Ψ1 F1 d1 e1 [_ HΦ]. by apply HΦ.
    - intros W1 Ψ1 F1 e1 [_ HΦ]. by apply HΦ; right.
  Qed.

  Lemma MVbody_ext k : ∀ n Vl1 Vl2 El1 El2 W Ψ T v,
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ψ T F d e, El1 j W Ψ T F d e ↔ El2 j W Ψ T F d e) →
    MVbody κ cm n Vl1 El1 k W Ψ T v ↔ MVbody κ cm n Vl2 El2 k W Ψ T v.
  Proof.
    induction k as [|k IH]; intros n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl; [done|].
    assert (∀ j, ole j n → ∀ i, olt i j → olt i n) as Hb.
    { intros j Hj i Hi. exact (olt_trans_le _ _ _ Hi Hj). }
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1];
      cbn [MVbody].
    - done.
    - assert (∀ j, ole j n → ∀ W Ψ T v,
                MVbody κ cm j Vl1 El1 k W Ψ T v ↔ MVbody κ cm j Vl2 El2 k W Ψ T v) as IHj.
      { intros j Hj W0 Ψ0 T0 v0. apply IH; intros i Hi; [apply HVl|apply HEl]; exact (Hb j Hj i Hi). }
      split.
      + apply MVarr_mono; [intros; by apply HVl|intros; by apply HEl|
          intros _ j Hj ? ? ?; by apply IHj|].
        intros Hb0 j Hj W0 Ψ0 F0 e0. apply MEtop_mono.
        * intros i Hi. apply HVl. exact (Hb j Hj i Hi).
        * intros i Hi ? ? ? ? ? ?. apply HEl. exact (Hb j Hj i Hi).
        * intros. by apply IHj.
        * intros. by apply IHj.
        * intros Hg. pose proof (c_give_pos κ Hb0). lia.
      + apply MVarr_mono; [intros; by apply HVl|intros; by apply HEl|
          intros _ j Hj ? ? ?; by apply IHj|].
        intros Hb0 j Hj W0 Ψ0 F0 e0. apply MEtop_mono.
        * intros i Hi ? ? ? ?. symmetry. apply HVl. exact (Hb j Hj i Hi).
        * intros i Hi ? ? ? ? ? ?. apply HEl. exact (Hb j Hj i Hi).
        * intros. by apply IHj.
        * intros. by apply IHj.
        * intros Hg. pose proof (c_give_pos κ Hb0). lia.
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - pose proof (c_force_pos κ) as Hc. apply and_iff_compat_l.
      split; intros (e & -> & H); exists e; split_and!; try done;
        intros W' j F HW Hj Hub;
        (apply HEl; [exact (oadd_lt j (c_force κ) n ltac:(lia) Hj)|]); by apply H.
    - done.
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
    - by setoid_rewrite (λ W Ψ T v, IH n Vl1 Vl2 El1 El2 W Ψ T v HVl HEl).
  Qed.

  Lemma MVbody_fuel k1 : ∀ n Vl El k2 W Ψ T v, tsize T < k1 → tsize T < k2 →
    MVbody κ cm n Vl El k1 W Ψ T v ↔ MVbody κ cm n Vl El k2 W Ψ T v.
  Proof.
    induction k1 as [|k1 IH]; intros n Vl El k2 W Ψ T v H1 H2; [lia|].
    destruct k2 as [|k2]; [lia|].
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1];
      cbn [MVbody tsize] in *.
    - done.
    - pose proof (tsize_pos T1). pose proof (tsize_pos U).
      assert (∀ j W Ψ T v, tsize T ≤ tsize T1 + tsize U →
                MVbody κ cm j Vl El k1 W Ψ T v ↔ MVbody κ cm j Vl El k2 W Ψ T v) as IH'.
      { intros. apply IH; lia. }
      split; apply MVarr_mono.
      1,5: intros; assumption.
      1,4: intros; assumption.
      1,3: intros _ j _ ? ? ?; apply IH'; lia.
      all: intros Hb j _ W0 Ψ0 F0 e0; apply MEtop_mono.
      1,6: intros i _ ? ? ? ?; reflexivity.
      1,5: intros; assumption.
      1,4: intros ? ? ?; apply IH'; lia.
      1,3: intros ? ? ?; apply IH'; simpl; lia.
      all: intros Hg; pose proof (c_give_pos κ Hb) as Hgp; lia.
    - split; intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & Hv1 & Hv2);
        (exists v1, v2, Ψ1, Ψ2); split_and!; try done; (eapply IH; [..|eassumption]; lia).
    - split; (intros [(v' & -> & Hv)|(v' & -> & Hv)]; [left|right]);
        (exists v'); split; try done; (eapply IH; [..|eassumption]; lia).
    - done.
    - done.
    - assert (∀ xs, tsize (ty_inst xs T1) = tsize T1) as Hts.
      { intros xs. unfold ty_inst. by rewrite tsize_pinst. }
      split; intros (xs & ? & Hv); (exists xs); split_and!; try done;
        (eapply IH; [..|exact Hv]); rewrite Hts; lia.
    - assert (∀ xs, tsize (ty_inst xs T1) = tsize T1) as Hts.
      { intros xs. unfold ty_inst. by rewrite tsize_pinst. }
      split; intros H xs Hxs; (eapply IH; [..|by apply H]); rewrite Hts; lia.
    - assert (∀ ss, tsize (sinst_ty (slist ss) T1) = tsize T1) as Hts.
      { intros ss. by rewrite tsize_sinst. }
      split; intros H ss Hss Hsc Hsi; (eapply IH; [..|by apply H]); rewrite Hts; lia.
    - apply and_iff_compat_l, and_iff_compat_l, and_iff_compat_l.
      split; intros H W' Ψ0 HW HC Hp Hcc; (eapply IH; [..|by apply H]); lia.
    - apply and_iff_compat_l, and_iff_compat_l. split; intros Hv; (eapply IH; [..|exact Hv]); lia.
  Qed.
End mmono.

(** ** Maps and monotonicity of one unfolding of P at a mode *)

Section mpmaps.
  Context (κ : ctable) (cm : option mode).

  Definition mat_cost_P_map n c Pl (X1 X2 : mprel) W Ξ T q
      (f : X1 W Ξ T q → X2 W Ξ T q) :
    mat_cost_P n c Pl X1 W Ξ T q → mat_cost_P n c Pl X2 W Ξ T q.
  Proof. intros [H1 H2]. split; [intros Hc; exact (f (H1 Hc))|exact H2]. Defined.

  Definition MPsteps_mapX n Vl Pl VN (X1 X2 : mprel)
      (f : ∀ W Ξ T q, X1 W Ξ T q → X2 W Ξ T q) W Ξ T q :
    MPsteps κ cm n Vl Pl VN X1 W Ξ T q → MPsteps κ cm n Vl Pl VN X2 W Ξ T q.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    split.
    { intros ev q' Hs Hτ Hnd Hd.
      destruct (H1 ev q' Hs Hτ Hnd Hd) as (W' & Ξ' & HW' & Hc & A).
      exists W', Ξ'. split; [exact HW'|]. split; [exact Hc|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A). }
    split.
    { intros i o w q' Hs.
      destruct (H2 i o w q' Hs)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, Ξ'. split; [exact A1|]. split; [exact A2|].
      split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
      split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. split; [exact A10|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A11). }
    split; [exact H3|].
    split.
    { intros i o q' Hs. destruct (H4 i o q' Hs) as (S0 & x & fm & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, Ξ'. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A5). }
    split.
    { intros i o b q' Hs. destruct (H5 i o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A5). }
    split.
    { intros i o b q' Hs. destruct (H6 i o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A5). }
    split.
    { intros i os q' Hs.
      destruct (H7 i os q' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, Ξ'. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A8). }
    { intros i o q' Hs. destruct (H8 i o q' Hs) as (A1 & Ξ' & A2 & A3 & A4).
      split; [exact A1|]. exists Ξ'. split; [exact A2|]. split; [exact A3|].
      exact (mat_cost_P_map _ _ _ _ _ _ _ _ _ (f _ _ _ _) A4). }
  Defined.

  Definition MPbody_mapX n Vl Pl VN (X1 X2 : mprel)
      (f : ∀ W Ξ T q, X1 W Ξ T q → X2 W Ξ T q) W Ξ T q :
    MPbody κ cm n Vl Pl VN X1 W Ξ T q → MPbody κ cm n Vl Pl VN X2 W Ξ T q.
  Proof.
    intros (Hh & A & B). split; [exact Hh|]. split; [exact A|].
    intros Hni W1 HW. destruct (B Hni W1 HW) as [R C].
    split; [exact R|]. exact (MPsteps_mapX n Vl Pl VN X1 X2 f W1 Ξ T q C).
  Defined.

  Lemma MPind_ind' n Vl Pl VN (Φ : mprel) :
    (∀ W Ξ T q,
       MPbody κ cm n Vl Pl VN (λ W Ξ T q, MPind κ cm n Vl Pl VN W Ξ T q ∧ Φ W Ξ T q) W Ξ T q →
       Φ W Ξ T q) →
    ∀ W Ξ T q, MPind κ cm n Vl Pl VN W Ξ T q → Φ W Ξ T q.
  Proof.
    intros Hind. fix IH 5. intros W Ξ T q H. destruct H as [W Ξ T q H].
    apply Hind. refine (MPbody_mapX n Vl Pl VN _ _ _ W Ξ T q H).
    intros ? ? ? ? HX. exact (conj HX (IH _ _ _ _ HX)).
  Qed.
End mpmaps.

Section mpmono.
  Context (κ : ctable) (cm : option mode).

  Lemma mat_cost_P_mono n c Pl1 Pl2 X1 X2 W Ξ1 Ξ2 T q1 q2 :
    (∀ j, olt j n → Pl1 j W Ξ1 T q1 → Pl2 j W Ξ2 T q2) →
    (X1 W Ξ1 T q1 → X2 W Ξ2 T q2) →
    mat_cost_P n c Pl1 X1 W Ξ1 T q1 → mat_cost_P n c Pl2 X2 W Ξ2 T q2.
  Proof.
    intros HPl HX [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply HPl; [exact (oadd_lt j c n Hc Hj)|auto].
  Qed.

  Lemma MPsteps_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 X1 X2 W Ξ T q :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ξ T q, Pl1 j W Ξ T q → Pl2 j W Ξ T q) →
    (∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (∀ W Ξ q, X1 W Ξ T q → X2 W Ξ T q) →
    MPsteps κ cm n Vl1 Pl1 VN1 X1 W Ξ T q → MPsteps κ cm n Vl2 Pl2 VN2 X2 W Ξ T q.
  Proof.
    intros HVl HPl HVN HX (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    assert (∀ c W Ξ q, mat_cost_P n c Pl1 X1 W Ξ T q → mat_cost_P n c Pl2 X2 W Ξ T q) as Hac.
    { intros c W0 Ξ0 q0. apply mat_cost_P_mono; [|apply HX]. intros j Hj. by apply HPl. }
    split_and!.
    - intros ev q' Hs Hτ Hnd Hd. destruct (H1 ev q' Hs Hτ Hnd Hd) as (W' & Ξ' & HW' & Hc & A).
      exists W', Ξ'. split_and!; [done|done|by apply Hac].
    - intros i o w q' Hs.
      destruct (H2 i o w q' Hs)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, Ξ'. split_and!; [done..| |by apply Hac].
      destruct A10 as [B1 B2]. split; [intros Hc; by apply HVN, B1|].
      intros Hc j Hj Hj'. apply HVl; [done|by apply B2].
    - intros i o w q' Hs. destruct (H3 i o w q' Hs) as (S0 & x & fm & m & U & S & A1 & A2 & AX & A3).
      exists S0, x, fm, m, U, S. split_and!; [done|done|done|].
      intros j Ψin Ξ' K Hj Hd Hok Heq Hwf Hw. pose proof (c_take_lt κ n j Hj) as Hjn. apply HPl; [done|].
      apply (A3 _ Ψin Ξ' K); [done|done|done|done|done|]. apply HVl; [done|done].
    - intros i o q' Hs. destruct (H4 i o q' Hs) as (S0 & x & fm & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hs. destruct (H5 i o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o b q' Hs. destruct (H6 i o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & A4 & A5).
      exists S0, x, fm, S1, S2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i os q' Hs.
      destruct (H7 i os q' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      exists o1, o2, S1, S2, x, fm1, fm2, Ξ'. split_and!; [done..|by apply Hac].
    - intros i o q' Hs. destruct (H8 i o q' Hs) as (A1 & Ξ' & A2 & A3 & A4).
      split; [done|]. exists Ξ'. split_and!; [done|done|by apply Hac].
  Qed.

  Lemma MPbody_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 X1 X2 W Ξ T q :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ξ T q, Pl1 j W Ξ T q → Pl2 j W Ξ T q) →
    (∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    (∀ W Ξ q, X1 W Ξ T q → X2 W Ξ T q) →
    MPbody κ cm n Vl1 Pl1 VN1 X1 W Ξ T q → MPbody κ cm n Vl2 Pl2 VN2 X2 W Ξ T q.
  Proof.
    intros HVl HPl HVN HX (Hh & A & B). split; [done|]. split.
    - intros Hirr. destruct (A Hirr) as (v & E & Hp & Hv & HE).
      exists v, E. split_and!; [done|by apply HVN|done].
    - intros Hni W1 HW. destruct (B Hni W1 HW) as [R C]. split; [done|by eapply MPsteps_mono].
  Qed.

  Lemma MPsteps_red n Vl Pl VN X W Ξ T q :
    (¬ pirred (erase q) → MPsteps κ cm n Vl Pl VN X W Ξ T q) → MPsteps κ cm n Vl Pl VN X W Ξ T q.
  Proof.
    intros H.
    assert (∀ ev q', istep q ev q' → ¬ pirred (erase q)) as Hn.
    { intros ev q' Hs Hi. exact (Hi _ _ (istep_erase _ _ _ Hs)). }
    split_and!.
    - intros ev q' Hs. destruct (H (Hn _ _ Hs)) as (A & _). exact (A ev q' Hs).
    - intros i o w q' Hs. destruct (H (Hn _ _ Hs)) as (_ & A & _). exact (A i o w q' Hs).
    - intros i o w q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & A & _). exact (A i o w q' Hs).
    - intros i o q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & _ & A & _). exact (A i o q' Hs).
    - intros i o b q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & _ & _ & A & _). exact (A i o b q' Hs).
    - intros i o b q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & _ & _ & _ & A & _). exact (A i o b q' Hs).
    - intros i os q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & _ & _ & _ & _ & A & _). exact (A i os q' Hs).
    - intros i o q' Hs. destruct (H (Hn _ _ Hs)) as (_ & _ & _ & _ & _ & _ & _ & A). exact (A i o q' Hs).
  Qed.

  Lemma MPbody_intro n Vl Pl VN X W Ξ T q :
    (∀ W1, W ⊑ W1 → MPclauses κ cm n Vl Pl VN X W1 Ξ T q) → MPbody κ cm n Vl Pl VN X W Ξ T q.
  Proof.
    intros H. destruct (H W (wext_refl W)) as (A & _ & Hh & _). split; [exact Hh|]. split.
    - intros Hi. exact (A Hi).
    - intros Hni W1 HW1. destruct (H W1 HW1) as (_ & B & _ & C). split; [exact (B Hni)|exact C].
  Qed.

  Lemma MPbody_elim n Vl Pl VN X W Ξ T q :
    (∀ W1 v, W ⊑ W1 → VN W (hifc q.1 Ξ) T v → VN W1 (hifc q.1 Ξ) T v) →
    MPbody κ cm n Vl Pl VN X W Ξ T q → ∀ W1, W ⊑ W1 → MPclauses κ cm n Vl Pl VN X W1 Ξ T q.
  Proof.
    intros HV (Hh & A & B) W1 HW1. split_and!.
    - intros Hi. destruct (A Hi) as (v & E & Hp & Hv & HE).
      exists v, E. split_and!; [done|by apply HV|done].
    - intros Hni. by destruct (B Hni W1 HW1).
    - exact Hh.
    - apply MPsteps_red. intros Hni. by destruct (B Hni W1 HW1).
  Qed.

  Lemma MPtop_mono n Vl1 Vl2 Pl1 Pl2 VN1 VN2 W Ξ T q :
    (∀ j, olt j n → ∀ W Ψ T v, Vl1 j W Ψ T v ↔ Vl2 j W Ψ T v) →
    (∀ j, olt j n → ∀ W Ξ T q, Pl1 j W Ξ T q → Pl2 j W Ξ T q) →
    (∀ W Ψ T v, VN1 W Ψ T v → VN2 W Ψ T v) →
    MPtop κ cm n Vl1 Pl1 VN1 W Ξ T q → MPtop κ cm n Vl2 Pl2 VN2 W Ξ T q.
  Proof.
    intros HVl HPl HVN. unfold MPtop. intros H Hz. specialize (H Hz). revert W Ξ T q H.
    refine (MPind_ind' κ cm n Vl1 Pl1 VN1 _ _).
    intros W0 Ξ0 T0 q0 H0. constructor. revert H0. apply MPbody_mono; [done|done|done|].
    by intros ? ? ? [_ ?].
  Qed.
End mpmono.

Section mfix_ext.
  Context (κ : ctable).

  (** One level reads the family only strictly below it. *)
  Lemma mk_marg_ext n (R R' : Ix → marg → Prop) :
    (∀ j, olt j n → ∀ a, R j a ↔ R' j a) → ∀ a, mk_marg κ R n a ↔ mk_marg κ R' n a.
  Proof.
    intros H a.
    assert (∀ cm W Ψ T v, MVtop κ cm n (rV R cm) (rE R cm) W Ψ T v ↔
                          MVtop κ cm n (rV R' cm) (rE R' cm) W Ψ T v) as HV.
    { intros. apply MVbody_ext; intros; unfold rV, rE; apply H; done. }
    destruct a as [cm W Ψ T v|cm W Ψ T F d e|cm W Ξ T q|W Σ T p]; cbn [mk_marg].
    - apply HV.
    - split; apply MEtop_mono; intros; unfold rV, rE in *;
        first [apply H; done|symmetry; apply H; done|apply HV; done|idtac].
      all: try (apply H; done). all: apply HV; done.
    - split; apply MPtop_mono; intros; unfold rV, rP in *;
        first [apply H; done|symmetry; apply H; done|apply HV; done].
    - split; apply Ptop_mono; intros; unfold rV, rR in *;
        first [apply H; done|symmetry; apply H; done|apply HV; done].
  Qed.

  Lemma MRel_unfold n a : MRelA κ n a ↔ mk_marg κ (MRelA κ) n a.
  Proof. apply (osfix_unfold (mk_marg κ)). intros. by apply mk_marg_ext. Qed.
End mfix_ext.

(** ** Characteristic equations of the one relation, at every mode *)

Section mequations.
  Context (κ : ctable) (cm : option mode).

  Lemma Vm_fuel n k W Ψ T v :
    tsize T < k → Vm κ cm n W Ψ T v ↔ MVbody κ cm n (Vm κ cm) (Em κ cm) k W Ψ T v.
  Proof.
    intros Hk. change (MRelA κ n (MAV cm W Ψ T v) ↔ MVbody κ cm n (Vm κ cm) (Em κ cm) k W Ψ T v).
    rewrite MRel_unfold. cbn [mk_marg]. unfold MVtop.
    apply (MVbody_fuel κ cm (S (tsize T)) n _ _ k); lia.
  Qed.

  Lemma Vm_unfold n W Ψ T v :
    Vm κ cm n W Ψ T v ↔ MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T)) W Ψ T v.
  Proof. apply Vm_fuel. lia. Qed.

  Lemma Em_unfold n W Ψ T F d e :
    Em κ cm n W Ψ T F d e ↔ MEind κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) W Ψ T F d e.
  Proof.
    change (MRelA κ n (MAE cm W Ψ T F d e) ↔ MEind κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) W Ψ T F d e).
    rewrite MRel_unfold. cbn [mk_marg].
    assert (∀ W Ψ T v, MVtop κ cm n (Vm κ cm) (Em κ cm) W Ψ T v ↔ Vm κ cm n W Ψ T v) as HV.
    { intros. by rewrite Vm_unfold. }
    split; apply MEtop_mono; intros; first [done|by apply HV].
  Qed.

  Lemma Vm_unit_iff n W Ψ v : Vm κ cm n W Ψ TUnit v ↔ Ψ = ∅ ∧ v = EUnit.
  Proof. by rewrite Vm_unfold. Qed.

  Lemma Vm_sess_iff n W Ψ s x a mt v :
    Vm κ cm n W Ψ (TSess s x a mt) v ↔
    ∃ o s' fm, v = Chan o ∧ Ψ = {[o := ((s', x), fm)]} ∧ seqv s' s ∧
      cnt cm (λ _, fm.2 = mt ∧ ssub s' s ∧ fle a fm.1).
  Proof. by rewrite Vm_unfold. Qed.

  Lemma Vm_prod_iff n W Ψ T1 U v :
    Vm κ cm n W Ψ (TProd T1 U) v ↔
    ∃ v1 v2 Ψ1 Ψ2, v = Pair v1 v2 ∧ Ψ1 ##ₘ Ψ2 ∧ Ψ = Ψ1 ∪ Ψ2 ∧
      Vm κ cm n W Ψ1 T1 v1 ∧ Vm κ cm n W Ψ2 U v2.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ W Ψ v, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1 + tsize U)) W Ψ T1 v ↔
              Vm κ cm n W Ψ T1 v) as H1 by (intros; symmetry; apply Vm_fuel; lia).
    assert (∀ W Ψ v, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1 + tsize U)) W Ψ U v ↔
              Vm κ cm n W Ψ U v) as H2 by (intros; symmetry; apply Vm_fuel; lia).
    by setoid_rewrite H1; setoid_rewrite H2.
  Qed.

  Lemma Vm_sum_iff n W Ψ T1 U v :
    Vm κ cm n W Ψ (TSum T1 U) v ↔
    (∃ v', v = Inj false v' ∧ Vm κ cm n W Ψ T1 v') ∨ (∃ v', v = Inj true v' ∧ Vm κ cm n W Ψ U v').
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ W Ψ v, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1 + tsize U)) W Ψ T1 v ↔
              Vm κ cm n W Ψ T1 v) as H1 by (intros; symmetry; apply Vm_fuel; lia).
    assert (∀ W Ψ v, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1 + tsize U)) W Ψ U v ↔
              Vm κ cm n W Ψ U v) as H2 by (intros; symmetry; apply Vm_fuel; lia).
    by setoid_rewrite H1; setoid_rewrite H2.
  Qed.

  (** The arrow reads its body at every level j with j + κ(β) ≤ n. *)
  Definition MVarr_rel (n : Ix) (T1 U : ty) (ub : ubound) (lb : lbound) (c a : fuel)
      (W : world) (Ψ : menv) (v : expr) : Prop :=
    ∃ e, v = Lam e ∧ lbx_le W lb (senv_heads (mproj Ψ)) ∧
      cnt cm (λ _, cabove a (mpen Ψ) (mctr Ψ)) ∧
      ∀ W' j Ψ0 Ψ' w F, W ⊑ W' → ole (oadd j (c_beta κ)) n → Ψ0 ##ₘ Ψ' → ub_ltu W' ub F →
        mproj Ψ0 = mproj Ψ → cnt cm (λ _, ccall a (mctr Ψ) (mctr Ψ0)) →
        Vm κ cm j W' Ψ' T1 w → Em κ cm j W' (Ψ0 ∪ Ψ') U F c (subst1 w e).

  Lemma MVarr_rel_iff n T1 U ub lb c a W Ψ v :
    MVarr κ cm n (Vm κ cm) (Em κ cm) (λ j W Ψ w, Vm κ cm j W Ψ T1 w)
      (λ j W Ψ F e, Em κ cm j W Ψ U F c e) T1 U ub lb c a W Ψ v ↔ MVarr_rel n T1 U ub lb c a W Ψ v.
  Proof.
    split; intros (e & -> & Hlb & Hc & H); exists e;
      (split; [done|]); (split; [done|]); (split; [done|]).
    - intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc' Hw. destruct (H W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc') as [H1 H2].
      destruct (decide (c_beta κ = 0)) as [Hb|Hb]; [by apply H2|].
      apply H1; [exact (oadd_lt _ _ _ Hb Hj)|done].
    - intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp Hc'. split; [intros Hjn Hw; by apply H|]. intros _ Hw. by apply H.
  Qed.

  Lemma Vm_lolli_iff n W Ψ ub lb c T1 U a v :
    Vm κ cm n W Ψ (TLolli ub lb c T1 U a) v ↔ MVarr_rel n T1 U ub lb c a W Ψ v.
  Proof.
    rewrite Vm_unfold, <-MVarr_rel_iff.
    remember (tsize (TLolli ub lb c T1 U a)) as k eqn:Hk. cbn [MVbody].
    cbn [tsize] in Hk. pose proof (tsize_pos T1). pose proof (tsize_pos U).
    assert (∀ j W Ψ T v, tsize T < k → MVbody κ cm j (Vm κ cm) (Em κ cm) k W Ψ T v ↔ Vm κ cm j W Ψ T v)
      as HF.
    { intros. symmetry. by apply Vm_fuel. }
    assert (c_beta κ = 0 → ∀ j W Ψ F e,
      MEind κ cm j (Vm κ cm) (Em κ cm) (MVbody κ cm j (Vm κ cm) (Em κ cm) k) W Ψ U F c e ↔
      Em κ cm j W Ψ U F c e) as HE.
    { intros Hb j W0 Ψ0 F0 e0. rewrite Em_unfold. pose proof (c_give_pos κ Hb).
      split; apply MEtop_mono.
      1,6: intros; reflexivity.
      1,5: intros; assumption.
      1,2,4,5: intros W1 Ψ1 v1 Hv; apply (HF j W1 Ψ1 _ v1); [simpl; lia|exact Hv].
      all: intros; lia. }
    split; apply MVarr_mono.
    1,5: intros; assumption.
    1,4: intros; assumption.
    1,3: intros _ j _ W1 Ψ1 v1; apply (HF j W1 Ψ1 _ v1); lia.
    all: intros Hb j _ ? ? ? ?; by apply HE.
  Qed.

  Lemma Vm_box_iff n W Ψ ub c U v :
    Vm κ cm n W Ψ (TBox ub c U) v ↔
    Ψ = ∅ ∧ ∃ e, v = EBox e ∧
      ∀ W' j F, W ⊑ W' → ole (oadd j (c_force κ)) n → ub_ltu W' (ubound_of ub) F →
        Em κ cm j W' ∅ U F c (subst1 (EBox e) e).
  Proof. rewrite Vm_unfold. by cbn [MVbody tsize]. Qed.

  (** V at ∀ιs and ∀αs (2026-12-11, split-quant): the intersection over
      the instances, at the same world and ends. Every ∀ has an instance,
      so V at ∀ reads the shape of its value through its instances. *)
  Lemma Vm_allp_iff n W Ψ m T1 v :
    Vm κ cm n W Ψ (TAllP m T1) v ↔ ∀ xs, length xs = m → Vm κ cm n W Ψ (ty_inst xs T1) v.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ xs, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1)) W Ψ (ty_inst xs T1) v ↔
              Vm κ cm n W Ψ (ty_inst xs T1) v) as HF.
    { intros. symmetry. apply Vm_fuel. unfold ty_inst. rewrite tsize_pinst. lia. }
    by setoid_rewrite HF.
  Qed.

  Lemma Vm_alls_iff n W Ψ kk T1 v :
    Vm κ cm n W Ψ (TAllS kk T1) v ↔
    ∀ ss, length ss = kk → Forall contractive ss ∧ Forall sscoped ss → cnt cm (λ N, sinsts N ss) →
      Vm κ cm n W Ψ (sinst_ty (slist ss) T1) v.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ ss, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1)) W Ψ (sinst_ty (slist ss) T1) v ↔
              Vm κ cm n W Ψ (sinst_ty (slist ss) T1) v) as HF.
    { intros. symmetry. apply Vm_fuel. rewrite tsize_sinst. lia. }
    by setoid_rewrite HF.
  Qed.

  (** V at C ⇒ T: a value, the lower bound and the credit outside, and
      the intersection over the extensions where C holds. The value
      clause is the one clause on the shape of the term (2026-12-10):
      when C holds in no extension the intersection is empty. *)
  Lemma Vm_imp_iff n W Ψ lb C T1 a v :
    Vm κ cm n W Ψ (TImp lb C T1 a) v ↔
    is_val v ∧ lbx_le W lb (senv_heads (mproj Ψ)) ∧ cnt cm (λ _, cabove a (mpen Ψ) (mctr Ψ)) ∧
      ∀ W' Ψ0, W ⊑ W' → wholds W' C [] → mproj Ψ0 = mproj Ψ →
        cnt cm (λ _, ccall a (mctr Ψ) (mctr Ψ0)) → Vm κ cm n W' Ψ0 T1 v.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ W' Ψ0, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1)) W' Ψ0 T1 v ↔
              Vm κ cm n W' Ψ0 T1 v) as HF.
    { intros. symmetry. apply Vm_fuel. lia. }
    by setoid_rewrite HF.
  Qed.

  (** C ⇒ T at an instance of ∀ιs states C at the instance. *)
  Lemma wholds_bind W m C xs :
    length xs = m → wholds W (bcs_inst (plist xs) (bcs_bind m C)) [] ↔ wholds W C xs.
  Proof. intros Hm. unfold wholds. by setoid_rewrite (bcs_at_bind m xs C _ Hm). Qed.

  Lemma senv_heads_mproj_empty (Ψ : menv) : senv_heads (mproj Ψ) = ∅ → Ψ = ∅.
  Proof.
    intros H. apply map_eq. intros o. rewrite lookup_empty.
    destruct (Ψ !! o) as [[[S x] fm]|] eqn:E; [exfalso|done].
    assert (x‾ ∈ senv_heads (mproj Ψ)) as Hin.
    { apply elem_of_senv_heads. exists o, S, x. split; [|done]. unfold mproj. by rewrite lookup_fmap, E. }
    rewrite H in Hin. set_solver.
  Qed.

  (** The box of the earlier development, ∀ over a box that holds no end. *)
  Lemma Vm_tbox_iff n W Ψ m kk C ub c U v :
    Vm κ cm n W Ψ (tbox m kk C ub c U) v ↔
    Ψ = ∅ ∧ is_val v ∧
      ∀ W' xs ss, W ⊑ W' → length xs = m → length ss = kk →
        Forall contractive ss ∧ Forall sscoped ss → cnt cm (λ N, sinsts N ss) →
        wholds W' C xs → ∃ e, v = EBox e ∧ ∀ j F, ole (oadd j (c_force κ)) n →
          ub_ltu W' (ubound_of (pt_inst (plist xs) <$> ub)) F →
          Em κ cm j W' ∅ (sinst_ty (slist ss) (ty_inst xs U)) F c (subst1 (EBox e) e).
  Proof.
    rewrite Vm_allp_iff. unfold ty_inst. cbn [pinst_ty lb_map].
    setoid_rewrite Vm_imp_iff. setoid_rewrite Vm_alls_iff. cbn [sinst_ty].
    setoid_rewrite Vm_box_iff. cbn [lbx_le].
    assert (∀ Ψ0 : menv, mproj Ψ0 = mproj ∅ → Ψ0 = ∅) as H0.
    { intros Ψ0 Hp. rewrite mproj_empty in Hp. by apply mproj_empty_iff. }
    assert (cnt cm (λ _, cabove None (mpen ∅) (mctr ∅))) as Hc.
    { destruct cm; [|done]. simpl. intros o0 f0. unfold mctr. by rewrite fmap_empty, lookup_empty. }
    assert (cnt cm (λ _, ccall None (mctr ∅) (mctr ∅))) as Hcc.
    { destruct cm; [|done]. simpl. unfold mctr. rewrite fmap_empty. split; [done|]. intros o0 f0 f1. by rewrite lookup_empty. }
    split.
    - intros H. destruct (H (repeat (pvar 0) m) (repeat_length _ _)) as (Hv & Hl & _ & _).
      assert (Ψ = ∅) as -> by by apply senv_heads_mproj_empty.
      split; [done|split; [done|]].
      intros W' xs ss HW Hxs Hss Hsc Hsi HC.
      destruct (H xs Hxs) as (_ & _ & _ & H').
      destruct (H' W' ∅ HW (proj2 (wholds_bind W' m C xs Hxs) HC) eq_refl Hcc ss Hss Hsc Hsi)
        as (_ & e & -> & He).
      exists e. split; [done|]. intros j F Hj Hub. apply He; [apply wext_refl|done|done].
    - intros (-> & Hv & H) xs Hxs. split_and!; [done|by rewrite mproj_empty, senv_heads_empty|done|].
      intros W' Ψ0 HW HC Hp _ ss Hss Hsc Hsi. rewrite (H0 Ψ0 Hp). split; [done|].
      apply (wholds_bind W' m C xs Hxs) in HC.
      destruct (H W' xs ss HW Hxs Hss Hsc Hsi HC) as (e & -> & _). exists e. split; [done|].
      intros W'' j F HW' Hj Hub.
      destruct (H W'' xs ss ltac:(by eapply wext_trans) Hxs Hss Hsc Hsi ltac:(by eapply wholds_mono))
        as (e' & [= <-] & He). by apply He.
  Qed.

  (** V at ∃ιs (2026-12-13, split-ex): some instance. V at C ∧_l T: the
      lower bound, C in the world and V at T. *)
  Lemma Vm_exp_iff n W Ψ m T1 v :
    Vm κ cm n W Ψ (TExP m T1) v ↔ ∃ xs, length xs = m ∧ Vm κ cm n W Ψ (ty_inst xs T1) v.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (∀ xs, MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1)) W Ψ (ty_inst xs T1) v ↔
              Vm κ cm n W Ψ (ty_inst xs T1) v) as HF.
    { intros. symmetry. apply Vm_fuel. unfold ty_inst. rewrite tsize_pinst. lia. }
    by setoid_rewrite HF.
  Qed.

  Lemma Vm_and_iff n W Ψ lb C T1 v :
    Vm κ cm n W Ψ (TAnd lb C T1) v ↔
    lbx_le W lb (senv_heads (mproj Ψ)) ∧ wholds W C [] ∧ Vm κ cm n W Ψ T1 v.
  Proof.
    rewrite Vm_unfold. cbn [MVbody tsize].
    assert (MVbody κ cm n (Vm κ cm) (Em κ cm) (S (tsize T1)) W Ψ T1 v ↔ Vm κ cm n W Ψ T1 v) as HF.
    { symmetry. apply Vm_fuel. lia. }
    by rewrite HF.
  Qed.

  Local Lemma rel_pshift_back xs m x : length xs = m → pt_inst (plist xs) (pt_inst (pshift m) x) = x.
  Proof.
    intros Hl. rewrite pt_inst_comp, (pt_inst_ext _ pvar); [apply pt_inst_pvar|].
    intros a. unfold compose, pshift. rewrite pt_inst_pvar_at. by apply plist_shift.
  Qed.

  (** The existential of the earlier development, ∃ιs. (C ∧_l T). *)
  Lemma Vm_ex_iff n W Ψ lb m C T1 v :
    Vm κ cm n W Ψ (TEx lb m C T1) v ↔
    lbx_le W lb (senv_heads (mproj Ψ)) ∧
    ∃ xs, length xs = m ∧ wholds W C xs ∧ Vm κ cm n W Ψ (ty_inst xs T1) v.
  Proof.
    rewrite Vm_exp_iff. unfold ty_inst at 1. cbn [pinst_ty]. setoid_rewrite Vm_and_iff. split.
    - intros (xs & Hxs & Hl & HC & H). rewrite lb_map_comp, lb_map_id in Hl
        by (intros x; unfold compose; by apply rel_pshift_back).
      split; [done|]. exists xs. split_and!; [done|by apply (wholds_bind W m C xs Hxs)|exact H].
    - intros (Hl & xs & Hxs & HC & H). exists xs. split; [done|].
      rewrite lb_map_comp, lb_map_id by (intros x; unfold compose; by apply rel_pshift_back).
      split_and!; [done|by apply (wholds_bind W m C xs Hxs)|exact H].
  Qed.

  Lemma Vm_ex_open n W Ψ σ T0 m C T v : ex_open T0 m C T →
    Vm κ cm n W Ψ (pinst_ty σ T0) v →
    ∃ xs, length xs = m ∧ wholds W (bcs_inst σ C) xs ∧ Vm κ cm n W Ψ (ty_inst xs (pinst_ty (pup m σ) T)) v.
  Proof.
    destruct 1 as [m T|lb C T]; cbn [pinst_ty].
    - intros (xs & Hxs & H)%Vm_exp_iff. exists xs. split_and!; [done| |done].
      intros x y Hf. by apply bcs_at_iff in Hf as (? & [] & _).
    - intros (_ & HC & H)%Vm_and_iff. exists []. split_and!; [done|done|].
      assert (ty_inst [] (pinst_ty (pup 0 σ) T) = pinst_ty σ T) as ->; [|done].
      unfold ty_inst. rewrite pinst_ty_comp. apply pinst_ty_ext. intros a. unfold compose.
      rewrite pup_0. rewrite <-(pt_inst_pvar (σ a)) at 2. apply pt_inst_ext. intros b.
      unfold plist. simpl. f_equal. lia.
  Qed.

  (** V reads a box only through the term its force runs: two boxes
      whose unrollings agree are in V at the same types (2026-12-13,
      split-box). E-Rec compares the box it types with the box of its
      premise, which binds its self outside. *)
  Lemma Vm_box_eq n b1 b2 : subst1 (EBox b1) b1 = subst1 (EBox b2) b2 →
    ∀ T W Ψ, Vm κ cm n W Ψ T (EBox b1) → Vm κ cm n W Ψ T (EBox b2).
  Proof.
    intros Hb T. remember (tsize T) as k eqn:Hk. revert T Hk.
    induction k as [k IH] using lt_wf_ind. intros T Hk W Ψ HV.
    destruct T as [| | | |ub c U| |m T1|m T1|kk T1|lb C T1 a|lb C T1].
    - apply Vm_unit_iff in HV as [_ ?]. discriminate.
    - apply Vm_lolli_iff in HV as (? & ? & _). discriminate.
    - apply Vm_prod_iff in HV as (? & ? & ? & ? & ? & _). discriminate.
    - apply Vm_sum_iff in HV as [(? & ? & _)|(? & ? & _)]; discriminate.
    - apply Vm_box_iff in HV as [-> (e & [= <-] & H)]. apply Vm_box_iff. split; [done|].
      exists b2. split; [done|]. rewrite <-Hb. exact H.
    - apply Vm_sess_iff in HV as (? & ? & ? & ? & _). discriminate.
    - apply Vm_exp_iff in HV as (xs & Hxs & HV). apply Vm_exp_iff.
      exists xs. split; [done|]. eapply (IH (tsize (ty_inst xs T1))); [|done|exact HV].
      unfold ty_inst. rewrite tsize_pinst. simpl in Hk. lia.
    - rewrite Vm_allp_iff in HV |- *. intros xs Hxs.
      eapply (IH (tsize (ty_inst xs T1))); [|done|by apply HV].
      unfold ty_inst. rewrite tsize_pinst. simpl in Hk. lia.
    - rewrite Vm_alls_iff in HV |- *. intros ss Hss Hsc Hsi.
      eapply (IH (tsize (sinst_ty (slist ss) T1))); [|done|by apply HV].
      rewrite tsize_sinst. simpl in Hk. lia.
    - apply Vm_imp_iff in HV as (_ & Hl & Hc & HV). apply Vm_imp_iff. split_and!; [done|done|done|].
      intros W' Ψ0 HW HC Hp Hcc. eapply (IH (tsize T1)); [simpl in Hk; lia|done|by apply HV].
    - apply Vm_and_iff in HV as (Hl & HC & HV). apply Vm_and_iff. split_and!; [done|done|].
      eapply (IH (tsize T1)); [simpl in Hk; lia|done|exact HV].
  Qed.

  Lemma Em_iff n W Ψ T F d e :
    Em κ cm n W Ψ T F d e ↔
    MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n) (Em κ cm n) W Ψ T F d e.
  Proof.
    rewrite Em_unfold. split.
    - intros H. destruct H as [W Ψ T F d e H]. revert H.
      apply MEbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? ? ? H; exact H
        |intros ? ? ? H; exact H|intros _ ? ? ? ? H; exact H|..].
      all: (first [intros ? ? ? ? ? H|intros ? ? ? ? H]); exact (proj2 (Em_unfold n _ _ _ _ _ _) H).
    - intros H. constructor. revert H.
      apply MEbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? ? ? H; exact H
        |intros ? ? ? H; exact H|intros _ ? ? ? ? H; exact H|..].
      all: (first [intros ? ? ? ? ? H|intros ? ? ? ? H]); exact (proj1 (Em_unfold n _ _ _ _ _ _) H).
  Qed.

  (** Induction over the steps of cost 0 at one level. *)
  Lemma Em_ind n (Φ : merel) :
    (∀ W Ψ T F d e,
       MEbody κ cm n (Vm κ cm) (Em κ cm) (Vm κ cm n)
         (λ W Ψ T F d e, Em κ cm n W Ψ T F d e ∧ Φ W Ψ T F d e) W Ψ T F d e →
       Φ W Ψ T F d e) →
    ∀ W Ψ T F d e, Em κ cm n W Ψ T F d e → Φ W Ψ T F d e.
  Proof.
    intros Hind W Ψ T F d e H. apply (proj1 (Em_unfold n _ _ _ _ _ _)) in H.
    revert W Ψ T F d e H.
    apply MEind_ind'. intros W Ψ T F d e H. apply Hind. revert H.
    apply MEbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? ? ? H; exact H
      |intros ? ? ? H; exact H|intros _ ? ? ? ? H; exact H|..].
    all: (first [intros ? ? ? ? ? [H1 H2]|intros ? ? ? ? [H1 H2]]); split; [exact (proj2 (Em_unfold n _ _ _ _ _ _) H1)|exact H2].
  Qed.

  Lemma Pm_unfold n W Ψ T p :
    Pm κ cm n W Ψ T p ↔ MPtop κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) W Ψ T p.
  Proof.
    change (MRelA κ n (MAP cm W Ψ T p) ↔ MPtop κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) W Ψ T p).
    rewrite MRel_unfold. cbn [mk_marg].
    assert (∀ W Ψ T v, MVtop κ cm n (Vm κ cm) (Em κ cm) W Ψ T v ↔ Vm κ cm n W Ψ T v) as HV.
    { intros. by rewrite Vm_unfold. }
    split; apply MPtop_mono; intros; first [done|by apply HV].
  Qed.

  (** P at every positive level, and induction over its steps of cost 0. *)
  Lemma Pm_iff n W Ψ T p :
    Pm κ cm n W Ψ T p ↔
    (olt ozero n → MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W Ψ T p).
  Proof.
    rewrite Pm_unfold. unfold MPtop. split.
    - intros H H0. specialize (H H0). destruct H as [W Ψ T p H]. revert H.
      apply MPbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
        |intros ? ? ? ? H; exact H|].
      intros ? ? ? H; apply (proj2 (Pm_unfold n _ _ _ _)). intros _. exact H.
    - intros H H0. specialize (H H0). constructor. revert H.
      apply MPbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
        |intros ? ? ? ? H; exact H|].
      intros ? ? ? H; exact (proj1 (Pm_unfold n _ _ _ _) H H0).
  Qed.

  Lemma Pm_ind n (Φ : mprel) : olt ozero n →
    (∀ W Ψ T p,
       MPbody κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n)
         (λ W Ψ T p, Pm κ cm n W Ψ T p ∧ Φ W Ψ T p) W Ψ T p →
       Φ W Ψ T p) →
    ∀ W Ψ T p, Pm κ cm n W Ψ T p → Φ W Ψ T p.
  Proof.
    intros H0 Hind W Ψ T p H. apply (proj1 (Pm_unfold n _ _ _ _)) in H. unfold MPtop in H.
    specialize (H H0). revert W Ψ T p H.
    apply MPind_ind'. intros W Ψ T p H. apply Hind. revert H.
    apply MPbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
      |intros ? ? ? ? H; exact H|].
    intros ? ? ? [H1 H2]; split; [apply (proj2 (Pm_unfold n _ _ _ _)); intros _; exact H1|exact H2].
  Qed.

  Lemma Pm_0 n W Ψ T p : ¬ olt ozero n → Pm κ cm n W Ψ T p.
  Proof. intros H. apply Pm_iff. by intros H0. Qed.
End mequations.

(** ** Mode None reads the protocols and points alone

    At mode None every counter condition holds, so a clause reads the
    environment only through [mproj]. [MEsteps_none_iff] compares the
    clauses at mode None with the counter-free clauses [Esteps], and
    [mnone_indep] shows that V and E at mode None read neither counters,
    tickets nor the frame. *)

Section none.
  Context (κ : ctable).
  Implicit Types (Ψ : menv) (Θ : senv).

  (** Readers below n that read the protocols and points alone. *)
  Definition vinv (n : Ix) (Vl : Ix → mvrel) : Prop :=
    ∀ j, olt j n → ∀ W Ψ1 Ψ2 T v, mproj Ψ1 = mproj Ψ2 → Vl j W Ψ1 T v ↔ Vl j W Ψ2 T v.
  Definition einv (n : Ix) (El : Ix → merel) : Prop :=
    ∀ j, olt j n → ∀ W Ψ1 Ψ2 T F d1 d2 e, mproj Ψ1 = mproj Ψ2 → El j W Ψ1 T F d1 e ↔ El j W Ψ2 T F d2 e.
  Definition vinv0 (VN : mvrel) : Prop :=
    ∀ W Ψ1 Ψ2 T v, mproj Ψ1 = mproj Ψ2 → VN W Ψ1 T v ↔ VN W Ψ2 T v.
  Definition einv0 (X : merel) : Prop :=
    ∀ W Ψ1 Ψ2 T F d1 d2 e, mproj Ψ1 = mproj Ψ2 → X W Ψ1 T F d1 e ↔ X W Ψ2 T F d2 e.

  Lemma vinv_l n Vl : vinv n Vl → ∀ j, olt j n → ∀ W Ψ1 Ψ2 T v,
    mproj Ψ1 = mproj Ψ2 → Vl j W Ψ1 T v → Vl j W Ψ2 T v.
  Proof. intros H j Hj W Ψ1 Ψ2 T v Hp. by apply H. Qed.
  Lemma einv_l n El : einv n El → ∀ j, olt j n → ∀ W Ψ1 Ψ2 T F d1 d2 e,
    mproj Ψ1 = mproj Ψ2 → El j W Ψ1 T F d1 e → El j W Ψ2 T F d2 e.
  Proof. intros H j Hj W Ψ1 Ψ2 T F d1 d2 e Hp. by apply H. Qed.
  Lemma vinv0_l VN : vinv0 VN → ∀ W Ψ1 Ψ2 T v, mproj Ψ1 = mproj Ψ2 → VN W Ψ1 T v → VN W Ψ2 T v.
  Proof. intros H W Ψ1 Ψ2 T v Hp. by apply H. Qed.
  Lemma einv0_l X : einv0 X → ∀ W Ψ1 Ψ2 T F d1 d2 e,
    mproj Ψ1 = mproj Ψ2 → X W Ψ1 T F d1 e → X W Ψ2 T F d2 e.
  Proof. intros H W Ψ1 Ψ2 T F d1 d2 e Hp. by apply H. Qed.

  (** The counter-free readers. *)
  Definition pV (Vl : Ix → mvrel) : Ix → vrel := λ j W Θ T v, Vl j W (mlift Θ) T v.
  Definition pE (El : Ix → merel) : Ix → erel := λ j W Θ T F e, El j W (mlift Θ) T F None e.
  Definition pV0 (VN : mvrel) : vrel := λ W Θ T v, VN W (mlift Θ) T v.
  Definition pE0 (X : merel) : erel := λ W Θ T F e, X W (mlift Θ) T F None e.

  Lemma mat_cost_E_none n c El X W Ψ T F d e :
    einv n El → einv0 X →
    mat_cost_E n c El X W Ψ T F d e ↔ at_cost_E n c (pE El) (pE0 X) W (mproj Ψ) T F e.
  Proof.
    intros HEl HX. unfold mat_cost_E, at_cost_E, pE, pE0. split; intros [H1 H2]; split.
    - intros Hc. eapply (einv0_l _ HX _ Ψ); [by rewrite mproj_mlift|eauto].
    - intros Hc j Hj. eapply (einv_l _ _ HEl j (oadd_lt _ _ _ Hc Hj) _ Ψ); [by rewrite mproj_mlift|eauto].
    - intros Hc. eapply (einv0_l _ HX _ (mlift (mproj Ψ)) _ _ _ None); [by rewrite mproj_mlift|eauto].
    - intros Hc j Hj. eapply (einv_l _ _ HEl j (oadd_lt _ _ _ Hc Hj) _ (mlift (mproj Ψ)) _ _ _ None);
        [by rewrite mproj_mlift|eauto].
  Qed.

  Lemma mat_cost_V_none n c Vl VN W Ψ T v :
    vinv n Vl → vinv0 VN →
    mat_cost_V n c Vl VN W Ψ T v ↔ at_cost_V n c (pV Vl) (pV0 VN) W (mproj Ψ) T v.
  Proof.
    intros HVl HV. unfold mat_cost_V, at_cost_V, pV, pV0. split; intros [H1 H2]; split.
    - intros Hc. apply (vinv0_l _ HV _ Ψ); [by rewrite mproj_mlift|eauto].
    - intros Hc j Hj Hj'. apply (vinv_l _ _ HVl j Hj _ Ψ); [by rewrite mproj_mlift|eauto].
    - intros Hc. apply (vinv0_l _ HV _ (mlift (mproj Ψ))); [by rewrite mproj_mlift|eauto].
    - intros Hc j Hj Hj'. apply (vinv_l _ _ HVl j Hj _ (mlift (mproj Ψ))); [by rewrite mproj_mlift|eauto].
  Qed.

  Lemma MVarr_none_iff n Vl El VNa ENb T1 U ub lb c a W Ψ v :
    vinv n Vl → einv n El →
    (∀ j, ole j n → ∀ W Ψ1 Ψ2 w, mproj Ψ1 = mproj Ψ2 → VNa j W Ψ1 w ↔ VNa j W Ψ2 w) →
    (∀ j, ole j n → ∀ W Ψ1 Ψ2 F e, mproj Ψ1 = mproj Ψ2 → ENb j W Ψ1 F e ↔ ENb j W Ψ2 F e) →
    MVarr κ None n Vl El VNa ENb T1 U ub lb c a W Ψ v ↔
    Varr κ n (pV Vl) (pE El) (λ j W Θ w, VNa j W (mlift Θ) w) (λ j W Θ F e, ENb j W (mlift Θ) F e)
      T1 U ub lb W (mproj Ψ) v.
  Proof.
    intros HVl HEl HVa HB. unfold pV, pE. split.
    - intros (e & -> & Hlb & _ & H). exists e. split_and!; [done|done|].
      intros W' j Θ' w F HW Hj Hd Hub.
      destruct (H W' j Ψ (mlift Θ') w F HW Hj ltac:(by apply mdisj_lift) Hub eq_refl I) as [H1 H2].
      assert (mproj (Ψ ∪ mlift Θ') = mproj (mlift (mproj Ψ ∪ Θ'))) as Hp
        by (by rewrite mproj_union, !mproj_mlift).
      split.
      + intros Hjn Hw. eapply (einv_l _ _ HEl j Hjn _ (Ψ ∪ mlift Θ') _ _ _ c None); [done|]. by apply H1.
      + intros Hb Hw. assert (ole j n) as Hjn by (rewrite Hb, oadd_0 in Hj; done).
        apply (proj1 (HB j Hjn _ (Ψ ∪ mlift Θ') _ _ _ Hp)). by apply H2.
    - intros (e & -> & Hlb & H). exists e. split_and!; [done|done|done|].
      intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp _.
      assert (mproj Ψ ##ₘ mproj Ψ') as Hd' by (rewrite <-Hp; by apply mdisj).
      destruct (H W' j (mproj Ψ') w F HW Hj Hd' Hub) as [H1 H2].
      assert (mproj (Ψ0 ∪ Ψ') = mproj (mlift (mproj Ψ ∪ mproj Ψ'))) as Hq
        by (by rewrite mproj_union, mproj_mlift, Hp).
      split.
      + intros Hjn Hw. eapply (einv_l _ _ HEl j Hjn _ _ _ _ _ None c _ (eq_sym Hq)). apply H1; [done|].
        apply (vinv_l _ _ HVl j Hjn _ Ψ'); [by rewrite mproj_mlift|done].
      + intros Hb Hw. assert (ole j n) as Hjn by (rewrite Hb, oadd_0 in Hj; done).
        apply (proj2 (HB j Hjn _ _ _ _ _ Hq)). apply H2; [done|].
        apply (proj1 (HVa j Hjn W' Ψ' (mlift (mproj Ψ')) w ltac:(by rewrite mproj_mlift))). done.
  Qed.

  Section steps.
    Context (n : Ix) (Vl : Ix → mvrel) (El : Ix → merel) (VN : mvrel) (X : merel).
    Context (HVl : vinv n Vl) (HEl : einv n El) (HVN : vinv0 VN) (HX : einv0 X).

    Local Lemma Hac c W Ψ T F d e :
      mat_cost_E n c El X W Ψ T F d e ↔ at_cost_E n c (pE El) (pE0 X) W (mproj Ψ) T F e.
    Proof. by apply mat_cost_E_none. Qed.

    Local Lemma HacV c W Ψ T v :
      mat_cost_V n c Vl VN W Ψ T v ↔ at_cost_V n c (pV Vl) (pV0 VN) W (mproj Ψ) T v.
    Proof. by apply mat_cost_V_none. Qed.

    Local Lemma Hac'_l c W Ψ Θ T F d e :
      mproj Ψ = Θ →
      mat_cost_E n c El X W Ψ T F d e → at_cost_E n c (pE El) (pE0 X) W Θ T F e.
    Proof. intros <-. by apply mat_cost_E_none. Qed.

    Local Lemma Hac'_r c W Ψ Θ T F d e :
      mproj Ψ = Θ →
      at_cost_E n c (pE El) (pE0 X) W Θ T F e → mat_cost_E n c El X W Ψ T F d e.
    Proof. intros <-. by apply mat_cost_E_none. Qed.

    Lemma MEsteps_none_iff W Ψ T F d e :
      MEsteps κ None n Vl El VN X W Ψ T F d e ↔
      Esteps κ n (pV Vl) (pE El) (pV0 VN) (pE0 X) W (mproj Ψ) T F e.
    Proof.
      split.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!.
        + intros e' Hs. apply (proj1 (Hac _ _ _ _ _ d _)). by apply H1.
        + intros e' Hs. destruct (H3 e' Hs) as [_ A]. eapply Hac'_l; [|exact A]. by rewrite mproj_mtick.
        + intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & m1 & m2 & HW & _ & A).
          exists S, π, W'. split; [done|]. eapply Hac'_l; [|exact A]. by rewrite mproj_mnew.
        + intros v e' Hs. destruct (H4 v e' Hs) as (ΨM & Ψr & A1 & -> & A4 & A5).
          exists (mproj ΨM), (mproj Ψr). split_and!; [by apply mdisj|by rewrite mproj_union| |exact (proj1 (Hac _ _ _ _ _ _ _) A5)].
          apply (MVarr_none_iff n Vl El _ _ _ _ _ _ _ _ W ΨM v HVl HEl) in A4.
          * revert A4. apply Varr_mono; [by intros|by intros| |by intros].
            intros _ j _ W0 Θ0 w [-> ->]. split; [apply mlift_empty|done].
          * intros j _ W0 Ψ1 Ψ2 w Hp. rewrite <-!mproj_empty_iff, Hp. done.
          * intros j _ W0 Ψ1 Ψ2 F0 e0 Hp. by apply HX.
        + intros o w e' Hs.
          destruct (H5 o w e' Hs) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & Hbe & A2 & A3 & A4 & _ & A6 & A7).
          exists S0, x, m, U, S, (mproj ΨM), (mproj Ψr). split_and!.
          * apply lookup_mproj_Some. eauto.
          * done.
          * done.
          * by apply mdisj.
          * by rewrite <-mproj_delete, A4, mproj_union.
          * pose proof (proj1 (HacV _ _ _ _ _) A6) as A6'. by rewrite mproj_mtick in A6'.
          * eapply Hac'_l; [|exact A7]. by rewrite mproj_insert, mproj_mtick.
        + intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & fm & m & U & S & A1 & Hbe & A2 & _ & A3).
          exists S0, x, m, U, S. split_and!; [apply lookup_mproj_Some; eauto|done|done|].
          intros j Θin Hj Hd Hw. pose proof (c_take_lt κ n j Hj) as Hjn.
          unfold pE. eapply (einv_l _ _ HEl j Hjn _ (<[o := ((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ mlift Θin) _ _ _ (ftick d)).
          { by rewrite mproj_union, mproj_insert, mproj_mtick, !mproj_mlift. }
          apply A3; [done|by apply mdisj_lift|exact Hw].
        + intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & fm & A1 & Hbe & A2 & _ & A3).
          exists S0, x. split_and!; [apply lookup_mproj_Some; eauto|done|done|].
          eapply Hac'_l; [|exact A3]. by rewrite mproj_mtick, mproj_delete.
        + intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & _ & A3).
          exists S0, x, S1, S2. split_and!; [apply lookup_mproj_Some; eauto|done|done|].
          eapply Hac'_l; [|exact A3]. by rewrite mproj_insert, mproj_mtick.
        + intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & fm & S1 & S2 & A1 & Hbe & A2 & _ & A3).
          exists S0, x, S1, S2. split_and!; [apply lookup_mproj_Some; eauto|done|done|].
          eapply Hac'_l; [|exact A3]. by rewrite mproj_insert, mproj_mtick.
        + intros os e' Hs.
          destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & _ & A6).
          exists o1, o2, S1, S2, x. split_and!; [done|done|apply lookup_mproj_Some; eauto
            |apply lookup_mproj_Some; eauto|done|].
          eapply Hac'_l; [|exact A6]. by rewrite !mproj_delete.
        + intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & fm & A1 & A2 & A3).
          exists S0, x. split_and!; [apply lookup_mproj_Some; eauto|done|].
          eapply Hac'_l; [|exact A3]. by rewrite mproj_delete.
      - intros (H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!.
        + intros e' Hs. apply (proj2 (Hac _ _ _ _ _ d _)). by apply H1.
        + intros e' Hs. split; [done|]. eapply Hac'_r; [|exact (H3 e' Hs)]. by rewrite mproj_mtick.
        + intros c e' Hs Hc. destruct (H2 c e' Hs Hc) as (S & π & W' & HW & A).
          exists S, π, W', tinf, tinf. split_and!; [done|done|].
          eapply Hac'_r; [|exact A]. by rewrite mproj_mnew.
        + intros v e' Hs. destruct (H4 v e' Hs) as (ΘM & Θr & A1 & A2 & A4 & A5).
          destruct (msplit Ψ ΘM Θr A1 A2) as (ΨM & Ψr & -> & Hd & <- & <-).
          exists ΨM, Ψr. split_and!; [done|done| |exact (proj2 (Hac _ _ _ _ _ _ _) A5)].
          apply (MVarr_none_iff n Vl El _ _ _ _ _ _ _ _ W ΨM v HVl HEl).
          * intros j _ W0 Ψ1 Ψ2 w Hp. rewrite <-!mproj_empty_iff, Hp. done.
          * intros j _ W0 Ψ1 Ψ2 F0 e0 Hp. by apply HX.
          * revert A4. apply Varr_mono; [by intros|by intros| |by intros].
            intros _ j _ W0 Θ0 w [H0 ->]. split; [by apply mlift_empty_iff|done].
        + intros o w e' Hs.
          destruct (H5 o w e' Hs) as (S0 & x & m & U & S & ΘM & Θr & A1 & Hbe & A2 & A3 & A4 & A6 & A7).
          apply lookup_mproj_Some in A1 as [fm A1].
          destruct (msplit (delete o Ψ) ΘM Θr A3 ltac:(by rewrite mproj_delete)) as (ΨM & Ψr & HΨ & Hd & <- & <-).
          exists S0, x, fm, m, U, S, ΨM, Ψr. split_and!; [done|done|done|done|done|done| |].
          * apply (proj2 (HacV _ _ _ _ _)). by rewrite mproj_mtick.
          * eapply Hac'_r; [|exact A7]. by rewrite mproj_insert, mproj_mtick.
        + intros o w e' Hs. destruct (H6 o w e' Hs) as (S0 & x & m & U & S & A1 & Hbe & A2 & A3).
          apply lookup_mproj_Some in A1 as [fm A1].
          exists S0, x, fm, m, U, S. split_and!; [done|done|done|done|].
          intros j Ψin Hj Hd Hw. pose proof (c_take_lt κ n j Hj) as Hjn.
          eapply (einv_l _ _ HEl j Hjn _ (mlift (<[o := (S, x⁺)]> (mproj Ψ) ∪ mproj Ψin)) _ _ _ None).
          { by rewrite mproj_union, mproj_insert, mproj_mtick, mproj_mlift. }
          apply A3; [done|by apply mdisj|]. unfold pV. apply (vinv_l _ _ HVl j Hjn _ Ψin); [by rewrite mproj_mlift|done].
        + intros o e' Hs. destruct (H7 o e' Hs) as (S0 & x & A1 & Hbe & A2 & A3).
          apply lookup_mproj_Some in A1 as [fm A1].
          exists S0, x, fm. split_and!; [done|done|done|done|].
          eapply Hac'_r; [|exact A3]. by rewrite mproj_mtick, mproj_delete.
        + intros o i e' Hs. destruct (H8 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
          apply lookup_mproj_Some in A1 as [fm A1].
          exists S0, x, fm, S1, S2. split_and!; [done|done|done|done|].
          eapply Hac'_r; [|exact A3]. by rewrite mproj_insert, mproj_mtick.
        + intros o i e' Hs. destruct (H9 o i e' Hs) as (S0 & x & S1 & S2 & A1 & Hbe & A2 & A3).
          apply lookup_mproj_Some in A1 as [fm A1].
          exists S0, x, fm, S1, S2. split_and!; [done|done|done|done|].
          eapply Hac'_r; [|exact A3]. by rewrite mproj_insert, mproj_mtick.
        + intros os e' Hs.
          destruct (H10 os e' Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
          apply lookup_mproj_Some in A3 as [fm1 A3]. apply lookup_mproj_Some in A4 as [fm2 A4].
          exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|done|].
          eapply Hac'_r; [|exact A6]. by rewrite !mproj_delete.
        + intros o e' Hs. destruct (H11 o e' Hs) as (S0 & x & A1 & A2 & A3).
          apply lookup_mproj_Some in A1 as [fm A1].
          exists S0, x, fm. split_and!; [done|done|].
          eapply Hac'_r; [|exact A3]. by rewrite mproj_delete.
    Qed.

    Lemma MEbody_none_iff W Ψ T F d e :
      MEbody κ None n Vl El VN X W Ψ T F d e ↔
      Ebody κ n (pV Vl) (pE El) (pV0 VN) (pE0 X) W (mproj Ψ) T F e.
    Proof.
      split; intros [A B]; split.
      - intros Hi. unfold pV0. apply (vinv0_l _ HVN _ Ψ); [by rewrite mproj_mlift|by apply A].
      - intros Hni W1 HW1. exact (proj1 (MEsteps_none_iff _ _ _ _ _ _) (B Hni W1 HW1)).
      - intros Hi. apply (vinv0_l _ HVN _ (mlift (mproj Ψ))); [by rewrite mproj_mlift|by apply A].
      - intros Hni W1 HW1. exact (proj2 (MEsteps_none_iff _ _ _ _ _ _) (B Hni W1 HW1)).
    Qed.
  End steps.

  Lemma MEind_none n Vl El VN :
    vinv n Vl → einv n El → vinv0 VN → einv0 (MEind κ None n Vl El VN).
  Proof.
    intros HVl HEl HVN.
    assert (∀ W Ψ T F d e, MEind κ None n Vl El VN W Ψ T F d e →
              ∀ Ψb db, mproj Ψ = mproj Ψb → MEind κ None n Vl El VN W Ψb T F db e) as Hgen.
    { refine (MEind_ind' κ None n Vl El VN _ _).
      intros W Ψ T F d e H0 Ψb db Hp.
      set (X' := λ (W : world) (Ψ : menv) (T : ty) (F : gset point) (d : fuel) (e : expr), ∃ (Ψa : menv) (da : fuel), mproj Ψa = mproj Ψ ∧
                   ∀ Ψc dc, mproj Ψa = mproj Ψc → MEind κ None n Vl El VN W Ψc T F dc e).
      assert (einv0 X') as HX'.
      { intros W0 Ψ1 Ψ2 T0 F0 d1 d2 e0 Hp12. unfold X'.
        split; intros (Ψa & da & Ha & Hc); exists Ψa, da; (split; [|done]); congruence. }
      assert (MEbody κ None n Vl El VN X' W Ψ T F d e) as H1.
      { revert H0. apply MEbody_mono; [intros; reflexivity|by intros|by intros|by intros|..].
        - intros W0 Ψ0 F0 d0 e0 [_ HΦ]. exists Ψ0, d0. split; [done|exact HΦ].
        - intros W0 Ψ0 F0 e0 [_ HΦ]. exists Ψ0, None. split; [done|exact HΦ]. }
      apply (proj1 (MEbody_none_iff n Vl El VN X' HVl HEl HVN HX' W Ψ T F d e)) in H1. rewrite Hp in H1.
      apply (proj2 (MEbody_none_iff n Vl El VN X' HVl HEl HVN HX' W Ψb T F db e)) in H1.
      constructor. revert H1. apply MEbody_mono; [intros; reflexivity|by intros|by intros|by intros|..].
      - intros W0 Ψ0 F0 d0 e0 (Ψa & da & Ha & Hc). by apply Hc.
      - intros W0 Ψ0 F0 e0 (Ψa & da & Ha & Hc). by apply Hc. }
    intros W Ψ1 Ψ2 T F d1 d2 e Hp.
    split; intros H; [exact (Hgen _ _ _ _ _ _ H _ _ Hp)|exact (Hgen _ _ _ _ _ _ H _ _ (eq_sym Hp))].
  Qed.

  Lemma MVbody_none k : ∀ n Vl El W Ψ1 Ψ2 T v,
    vinv n Vl → einv n El → mproj Ψ1 = mproj Ψ2 →
    MVbody κ None n Vl El k W Ψ1 T v → MVbody κ None n Vl El k W Ψ2 T v.
  Proof.
    induction k as [|k IH]; intros n Vl El W Ψ1 Ψ2 T v HVl HEl Hp; [done|].
    assert (∀ j, ole j n → vinv j Vl ∧ einv j El) as Hb.
    { intros j Hj. split; intros i Hi; [apply HVl|apply HEl]; exact (olt_trans_le _ _ _ Hi Hj). }
    assert (∀ j, ole j n → vinv0 (MVbody κ None j Vl El k)) as HIk.
    { intros j Hj W0 Ψa Ψb T0 v0 Hab. destruct (Hb j Hj) as [Hb1 Hb2].
      split; intros H; [exact (IH _ _ _ _ _ _ _ _ Hb1 Hb2 Hab H)|exact (IH _ _ _ _ _ _ _ _ Hb1 Hb2 (eq_sym Hab) H)]. }
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1];
      cbn [MVbody].
    - intros [-> ->]. split; [|done]. apply mproj_empty_iff. by rewrite <-Hp, mproj_empty.
    - intros H.
      assert (∀ j, ole j n → ∀ W Ψa Ψb w, mproj Ψa = mproj Ψb →
                MVbody κ None j Vl El k W Ψa T1 w ↔ MVbody κ None j Vl El k W Ψb T1 w) as HA.
      { intros j Hj W0 Ψa Ψb w Hab. exact (HIk j Hj W0 Ψa Ψb T1 w Hab). }
      assert (∀ j, ole j n → ∀ W Ψa Ψb F e, mproj Ψa = mproj Ψb →
                MEind κ None j Vl El (MVbody κ None j Vl El k) W Ψa U F c e ↔
                MEind κ None j Vl El (MVbody κ None j Vl El k) W Ψb U F c e) as HB.
      { intros j Hj W0 Ψa Ψb F0 e0 Hab. destruct (Hb j Hj) as [Hb1 Hb2].
        exact (MEind_none j Vl El _ Hb1 Hb2 (HIk j Hj) W0 Ψa Ψb U F0 c c e0 Hab). }
      apply (proj2 (MVarr_none_iff n _ _ _ _ _ _ _ _ _ _ W Ψ2 v HVl HEl HA HB)).
      rewrite <-Hp. exact (proj1 (MVarr_none_iff n _ _ _ _ _ _ _ _ _ _ W Ψ1 v HVl HEl HA HB) H).
    - intros (v1 & v2 & Ψa & Ψb & -> & Hd & -> & H1 & H2).
      destruct (msplit_same _ _ _ _ Hp eq_refl Hd) as (Ψa' & Ψb' & -> & Hd' & Ha & Hb').
      exists v1, v2, Ψa', Ψb'. split_and!; [done|done|done|apply (IH _ _ _ _ Ψa)|apply (IH _ _ _ _ Ψb)]; done.
    - intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v'; split; [done| |done|];
        (eapply IH; [done|done|exact Hp|exact H]).
    - intros [-> Hr]. split; [|exact Hr]. apply mproj_empty_iff. by rewrite <-Hp, mproj_empty.
    - intros (o & s' & fm & -> & -> & Hs & _).
      rewrite mproj_singleton in Hp. destruct (mproj_singleton_inv Ψ2 o (s', x) (eq_sym Hp)) as [fm' ->].
      exists o, s', fm'. by split_and!.
    - intros (xs & Hxs & H). exists xs. split; [done|]. eapply IH; [done|done|exact Hp|exact H].
    - intros H xs Hxs. eapply IH; [done|done|exact Hp|by apply H].
    - intros H ss Hss Hsc Hsi. eapply IH; [done|done|exact Hp|by apply H].
    - intros (Hv & Hlb & _ & H). split_and!; [done|by rewrite <-Hp|done|].
      intros W' Ψ0 HW HC Hp0 _. apply (H W' Ψ0); [done|done|by rewrite Hp|done].
    - intros (Hlb & HC & H). split_and!; [by rewrite <-Hp|done|]. eapply IH; [done|done|exact Hp|exact H].
  Qed.

  (** V and E at mode None read neither counters, tickets nor the frame. *)
  Lemma mnone_indep n :
    (∀ W Ψ1 Ψ2 T v, mproj Ψ1 = mproj Ψ2 → Vm κ None n W Ψ1 T v ↔ Vm κ None n W Ψ2 T v) ∧
    (∀ W Ψ1 Ψ2 T F d1 d2 e, mproj Ψ1 = mproj Ψ2 →
       Em κ None n W Ψ1 T F d1 e ↔ Em κ None n W Ψ2 T F d2 e).
  Proof.
    induction n as [n IH] using oind.
    assert (vinv n (Vm κ None)) as HVl by (intros j Hj; apply (IH j Hj)).
    assert (einv n (Em κ None)) as HEl by (intros j Hj; apply (IH j Hj)).
    assert (∀ W Ψ1 Ψ2 T v, mproj Ψ1 = mproj Ψ2 → Vm κ None n W Ψ1 T v ↔ Vm κ None n W Ψ2 T v) as HV.
    { intros W Ψ1 Ψ2 T v Hp. rewrite !Vm_unfold.
      split; intros H; [exact (MVbody_none _ _ _ _ _ _ _ _ _ HVl HEl Hp H)
                       |exact (MVbody_none _ _ _ _ _ _ _ _ _ HVl HEl (eq_sym Hp) H)]. }
    split; [exact HV|].
    intros W Ψ1 Ψ2 T F d1 d2 e Hp. rewrite !Em_unfold. by apply MEind_none.
  Qed.

  Lemma Vm_none n W Ψ1 Ψ2 T v :
    mproj Ψ1 = mproj Ψ2 → Vm κ None n W Ψ1 T v ↔ Vm κ None n W Ψ2 T v.
  Proof. apply mnone_indep. Qed.

  Lemma Em_none n W Ψ1 Ψ2 T F d1 d2 e :
    mproj Ψ1 = mproj Ψ2 → Em κ None n W Ψ1 T F d1 e ↔ Em κ None n W Ψ2 T F d2 e.
  Proof. apply mnone_indep. Qed.

  (** At mode None a value is a value of the counter-free relation. *)
  Lemma Vm_none_rel n W Ψ T v : Vm κ None n W Ψ T v ↔ Vrel κ n W (mproj Ψ) T v.
  Proof. apply Vm_none. by rewrite mproj_mlift. Qed.

  Lemma Em_none_rel n W Ψ T F d e : Em κ None n W Ψ T F d e ↔ Erel κ n W (mproj Ψ) T F e.
  Proof. apply Em_none. by rewrite mproj_mlift. Qed.

End none.

(** ** Characteristic equations of mode None

    The relation of deadlock freedom and of liveness through the
    counter-free clauses: one equation per type constructor for V, and one
    per positive level for E and P with an induction principle over the
    steps of cost 0. Later proofs at mode None use only these. *)

Section equations.
  Context (κ : ctable).

  Lemma Vm_lift n W Ψ T v : Vm κ None n W Ψ T v → Vm κ None n W (mlift (mproj Ψ)) T v.
  Proof. apply Vm_none. by rewrite mproj_mlift. Qed.

  Lemma Vrel_unit_iff n W Θ v : Vrel κ n W Θ TUnit v ↔ Θ = ∅ ∧ v = EUnit.
  Proof. unfold Vrel. rewrite Vm_unit_iff, mlift_empty_iff. done. Qed.

  Lemma Vrel_sess_iff n W Θ s x a v mt :
    Vrel κ n W Θ (TSess s x a mt) v ↔ ∃ o s', v = Chan o ∧ Θ = {[o := (s', x)]} ∧ seqv s' s.
  Proof.
    unfold Vrel. rewrite Vm_sess_iff. split.
    - intros (o & s' & fm & -> & HΘ & Hs & _). exists o, s'. split_and!; [done| |done].
      by rewrite <-(mproj_mlift Θ), HΘ, mproj_singleton.
    - intros (o & s' & -> & -> & Hs). exists o, s', (None, tinf). split_and!; [done| |done|done].
      apply mlift_singleton.
  Qed.

  Lemma Vrel_prod_iff n W Θ T1 U v :
    Vrel κ n W Θ (TProd T1 U) v ↔
    ∃ v1 v2 Θ1 Θ2, v = Pair v1 v2 ∧ Θ1 ##ₘ Θ2 ∧ Θ = Θ1 ∪ Θ2 ∧
      Vrel κ n W Θ1 T1 v1 ∧ Vrel κ n W Θ2 U v2.
  Proof.
    unfold Vrel. rewrite Vm_prod_iff. split.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & HΘ & H1 & H2).
      exists v1, v2, (mproj Ψ1), (mproj Ψ2). split_and!.
      + done.
      + by apply mdisj.
      + by rewrite <-mproj_union, <-HΘ, mproj_mlift.
      + by apply Vm_lift.
      + by apply Vm_lift.
    - intros (v1 & v2 & Θ1 & Θ2 & -> & Hd & -> & H1 & H2).
      exists v1, v2, (mlift Θ1), (mlift Θ2). split_and!; [done| |apply mlift_union|done|done].
      apply mdisj. by rewrite !mproj_mlift.
  Qed.

  Lemma Vrel_sum_iff n W Θ T1 U v :
    Vrel κ n W Θ (TSum T1 U) v ↔
    (∃ v', v = Inj false v' ∧ Vrel κ n W Θ T1 v') ∨ (∃ v', v = Inj true v' ∧ Vrel κ n W Θ U v').
  Proof. unfold Vrel. by rewrite Vm_sum_iff. Qed.

  (** The arrow reads its body at every level j with j + κ(β) ≤ n. *)
  Definition Varr_rel (n : Ix) (T1 U : ty) (ub : ubound) (lb : lbound) (W : world) (Θ : senv)
      (v : expr) : Prop :=
    ∃ e, v = Lam e ∧ lbx_le W lb (senv_heads Θ) ∧
      ∀ W' j Θ' w F, W ⊑ W' → ole (oadd j (c_beta κ)) n → Θ ##ₘ Θ' → ub_ltu W' ub F →
        Vrel κ j W' Θ' T1 w → Erel κ j W' (Θ ∪ Θ') U F (subst1 w e).

  Lemma Varr_rel_iff n T1 U ub lb W Θ v :
    Varr κ n (Vrel κ) (Erel κ) (λ j W Θ w, Vrel κ j W Θ T1 w) (λ j W Θ F e, Erel κ j W Θ U F e)
      T1 U ub lb W Θ v ↔ Varr_rel n T1 U ub lb W Θ v.
  Proof.
    split; intros (e & -> & Hlb & H); exists e; (split; [done|]); (split; [done|]).
    - intros W' j Θ' w F HW Hj Hd Hub Hw. destruct (H W' j Θ' w F HW Hj Hd Hub) as [H1 H2].
      destruct (decide (c_beta κ = 0)) as [Hb|Hb]; [by apply H2|].
      apply H1; [exact (oadd_lt _ _ _ Hb Hj)|done].
    - intros W' j Θ' w F HW Hj Hd Hub. split; [intros Hjn Hw; by apply H|]. intros _ Hw. by apply H.
  Qed.

  Lemma Vrel_lolli_iff n W Θ ub lb c T1 U a v :
    Vrel κ n W Θ (TLolli ub lb c T1 U a) v ↔ Varr_rel n T1 U ub lb W Θ v.
  Proof.
    unfold Vrel. rewrite Vm_lolli_iff. split.
    - intros (e & -> & Hlb & _ & H). exists e.
      rewrite ?mproj_mlift in *. split_and!; [done|done|].
      intros W' j Θ' w F HW Hj Hd Hub Hw.
      pose proof (H W' j (mlift Θ) (mlift Θ') w F HW Hj ltac:(by apply mdisj; rewrite !mproj_mlift)
                    Hub (mproj_mlift Θ) I Hw) as HE.
      unfold Erel. refine (proj1 (Em_none κ j W' (mlift Θ ∪ mlift Θ') (mlift (Θ ∪ Θ')) U F c None
        (subst1 w e) _) HE). by rewrite mproj_union, !mproj_mlift.
    - intros (e & -> & Hlb & H). exists e.
      split_and!; [done|by rewrite mproj_mlift|done|].
      intros W' j Ψ0 Ψ' w F HW Hj Hd Hub Hp _ Hw.
      rewrite mproj_mlift in Hp.
      assert (Θ ##ₘ mproj Ψ') as Hd' by (rewrite <-Hp; by apply mdisj).
      pose proof (H W' j (mproj Ψ') w F HW Hj Hd' Hub (proj1 (Vm_none_rel κ j W' Ψ' T1 w) Hw)) as HE.
      apply (proj2 (Em_none_rel κ j W' (Ψ0 ∪ Ψ') U F c (subst1 w e))). by rewrite mproj_union, Hp.
  Qed.

  Lemma Vrel_box_iff n W Θ ub c U v :
    Vrel κ n W Θ (TBox ub c U) v ↔
    Θ = ∅ ∧ ∃ e, v = EBox e ∧
      ∀ W' j F, W ⊑ W' → ole (oadd j (c_force κ)) n → ub_ltu W' (ubound_of ub) F →
        Erel κ j W' ∅ U F (subst1 (EBox e) e).
  Proof.
    unfold Vrel. rewrite Vm_box_iff, mlift_empty_iff. unfold Erel. rewrite mlift_empty.
    split; intros [-> (e & -> & H)]; (split; [done|]); exists e; (split; [done|]).
    - intros W' j F HW Hj Hub.
      refine (proj1 (Em_none κ j _ ∅ ∅ _ _ c None _ eq_refl) _). by apply H.
    - intros W' j F HW Hj Hub.
      refine (proj1 (Em_none κ j _ ∅ ∅ _ _ None c _ eq_refl) _). by apply H.
  Qed.

  Lemma Vrel_allp_iff n W Θ m T1 v :
    Vrel κ n W Θ (TAllP m T1) v ↔ ∀ xs, length xs = m → Vrel κ n W Θ (ty_inst xs T1) v.
  Proof. unfold Vrel. by rewrite Vm_allp_iff. Qed.

  Lemma Vrel_alls_iff n W Θ kk T1 v :
    Vrel κ n W Θ (TAllS kk T1) v ↔
    ∀ ss, length ss = kk → Forall contractive ss ∧ Forall sscoped ss →
      Vrel κ n W Θ (sinst_ty (slist ss) T1) v.
  Proof.
    unfold Vrel. rewrite Vm_alls_iff. split.
    - intros H ss Hss Hsc. by apply H.
    - intros H ss Hss Hsc _. by apply H.
  Qed.

  Lemma Vrel_imp_iff n W Θ lb C T1 a v :
    Vrel κ n W Θ (TImp lb C T1 a) v ↔
    is_val v ∧ lbx_le W lb (senv_heads Θ) ∧
      ∀ W', W ⊑ W' → wholds W' C [] → Vrel κ n W' Θ T1 v.
  Proof.
    unfold Vrel. rewrite Vm_imp_iff, mproj_mlift. split.
    - intros (Hv & Hl & _ & H). split_and!; [done|done|]. intros W' HW HC.
      apply H; [done|done|by rewrite mproj_mlift|done].
    - intros (Hv & Hl & H). split_and!; [done|done|done|]. intros W' Ψ0 HW HC Hp _.
      apply (proj1 (Vm_none κ n W' (mlift Θ) Ψ0 _ v ltac:(by rewrite Hp, mproj_mlift))).
      by apply H.
  Qed.

  Lemma Vrel_tbox_iff n W Θ m kk C ub c U v :
    Vrel κ n W Θ (tbox m kk C ub c U) v ↔
    Θ = ∅ ∧ is_val v ∧
      ∀ W' xs ss, W ⊑ W' → length xs = m → length ss = kk → Forall contractive ss ∧ Forall sscoped ss →
        wholds W' C xs → ∃ e, v = EBox e ∧ ∀ j F, ole (oadd j (c_force κ)) n →
          ub_ltu W' (ubound_of (pt_inst (plist xs) <$> ub)) F →
          Erel κ j W' ∅ (sinst_ty (slist ss) (ty_inst xs U)) F (subst1 (EBox e) e).
  Proof.
    unfold Vrel. rewrite Vm_tbox_iff, mlift_empty_iff. unfold Erel. rewrite mlift_empty.
    split; intros [-> [Hv H]]; (split; [done|]); (split; [done|]).
    - intros W' xs ss HW Hxs Hss Hsc HC.
      destruct (H W' xs ss HW Hxs Hss Hsc I HC) as (e & -> & He). exists e. split; [done|].
      intros j F Hj Hub. refine (proj1 (Em_none κ j _ ∅ ∅ _ _ c None _ eq_refl) _). by apply He.
    - intros W' xs ss HW Hxs Hss Hsc _ HC.
      destruct (H W' xs ss HW Hxs Hss Hsc HC) as (e & -> & He). exists e. split; [done|].
      intros j F Hj Hub. refine (proj1 (Em_none κ j _ ∅ ∅ _ _ None c _ eq_refl) _). by apply He.
  Qed.

  Lemma Vrel_box_eq n W Θ T b1 b2 : subst1 (EBox b1) b1 = subst1 (EBox b2) b2 →
    Vrel κ n W Θ T (EBox b1) → Vrel κ n W Θ T (EBox b2).
  Proof. intros Hb. unfold Vrel. by apply Vm_box_eq. Qed.

  Lemma Vrel_exp_iff n W Θ m T1 v :
    Vrel κ n W Θ (TExP m T1) v ↔ ∃ xs, length xs = m ∧ Vrel κ n W Θ (ty_inst xs T1) v.
  Proof. unfold Vrel. by rewrite Vm_exp_iff. Qed.

  Lemma Vrel_and_iff n W Θ lb C T1 v :
    Vrel κ n W Θ (TAnd lb C T1) v ↔
    lbx_le W lb (senv_heads Θ) ∧ wholds W C [] ∧ Vrel κ n W Θ T1 v.
  Proof. unfold Vrel. by rewrite Vm_and_iff, mproj_mlift. Qed.

  Lemma Vrel_ex_iff n W Θ lb m C T1 v :
    Vrel κ n W Θ (TEx lb m C T1) v ↔
    lbx_le W lb (senv_heads Θ) ∧ ∃ xs, length xs = m ∧ wholds W C xs ∧ Vrel κ n W Θ (ty_inst xs T1) v.
  Proof. unfold Vrel. by rewrite Vm_ex_iff, mproj_mlift. Qed.

  (** An entry that E-Open opens ([ex_open]) has, at an instance σ of
      its points, witnesses at which its constraint holds. *)
  Lemma ty_inst_nil_pup0 σ T : ty_inst [] (pinst_ty (pup 0 σ) T) = pinst_ty σ T.
  Proof.
    unfold ty_inst. rewrite pinst_ty_comp. apply pinst_ty_ext. intros a. unfold compose.
    rewrite pup_0. rewrite <-(pt_inst_pvar (σ a)) at 2. apply pt_inst_ext. intros b.
    unfold plist. simpl. f_equal. lia.
  Qed.

  Lemma Vrel_ex_open n W Θ σ T0 m C T v : ex_open T0 m C T →
    Vrel κ n W Θ (pinst_ty σ T0) v →
    ∃ xs, length xs = m ∧ wholds W (bcs_inst σ C) xs ∧ Vrel κ n W Θ (ty_inst xs (pinst_ty (pup m σ) T)) v.
  Proof.
    destruct 1 as [m T|lb C T]; cbn [pinst_ty].
    - intros (xs & Hxs & H)%Vrel_exp_iff. exists xs. split_and!; [done| |done].
      intros x y Hf. by apply bcs_at_iff in Hf as (? & [] & _).
    - intros (_ & HC & H)%Vrel_and_iff. exists []. rewrite ty_inst_nil_pup0. by split_and!.
  Qed.

  (** *** E and P at every level *)

  Local Lemma Vm_none_vinv n : vinv n (Vm κ None).
  Proof. intros j _ W Ψ1 Ψ2 T v Hp. by apply Vm_none. Qed.

  Local Lemma Em_none_einv n : einv n (Em κ None).
  Proof. intros j _ W Ψ1 Ψ2 T F d1 d2 e Hp. by apply Em_none. Qed.

  Lemma Erel_iff n W Θ T F e :
    Erel κ n W Θ T F e ↔
    Ebody κ n (Vrel κ) (Erel κ) (Vrel κ n) (Erel κ n) W Θ T F e.
  Proof.
    unfold Erel at 1. rewrite Em_iff.
    rewrite (MEbody_none_iff κ n _ _ _ _ (Vm_none_vinv n) (Em_none_einv n)).
    - by rewrite mproj_mlift.
    - intros W' Ψ1 Ψ2 T' v Hp. by apply Vm_none.
    - intros W' Ψ1 Ψ2 T' F' d1 d2 e' Hp. by apply Em_none.
  Qed.

  (** Induction over the steps of cost 0 at one level. *)
  Lemma Erel_ind n (Φ : erel) :
    (∀ W Θ T F e,
       Ebody κ n (Vrel κ) (Erel κ) (Vrel κ n)
         (λ W Θ T F e, Erel κ n W Θ T F e ∧ Φ W Θ T F e) W Θ T F e →
       Φ W Θ T F e) →
    ∀ W Θ T F e, Erel κ n W Θ T F e → Φ W Θ T F e.
  Proof.
    intros Hind W Θ T F e H.
    cut (Φ W (mproj (mlift Θ)) T F e); [by rewrite mproj_mlift|].
    refine (Em_ind κ None n (λ W Ψ T F d e, Φ W (mproj Ψ) T F e) _ W (mlift Θ) T F None e H).
    clear W Θ T F e H. intros W Ψ T F d e H. apply Hind.
    assert (einv0 (λ W Ψ T F d e, Em κ None n W Ψ T F d e ∧ Φ W (mproj Ψ) T F e)) as HX.
    { intros W' Ψ1 Ψ2 T' F' d1 d2 e' Hp. rewrite Hp. by rewrite (Em_none κ n W' Ψ1 Ψ2 T' F' d1 d2 e' Hp). }
    apply (MEbody_none_iff κ n _ _ _ _ (Vm_none_vinv n) (Em_none_einv n)) in H.
    - revert H. apply Ebody_mono; [intros; reflexivity|by intros|by intros|by intros|..].
      + intros W' Θ' F' e' [H1 H2]. split; [done|]. by rewrite mproj_mlift in H2.
      + intros W' Θ' F' e' [H1 H2]. split; [done|]. by rewrite mproj_mlift in H2.
    - intros W' Ψ1 Ψ2 T' v Hp. by apply Vm_none.
    - exact HX.
  Qed.

  Lemma Prel_unfold n W Σ T p :
    Prel κ n W Σ T p ↔ Ptop κ n (Vrel κ) (Prel κ) (Vrel κ n) W Σ T p.
  Proof.
    change (MRelA κ n (MAR W Σ T p) ↔ Ptop κ n (Vrel κ) (Prel κ) (Vrel κ n) W Σ T p).
    rewrite MRel_unfold. cbn [mk_marg].
    assert (∀ W Θ T v, MVtop κ None n (Vm κ None) (Em κ None) W (mlift Θ) T v ↔ Vrel κ n W Θ T v) as HV.
    { intros. unfold Vrel. by rewrite Vm_unfold. }
    split; apply Ptop_mono; intros; first [done|by apply HV].
  Qed.

  (** P at mode None through the counter-free clauses. *)
  Lemma Prel_iff n W Σ T p :
    Prel κ n W Σ T p ↔
    (olt ozero n → Pbody κ n (Vrel κ) (Prel κ) (Vrel κ n) (Prel κ n) W Σ T p).
  Proof.
    rewrite Prel_unfold. unfold Ptop. split.
    - intros H H0. specialize (H H0). destruct H as [W Σ T p H]. revert H.
      apply Pbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
        |intros ? ? ? ? H; exact H|].
      intros ? ? ? H; apply (proj2 (Prel_unfold n _ _ _ _)). intros _. exact H.
    - intros H H0. specialize (H H0). constructor. revert H.
      apply Pbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
        |intros ? ? ? ? H; exact H|].
      intros ? ? ? H; exact (proj1 (Prel_unfold n _ _ _ _) H H0).
  Qed.

  Lemma Prel_ind n (Φ : prel) : olt ozero n →
    (∀ W Σ T p,
       Pbody κ n (Vrel κ) (Prel κ) (Vrel κ n)
         (λ W Σ T p, Prel κ n W Σ T p ∧ Φ W Σ T p) W Σ T p →
       Φ W Σ T p) →
    ∀ W Σ T p, Prel κ n W Σ T p → Φ W Σ T p.
  Proof.
    intros H0 Hind W Σ T p H. apply (proj1 (Prel_unfold n _ _ _ _)) in H. unfold Ptop in H.
    specialize (H H0). revert W Σ T p H.
    apply Pind_ind'. intros W Σ T p H. apply Hind. revert H.
    apply Pbody_mono; [intros; reflexivity|intros ? ? ? ? ? ? H; exact H
      |intros ? ? ? ? H; exact H|].
    intros ? ? ? [H1 H2]; split; [apply (proj2 (Prel_unfold n _ _ _ _)); intros _; exact H1|exact H2].
  Qed.

  Lemma Prel_0 n W Σ T p : ¬ olt ozero n → Prel κ n W Σ T p.
  Proof. intros H. apply Prel_iff. by intros H0. Qed.
End equations.

(** ** P at mode None is the relation of deadlock freedom

    At mode None every clause reads the configuration through its
    erasure and the held ends through the protocols and points of the
    interface. Two liftings of one soup replay each other's steps at the
    same cost ([istep_relift]), so P at mode None over (q, Ξ) is [Prel]
    at the erasure of q and the interface of Ξ ([Pm_none_rel]). *)

Lemma soup_match1 M0 M i e : soup M0 = soup M → M0 !! i = Some e →
  ∃ i', M !! i' = Some e ∧ ∀ e', soup (<[i' := e']> M) = soup (<[i := e']> M0).
Proof.
  intros HM Hi. rewrite (soup_delete M0 i e Hi) in HM. symmetry in HM.
  destruct (soup_extract M _ e HM) as (i' & Hi' & Hd).
  exists i'. split; [done|]. intros e'. rewrite (soup_update M i' e e' Hi'), (soup_update M0 i e e' Hi).
  by rewrite Hd.
Qed.

Lemma soup_match2 M0 M i j e f : soup M0 = soup M → i ≠ j → M0 !! i = Some e → M0 !! j = Some f →
  ∃ i' j', i' ≠ j' ∧ M !! i' = Some e ∧ M !! j' = Some f ∧
    ∀ e' f', soup (<[j' := f']> (<[i' := e']> M)) = soup (<[j := f']> (<[i := e']> M0)).
Proof.
  intros HM Hij Hi Hj.
  destruct (soup_update2 M0 i j e f e f Hij Hi Hj) as [H0 _].
  rewrite H0 in HM. symmetry in HM.
  destruct (soup_extract M _ f HM) as (j' & Hj' & Hdj).
  destruct (soup_extract (delete j' M) _ e Hdj) as (i' & Hi' & Hdi).
  assert (i' ≠ j') as Hij' by (intros ->; by rewrite lookup_delete_eq in Hi').
  rewrite lookup_delete_ne in Hi' by done.
  exists i', j'. split_and!; [done|done|done|]. intros e' f'.
  destruct (soup_update2 M i' j' e f e' f' Hij' Hi' Hj') as [_ ->].
  destruct (soup_update2 M0 i j e f e' f' Hij Hi Hj) as [_ ->].
  rewrite delete_delete, Hdi. done.
Qed.

(** Two liftings of one soup replay each other's steps, with the same
    label and cost. *)
Lemma istep_relift q0 ev0 q0' q :
  erase q0 = erase q → istep q0 ev0 q0' →
  ∃ ev q', istep q ev q' ∧ erase q' = erase q0' ∧ ev_plabel ev = ev_plabel ev0 ∧
           (∀ κ, ev_cost κ ev = ev_cost κ ev0) ∧ (ev_dis ev ↔ ev_dis ev0).
Proof.
  destruct q as [C M]. unfold erase at 1 2. simpl. intros Hq Hs.
  destruct Hs as [C0 M0 i α e e' Hi Hst Hα|C0 M0 i e c e' Hi Hst HC Hc
    |C0 M0 i j e v e' Hi Hst Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hst HC
    |C0 M0 i e σ e' Hi Hst HC|C0 M0 i e o e' Hi Hst]; simpl in Hq; injection Hq as <- HM.
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    eexists _, _. split_and!; [by eapply p_act_beta|unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    eexists _, _. split_and!; [eapply p_act_new; [done|done|done|by rewrite <-HM]
      |unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    set (j' := fresh (dom M)).
    assert (M !! j' = None) as Hj' by (apply not_elem_of_dom, is_fresh).
    assert (i' ≠ j') by (intros ->; congruence).
    assert (i ≠ j) by (intros ->; congruence).
    eexists _, _. split_and!; [by eapply p_act_spawn| |done|done|done].
    unfold erase; simpl. rewrite (soup_insert (<[i' := e']> M) j') by (rewrite lookup_insert_ne; done).
    rewrite (soup_insert (<[i := e']> M0) j) by (rewrite lookup_insert_ne; done). by rewrite Hu.
  - destruct (soup_match2 M0 M i j e f HM Hij Hi Hj) as (i' & j' & Hij' & Hi' & Hj' & Hu).
    eexists _, _. split_and!; [by eapply p_act_msg|unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match2 M0 M i j e f HM Hij Hi Hj) as (i' & j' & Hij' & Hi' & Hj' & Hu).
    eexists _, _. split_and!; [by eapply p_act_close|unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match2 M0 M i j e f HM Hij Hi Hj) as (i' & j' & Hij' & Hi' & Hj' & Hu).
    eexists _, _. split_and!; [by eapply p_act_choice|unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    eexists _, _. split_and!; [by eapply p_act_link| |done|done|done].
    unfold erase; simpl. by rewrite !soup_fmap, Hu.
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    eexists _, _. split_and!; [by eapply p_act_session|unfold erase; simpl; by rewrite Hu|done|done|done].
  - destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
    eexists _, _. split_and!; [by eapply p_act_discard|unfold erase; simpl; by rewrite Hu|done|done|done].
Qed.

Lemma istep_dis_chans q i o q' : istep q (EvSolo i (LDiscard o) PickNone) q' → q'.1 = q.1 ∖ {[ech o]}.
Proof.
  inversion 1 as [C0 M0 i0 α e e' Hi Hst Hα| | | | | | | |]; subst; [|done].
  destruct Hα as [Hα|Hα]; discriminate.
Qed.

(** A discard of one lifting is a discard of every other. *)
Lemma istep_relift_dis q0 i o q0' q :
  erase q0 = erase q → istep q0 (EvSolo i (LDiscard o) PickNone) q0' →
  ∃ i' q', istep q (EvSolo i' (LDiscard o) PickNone) q' ∧ erase q' = erase q0'.
Proof.
  destruct q as [C M]. unfold erase at 1 2. simpl. intros Hq Hs.
  inversion Hs as [C0 M0 i0 α e e' Hi Hst Hα| | | | | | | |C0 M0 i0 e o0 e' Hi Hst]; subst.
  { destruct Hα as [Hα|Hα]; discriminate. }
  simpl in Hq. injection Hq as <- HM.
  destruct (soup_match1 M0 M i e HM Hi) as (i' & Hi' & Hu).
  eexists _, _. split; [by eapply p_act_discard|unfold erase; simpl; by rewrite Hu].
Qed.

Lemma ev_plabel_offer ev σ : ev_plabel ev = PSess σ → ∃ i, ev = EvOffer i σ.
Proof. destruct ev; simpl; try discriminate. intros [= ->]. eauto. Qed.

Lemma istep_offer_chans q i σ q' : istep q (EvOffer i σ) q' → q'.1 = q.1 ∖ sentc σ.
Proof. inversion 1; subst. done. Qed.

(** The scope after an offered send, from the choice of Θe in Q-Send,
    when Θe holds exactly the restricted ends of a set Mw. *)
Lemma sscope_set {A} (C : gset chan) (M : A) (Θe : senv) (Mw : gset cend) :
  (∀ o', o' ∈ dom Θe ↔ o' ∈ Mw ∧ ech o' ∈ C) →
  sscope (C, M) Θe = (C ∖ mchans Mw, M).
Proof.
  intros H. unfold sscope. simpl. f_equal. apply set_eq. intros c.
  rewrite !elem_of_difference. unfold mchans. rewrite !elem_of_map. split.
  - intros [Hc Hn]. split; [done|]. intros (o' & -> & Ho'). apply Hn. exists o'. split; [done|].
    by apply H.
  - intros [Hc Hn]. split; [done|]. intros (o' & -> & Ho'). apply Hn. exists o'. split; [done|].
    by apply H.
Qed.

Lemma send_scope_set (Θe : senv) (Mw : gset cend) (C : gset chan) :
  (∀ o', o' ∈ dom Θe ↔ o' ∈ Mw ∧ ech o' ∈ C) →
  C ∖ set_map ech (dom Θe) = C ∖ mchans Mw.
Proof. intros H. exact (f_equal fst (sscope_set C () Θe Mw H)). Qed.

(** The restricted ends of a payload environment are those of Θe. *)
Lemma send_exact (C : gset chan) (Σv Θe Σout : senv) :
  Σout = Σv ∪ Θe → (∀ o', o' ∈ dom Θe → ech o' ∈ C) → (∀ o', o' ∈ dom Σv → ech o' ∉ C) →
  ∀ o', o' ∈ dom Θe ↔ o' ∈ dom Σout ∧ ech o' ∈ C.
Proof. intros -> H1 H2 o'. rewrite dom_union_L, elem_of_union. naive_solver. Qed.

(** The same, read off the clauses of Q-Send at mode [Some μ]. *)
Lemma send_exact_hifc (C : gset chan) (Ξ : held) o (Ψv Ψr Ψout : menv) (Θe : senv) :
  delete o (hifc C Ξ) = Ψv ∪ Ψr → mproj Ψout = mproj Ψv ∪ Θe → (∀ o', o' ∈ dom Θe → ech o' ∈ C) →
  ∀ o', o' ∈ dom Θe ↔ o' ∈ dom Ψout ∧ ech o' ∈ C.
Proof.
  intros Hd HΨ HΘ o'. rewrite <-dom_mproj. revert o'. apply (send_exact C (mproj Ψv)); [done|done|].
  intros o' Ho'. rewrite dom_mproj in Ho'.
  assert (o' ∈ dom (delete o (hifc C Ξ))) as H by (rewrite Hd, dom_union_L; set_solver).
  rewrite dom_delete_L, elem_of_difference, dom_hifc in H. tauto.
Qed.

(** The channels that a receive restricts and those of the interface
    after it are apart. *)
Lemma recv_env_chans Σ Θ2 C : ifc_matches Σ Θ2 → C ## chans_of Σ → C ## set_map ech (dom Θ2) →
  C ∪ ifc_closed Σ Θ2 ## chans_of (recv_env Σ Θ2).
Proof.
  intros [Hnew _] HCΣ HCΘ c Hc Hc'. unfold chans_of in Hc'. apply elem_of_map in Hc' as (o' & -> & Ho').
  unfold recv_env in Ho'. rewrite dom_union_L, elem_of_union in Ho'.
  assert (∀ (P : cend * (sty * point) → Prop) `{∀ x, Decision (P x)} (m : senv) o,
            o ∈ dom (filter P m) → o ∈ dom m ∧ ∀ y, m !! o = Some y → P (o, y)) as Hf.
  { intros P ? m o Ho. apply elem_of_dom in Ho as [y Hy]. apply map_lookup_filter_Some in Hy as [Hy HP].
    split; [by apply elem_of_dom_2 in Hy|]. intros y' Hy'. rewrite Hy in Hy'. by injection Hy' as <-. }
  apply elem_of_union in Hc as [Hc|Hc].
  - destruct Ho' as [Ho'|Ho']; apply Hf in Ho' as [Ho' _].
    + apply (HCΣ (ech o')); [done|]. unfold chans_of. by apply elem_of_map_2.
    + apply (HCΘ (ech o')); [done|]. by apply elem_of_map_2.
  - unfold ifc_closed in Hc. apply elem_of_map in Hc as (o & Heq & Ho).
    apply elem_of_filter in Ho as [Hdo Ho]. symmetry in Heq. apply ech_eq in Heq as [<- | ->].
    + destruct Ho' as [Ho'|Ho']; apply Hf in Ho' as [Ho1 Ho2].
      * by apply (Hnew o' Ho).
      * apply elem_of_dom in Ho1 as [y Hy]. specialize (Ho2 y Hy). simpl in Ho2. tauto.
    + destruct Ho' as [Ho'|Ho']; apply Hf in Ho' as [Ho1 Ho2].
      * apply elem_of_dom in Ho1 as [y Hy]. specialize (Ho2 y Hy). simpl in Ho2.
        rewrite edual_edual in Ho2. done.
      * apply elem_of_dom in Ho1 as [y Hy]. specialize (Ho2 y Hy). simpl in Ho2.
        rewrite edual_edual in Ho2. tauto.
Qed.

Section bridge.
  Context (κ : ctable).

  Definition bridge_ih (n : Ix) : Prop :=
    ∀ j, olt j n → ∀ W Ξ T q, Pm κ None j W Ξ T q ↔ Prel κ j W (mproj (hifc q.1 Ξ)) T (erase q).

  Lemma mcost_V n c W Ψ T v :
    mat_cost_V n c (Vm κ None) (Vm κ None n) W Ψ T v ↔ at_cost_V n c (Vrel κ) (Vrel κ n) W (mproj Ψ) T v.
  Proof.
    unfold mat_cost_V, at_cost_V. split; intros [H1 H2]; split.
    - intros Hc. apply (proj1 (Vm_none_rel κ n W Ψ T v)). auto.
    - intros Hc j Hj Hj'. apply (proj1 (Vm_none_rel κ j W Ψ T v)). auto.
    - intros Hc. apply (proj2 (Vm_none_rel κ n W Ψ T v)). auto.
    - intros Hc j Hj Hj'. apply (proj2 (Vm_none_rel κ j W Ψ T v)). auto.
  Qed.

  Lemma mcost_old n c (X : mprel) (Y : prel) W Ξ T q Σ p :
    bridge_ih n → erase q = p → mproj (hifc q.1 Ξ) = Σ → (X W Ξ T q → Y W Σ T p) →
    mat_cost_P n c (Pm κ None) X W Ξ T q → at_cost_P n c (Prel κ) Y W Σ T p.
  Proof.
    intros IH <- <- HXY [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply IH; [exact (oadd_lt _ _ _ Hc Hj)|]. auto.
  Qed.

  Lemma mcost_new n c (X : mprel) (Y : prel) W Ξ T q Σ p :
    bridge_ih n → erase q = p → mproj (hifc q.1 Ξ) = Σ → (Y W Σ T p → X W Ξ T q) →
    at_cost_P n c (Prel κ) Y W Σ T p → mat_cost_P n c (Pm κ None) X W Ξ T q.
  Proof.
    intros IH <- <- HXY [H1 H2]. split; [auto|]. intros Hc j Hj.
    apply IH; [exact (oadd_lt _ _ _ Hc Hj)|]. auto.
  Qed.

  Local Lemma hlift_ok C Σ : C ## chans_of Σ → mproj (hifc C (hlift Σ)) = Σ.
  Proof. apply mproj_hifc_hlift. Qed.

  Lemma bridge_A n : bridge_ih n → ∀ W Ξ T q,
    MPind κ None n (Vm κ None) (Pm κ None) (Vm κ None n) W Ξ T q →
    Pind κ n (Vrel κ) (Prel κ) (Vrel κ n) W (mproj (hifc q.1 Ξ)) T (erase q).
  Proof.
    intros IH. refine (MPind_ind' κ None n _ _ _ _ _). intros W Ξ T q H.
    constructor. destruct H as (_ & Hst & HB). split.
    { intros Hirr. destruct (Hst Hirr) as (v & E & Hp & Hv & HE). exists v, E. split_and!; [done| |done].
      exact (proj1 (Vm_none_rel κ _ _ _ _ _) Hv). }
    intros Hni W1 HW1. destruct (HB Hni W1 HW1) as ([Hr _] & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    split; [exact Hr|].
    assert (∀ c W' Ξ' q' q0' Σ', erase q' = erase q0' → mproj (hifc q'.1 Ξ') = Σ' →
      mat_cost_P n c (Pm κ None)
        (λ W Ξ T q, MPind κ None n (Vm κ None) (Pm κ None) (Vm κ None n) W Ξ T q ∧
                    Pind κ n (Vrel κ) (Prel κ) (Vrel κ n) W (mproj (hifc q.1 Ξ)) T (erase q)) W' Ξ' T q' →
      at_cost_P n c (Prel κ) (Pind κ n (Vrel κ) (Prel κ) (Vrel κ n)) W' Σ' T (erase q0')) as Hac.
    { intros c W' Ξ' q' q0' Σ' Hq' HΣ A. eapply mcost_old; [exact IH|exact Hq'|exact HΣ| |exact A].
      intros [_ HΦ]. by rewrite HΣ, Hq' in HΦ. }
    split_and!.
    - intros q0 ev0 q0' Hq0 Hs0 Hτ0 Hnd0 Hd.
      destruct (istep_relift q0 ev0 q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & Hc & Hdis).
      assert (ev_tau ev) as Hτ by (unfold ev_tau in *; congruence).
      destruct (H1 ev q' Hs Hτ ltac:(by rewrite Hdis)) as (W' & Ξ' & HW' & Ht & A).
      { assert (q'.1 = q0'.1) as -> by (by injection Hq'). done. }
      exists W'. split; [done|]. rewrite <-Hc. simpl in Ht. by eapply Hac.
    - intros q0 i o w q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H2 i' o w q' Hs)
        as (S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10 & A11).
      exists S0, x, m, U, S, (mproj Ψv), (mproj Ψr), Θe, Σe. split_and!.
      + apply lookup_mproj_Some. eauto.
      + done.
      + by apply mdisj.
      + by rewrite <-mproj_delete, A4, mproj_union.
      + done.
      + done.
      + rewrite <-A7. exact (proj1 (mcost_V _ _ _ _ _ _) A10).
      + assert (erase (sscope (q.1, q'.2) Θe) = erase (sscope (q.1, q0'.2) Θe)) as Hqs.
        { revert Hq'. unfold erase, sscope. simpl. intros [= E1 E2]. by rewrite E2. }
        change (sscope ((erase q).1, (erase q0').2) Θe) with (erase (sscope (q.1, q0'.2) Θe)). by eapply Hac.
    - intros q0 i o w q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H3 i' o w q' Hs) as (S0 & x & fm & m & U & S & A1 & A2 & _ & A3).
      exists S0, x, m, U, S. split_and!; [apply lookup_mproj_Some; eauto|done|].
      intros j Θ2 K Hj Hd HK Hw. pose proof (c_take_lt κ n j Hj) as Hjn.
      set (Σ1 := <[o := (S, x⁺)]> (mproj (hifc q.1 Ξ))) in *.
      destruct HK as [-> Hok].
      set (C' := q'.1 ∪ ifc_closed Σ1 Θ2).
      assert (q'.1 = q.1) as Hq1 by (rewrite (istep_offer_chans _ _ _ _ Hs); simpl; set_solver).
      assert (C' ## chans_of (recv_env Σ1 Θ2)) as Hcons.
      { unfold C'. rewrite Hq1. apply recv_env_chans; [done| |done].
        unfold Σ1. intros c Hc Hc'. unfold chans_of in Hc'. apply elem_of_map in Hc' as (o' & -> & Ho').
        rewrite dom_insert_L, elem_of_union, elem_of_singleton in Ho'. destruct Ho' as [->|Ho'].
        - apply lookup_hifc_Some in A1 as [A1 _]. done.
        - apply (hifc_chans q.1 Ξ (ech o')); [done|]. unfold chans_of. by apply elem_of_map_2. }
      pose proof (A3 j (mlift Θ2) (hlift (recv_env Σ1 Θ2)) (ifc_closed Σ1 Θ2) Hj) as A3'.
      rewrite mproj_mlift, dom_mlift in A3'.
      assert (Pm κ None j W1 (hlift (recv_env Σ1 Θ2)) T (C', q'.2)) as HP.
      { apply A3'; [done|(split; done)|by rewrite hlift_ok|exact I|exact Hw]. }
      apply IH in HP; [|done]. rewrite hlift_ok in HP by done.
      assert (erase (C', q'.2) = ((erase q0').1 ∪ ifc_closed Σ1 Θ2, (erase q0').2)) as He.
      { unfold C'. rewrite <-Hq'. done. }
      by rewrite He in HP.
    - intros q0 i o q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H4 i' o q' Hs) as (S0 & x & fm & Ξ' & A1 & A2 & A3 & _ & A5).
      exists S0, x. split_and!; [apply lookup_mproj_Some; eauto|done|by eapply Hac].
    - intros q0 i o b q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H5 i' o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & _ & A5).
      exists S0, x, S1, S2. split_and!; [apply lookup_mproj_Some; eauto|done|by eapply Hac].
    - intros q0 i o b q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H6 i' o b q' Hs) as (S0 & x & fm & S1 & S2 & Ξ' & A1 & A2 & A3 & _ & A5).
      exists S0, x, S1, S2. split_and!; [apply lookup_mproj_Some; eauto|done|by eapply Hac].
    - intros q0 i os q0' Hq0 Hs0.
      destruct (istep_relift q0 _ q0' q Hq0 Hs0) as (ev & q' & Hs & Hq' & Hl & _).
      destruct (ev_plabel_offer ev _ Hl) as [i' ->].
      destruct (H7 i' os q' Hs) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & Ξ' & A1 & A2 & A3 & A4 & A5 & A6 & _ & A8).
      exists o1, o2, S1, S2, x. split_and!; [done|done|apply lookup_mproj_Some; eauto
        |apply lookup_mproj_Some; eauto|done|by eapply Hac].
    - intros q0 i o q0' Hq0 Hs0.
      destruct (istep_relift_dis q0 i o q0' q Hq0 Hs0) as (i' & q' & Hs & Hq').
      destruct (H8 i' o q' Hs) as (A1 & Ξ' & A2 & _ & A3).
      split.
      { replace (erase q0).1 with q.1 by (by rewrite Hq0).
        destruct A1 as [A1|(S0 & x & fm & Hx & Hi)]; [by left|right].
        exists S0, x. split; [|done]. apply lookup_mproj_Some. eauto. }
      exists (mproj (hifc q'.1 Ξ')). split.
      + replace (erase q0).1 with q.1 by (by rewrite Hq0). exact A2.
      + by eapply Hac.
  Qed.

  Lemma bridge_B n : bridge_ih n → ∀ W Σ T p,
    Pind κ n (Vrel κ) (Prel κ) (Vrel κ n) W Σ T p →
    ∀ q Ξ, erase q = p → mproj (hifc q.1 Ξ) = Σ →
    MPind κ None n (Vm κ None) (Pm κ None) (Vm κ None n) W Ξ T q.
  Proof.
    intros IH. refine (Pind_ind' κ n _ _ _ _ _). intros W Σ T p H q Ξ Hq HΣ.
    constructor. destruct H as [Hst HB]. subst p Σ.
    split; [exact I|]. split.
    { intros Hirr. destruct (Hst Hirr) as (v & E & Hp & Hv & HE). exists v, E. split_and!; [done| |done].
      exact (proj2 (Vm_none_rel κ _ _ _ _ _) Hv). }
    intros Hni W1 HW1. destruct (HB Hni W1 HW1) as (Hr & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    split; [split; [exact Hr|exact I]|].
    assert (∀ c W' Ξ' q' Σ', mproj (hifc q'.1 Ξ') = Σ' →
      at_cost_P n c (Prel κ) (λ W Σ T p, Pind κ n (Vrel κ) (Prel κ) (Vrel κ n) W Σ T p ∧
          ∀ q Ξ, erase q = p → mproj (hifc q.1 Ξ) = Σ →
            MPind κ None n (Vm κ None) (Pm κ None) (Vm κ None n) W Ξ T q) W' Σ' T (erase q') →
      mat_cost_P n c (Pm κ None) (MPind κ None n (Vm κ None) (Pm κ None) (Vm κ None n)) W' Ξ' T q')
      as Hac.
    { intros c W' Ξ' q' Σ' HΣ A. eapply mcost_new; [exact IH|done|exact HΣ| |exact A].
      intros [_ HΦ]. by apply HΦ. }
    unfold MPsteps. split_and!.
    - intros ev q' Hs Hτ Hnd Hd. destruct (H1 q ev q' eq_refl Hs Hτ Hnd Hd) as (W' & HW' & A).
      exists W', (hlift (mproj (hifc q.1 Ξ))). split_and!; [done|simpl; by rewrite hlift_ok|].
      eapply Hac; [by rewrite hlift_ok|exact A].
    - intros i o w q' Hs.
      destruct (H2 q i o w q' eq_refl Hs) as (S0 & x & m & U & S & Σv & Σr & Θe & Σe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      apply lookup_mproj_Some in A1 as [fm A1].
      destruct (msplit (delete o (hifc q.1 Ξ)) Σv Σr A3 ltac:(by rewrite mproj_delete))
        as (Ψv & Ψr & HΨ & Hd & <- & <-).
      set (Σ' := <[o := (S, x⁺)]> (mproj Ψr ∪ Σe)).
      assert ((sscope (q.1, q'.2) Θe).1 ## chans_of Σ') as Hcons.
      { unfold sscope. simpl.
        intros c Hc Hc'. apply elem_of_difference in Hc as [Hc Hc2].
        unfold chans_of, Σ' in Hc'. apply elem_of_map in Hc' as (o' & -> & Ho').
        rewrite dom_insert_L, elem_of_union, elem_of_singleton, dom_union_L, elem_of_union in Ho'.
        destruct Ho' as [->|[Ho'|Ho']].
        - apply lookup_hifc_Some in A1 as [A1 _]. done.
        - rewrite dom_mproj in Ho'. assert (o' ∈ dom (delete o (hifc q.1 Ξ))) as Ho2
            by (rewrite HΨ, dom_union_L; set_solver).
          apply elem_of_dom in Ho2 as [en Hen]. apply lookup_delete_Some in Hen as [_ Hen].
          apply lookup_hifc_Some in Hen as [Hen _]. done.
        - destruct A6 as (_ & A6 & _). apply A6 in Ho' as [Ho' _].
          apply Hc2. rewrite <-(ech_edual o'). by apply elem_of_map_2. }
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, (mlift (mproj Ψv ∪ Θe)), (hlift Σ').
      split_and!; [done..|by rewrite mproj_mlift|by rewrite hlift_ok|exact I| |].
      + apply (proj2 (mcost_V _ _ _ _ _ _)). by rewrite mproj_mlift.
      + eapply Hac; [by rewrite hlift_ok|exact A8].
    - intros i o w q' Hs. destruct (H3 q i o w q' eq_refl Hs) as (S0 & x & m & U & S & A1 & A2 & A3).
      apply lookup_mproj_Some in A1 as [fm A1].
      exists S0, x, fm, m, U, S. split_and!; [done|done|exact I|].
      intros j Ψin Ξ' K Hj Hd Hok Heq _ Hw. pose proof (c_take_lt κ n j Hj) as Hjn.
      apply IH; [done|]. cbn [fst]. rewrite Heq. apply A3; [done|by rewrite dom_mproj|done|].
      exact (proj1 (Vm_none_rel κ _ _ _ _ _) Hw).
    - intros i o q' Hs. destruct (H4 q i o q' eq_refl Hs) as (S0 & x & A1 & A2 & A3).
      apply lookup_mproj_Some in A1 as [fm A1].
      set (Σ' := delete o (mproj (hifc q.1 Ξ))).
      assert (q'.1 ## chans_of Σ') as Hcons.
      { rewrite (istep_offer_chans _ _ _ _ Hs). simpl. pose proof (hifc_chans q.1 Ξ) as Hc.
        unfold Σ', chans_of in *. rewrite dom_delete_L. set_solver. }
      exists S0, x, fm, (hlift Σ'). split_and!; [done|done|by rewrite hlift_ok|exact I|].
      eapply Hac; [by rewrite hlift_ok|exact A3].
    - intros i o b q' Hs. destruct (H5 q i o b q' eq_refl Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      apply lookup_mproj_Some in A1 as [fm A1].
      set (Σ' := <[o := (bsel b S1 S2, sel_pt x b)]> (mproj (hifc q.1 Ξ))).
      assert (q'.1 ## chans_of Σ') as Hcons.
      { rewrite (istep_offer_chans _ _ _ _ Hs). simpl. pose proof (hifc_chans q.1 Ξ) as Hc.
        apply lookup_hifc_Some in A1 as [A1' _].
        unfold Σ', chans_of in *. rewrite dom_insert_L, set_map_union_L, set_map_singleton_L. set_solver. }
      exists S0, x, fm, S1, S2, (hlift Σ'). split_and!; [done|done|by rewrite hlift_ok|exact I|].
      eapply Hac; [by rewrite hlift_ok|exact A3].
    - intros i o b q' Hs. destruct (H6 q i o b q' eq_refl Hs) as (S0 & x & S1 & S2 & A1 & A2 & A3).
      apply lookup_mproj_Some in A1 as [fm A1].
      set (Σ' := <[o := (bsel b S1 S2, bra_pt x b)]> (mproj (hifc q.1 Ξ))).
      assert (q'.1 ## chans_of Σ') as Hcons.
      { rewrite (istep_offer_chans _ _ _ _ Hs). simpl. pose proof (hifc_chans q.1 Ξ) as Hc.
        apply lookup_hifc_Some in A1 as [A1' _].
        unfold Σ', chans_of in *. rewrite dom_insert_L, set_map_union_L, set_map_singleton_L. set_solver. }
      exists S0, x, fm, S1, S2, (hlift Σ'). split_and!; [done|done|by rewrite hlift_ok|exact I|].
      eapply Hac; [by rewrite hlift_ok|exact A3].
    - intros i os q' Hs.
      destruct (H7 q i os q' eq_refl Hs) as (o1 & o2 & S1 & S2 & x & A1 & A2 & A3 & A4 & A5 & A6).
      apply lookup_mproj_Some in A3 as [fm1 A3]. apply lookup_mproj_Some in A4 as [fm2 A4].
      set (Σ' := delete o1 (delete o2 (mproj (hifc q.1 Ξ)))).
      assert (q'.1 ## chans_of Σ') as Hcons.
      { rewrite (istep_offer_chans _ _ _ _ Hs). simpl. pose proof (hifc_chans q.1 Ξ) as Hc.
        unfold Σ', chans_of in *. rewrite !dom_delete_L. set_solver. }
      exists o1, o2, S1, S2, x, fm1, fm2, (hlift Σ'). split_and!; [done..|by rewrite hlift_ok|exact I|].
      eapply Hac; [by rewrite hlift_ok|exact A6].
    - intros i o q' Hs. destruct (H8 q i o q' eq_refl Hs) as (A1 & Σ' & A2 & A3).
      assert (q'.1 = q.1 ∖ {[ech o]}) as Hq1 by exact (istep_dis_chans _ _ _ _ Hs).
      assert (q'.1 ## chans_of Σ') as Hcons.
      { destruct A2 as (Σo & Hdo & Hno & _ & ->). pose proof (hifc_chans q.1 Ξ) as Hc.
        rewrite Hq1. unfold chans_of in *. rewrite dom_union_L, dom_delete_L, set_map_union_L.
        intros c Hc1 Hc2. apply elem_of_union in Hc2 as [Hc2|Hc2].
        - apply elem_of_map in Hc2 as (o' & -> & Ho'). apply Hdo, elem_of_singleton in Ho' as ->.
          rewrite ech_edual in Hc1. set_solver.
        - apply elem_of_map in Hc2 as (o' & -> & Ho').
          apply (Hc (ech o')); [set_solver|]. apply elem_of_map. exists o'. set_solver. }
      split.
      { destruct A1 as [A1|(S0 & x & Hx & Hi)]; [by left|right].
        apply lookup_mproj_Some in Hx as [fm Hx]. by exists S0, x, fm. }
      exists (hlift Σ'). split; [by rewrite hlift_ok|]. split; [exact I|].
      eapply Hac; [by rewrite hlift_ok|exact A3].
  Qed.

  (** P at mode None is [Prel] at the erasure and the interface. *)
  Theorem Pm_none_rel n : ∀ W Ξ T q,
    Pm κ None n W Ξ T q ↔ Prel κ n W (mproj (hifc q.1 Ξ)) T (erase q).
  Proof.
    induction n as [n IH] using oind. intros W Ξ T q.
    rewrite Pm_unfold, Prel_unfold. unfold MPtop, Ptop. split; intros H H0; specialize (H H0).
    - by apply bridge_A.
    - by eapply bridge_B.
  Qed.

  (** P at mode None reads the erasure and the protocols and points of
      the interface alone. *)
  Corollary Pm_none n W Ξ1 Ξ2 T q1 q2 :
    erase q1 = erase q2 → mproj (hifc q1.1 Ξ1) = mproj (hifc q2.1 Ξ2) →
    Pm κ None n W Ξ1 T q1 ↔ Pm κ None n W Ξ2 T q2.
  Proof. intros Hq HΣ. rewrite !Pm_none_rel, Hq, HΣ. done. Qed.

  (** [Prel] over an interface apart from the restricted channels is P at
      mode None at every lifting. *)
  Theorem Prel_pm n W Σ T p : p.1 ## chans_of Σ →
    Prel κ n W Σ T p ↔ ∀ q Ξ, erase q = p → mproj (hifc q.1 Ξ) = Σ → Pm κ None n W Ξ T q.
  Proof.
    intros Hd. split.
    - intros H q Ξ <- <-. by apply Pm_none_rel.
    - intros H. destruct (erase_surj p) as [q <-].
      pose proof (H q (hlift Σ) eq_refl (hlift_ok _ _ Hd)) as HP.
      apply Pm_none_rel in HP. by rewrite hlift_ok in HP.
  Qed.

  Lemma Pm_none_lift n W Σ T q : q.1 ## chans_of Σ →
    Pm κ None n W (hlift Σ) T q ↔ Prel κ n W Σ T (erase q).
  Proof. intros Hd. by rewrite Pm_none_rel, hlift_ok. Qed.
End bridge.
