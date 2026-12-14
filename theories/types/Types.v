(** * Types with points, credits and costs (stage S2, proposal §2.5, §2.17)

    T, U ::= ∗ | (T ⊸^u_l[c] U)^a | T ⊗ U | T ⊕ U | (S@x)^a_m
           | □^u[c] U | ∃ιs. T | ∀ιs. T | ∀αs. T | (C ⇒_lb T)^a | C ∧_lb T
    S    ::= Skip | S;S | ?(∃ιs. T) | !(∃ιs. T) | ⊕(S, S) | &(S, S)
           | Close | µα.S | α | α‾

    The upper point u of an arrow is a point, none, or ⊤ ([ubound]), its
    lower point l is a point, none, or ⊥ ([lbound]) (entry 12,
    generalized arrows).

    Session types are the context-free session types of the old
    development, read through their head normal form [unfoldS]. There is
    no point type: programs never mention a point (decision Q1).

    Decision Q11 puts the cost annotations of the cost judgment into the
    types. A credit a sits only where ends sit (decision of 2026-11-19):
    on an end (S@x)^a_m, a lower bound on its counter, and on a closure
    (T ⊸ U)^a, a lower bound on the counters of the ends it captured
    and the most those counters may lose before a call (decision of
    2026-11-20, per-end capture). Products, sums, existentials, box results and
    payloads carry no credit, their ends carry their own. An end also
    carries its tickets m, an upper bound on its counter, and every action
    on the end sets the counter back to m (decision of 2026-11-21), and
    its bound u, an upper bound on its tickets and those of its dual end
    together, stored with the tickets as one pair (m, u) (co-tickets,
    2026-12-03). The
    arrow carries a cost c, and the box the cost of one force. The
    deadlock-freedom
    relations ignore every annotation. [ty_df] sets them to the values
    of the instance N = ∞. *)

From GV Require Export types.Costs types.Worlds.

Inductive ty :=
  | TUnit
  | TLolli (ub : ubound) (lb : lbound) (c : fuel) (T U : ty) (a : fuel)
  | TProd (T U : ty)
  | TSum (T U : ty)
  | TBox (ub : option point) (c : fuel) (U : ty)
  | TSess (S : sty) (x : point) (a : fuel) (m : tix)
  | TExP (n : nat) (T : ty)
  | TAllP (n : nat) (T : ty)
  | TAllS (k : nat) (T : ty)
  | TImp (lb : lbound) (C : bcs) (T : ty) (ac : fuel)
  | TAnd (lb : lbound) (C : bcs) (T : ty)
  | TFresh (T : ty)                      (* Иι. T, a new point (2026-12-14, split-fresh) *)
with sty :=
  | SRcv (m : nat) (T : ty)   (* ?(∃ι₀…ιₘ₋₁. T) *)
  | SSnd (m : nat) (T : ty)   (* !(∃ι₀…ιₘ₋₁. T) *)
  | SEnd                                 (* Close *)
  | SMu (S : sty)                        (* µα.S *)
  | SVar (a : nat)                       (* α *)
  | SVarD (a : nat)                      (* α‾, enters through [dual] *)
  | SSkip
  | SSeq (S1 S2 : sty)
  | SPlus (S1 S2 : sty)
  | SWith (S1 S2 : sty).

Scheme ty_mut_ind := Induction for ty Sort Prop
  with sty_mut_ind := Induction for sty Sort Prop.
Combined Scheme ty_sty_mut_ind from ty_mut_ind, sty_mut_ind.

Notation "S @ x ^ a ; m" := (TSess S x a m) (at level 20, x at level 2, a at level 0, m at level 0, format "S @ x ^ a ; m").

(** ** Point instantiation

    Session types carry no free point variable (see [pinst_sty]). *)

Fixpoint pinst_ty (σ : nat → point) (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb c T1 U a =>
      TLolli (ub_map (pt_inst σ) ub) (lb_map (pt_inst σ) lb) c (pinst_ty σ T1) (pinst_ty σ U) a
  | TProd T1 U => TProd (pinst_ty σ T1) (pinst_ty σ U)
  | TSum T1 U => TSum (pinst_ty σ T1) (pinst_ty σ U)
  | TBox ub c U => TBox (pt_inst σ <$> ub) c (pinst_ty σ U)
  | TSess s x a mt => TSess s (pt_inst σ x) a mt
  | TExP n T1 => TExP n (pinst_ty (pup n σ) T1)
  | TFresh T1 => TFresh (pinst_ty (pup 1 σ) T1)
  | TAllP n T1 => TAllP n (pinst_ty (pup n σ) T1)
  | TAllS k T1 => TAllS k (pinst_ty σ T1)
  | TImp lb C T1 a => TImp (lb_map (pt_inst σ) lb) (bcs_inst σ C) (pinst_ty σ T1) a
  | TAnd lb C T1 => TAnd (lb_map (pt_inst σ) lb) (bcs_inst σ C) (pinst_ty σ T1)
  end.

(** Point instantiation leaves session types alone. A payload ∃ιs.T is
    point-closed below its own binder ([sscoped], checked where a payload
    is read, at E-Send and E-Recv), so no outer point occurs in a session
    type. Instantiation then commutes with unfolding and with session
    substitution, which pass no point binder. *)
Definition pinst_sty (σ : nat → point) (s : sty) : sty := s.

(** T[xs/ιs]. *)
Definition ty_inst (xs : list point) (T : ty) : ty := pinst_ty (plist xs) T.

(** The payload ∃ι₀…ιₘ₋₁. T at the carrier x: T[x·i/ιᵢ]. *)
Definition payload_at (m : nat) (T : ty) (x : point) : ty :=
  ty_inst (payload_pts x m) T.

Lemma payload_at_dual m T x : payload_at m T x‾ = payload_at m T x.
Proof. done. Qed.

Lemma pinst_ty_ext T : ∀ σ τ, (∀ a, σ a = τ a) → pinst_ty σ T = pinst_ty τ T.
Proof.
  induction T; intros σ τ H1; simpl; try done.
  - rewrite (IHT1 σ τ), (IHT2 σ τ) by done.
    rewrite (ub_map_ext (pt_inst σ) (pt_inst τ)), (lb_map_ext (pt_inst σ) (pt_inst τ))
      by (intros; by apply pt_inst_ext). done.
  - by rewrite (IHT1 σ τ), (IHT2 σ τ).
  - by rewrite (IHT1 σ τ), (IHT2 σ τ).
  - rewrite (IHT σ τ) by done.
    rewrite !(option_fmap_ext (pt_inst σ) (pt_inst τ)) by (intros; by apply pt_inst_ext). done.
  - by rewrite (pt_inst_ext σ τ).
  - by rewrite (IHT (pup n σ) (pup n τ)) by (intros; by apply pup_ext).
  - by rewrite (IHT (pup n σ) (pup n τ)) by (intros; by apply pup_ext).
  - by rewrite (IHT σ τ).
  - rewrite (IHT σ τ) by done.
    rewrite (bcs_inst_ext σ τ), (lb_map_ext _ (pt_inst τ)) by first [done|intros; by apply pt_inst_ext]. done.
  - rewrite (IHT σ τ) by done.
    rewrite (bcs_inst_ext σ τ), (lb_map_ext _ (pt_inst τ)) by first [done|intros; by apply pt_inst_ext]. done.
  - by rewrite (IHT (pup 1 σ) (pup 1 τ)) by (intros; by apply pup_ext).
Qed.
Lemma pinst_ty_comp T : ∀ σ τ, pinst_ty τ (pinst_ty σ T) = pinst_ty (pt_inst τ ∘ σ) T.
Proof.
  induction T; intros σ τ; simpl; try done.
  - rewrite IHT1, IHT2, ub_map_comp, lb_map_comp.
    rewrite (ub_map_ext (pt_inst τ ∘ pt_inst σ) (pt_inst (pt_inst τ ∘ σ))),
      (lb_map_ext (pt_inst τ ∘ pt_inst σ) (pt_inst (pt_inst τ ∘ σ)))
      by (intros; apply pt_inst_comp). done.
  - by rewrite IHT1, IHT2.
  - by rewrite IHT1, IHT2.
  - rewrite IHT, <-option_fmap_compose.
    rewrite (option_fmap_ext (pt_inst τ ∘ pt_inst σ) (pt_inst (pt_inst τ ∘ σ)))
      by (intros; apply pt_inst_comp). done.
  - by rewrite pt_inst_comp.
  - rewrite IHT.
    by rewrite (pinst_ty_ext T _ (pup n (pt_inst τ ∘ σ))) by (intros; apply pup_comp).
  - rewrite IHT.
    by rewrite (pinst_ty_ext T _ (pup n (pt_inst τ ∘ σ))) by (intros; apply pup_comp).
  - by rewrite IHT.
  - rewrite IHT, bcs_inst_comp, lb_map_comp.
    rewrite (lb_map_ext (pt_inst τ ∘ pt_inst σ) (pt_inst (pt_inst τ ∘ σ))) by (intros; apply pt_inst_comp).
    done.
  - rewrite IHT, bcs_inst_comp, lb_map_comp.
    rewrite (lb_map_ext (pt_inst τ ∘ pt_inst σ) (pt_inst (pt_inst τ ∘ σ))) by (intros; apply pt_inst_comp).
    done.
  - rewrite IHT.
    by rewrite (pinst_ty_ext T _ (pup 1 (pt_inst τ ∘ σ))) by (intros; apply pup_comp).
Qed.
Lemma pinst_ty_pvar T : pinst_ty pvar T = T.
Proof.
  induction T; simpl; try done.
  - rewrite IHT1, IHT2, ub_map_id, lb_map_id by apply pt_inst_pvar. done.
  - by rewrite IHT1, IHT2.
  - by rewrite IHT1, IHT2.
  - rewrite IHT. destruct ub; simpl; [|done]. by rewrite pt_inst_pvar.
  - by rewrite pt_inst_pvar.
  - by rewrite (pinst_ty_ext T _ pvar), IHT by apply pup_pvar.
  - by rewrite (pinst_ty_ext T _ pvar), IHT by apply pup_pvar.
  - by rewrite IHT.
  - rewrite IHT, bcs_inst_pvar.
    by rewrite lb_map_id by apply pt_inst_pvar.
  - rewrite IHT, bcs_inst_pvar.
    by rewrite lb_map_id by apply pt_inst_pvar.
  - by rewrite (pinst_ty_ext T _ pvar), IHT by apply pup_pvar.
Qed.
(** ** Point-closed payloads

    [pscoped k T]: every point variable of T is below k (binders of T
    raise k), and every payload of every session type in T is
    point-closed below its own binder. *)
Definition pt_pscoped (k : nat) (x : point) : Prop :=
  ∀ a, pt_root x = NVar a → a < k.

Fixpoint pscoped (k : nat) (T : ty) : Prop :=
  match T with
  | TUnit => True
  | TLolli ub lb _ T1 U _ =>
      (∀ x, ub = UPt x → pt_pscoped k x) ∧ (∀ x, lb = LPt x → pt_pscoped k x) ∧
      pscoped k T1 ∧ pscoped k U
  | TProd T1 U | TSum T1 U => pscoped k T1 ∧ pscoped k U
  | TBox ub _ U => (∀ x, ub = Some x → pt_pscoped k x) ∧ pscoped k U
  | TSess s x _ _ => sscoped s ∧ pt_pscoped k x
  | TExP n T1 | TAllP n T1 => pscoped (n + k) T1
  | TAllS _ T1 => pscoped k T1
  | TImp lb C T1 _ | TAnd lb C T1 =>
      (∀ x, lb = LPt x → pt_pscoped k x) ∧ Forall (pt_pscoped k) (bc_env C) ∧ pscoped k T1
  | TFresh T1 => pscoped (S k) T1
  end
with sscoped (s : sty) : Prop :=
  match s with
  | SRcv m T | SSnd m T => pscoped m T
  | SMu s' => sscoped s'
  | SSeq s1 s2 | SPlus s1 s2 | SWith s1 s2 => sscoped s1 ∧ sscoped s2
  | _ => True
  end.

(** ** Heads and the ⊥ flag

    heads(S@x) = {x‾}: a thread blocked at u that holds an end at v owes
    u ≺ v‾. The lower point of an arrow, of a constraint and of a
    conjunction are heads.
    An arrow whose lower point is ⊥ (entry 12) raises the flag as well:
    it claims no bound on the ends it captured.
    The ⊥ flag says a value may hold an unopened existential whose ends
    sit at points not known from outside. *)

Definition opt_heads (o : option point) : gset point :=
  match o with Some x => {[x]} | None => ∅ end.

Definition lb_heads (lb : lbound) : gset point :=
  match lb with LPt x => {[x]} | _ => ∅ end.

(** The heads of ∀ιs. T are the heads of T outside the binder. A head
    of T at a bound point raises the ⊥ flag (2026-12-11, split-quant). *)
Definition heads_down (n : nat) (H : gset point) : gset point :=
  set_map (pt_inst (pdown n)) (filter (λ x, pt_bnd n x = false) H).

Definition hbnd (n : nat) (H : gset point) : bool :=
  bool_decide (set_Exists (λ x, pt_bnd n x = true) H).

Fixpoint heads (T : ty) : gset point :=
  match T with
  | TUnit | TBox _ _ _ => ∅
  | TLolli _ lb _ _ _ _ => lb_heads lb
  | TProd T1 U | TSum T1 U => heads T1 ∪ heads U
  | TSess _ x _ _ => {[x‾]}
  | TImp lb _ _ _ | TAnd lb _ _ => lb_heads lb
  | TExP n T1 | TAllP n T1 => heads_down n (heads T1)
  | TFresh T1 => heads_down 1 (heads T1)
  | TAllS _ T1 => heads T1
  end.

Fixpoint hbot (T : ty) : bool :=
  match T with
  | TProd T1 U | TSum T1 U => hbot T1 || hbot U
  | TLolli _ LBot _ _ _ _ | TImp LBot _ _ _ | TAnd LBot _ _ => true
  | TExP n T1 | TAllP n T1 => hbot T1 || hbnd n (heads T1)
  | TFresh T1 => hbot T1 || hbnd 1 (heads T1)
  | TAllS _ T1 => hbot T1
  | _ => false
  end.

Lemma heads_down_empty n : heads_down n ∅ = ∅.
Proof.
  unfold heads_down. apply set_eq. intros y. rewrite elem_of_map. split; [|set_solver].
  intros (x & _ & Hx). apply elem_of_filter in Hx as [_ Hx]. set_solver.
Qed.

Lemma hbnd_empty n : hbnd n ∅ = false.
Proof. unfold hbnd. apply bool_decide_eq_false. intros (x & Hx & _). set_solver. Qed.

Lemma hbnd_map n (g : point → point) H :
  (∀ x, pt_bnd n (g x) = pt_bnd n x) → hbnd n (set_map g H) = hbnd n H.
Proof.
  intros Hg. unfold hbnd. apply bool_decide_ext. unfold set_Exists. split.
  - intros (x & Hx & Hb). apply elem_of_map in Hx as (x0 & -> & Hx0).
    exists x0. by rewrite Hg in Hb.
  - intros (x & Hx & Hb). exists (g x). rewrite Hg. split; [apply elem_of_map; eauto|done].
Qed.

Lemma heads_down_map n (g h : point → point) H :
  (∀ x, pt_bnd n (g x) = pt_bnd n x) →
  (∀ x, pt_bnd n x = false → pt_inst (pdown n) (g x) = h (pt_inst (pdown n) x)) →
  heads_down n (set_map g H) = set_map h (heads_down n H).
Proof.
  intros Hg Hh. unfold heads_down. apply set_eq. intros y. rewrite !elem_of_map. split.
  - intros (x & -> & Hx). apply elem_of_filter in Hx as [Hb Hx].
    apply elem_of_map in Hx as (x0 & -> & Hx0). rewrite Hg in Hb.
    exists (pt_inst (pdown n) x0). split; [by apply Hh|].
    apply elem_of_map. exists x0. split; [done|]. by apply elem_of_filter.
  - intros (x & -> & Hx). apply elem_of_map in Hx as (x0 & -> & Hx0).
    apply elem_of_filter in Hx0 as [Hb Hx0].
    exists (g x0). split; [symmetry; by apply Hh|].
    apply elem_of_filter. rewrite Hg. split; [done|].
    apply elem_of_map. eauto.
Qed.

Lemma hbnd_pinst n σ H : hbnd n (set_map (pt_inst (pup n σ)) H) = hbnd n H.
Proof.
  unfold hbnd. apply bool_decide_ext. unfold set_Exists. split.
  - intros (x & Hx & Hb). apply elem_of_map in Hx as (x0 & -> & Hx0).
    exists x0. by rewrite pt_bnd_pup in Hb.
  - intros (x & Hx & Hb). exists (pt_inst (pup n σ) x).
    rewrite pt_bnd_pup. split; [apply elem_of_map; eauto|done].
Qed.

Lemma heads_down_pinst n σ H :
  heads_down n (set_map (pt_inst (pup n σ)) H) = set_map (pt_inst σ) (heads_down n H).
Proof.
  unfold heads_down. apply set_eq. intros y. rewrite !elem_of_map. split.
  - intros (x & -> & Hx). apply elem_of_filter in Hx as [Hb Hx].
    apply elem_of_map in Hx as (x0 & -> & Hx0). rewrite pt_bnd_pup in Hb.
    exists (pt_inst (pdown n) x0). split; [by apply pdown_pup|].
    apply elem_of_map. exists x0. split; [done|]. by apply elem_of_filter.
  - intros (x & -> & Hx). apply elem_of_map in Hx as (x0 & -> & Hx0).
    apply elem_of_filter in Hx0 as [Hb Hx0].
    exists (pt_inst (pup n σ) x0). split; [symmetry; by apply pdown_pup|].
    apply elem_of_filter. rewrite pt_bnd_pup. split; [done|].
    apply elem_of_map. eauto.
Qed.

(** With no head at a bound point, an instance reads the heads outside. *)
Lemma heads_down_plist n xs H :
  length xs = n → hbnd n H = false → set_map (pt_inst (plist xs)) H = heads_down n H.
Proof.
  intros Hn Hb. unfold hbnd in Hb. apply bool_decide_eq_false in Hb.
  assert (∀ x, x ∈ H → pt_bnd n x = false) as Hf.
  { intros x Hx. destruct (pt_bnd n x) eqn:E; [|done]. exfalso. apply Hb. by exists x. }
  unfold heads_down. apply set_eq. intros y. rewrite !elem_of_map. split.
  - intros (x & -> & Hx). exists x. split; [by apply plist_pdown, Hf|].
    apply elem_of_filter. auto.
  - intros (x & -> & Hx). apply elem_of_filter in Hx as [Hb' Hx].
    exists x. split; [symmetry; by apply plist_pdown|done].
Qed.


Lemma opt_heads_pinst σ o : opt_heads (pt_inst σ <$> o) = set_map (pt_inst σ) (opt_heads o).
Proof. destruct o; simpl; set_solver. Qed.

Lemma heads_pinst σ T : heads (pinst_ty σ T) = set_map (pt_inst σ) (heads T).
Proof.
  revert σ. induction T; intros σ; simpl; rewrite ?set_map_union_L, ?IHT1, ?IHT2, ?IHT; try set_solver.
  all: try (destruct lb; simpl; set_solver).
  - rewrite set_map_singleton_L. by rewrite pt_inst_dual.
  - apply heads_down_pinst.
  - apply heads_down_pinst.
  - apply heads_down_pinst.
Qed.

Lemma hbot_pinst σ T : hbot (pinst_ty σ T) = hbot T.
Proof.
  revert σ. induction T; intros σ; simpl; rewrite ?IHT1, ?IHT2, ?IHT; try done; try by destruct lb.
  all: rewrite heads_pinst; f_equal; apply hbnd_pinst.
Qed.

(** ** Session substitution, duality, unfolding (ported) *)

Fixpoint sren_ty (r : nat → nat) (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb c T1 U a => TLolli ub lb c (sren_ty r T1) (sren_ty r U) a
  | TProd T1 U => TProd (sren_ty r T1) (sren_ty r U)
  | TSum T1 U => TSum (sren_ty r T1) (sren_ty r U)
  | TBox ub c U => TBox ub c (sren_ty r U)
  | TSess s x a mt => TSess (sren r s) x a mt
  | TExP n T1 => TExP n (sren_ty r T1)
  | TAllP n T1 => TAllP n (sren_ty r T1)
  | TAllS k T1 => TAllS k (sren_ty (Nat.iter k upren r) T1)
  | TImp lb C T1 a => TImp lb C (sren_ty r T1) a
  | TAnd lb C T1 => TAnd lb C (sren_ty r T1)
  | TFresh T1 => TFresh (sren_ty r T1)
  end
with sren (r : nat → nat) (s : sty) : sty :=
  match s with
  | SRcv m T => SRcv m (sren_ty r T)
  | SSnd m T => SSnd m (sren_ty r T)
  | SEnd => SEnd
  | SMu s' => SMu (sren (upren r) s')
  | SVar a => SVar (r a)
  | SVarD a => SVarD (r a)
  | SSkip => SSkip
  | SSeq s1 s2 => SSeq (sren r s1) (sren r s2)
  | SPlus s1 s2 => SPlus (sren r s1) (sren r s2)
  | SWith s1 s2 => SWith (sren r s1) (sren r s2)
  end.

(** [sflip k] swaps α ↔ α‾ at level k. *)
Fixpoint sflip_ty (k : nat) (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb c T1 U a => TLolli ub lb c (sflip_ty k T1) (sflip_ty k U) a
  | TProd T1 U => TProd (sflip_ty k T1) (sflip_ty k U)
  | TSum T1 U => TSum (sflip_ty k T1) (sflip_ty k U)
  | TBox ub c U => TBox ub c (sflip_ty k U)
  | TSess s x a mt => TSess (sflip k s) x a mt
  | TExP n T1 => TExP n (sflip_ty k T1)
  | TAllP n T1 => TAllP n (sflip_ty k T1)
  | TAllS kk T1 => TAllS kk (sflip_ty (kk + k) T1)
  | TImp lb C T1 a => TImp lb C (sflip_ty k T1) a
  | TAnd lb C T1 => TAnd lb C (sflip_ty k T1)
  | TFresh T1 => TFresh (sflip_ty k T1)
  end
with sflip (k : nat) (s : sty) : sty :=
  match s with
  | SRcv m T => SRcv m (sflip_ty k T)
  | SSnd m T => SSnd m (sflip_ty k T)
  | SEnd => SEnd
  | SMu s' => SMu (sflip (S k) s')
  | SVar a => if decide (a = k) then SVarD a else SVar a
  | SVarD a => if decide (a = k) then SVar a else SVarD a
  | SSkip => SSkip
  | SSeq s1 s2 => SSeq (sflip k s1) (sflip k s2)
  | SPlus s1 s2 => SPlus (sflip k s1) (sflip k s2)
  | SWith s1 s2 => SWith (sflip k s1) (sflip k s2)
  end.

(** Polarized duality (Gay, Thiemann and Vasconcelos). Payloads stay. *)
Fixpoint dual (s : sty) : sty :=
  match s with
  | SRcv m T => SSnd m T
  | SSnd m T => SRcv m T
  | SEnd => SEnd
  | SMu s' => SMu (sflip 0 (dual s'))
  | SVar a => SVarD a
  | SVarD a => SVar a
  | SSkip => SSkip
  | SSeq s1 s2 => SSeq (dual s1) (dual s2)
  | SPlus s1 s2 => SWith (dual s1) (dual s2)
  | SWith s1 s2 => SPlus (dual s1) (dual s2)
  end.

Definition sty_up (σ : nat → sty) : nat → sty := SVar 0 .: (sren S ∘ σ).

Fixpoint sinst_ty (σ : nat → sty) (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb c T1 U a => TLolli ub lb c (sinst_ty σ T1) (sinst_ty σ U) a
  | TProd T1 U => TProd (sinst_ty σ T1) (sinst_ty σ U)
  | TSum T1 U => TSum (sinst_ty σ T1) (sinst_ty σ U)
  | TBox ub c U => TBox ub c (sinst_ty σ U)
  | TSess s x a mt => TSess (sinst σ s) x a mt
  | TExP n T1 => TExP n (sinst_ty σ T1)
  | TAllP n T1 => TAllP n (sinst_ty σ T1)
  | TAllS k T1 => TAllS k (sinst_ty (Nat.iter k sty_up σ) T1)
  | TImp lb C T1 a => TImp lb C (sinst_ty σ T1) a
  | TAnd lb C T1 => TAnd lb C (sinst_ty σ T1)
  | TFresh T1 => TFresh (sinst_ty σ T1)
  end
with sinst (σ : nat → sty) (s : sty) : sty :=
  match s with
  | SRcv m T => SRcv m (sinst_ty σ T)
  | SSnd m T => SSnd m (sinst_ty σ T)
  | SEnd => SEnd
  | SMu s' => SMu (sinst (sty_up σ) s')
  | SVar a => σ a
  | SVarD a => dual (σ a)
  | SSkip => SSkip
  | SSeq s1 s2 => SSeq (sinst σ s1) (sinst σ s2)
  | SPlus s1 s2 => SPlus (sinst σ s1) (sinst σ s2)
  | SWith s1 s2 => SWith (sinst σ s1) (sinst σ s2)
  end.

Lemma heads_sinst σ T : heads (sinst_ty σ T) = heads T.
Proof. revert σ. induction T; intros σ; simpl; rewrite ?IHT1, ?IHT2, ?IHT; done. Qed.
Lemma hbot_sinst σ T : hbot (sinst_ty σ T) = hbot T.
Proof. revert σ. induction T; intros σ; simpl; rewrite ?IHT1, ?IHT2, ?IHT, ?heads_sinst; try done; by destruct lb. Qed.

Definition unroll (s : sty) : sty := sinst (SMu s .: SVar) s.

Definition slist (ss : list sty) : nat → sty :=
  λ a, match ss !! a with Some s => s | None => SVar (a - length ss) end.

Definition hseq (h s2 : sty) : sty :=
  match h with
  | SSeq o SSkip => SSeq o s2
  | SSeq o r => SSeq o (SSeq r s2)
  | SPlus a b => SPlus (SSeq a s2) (SSeq b s2)
  | SWith a b => SWith (SSeq a s2) (SSeq b s2)
  | _ => h
  end.

Fixpoint unrN (k : nat) (s : sty) : option sty :=
  match k with
  | 0 => None
  | S k' =>
      match s with
      | SSkip => Some SSkip
      | SSeq s1 s2 =>
          match unrN k' s1 with
          | Some SSkip => unrN k' s2
          | Some h => Some (hseq h s2)
          | None => None
          end
      | SRcv m T => Some (SSeq (SRcv m T) SSkip)
      | SSnd m T => Some (SSeq (SSnd m T) SSkip)
      | SVar a => Some (SSeq (SVar a) SSkip)
      | SVarD a => Some (SSeq (SVarD a) SSkip)
      | SMu b => unrN k' (unroll b)
      | SEnd => Some SEnd
      | SPlus a b => Some (SPlus a b)
      | SWith a b => Some (SWith a b)
      end
  end.

Fixpoint sfuel (s : sty) : nat :=
  match s with
  | SSeq a b => S (sfuel a + sfuel b)
  | SMu b => S (sfuel b)
  | _ => 1
  end.

(** unr(S), the head normal form, or S itself when none appears. *)
Definition unfoldS (s : sty) : sty :=
  match unrN (sfuel s) s with Some h => h | None => s end.

(** An idle end: its session type is Skip, so no thread acts on it. *)
Definition idle (S : sty) : Prop := unfoldS S = SSkip.

(** E-Close closes an end at Close, and in the deadlock-free mode
    (μ = None) also an end at Skip. In the lock-free mode an end at Skip
    has no action ([age_idle] in static/Contexts.v ages it for free). *)
Definition close_ok (μ : mode) (S : sty) : Prop := unfoldS S = SEnd ∨ (μ = None ∧ idle S).

Global Instance close_ok_dec μ S : Decision (close_ok μ S).
Proof.
  unfold close_ok, idle. destruct (unfoldS S); destruct μ as [[]|];
    first [left; left; reflexivity|left; right; split; reflexivity|right; intros [H|[H1 H2]]; discriminate].
Defined.

Lemma close_ok_mode μ S : close_ok μ S → close_ok None S.
Proof. intros [H|[_ H]]; [by left|by right]. Qed.

Inductive hview :=
  | HSkip
  | HRcv (m : nat) (T : ty) (s : sty)
  | HSnd (m : nat) (T : ty) (s : sty)
  | HVar (a : nat) (s : sty)
  | HVarD (a : nat) (s : sty)
  | HPlus (s1 s2 : sty)
  | HWith (s1 s2 : sty)
  | HEnd
  | HStuck (u : sty).

Definition view (u : sty) : hview :=
  match u with
  | SSkip => HSkip
  | SSeq (SRcv m T) s => HRcv m T s
  | SSeq (SSnd m T) s => HSnd m T s
  | SSeq (SVar a) s => HVar a s
  | SSeq (SVarD a) s => HVarD a s
  | SPlus a b => HPlus a b
  | SWith a b => HWith a b
  | SEnd => HEnd
  | u => HStuck u
  end.

Definition unview (h : hview) : sty :=
  match h with
  | HSkip => SSkip
  | HRcv m T s => SSeq (SRcv m T) s
  | HSnd m T s => SSeq (SSnd m T) s
  | HVar a s => SSeq (SVar a) s
  | HVarD a s => SSeq (SVarD a) s
  | HPlus a b => SPlus a b
  | HWith a b => SWith a b
  | HEnd => SEnd
  | HStuck u => u
  end.

Lemma unview_view u : unview (view u) = u.
Proof. destruct u as [| | | | | | |o r| |]; try done. by destruct o. Qed.

Definition hd (s : sty) : hview := view (unfoldS s).

Lemma unfoldS_unview s : unfoldS s = unview (hd s).
Proof. unfold hd. by rewrite unview_view. Qed.

Lemma hd_of s u : unfoldS s = u → hd s = view u.
Proof. unfold hd. by intros ->. Qed.

Definition hc_step (τ : sty → Prop) (s : sty) : Prop :=
  match hd s with
  | HSkip | HEnd => True
  | HRcv _ _ s' | HSnd _ _ s' | HVar _ s' | HVarD _ s' => τ s'
  | HPlus a b | HWith a b => τ a ∧ τ b
  | HStuck _ => False
  end.

Fixpoint ahc (n : nat) (s : sty) : Prop :=
  match n with 0 => True | S n' => hc_step (ahc n') s end.

Definition hcontractive (s : sty) : Prop := ∀ n, ahc n s.

(** ** Session equivalence, coinductive through heads (ported)

    Annotations compare on the nose, sessions by the parameter. *)

Fixpoint eqT (ρ : sty → sty → Prop) (T U : ty) : Prop :=
  match T, U with
  | TUnit, TUnit => True
  | TLolli ub lb c T1 T2 a, TLolli ub' lb' c' U1 U2 a' =>
      ub = ub' ∧ lb = lb' ∧ c = c' ∧ a = a' ∧
      eqT ρ T1 U1 ∧ eqT ρ T2 U2
  | TProd T1 T2, TProd U1 U2 | TSum T1 T2, TSum U1 U2 =>
      eqT ρ T1 U1 ∧ eqT ρ T2 U2
  | TBox ub c T1, TBox ub' c' U1 => ub = ub' ∧ c = c' ∧ eqT ρ T1 U1
  | TSess s x a mt, TSess r y a' mt' => x = y ∧ a = a' ∧ mt = mt' ∧ ρ s r
  | TExP n T1, TExP n' U1 => n = n' ∧ eqT ρ T1 U1
  | TAnd lb C T1, TAnd lb' C' U1 => lb = lb' ∧ C = C' ∧ eqT ρ T1 U1
  | TAllP n T1, TAllP n' U1 => n = n' ∧ eqT ρ T1 U1
  | TAllS k T1, TAllS k' U1 =>
      k = k' ∧ match k with 0 => eqT ρ T1 U1 | S _ => T1 = U1 end
  | TImp lb C T1 a, TImp lb' C' U1 a' => lb = lb' ∧ C = C' ∧ a = a' ∧ eqT ρ T1 U1
  | TFresh T1, TFresh U1 => eqT ρ T1 U1
  | _, _ => False
  end.

Definition eq_step (τ : sty → sty → Prop) (s r : sty) : Prop :=
  match hd s, hd r with
  | HSkip, HSkip | HEnd, HEnd => True
  | HRcv m T s', HRcv m' U r' | HSnd m T s', HSnd m' U r' =>
      m = m' ∧ eqT τ T U ∧ τ s' r'
  | HVar a s', HVar a' r' | HVarD a s', HVarD a' r' => a = a' ∧ τ s' r'
  | HPlus s1 s2, HPlus r1 r2 | HWith s1 s2, HWith r1 r2 => τ s1 r1 ∧ τ s2 r2
  | HStuck u, HStuck v => u = v
  | _, _ => False
  end.

Fixpoint aeq (n : nat) (s r : sty) : Prop :=
  match n with 0 => True | S n' => eq_step (aeq n') s r end.

(** S ≈ R. *)
Definition sequiv (s r : sty) : Prop := ∀ n, aeq n s r.
Definition teq (T U : ty) : Prop := eqT sequiv T U.

Lemma eqT_mono ρ ρ' T : ∀ U,
  (∀ s r, ρ s r → ρ' s r) → eqT ρ T U → eqT ρ' T U.
Proof. induction T; intros [] Hρ; simpl; repeat case_match; naive_solver. Qed.

Lemma eqT_refl ρ T : (∀ s, ρ s s) → eqT ρ T T.
Proof. intros Hρ. induction T; simpl; repeat case_match; split_and?; auto. Qed.

Lemma eqT_sym ρ T : ∀ U, (∀ s r, ρ s r → ρ r s) → eqT ρ T U → eqT ρ U T.
Proof. induction T; intros [] Hρ; simpl; repeat case_match; naive_solver. Qed.

Lemma eqT_trans ρ T : ∀ U V,
  (∀ s r t, ρ s r → ρ r t → ρ s t) → eqT ρ T U → eqT ρ U V → eqT ρ T V.
Proof. induction T; intros [] []; simpl; repeat case_match; naive_solver. Qed.

Ltac hd_cases s := destruct (hd s) as [|?m ?T ?s'|?m ?T ?s'|?a ?s'|?a ?s'|?s1 ?s2|?s1 ?s2| |?u].

Lemma eq_step_mono τ τ' s r : (∀ a b, τ a b → τ' a b) → eq_step τ s r → eq_step τ' s r.
Proof.
  unfold eq_step. intros Hτ. hd_cases s; hd_cases r; try done; intuition eauto using eqT_mono.
Qed.

Lemma sequiv_coind (τ : sty → sty → Prop) :
  (∀ s r, τ s r → eq_step τ s r) → ∀ s r, τ s r → sequiv s r.
Proof.
  intros Hτ s r Hsr n. revert s r Hsr.
  induction n as [|n IH]; intros s r Hsr; [done|].
  eapply eq_step_mono; [exact IH|by apply Hτ].
Qed.

Lemma aeq_refl n : ∀ s, aeq n s s.
Proof.
  induction n as [|n IH]; intros s; [done|].
  unfold aeq; fold aeq. unfold eq_step.
  hd_cases s; try done; split_and!; auto using eqT_refl.
Qed.

Lemma aeq_sym n : ∀ s r, aeq n s r → aeq n r s.
Proof.
  induction n as [|n IH]; intros s r H; [done|].
  unfold aeq in *; fold aeq in *. unfold eq_step in *.
  hd_cases s; hd_cases r; try done; try (by symmetry);
    intuition (subst; eauto using eqT_sym).
Qed.

Lemma aeq_trans n : ∀ s r t, aeq n s r → aeq n r t → aeq n s t.
Proof.
  induction n as [|n IH]; intros s r t H1 H2; [done|].
  unfold aeq in *; fold aeq in *. unfold eq_step in *.
  hd_cases s; hd_cases r; try done; hd_cases t; try done; try congruence;
    intuition (subst; eauto using eqT_trans).
Qed.

Lemma sequiv_refl s : sequiv s s.
Proof. intros n. apply aeq_refl. Qed.
Lemma sequiv_sym s r : sequiv s r → sequiv r s.
Proof. intros H n. by apply aeq_sym. Qed.
Lemma sequiv_trans s r t : sequiv s r → sequiv r t → sequiv s t.
Proof. intros H1 H2 n. by eapply aeq_trans. Qed.

Lemma idle_hd S : idle S ↔ hd S = HSkip.
Proof.
  unfold idle, hd. split; [by intros ->|].
  intros H. rewrite <-(unview_view (unfoldS S)), H. done.
Qed.

Lemma idle_sequiv S S' : sequiv S S' → idle S ↔ idle S'.
Proof.
  intros H. specialize (H 1). simpl in H. unfold eq_step in H. rewrite !idle_hd.
  destruct (hd S), (hd S'); naive_solver.
Qed.

Lemma teq_refl T : teq T T.
Proof. apply eqT_refl, sequiv_refl. Qed.
Lemma teq_sym T U : teq T U → teq U T.
Proof. apply eqT_sym, sequiv_sym. Qed.
Lemma teq_trans' T U V : teq T U → teq U V → teq T V.
Proof. apply eqT_trans, sequiv_trans. Qed.

(** ** Interface annotations

    A credit, tickets and a bound for each end of an interface, and the
    annotations that give every end N/2 within the bound N. *)
Definition iann : Type := cend → fuel * tix.

Definition khalf (N : fuel) : iann := λ _, (fhalf N, (fhalf N, N)).

(** ** Session subtyping, coinductive through heads

    S ⊑ S′ is ≈ except at the payloads. A received payload may fall in
    credit and a sent payload may rise. [crT T U] says that U is T with
    the credits of its ends and closures lowered. Everything else, the
    tickets, the points, the costs, the arguments and results of closures,
    boxes and the protocols of payload ends, compares up to ≈. *)

Fixpoint crT (T U : ty) : Prop :=
  match T, U with
  | TUnit, TUnit => True
  | TLolli ub lb c T1 T2 a, TLolli ub' lb' c' U1 U2 a' =>
      ub = ub' ∧ lb = lb' ∧ c = c' ∧ fle a' a ∧ teq T1 U1 ∧ teq T2 U2
  | TProd T1 T2, TProd U1 U2 | TSum T1 T2, TSum U1 U2 => crT T1 U1 ∧ crT T2 U2
  | TBox _ _ _, TBox _ _ _ | TAllP _ _, TAllP _ _ | TAllS _ _, TAllS _ _
  | TImp _ _ _ _, TImp _ _ _ _ => teq T U
  | TSess s x a mt, TSess r y a' mt' => x = y ∧ fle a' a ∧ mt = mt' ∧ sequiv s r
  | TExP n T1, TExP n' U1 => n = n' ∧ crT T1 U1
  | TAnd lb C T1, TAnd lb' C' U1 => lb = lb' ∧ C = C' ∧ crT T1 U1
  | TFresh T1, TFresh U1 => crT T1 U1
  | _, _ => False
  end.

Lemma crT_refl T : crT T T.
Proof.
  induction T; simpl; split_and?; auto using fle_refl, teq_refl, sequiv_refl.
Qed.

Lemma teq_crT T : ∀ U, teq T U → crT T U.
Proof.
  unfold teq. induction T; intros [] H; simpl in *; try done.
  all: destruct_and?; subst; split_and?; auto using fle_refl.
Qed.

Lemma crT_trans T : ∀ U V, crT T U → crT U V → crT T V.
Proof.
  induction T; intros [] []; simpl; try done.
  all: intros; destruct_and?; subst; split_and?; eauto using fle_trans, teq_trans', sequiv_trans.
Qed.

Definition sub_step (τ : sty → sty → Prop) (s r : sty) : Prop :=
  match hd s, hd r with
  | HSkip, HSkip | HEnd, HEnd => True
  | HRcv m T s', HRcv m' U r' => m = m' ∧ crT T U ∧ τ s' r'
  | HSnd m T s', HSnd m' U r' => m = m' ∧ crT U T ∧ τ s' r'
  | HVar a s', HVar a' r' | HVarD a s', HVarD a' r' => a = a' ∧ τ s' r'
  | HPlus s1 s2, HPlus r1 r2 | HWith s1 s2, HWith r1 r2 => τ s1 r1 ∧ τ s2 r2
  | HStuck u, HStuck v => u = v
  | _, _ => False
  end.

Fixpoint asub (n : nat) (s r : sty) : Prop :=
  match n with 0 => True | S n' => sub_step (asub n') s r end.

(** S ⊑ R. *)
Definition ssub (s r : sty) : Prop := ∀ n, asub n s r.

Lemma sub_step_mono τ τ' s r : (∀ a b, τ a b → τ' a b) → sub_step τ s r → sub_step τ' s r.
Proof. unfold sub_step. intros Hτ. hd_cases s; hd_cases r; try done; intuition eauto. Qed.

Lemma ssub_coind (τ : sty → sty → Prop) :
  (∀ s r, τ s r → sub_step τ s r) → ∀ s r, τ s r → ssub s r.
Proof.
  intros Hτ s r Hsr n. revert s r Hsr.
  induction n as [|n IH]; intros s r Hsr; [done|].
  eapply sub_step_mono; [exact IH|by apply Hτ].
Qed.

Lemma ssub_hd s r : ssub s r → sub_step ssub s r.
Proof.
  intros H. assert (∀ n, sub_step (asub n) s r) as Hn by (intros n; exact (H (S n))).
  clear H. unfold sub_step in *.
  destruct (hd s), (hd r); try (by specialize (Hn 0)).
  all: pose proof (Hn 0) as H0; destruct_and?; subst; split_and?; try done.
  all: intros n; specialize (Hn n); naive_solver.
Qed.

Lemma ssub_refl s : ssub s s.
Proof.
  apply (ssub_coind eq); [|done]. intros x _ <-. unfold sub_step.
  hd_cases x; split_and?; auto using crT_refl.
Qed.

Lemma ssub_trans s r t : ssub s r → ssub r t → ssub s t.
Proof.
  intros H1 H2. apply (ssub_coind (λ x z, ∃ y, ssub x y ∧ ssub y z)); [|eauto].
  clear. intros x z (y & H1 & H2). apply ssub_hd in H1, H2. unfold sub_step in *.
  hd_cases x; hd_cases y; try done; hd_cases z; try done; try congruence.
  all: destruct_and?; subst; split_and?; eauto using crT_trans.
Qed.

Lemma idle_ssub S S' : ssub S S' → idle S ↔ idle S'.
Proof.
  intros H. specialize (H 1). simpl in H. unfold sub_step in H. rewrite !idle_hd.
  destruct (hd S), (hd S'); naive_solver.
Qed.
(** ** Kinds of types *)

(** The types whose variables admit contraction and weakening: a box,
    under ∀ιs, ∀αs and constraints that hold no end. *)
Fixpoint unlimited (T : ty) : Prop :=
  match T with
  | TBox _ _ _ => True
  | TAllP _ T1 | TAllS _ T1 | TImp LNone _ T1 _ => unlimited T1
  | _ => False
  end.

(** Finite evidence that a type holds no end. It carries no credit, so
    aging and capture leave it alone. *)
Inductive tfree : ty → Prop :=
  | tfree_unit : tfree TUnit
  | tfree_box ub c U : tfree (TBox ub c U)
  | tfree_allp n T : tfree T → tfree (TAllP n T)
  | tfree_alls k T : tfree T → tfree (TAllS k T)
  | tfree_imp C T a : tfree (TImp LNone C T a)
  | tfree_prod T U : tfree T → tfree U → tfree (TProd T U)
  | tfree_sum T U : tfree T → tfree U → tfree (TSum T U).

Lemma unlimited_tfree T : unlimited T → tfree T.
Proof.
  induction T as [| | | |ub c U| | |n T IH|k T IH|[| |] C T IH a|lb C T IH|T IH]; simpl; try done; intros H;
    constructor; auto.
Qed.

Lemma tfree_pinst σ T : tfree T → tfree (pinst_ty σ T).
Proof. intros H. revert σ. induction H; intros σ; simpl; constructor; auto. Qed.

Lemma tfree_sinst σ T : tfree T → tfree (sinst_ty σ T).
Proof. intros H. revert σ. induction H; intros σ; simpl; constructor; auto. Qed.

Lemma unlimited_heads T : unlimited T → heads T = ∅.
Proof.
  induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a| |]; simpl; try done; intros H.
  rewrite IH by done. apply heads_down_empty.
Qed.

Lemma unlimited_hbot T : unlimited T → hbot T = false.
Proof.
  induction T as [| | | | | | |n T IH|k T IH|[| |] C T IH a| |]; simpl; try done; intros H.
  rewrite IH, unlimited_heads by done. apply hbnd_empty.
Qed.

Lemma unlimited_pinst σ U : unlimited U → unlimited (pinst_ty σ U).
Proof.
  revert σ. induction U as [| | | |ub c U| | |n T IH|k T IH|[| |] C T IH a| |]; intros σ; simpl; auto.
Qed.

(** ** The annotations of the instance N = ∞

    [ty_df] sets every credit inside a type to ∞, every cost to ∞, every
    ticket to ∞. *)

Fixpoint ty_df (T : ty) : ty :=
  match T with
  | TUnit => TUnit
  | TLolli ub lb _ T1 U _ => TLolli ub lb None (ty_df T1) (ty_df U) None
  | TProd T1 U => TProd (ty_df T1) (ty_df U)
  | TSum T1 U => TSum (ty_df T1) (ty_df U)
  | TBox ub _ U => TBox ub None (ty_df U)
  | TSess s x _ _ => TSess (sty_df s) x None tinf
  | TExP n T1 => TExP n (ty_df T1)
  | TAllP n T1 => TAllP n (ty_df T1)
  | TAllS k T1 => TAllS k (ty_df T1)
  | TImp lb C T1 _ => TImp lb C (ty_df T1) None
  | TAnd lb C T1 => TAnd lb C (ty_df T1)
  | TFresh T1 => TFresh (ty_df T1)
  end
with sty_df (s : sty) : sty :=
  match s with
  | SRcv m T => SRcv m (ty_df T)
  | SSnd m T => SSnd m (ty_df T)
  | SMu s' => SMu (sty_df s')
  | SSeq s1 s2 => SSeq (sty_df s1) (sty_df s2)
  | SPlus s1 s2 => SPlus (sty_df s1) (sty_df s2)
  | SWith s1 s2 => SWith (sty_df s1) (sty_df s2)
  | s => s
  end.

Lemma df_mut_idem : (∀ T, ty_df (ty_df T) = ty_df T) ∧ (∀ s, sty_df (sty_df s) = sty_df s).
Proof. apply ty_sty_mut_ind; intros; simpl; congruence. Qed.

Lemma ty_df_idem T : ty_df (ty_df T) = ty_df T.
Proof. apply df_mut_idem. Qed.
Lemma sty_df_idem s : sty_df (sty_df s) = sty_df s.
Proof. apply df_mut_idem. Qed.

(** The box of the earlier development, □^u[c](∀ιs αs. C. U), is
    ∀ιs. (C ⇒ ∀αs. □^u[c] U) with no end and the credit ∞ (2026-12-10,
    split-forall; 2026-12-11, split-quant). C speaks of ιs as the
    constraint of a binder of n variables does ([bcs_bind]). *)
Notation tbox n k C ub c U :=
  (TAllP n (TImp LNone (bcs_bind n C) (TAllS k (TBox ub c U)) None)) (only parsing).

(** The existential of the earlier development, ∃_l ιs. C. T, is
    ∃ιs. (C ∧_l T) with the lower bound l outside the binder
    (2026-12-13, split-ex). C speaks of ιs as the constraint of a
    binder of n variables does ([bcs_bind]), and l is shifted past the
    binder. *)
Notation TEx lb n C T :=
  (TExP n (TAnd (lb_map (pt_inst (pshift n)) lb) (bcs_bind n C) T)) (only parsing).

Lemma pt_bnd_pshift n x : pt_bnd n (pt_inst (pshift n) x) = false.
Proof.
  unfold pt_bnd. rewrite pt_root_inst. destruct (pt_root x) as [a|a|p b κ]; [done| |done].
  cbn. apply bool_decide_eq_false. lia.
Qed.

Lemma pdown_pshift n x : pt_inst (pdown n) (pt_inst (pshift n) x) = x.
Proof.
  rewrite pt_inst_comp. rewrite <-(pt_inst_pvar x) at 2. apply pt_inst_ext. intros a.
  unfold compose, pshift, pdown. rewrite pt_inst_pvar_at. f_equal. lia.
Qed.

Lemma heads_tex lb n C T : heads (TEx lb n C T) = lb_heads lb.
Proof.
  destruct lb as [| |x]; cbn [heads lb_heads lb_map]; [apply heads_down_empty|apply heads_down_empty|].
  unfold heads_down. apply set_eq. intros y. rewrite elem_of_map, elem_of_singleton. split.
  - intros (z & -> & Hz). apply elem_of_filter in Hz as [_ ->%elem_of_singleton]. apply pdown_pshift.
  - intros ->. exists (pt_inst (pshift n) x). split; [by rewrite pdown_pshift|].
    apply elem_of_filter. split; [apply pt_bnd_pshift|by apply elem_of_singleton].
Qed.

Lemma hbot_tex lb n C T : hbot (TEx lb n C T) = match lb with LBot => true | _ => false end.
Proof.
  destruct lb as [| |x]; cbn [hbot heads lb_heads lb_map orb]; [apply hbnd_empty|done|].
  unfold hbnd. apply bool_decide_eq_false. intros (y & ->%elem_of_singleton & Hy).
  rewrite pt_bnd_pshift in Hy. discriminate.
Qed.

(** ** The new quantifier (2026-12-14, split-fresh)

    Иι. T is the type of a computation that creates the point ι. No
    value has this type, so И stands only at the top of the type of a
    judgment, never in a value position. [plain T] says T is not a
    И type. A placement puts the new point at an existing point p
    (E-At) or at a fresh base under a constraint C (E-Fresh), and
    [placed T ρ] is the type the placement gives to the body. *)
Definition plain (T : ty) : Prop := match T with TFresh _ => False | _ => True end.

Lemma plain_pinst σ T : plain (pinst_ty σ T) ↔ plain T.
Proof. by destruct T. Qed.

Lemma plain_or_fresh T : plain T ∨ ∃ T0, T = TFresh T0.
Proof. destruct T; try (by left). right. by eexists. Qed.

Global Instance plain_dec T : Decision (plain T).
Proof. destruct T; first [left; exact I | right; exact (λ H, H)]. Defined.

Lemma tfree_plain T : tfree T → plain T.
Proof. by destruct 1. Qed.

Lemma plain_sinst σ T : plain (sinst_ty σ T) ↔ plain T.
Proof. by destruct T. Qed.

Lemma plain_df T : plain (ty_df T) ↔ plain T.
Proof. by destruct T. Qed.

Inductive place :=
  | PAt (p : point)
  | PFresh (C : bcs).

Definition placed (T : ty) (ρ : place) : ty :=
  match ρ with
  | PAt p => ty_inst [p] T
  | PFresh C => TEx LBot 1 C T
  end.

Lemma plain_placed_fresh T C : plain (placed T (PFresh C)).
Proof. exact I. Qed.

(** The number of leading И binders. A placement at a point removes
    one, a fresh placement removes all. *)
Fixpoint fdepth (T : ty) : nat := match T with TFresh T1 => S (fdepth T1) | _ => 0 end.

Lemma fdepth_pinst σ T : fdepth (pinst_ty σ T) = fdepth T.
Proof. induction T in σ |- *; simpl; auto. Qed.

Lemma fdepth_placed_at T p : fdepth (placed T (PAt p)) = fdepth T.
Proof. apply fdepth_pinst. Qed.

Lemma fdepth_zero_plain T : fdepth T = 0 → plain T.
Proof. by destruct T. Qed.

(** No И at the top of T or directly under its quantifier, constraint
    and existential layers. An abstraction has such a type
    ([typed_abs_nofr], static/Inversion.v). *)
Fixpoint nofr (T : ty) : Prop :=
  match T with
  | TFresh _ => False
  | TExP _ T1 | TAllP _ T1 | TAllS _ T1 | TImp _ _ T1 _ | TAnd _ _ T1 => nofr T1
  | _ => True
  end.

Lemma nofr_plain T : nofr T → plain T.
Proof. by destruct T. Qed.

Lemma unlimited_plain T : unlimited T → plain T.
Proof. by destruct T. Qed.

Lemma nofr_pinst σ T : nofr (pinst_ty σ T) ↔ nofr T.
Proof. induction T in σ |- *; simpl; auto. Qed.

Lemma nofr_sinst σ T : nofr (sinst_ty σ T) ↔ nofr T.
Proof. induction T in σ |- *; simpl; auto. Qed.

Lemma nofr_df T : nofr (ty_df T) ↔ nofr T.
Proof. induction T; simpl; auto. Qed.
