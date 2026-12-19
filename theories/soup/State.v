(** * Soup states (stage S8)

    The records of soup/Soup.v live in a file of their own, because the
    record syntax clashes with the notation of the typing judgment
    (.claude/notes/redesign/progress.md, S3, syntax). *)

From GV Require Export relation.Counters lang.Process types.Erasure.

(** ** Ownership *)

Record hold := Hold { h_th : nat; h_pt : point; h_ctr : fuel; h_cap : tix }.

Global Instance hold_eq_dec : EqDecision hold.
Proof. solve_decision. Defined.

Abbreviation own := (gmap cend hold).

(** A state carries the ranked world of its run so far. A creation may
    grow it, and no step shrinks it. *)
Record lfstate := LFState { s_q : config; s_K : own; s_W : world }.

(** The choice of a step: the tickets of the two ends, the point of the
    positive end and the grown world of a creation (O-New, F-New), and
    the ends a spawn or a message moves. The moved ends are the domain of
    the environment the moved value is related at, which the syntax of
    the value does not fix. *)
Record tchoice := TChoice { tc_m1 : tix; tc_m2 : tix; tc_pt : point; tc_W : world; tc_M : gset cend;
  tc_d : chan }.

(** The choice tc with the moved ends M. *)
Definition tc_mv (tc : tchoice) (M : gset cend) : tchoice :=
  TChoice (tc_m1 tc) (tc_m2 tc) (tc_pt tc) (tc_W tc) M (tc_d tc).

(** A released end: an end whose dual end is held by no thread, because
    the dual end was discarded and released the channel. Its protocol in
    A is idle. The domain D is the domain of the ownership. *)
Definition krel (D : gset cend) (A : senv) (o : cend) : Prop :=
  edual o ∉ D ∧ ∃ y, A !! o = Some y ∧ idle y.1.

Lemma krel_frame D D' A A' o : krel D A o → (edual o ∈ D' → edual o ∈ D) → A' !! o = A !! o → krel D' A' o.
Proof. intros [H1 (y & Hy & Hi)] HD HA. split; [naive_solver|]. exists y. by rewrite HA. Qed.

(** A released end is neither end of a channel whose two ends are held. *)
Lemma krel_ne D A o p : krel D A o → p ∈ D → edual p ∈ D → o ≠ p ∧ o ≠ edual p.
Proof.
  intros [H _] H1 H2. split; intros ->; [done|]. apply H. by rewrite edual_edual.
Qed.

(** The entries of thread t, its counters with their tickets, and the
    part of a map on its ends. *)
Definition kth (K : own) (t : nat) : own := filter (λ kv : cend * hold, kv.2.(h_th) = t) K.
Definition hctr (h : hold) : fuel * tix := (h.(h_ctr), h.(h_cap)).
Definition ctrs (K : own) (t : nat) : cenv := hctr <$> kth K t.
Definition kres {Y : Type} (K : own) (t : nat) (m : gmap cend Y) : gmap cend Y :=
  filter (λ kv : cend * Y, kv.1 ∈ dom (kth K t)) m.

(** The environment of thread t in the one relation: each end the thread
    holds, at its protocol and point in A and its counter and tickets in K. *)
Definition kenv (A : senv) (K : own) (t : nat) : gmap cend ((sty * point) * (fuel * tix)) :=
  map_zip (kres K t A) (ctrs K t).

(** Every counter is finite. *)
Definition kfin (K : own) : Prop := ∀ o h, K !! o = Some h → is_Some h.(h_ctr).

(** Tickets and bound t below t': fewer tickets, a larger bound. Two
    ends below a pair of tickets and bounds make a pair ([tpair_below]). *)
Definition tbelow (t t' : tix) : Prop := fle t.1 t'.1 ∧ fle t'.2 t.2.

Lemma tbelow_refl t : tbelow t t.
Proof. split; apply fle_refl. Qed.

Lemma tpair_below t s t' s' : tbelow t t' → tbelow s s' → tpair t' s' → tpair t s.
Proof.
  unfold tbelow, tpair.
  destruct t as [[m|] [u|]], s as [[k|] [v|]], t' as [[m'|] [u'|]], s' as [[k'|] [v'|]]; simpl; lia.
Qed.

(** ** The clauses of the soup at one index

    [Erl Ψ U e] is the relation of a thread at its environment and result
    type. soup/Soup.v instantiates it with the one relation at mode
    [Some N] at one index. The environment of thread t is [kenv A K t],
    the protocols and points of A next to the counters and tickets of K.
    The duality of session types up to annotations is spelled out,
    [sdual S S'] of relation/Relation.v, and the protocols of the two ends
    of an internal channel are dual up to ⊑ ([sp_pdual]). An end of the
    interface Σ is held at its entry of Σ in A ([sp_sig]). Every counter
    is at most the tickets of its end, which are finite ([sp_cap]), and
    the tickets of the two ends of an internal channel meet the bounds of
    both ends ([sp_tsum], [tpair], co-tickets). An end o of the interface
    has tickets and bound below those of the interface annotations η
    ([sp_sigcap], [tbelow]), so a cut of two interfaces whose annotations
    make a pair makes one. The parameter N is not read. *)
Record soup_gen (rl : Prop) (η : iann) (Erl : gmap cend ((sty * point) * (fuel * tix)) → ty → expr → Prop)
    (Σ : senv) (T : ty) (a : lfstate) (A : senv) (U : nat → ty) : Prop := SoupGen {
  sp_tfree : tfree T;
  sp_rel t e : (s_q a).2 !! t = Some e → Erl (kenv A (s_K a) t) (U t) e;
  sp_ty t e : (s_q a).2 !! t = Some e → U t = T ∨ U t = TUnit;
  sp_pts : snd <$> A = h_pt <$> s_K a;
  sp_owner o h : s_K a !! o = Some h → is_Some ((s_q a).2 !! h.(h_th));
  sp_closed o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 ∨ o ∈ dom Σ ∨ (rl ∧ krel (dom (s_K a)) A o);
  sp_pair o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 → edual o ∈ dom (s_K a);
  sp_sdual o S x S' x' : A !! o = Some (S, x) → A !! edual o = Some (S', x') →
    ech o ∈ (s_q a).1 → x' = x‾ ∧ sequiv (sty_df S') (sty_df (dual S));
  sp_pdual o P x P' x' : A !! o = Some (P, x) → A !! edual o = Some (P', x') → ech o ∈ (s_q a).1 →
    ssub (dual P) P';
  sp_sig o y : Σ !! o = Some y → A !! o = Some y;
  sp_fin o h : s_K a !! o = Some h → is_Some h.(h_ctr);
  sp_cap o h : s_K a !! o = Some h → tcap h.(h_ctr) h.(h_cap);
  sp_tsum o h h' : s_K a !! o = Some h → s_K a !! edual o = Some h' → ech o ∈ (s_q a).1 →
    tpair h.(h_cap) h'.(h_cap);
  sp_sigcap o h : o ∈ dom Σ → s_K a !! o = Some h → tbelow h.(h_cap) (η o).2
}.

(** ** The soup as relation and consistency

    The map reads a soup state as two parts: every thread in the relation
    at its result type, and the state consistent with A
    ([soup_consistent]). [soup_gen_iff] shows the record is exactly the
    two parts beside [tfree T]. *)
Definition soup_consistent (rl : Prop) (η : iann) (Σ : senv) (a : lfstate) (A : senv) : Prop :=
  snd <$> A = h_pt <$> s_K a ∧
  (∀ o h, s_K a !! o = Some h → is_Some ((s_q a).2 !! h.(h_th))) ∧
  (∀ o, o ∈ dom (s_K a) → ech o ∈ (s_q a).1 ∨ o ∈ dom Σ ∨ (rl ∧ krel (dom (s_K a)) A o)) ∧
  (∀ o, o ∈ dom (s_K a) → ech o ∈ (s_q a).1 → edual o ∈ dom (s_K a)) ∧
  (∀ o S x S' x', A !! o = Some (S, x) → A !! edual o = Some (S', x') →
     ech o ∈ (s_q a).1 → x' = x‾ ∧ sequiv (sty_df S') (sty_df (dual S))) ∧
  (∀ o P x P' x', A !! o = Some (P, x) → A !! edual o = Some (P', x') → ech o ∈ (s_q a).1 →
     ssub (dual P) P') ∧
  (∀ o y, Σ !! o = Some y → A !! o = Some y) ∧
  (∀ o h, s_K a !! o = Some h → is_Some h.(h_ctr)) ∧
  (∀ o h, s_K a !! o = Some h → tcap h.(h_ctr) h.(h_cap)) ∧
  (∀ o h h', s_K a !! o = Some h → s_K a !! edual o = Some h' → ech o ∈ (s_q a).1 →
     tpair h.(h_cap) h'.(h_cap)) ∧
  (∀ o h, o ∈ dom Σ → s_K a !! o = Some h → tbelow h.(h_cap) (η o).2).

Lemma soup_gen_iff rl η Erl Σ T a A U :
  soup_gen rl η Erl Σ T a A U ↔
    tfree T ∧
    (∀ t e, (s_q a).2 !! t = Some e → Erl (kenv A (s_K a) t) (U t) e ∧ (U t = T ∨ U t = TUnit)) ∧
    soup_consistent rl η Σ a A.
Proof.
  split.
  - intros []. split_and!; try done; intros; split; eauto.
  - intros (Ht & Hr & H1 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H11 & H12 & H13).
    exact (SoupGen _ _ _ _ _ _ _ _ Ht (λ t e H, proj1 (Hr t e H)) (λ t e H, proj2 (Hr t e H))
             H1 H3 H4 H5 H6 H7 H8 H9 H11 H12 H13).
Qed.

(** Over the empty interface the annotations are not read. *)
Lemma soup_gen_ann rl η η' Erl T a A U :
  soup_gen rl η Erl ∅ T a A U → soup_gen rl η' Erl ∅ T a A U.
Proof.
  intros []. constructor; try done. all: intros o h Ho; by rewrite dom_empty_L in Ho.
Qed.

(** A soup without released ends is one that allows them. *)
Lemma soup_gen_rl (rl rl' : Prop) η Erl Σ T a A U :
  (rl → rl') → soup_gen rl η Erl Σ T a A U → soup_gen rl' η Erl Σ T a A U.
Proof.
  intros Hr Hs. constructor; try apply Hs.
  intros o Ho. destruct (sp_closed _ _ _ _ _ _ _ _ Hs o Ho) as [H|[H|[H1 H2]]];
    [by left|by right; left|right; right; auto].
Qed.
