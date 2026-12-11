(** * Counters of held ends (stage S6, proposal §2.10)

    The maps and the updates the counter component of the relation reads
    (relation/Relation.v, mode [Some N]). A penv maps an end to its
    protocol, a session type with its annotations, and a cenv maps it to
    its counter and its tickets. An action on o sets the counter of o
    back to its tickets and ticks every other counter by one, truncated
    at 0 ([refill]). The ends of a moved value leave with one unit less
    ([fhand]). New ends start at their tickets ([cnew]). An idle end, at
    session type Skip, is exempt from the checks "≥ 1" ([fspare]). A
    link moves no counter and asks [lok]. *)

From GV Require Export lang.Semantics static.Contexts relation.Ord.

(** ** Maps of ends *)

Abbreviation penv := (gmap cend sty).
Abbreviation cenv := (gmap cend (fuel * tix)).

(** The map without the ends of X, and the map on the ends of X. *)
Definition mrem {Y : Type} (X : gset cend) (m : gmap cend Y) : gmap cend Y :=
  filter (λ kv : cend * Y, kv.1 ∉ X) m.
Definition mres {Y : Type} (X : gset cend) (m : gmap cend Y) : gmap cend Y :=
  filter (λ kv : cend * Y, kv.1 ∈ X) m.

Lemma lookup_mrem_Some {Y : Type} (X : gset cend) (m : gmap cend Y) o a :
  mrem X m !! o = Some a ↔ m !! o = Some a ∧ o ∉ X.
Proof. unfold mrem. by rewrite map_lookup_filter_Some. Qed.

Lemma lookup_mres_Some {Y : Type} (X : gset cend) (m : gmap cend Y) o a :
  mres X m !! o = Some a ↔ m !! o = Some a ∧ o ∈ X.
Proof. unfold mres. by rewrite map_lookup_filter_Some. Qed.

Lemma dom_mrem {Y : Type} (X : gset cend) (m : gmap cend Y) : dom (mrem X m) = dom m ∖ X.
Proof.
  apply set_eq. intros o. rewrite elem_of_difference, !elem_of_dom. split.
  - intros [a Ha]. apply lookup_mrem_Some in Ha as [Ha Hx]. eauto.
  - intros [[a Ha] Hx]. exists a. by apply lookup_mrem_Some.
Qed.

Lemma dom_mres {Y : Type} (X : gset cend) (m : gmap cend Y) : dom (mres X m) = dom m ∩ X.
Proof.
  apply set_eq. intros o. rewrite elem_of_intersection, !elem_of_dom. split.
  - intros [a Ha]. apply lookup_mres_Some in Ha as [Ha Hx]. eauto.
  - intros [[a Ha] Hx]. exists a. by apply lookup_mres_Some.
Qed.

(** [renk g m m']: m' is m with every end o renamed to g o. *)
Definition renk {Y : Type} (g : cend → cend) (m m' : gmap cend Y) : Prop :=
  (∀ o v, m !! o = Some v → m' !! g o = Some v) ∧
  (∀ o' v, m' !! o' = Some v → ∃ o, o' = g o ∧ m !! o = Some v).

(** g renames the ends of m injectively. *)
Definition kinj {Y : Type} (g : cend → cend) (m : gmap cend Y) : Prop :=
  ∀ o1 o2 v1 v2, m !! o1 = Some v1 → m !! o2 = Some v2 → g o1 = g o2 → o1 = o2.

Lemma renk_id {Y : Type} (m : gmap cend Y) : renk id m m.
Proof. split; [done|]. intros o v H. by exists o. Qed.

Lemma kinj_id {Y : Type} (m : gmap cend Y) : kinj id m.
Proof. by intros o1 o2 v1 v2 _ _. Qed.

Lemma renk_compose {Y : Type} (g h : cend → cend) (m m1 m2 : gmap cend Y) :
  renk h m m1 → renk g m1 m2 → renk (g ∘ h) m m2.
Proof.
  intros [H1 H2] [G1 G2]. split.
  - intros o v Ho. apply G1. by apply H1.
  - intros o' v Ho'. destruct (G2 o' v Ho') as (o1 & -> & Ho1).
    destruct (H2 o1 v Ho1) as (o & -> & Ho). by exists o.
Qed.

Lemma kinj_compose {Y : Type} (g h : cend → cend) (m m1 : gmap cend Y) :
  renk h m m1 → kinj h m → kinj g m1 → kinj (g ∘ h) m.
Proof.
  intros [H1 _] Hh Hg o1 o2 v1 v2 Ho1 Ho2 Heq. apply (Hh o1 o2 v1 v2 Ho1 Ho2).
  apply (Hg (h o1) (h o2) v1 v2); [by apply H1|by apply H1|exact Heq].
Qed.

Lemma kinj_nil {Y : Type} (g : cend → cend) : kinj (Y := Y) g ∅.
Proof. intros ? ? ? ?; by rewrite lookup_empty. Qed.

Lemma kinj_union {Y : Type} (g : cend → cend) (m1 m2 : gmap cend Y) :
  kinj g m1 → kinj g m2 → (∀ o1 o2, o1 ∈ dom m1 → o2 ∈ dom m2 → g o1 ≠ g o2) →
  kinj g (m1 ∪ m2).
Proof.
  intros H1 H2 Hx o1 o2 v1 v2 Ho1 Ho2 Heq.
  apply lookup_union_Some_raw in Ho1 as [Ho1|[N1 Ho1]], Ho2 as [Ho2|[N2 Ho2]].
  - exact (H1 o1 o2 v1 v2 Ho1 Ho2 Heq).
  - exfalso. apply (Hx o1 o2); [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  - exfalso. apply (Hx o2 o1); [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  - exact (H2 o1 o2 v1 v2 Ho1 Ho2 Heq).
Qed.


(** ** Counters, idle ends and the update *)

(** One unit less, truncated at 0. ∞ stays ∞. *)
Definition ftick (f : fuel) : fuel := fsub f (Some 1).

(** An entry of φ is the counter of an end and its tickets with their
    bound. A tick lowers the counter and keeps the tickets. *)
Definition ctick (p : fuel * tix) : fuel * tix := (ftick p.1, p.2).

(** An idle end ([idle], types/Types.v): its session type is Skip. *)

Definition idle_at (Π : penv) (o : cend) : Prop := ∃ S, Π !! o = Some S ∧ idle S.

(** The ends X have a unit to spare: every counter on X of an end that is
    not idle is at least 1. F-Tick asks it of the other ends of an action,
    the hand-over of the ends of a sent value. *)
Definition fspare (Π : penv) (φ : cenv) (X : gset cend) : Prop :=
  ∀ o f, o ∈ X → φ !! o = Some f → ¬ idle_at Π o → fle (Some 1) f.1.

(** An action on o: o goes back to its tickets, the other counters tick. *)
Definition refill (o : cend) (φ : cenv) : cenv :=
  match φ !! o with
  | Some (_, m) => <[o := (m.1, m)]> (ctick <$> delete o φ)
  | None => ctick <$> φ
  end.

Lemma refill_lookup o φ f m : φ !! o = Some (f, m) → refill o φ = <[o := (m.1, m)]> (ctick <$> delete o φ).
Proof. intros H. unfold refill. by rewrite H. Qed.

(** The counters the ends M take with them: one unit less. *)
Definition fhand (M : gset cend) (φ : cenv) : cenv := ctick <$> mres M φ.

(** The ends c⁺ and c⁻ of a new channel, at S and its dual, each at its
    tickets. *)
Definition pnew (c : chan) (S : sty) (Π : penv) : penv := <[EPos c := S]> (<[ENeg c := dual S]> Π).
Definition cnew (m1 m2 : tix) (c : chan) (φ : cenv) : cenv :=
  <[EPos c := (m1.1, m1)]> (<[ENeg c := (m2.1, m2)]> φ).

(** A new channel is fresh against the thread's own maps. *)
Definition ffresh (c : chan) (Π : penv) (φ : cenv) : Prop :=
  (EPos c ∉ dom Π) ∧ (ENeg c ∉ dom Π) ∧ (EPos c ∉ dom φ) ∧ (ENeg c ∉ dom φ).

(** The two ends of a link label, held at protocols dual up to ⊑,
    S1 ⊑ dual S2. *)
Definition plink (Π : penv) (os : gset cend) : Prop :=
  ∃ o1 o2 S1 S2, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧ Π !! o1 = Some S1 ∧ Π !! o2 = Some S2 ∧
    ssub S1 (dual S2).

(** The tickets of a link: the counter of each linked end exceeds what the
    bound of the other leaves its dual end, a1 + m2 > u2 and a2 + m1 > u1. *)
Definition lok (φ : cenv) (os : gset cend) : Prop :=
  ∀ o1 o2 p1 p2, os = {[o1]} ∪ {[o2]} → o1 ≠ o2 → φ !! o1 = Some p1 → φ !! o2 = Some p2 →
    tlink p1.1 p2.2 ∧ tlink p2.1 p1.2.

(** ** The counter conditions of the relation *)

(** The protocols of an environment of the relation: the session type of
    each end, with its annotations. *)
Definition spen {Y : Type} (Θ : gmap cend (sty * Y)) : penv := fst <$> Θ.

(** An action on o at frame d, in the mode N. F-Wait: o is held and,
    in the lock-free mode, not idle. The deadlock-free mode closes an end
    at Skip ([close_ok], types/Types.v). F-Tick: every other end that is
    not idle has a unit to spare, and so has the frame. *)
Definition cact (N : mode) (d : fuel) (Π : penv) (φ : cenv) (o : cend) : Prop :=
  (N = None ∨ ¬ idle_at Π o) ∧ o ∈ dom φ ∧ fspare Π φ (dom φ ∖ {[o]}) ∧ fle (Some 1) d.

(** Every counter of an end that is not idle is at least a. *)
Definition cabove (a : fuel) (Π : penv) (φ : cenv) : Prop :=
  ∀ o f, φ !! o = Some f → ¬ idle_at Π o → fle a f.1.

(** The counters at a call of a closure of credit a created at φ: the
    same ends and tickets, every counter at least its value at creation
    minus a (per-end capture). *)
Definition ccall (a : fuel) (φ φ0 : cenv) : Prop :=
  dom φ0 = dom φ ∧
  ∀ o f f', φ !! o = Some f → φ0 !! o = Some f' → f'.2 = f.2 ∧ fle (fsub f.1 a) f'.1.

(** A new channel is fresh against the counters. *)
Definition cfreshk (c : chan) (φ : cenv) : Prop := (EPos c ∉ dom φ) ∧ (ENeg c ∉ dom φ).

(** ** Facts the relation reads *)

Lemma fle_ftick f f' : fle f f' → fle (ftick f) (ftick f').
Proof. destruct f, f'; simpl; lia. Qed.

Lemma kinj_dom {Y Z : Type} (g : cend → cend) (m : gmap cend Y) (m1 : gmap cend Z) :
  dom m1 ⊆ dom m → kinj g m → kinj g m1.
Proof.
  intros Hd Hk o1 o2 v1 v2 H1 H2 Heq.
  apply elem_of_dom_2 in H1, H2. apply Hd, elem_of_dom in H1 as [w1 W1], H2 as [w2 W2].
  exact (Hk o1 o2 w1 w2 W1 W2 Heq).
Qed.

Lemma renk_dom {Y : Type} (g : cend → cend) (m m' : gmap cend Y) :
  renk g m m' → dom m' = set_map g (dom m).
Proof.
  intros [A B]. apply set_eq. intros o'. rewrite elem_of_map. split.
  - intros [v Hv]%elem_of_dom. destruct (B o' v Hv) as (o & -> & Ho).
    exists o. split; [done|]. by apply elem_of_dom_2 in Ho.
  - intros (o & -> & [v Hv]%elem_of_dom). apply elem_of_dom. eauto.
Qed.
