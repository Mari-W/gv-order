(** * Open runs and the lock-free relation (P_LF v2, stage 3)

    An open run of a component over an interface carries, at every
    position, the configuration, the event, the interface (views at mode
    [Some N]) and a world:

      ρ = (q, l, Ψ, W) : ℕ → config × option event × menv × world

    A τ step of the component keeps the interface but at a mixed link
    ([ctau]); its world is chosen by a creation policy A of the component.
    An offer to the environment updates the interface by the Q clauses
    ([ooffer]); a receive reads an input admissible at the trace world (V
    at every level), the environment may grow the world. A stuck
    configuration may stutter while its offers stay pending.

    Two predicates read the run: [tstarve ρ t k] (from k on, thread t
    takes part in no event, has its redex on some end, and that end is an
    interface end infinitely often) and [neglect ρ o k] (from k on, o stays
    in the interface, no thread has its redex on o and no event acts on o).
    The run clauses:

      (L1) if no thread is ever starved, every pending thread takes part in
           an event later;
      (L2) a neglected non-idle interface end o at point y is matched by a
           starved thread waiting on an interface end at a point below y‾
           in the trace world, or on a link (Fix L: a link compares no
           points).

    [Runs] asks a causal, total and valid creation policy such that every
    open-fair open run following it satisfies (L1) and (L2). The lock-free
    relation is P at a finite bound with the run clauses:

      P_LF^{N,R}⟦Ψ ⊢ T⟧ p := (∀ n, p ∈ Pm live (Some N) n R Ψ T) ∧ Runs N R Ψ T p

    At the empty interface the open runs that follow the policy are the
    closed runs of lockfree/Fair.v with a world trace, and (L1) is
    lock freedom ([plf_adequacy]). *)

From GV Require Export compat.ConnectP lockfree.Fair.
From GV Require Import lockfree.FairRun.

(** ** Ends an event acts on *)

Definition ev_acts (ev : event) (o : cend) : Prop :=
  match ev with
  | EvOffer _ σ => o ∈ sends σ ∨ (∃ o' v, σ = SSend o' v ∧ o ∈ fends v)
  | EvSync _ _ σ => o ∈ sends σ ∨ edual o ∈ sends σ ∨ (∃ o' v, σ = SSend o' v ∧ o ∈ fends v)
  | EvSolo _ (LSess (SLink os)) _ => o ∈ os
  | _ => False
  end.

Definition lacts (l : option event) (o : cend) : Prop :=
  match l with Some ev => ev_acts ev o | None => False end.

(** Thread t has its redex on o. *)
Definition waits (q : config) (t : nat) (o : cend) : Prop :=
  ∃ e σ e', q.2 !! t = Some e ∧ tstep e (LSess σ) e' ∧ o ∈ sends σ.

(** Thread t has a link redex. *)
Definition link_at (q : config) (t : nat) : Prop :=
  ∃ e os e', q.2 !! t = Some e ∧ tstep e (LSess (SLink os)) e'.

(** Some thread has its redex on o. *)
Definition redex_on (q : config) (o : cend) : Prop :=
  ∃ t e σ e', q.2 !! t = Some e ∧ tstep e (LSess σ) e' ∧ o ∈ sends σ.

(** ** Open runs *)

(** The fifth component X of a run is the payload environment of the
    event at each position (F2): the arriving entries Ψin at a receive,
    the payload environment Ψout at a send. Both are witnesses of the Q
    clauses ([ooffer_x]); the receiver drops the arriving entries of the
    channels that become restricted ([mrecv_env]), so the interface
    alone does not keep them. Elsewhere X is unconstrained. *)
Inductive orun := ORun (q : nat → config) (l : nat → option event) (Ψ : nat → menv) (W : nat → world) (X : nat → menv).
Definition or_q (ρ : orun) : nat → config := match ρ with ORun q _ _ _ _ => q end.
Definition or_l (ρ : orun) : nat → option event := match ρ with ORun _ l _ _ _ => l end.
Definition or_Ψ (ρ : orun) : nat → menv := match ρ with ORun _ _ Ψ _ _ => Ψ end.
Definition or_W (ρ : orun) : nat → world := match ρ with ORun _ _ _ W _ => W end.
Definition or_X (ρ : orun) : nat → menv := match ρ with ORun _ _ _ _ X => X end.

(** The run with the payload environment X' at position k. *)
Definition osx (ρ : orun) (k : nat) (X' : menv) : orun :=
  ORun (or_q ρ) (or_l ρ) (or_Ψ ρ) (or_W ρ) (λ j, if decide (j = k) then X' else or_X ρ j).

(** Two runs agree on the prefix that decides the choice at position k:
    the configurations up to k+1, the events, views, worlds and payload
    environments up to k. *)
Definition oagree (ρ ρ' : orun) (k : nat) : Prop :=
  (∀ j, j ≤ S k → or_q ρ j = or_q ρ' j) ∧ (∀ j, j ≤ k → or_l ρ j = or_l ρ' j) ∧
  (∀ j, j ≤ k → or_Ψ ρ j = or_Ψ ρ' j) ∧ (∀ j, j ≤ k → or_W ρ j = or_W ρ' j) ∧
  (∀ j, j ≤ k → or_X ρ j = or_X ρ' j).

(** A creation policy: the component's own choices at position k, read off
    the prefix: the world and the interface after a τ step (a creation, a
    mixed link) and after a send (the views of the ends that leave and of
    the dual ends that join). *)
Definition policy := nat → orun → world → menv → Prop.

Definition pcausal (A : policy) : Prop := ∀ k ρ ρ' w Ψ', oagree ρ ρ' k → A k ρ w Ψ' → A k ρ' w Ψ'.

(** ** F2, the run guarantee on extruded internal ends *)

(** The channels an event acts on as a subject (moves of payload ends do
    not count). *)
Definition ev_subj (ev : event) : gset chan :=
  match ev with
  | EvOffer _ σ | EvSync _ _ σ | EvSolo _ (LSess σ) _ => subjs σ
  | _ => ∅
  end.

Definition lsubj (l : option event) : gset chan :=
  match l with Some ev => ev_subj ev | None => ∅ end.

(** The receive at j restricts the channel of e, whose counter was f:
    e arrives with counter f in Ψin, or e is an interface end at view
    counter f on which the receive does not act (its dual end arrives). *)
Definition qstart (ρ : orun) (j : nat) (e : cend) (f : fuel) : Prop :=
  (∃ i o w, or_l ρ j = Some (EvOffer i (SRecv o w))) ∧ ech e ∉ (or_q ρ j).1 ∧
  ((∃ en, or_X ρ j !! e = Some en ∧ f = en.2.1) ∨
   (or_X ρ j !! e = None ∧ ech e ∉ lsubj (or_l ρ j) ∧ ∃ en, or_Ψ ρ j !! e = Some en ∧ f = en.2.1)).

(** The channel of e became restricted at the receive at j, with e at
    counter f, stayed restricted up to k, and no event between j and k
    acted on it. *)
Definition quiet (ρ : orun) (j k : nat) (e : cend) (f : fuel) : Prop :=
  j < k ∧ qstart ρ j e f ∧
  (∀ m, j < m → m ≤ k → ech e ∈ (or_q ρ m).1) ∧
  (∀ m, j < m → m < k → ech e ∉ lsubj (or_l ρ m)).

(** At a send at k with the interface Ψ' after it, every quiet end e of
    counter f that leaves gets at most one unit below f in the payload
    environment, and f has a unit to spare unless e is idle there (the
    hand-over of a quiet end, as of an interface end ([mhop]), needs a
    spare unit: without it a fused pair could bounce an end forever at
    counter 0); every quiet end that joins the interface (its dual end
    leaves) gets at most f. *)
Definition f2 (ρ : orun) (k : nat) (Ψ' : menv) : Prop :=
  ∀ i o v e j f, or_l ρ k = Some (EvOffer i (SSend o v)) → quiet ρ j k e f →
    (e ∈ fends v → ∀ en, or_X ρ k !! e = Some en → fle en.2.1 (ftick f) ∧ (idle en.1.1 ∨ fle (Some 1) f)) ∧
    (e ∉ fends v → ∀ en, Ψ' !! e = Some en → fle en.2.1 f).

Section open.
  Context (κ : ctable) (N : fuel) (T : ty).

  (** The interface after an offer, by the Q clauses. A receive reads an
      input admissible in the grown world. *)
  Definition ooffer (C : gset chan) (σ : slabel) (Ψ : menv) (W : world) (Ψ' : menv) (W' : world) (K : gset chan) : Prop :=
    match σ with
    | SSend o w => W' = W ∧ K = ∅ ∧
        ∃ (S0 : sty) (x : point) (fm : fuel * fuel) m U S (Ψv Ψr : menv) (Θe Σe : senv) (Ψout Ψe : menv), Ψ !! o = Some ((S0, x), fm) ∧
          unfoldS S0 = SSeq (SSnd m U) S ∧ Ψv ##ₘ Ψr ∧ delete o Ψ = Ψv ∪ Ψr ∧
          (∀ o', o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ C) ∧ send_split (mproj Ψ) Σe Θe ∧
          mproj Ψout = mproj Ψv ∪ Θe ∧ mproj Ψe = Σe ∧
          cnt (Some N) (λ N, mhop Ψv Ψout ∧ mext N Θe Ψout Ψe ∧ mwf Ψout ∧ mwf Ψe) ∧
          (∀ j, Vm κ (Some N) j W Ψout (payload_at m U x) w) ∧
          Ψ' = <[o :=((S, pt_shift 1 x), (fm.2, fm.2))]> (Ψr ∪ Ψe)
    | SRecv o w => wext W W' ∧
        ∃ (S0 : sty) (x : point) (fm : fuel * fuel) m U S (Ψin : menv), Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
          set_map ech (dom Ψin) ## C ∧
          recv_ok (mproj (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj Ψin) ∧
          cnt (Some N) (λ N, mwf Ψin ∧ mrecv_ok N (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) Ψin ∧
            ∀ o' en, Ψin !! o' = Some en → fle en.2.2 N) ∧
          (∀ j, Vm κ (Some N) j W' Ψin (payload_at m U x) w) ∧
          Ψ' = mrecv_env (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) Ψin ∧
          K = recv_back (mproj (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj Ψin)
    | SClose o => W' = W ∧ K = ∅ ∧ ∃ S0 x fm, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SEnd ∧ Ψ' = delete o Ψ
    | SSel o i => W' = W ∧ K = ∅ ∧ ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SPlus S1 S2 ∧
        Ψ' = <[o := ((bsel i S1 S2, sel_pt x i), (fm.2, fm.2))]> Ψ
    | SBra o i => W' = W ∧ K = ∅ ∧ ∃ S0 x fm S1 S2, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SWith S1 S2 ∧
        Ψ' = <[o := ((bsel i S1 S2, bra_pt x i), (fm.2, fm.2))]> Ψ
    | SLink os => W' = W ∧ K = ∅ ∧ ∃ o1 o2 S1 S2 x fm1 fm2, os = {[o1]} ∪ {[o2]} ∧ o1 ≠ o2 ∧
        Ψ !! o1 = Some ((S1, x), fm1) ∧ Ψ !! o2 = Some ((S2, pt_dual x), fm2) ∧ Ψ' = delete o1 (delete o2 Ψ)
    end.

  (** [ooffer] at the payload environment X: the Ψout of a send, the Ψin
      of a receive. *)
  Definition ooffer_x (C : gset chan) (σ : slabel) (Ψ : menv) (W : world) (Ψ' : menv) (W' : world) (K : gset chan) (X : menv) : Prop :=
    match σ with
    | SSend o w => W' = W ∧ K = ∅ ∧
        ∃ (S0 : sty) (x : point) (fm : fuel * fuel) m U S (Ψv Ψr : menv) (Θe Σe : senv) (Ψe : menv), Ψ !! o = Some ((S0, x), fm) ∧
          unfoldS S0 = SSeq (SSnd m U) S ∧ Ψv ##ₘ Ψr ∧ delete o Ψ = Ψv ∪ Ψr ∧
          (∀ o', o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ C) ∧ send_split (mproj Ψ) Σe Θe ∧
          mproj X = mproj Ψv ∪ Θe ∧ mproj Ψe = Σe ∧
          cnt (Some N) (λ N, mhop Ψv X ∧ mext N Θe X Ψe ∧ mwf X ∧ mwf Ψe) ∧
          (∀ j, Vm κ (Some N) j W X (payload_at m U x) w) ∧
          Ψ' = <[o :=((S, pt_shift 1 x), (fm.2, fm.2))]> (Ψr ∪ Ψe)
    | SRecv o w => wext W W' ∧
        ∃ (S0 : sty) (x : point) (fm : fuel * fuel) m U S, Ψ !! o = Some ((S0, x), fm) ∧ unfoldS S0 = SSeq (SRcv m U) S ∧
          set_map ech (dom X) ## C ∧
          recv_ok (mproj (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj X) ∧
          cnt (Some N) (λ N, mwf X ∧ mrecv_ok N (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) X ∧
            ∀ o' en, X !! o' = Some en → fle en.2.2 N) ∧
          (∀ j, Vm κ (Some N) j W' X (payload_at m U x) w) ∧
          Ψ' = mrecv_env (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) X ∧
          K = recv_back (mproj (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj X)
    | _ => ooffer C σ Ψ W Ψ' W' K
    end.

  Lemma ooffer_x_ooffer C σ Ψ W Ψ' W' K X : ooffer_x C σ Ψ W Ψ' W' K X → ooffer C σ Ψ W Ψ' W' K.
  Proof.
    destruct σ as [o w|o w| | | |]; simpl; try done.
    - intros (H1 & H2 & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & H). split; [done|]. split; [done|].
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, X, Ψe. exact H.
    - intros (H1 & S0 & x & fm & m & U & S & H). split; [done|]. exists S0, x, fm, m, U, S, X. exact H.
  Qed.

  Lemma ooffer_ooffer_x C σ Ψ W Ψ' W' K : ooffer C σ Ψ W Ψ' W' K → ∃ X, ooffer_x C σ Ψ W Ψ' W' K X.
  Proof.
    destruct σ as [o w|o w| | | |]; simpl; try (intros H; exists ∅; exact H).
    - intros (H1 & H2 & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & H). exists Ψout. split; [done|]. split; [done|].
      exists S0, x, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψe. exact H.
    - intros (H1 & S0 & x & fm & m & U & S & Ψin & H). exists Ψin. split; [done|]. exists S0, x, fm, m, U, S. exact H.
  Qed.

  (** One position of an open run following the policy A. The component
      reaches the world w (its choice after a τ step or a send, the
      input's world after a receive); the environment may grow the world
      beyond w at every position (Fix W): in P-Connect the other component
      creates, and the outside sends to it, between two events of one
      component. *)
  Definition ostep (A : policy) (ρ : orun) (k : nat) : Prop :=
    (∃ ev w, or_l ρ k = Some ev ∧ itstep (or_q ρ k) ev (or_q ρ (S k)) ∧
       ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) (or_Ψ ρ (S k)) ∧ A k ρ w (or_Ψ ρ (S k)) ∧ wext w (or_W ρ (S k))) ∨
    (∃ i σ q' K w, or_l ρ k = Some (EvOffer i σ) ∧ istep (or_q ρ k) (EvOffer i σ) q' ∧
       or_q ρ (S k) = (q'.1 ∪ K, q'.2) ∧
       ooffer_x (or_q ρ k).1 σ (or_Ψ ρ k) (or_W ρ k) (or_Ψ ρ (S k)) w K (or_X ρ k) ∧ wext w (or_W ρ (S k)) ∧
       (∀ o v, σ = SSend o v → A k ρ w (or_Ψ ρ (S k)))) ∨
    (stuck (or_q ρ k) ∧ or_q ρ (S k) = or_q ρ k ∧ or_l ρ k = None ∧
       or_Ψ ρ (S k) = or_Ψ ρ k ∧ wext (or_W ρ k) (or_W ρ (S k))).

  (** An open run of p over Ψ0 from the ranked world R, following A. *)
  Definition orun_of (A : policy) (R : world) (Ψ0 : menv) (p : proc) (ρ : orun) : Prop :=
    erase (or_q ρ 0) = p ∧ or_Ψ ρ 0 = Ψ0 ∧ or_W ρ 0 = R ∧
    (∀ k, wext (or_W ρ k) (or_W ρ (S k))) ∧ (∀ k, ostep A ρ k).

  (** Open weak fairness: a thread continuously enabled for a τ step
      takes part. *)
  Definition ofair (ρ : orun) : Prop :=
    ∀ t i, ∃ j, i ≤ j ∧ (t ∈ lparts (or_l ρ j) ∨ ¬ tenabled (or_q ρ j) t).

  (** o is starved from k: a redex on o stays and no event acts on o, and
      o is an interface end infinitely often. Its dual end may come back
      from the environment at fresh views between two visits (D15). *)
  Definition starve (ρ : orun) (o : cend) (k : nat) : Prop :=
    (∀ j, k ≤ j → redex_on (or_q ρ j) o ∧ ¬ lacts (or_l ρ j) o) ∧
    (∀ j, k ≤ j → ∃ j', j ≤ j' ∧ o ∈ dom (or_Ψ ρ j')).

  (** Thread t is starved from k (Fix T): from k on it takes part in no
      event and has its redex on some end, and infinitely often that end
      is an interface end. The end may change its name along the run: a
      link of the dual end with an interface end renames it ([csub]), and
      a receive of the dual end makes it internal again. *)
  Definition tstarve (ρ : orun) (t : nat) (k : nat) : Prop :=
    (∀ j, k ≤ j → t ∉ lparts (or_l ρ j) ∧ ∃ o, waits (or_q ρ j) t o) ∧
    (∀ j, k ≤ j → ∃ j' o, j ≤ j' ∧ waits (or_q ρ j') t o ∧ o ∈ dom (or_Ψ ρ j')).

  Definition neglect (ρ : orun) (o : cend) (k : nat) : Prop :=
    ∀ j, k ≤ j → o ∈ dom (or_Ψ ρ j) ∧ ¬ redex_on (or_q ρ j) o ∧ ¬ lacts (or_l ρ j) o.

  Definition rl1 (ρ : orun) : Prop :=
    (∀ t k, ¬ tstarve ρ t k) → ∀ i t, pend (or_q ρ i) t → ∃ j, i ≤ j ∧ t ∈ lparts (or_l ρ j).

  Definition rl2 (ρ : orun) : Prop :=
    ∀ k o S y fm, or_Ψ ρ k !! o = Some ((S, y), fm) → ¬ idle S → neglect ρ o k →
      ∃ t o' k' S' x fm', tstarve ρ t k' ∧ waits (or_q ρ k') t o' ∧ or_Ψ ρ k' !! o' = Some ((S', x), fm') ∧
        (or_W ρ k' ⊢ x ≺ pt_dual y ∨ link_at (or_q ρ k') t).

  (** The policy offers a choice after every τ step and every send of a
      component in P, and every choice it offers keeps P. *)
  Definition ptotal (A : policy) : Prop :=
    ∀ k ρ, (∀ n, Pm κ (Some N) n (or_W ρ k) (or_Ψ ρ k) T (erase (or_q ρ k))) →
      (∀ ev, or_l ρ k = Some ev → itstep (or_q ρ k) ev (or_q ρ (S k)) →
        (or_q ρ (S k)).1 ## chans_of (mproj (or_Ψ ρ k)) →
        ∃ w Ψ', ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) Ψ' ∧ A k ρ w Ψ') ∧
      (∀ i o v, or_l ρ k = Some (EvOffer i (SSend o v)) → istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) →
        ∃ Ψ' X', ooffer_x (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' (or_W ρ k) ∅ X' ∧ A k (osx ρ k X') (or_W ρ k) Ψ').

  Definition pvalid (A : policy) : Prop :=
    ∀ k ρ w Ψ', (∀ n, Pm κ (Some N) n (or_W ρ k) (or_Ψ ρ k) T (erase (or_q ρ k))) → A k ρ w Ψ' →
      ((∃ ev, or_l ρ k = Some ev ∧ itstep (or_q ρ k) ev (or_q ρ (S k)) ∧
          ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) Ψ') ∨
       (∃ i o v, or_l ρ k = Some (EvOffer i (SSend o v)) ∧ istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) ∧
          ooffer (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' w ∅)) →
      wext (or_W ρ k) w ∧ ∀ n, Pm κ (Some N) n w Ψ' T (erase (or_q ρ (S k))).

  (** A prefix of an open run of p over Ψ0 from R following A, up to
      position k. *)
  Definition opre (A : policy) (R : world) (Ψ0 : menv) (p : proc) (ρ : orun) (k : nat) : Prop :=
    erase (or_q ρ 0) = p ∧ or_Ψ ρ 0 = Ψ0 ∧ or_W ρ 0 = R ∧
    ∀ j, j < k → wext (or_W ρ j) (or_W ρ (S j)) ∧ ostep A ρ j.

  (** F2: along a prefix that follows A, every choice of A at a send
      keeps the counters of the quiet ends: at most one unit below for an
      end that leaves, at most equal for an end that joins ([f2]). *)
  Definition pf2 (A : policy) (R : world) (Ψ0 : menv) (p : proc) : Prop :=
    ∀ k ρ w Ψ', opre A R Ψ0 p ρ k → A k ρ w Ψ' → f2 ρ k Ψ'.

  Definition Runs (R : world) (Ψ0 : menv) (p : proc) : Prop :=
    ∃ A, pcausal A ∧ ptotal A ∧ pvalid A ∧ pf2 A R Ψ0 p ∧
      ∀ ρ, orun_of A R Ψ0 p ρ → ofair ρ → rl1 ρ ∧ rl2 ρ.

  (** The lock-free relation. *)
  Definition PLF (R : world) (Ψ : menv) (p : proc) : Prop :=
    (∀ n, Pm κ (Some N) n R Ψ T p) ∧ Runs R Ψ p.
End open.

(** F2 along a run that follows the policy. *)
Lemma orun_f2 κ N A R Ψ0 p ρ : orun_of κ N A R Ψ0 p ρ → pf2 κ N A R Ψ0 p → ∀ k, f2 ρ k (or_Ψ ρ (S k)).
Proof.
  intros (H0 & HΨ & HW & Hw & Hst) Hf k i o v e j f Hl.
  assert (opre κ N A R Ψ0 p ρ k) as Hpre by (split; [done|split; [done|split; [done|intros j' _; split; [apply Hw|apply Hst]]]]).
  destruct (Hst k) as [(ev & w & Hl' & [_ Hτ] & _)|[(i' & σ & q' & K & w & Hl' & _ & _ & _ & _ & HA)|(_ & _ & Hl' & _)]];
    rewrite Hl in Hl'; try discriminate.
  - injection Hl' as <-. done.
  - injection Hl' as <- <-. exact (Hf k ρ w _ Hpre (HA o v eq_refl) i o v e j f Hl).
Qed.

(** ** Adequacy at the empty interface *)

Section adequacy.
  Context (κ : ctable) (N : fuel) (T : ty).

  (** P at the empty interface: a τ step keeps the interface empty, and its
      solo links name held ends. *)
  Lemma ctau_empty_step W q ev q' :
    (∀ n, Pm κ (Some N) n W ∅ T (erase q)) → itstep q ev q' → ctau (Some N) q.1 ev ∅ ∅ ∧
      (erase q').1 ## chans_of (mproj (∅ : menv)).
  Proof.
    intros HP [Hst Hτ].
    assert ((erase q').1 ## chans_of (mproj (∅ : menv))) as Hc.
    { rewrite mproj_empty. unfold chans_of. rewrite dom_empty_L, set_map_empty. apply disjoint_empty_r. }
    split; [|done].
    destruct (Pm_clauses κ (Some N) (onat 1) W ∅ T (erase q) ltac:(exact (onat_lt 0 1 ltac:(lia))) (HP (onat 1)) W (wext_refl _)) as (_ & _ & Ht & _).
    destruct (Ht q ev q' eq_refl Hst Hτ Hc) as (W' & Ψ' & _ & [[Hm1 Hm2] Hh] & _).
    assert (∀ o, ¬ mlinked q.1 ∅ ev o) as Hno by (intros o (? & ? & _ & _ & Ho); by rewrite dom_empty_L in Ho).
    pose proof (Hm2 Hno) as ->. split; [split|]; [|done|done].
    intros o Ho. by destruct (Hno o).
  Qed.
End adequacy.

(** From the empty interface a τ step reaches the empty interface. *)
Lemma ctau_empty_inv N C ev Ψ' : ctau (Some N) C ev ∅ Ψ' → Ψ' = ∅.
Proof.
  intros [[_ Hm2] _]. apply Hm2. intros o (? & ? & _ & _ & Ho). by rewrite dom_empty_L in Ho.
Qed.

(** A closed run with a world trace chosen by the policy. *)
Section closed_run.
  Context (EM : excluded_middle) (FC : functional_choice).
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (A : policy).
  Context (r : nat → config) (l : nat → option event).

  (** The choice of the policy, where its premises hold. *)
  Local Definition prem (k : nat) (ρ : orun) : Prop :=
    ∃ ev, (∀ n, Pm κ (Some N) n (or_W ρ k) (or_Ψ ρ k) T (erase (or_q ρ k))) ∧
      or_l ρ k = Some ev ∧ itstep (or_q ρ k) ev (or_q ρ (S k)) ∧
      (or_q ρ (S k)).1 ## chans_of (mproj (or_Ψ ρ k)).

  Local Lemma choice_ex (Htot : ptotal κ N T A) :
    ∃ f : nat * orun → world * menv, ∀ kr, prem kr.1 kr.2 →
      ∃ ev, or_l kr.2 kr.1 = Some ev ∧ ctau (Some N) (or_q kr.2 kr.1).1 ev (or_Ψ kr.2 kr.1) (f kr).2 ∧
        A kr.1 kr.2 (f kr).1 (f kr).2.
  Proof.
    apply (FC (nat * orun)%type (world * menv)%type (λ kr wΨ, prem kr.1 kr.2 →
      ∃ ev, or_l kr.2 kr.1 = Some ev ∧ ctau (Some N) (or_q kr.2 kr.1).1 ev (or_Ψ kr.2 kr.1) wΨ.2 ∧
        A kr.1 kr.2 wΨ.1 wΨ.2)).
    intros [k ρ]. destruct (EM (prem k ρ)) as [(ev & H1 & H2 & H3 & H5)|Hn].
    - destruct (proj1 (Htot k ρ H1) ev H2 H3 H5) as (w & Ψ' & Hc & Hw). exists (w, Ψ'). intros _. by exists ev.
    - exists (R, ∅). intros H. by destruct Hn.
  Qed.

  Context (f : nat * orun → world * menv).

  (** The world prefix, built position by position. *)
  Local Fixpoint wl (k : nat) : list world :=
    match k with
    | 0 => [R]
    | S k' => wl k' ++ [match l k' with
                        | Some _ => (f (k', ORun r l (λ _, ∅) (λ j, nth j (wl k') R) (λ _, ∅))).1
                        | None => nth k' (wl k') R
                        end]
    end.

  Local Lemma wl_length k : length (wl k) = S k.
  Proof. induction k as [|k IH]; simpl; [done|]. rewrite length_app, IH. simpl. lia. Qed.

  Local Lemma wl_prefix k j : j ≤ k → nth j (wl (S k)) R = nth j (wl k) R.
  Proof. intros Hj. simpl. rewrite app_nth1; [done|]. rewrite wl_length. lia. Qed.

  Local Definition wt (j : nat) : world := nth j (wl j) R.

  Local Lemma wt_stable k j : j ≤ k → nth j (wl k) R = wt j.
  Proof.
    intros Hj. induction k as [|k IH].
    - by assert (j = 0) as -> by lia.
    - destruct (decide (j = S k)) as [->|Hne]; [done|]. rewrite wl_prefix by lia. apply IH. lia.
  Qed.

  Local Lemma wt_S k : wt (S k) = match l k with
                                   | Some _ => (f (k, ORun r l (λ _, ∅) (λ j, nth j (wl k) R) (λ _, ∅))).1
                                   | None => wt k
                                   end.
  Proof.
    unfold wt. simpl. rewrite app_nth2; rewrite wl_length; [|lia]. rewrite Nat.sub_diag. simpl.
    destruct (l k); [done|]. by rewrite wt_stable.
  Qed.

  Local Definition ρc : orun := ORun r l (λ _, ∅) wt (λ _, ∅).

  Local Lemma agree_k k : oagree (ORun r l (λ _, ∅) (λ j, nth j (wl k) R) (λ _, ∅)) ρc k.
  Proof. split_and!; try done. intros j Hj. simpl. by apply wt_stable. Qed.
End closed_run.

Section plf_adequacy.
  Context (EM : excluded_middle) (FC : functional_choice).

  (** At the empty interface the lock-free relation gives lock freedom. *)
  Theorem plf_adequacy κ N T R p : PLF κ N T R ∅ p → lock_free p.
  Proof.
    intros [HP (A & Hca & Htot & Hval & _ & HR)] r l Hr0 Hmax Hfair.
    destruct (choice_ex EM FC κ N T R A Htot) as [f Hf].
    set (ρ := ρc R r l f).
    (* P along the run, and each position a step following A *)
    assert (∀ k, (∀ n, Pm κ (Some N) n (or_W ρ k) ∅ T (erase (r k))) ∧ ostep κ N A ρ k ∧
                 wext (or_W ρ k) (or_W ρ (S k))) as Hrun.
    { assert (∀ k, ∀ n, Pm κ (Some N) n (or_W ρ k) ∅ T (erase (r k))) as HPk.
      { induction k as [|k IH].
        - simpl. unfold wt. simpl. by rewrite <-Hr0 in HP.
        - destruct (Hmax k) as [(ev & Hl & Hst)|(Hstk & Hr & Hl)].
          + destruct (ctau_empty_step κ N T _ _ _ _ IH Hst) as [Hct Hc].
            assert (A k ρ (or_W ρ (S k)) ∅) as HA.
            { simpl. rewrite (wt_S R r l f k), Hl.
              destruct (Hf (k, ORun r l (λ _, ∅) (λ j, nth j (wl R r l f k) R) (λ _, ∅))) as (ev' & Hl' & Hct' & HA').
              { exists ev. simpl. rewrite wt_stable by lia.
                split; [exact IH|]; split; [exact Hl|]; split; [exact Hst|exact Hc]. }
              simpl in Hct'. rewrite (ctau_empty_inv _ _ _ _ Hct') in HA'.
              eapply Hca; [apply agree_k|exact HA']. }
            by destruct (Hval k ρ _ _ IH HA ltac:(left; exists ev; split_and!; done)) as [_ HP'].
          + simpl. rewrite (wt_S R r l f k), Hl, Hr. exact IH. }
      intros k. split; [done|]. destruct (Hmax k) as [(ev & Hl & Hst)|(Hstk & Hr & Hl)].
      - destruct (ctau_empty_step κ N T _ _ _ _ (HPk k) Hst) as [Hct Hc].
        assert (A k ρ (or_W ρ (S k)) ∅) as HA.
        { simpl. rewrite (wt_S R r l f k), Hl.
          destruct (Hf (k, ORun r l (λ _, ∅) (λ j, nth j (wl R r l f k) R) (λ _, ∅))) as (ev' & Hl' & Hct' & HA').
          { exists ev. simpl. rewrite wt_stable by lia.
            split; [exact (HPk k)|]; split; [exact Hl|]; split; [exact Hst|exact Hc]. }
          simpl in Hct'. rewrite (ctau_empty_inv _ _ _ _ Hct') in HA'.
          eapply Hca; [apply agree_k|exact HA']. }
        split; [left; exists ev, (or_W ρ (S k)); split_and!; [done|done|done|done|apply wext_refl]|].
        by destruct (Hval k ρ _ _ (HPk k) HA ltac:(left; exists ev; split_and!; done)) as [HW _].
      - split; [right; right; split_and!; simpl; [done|done|done|done|rewrite (wt_S R r l f k), Hl; apply wext_refl]|].
        simpl. rewrite (wt_S R r l f k), Hl. apply wext_refl. }
    assert (orun_of κ N A R ∅ p ρ) as Hρ.
    { split_and!; [done|done|done|intros k; apply Hrun|intros k; apply Hrun]. }
    destruct (HR ρ Hρ Hfair) as [HL1 _].
    intros i t Hp. apply (HL1 ltac:(intros t' k [_ Hs]; destruct (Hs k (le_n k)) as (j' & o & _ & _ & Ho); simpl in Ho; set_solver) i t Hp).
  Qed.
End plf_adequacy.
