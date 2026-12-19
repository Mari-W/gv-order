(** * The soup and the lock-free judgment (stage S8, proposal §2.12)

      a ∈ S^{W} _ n⟦Σ ⊢ T⟧        [Soup W n Σ T a]
      Σ ⊪_W p : T                  [lf_sem W Σ p T]

    A soup state a fixes the configuration q (threads with identifiers)
    and the ownership K. K maps every held end to its holder, its point,
    its counter and its tickets with their bound ([hold]). The lock-free judgment chooses
    a state at each index α. One state for every index follows by the
    existential property of the step index (soup/SoupRun.v,
    relation/ExProp.v). N is the lock-free mode of the one relation,
    [Some (Some tt)], and no condition of the soup reads its value.

    At each index n the soup chooses an environment A (an end to its
    protocol S@x, with annotations) and a result type per thread. Every
    thread t is in the one relation at mode [Some N] at its environment
    [kenv A K t], the protocols and points of A next to the counters and
    tickets of K. The points of A are those of K, the two ends of an
    internal channel are both held, at dual points, at dual session types
    up to annotations, and at dual protocols up to ⊑. An end of the
    interface Σ is held at its entry of Σ. Every counter is finite and at
    most the tickets of its end, which are finite, and the tickets of the
    two ends of an internal channel meet the bounds of both ([tpair]).
    The soup reads no term but through the one relation. A creation picks the session type of a new channel
    by the one existential of O-New, so the soup has one environment.

    Along a run the state follows the events by one index-free update
    ([lf_next]): a new end starts at the point the creation chose, in the
    world it grew to, with the tickets m1 and m2 it chose, each end with counter equal to its tickets. An action moves the end to x⁺ (or to the point of its
    branch) and sets its counter back to its tickets, every other end of
    an actor ticks, the ends of a sent or spawned value move to the
    receiver or the child with their counters minus one, a close removes
    both ends, and a link removes its two ends and renames the dual end of
    the removed channel ([csub]). No counter changes at a link.

    The lock-free judgment is the soup alone (Q12, decided 2026-11-18).
    [soup_no_tau_divergence] (soup/SoupTau.v) gives what the live process
    conjunct of the proposal was kept for. *)

From stdpp Require Import relations.
From GV Require Export soup.State soup.Idle relation.Adequacy relation.MRedex lockfree.ThreadProgress.


(** ** The soup at one index

    The clauses are the generic record [soup_gen] of soup/State.v at the
    one relation at the lock-free mode, frame ∞ and future ∅, with the
    interface annotations η. [soup_inv] fixes η to the annotations
    [khalf None], which a run of a closed process never reads
    ([soup_gen_ann]). *)

Definition soup_invk (η : iann) (n : Ix) (W : world) (Σ : senv) (T : ty) (a : lfstate)
    (A : senv) (U : nat → ty) : Prop :=
  soup_gen False η (λ Ψ U e, Em live (Some (Some tt)) n W Ψ U ∅ None e) Σ T a A U.

(** The soup of a run may hold released ends ([krel]): a discard
    releases the channel of its end, and the dual end stays with its
    holder at an idle protocol. A component of P-Connect holds none. *)
Definition soup_inv (n : Ix) (W : world) (Σ : senv) (T : ty) (a : lfstate)
    (A : senv) (U : nat → ty) : Prop :=
  soup_gen True (khalf None) (λ Ψ U e, Em live (Some (Some tt)) n W Ψ U ∅ None e) Σ T a A U.

(** The soup reads its threads at the world of the state, which extends
    the world W of the judgment. *)
Definition Soup (W : world) (n : Ix) (Σ : senv) (T : ty) (a : lfstate) : Prop :=
  wext W (s_W a) ∧ ∃ A U, soup_inv n (s_W a) Σ T a A U.

Notation "a ∈ S^{ W } '_' n ⟦ Σ ⊢ T ⟧" := (Soup W n Σ T a)
  (at level 70, W at level 0, n at level 0, Σ at level 60,
   format "a  ∈  S^{ W }  '_'  n ⟦ Σ  ⊢  T ⟧").

(** The soup at one index is monotone in the world it reads its threads at. *)
Lemma soup_inv_mono n V V' Σ T a A U :
  wext V V' → soup_inv n V Σ T a A U → soup_inv n V' Σ T a A U.
Proof.
  intros HV Hs. constructor; try apply Hs.
  intros t e He. eapply Em_mono; [exact HV|]. by apply (sp_rel _ _ _ _ _ _ _ _ Hs).
Qed.

Lemma soup_invk_mono η n V V' Σ T a A U :
  wext V V' → soup_invk η n V Σ T a A U → soup_invk η n V' Σ T a A U.
Proof.
  intros HV Hs. constructor; try apply Hs.
  intros t e He. eapply Em_mono; [exact HV|]. by apply (sp_rel _ _ _ _ _ _ _ _ Hs).
Qed.

(** The states of a component over an interface with annotations η. *)
Definition SoupK (η : iann) (W : world) (n : Ix) (Σ : senv) (T : ty) (a : lfstate) : Prop :=
  wext W (s_W a) ∧ ∃ A U, soup_invk η n (s_W a) Σ T a A U.

(** ** The lock-free judgment *)

(** A state of the judgment starts at any ranked world that extends W
    ([Soup]). Two components of P-Connect are read at every ranked world
    that models their static worlds (soup/LFCompose.v, [lf_sems]). *)
Definition lf_sem (W : world) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∀ n, ∃ a, erase (s_q a) = p ∧ a ∈ S^{W} _ n⟦Σ ⊢ T⟧.

Notation "Σ ⊪_ W p : T" := (lf_sem W Σ p T)
  (at level 74, W at level 0, p at level 60, T at level 60,
   format "Σ  ⊪_ W  p  :  T").

(** The judgment of a component over an interface with annotations η. *)
Definition lf_semk (η : iann) (W : world) (Σ : senv) (p : proc) (T : ty) : Prop :=
  ∀ n, ∃ a, erase (s_q a) = p ∧ SoupK η W n Σ T a.

(** A closed component does not read its annotations. *)
Lemma lf_semk_closed η W p T : lf_semk η W ∅ p T → ∅ ⊪_W p : T.
Proof.
  intros H n. destruct (H n) as (a & Ha & HW & A & U & Hs). exists a. split; [done|].
  split; [done|]. exists A, U. apply (soup_gen_rl False); [done|]. exact (soup_gen_ann _ _ _ _ _ _ _ _ Hs).
Qed.

(** ** The index-free update *)

(** The tickets of an end, with their bound. *)
Definition kcap (K : own) (o : cend) : tix := default (Some 0, Some 0) (h_cap <$> K !! o).

(** The two ends of a new channel c of thread i at x and x‾, with m1 and
    m2 tickets, each at a counter equal to its tickets. *)
Definition knew (m1 m2 : tix) (i : nat) (c : chan) (x : point) (K : own) : own :=
  <[EPos c := Hold i x m1.1 m1]> (<[ENeg c := Hold i x‾ m2.1 m2]> K).

(** Change every entry by f. *)
Definition kmod (f : cend → hold → hold) (K : own) : own := map_imap (λ o h, Some (f o h)) K.

Definition htick (h : hold) : hold := Hold h.(h_th) h.(h_pt) (ftick h.(h_ctr)) h.(h_cap).

(** Every entry of the actors i and j outside the moved ends M ticks. *)
Definition ktick (i j : nat) (M : gset cend) (K : own) : own :=
  kmod (λ o h, if decide ((h.(h_th) = i ∨ h.(h_th) = j) ∧ o ∉ M) then htick h else h) K.

(** The ends M move to thread j with one unit less. *)
Definition khand (M : gset cend) (j : nat) (K : own) : own :=
  kmod (λ o h, if decide (o ∈ M) then Hold j h.(h_pt) (ftick h.(h_ctr)) h.(h_cap) else h) K.

(** The ends M move to thread j at their counters: a spawn is no action. *)
Definition kspawn (M : gset cend) (j : nat) (K : own) : own :=
  kmod (λ o h, if decide (o ∈ M) then Hold j h.(h_pt) h.(h_ctr) h.(h_cap) else h) K.

(** An action of thread i on o moves o to y and sets its counter back to
    its tickets. *)
Definition kact (o : cend) (i : nat) (y : point) (K : own) : own :=
  <[o := Hold i y (kcap K o).1 (kcap K o)]> K.

Definition kpt (K : own) (o : cend) : point := default (pvar 0) (h_pt <$> K !! o).

(** The ends of M that thread t holds. *)
Definition kmine (K : own) (t : nat) (M : gset cend) : gset cend :=
  filter (λ m, h_th <$> K !! m = Some t) M.

Arguments kmine : simpl never.

Lemma elem_of_kmine K t M m : m ∈ kmine K t M ↔ m ∈ M ∧ ∃ h, K !! m = Some h ∧ h.(h_th) = t.
Proof.
  unfold kmine. rewrite elem_of_filter. split.
  - intros [H Hm]. split; [done|]. destruct (K !! m) as [h|]; [|done]. simpl in H. injection H as <-. by exists h.
  - intros [Hm (h & Hh & <-)]. split; [by rewrite Hh|done].
Qed.

Lemma kmine_all K t M : (∀ m, m ∈ M → ∃ h, K !! m = Some h ∧ h.(h_th) = t) → kmine K t M = M.
Proof. intros H. apply set_eq. intros m. rewrite elem_of_kmine. naive_solver. Qed.

Lemma kmine_sync K t o M : (∀ m, m ∈ M → ∃ h, K !! m = Some h ∧ h.(h_th) = t ∧ m ≠ o) →
  kmine K t M ∖ {[o]} = M.
Proof.
  intros H. rewrite kmine_all by (intros m Hm; destruct (H m Hm) as (h & ? & ? & _); eauto).
  apply set_eq. intros m. rewrite elem_of_difference, elem_of_singleton.
  split; [tauto|]. intros Hm. split; [done|]. by destruct (H m Hm) as (_ & _ & _ & ?).
Qed.

(** [kmapr], the renaming of the keys, is defined in relation/Relation.v. *)

(** A synchronization of thread i on o with thread j on o‾: the actors
    tick their other ends, the ends M of the moved value go to j, and the two
    ends move to y and y′ and go back to their tickets. *)
Definition ksync (i j : nat) (o : cend) (y y' : point) (M : gset cend) (K : own) : own :=
  kact o i y (kact (edual o) j y' (khand M j (ktick i j M K))).

(** The ends of channel c renamed to channel d. Entries at other ends
    win, so an end outside c keeps its entry for any d. *)
Definition cmv (c d : chan) : cend → cend := cmap (λ x, if decide (x = c) then d else x).

Definition kmove {Y : Type} (c d : chan) (m : gmap cend Y) : gmap cend Y :=
  delete (EPos c) (delete (ENeg c) m) ∪ kmapr (cmv c d) (filter (λ kv : cend * Y, ech kv.1 = c) m).

(** An end outside c keeps its entry. *)
Lemma kmove_keep {Y : Type} c d (m : gmap cend Y) o v : ech o ≠ c → m !! o = Some v → kmove c d m !! o = Some v.
Proof.
  intros Hc Ho. unfold kmove. apply lookup_union_Some_raw. left. rewrite !lookup_delete_Some.
  split_and!; [intros <-; by apply Hc|intros <-; by apply Hc|done].
Qed.

(** Without ends of c, nothing is renamed. *)
Lemma kmove_id {Y : Type} c d (m : gmap cend Y) : EPos c ∉ dom m → ENeg c ∉ dom m → kmove c d m = m.
Proof.
  intros Hp Hn. unfold kmove.
  assert (filter (λ kv : cend * Y, ech kv.1 = c) m = ∅) as ->.
  { apply map_empty_filter. intros o v Ho Hc. simpl in Hc.
    destruct o; simpl in Hc; subst; [apply Hp|apply Hn]; by eapply elem_of_dom_2. }
  assert (kmapr (cmv c d) (∅ : gmap cend Y) = ∅) as -> by (unfold kmapr; by rewrite map_to_list_empty).
  rewrite map_union_empty. rewrite (delete_id m (ENeg c)) by (by apply not_elem_of_dom).
  by rewrite delete_id by (by apply not_elem_of_dom).
Qed.

(** The ownership after an event. The actors of a message, a close and
    a choice tick their other ends first, then the acted ends refill and
    the moved ends of the choice that the actor holds move. A creation
    first renames the released ends of its channel ([kmove]), a discard
    removes its end. *)
Definition own_next (tc : tchoice) (ev : event) (K : own) : own :=
  match ev with
  | EvSolo i α k =>
      let kn := match α with
                | LNew c => knew (tc_m1 tc) (tc_m2 tc) i c (tc_pt tc) (kmove c (tc_d tc) K)
                | LForce => ktick i i ∅ K
                | LDiscard o => delete o K
                | _ => K
                end in
      match k with
      | PickLink o1 o2 => kmapr (csub o1 o2) (delete o1 (delete o2 K))
      | PickChild j => match α with LSpawn v => kspawn (kmine K i (tc_M tc)) j K | _ => kn end
      | PickNone => kn
      end
  | EvSync i j (SSend o v) =>
      ksync i j o (pt_shift 1 (kpt K o)) (pt_shift 1 (kpt K (edual o))) (kmine K i (tc_M tc) ∖ {[o]}) K
  | EvSync i j (SClose o) => ktick i j ∅ (delete o (delete o‾ K))
  | EvSync i j (SSel o b) => ksync i j o (sel_pt (kpt K o) b) (bra_pt (kpt K (edual o)) b) ∅ K
  | _ => K
  end.

(** The world after an event: a creation takes the world it chose. *)
Definition world_next (tc : tchoice) (ev : event) (W : world) : world :=
  match ev with EvSolo _ (LNew _) _ => tc_W tc | _ => W end.

(** The update takes the choice tc of a creation. Every other event
    ignores tc. *)
Definition lf_next (tc : tchoice) (a : lfstate) (ev : event) (q' : config) : lfstate :=
  LFState q' (own_next tc ev (s_K a)) (world_next tc ev (s_W a)).

(** Along a run, a stutter keeps the state. *)
Definition lf_upd (tc : tchoice) (a : lfstate) (l : option event) (q' : config) : lfstate :=
  match l with Some ev => lf_next tc a ev q' | None => LFState q' (s_K a) (s_W a) end.

Fixpoint lf_run_state (tcs : nat → tchoice) (a0 : lfstate) (r : nat → config)
    (l : nat → option event) (k : nat) : lfstate :=
  match k with
  | 0 => a0
  | S k' => lf_upd (tcs k') (lf_run_state tcs a0 r l k') (l k') (r k)
  end.
