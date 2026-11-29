(** * Facts of open runs for the run clauses (P_LF v2, stage 3, item 4)

    An open run that follows any policy moves, at every position, by one
    istep of its configuration whose thread map is the next one (a τ step,
    or an offer whose configuration gains the restricted channels of a
    receive), or stutters. The threads that take no part keep their terms
    up to the renaming of a link, a pending thread stays pending, an
    administrative redex stays. *)

From stdpp Require Import relations.
From GV Require Export soup.OpenTerm.
From GV Require lockfree.FairRun.

Section ofacts.
  Context (N : nat) (A0 : policy) (R : world) (Ψ0 : menv) (p : proc) (ρ : orun).
  Context (Hρ : orun_of live (Some N) A0 R Ψ0 p ρ).

  Local Abbreviation r := (or_q ρ).
  Local Abbreviation l := (or_l ρ).

  Lemma ostep_at k : ostep live (Some N) A0 ρ k.
  Proof. apply Hρ. Qed.

  (** One position: an istep with the next thread map, or a stutter. *)
  Lemma orun_step k :
    (∃ ev q', l k = Some ev ∧ istep (r k) ev q' ∧ (r (S k)).2 = q'.2) ∨ (l k = None ∧ r (S k) = r k).
  Proof.
    destruct (ostep_at k) as [(ev & wW & Hl & [Hs _] & _)|[(i & σ & q' & K & wW & Hl & Hs & Hq & _)|(_ & Hq & Hl & _)]].
    - left. by exists ev, (r (S k)).
    - left. exists (EvOffer i σ), q'. split_and!; [done|done|]. by rewrite Hq.
    - by right.
  Qed.

  Lemma orun_other k t e :
    t ∉ lparts (l k) → (r k).2 !! t = Some e → ∃ g, (r (S k)).2 !! t = Some (emap g e).
  Proof.
    intros Ht He. destruct (orun_step k) as [(ev & q' & Hl & Hs & Hq)|(_ & ->)].
    - rewrite Hl in Ht. rewrite Hq. exact (istep_other _ _ _ t e Hs Ht He).
    - exists id. by rewrite emap_id.
  Qed.

  Lemma orun_pend k t : t ∉ lparts (l k) → pend (r k) t → pend (r (S k)) t.
  Proof.
    intros Ht (e & a & He & Ha & Hs). destruct (orun_other k t e Ht He) as [g Hg].
    exists (emap g e), (amap g a). rewrite act_emap, Ha. split_and!; [done|done|]. by apply amap_sess.
  Qed.

  Lemma orun_admin k t : t ∉ lparts (l k) → admin_at (r k) t → admin_at (r (S k)) t.
  Proof.
    intros Ht (e & a & He & Ha & Hs). destruct (orun_other k t e Ht He) as [g Hg].
    exists (emap g e), (amap g a). rewrite act_emap, Ha. split_and!; [done|done|]. by apply amap_admin.
  Qed.

  (** A thread that takes part in an offer is its only actor. *)
  Lemma orun_offer_parts k i σ : l k = Some (EvOffer i σ) → lparts (l k) = {[i]}.
  Proof. intros Hl. by rewrite Hl. Qed.

  (** A pending thread that takes part in no event from k on keeps its
      redex, up to renaming, and stays pending. *)
  Lemma orun_pend_from k t : pend (r k) t → (∀ j, k ≤ j → t ∉ lparts (l j)) → ∀ j, k ≤ j → pend (r j) t.
  Proof.
    intros Hp Hn j Hj. induction Hj as [|j Hj IH]; [done|]. apply orun_pend; [apply Hn; lia|done].
  Qed.

End ofacts.

(** Under the hypothesis of (L1), a thread that never takes part again
    waits on internal ends only, from some position on (Fix T). *)
Lemma no_tstarve_internal (EM : FairRun.excluded_middle) (ρ : orun) t k :
  (∀ k', ¬ tstarve ρ t k') → (∀ j, k ≤ j → t ∉ lparts (or_l ρ j) ∧ ∃ o, waits (or_q ρ j) t o) →
  ∃ j1, k ≤ j1 ∧ ∀ j, j1 ≤ j → ∀ o, waits (or_q ρ j) t o → o ∉ dom (or_Ψ ρ j).
Proof.
  intros Hns Hw.
  destruct (EM (∃ j1, k ≤ j1 ∧ ∀ j, j1 ≤ j → ∀ o, waits (or_q ρ j) t o → o ∉ dom (or_Ψ ρ j))) as [H|Hn]; [done|].
  exfalso. apply (Hns k). split; [done|]. intros j Hj.
  destruct (EM (∃ j' o, j ≤ j' ∧ waits (or_q ρ j') t o ∧ o ∈ dom (or_Ψ ρ j'))) as [H|Hn']; [done|].
  exfalso. apply Hn. exists j. split; [done|]. intros j' Hj' o Hwo Ho. apply Hn'. by exists j', o.
Qed.
