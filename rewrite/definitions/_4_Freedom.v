From GV.definitions Require Export _3_Reduction.

(* ===== Internal steps ===== *)

(* P → P' *)
Definition step (P P' : proc) : Prop := ∃ I, proc_step P PTau I P'.

(* P →ᵢ P', an internal step in which thread i takes part *)
Definition step_by (i : thread) (P P' : proc) : Prop := ∃ I, i ∈ I ∧ proc_step P PTau I P'.

(* thread i is pending in P when its next step has a session label *)
Definition pending (P : proc) (i : thread) : Prop :=
  ∃ e σ e', P.2 !! i = Some e ∧ tstep e (LSess σ) e'.

(* ===== Deadlock freedom ===== *)

(* P = (∅, {0 ↦ v, i ↦ () for i ≠ 0}) *)
Definition terminated (P : proc) : Prop :=
  P.1 = ∅ ∧ (∃ v : val, P.2 !! 0 = Some (of_val v)) ∧
  ∀ i e, i ≠ 0 → P.2 !! i = Some e → e = Unit.

(* every reachable process is terminated or steps *)
Definition deadlock_free (P : proc) : Prop :=
  ∀ P', rtc step P P' → terminated P' ∨ ∃ P'', step P' P''.

(* ===== Runs ===== *)

(* a run: a process at every position, and the threads of the step taken there, if any *)
Record run := {
  at_pos : nat → proc;
  parts : nat → option (gset thread);
}.

(* r starts at P, and each position steps by its threads or stays *)
Definition run_of (P : proc) (r : run) : Prop :=
  at_pos r 0 = P ∧
  ∀ n, match parts r n with
       | Some ts => proc_step (at_pos r n) PTau ts (at_pos r (S n))
       | None => at_pos r (S n) = at_pos r n
       end.

(* r stops only where no internal step is possible *)
Definition maximal (r : run) : Prop :=
  ∀ n, parts r n = None → ¬ ∃ P', step (at_pos r n) P'.

(* every thread takes part again and again, or again and again cannot *)
Definition weakly_fair (r : run) : Prop :=
  ∀ i n, ∃ n', n ≤ n' ∧
    ((∃ I, parts r n' = Some I ∧ i ∈ I) ∨ ¬ ∃ P', step_by i (at_pos r n') P').

(* ===== Lock freedom ===== *)

(* in every maximal weakly fair run, every pending thread eventually takes part *)
Definition lock_free (P : proc) : Prop :=
  ∀ r, run_of P r → maximal r → weakly_fair r →
  ∀ n i, pending (at_pos r n) i → ∃ n' I, n ≤ n' ∧ parts r n' = Some I ∧ i ∈ I.

(* from every reachable process, every pending thread can take part after some steps *)
Definition lock_free_reachable (P : proc) : Prop :=
  ∀ P', rtc step P P' → ∀ i, pending P' i →
  ∃ P1 P2, rtc step P' P1 ∧ step_by i P1 P2.
