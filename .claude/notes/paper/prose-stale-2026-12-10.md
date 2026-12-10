# Stale prose after the merge chain (2026-12-10)

The displays in paper/ now follow map.json and the Rocq of merge-main
(readiness without RT-Value and RP-Done, V without exactness, Q-Send at
C ∖ chan[dom Θ_e], P-Act-Close without ech o ∈ C, E-Pack without its lower
bound at the witnesses, internal and offered sends with a chosen moved set).
The prose sentences below still describe the old rules. Lines are those of
the commit that adds this note.

- 4-relation.tex:30, "A closure or a box owns exactly the ends in its body,
  and $\fends(\tm)$ is the set of ends in $\tm$." V-Arrow and V-Box no longer
  ask dom Θ = fends(e) or fends(e) = ∅ (`Varr`, `MVbody`). A closure is related
  at any environment the caller chooses. A box still has Θ = ∅. No display of
  the relation reads $\fends$ any more.
- 4-relation.tex:36, `% PAR:` line "exact ownership, a value owns exactly the
  ends Theta". The plan line names the removed exactness. Only V-Sess still
  fixes its environment to {o}.
- 4-relation.tex:81, "and RP-Done lets a terminated process keep interface
  ends at $\Skip$." RP-Done is gone. P asks readiness only of a reducible
  process (`ready_p`, `¬ pirred p → ready` in Relation.v).
- 4-relation.tex:110, "A send gives away the ends $\cTheta_e$ of restricted
  channels in its payload." Θ_e is chosen with chan[dom Θ_e] ⊆ C and is not
  tied to the ends of the payload. The definition also does not say that
  Q-Send continues at (C ∖ chan[dom Θ_e], E') (`q_send`, `sscope`).
- 4-relation.tex:327, `% PAR:` line "received closures own their ends,
  exactness". The forwarder now rests on `dead_branch_value`, a closure that
  mentions an end it does not own and is a value at the empty environment.
- 4-relation.tex:345, "a stable process is ready only by RP-Link or RP-Done
  of \cref{def:readiness}, so it is at a link or terminated." RP-Done is gone.
  At Σ = ∅ a stable reducible process is at a link (RP-Link). A terminated
  process is irreducible, and P reads it by its stop clause.
