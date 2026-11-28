# P_LF v2, progress log (branch p-lf-v2)

Design: p-lf-design-v2.md. Baseline main d2c43ea2, full build green,
CheckAll prints 308 `Print Assumptions`, every one closed (EM and FC
appear as hypotheses of the LF theorems only).

## Stage 1, the relation (done)

Files.

- relation/Relation.v (+~520 lines). `MAP cm W Ψ T p` in `marg`, P reads
  V at its own mode. New definitions `mprel`, `mat_cost_P`, `mhop`, `mext`,
  `mixfit`, `mlinked`, `mtau_env`, `mrecv_env`, the clauses `mq_tau`,
  `mq_send`, `mq_recv`, `mq_close`, `mq_select`, `mq_branch`, `mq_link`,
  `MPsteps`, `MPclauses`, `MPbody`, `MPind`, `MPtop`, maps and
  monotonicity, `Pm κ cm n`, `Pm_unfold`, `Pm_iff`, `Pm_ind`, `Pm_clauses`,
  `Pm_0`. Section none: `MPsteps_none_iff`, `MPbody_none_iff`,
  `MPind_none`, `Pm_none` (mnone_indep on MAP), `Pm_none_rel`.
  `Prel κ n W Σ T p := Pm κ None n W (mlift Σ) T p`. `Prel_iff`, `Prel_ind`,
  `Prel_clauses`, `Prel_0` are theorems with their old statements.
  `Prel_unfold` (unused outside Relation.v) is gone.
- relation/MPClosure.v (new, ~400 lines). `Pm_mono`, `Pm_down`,
  `mat_cost_P_down`, `Vm_tfree_nil`, `mat_cost_V_exact`, views `mle`
  with its algebra, and `Pm_cle` (P at a tfree type is closed upward in
  the views, every mode).

Decisions.

- (D1) The hop condition of Q-Send is E's own: `mhop Ψv Ψout` says every
  non-idle moved interface end has a unit to spare in its view and
  `Ψout` sits at most `ftick` below the view at no more tickets. The note
  wrote "strictly below the view" for every moved end. Counterexample to
  the note's form: an idle end (Skip) at view counter 0 handed over by a
  typed thread; E's `mo_send` sends it at `mtick` = 0 (fspare exempts
  idle ends), so P-Term would fail. For non-idle ends the two forms
  agree (counter ≥ 1, so ftick is strict).
- (D2) `Pm_cle` is needed (not optional): after a cross-cut message the
  composite keeps its interface while the moved end sits in the receiver
  at the lower view `Ψout`.
