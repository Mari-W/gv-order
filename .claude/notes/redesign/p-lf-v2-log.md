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


## Stage 2, the port of compat/ (in progress)

Design fixes found while porting (each with its counterexample).

- (D3) Q-Link-Mixed adopts the protocol of c‾. The note kept the entry's
  protocol S of o. Counterexample: in P-Connect, p1 links its cut end c
  with its interface end o; p2 then holds o under the protocol S_c‾ of c‾,
  equal to S only after erasure. If p2 later sends o at a payload type
  whose session type is above S_c‾ but not above S, the composite's
  Q-Send at the old entry fails while p2's holds. V at mode Some N reads
  annotations, so P at mode Some N is not invariant under ≈ (no Pm_conv).
  Fix: the new entry's protocol S' satisfies S ⊑ S' (`mixfit`), the
  composite takes p2's entry exactly. At mode None nothing changes
  (`ctau None` is mproj equality).
- (D4) Views keep counter ≤ tickets (`mwf`). Q-Send hands over `mwf`
  environments (Ψout, Ψe), Q-Recv reads only `mwf` arrivals. Needed by
  Q-Link-Mixed's arithmetic (m' < f ≤ m) in P-Connect and in fusion.
  P-Term meets it (real counters stay below tickets, `sp_cap`).
- (D5) The two views of a cut channel (and of a fused pair, and of a
  restricted end handed over with the dual end that joins the interface)
  make a pair (`mpair`): tickets within N and protocols dual up to ⊑ with
  annotations (as the soup's `sp_pdual`). Without the ⊑ duality a message
  across the cut cannot move the payload from the sender's type to the
  receiver's at mode Some N (credits). Q-Recv reads arrivals that pair
  with the receiver's dual ends (`mrecv_ok`).
- (D6) Q-Link (offer) at mode Some N asks `plink` (annotated duality of
  the linked protocols), as O-Link does. Needed to keep (D5) through a
  link of a cut end with an interface end.
- (D7) `mheld`: at mode Some N a solo link of a restricted end names a
  held end. Counterexample: p1's thread links its restricted c with an
  end o held by p2; the composite sees a mixed link of its interface end
  o and must lower o's tickets below o's counter, which nothing provides
  (o's counter may be 0). P-Term meets `mheld` (O-Link reads both ends in
  the thread's environment).
- (D8) `Pm_crel`: transport of P is along ≈ at mode None and along views
  (`mle`) at mode Some N; the composite keeps its interface after a cross
  message while the moved end sits in the receiver at a lower view.

Files so far: relation/MTeq.v (new, moved from MSub.v and soup/Sessions.v:
Em_ty_mono, Vm_teq, Vm_crT, Vm_payload_crT, pdual_*), compat/Conv.v
(`cmrel`, `Pm_crel`), compat/Connect.v (`Pshape`, `VNm`, readiness lemmas
over Pshape), compat/Fusion.v (generic, `Pm_gfuse`, `mfz`, ported by a
fork, 3026 → 4257 lines), compat/ConnectCtx.v (`mconn`, `mcut`, `MConnL`,
generic `cctx`, `side_ctau`, menv split helpers), compat/ConnectSteps.v
(generic), compat/ConnectMsgM.v (new, the counter half of a cross message).
