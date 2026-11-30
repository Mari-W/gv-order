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

## Stage 2 done (2026-11-28 evening)

Full build green, 337 `Closed under the global context` (all of CheckAll),
no Admitted, Axiom or Parameter. Diff against main in theories/: 20 files,
+6665 −1686.

Ported (generic in cm over `menv`, DF theorems as corollaries at None with
their statements): Connect.v, Fusion.v (`Pm_gfuse`; Prel_gfuse,
Prel_fuse, Prel_rename corollaries), ConnectCtx.v, ConnectSteps.v,
ConnectMsgM.v (new), ConnectCross.v, ConnectLink.v, ConnectTau.v,
ConnectExt.v, ConnectExtMsg.v, ConnectP.v (`sem_pm_connect`,
`mconn_all`; `sem_p_connect`, `conn_all` corollaries), RenameInd.v
(`Em_ind_ren` at every mode), PTerm.v (`sem_pm_term` with `msth`;
`sem_p_term` corollary). relation/Closure.v and compat/Conv.v keep their
None lemmas (Prel_mono, Prel_down, Prel_conv hold through Prel_iff).

- (D9) `mext` and `mrecv_ok` look the dual end up in the union (Ψe ∪ Ψout),
  (Ψ ∪ Ψin): a message may carry both ends of a channel. Counterexample
  without it (PTerm port): a thread receives both ends of a channel with
  m + m' > N, then links an interface end with one of them; Q-Link-Mixed
  needs a bound nothing supplies.
- (D10) ConnectP inducts with a variant `Pm_ind_fuse_wf` whose transport
  hypothesis assumes mwf, because at mode Some N `mle` lowers views and
  mwf of the larger split does not give mwf of the smaller one.

Edit ratio at stop point 2a: Connect.v +158/−?, Fusion.v 3026 → 4312
(port by fork). Below the 1.5 bound per file line overall (6665 inserted
lines for ~9.9k ported lines); no proof needed an idea beyond threading
the counter conjuncts, except the design fixes D3–D10, each recorded with
its counterexample.

## Stage 3, checkpoint 3.0 (2026-11-28 night)

lockfree/OpenRun.v is in the build (commits 1219a1ad, 93c97ab9): `ev_acts`,
`lacts`, `redex_on`, `orun` (configuration, event, view and world traces),
`oagree`, `policy`, `pcausal`, `ooffer`, `ostep`, `orun_of`, `ofair`,
`starve`, `neglect`, `rl1`, `rl2`, `ptotal`, `pvalid`, `Runs`, `PLF`, and
`plf_adequacy` (EM, FC): `PLF κ N T R ∅ p → lock_free p`. Closed under the
global context up to EM and FC.

- (D11) The policy chooses the interface together with the world:
  `policy := nat → orun → world → menv → Prop`. The τ case of `ostep` asks
  `A k ρ (W (k+1)) (Ψ (k+1))`, the send case of `ooffer` reads `Ψout`, `Ψe`
  from the policy, receives stay universal. `oagree` compares views up to
  k only. Counterexample without it (P-Connect fork): a component holds
  interface ends o, o2, a restricted c and its partner c‾, relinks o with
  c, then offers a link on {o, o2}. The view (0,0) for o's new entry
  satisfies `mixfit` (mc := N, fc := 0), so a run may set it, and the later
  Q-Link needs `lok N`, 0 + m2 > N, which no view m2 ≤ N meets. `pvalid`
  then fails for every policy and `Runs` rejects a component P-Term must
  accept. At sends the free `Ψout` breaks the invariant real counter ≤
  view that (L1) and (L2) use.
- (G2, closed without change) The P-Term fork asked for `wranked W'` at a
  receive. `wext_ranked` (types/Worlds.v) keeps the kind along ⊑, so every
  world of a run from a ranked R is ranked already.

Findings of the two Stage 3 forks (nothing copied into the tree yet).

- P-Term, (S) half: proved in scratch, `lf_term_pm` with `term_msth`,
  needing `pfree Σ`, which `p_term` already has. No typing rule changes.
- P-Term, run half, (G1): `pvalid` asks P at every world the policy offers,
  and the soup proof of (L1), (L2) needs the policy to offer the soup's
  creation world. `mq_tau`'s `∃ W'` is a different world, and the join of
  the two can be cyclic. Needed: a P-Soup theorem, a soup at world Ws over
  Ψ with views above the counters of K gives `∀ n, Pm (Some N) n Ws Ψ T`.
  It is P-Term generalised to soups of any shape. Estimate 2k to 4k lines,
  plus the soup step lemmas at an interface (they fix Σ = ∅ today),
  SoupOffer.v, the criterion case for an interface redex, and (L2), about
  2.5k lines more.
- P-Connect, run half: a composite run does not project to component runs
  position by position. A link in p2 of a cut end renames p1's threads by
  `csub`, a link of two cut ends fuses a channel of p1 so that one
  composite step becomes two p1 offers, and maximality projects only through
  fairness. Needed: invariance of `Runs` under renaming and fusion,
  projection with index maps and an accumulated renaming, the composite
  policy with a fallback, then (M1) to (M3) and the two descents. Estimate
  3k to 5k lines.

`lf_sems` stays the soup judgment until `lf_p_term` and `lf_p_connect` are
proved for `PLF`. Switching it earlier would need Admitted.

## Stage 3, checkpoint 3.1 (commit 62a75e47)

In the build, closed up to EM and FC: lockfree/OpenPolicy.v (`pgen`,
`pm_tau_all`, `pm_send_all`, `pgen_ok`, `orun_P`: a run that follows a
valid policy stays in P), lockfree/RunsOf.v (`runs_of_inv`: Runs from a
causal invariant J), soup/PSoup.v (`pm_soup`, `pm_threads`: a soup gives P
at mode Some N with its real counters as views, which closes G1 through
`Pm_cle`), soup/LFOpenAdequacy.v (`lf_term_pm`, the (S) half of P-Term),
soup/PLFConnect.v (`plf_connect_pm`, the (S) half of P-Connect).

- (D12) The send clause of `ooffer` asks `∀ j, Vm κ (Some N) j W Ψout
  (payload_at m U x) w`. Counterexample without it: at a sync across the
  cut, p1's projected step is a send and p2's a receive, and p2's receive
  needs its input in V at every level. A valid policy of p1 promises P
  after the send and nothing about `Ψout`, so the projected trace is not a
  run of p2.
- (D13) A receive internalizes the channels whose two ends meet in the
  receiver: `ooffer` takes K, `K = recv_back …` at a receive and ∅
  otherwise, and the configuration after the offer is `(q'.1 ∪ K, q'.2)`.
  Counterexample without it (both forks): a thread receives c⁺ and c⁻ of a
  free channel in one message (D9), spawns a child with c⁻, and both close
  c. `mrecv_env` drops both ends from Ψ while C keeps c out, so no close
  step exists, both threads pend, nothing is starved and (L1) fails,
  although Q-Recv continues at `(p'.1 ∪ recv_back …, p'.2)` and P accepts.
- (D14, pending) `lf_p_connect` has no `tfree T` premise and
  `sem_pm_connect` needs it, and `conn_of` needs `pfree` of each interface
  and the restricted channels apart from it. The judgment will carry them:
  `lf_sems := tfree T ∧ pfree Σ ∧ p.1 ## chans_of Σ ∧ ∀ R, wmodels R W →
  wranked R → PLF …`. A change of the definition of lf_sems only. `p_term`
  has all three, and the composite gets them from `lf_p_connect`'s premises.

Remaining, by the forks' estimates: P-Term runs about 4k lines (soup step
lemmas at an interface with mixed links, SoupOffer.v, instantiating
`runs_of_inv`, (L1) and (L2)), P-Connect runs about 4k to 5k lines (inverting
composite steps, projection with index maps and renaming, the cut invariant
along a run, the composite policy, (M1) to (M3) and the descents).

## Stage 3, checkpoint 3.2 (D14 renumbered D16, D15)

The P-Term fork's items: soup step lemmas at an interface (OSoupStep.v,
OSoupSync.v, OSoupLink.v, closed, no EM or FC; a mixed link needs η = top
because it moves the tickets of c̄ onto an interface end). SoupOffer.v is
half done (select, branch, close, link; receive and send remain).

- (D16, the fork's "D14"; D14 above is the judgment change) The receive
  clause of `ooffer` bounds the tickets of every received entry by N.
  Counterexample without it: a received end with no partner inside has
  tickets fixed only by the payload annotation, which may exceed N, and the
  soup's `kcap_ok` (tickets ≤ N) fails at the receive. Removes runs only.
  In P-Connect the sender's tickets are at most N because every end of a
  closed composite is paired within N (`mpair`) or came from Σ with its
  tickets capped.
- (D15) `starve` asks "o is an interface end infinitely often" instead of
  "o is an interface end at every position from k".
  Counterexample to the old definition (P-Term fork): thread t waits on the
  interface end o. Thread s loops, it receives d = ō on the interface end
  a and sends d out on b. At each receive `mrecv_env` drops o from Ψ (the
  channel is internal), at each send o comes back through Ψe, and the
  environment returns d at fresh views, which `mrecv_ok` allows. The run is
  open-fair, o is never in the interface for good, no end is starved in
  the old sense, t pends forever, and (L1) fails for a component P-Term
  must accept. A closed partner cannot bounce d forever, because each hop
  lowers its view (`mhop`, M1).
  Candidates tested against the bounce run and against the P-Connect
  descent.
  * Fix A, `o ∈ dom (Ψ k)` only at k. The bounce run starves o, but so does
    every run where o is internalized for good after k and t then waits on
    an internal partner. (L1) becomes vacuous there, and P-Connect loses the
    component's internal liveness: after p1 receives ō from p2 for good,
    discharging "o not starved" is the very claim to prove. Rejected.
  * Fix B, a rely on returning views (at most the view handed out, lowered
    per hop, unless an event acted on o in between). It needs the handed-out
    views in the run, and a relink outside (Q-Link-Mixed in the
    environment) lowers the tickets but may raise the counter, so the rely
    needs a lexicographic measure on (tickets, view). Heavier, and it
    constrains the environment beyond P. Not taken.
  * Fix A', taken: o is starved from k when the redex on o stays, nothing
    acts on o, and o is an interface end infinitely often. The bounce run
    starves o, so (L1) holds for it vacuously. A run where o is internal
    for good after some point does not starve o, so (L1) still demands
    internal progress. In P-Connect, (M1) bounds the side changes of ō, so
    from some position o is either an interface end of p1 for good, where
    A' and the old definition agree and the descent runs as before, or
    internal to p1 for good, where p1's own (L1) applies.
  `plf_adequacy` keeps its proof up to the destructuring (at Ψ = ∅ no end
  is ever an interface end).

## Stage 3, checkpoint 3.3

In the build, closed up to EM and FC.

- P-Term, items 2 and 3 (soup/SoupOfferMsg.v, soup/OpenInv.v, OpenRuns.v,
  OpenOffer.v, OpenInit.v, OpenTau.v, OpenSend.v, OpenTerm.v,
  OpenRunFacts.v). The open soup invariant `oinv` (one A and U for all
  levels, the views of Ψ exactly the held ends outside C with real counter
  ≤ view) gives P at every level (`oinv_pm`) and is kept along every τ step,
  offer and send. `runs_of_oinv` instantiates `runs_of_inv`. The run half of
  P-Term is reduced to (L1) and (L2) along runs that carry soup states:
  `lf_term_runs_of`, `lf_term_plf_of` take the premises of `lf_p_term_gen`,
  `pfree Σ`, and `oruns_inv` (item 4), and give `Runs`, `PLF` at
  `tkmenv (tenv_ofk η Σ)`.
- P-Connect, items 1 and 2 (lockfree/CStep.v, CRen.v, CBack.v, CSplit.v).
  A composite step at a projection gives component moves (`csplit_step`,
  four kinds: local, two offers of a fused channel, cross-cut sync, link of
  a cut end with renaming). Each side's map only needs injectivity on its
  restricted channels, and a factorisation into an injective renaming and a
  fusion is built afresh at each step (`factor`).

- (D17, Fix T) Starvation is a property of a thread, not of an end:
  `waits q t o` (thread t has its redex on o), `tstarve ρ t k` (from k on t
  takes part in no event and waits on some end, and infinitely often the end
  it waits on is an interface end). (L1) asks no thread to be starved,
  (L2) concludes a starved thread waiting on an interface end below ȳ.
  Counterexample to D15 (P-Term successor): t waits on the interface end
  q0, s loops `p ← recv a; q ← recv a; link p q`. The environment sends p_n,
  the partner of t's current end q_n (`recv_back` makes q_n's channel
  internal), then a fresh interface end q_{n+1}, and s links p_n with q_{n+1}.
  That mixed link renames t's end from q_n to q_{n+1} by `csub`. With N = 2
  and views p at (1,1), q at (2,2), every lok, mixfit, mrecv_ok and D16
  condition holds forever. The run is open-fair, every fixed end is an
  interface end only finitely often, so no end is starved in the D15 sense,
  t pends forever, and (L1) fails for a component P-Term accepts. In a closed
  composite each relink lowers the tickets (`lgt_tsum_lt`, M2), so the
  renaming chain is finite, and from then on the end t waits on has a fixed
  name. `tstarve` follows the thread across renamings. `starve` stays
  defined and unused. `plf_adequacy` changed by one line.
- Item 3 of P-Connect needs a fused part ΨF per side in the cut invariant:
  `conn` asks `pfree ΣC` and `cut_dual`, so both ends of one composite
  channel in one side's interface cannot sit in the cut. The safety proof
  fuses the component (`Pm_gfuse`), a run in the component's own names
  cannot, so the run proof carries ΨF with `mpair` between its two entries.

Remaining: P-Term item 4, (L1) by the closed criterion from the point where
a never-acting thread waits only on internal ends (`no_tstarve_internal`),
about 1.2k to 1.8k lines, and (L2), 600 to 900. P-Connect items 3 (cut
invariant, 1.5k to 2.5k), 2c (trace, index maps, 400 to 700), 4 (composite
policy, 500), 5 (fairness, (M1) to (M3), the descents, no redex on an idle
end, 1.5k to 2k).

## Stage 3, checkpoint 3.4

P-Term run half closed (soup/OLocal.v, OCriterion.v, OTermL1.v,
OTermL2.v): `oruns_inv_ok : wranked R → oruns_inv …`, and `lf_term_runs`,
`lf_term_plf` (EM, FC) with the premises of `lf_term_runs_of` and
`wranked R` in place of `oruns_inv`. The rank argument needs a ranked R,
which the judgment supplies.

P-Connect, item 3 (lockfree/CCut.v, CMsg.v): the cut invariant `cutinv`
(the images of the side interfaces are disjoint, the composite interface
is the unpaired part, paired ends satisfy `mpair` both ways with dual
points, caps and mwf) holds at the start (`cutinv_init`) and across every
non-message move and three of the four message moves (outward send,
outward receive, cross-cut message). Open: the fused message
(`cut_two_msg`), and two exports from `side_pull` (injectivity on the
received payload's channels, agreement on the channels that leave at a
send).

- (D18, Fix L) (L2) concludes `x ≺ ȳ` or a starved thread at a link:
  `link_at q t` (t's redex is a link). Counterexample to the old (L2): the
  single thread `link(o1,o2); close o` over Σ = {o : end@y, o1 : T@x,
  o2 : T‾@x‾} with x, y unrelated in a ranked R. E-Link has no point
  premise and `ready_t` exempts link redexes, so the thread is in E. No end
  is restricted, so no τ step exists, the run stutters, o is neglected and
  not idle, and the only starved thread waits on o1 or o2 at x or x‾,
  neither below ȳ. In a composite the link fires because its cut end is
  restricted there, so the descent discharges the link disjunct by fairness.
- (D19) The judgment caps the tickets of the interface:
  `∀ o ∈ dom Σ, fle (η o).2 (Some N)`. Counterexample without it: p1 sends
  an end of Σ1 with tickets ∞ across the cut, and p2's projected receive
  violates D16, so p2's Runs say nothing about the trace. `lf_p_term` has
  the cap as a premise, `lf_p_connect` gets it from its two premises, and
  adequacy is at Σ = ∅. Together with D14 the judgment becomes
  `tfree T ∧ pfree Σ ∧ p.1 ## chans_of Σ ∧ cap ∧ ∀ R, wmodels R W → wranked R → PLF …`.
- The run invariant of P-Connect is `∃ Ψs, cutinv … Ψs … ∧ mle Ψs Ψ`, not
  `Ψ = ifilt U`. Counterexample to equality: side a sends one of its own
  interface ends, also a composite interface end, across the cut to side b.
  Q-Send's hop gives b the payload view, with a lower counter and possibly
  lower tickets, while ctau keeps the composite interface unchanged at that
  τ step. V is upward closed only in counters, so b cannot be handed the
  composite's view.

## Stage 3, checkpoint 3.5

P-Connect: closed in the build, `cut_two_msg` (lockfree/CMsg2.v, with ghost
pairs: entries a side keeps on two side channels that the composite's
`mrecv_env` drops), the exports of `side_pull`, `jinv` with one lemma per
composite move (lockfree/CJinv.v), the composite policy position `comp`
(lockfree/CComp.v), and `cut_pm` (lockfree/CPm.v): composite P at every
level from the sides' P, `cutinv`, `csplit` and `kcover` (every composite
restricted channel is a side's restricted channel or a paired channel),
through `Pm_fuse` and `sem_pm_connect`. Side interfaces stay `pfree`
(`pfree_ooffer`, `pfree_ctau`).

- (D20, Fix W) The environment may grow the world at every position: each
  case of `ostep` asks only `wext w (W (k+1))` of the component's world w,
  a stutter asks `wext (W k) (W (k+1))`. `runs_of_inv` gains "J survives
  world growth" (`oinv_wext` for P-Term). Counterexample to the old
  definition: p1 and p2 each create a channel, A1 answers p1's creation at
  R by adding a base at rank 1, A2 answers p2's creation by the same base at
  rank 2. In the composite p2 creates first, p1's projected run has no
  position since R, A1 answers at R, and no world extends both answers
  because ranks of existing bases are fixed along ⊑. With the old `ostep` a
  run absorbs other creations only at its own receives, so no projected run
  follows A1 at the trace world.

- Issue S (open, an author decision). P lets a thread hold a stray end,
  neither an interface end nor on a restricted channel, inert in a closure.
  Counterexample (S2): p1 holds unused the strays p̄ (dual of its own cut end
  p) and ō2 (o2 an unpaired interface end of p2). p2 links its cut end o1,
  p's partner, with o2, so two live channels of side a, ech p and ech o2,
  map to one composite channel X. Side a sends p out, so X is neither
  restricted nor an interface channel of the composite. The environment
  sends o2 and ō2 together and the composite's `recv_back` restricts X.
  Side a must receive both ends on one side channel d (injectivity on the
  payload) and restrict d, and no d is apart from both stray channels, so
  the projection fails at the next position for every choice of side maps.
  A variant (S3) uses only strays on the side's own interface channels.
  Two ways out. (a) End-based closedness in the judgment, `pclosedE Σ p :=
  ∀ e ∈ p.2, ∀ o ∈ fends e, o ∈ dom Σ ∨ ech o ∈ p.1`, a fact of typing, kept
  along side runs. It is a condition on the free ends of terms, the kind of
  syntactic premise reserved to the author, so it is not applied. (b) A
  stray-aware projection: side maps injective only on non-stray live
  channels, inert free channels fused into restricted ones in `factor` and
  `istep_fuse_back`, ghost pairs at receives, a renaming of the other side's
  strays at an internal link. Estimate 1.5k to 2.5k lines, semantic, keeps
  the judgment. Taken under the instruction to continue, (a) stays the
  author's shortcut.

## Stage 3, checkpoint 3.6

In the build: the stray-aware projection (Issue S closed without a
condition on free ends: side maps injective on restricted channels only,
inert channels never representatives, a renaming of the other side's inert
ends at an internal link), `kcover`, side runs as limits with fairness and
the run clauses (`side_runs`), the composite policy (`plf_connect_runs_of`
from `runs_of_seq`), and `plf_connect` (soup/PLFConnectR.v) with one
premise left, `cDesc` (the descents).

- (D21, Bounce) `cDesc` is false for the run clauses as they stand, so
  `plf_connect` without it is false. Counterexample (closed composite,
  Σ1 = Σ2 = ∅, N = 3): ΣC = {o, c : μX.?(S^{1,2}).X, c' : μX.!(S^{2,2}).X},
  η(o) = (1,1), η(ō) = (2,2). Side a: t has its redex on o, s_a loops
  `x ← recv c; send x on c'`. Side b: s_b loops `send ō on c̄; ō ← recv c̄'`.
  b sends ō with a hop (view 2 to 1), a receives it while holding o, so the
  channel becomes restricted in a, a extrudes ō at a fresh view 2 (Q-Send
  asks only `mext` and `mwf` of an extruded restricted end), b receives it
  at view 2, and so on forever. Each side is in P_LF (side b typed, side a
  the bounce component up to a payload annotation the run clauses do not
  read). The composite has the empty interface and t pends forever in a
  fair run. Per-move conditions checked in lockfree/CBounce.v. In typed
  code the real counter of ō drops at every crossing, and P forgets it when
  the channel turns internal.
  Fix taken, F2: a guarantee in the run data. When a send extrudes an end e
  whose channel became restricted at a receive of e with view f_in, and no
  event since had e or ē as subject, the policy's view of e is at most
  `ftick f_in`. It lives in the send case of `ostep` and in `pvalid` for
  prefixes that follow the policy. P-Term proves it from the soup's real
  counters, and with it each crossing of ō lowers its view, which gives
  (M1). Rejected for now, F1: P keeps ghost views of channels that turned
  internal and Q-Send bounds the extruded view by them. Cleaner, but it
  changes the relation and the whole compat/ port.
- Judgment switch, prepared in scratch (RS): lf_sems as planned (D14, D19).
  Two statement changes beyond those allowed came up. (1) `lf_p_connect`
  needs EM and FC (the composite policy chooses by FC, splits by EM). Taken:
  the PLF conjunct of lf_sems is guarded, `excluded_middle →
  functional_choice → ∀ R, …`, which changes only the definition and keeps
  every statement. (2) `lf_p_term`, `lf_p_term_gen` need `pfree Σ`, which
  the judgment now carries and P-Term's soup needs (`st_free`). The typing
  rule `p_term` has it, so `lf_fundamental` is unaffected, but the two
  semantic lemmas gain a premise. Open for the author.

## Author decisions, 2026-11-29

- The PLF conjunct of lf_sems is guarded, `excluded_middle →
  functional_choice → ∀ R, …`. Approved.
- `lf_p_term` and `lf_p_term_gen` gain the premise `pfree Σ`. Approved.

## Stage 3, checkpoint 3.7

- (D22, F2') The run records the payload environment of each event and
  bounds the views of quiet ends. `orun` gains `or_X` (Ψin at a receive,
  Ψout at a send). `ooffer_x` fixes the witness to X. `qstart ρ j e f`: the
  receive at j restricts ech e, f is e's counter there. `quiet ρ j k e f`:
  ech e stays restricted on (j, k] and no event acts on it. `f2 ρ k Ψ'`: a
  quiet end that leaves at a send gets at most `ftick f` in X k, a quiet end
  that joins the interface gets at most f. `Runs` gains `pf2` (every choice
  of the policy on a prefix that follows it satisfies `f2`).
  Why X: F2 as first stated needs e's counter in Ψin and its view in Ψout,
  both existential witnesses inside `ooffer`, so not run data, and bounds by
  payload annotations fail for ends captured in closures.
  Counterexample to the first statement ("late restriction"): the composite
  receives e into side a at counter 1 while ē is in side b, b then sends ē
  to a, so a's channel becomes restricted by ē's arrival, and a sends e to
  the environment. The first version says nothing, a's policy may give e
  counter 2, and the composite, which is in P and lock-free, has no policy
  that meets F2 at that send.
  The bounce (D21) is excluded: F2 caps a's extruded ō at 0 and V at S^{2,2}
  asks 2 (`bounce_f2`, lockfree/CBounce.v). P-Term proves F2 from the soup's
  real counters (`hinv`: the real counter of a quiet end is at most f).
- plf_connect now has two open premises, `cF2` (the composite policy meets
  F2; needs `comp` and the message lemmas to expose their witnesses) and
  `cDesc`.

## Stage 3, checkpoint 3.8, and the author decision for P_Ξ (2026-11-29)

State at this checkpoint, in the build, closed up to EM and FC: P-Term's run
half (`lf_term_plf`), the spare unit in F2 (F-A; counterexample: a fused pair
in side a after b links its two cut ends, e loops through c1 → c2 over an
internal channel at annotation 0, side a sees ē as an interface end between
the send and the receive, and ftick 0 = 0 lets this go forever), `cF2_holds`,
and `plf_connect` with one premise, `cDesc`.

`cDesc` is false as the run clauses stand (run 11). CE3, internal juggling:
a closed composite with ΣC = {o, ō}, side a is the typed `close o`, side b
passes ō between two of its threads over an internal channel forever and
never acts on it. Side b is in P_LF (internal syncs keep the interface, P-Ready
is vacuous for a thread that never stabilizes, F2 says nothing without sends,
`neglect` fails because ō moves at every step). The composite with the empty
interface is not lock-free. CE1: a side bounces or relinks the partner of a
starved thread's end once and the end comes back at another point, so the
rank descent fails. CE2: an internal link replaces the partner of the waited
end by a fresh end whose counter starts over, so the crossing measure resets.

Author decision, 2026-11-29: the run-based P_LF is replaced by P_Ξ, ghost
held ends Ξ inside P at mode Some N, the update `hnext` with the strict
decrease `hdec`, per-thread readiness `hready`, generic adequacy through
lockfree/Criterion.v. Design in .claude/notes/redesign/p-xi-design.md
(copied from the main checkout with lf-ranking-clause.md). Ordinal counters:
no. Implementation on branch p-xi from this checkpoint. The stage-3 files of
p-lf-v2 stay in its history.

Stage-3 work reusable for P_Ξ, per step:
- soup/OSoupStep.v, OSoupSync.v, OSoupLink.v: the soup across τ steps at an
  interface, mixed links included; they show `own_next` meets the actor's
  decrement, the message, creation, spawn and link cases of `hnext`.
- soup/PSoup.v: `kfull`, `pm_soup`, `pm_threads`, the base of `pm_soup'`.
- soup/OLocal.v, OCriterion.v: the LFLocal facts over an interface and the
  criterion guarded by interface waits; the closed criterion is what
  adequacy uses, so these serve as templates only.
- lockfree/CCut.v, CMsg.v, CMsg2.v: `cutinv` is the shape of P-Held across
  the cut (disjoint images, paired ends with dual points and `mpair`, caps),
  to read for the P-Connect cases of `sem_pm_connect` on Ξ1 ∪ Ξ2.
- lockfree/CBack.v, CRen.v: istep along injective renamings and fusions,
  possibly useful for `Pm_relabel` and the `kmapr (csub …)` link case.
Not reusable: OpenRun.v, OpenPolicy.v, RunsOf.v, RunsSeq.v, CStep.v,
CSplit.v, CJinv.v, CComp.v, CPm.v, CKc.v, CRun.v, CSide.v, CF2.v, CBounce.v,
CDesc.v, soup/Open*.v, OTermL*.v, SoupOffer*.v, LFOpenAdequacy.v,
PLFConnect*.v (runs, policies, projection, descents).
