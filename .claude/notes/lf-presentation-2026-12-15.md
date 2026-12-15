# Presenting lock freedom, 2026-12-15

Branch lf-presentation off main 2c10cf76. Source of truth is the Rocq at that
commit. Files read. types/Costs.v, types/Types.v (heads, idle, close_ok),
static/Contexts.v (new_step, gen_new_rel, new_ok, wok, tage, lage, thage,
tsub), static/Typing.v (every rule, ptyped), relation/Counters.v,
relation/CostTable.v, relation/Relation.v (MVarr, MVbody, mo_*, hok, hdec,
hmove, hlinkok, hlink, hready, mq_*, MPclauses), relation/MSem.v (msem,
msemL), relation/MFund.v (lf_thread), soup/LFTyped.v, soup/LFCompose.v,
lockfree/PAdequacy.v, lockfree/Criterion.v, lockfree/Fair.v, the examples
Rejects, GuardEx, LFSemSpin, ThunkWait, LFController, LFLinkServer,
LFClientServer, LFCycle, LFLink, LFReplyPack, NMonoPos, RxChain, Descent
(headers), the notes co-tickets, check-per-end-capture,
check-links-without-tickets (decision section), p-lf-design-v2 (0, 2, 7),
lf-ranking-clause (0), lf-sem-example, reply-lf, inv-lf-expr (0, 3),
ordinal-credits (0), fable-findings F3, bounds-per-former-2026-12-13 (from
branch worktree-agent-ad2cd8db2988711f7), results-2026-12-10,
talk/conventions-2026-12-10, the map blocks ty-ann, t-lf-counters, t-lf-wf,
t-agecap, r-act, r-fun, r-new, p-typing, fu-vs, sr-reading, sj-all, p-rel,
and the paper figures types, typing-core, lf-example, lf-failures,
value-rel, term-rel, proc-conds, process-typing.

Two corrections to the brief. The mode has no number. Since co-tickets
(2026-12-03, stage 8) `mode = option unit`, lock freedom is `Some tt`, and
the bound lives on each end as u. And the lock-free process relation is
P_Ξ of lf-ranking-clause.md, not the P_LF of p-lf-design-v2.md. The views,
the run clauses (L1) (L2) and the world trace of design v2 are gone. P
carries a map Ξ of held ends, Q-Link-Mixed survives as the first case of
`hlink` with an interface o₂, and a τ step picks W′ ⊒ W as in the
deadlock-free relation.

## 1. One table

The table is the answer to the question "what do the counters actually do".
One row per number. "Lowered by" names the rule or clause that lowers it,
"needed because" names the Rocq fact that fails without it.

| counter | counts | lowered by | raised by | needed because | example |
|---|---|---|---|---|---|
| ct(o), run time only | actions and forces the holder of o may still take on other ends before it acts on o | every action or force of the holder on another end, by 1 (`mtick` in O-Force, O-Send, O-Recv, O-Close, O-Select, O-Branch; `hdec` in P); a send of o, by 1 (`mtick ΨM`, `hmove`); a link of ō replaces ō by an end with fewer tickets (`tlink_tpair_lt`) | an action on o resets it to tk(o) (`refill`, the continuation entries `(fm.2.1, fm.2)`) | it is the inner measure of adequacy (PAdequacy.v, "the measure of t is the credit of ō in Ξ_k"); an action needs ct ≥ 1 on every other live end (`fspare` in `cact`), which is where an infinite postponement fails | ex-cycle (fig:lf-example) |
| fuel a on S_x^{a,m,u} | a static lower bound on ct(o) | the cost of what runs while o is held, Δ − ε (`thage`, `lage` in E-App, E-Pair, E-Let, E-Case); 1 at a send of o (E-Send `tage (Some 1)`); a at capture (E-Abs, E-Gen-Imp Δ − a); Sub-Sess a′ ≤ a | an action on o, to m | rx-postpone `rx_postpone_rejected`, ex-guard-pos `gp_main_skel`, ex-spin `sp_thread_rejected`, ThunkWait `tw_thread_rejected` | rx-postpone |
| fuel a on (T ⊸ U)^a, (Φ ⇒ T)^a | a lower bound on ct of every live end the closure captured, and the most those counters fall before the call | E-App ε₂ ≤ a (the closure is held while the argument runs); Sub-Arr, Sub-Imp a′ ≤ a | nothing | V-Arrow reads the body at Θ_c ≥ Θ − a (`ccall`), so the body of E-Abs is typed at Δ − a; without a the body would see counters it cannot bound (check-per-end-capture.md) | ex-link-server (loop parameter at credit 1) |
| cost ε of a term, latent cost [ε] of an arrow or a box | actions and forces before the term returns, with κ_L (force, send, recv, close, select, branch 1; β, new, spawn, link 0) | nothing, it is an upper bound | each action rule adds 1, E-Force adds 1 + ε, E-App adds ε, E-Case takes the max, E-Sub raises | it is the amount Δ − ε takes off the fuel; a force must cost 1 or `!(f = force f)` holds an end for free (F3, ex-guard-pos, ex-spin `sk_spin_cost`, ThunkWait `tw_thunk_cost`) | ex-cycle (close c costs 1) |
| tickets m | the reset value of ct(o), hence an upper bound on it | nothing, constant along the end (Sub-Sess keeps m, a payload keeps m) | nothing | the waiter on o needs an upper bound on ct(ō), which is tk(ō) ≤ u − tk(o); finite tickets make the inner measure a natural number (`tfin`, `capped`) | rx-relink |
| bound u | an upper bound on tk(o) + tk(ō), carried by each end | nothing, constant | nothing | E-Link asks a₁ + m₂ > u₂, which is "the new dual end has fewer tickets than the old counter" (`tlink_tpair_lt`); a global N does the same and breaks composition (NMonoPos.v) | rx-relink, ex-link-server |
| payload loss, T′ − 1 ≤ T[x·ξ̄] | one unit of ct for each end that travels | E-Send on the payload, O-Send Θ_M − 1, `hmove` | nothing | rx-delegate `rx_delegate_rejected`; a transfer is no action on the end, so without the loss an end travels forever | rx-delegate |
| rank ϱ(x) | the order of the waits, an ordinal per point | nothing | nothing | the outer measure of adequacy, well-founded induction on the point under ≺_W (PAdequacy.v); rx-chain `rx_chain_rejected`, recursive fork-join (Descent.v) | rx-chain |

Three further things are not counters but belong next to the table.

- The idle exemption. An end at Skip has no pending action, so no thread
  waits on it. Lower-Skip truncates its fuel at 0 instead of asking ε ≤ a
  (`age_idle`), an action does not need ct ≥ 1 on it (`cact`, `fspare`),
  `hdec` keeps it, and E-Close may not close it in the lock-free mode
  (`close_ok`). Needed by ex-controller (LFController.v header, "Without
  [age_idle] the controller types at no finite N"). The kept-fuel form is
  unsound (`idle_age_cex`).
- The mode. `tfin` at E-New and `capped(Σ)` at P-Term ask finite tickets.
  This is the whole difference between the two instances of the judgment.
  At tickets ∞ every premise holds (`conservative`).
- The invariant a ≤ m. E-Chan asks it, `thage` keeps it, `typed_cr_tk`
  proves it of every context that types a term, `hk_cap` asks it of Ξ.
  Every rule that introduces an end gives a = m, and a only falls, so for
  a reader it is an invariant and not a restriction.

## 2. The restrictions lock freedom needs

Separated from the bookkeeping. A restriction is a premise that rejects a
program the deadlock-free instance accepts, with the Rocq rejection that
shows it does.

1. Finite tickets on every end. `tfin` in E-New and P-Term, `capped(Σ)`.
   Rejections rest on it (every `*_rejected` ends in "the tickets are
   finite").
2. Costs lower fuel. Δ − ε in E-App, E-Pair, E-Let, E-Case, with ε ≤ a on
   live ends and closures (Lower-Fuel, Lower-Arr, Lower-Imp). rx-postpone,
   ex-guard-pos, ex-spin, ThunkWait.
3. A force costs one. E-Force at 1 + ε, O-Force ticks every held end. Same
   examples, and the reason the syntactic guard could go (F3).
4. The closure's fuel pays for the argument. E-App ε₂ ≤ a, and the body is
   typed at Δ − a (E-Abs, E-Gen-Imp). Without it V-Arrow's `ccall` has no
   static counterpart.
5. A sent end loses one. E-Send T′ − 1 ≤ T[x·ξ̄]. rx-delegate.
6. A link needs fuel against the tickets of the other side. E-Link
   a₁ + m₂ > u₂ and a₂ + m₁ > u₁, with m₁ + m₂ ≤ min(u₁, u₂) at E-New and
   fits(Σ_C) at P-Connect. rx-relink, and ex-link-server shows the premise
   met forever.
7. Ranks. rankable at E-Fresh, ranked W at P-Term and P-Connect. rx-chain,
   recursive fork-join.

Bookkeeping the mechanization needs and a reader does not. The pair
`tix = (m, u)` stored per end. `cnt cm` and the mode argument of V, E, P.
The frame d of E (the run-time cost, `ftick`, `1 ≤ d`). `mtick` lowers by
exactly 1 where `hdec` lowers by at least 1 (`hcup_tick`, `Pm_cup`). The
constant `sres` in the protocol field of a restricted entry. The eleven
fields of `hok`. The ghost steps `hacq` and `hrel`, `hforget`, `hopen`,
the two cases of `hlink`. `cabove` next to `ccall` (one clause for the
reader, "the body runs at Θ − a"). `tnew`, `fhalf`, `khalf` (the N/2
default of the examples). `sinsts` reading the mode. The skeleton
`sktyped` that the rejections go through. The partner relation `Sr` of
`gen_new_rel`.

## 3. Redundancy check

- a ≤ m is an invariant (above). Present it as one, not as a premise.
- `cabove a` in V-Arrow and V-Imp follows at creation from `thage a`
  (`fle c a ∨ idle`). It is a clause because V is defined on arbitrary
  environments. One sentence covers both clauses.
- The two inequalities of `tpair` collapse to one when the two ends of a
  channel carry the same bound, which every example does (`e_new'` and
  `e_new_at'` put N on both ends, LFReplyPack `(Some 2, Some 4)` twice,
  LFLink `(N, N)` and `(0, N)`, LFLinkServer 2/2 and 1/1, NMonoPos "any u"
  on a lone end). The Rocq allows two bounds and co-tickets §1.5 argued
  that one shared bound could lose derivations where the two ends flow into
  contexts that fix different bounds. No program needs it. Proposal P1.
- The two inequalities of E-Link are both needed, one per waiter.
- Lower-Imp's side condition l ≠ ⊤ (Rocq `lb ≠ LNone`) is vacuity. At
  l = none a constraint type holds no end (E-Gen-Imp asks heads = ∅) and
  ages by Lower-Free. Hide it.
- β, new, spawn and link at cost 0 is a choice, not a need. Charging them
  would be sound and reject more. The adequacy proof handles them through
  the admin measure of Criterion.v (`thread_acc`), spawn included (F2).
- Tickets on restricted ends in Ξ are needed (drop-more D1 counterexample,
  co-tickets §2), because the link reads m of a possibly restricted ō₂.
- `rankable` is not derivable from acyc and conserv. rx-chain passes both
  and fails rankable (`rc_acyc`, `rx_chain_rejected`).
- The idle exemption is a relaxation, not a restriction. Dropping it
  rejects ex-controller. Making Skip closable in the lock-free mode instead
  (as skip-cfst did for the deadlock-free mode) would let that program close
  k before the loop, but LFController keeps k for later use, so the program
  class changes. Not a simplification.

## 4. The story

Order of introduction, each counter motivated by the program that fails
without it. The paper's section already has this shape in three steps. The
proposal changes two things. The chain becomes the fourth way, so ranks
enter with the other three and "Ranked Worlds" shrinks to a paragraph. And
the counter ct(o) is defined before the first failure, so that each failure
reads "the owner of ō lowers ct(ō) forever" and each premise reads "the
type bounds ct".

1. The property. def:lf, a pending thread takes part later.
2. The counter. Every held end o has ct(o), the number of actions its
   owner may still take elsewhere before it acts on o. An action on o
   resets it, every other action or force lowers it by one, and an action
   needs ct ≥ 1 on every other live end. The types carry a ≤ ct(o) ≤ m.
3. Four ways the owner of ō keeps ct(ō) from reaching o, one per
   paragraph, each with its premise.
   - It acts elsewhere forever (rx-postpone). The cost ε of what runs
     while ō is held lowers the fuel, Δ − ε, and a loop costs ∞. A force
     costs one, so ex-guard-pos and ex-spin fall here too.
   - It sends ō on forever (rx-delegate). A sent end loses one, E-Send.
   - It links ō to a fresh end forever (rx-relink). The fresh end has
     tickets m₂ with m₂ + m₂′ ≤ u, and E-Link asks a₁ + m₂ > u₂, so the
     waiter meets a dual end with fewer tickets each time.
   - It waits itself, one level lower, forever (rx-chain). Ranks, rankable
     at E-Fresh, ranked W at P-Term.
4. The positive side on one program. The link server (ex-link-server)
   exercises every counter but ranks on one slide or one table. recv resets
   a to 2, force takes 1 back, new splits 2 + 0 ≤ 2 and 0 + 1 ≤ 1, send
   hands c over at 1, link passes 1 + 1 > 1 and 1 + 2 > 2. The cycle
   (fig:lf-example) stays as the first worked example because it has no
   loop, two ends and one cost.
5. The relation. The same E with Θ − 1 at every action and force, the
   payload at Θ_M − 1, V-Arrow at Θ − a, O-Link with the link premise. P
   carries Ξ, and the measure of adequacy is the pair (rank of the awaited
   point, ct(ō)).
6. Theorems, as now.

Minimal running example. One loop, read four times. The program
`loop = !(f = λ⟨a, b⟩. let ⟨u, a⟩ = recv a in (force f) ⟨a, b⟩)` of
rx-postpone holds b while it serves a. The three other failures are the
same shape with one change in the round. Send b on a instead of holding it
(rx-delegate's `pass`), link b to a fresh channel (rx-relink's `refresh`),
spawn the next round on a fresh channel below (rx-chain's `grow`). The Rocq
programs are four separate files (pp_main, dl_main, rl_main, rc_main), so
the paper can say "one loop, four variants" only in words. The map keeps
the four.

Notation next to the deadlock-free system. Keep S_x^{a,m,u} with the three
numbers in the superscript and the point in the subscript, keep e : T ! ε,
keep Иι, ∀, ∃, ⇒, ∧ untouched (the quantifiers carry no counter, bounds
note §1). Write the counter as ct(o) through one macro `\ct` and the
annotation `^{a,m,u}` through one macro `\lfann{a}{m}{u}`, both in
notation.tex now. Write the bound once per channel, u, and let fits, pairs
and E-New read tk(o) + tk(ō) ≤ u. Write the lowering as Δ − ε and T − ε
(map name Lower-*, Rocq `tage`). Keep ⇒ for constraint types and ∧ for
conjunctions, with their fuel only on ⇒.

What to hide as notation. The pair (m, u). The frame d. `cabove` behind
Θ − a. `rankable` as one word with a one-line gloss (the new tree is
well-founded under Φ and program order and has partners below its exits),
the partner relation in the appendix. `owned` as one word with the four
conditions adequacy reads (owner is a thread, both ends of a restricted
channel or neither, pending actions fit, the owner of a live end can step).
The ghost steps of `hnext`. The N/2 default of the examples.

## 5. Proposals for the author, not implemented

P1. One bound per channel in the presentation. Write u for bd(o) = bd(ō)
and tk(o) + tk(ō) ≤ u in E-New, fits and owned. Evidence above, every
example uses equal bounds, and tpair with one u is one inequality. The
Rocq keeps two bounds. Record it as a deviation (the map already records
the pair). A Rocq change to one bound per channel would need the bound to
be stored per end anyway, because the ends travel separately, so nothing
is gained in the mechanization. Presentation only.

P2. Present a ≤ m as an invariant, in one sentence after E-Chan, and
drop it from the figures of E-Chan and the lowering. The Rocq keeps the
premise because Θ is an input. Presentation only.

P3. Fold "Ranked Worlds" into "Four Ways to Wait Forever" as the fourth
way. The figure lf-failures now has the fourth row. The prose is listed
in paper/prose-stale-lf-presentation.md.

P4. Not a simplification, recorded as checked. The idle exemption, the
cost 0 of β, new, spawn and link, the two link inequalities, tickets on
restricted ends and the partner relation of rankable are each needed by a
named example or proof.

## 6. What this branch changed

- docs/explorer/map.json. Block t-lf-counters is now titled "Counters, the
  four ways to wait forever", its rows in the order of §4 with the four
  failing programs linked, the invariant a ≤ m and the capture Δ − a
  marked as what they are, and a last row that hands over to ranks.
  Captions of t-lf-counters, t-lf-wf and ty-ann read the same story. Edited
  in place by .claude/notes/lf-presentation-map.py, check.sh 0 errors with
  MathJax.
- paper/notation.tex. Macros `\ct` and `\lfann`. paper/figures/lf-failures
  has four rows, the run-time counter and the typing premise of each, and
  names the measure (ϱ(x), ct(ō)) in its caption. paper/figures/lf-example
  writes `\ct`. Every shaded superscript `\lf{^{a,m,u}}` of the figures
  side, term-rel, types, typing-boxsub, typing-core, typing-orders,
  typing-rest, value-rel and lf-example is `\lfann{a}{m}{u}` now (41
  places, same output). paper/gen regenerated from the map. No `\title`
  line and no `% PAR:` line touched. Stale prose listed in
  .claude/notes/paper/prose-stale-lf-presentation.md. Paper 31 pages,
  supplement 8, no overfull box.
- talk/main.tex. The lock-free part opens with the property, then one frame
  per failing program (postponement, delegation, link refresh, growing
  chain), each defining the counter or bound it introduces where it is
  first used (ct, a, ε and Δ − ε on the first, T′ − 1 on the second, m, u,
  tk, bd and the two premises on the third, ranked and rankable on the
  fourth), then the summary frame "Lock freedom: types" with one line per
  number and the way it excludes, then the link server with the payload
  line added. Two new frames for Иι. T in the relation, "Semantic typing:
  creation" (V-Fresh, E-Place, the placements, deadlock-free reading) and
  "Lock freedom: creation in the relation" with the rankable conjunct.
  The judgment frame's columns are 0.33 and 0.65, which removes its
  overfull box. Every frame keeps its `% Source:` and its `% TEXT:`
  lines. 70 pages, the two overfull boxes that remain (an input figure at
  line 6 and "Semantic typing: messages across the interface") were on
  main before this branch. .claude/notes/talk/conventions-2026-12-10.md
  records the order and the creation frames.
