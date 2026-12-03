# Lock freedom: quirks, weak justifications, and what could be lifted

State of branch `lock-freedom` on 2026-11-16, after L5 and the link redesign,
with L6 (`lf_fundamental`) running. Each entry says what is odd, why it is
there, and what would lift it. Entries marked *artefact* exist for the proof
and not for the idea. Entries and additions marked *(audit)* come from the
read-only sweep of theories/lockfree and theories/liveness at d91fa5c.
Sections F to J are new, and the cleanup items they imply are Part 4 of
lock-freedom-cleanup.md.

## A. The relations

**A1. Value-level syntactic conditions.** A closure's environment holds
exactly the ends it mentions, a channel value is `Chan c b` with exactly
that entry, a box mentions no channel, and the payload of a send owns
exactly `fchans w ∩ p.1`. They mirror the semantics, which extrudes scope by
syntax (`sentc` removes `fchans v` from C at an external send). Justified,
but it is the one place where the relation reads terms. Lift: no scoping in
the semantics (drop C), scope only in the relation through Σ and Θ, and
ownership validated by use. That changes every process rule and the paper's
calculus.
Verdict 2026-12-03 (main d632ff82): open. V of a closure asks `dom Θ = fends e`, V of a box asks `fends e = ∅`, and Q-Send reads `fends w` (`Vbody` and the Q-Send clause in theories/relation/Relation.v), while `sentc` still scopes by syntax (theories/lang/Semantics.v). No local fix, the lift changes the semantics and Relation.v.

**A2. The polarity bit `Chan c b`.** *Artefact.* Both ends of a channel share
the name c, so the bit says which end a value is, and it has to agree with
the polarity of the end's point (`pt_pol k = b`). Lift: distinct names for
the two ends (c and c̄). The bit and the agreement disappear, and so does
`tenv_bipol`. Addition (audit). The bit costs more than the agreement.
`tenv_end` picks an entry by two nested `bool_decide (pt_pol _ = o.2)`
tests, `typed_sem_rules` and `typed_pinst` carry the premise `tenv_pol σ
Θ` (sharp edges 173), `LFconf` carries `lf_bipol`, `fact` and `pev_upd`
rewrite the end to `(o.1, false)` and `(o.1, true)` after a choice, and 18
of the 71 lines of `LFP_term` read `pt_pol`, `bool_decide`, `tenv_end` or
`tenv_bipol`.
Verdict 2026-12-03 (main d632ff82): resolved. An end is `EPos c` or `ENeg c` (`cend`, theories/lang/Syntax.v), and `head_step` sends `ENew` to `Pair (Chan c⁺) (Chan c⁻)` (theories/lang/Semantics.v). `tenv_bipol`, `tenv_end`, `lf_bipol` and the polarity premise are gone.

**A3. Two kinds of waiting.** `waits` (Fair.v) reads which ends a term
names. Adequacy cannot use it, because a thread like `(λ_. ()) (λ_. close c)`
names c without owning it. So adequacy runs `lf_run_criterion` with
`hwaits`, waiting by ownership, and `lf_criterion` survives only as the
instance at `waits`. The definitions are allowed to read syntax (author,
2026-11-16), yet the proof needs the semantic one. Lift: define `waits` by
ownership in the first place, if the property can be stated over an
ownership annotation of runs.
Verdict 2026-12-03 (main d632ff82): resolved. `lf_criterion`, `fuel_bound`, `rank_bound` and the mention-based `waits` are gone (theories/lockfree/Criterion.v, whose header cites A3), and both adequacy proofs take the dependency by ownership (`wt` in theories/soup/LFAdequacy.v and theories/lockfree/PAdequacy.v). The stale comment in theories/lockfree/Fair.v that named `[local_progress]` is fixed on branch algorithmic (2026-12-03).

**A4. Base and live relation are two copies.** *Artefact of Rocq.* The live
relation copies the base clauses and changes one rule (internal steps
inductive at the same index). Every change to the base relation is redone
in the live one, as L2 and L3a showed. Lift: one relation with a switch.
Size (audit). The live side is about 6,500 lines against about 9,600 for
the base files it mirrors. LiveInternalize has 1,301 against Internalize
1,895, LiveJunk 664 against JunkRenaming 3,034, LivePTerm 559 against
PTerm 1,032, LiveConnect and LivePConnect 1,895 against ConnectSteps,
ConnectCut and PConnect 1,909, LiveBind 614 against Bind 566, LiveTermRules
905 against TermRules 1,199. The three step-indexed fixpoints (`levels`,
`llevels`, `flevels`) are a third copy of the same construction (H6).
Verdict 2026-12-03 (main d632ff82): resolved. One relation `MRelA κ` at a mode gives DF, live and lock-free (`Em`, `Pm`, `Prel` in theories/relation/Relation.v), built by the one fixpoint `osfix` (theories/relation/Ord.v). theories/liveness is deleted.

**A5. Links cost 0.** A link is an internal step (author, 2026-11-08), so a
link loop is τ-divergence. Fine, but it makes link a primitive with its own
cost rule in liveness, in fuel (A10) and in the fragment (B5).
Verdict 2026-12-03 (main d632ff82): open, as a design choice. A link costs 0 in both tables (`c_link` of `κ_DF` and `κ_L`, theories/relation/CostTable.v) and keeps its own counter rule (`lok` in theories/relation/Counters.v, `hlink` and `hlinkok` in Relation.v). The fuel and fragment rules are gone. No local fix.

**A6. `LFP` is two conjuncts.** `(∀ n, LPrel n …) ∧ ∃ q P F, ∀ n, LFsoup …`.
Every thread of the soup is already in the live relation, so the first
conjunct may be redundant. Composition uses it (`LPrel_connect`), so it
stays until someone checks. Correction (audit). Adequacy uses it as well.
`lf_adequacy` and `lf_thread_progress` take `no_tau_divergence` from
`live_no_tau_divergence W T p (proj1 HP)`, so dropping the conjunct needs
a lemma from the soup to `LPrel` (G1) or a per-thread proof of no
τ-divergence from `lf_rel`.
Verdict 2026-12-03 (main d632ff82): resolved. The lock-free judgment is the soup alone (`lf_sem` in theories/soup/Soup.v, decision Q12), and `soup_no_tau_divergence` (theories/soup/SoupTau.v) gives no τ-divergence.

**A7. The soup fixes q, P and F before the index.** *Artefact.* q is an
instrumented configuration with thread identifiers, P the point map per
thread, F the counters per thread. P and F are determined by the run
(syntactic points, value conditions), so a determinism lemma would make them
derived. They are existential because extracting one function from "for
every n there is an environment" needs that lemma or a choice principle.
Thread identifiers are an artefact of the instrumented semantics. Lift: the
determinism lemma, then P and F are read off the environments.
Verdict 2026-12-03 (main d632ff82): resolved for P and F, open for thread identifiers. The ownership `s_K` with points and counters is part of the state chosen at each index (`lf_sem`, theories/soup/Soup.v), `lf_next` computes it along a run, and `exist_prop` (theories/relation/ExProp.v) picks one choice for every level. Thread identifiers remain (`config`, theories/lang/Process.v) and cost `soup_relabel` (theories/soup/Relabel.v).

**A8. `prim T` and `lf_sig`, `lf_own` in the soup.** `prim T` excludes a main
thread that ends as a value while holding an end. `lf_sig` and `lf_own` tie
the environments to Σ and are trivial for closed programs. Both are honest
side conditions, yet they make the definition longer than its idea.
Verdict 2026-12-03 (main d632ff82): open. `prim T` became `sp_tfree`, and `lf_sig` and `lf_own` became `sp_sig`, `sp_closed`, `sp_owner` and `sp_sigcap` of `soup_gen` (theories/soup/State.v). They remain honest side conditions. No local fix.

**A9. Index loss.** A soup step goes from index n + 2 to n, and the
replacement clause costs one more level. Harmless for `∀ n`, ugly to state.
Partly lifted (2026-11-16, link tickets). The replacement clause is gone,
and with it the extra level of `fuel_link`. The two levels of the soup
step stay, because the live relation needs them.
Verdict 2026-12-03 (main d632ff82): resolved. `lfsoup_step` (theories/soup/SoupRun.v) goes from index n to every ordinal level below n, with no fixed loss of two.

**A10. Fuel sits on ends, not on obligations.** The idea is that a counter
belongs to an obligation ("someone waits for this end"), and every hand-over
(send, spawn, link) costs one. The mechanization keeps counters per held
end, so a link *overwrites* the peer's counter, and every end at point k has
to tolerate such an overwrite down to `w_pay W k` (`frep`). Lift: make
obligations explicit in the soup (waiter, serving end, counter), with the
per-thread predicate reading them. Lifted for links (2026-11-16, link
tickets, plan §18). A link no longer hands a counter on. It spends a
ticket of the linker, and only the holder of an end moves its counter.
Counters still sit on ends for send and spawn.
Verdict 2026-12-03 (main d632ff82): open. Counters still sit on held ends (`h_ctr` of `hold` in theories/soup/State.v, the credit of a held entry in Relation.v), and a send moves its ends with one unit less (`khand` in theories/soup/Soup.v, `fhand` in theories/relation/Counters.v). No local fix.

**A11. Two budget maps, one keyed oddly.** The world has `w_bud` (cap and
refill) and `w_pay` (floor of a delegated end). The floor is read at the
*sender's* point, because sender and receiver sit at dual points. The link
minimum reused it at u's point until link tickets removed that minimum
(2026-11-16). Lift: key the floor on the carrier channel's
identity rather than on a point, if the world can speak about it, or fold
both maps into one budget per root.
Verdict 2026-12-03 (main d632ff82): obsolete. Worlds carry no budgets (`world`, theories/types/Worlds.v). Tickets per end (`h_cap`), bounded by N and summed per channel (`sp_cap`, `sp_tsum` in theories/soup/State.v), replace `w_bud` and `w_pay`.

**A12. Budget ∞ and `ftravel`.** Ends nobody waits on get ∞, which replaces
"fuel ticks only while the partner offers" (§7). Only ends with a finite
partner budget may travel in a message (`ftravel`). The restriction is
sound (acting on an ∞ end can starve) but excludes delegating idle ends.
Lift: let ∞ ends travel and forbid only *acting* on them, if F-Wait alone
carries the argument. Addition (audit). The static fragment never uses ∞
(`bud_at` is `Some ((gdepth E + 2) * L)` at every point), so for every
program of the fragment F-Wait, `ftravel` and the fifth conjunct of
`fin_ok` are vacuous. That conjunct is `ftravel` restated over the
incoming map. The only world with ∞ is the one of `lfsource_lfptyped`
(`λ _, None` everywhere), where F-Wait forbids every action. So ∞ serves
no proved result today.
Verdict 2026-12-03 (main d632ff82): obsolete. `ftravel`, `w_bud` and `bud_at` are gone. Every soup counter is finite (`sp_fin`, theories/soup/State.v), and ∞ survives only as the bound N = ∞ of DF typing (`conservative`, theories/static/Conservativity.v).

**A13. Kripke closure needs name inclusion.** `FuelE` is closed under
`wbext W W'`, which asks W′ to know W's names and agree on their budgets.
Bare budget agreement is not transitive. Composition then asks `wbud_agree
W1 W2` on *every shared name*, not only at the cut. Lift: if FuelE only ever
reads budgets at points the world knows, agreement at the cut suffices.
Verdict 2026-12-03 (main d632ff82): obsolete. Budgets left the world, so `wbext` and `wbud_agree` are gone. E and P are monotone in the world by definition (decision Q9, theories/relation/Relation.v), and P-Connect asks the restrictions to the shared constants acyclic or well-founded together (`acyc_join_iff`, `wf_join_iff` in theories/types/Worlds.v).

**A13c. Incoming ends outside the support (lifted, 2026-11-17).** The Kripke
closure of A13 meets the receive clause. `fin_ok` admits an incoming end at
any point whose budget admits the floor of the carrier, unknown points
included, and an extension may set the budget at an unknown point to 0. F-Cap
then asks the counter to be 0, below the floor, so a receiver has no fuel
whenever the world gives an unknown point a budget at or above a positive
floor (`fuel_recv_unknown`). `src_world` does, and sync fails `fsem` there
(`sync_not_fsem`, LFFuelTyped.v). The argument of a closure in `Vfuel`
(floor 0) has the same hole, through F-Cap for a positive counter and through
F-Wait for counter 0 (argued). Lift: `fin_ok` asks the incoming points to be
known in the world, a condition on the world and not on syntax. This is the
same lift A13 proposes.
Lifted 2026-11-17. `fin_ok W fl w πi φi` asks `pt_known W k` for every
incoming point k, and the argument of a closure in `Vfuel` goes through the
same `fin_ok`. Under `Fdef` the clause is read at the extension at hand. The
soup keeps every held point known (`lf_known` in `LFconf`). O-New gives the
point of a new channel, a received end comes from the sender's environment,
and the other steps move points along shifts and payload fields, which keep
the root. `LFP_term` asks that W know the points of its environment, because
`lsem_typed` does not give it. `fuel_recv_unknown`, `sync_not_fsem` and
`lf_fuel_fundamental_fails` are gone. `fuel_unknown_zero` stays.
*Lifted at the typed level (2026-11-17, H5).* `lfptyped` asks no separate
premise of known points. `lf_term` reads them off H4's `cfits`, and
`lf_fundamental` passes them to `LFP_term`.
Verdict 2026-12-03 (main d632ff82): obsolete. `fin_ok`, `pt_known`, `lf_known` and `fuel_unknown_zero` went with the fuel layer. A creation grows the world it picks (`tc_W`, `world_next` in theories/soup/Soup.v).

**A13b. Replacement minimum against the send floor (open, 2026-11-16).**
The replacement clause lets another thread's link lower a counter to the
floor at the end's *own* point, while a send asks counter − 1 ≥ the floor
at the *carrier's* point. A delegated end sits at a payload point of its
carrier, so with floors keyed on roots both floors are equal and the send
fails. The Forwarder is in the fragment and fails the fuel predicate at
every world `with_budgets` builds (`fw_not_fsem`, `lf_fuel_fundamental_fails`
in LFFuelTyped.v). Two candidate repairs. Exempt from replacement every end
whose partner the same thread holds, because no other thread can link it
(environment-level). Let floors grow along payload fields, so a payload's
own floor exceeds its carrier's (fragment budgets). Not decided.
Lifted (2026-11-16, link tickets, plan §18). Plan §18.1 shows that no
minimum repairs option 2 (the scheduler fails in every world). The
replacement clause is gone, `fw_not_fsem` and
`lf_fuel_fundamental_fails` with it.
Verdict 2026-12-03 (main d632ff82): obsolete. Replacement, `w_pay` and the Forwarder failure lemmas are gone. A link moves no counter and asks `lok` (theories/relation/Counters.v).

**A14. `well_founded (w_lt W)` beside `world_wf W`.** Two premises about the
world, one structural and one for rank. Could be one record field of a
"lock-free world". Addition (audit). There are three names for nearly the
same thing. `world_wf` is the structural record (Worlds.v), `strict W` is
`world_wf W` plus irreflexivity, and `wf_world W` (Fragment.v) is
`well_founded (w_lt W)`. `world_wf` and `wf_world` differ only in word
order. Adequacy turns the last two into the second (`strict_of`), and the
step lemmas take `strict`. Rename `wf_world` to `rank_wf` at least.
Verdict 2026-12-03 (main d632ff82): resolved for the semantic world, back on static worlds. The `world` record carries its strict order, and adequacy asks only `wranked W` (theories/types/Worlds.v, `lf_adequacy`). Static worlds have `sworld_wf` (structural) beside `swf` (rank) in Worlds.v, the same pair of near names, and `sworld_wf` occurs on 110 lines, so a rename is not local.

## B. The static fragment

*Lifted (2026-11-17, branch lf-h5prep).* Fragment.v and LFFuelTyped.v are
deleted. The cost judgment (static/CostTyping.v) replaces R1, R2-recv, the
box check, the root graph, the stretch bound and the annotation, and the
guard is the rules of liveness/GuardRules.v. What survives is Rank, in
lockfree/Rank.v (`cworld`, `wf_world`, the rank lemmas, the examples'
worlds, `kob_cworld_not_wf`, `c1_rank_fails`). B1 to B5 and B7 to B9
describe code that no longer exists. B6 is a property of the guard and
stays.

**B1. A pile of syntactic checks.** The guard, R1 (recursion in tail
position), R2-recv (ends passed to a call were acted on in the round or
are fed slots), the hand-off graph (forwards and links), the root graph,
`wf_world (cworld Ψ)`, and the annotation `ann` backed by typing
derivations. Each closes a counterexample. Together they are a sufficient
condition, not a characterisation. Lift: semantic premises wherever the
proof allows. The controller already types only by a direct semantic proof.
Verdict 2026-12-03 (main d632ff82): obsolete. The syntactic checks went with Fragment.v. The static system is the one judgment `typed` (theories/static/Typing.v) with readiness, costs and tickets as premises, and semantic proofs type the rest (`sb_thread_E` in theories/examples/SemBranch.v).

**B2. The root graph and its restrictions.** Floors are keyed on the *root*
of a point because the term records roots (syntactic points) and nothing
else about types. A box that forwards must keep its slots stable from round
to round (`stab`) and must not be called from inside a box (`foreign`). A
received end passed into a call leaves the program without a root graph
(`troots`, `bleak`). No example is affected, but the rules exist only to
make the root graph computable.
Verdict 2026-12-03 (main d632ff82): obsolete. No root graph exists. Terms mention no point (theories/lang/Syntax.v), and E-New places a channel at a fresh base or a field by typing (`typed`, theories/static/Typing.v).

**B3. The stretch bound.** L = 2 · `seg_len`, with `scost` charging one unit
for a channel step, a spawn and a link, inlining forced non-recursive boxes,
and ending a segment at any other force. The factor 2 ("a stretch spans at
most two segments") was only argued when written and is being proved in L6.
Budgets are uniform, (d + 2)·L for every end, and floors fall by L per level
of the root graph. Correction (audit). L6 stopped on the forwarder
counterexample (`lf_fuel_fundamental_fails`), so the factor 2 is still
only argued. No lemma relates `scost` to the steps of a thread.
Not lifted on link tickets either. L6 stopped again on A13c before any
compatibility lemma. A13c is lifted (2026-11-17), but no compatibility
lemma exists yet, so the factor 2 and the two ticket obligations of
Fragment.v (each link site outside boxes runs once, each spawn site meets a
line of descent once before its last link) remain argued.
Verdict 2026-12-03 (main d632ff82): obsolete. `seg_len` and the stretch bound are gone. `scost` now names the cost of a session label in a cost table (theories/relation/CostTable.v), and costs are premises of `typed` (theories/static/Typing.v).

**B7. Two graphs over the same hand-offs (audit).** `lfptyped` asks the
hand-off graph (`lf_r4`, `r4_ok`), whose nodes are erased session types
read from the annotation `ann`. `lfsource` asks the same graph and also
the root graph (`root_ok`), whose nodes are root names read off the term.
Both trace carriers through binders, each with its own carrier type and
helpers. The first has `car`, `ecar`, `pcar`, `ccar` and `mentions`, the
second `tcar`, `tecar`, `tpcar`, `tccar` and `tmentions`. The budgets come
only from the root graph, so `lfptyped` alone gives no budgets, and the
world of `lfsource_lfptyped` carries ∞ everywhere. Lift: one carrier
analysis with roots as nodes, and the self-loop rule of B5 dropped.
Verdict 2026-12-03 (main d632ff82): obsolete. `lfptyped`, `lfsource`, both carrier analyses and `ann` are gone. The one judgment `typed` (theories/static/Typing.v) gives the tickets.

**B8. Three variants of R2 stay in the file (audit).** `lf_r2` (R2′, the
stricter rule), `lf_r2r` (R2-recv with the link clause) and `lf_r2h`
(R2-recv without it) are all instances of `r2x`. Only `lf_r2h` enters
`lfptyped` and `lfsource`. The other two serve the coverage theorems of
stage 3c (`rc_r2_fails`, `rg_r2_fails`, `abp_r2`, `r2r_earlier`), which
compare rules nobody uses any more.
Verdict 2026-12-03 (main d632ff82): obsolete. `r2x`, `lf_r2`, `lf_r2r`, `lf_r2h` and their coverage theorems went with Fragment.v.

**B9. Examples inside the theory file (audit).** Fragment.v imports nine
example files and proves the fragment facts of the forwarder, the tail
call, the scheduler, KobForwarder, C1, C3, the received chain, the growing
ring and ABP, about 560 of its 2,102 lines. LFFuelTyped.v holds the facts
of the scheduler and of sync next to the typed fuel interpretation. The
examples' own files (theories/examples) carry no lock-freedom fact. Lift:
an examples/LockFree.v that imports Fragment.v.
Verdict 2026-12-03 (main d632ff82): resolved. Fragment.v is gone, and the lock-freedom facts of examples sit in their own files (theories/examples/LF*.v, for instance `sp_lock_free` in LFSemSpin.v).

**B4. Leading point parameters.** A box's leading λs count as fresh point
parameters only when its annotated type says `TPt`. The checks read the
annotation, and the annotation needs a typing derivation (`r2h_ok`). A
syntactic check leaning on a semantic certificate.
Verdict 2026-12-03 (main d632ff82): obsolete. `TPt` and leading point parameters are gone, because no term mentions a point (theories/lang/Syntax.v).

**B5. Links inside boxes are rejected.** The type hand-off graph gives every
link inside a box a self-loop. That was the old way to close C3. With links
accounted like sends (option 2), fuel closes C3 itself, so the self-loop
rule may now reject more than needed. Lift: drop it and let the link
accounting do the work.
Verdict 2026-12-03 (main d632ff82): obsolete. No hand-off graph exists. A link anywhere types by E-Link with the ticket conditions `lgt N a1 m2` and `lgt N a2 m1` (`e_link`, theories/static/Typing.v).

**B6. Recursion with a point argument needs a primitive first.** The guard
asks the first argument of a forced self to perform a primitive, and a point
value performs none. C1 and C3 had to be rewritten so the chatter comes
before the call. GuardCex could not take a point parameter at all.
Verdict 2026-12-03 (main d632ff82): resolved. The guard is gone (theories/examples/GuardEx.v, F3), a force costs one in both tables (`c_force`, theories/relation/CostTable.v), and no term takes a point argument.

## C. Syntactic points and the constant world (calculus level)

**C1. Points in terms.** `new` takes a point value, boxes take points as
λ-arguments of type `TPt ι`, and `KPay`, `KSucc` build points at runtime.
Needed so that O-New does not choose a point inside each index (§14). The
runtime never uses the points. They exist for the proof. Correction
(audit). The runtime reads one bit of them. `head_step` for `new` names
the two ends `Chan c (pt_pol x)` and `Chan c (negb (pt_pol x))`, so the
polarity bit of A2 is computed from the point at runtime, and `KPay` and
`KSucc` are β steps. With distinct end names (R2) the runtime would ignore
points entirely.
Verdict 2026-12-03 (main d632ff82): resolved. No term mentions a point and `ENew` is plain (theories/lang/Syntax.v), and `head_step` names the ends `c⁺` and `c⁻` without reading a point (theories/lang/Semantics.v).

**C2. Source soundness says nothing about channel creation.** A program over
the point variables of C₀ cannot name a ground point, so it cannot create a
channel. `soundness_source` and `synth_deadlock_free` stay true but say
little, and the old rejection theorems became weak. Every creating program
goes through creation hypotheses (`soundness_created`).
Verdict 2026-12-03 (main d632ff82): resolved. Plain `new` creates at a fresh base under ∃ρ (E-New, theories/static/Typing.v), so `soundness_source` (theories/static/FundamentalProc.v) covers creating programs. `soundness_created` and `synth_deadlock_free` are gone.

**C3. Choice is no longer derivable syntactically.** ChoiceTranslate creates
a channel at the carrier's point, which the source term does not name.
Verdict 2026-12-03 (main d632ff82): obsolete. ChoiceTranslate is gone, and choice is primitive (`ESel`, `EBra` in theories/lang/Syntax.v, `p_act_choice` in theories/lang/Process.v).

**C4. TreeSum's result has no point.** SegmentInterleave and SegmentDeleg
need TreeSum's box result to carry a `TPt`. Author's decision, open.
Verdict 2026-12-03 (main d632ff82): obsolete. TreeSum, SegmentInterleave and SegmentDeleg are not in theories, and `TPt` is gone.

**C5. The constant world must hold every point a run uses,** infinitely many
under recursion (ι + k, ι[k]). Four box types got stronger (FreshBetween,
FreshMany, FactoryEx, GuardCex) because a channel can no longer be squeezed
between two points at runtime.
Verdict 2026-12-03 (main d632ff82): resolved. O-New picks the point of the new channel and a grown world (header of theories/relation/Relation.v, `tc_W` and `world_next` in theories/soup/Soup.v), so no world holds every point in advance.

## D. Scope

**D1.** No select and no mixed choice, so weak fairness suffices.
Verdict 2026-12-03 (main d632ff82): open, scope. The language has no select over several ends and no mixed choice (`expr`, theories/lang/Syntax.v), and `wfair` is weak fairness (theories/lockfree/Fair.v).
**D2.** No termination. Fair termination (Padovani and Zavattaro 2025) is out.
Verdict 2026-12-03 (main d632ff82): open, scope. No theorem in theories states termination or fair termination.
**D3.** Data-dependent postponement and non-tail recursion (TreeSum, fact,
fibo, mergesort) are outside the fragment. R1′ would admit TreeSum.
Verdict 2026-12-03 (main d632ff82): obsolete as stated, because the fragment and R1′ are gone. Whether TreeSum, fact, fibo and mergesort type under `typed` (theories/static/Typing.v) is undecided, because none of them is in theories/examples.
**D4.** The translations PGV, PN and MP are out of the build.
Verdict 2026-12-03 (main d632ff82): open. No PGV, PN or MP file is tracked under theories.
**D5.** SemFlag's underivability has been open since the end-points port, so
"semantic typing types more" is proved only on the semantic side.
Verdict 2026-12-03 (main d632ff82): resolved. `sbv_rejected` with `sbv_deadlock_free` (theories/examples/SemBranch.v) and `sp_rejected` with `sp_lock_free` (theories/examples/LFSemSpin.v) prove programs that the semantic route types and the static system rejects.

## F. Definitions (audit, 2026-11-16)

**F1. Two point maps for one thing (audit).** `LFconf` takes a global
point map π (`lf_pt`), and `lf_fuelc` asks `P t !! o = π !! o` on the ends
of every thread. Since L6b `LFsoup` instantiates π with `ppts P q`, the
union of the per-thread maps, so π is derived. `pupd` with `pev`,
`pev_upd`, `pev1`, `pev2` and `pev_of` recomputes along a step what the P
component of `fstep` already computes. π also costs `LFsoupAt`, `ppts`,
`ppts_lookup`, `lf_ppts`, `LFsoupAt_ppts`, `pcat_l` and `pcat_r` in
LFCompose.v, and one argument of every step lemma and of `fuel_step`
(`pupd` occurs 58 times). Lift: state `lf_pt` as `P t !! o = Some x.2` and
delete π, `pupd` and the `pev` family.
Verdict 2026-12-03 (main d632ff82): open in a smaller form. π, `pupd` and the `pev` family are gone, and P_Ξ holds one map `Ξ` (theories/relation/Relation.v). The soup still keeps points twice, in the environment A and in `h_pt` of the ownership, tied by `sp_pts` (theories/soup/State.v). No local fix, removing the points from A changes `kenv` and every soup lemma.

**F2. The step is read back off the redexes (audit).** An instrumented
label is the set of thread identifiers. `fstep`, `fsingle`, `fpair` and
`pev_of` recover the kind of step from `act e` of the participants, the
new channel from `head (elements (q'.1 ∖ q.1))` with default `""`, the
spawned identifier from `dom q'.2 ∖ dom q.2` with default 0, and the
order of a pair from `elements {[i; j]}`, which is why `fstep_pair`
returns a disjunction and `f2_swap` exists. Lift: labels that carry the
event (`IBeta i`, `INew i c x`, `ISpawn i j w`, `IMsg i j c b v`,
`IClose i j c`, `IChoice i j c b`, `ILink i c d`). Then `fstep` is a
match on the event, and the defaults, `fstep_pair`, `pev_of_pair` and
`f2_swap` go. `enabled` and `wfair` read the participants off the label
as they do now.
Verdict 2026-12-03 (main d632ff82): resolved. Events carry the step (`EvSolo i α k` with `PickChild` and `PickLink`, `EvSync`, `EvOffer` in theories/lang/Process.v), and `own_next` is a match on the event (theories/soup/Soup.v).

**F3. Measures totalised by defaults (audit).** `pt_of` returns `pvar 0`
for an end without a point, `fval` and `fu_at` return 0, `holder` searches
`map_to_list q.2` with `list_find`, and the rank measure in `lf_adequacy`
falls back to `pvar 0`. No default is reached on a thread in `npend`, and
each needs a spec lemma (`holder_spec`, `rend_some`). Lift: let
`lf_run_criterion` take the fuel and rank measures as relations on
pending threads, or read the holder from the soup's partner clause.
Verdict 2026-12-03 (main d632ff82): open. `fu` returns 0 and `we` returns `pvar 0` off a pending thread (theories/soup/LFAdequacy.v), and `kpt`, `kcap` and `hpt` fall back to `pvar 0` or `Some 0` (theories/soup/Soup.v, Relation.v). The `list_find` holder is gone. No local fix, the lift changes the hypotheses of `lf_run_criterion`.

**F4. Renaming in two styles, with two `csub` (audit).** `renk g m m'`
(LFFuel.v) is relational, `kren g m` (LFSoup.v) is functional through
`list_to_map` with the side condition `kinj`, and `renk_kren`,
`kren_lookup_safe` and `kren_keep` bridge them. stdpp's `kmap` does the
same for injective maps. `Instr.csub c d x` and `JunkRenaming.csub x b c`
are one function with different argument order, and `fe_link` uses both
within one proof. `emap` (the general renaming) sits in lockfree/Instr.v,
while `chsubst` in lang/Syntax.v is `emap (csub c d)` (`chsubst_emap`).
Lift: `emap` and one `csub` in lang, `chsubst` defined from them, `kren`
from `kmap`.
Verdict 2026-12-03 (main d632ff82): partly resolved. One `csub` and `emap` live in theories/lang/Syntax.v, and `chsubst` is gone. Maps are still renamed in two styles, `renk` (theories/relation/Counters.v) against `kren` and `kmapr` (Relation.v, where `kren` is `kmapr` at `senv`), bridged by `renk_kren` (theories/compat/Rename.v). The local fix, `kren` defined as `kmapr`, sits in Relation.v.

**F5. `Fobl` is a nine-way split that could be a product (audit).** Every
clause of `Fobl` except receive ends with `E n' W (fupd W π φ α) e'`. What
differs per label is a side condition (tick for session labels, the floor,
`ftravel` and the payload for send, the child for spawn, `flink` for
link). As written, `Fobl_ext`, `FuelE_S_down` and `lffuel_step` each
destruct α into nine cases. Lift: `Fobl α = Fside α ∧ (α not a receive →
E n' (fupd α) e') ∧ Frecv α`, with the label analysis in `Fside` only.
Verdict 2026-12-03 (main d632ff82): obsolete. `FuelE` and `Fobl` are gone. The counter conditions are clauses of the one relation at mode `Some N` (`cact`, `fspare`, `ccall` in theories/relation/Counters.v).

**F6. Three hand-over clauses for one rule (audit).** A send asks `fhand
(w_pay W k) (fends w)` at the carrier's point k, a spawn `fhand 0`, and a
link `flink1` at the linked end's own point (gone with link tickets,
2026-11-16, so two clauses remain). The soup has three matching
updates, `fmsg` (the receiver gets `ftick <$> mres (fends w) (F s)`),
`fchild`, and `flr` (the partner of the other end gets the linker's
counter minus one, gone with link tickets). LFFuel.v proves the consequence four times
(`fuel_zero_nosend`, `fuel_zero_nospawn`, `fuel_zero_nolink`,
`fuel_zero_act`), and no proof uses any of the four. Lift: a hand-out set
`hout α` and a floor `hfloor W π α o` per label, one `Fobl` clause, and
one soup update that moves an end with its counter minus one. This is R1
in small and can be done before it.
Verdict 2026-12-03 (main d632ff82): resolved. The link clause and the four `fuel_zero_*` lemmas are gone. A send moves ends with one unit less (`fhand`, `khand`), and a spawn moves them at their counters because a spawn is no action (`kspawn`, theories/soup/Soup.v).

**F7. The replacement clause quantifies over a set of maps where one map
is the worst case (audit).** `frep` lets every replaceable counter take
any value between `w_pay W k` and the cap. If FuelE is monotone in the
counters (G3, not proved), the clause is equivalent to FuelE at the single
map that lowers every held counter to `min (φ o) (w_pay W k)`. `frep` also
applies to an end whose partner the same thread holds, which no other
thread can link. That is the root of A13b, and `fw_fuel_floor` uses
exactly such an end. Neither the definition nor any world axiom asks
`w_pay W k ≤ w_bud W k`, so `fw_fuel_floor` takes it as a premise.
Lifted (2026-11-16, link tickets). `frep`, `fuel_rep` and
`fw_fuel_floor` are gone.
Verdict 2026-12-03 (main d632ff82): obsolete. `frep`, `fuel_rep`, `fw_fuel_floor` and `w_pay` do not exist in theories.

**F8. Budgets live in the core world (audit).** `w_bud` and `w_pay` are
fields of `world`, which the base and live relations never read. They
force `wjoin_bud`, `wext_bud`, `wbext`, `wbud_agree`, the rebuilds `World
(w_names W) (w_lt W) B P` in `strict_budgets` and `with_budgets`, and a
premise of `LFP_connect` and `LFP_join`. Lift: a separate budget map β (a
point to a cap and a floor), a parameter of FuelE, `fsem` and `LFP`. A
program has one β, so `wbext` becomes equality of β and composition joins
β1 and β2 at the cut. With A11 and R4 the floor may go altogether.
Verdict 2026-12-03 (main d632ff82): resolved. `world` (theories/types/Worlds.v) has bases, an order and a rank, and no budget. Tickets sit on the ends of an environment, and N is a parameter of the mode.

**F9. Dead definitions and lemmas (audit).** 34 names in theories/lockfree
are referenced nowhere, CheckAll.v included. They are `snd_next`, `rcv_next`,
`sel_next`, `bra_next` (entries after an action, never used),
`pupd_stuck`, `fgoal_cap` (the old link rule, "the peer's budget lies
below the counter"), `fsem_wbext`, `fsem_cap`, `renk_id_inv`,
`frep_refl`, `fcap_union`, `tenv_entry_end_inj`, `tenv_end_empty`,
`tenv_end_delete_eq`, `fchans_of_fends`, `fends_of_fchans`, `cdual_snd`,
`cend_two`, `fchans_eq_fends`, `act_aends_fends`, `synced_sym_t`,
`offered_pend`, `isteps_erase`, `act_chsubst`, `admin_sess_link`,
`pcall`, `bbox_body`, `Wpo_wf`, `cworld_ptyped`, `lfsource_gstyped`,
`with_budgets_strict`, `with_budgets_wf`, `elem_of_single`, `fw_E_one`.
Ten more are reached only from CheckAll.v, namely the four `fuel_zero_*`,
`local_progress_ready`, `lf_criterion` with `fuel_bound` and
`rank_bound`, `tsum_r1_fails`, and `lock_free_reach_of`. The last ones are
results, the rest is scaffolding. theories/lockfree/open/LocalProgressLR.v
is outside the build and records a false statement.
*Lifted (2026-11-17, lf-h5prep).* The names left outside LFFuel.v,
LFFuelBind.v and CostFund.v are deleted (`isteps_erase`, `act_chsubst`,
`admin_sess_link`, `offered_pend`), with the Fragment.v names that went
with the file. A second sweep deleted `cdual_fst`, `cdual_inj`,
`kren_lookup_any`, `fe_uniq` and, in theories/liveness, `lc_HWf`,
`lc2_HW2`, `lgrounding_unl`, `tsize_pos`, `wext_wext_r`, `pchan_step`,
`tenv_fit_iff`, `Pind_VT_mono`, `Eind_below`, `Pind_below`,
`ptau_link_pswap_inv`, `lsubst_fit`, `lgrounding_dom`, `tenv_fit_join`,
`tenv_fit_ends` and `fends_fill_frame`. `fcap_union` is used now
(LFFuelBind.v).
Verdict 2026-12-03 (main d632ff82): resolved for the listed names, which are all gone, with LocalProgressLR.v. Re-measured, theories/lockfree has 4 unreferenced names (`amap_free` and `free_at_admin` in Fair.v, `no_tau_free` and `admin_lerase` in TauThread.v) and 1 name reached only from CheckAll.v (`plf_thread_progress`). theories/soup has 27 unreferenced names, 8 of them the `ostep_*` lemmas of OSoupStep.v, OSoupSync.v and OSoupLink.v, files that nothing imports.

## G. Statements (audit)

**G1. No lemma from the soup to the live process relation (audit).**
`LFsoup n W Σ T P F q → LPrel n W Σ T (erase q)` is missing. With it `LFP`
loses its first conjunct (A6), and `LFP_term` and `LFP_connect` stop
calling `LPrel_term` and `LPrel_connect` beside the soup. It needs P-Term
for each thread and P-Connect over the pairing clause, so it is not
cheap. The alternative is no τ-divergence per thread from `lf_rel`.
Verdict 2026-12-03 (main d632ff82): obsolete. `LFP` and its live conjunct are gone, so nothing needs the lemma. `soup_no_tau_divergence` (theories/soup/SoupTau.v) gives no τ-divergence from the soup.

**G2. No inclusion of the live relation in the base one (audit).** Nothing
states `(∀ n, LPrel n W Σ T p) → ∀ n, Prel n W Σ T p` or the same for
terms. The paper's story "the live relation types fewer programs" rests
on it. Live adequacy proves deadlock freedom separately.
Verdict 2026-12-03 (main d632ff82): partly resolved. `live_sub_df` (theories/compat/LiveDF.v) proves live ⊆ DF for closed processes at a `tfree`, box-free type. Open interfaces, higher-order types and terms stay open, and the header of LiveDF.v says why. No local fix.

**G3. No monotonicity of FuelE in the counters (audit).** FuelE at φ and
`φ ≤ φ'` pointwise under the cap should give FuelE at φ'. Every clause
asks lower bounds of counters, and receive and replacement are universal.
With it `frep` collapses to one map (F7) and the fuel parts of `fe_*`
need fewer exact counter computations. Addition (2026-11-16, link
tickets). `frep` is gone, so nothing needs G3 now. It is also not cheap.
`Fdef` quantifies over every renaming of φ, and a map below φ may give two
ends with one image different values where φ gives them equal ones, so
FuelE at the smaller map holds vacuously for that renaming and at φ it
does not. FuelE is monotone in the tickets (`FuelE_tk_mono`,
`Vfuel_tk_mono`).
Verdict 2026-12-03 (main d632ff82): resolved. `Em_cle` (theories/relation/MMono.v) shows the one relation monotone in the counters and the frame.

**G4. One index serves two clocks (audit).** The live index counts
observations, so a β leaves it unchanged. The fuel index counts every
step. `lfsoup_step` lowers the index by two for every step, a β included,
and `fuel_step` and `stab_step` ask the soup at S (S (S n)) and S (S n).
`lf_adequacy` reads the soup at indices 0, 1 and 3. Harmless under ∀ n,
and it explains A9. Lift: two indices in the soup, or a fuel index that
counts observations like the live one.
Verdict 2026-12-03 (main d632ff82): open, harmless. The relation has one ordinal index, but `lfsoup_step` (theories/soup/SoupRun.v) still lands strictly below for every event, a β included, which costs 0 in `κ_L`. No local fix.

**G5. Leftovers of the no-eq branch in statements (audit).** `LFP_term`
asks `tenv_dual (w_eq W) ΘB`, `LFP_connect` and `LFP_join` ask `w_eq
(wjoin W1 W2) e.2 (pt_dual e'.2)`, and `st_spawn` states `tenv_comp (@eq
point)`. `w_eq` is syntactic equality since sharp edges 159. `wjoin` still
passes an alias relation to `wgen_b`, and Worlds.v keeps eight lemmas
(`wf_eq_refl` to `wf_eq_dual`) whose proofs are `intros ->`. The protected statements would read
better with `=`.
Verdict 2026-12-03 (main d632ff82): resolved. `w_eq`, `tenv_dual`, `tenv_comp`, `wjoin`, `wgen_b` and the `wf_eq_*` lemmas are gone from theories.

## H. Proofs (audit)

**H1. Proof length and compile time.** Measured on 2026-11-16 at d91fa5c,
one file at a time with `rocq c -time-file`, dependencies built. Lines of
the longest proofs, from `Lemma` to `Qed`.

| File | Lines | Longest proofs (lines) | Compile (s) |
|---|---|---|---|
| lockfree/LFCompose.v | 430 | LFP_connect 171, LFP_term 71 | 205 |
| lockfree/LFSoup.v | 2,894 | step_msg 214, step_link_ne 206, fuel_link 141, step_new 114, step_choice 114, step_spawn 105 | 106 |
| lockfree/LFAdequacy.v | 1,345 | fe_link 173, stab_step 88, fuel_step 77, fe_msg 77, lf_adequacy 60 | 85 |
| lockfree/Reach.v | 599 | act_offer_sig 120, try_thread 88, preduction_back 71 | 2.3 |
| lockfree/Instr.v | 431 | preduction_lift 49, admin_enabled 25 | 1.9 |
| lockfree/Fragment.v | 2,102 | cworld_hold 28, ladder_lt 24 (most lines are checkers) | 1.9 |
| lockfree/LFFuel.v | 755 | FuelE_S_down 20, Fobl_ext 19 | 1.5 |
| lockfree/LocalProgress.v | 470 | chain_from 42, chain_from_gen 39 | 1.4 |
| lockfree/TauThread.v | 233 | padmin_acc_thread 55, tstep_det_cerase 39 | 1.4 |
| lockfree/LFFuelTyped.v | 226 | fw_fuel_floor 35 | 0.8 |
| lockfree/Criterion.v | 290 | core 63, holder_moves 30 | 0.8 |
| lockfree/ThreadProgress.v | 168 | tp_acc 34 | 0.7 |
| lockfree/Fair.v | 130 | run_admin_step 8 | 0.6 |
| liveness/LiveJunk.v | 664 | LPrel_junk 530 | 69 |
| liveness/LiveGuardFund.v | 454 | typed_live 348 | 1.1 |
| liveness/LiveFuse.v | 556 | LErel_fuse_at 283 | 15.5 |
| liveness/LivePConnect.v | 386 | lconn_level 252 | 62 |
| liveness/LiveConnect.v | 1,509 | lc2_cross_msg 243, lc_ext_recv 144, lc_ext_send 139 | 119 |
| liveness/LiveInternalize.v | 1,301 | li_ext_send 192, li_sync_case 174, li_link_give 145 | 22 |
| liveness/LiveBind.v | 614 | LErel_bind_R 153, LErel_bind 149 | 6.8 |
| liveness/LiveEconv.v | 415 | LErel_econv_at 142, LPrel_sconv 137 | 2.1 |
| liveness/LiveRenaming.v | 388 | LPrel_swap_at 109 | 1.1 |
| liveness/LivePTerm.v | 559 | lterm_level 105, link_env_split 104 | 18 |

The lockfree directory takes about 410 s, 396 s of it in three files.
The liveness directory takes about 336 s, 272 s of it in LiveConnect.v,
LiveJunk.v, LivePConnect.v and LiveInternalize.v.
Verdict 2026-12-03 (main d632ff82): obsolete. Every file of the table is gone. Re-measured from `Lemma` to `Qed`, the longest proofs are `core` in compat/PTermLF3.v (387 lines), `msg_cut_sn` in compat/ConnectCross.v (256), `mq_send_uniform` in compat/HeldForms.v (250), `lf_fuel` in lockfree/PAdequacy.v (246) and `lf_fuel` in soup/LFAdequacy.v (238). Compile times are not re-measured, because the build artefacts of this worktree are stale.

**H2. Hot spots are a handful of `set_solver` calls (audit).** In
LFCompose.v six `set_solver` calls take 193 of 205 s (lines 274, 277, 296,
371, 372 and 384 of `LFP_connect`). Each decides channel membership with
about fifteen disjointness hypotheses in context. One lemma "a channel of
a left and of a right environment lies in C0", proved once with only its
premises, removes all six. In LFSoup.v one `set_solver` in `two_frame`
(line 1478) takes 36 s. In LFAdequacy.v one `eapply fe_two …; try done;
try set_solver; try (by eexists)` (line 1246) takes 38 s, because
`set_solver` runs and fails on goals it cannot close, and two `destruct
bc; simpl; set_solver` in `fe_link` (lines 1126, 1153) take 14 s. Clearing
the context or naming the goal for each call should bring the directory
under two minutes.
Verdict 2026-12-03 (main d632ff82): obsolete. `LFP_connect`, LFSoup.v and the old LFAdequacy.v are gone, and the quoted lines with them. theories/soup/LFCompose.v has 22 `set_solver` calls, not re-timed.

**H3. Duplicated proof scripts (audit).**
- `chain_from` and `chain_from_gen`, `local_progress_ready` and
  `local_progress_gen` (LocalProgress.v) are copies. The first pair is
  the second at `wt := waits q`, with `Hwt` from `Hmention` by `waits_of`.
  About 60 lines go.
- `act_offer` (lang/Safety.v, 120 lines) and `act_offer_sig` (Reach.v,
  120 lines) are the same proof in Prop and in Type. `act_offer` is a
  one-line corollary of the second.
- The eight step lemmas of LFSoup.v re-prove the frame for the threads
  that do not take part, each with its own `Hlk` and the nine premises of
  `LFconf_frame`. The six `fe_*` lemmas of LFAdequacy.v re-derive the
  counter of the partner end the same way.
- `LFP_connect` proves every field of `LFconf` twice, once per side. A
  lemma "the disjoint union of two soups is a soup when the cut pairs up"
  would serve `LFP_connect`, `LFP_join` and any n-ary join.
- `LFsoupAt_relabel` (25 lines) maps every field by hand.
Verdict 2026-12-03 (main d632ff82): mostly resolved. LocalProgress.v is gone, `act_offer` is a two-line corollary of `act_offer_sig` (theories/lang/Safety.v), `soup_par` and `soup_nu` give the disjoint union (theories/soup/SoupCompose.v), and `soup_relabel` (theories/soup/Relabel.v, 50 lines) replaces `LFsoupAt_relabel`. New duplication. OSoupStep.v, OSoupSync.v and OSoupLink.v (1,162 lines) restate the step lemmas of SoupStep.v, SoupSync.v and SoupLink.v over an interface, and nothing imports them.

**H4. Brittle case analyses and computation (audit).** `lfsoup_conf_step`
inverts `istep` with a seven-constructor intro pattern, and `Fobl_ext`,
`FuelE_S_down` and `lffuel_step` destruct α with `[|[o w|o w|o|cd|o b|o
b]|c x|w]`. Any new rule or label breaks all of them. FuelE has no
`Arguments … : simpl never`, so `simpl` or `cbn` near it unfolds `flevels`
and the string-keyed maps until the stack runs out. LFFuelTyped.v steps
threads by `vm_compute` (`fnorm`) at a fixed index (`Hf 80`), and
Fragment.v runs 66 `vm_compute` calls. They are fast (under 2 s) but read
only as computation.
Verdict 2026-12-03 (main d632ff82): partly open. FuelE and `Fobl_ext` are gone, but `istep` is still inverted with full constructor patterns in `lfsoup_step` (theories/soup/SoupRun.v), theories/soup/LFEvents.v and theories/soup/LFRunFacts.v, and `vm_compute` occurs 31 times in 10 example files. No local fix short of an inversion lemma per event in theories/lang/Process.v and its callers.

**H5. Three copies of the step-indexed fixpoint (audit).** `level`,
`levels`, `level_at`, `dummy_level` (LogicalRelation.v), `llevel` and
friends (LiveRelation.v) and `flevel` and friends (LFFuel.v) build the
same "level n from all levels below" construction, each with its own
extensionality lemmas (`Fobl_ext`, `Fdef_ext`, `Vfdef_ext`, `flevels_at`
for fuel). A generic `sfix (F : ∀ n, (nat → X) → X)` with one unfolding
lemma under extensionality serves all three.
Verdict 2026-12-03 (main d632ff82): resolved. One fixpoint `osfix` with `osfix_unfold` (theories/relation/Ord.v) builds the one relation (`MRelA`, Relation.v), and `flevels` and `llevels` are gone.

## I. Generality (audit)

**I1. One per-thread predicate along steps.** `Erel`, `LErel` and FuelE
share a shape. For every step α of the term there is an obligation per
label and a continuation one level down, closed under future worlds. A
generic per-thread predicate (an obligation per label plus a closure)
would carry `down`, extensionality and closure once. The soup is then
generic over any per-thread predicate Q that is preserved by each
participant and stable under renaming for the others. `LFconf_frame` and
`ffr` are that lemma for one Q today.
Verdict 2026-12-03 (main d632ff82): resolved. The one relation at a mode replaces `Erel`, `LErel` and FuelE (theories/relation/Relation.v), and `soup_gen` (theories/soup/State.v) is parametric in the per-thread relation `Erl`.

**I2. One way to get Kripke and renaming closure.** FuelE builds closure
under `wbext` and under renaming into `Fdef` (`∀ W' g π' φ'`), so
`FuelE_rename` and `FuelE_wbext` are four lines each. The live relation
proves renaming invariance after the fact (LiveRenaming.v 388 lines,
LiveJunk.v 664 lines, `LPrel_junk` alone 530). Baking renaming into the
definition of the live relation, as FuelE does, may remove most of both
files. Not checked against the arrow clause, which reads the body's ends.
Verdict 2026-12-03 (main d632ff82): open. Monotonicity in the world holds by definition (Q9), but renaming is still proved after the fact, in theories/relation/MRename.v (811 lines, `ME_step` 230), theories/compat/Rename.v (940) and theories/compat/RenameInd.v (260). No local fix.

**I3. Hand-over costs one, at three levels.** F6 at the fuel clause, the
three soup updates, and the moving branches of `fe_msg`, `fe_spawn` and
`fe_link` in adequacy (the partner end moves from s to j with counter
m − 1). One adequacy lemma "if the partner end moves with its counter
minus one, `fgoal` holds" replaces those branches.
Verdict 2026-12-03 (main d632ff82): resolved at adequacy. The message and choice branches of `lf_fuel` share `kval_tick` (theories/soup/LFAdequacy.v), a link moves no counter, and a spawn keeps it. The rule still appears once per layer, as `fhand` (Counters.v), `khand` (Soup.v) and `hmove` (Relation.v).

**I4. Soups as products of per-thread, pairwise and global parts.**
`LFconf` mixes per-thread fields (`lf_rel`, `lf_bipol`, `lf_ty`,
`lf_closed`), pairwise ones (`lf_disj`, `lf_pair`) and global ones
(`lf_prim`, `lf_sig`, `lf_own`). Stated as three groups, relabelling,
framing and the disjoint union are generic in the per-thread part.
Verdict 2026-12-03 (main d632ff82): partly resolved. `soup_gen` (theories/soup/State.v) is parametric in the per-thread relation, but its fields are not grouped, and `soup_relabel` and `soup_par` are stated at `soup_invk`. A local fix for relabelling states `soup_relabel` over `soup_gen N η Erl` in theories/soup/Relabel.v, whose proof reads the relation only through `sp_rel`.

## J. Readability (audit)

**J1. Stale headers.**
- LiveRelation.v lines 3 to 6 say every channel step costs one "send,
  select, close and link included" and list the free τ steps as "β, new,
  spawn". A link costs nothing since sharp edges 171.
- LFAdequacy.v says that "a link hands the obligation to a peer whose
  budget lies below it ([fuel_step])", the rule option 2 replaced.
- Criterion.v says "Stage 2 instantiates them from the budgeted
  relation". That relation (LFRelation.v) is gone, and adequacy
  instantiates `lf_run_criterion`, not the bounds.
- ThreadProgress.v takes `lock_free` "from [lf_criterion]". It comes from
  `lf_adequacy`.
- Fragment.v presents R2′ and R4′ as the rules and the hand-off graph as
  replacing "the link clause of R2′". The fragment asks `lf_r2h`, the
  hand-off graph and, for sources, the root graph.
- LFSoup.v says that "[pupd] moves π". π is derived (F1).
*Lifted (2026-11-17, lf-h5prep).* LiveRelation.v counts a link among the
free τ steps, ThreadProgress.v takes `lock_free` from `lf_adequacy`, and
Fragment.v is gone. The LFAdequacy.v, Criterion.v and LFSoup.v headers
were already rewritten for link tickets.
Verdict 2026-12-03 (main d632ff82): resolved for the listed headers, which went with their files. Two comments are stale now. theories/lockfree/Fair.v lines 172 to 176 name `[local_progress]`, which does not exist, and theories/static/Contexts.v line 17 cites static/CostTyping.v, which is gone. Both comments fixed on branch algorithmic (2026-12-03), Fair.v now points to `wt` and `lf_local_progress` in lockfree/PAdequacy.v.

**J2. Terminology.** The code says "slot" 53 times (fed slots,
`new_slots`, `ref_slots`, `peer_slots`, `slot_root`) and "payload" 61
times in theories/lockfree, against the decision of 2026-11-07 (fields
σ.κ, never "slot"). B1 and B2 of this file follow the code. `pt_payload`
and `KPay` stand for the field notation `!^{ƛξ}(A).S`, and `pt_shift 1`
(21 times) and `KSucc` for x⁺. Rename together with R2.
*Partly lifted (2026-11-17, lf-h5prep).* Every "slot" was in Fragment.v
and LFFuelTyped.v and went with them. The remaining "payload" mostly
names the value of a message. The field sense survives in the global
names `pt_payload`, `NPayload`, `KPay`, `payload_at` and `payloadv`,
which H4's files use, so their renaming waits for R2.
Verdict 2026-12-03 (main d632ff82): resolved. No "slot" occurs in theories, `pt_payload`, `NPayload`, `KPay` and `payloadv` are gone, and fields are `x · κ` (`pt_field`, theories/types/Points.v). `payload_at` (theories/types/Types.v) names the payload type at its carrier, the message sense.

**J3. Name clashes.**
- π is the per-thread point map in LFFuel.v, the global point map in
  LFSoup.v, a path `list bool` in Fragment.v (`CPar π`, `RPar π`,
  `ty_at π`), and was the placement in the old `LFP`. The same maps are
  π and φ for one thread and P and F for the soup.
- `fact` is the fuel update of an action (LFFuel.v) and the type of world
  facts (`c1_P (g : fact)` in Fragment.v), so LFSoup.v writes
  `LFFuel.fact`. Rename the first to `fuel_act`.
- `csub` twice (F4), `is_rcv` twice (on session types in
  LocalProgress.v, on carriers in Fragment.v), `world_wf` and `wf_world`
  (A14).
- `f2`, `fmsg`, `fpair`, `fsingle` (and `flr`, `flr1` until link tickets)
  name soup updates with
  the prefix f, which elsewhere marks fuel clauses (`fcap`, `fwait`,
  `fhand`).
Verdict 2026-12-03 (main d632ff82): resolved. The fuel π and `LFFuel.fact` are gone, so `fact` is only the world fact of theories/types/Points.v. One `csub` remains, and `is_rcv`, `world_wf`, `wf_world` and the f-prefixed soup updates are gone. The static pair `sworld_wf` and `swf` repeats the clash of A14.

## E. Is it nice?

The idea is small. The order on points rules out circular waiting and, being
well founded, endless chains of waiting. Fuel per obligation rules out
endless postponement and endless hand-over. Ownership and points fixed for
the run make both survive step-indexing. The mechanization carries many
artefacts around that idea (A2, A7, A9, A10, A11, B1 to B9, C1, F1 to F8). For the
paper, present the idea with three definitions (the gate, fuel per
obligation, ownership per run) and keep the artefacts in the appendix or the
artifact description.
Verdict 2026-12-03 (main d632ff82): the artefacts A2, A7 (P and F), A9, A11, B1 to B9, C1, F2 and F5 to F8 are resolved or obsolete. A1, A10, F3, the thread identifiers of A7, F1 in a smaller form and F4 in part remain.
