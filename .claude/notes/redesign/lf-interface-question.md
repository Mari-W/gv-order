# Can lock freedom be reasoned about at the interface, as P does for deadlock freedom

2026-11-28, main at 0a691964. Write-up only, no change to the Rocq, the paper
or the map. I read relation/Relation.v (P, its clauses, `send_split`,
`recv_env`, `recv_back`), relation/Readiness.v (`ready_t`, `ready_p`),
relation/Counters.v (`fspare`, `refill`, `fhand`, `lok`), lang/Process.v
(`istep`, `EvOffer`, `p_act_session`, `p_act_link`), lang/Safety.v,
lockfree/Fair.v (`maximal`, `wfair`, `lf_run`, `lock_free`),
lockfree/Criterion.v, lockfree/ThreadProgress.v, soup/State.v, soup/Soup.v,
soup/LFAdequacy.v (the measure `wt`, `fu`, `we`, `lp_end`, `lf_fuel`),
soup/LFCompose.v (`lf_soup_connect`, `lf_p_connect`, `lf_p_term`),
soup/SoupLink.v (header), compat/ConnectP.v, examples/FlagPair.v,
examples/RxChain.v, examples/MilnerSched.v, examples/ForkJoin.v,
examples/LFClientServerSplit.v, paper/4-relation.tex (§4.3 and the
lock-freedom section), proposal.md §2.12 to §2.14 and Q12, check-lf-as-p.md,
check-one-rel.md, merged-lr.md, check-lf-forkjoin.md and the rejects of
.claude/notes/explorer-attic/gen/rejects.js. Every argument below is on
paper. Section 8 lists what was checked and what was not.

## Verdict

The gap is not fundamental. It is liftable with one design, called P_LF
below, at a cost of roughly one P-Connect-sized proof effort and medium to
high risk.

What liveness forces, and what it does not. A pending thread's progress is
a property of the whole infinite suffix of a run, so a relation that is an
invariant on states (P is one, every clause of P reads one step) cannot
state it. It needs either a measure that every step lowers, which is the
soup's route and needs the holder, the point and the pairing of every
internal end (check-lf-as-p.md), or a clause quantified over runs. The
second route keeps internal ends out of the relation. The clause that makes
it compose is a ranked assume-guarantee contract on the interface alone.
"If I hold an interface end at point y forever and never act on it, then I
am waiting forever on an interface end at a point x with x ≺ ȳ that you
never serve." Composition is a descent along the cut in the one ranked
world both components are read at, and the descent uses no internal point,
no internal holder and no internal pairing. Finite N enters exactly where
the author's intuition puts it, in the mobility of a cut end. The credit of
a forwarded end falls by one per hop and the tickets of a relinked partner
fall by at least one per link, so a cut end changes hands or partner at most
N times. Finite N does not break the circularity of a waiting cycle. Two
threads that each wait on the other take no action, so no counter moves. The
cycle is broken by the order on the points, and only the points of cut ends
have to be in the shared world. Internal points are needed only in the proof
of P-Term, where E's readiness supplies them, and never in the relation.

What P_LF gives. On a closed process P_LF is lock freedom (plus P[κ_L] at
∅, exactly as P at ∅ is deadlock freedom plus the clauses of P). FlagPair
closed, recursive fork-join closed and the scheduler closed are in it by
definition. Adequacy is a two-line theorem. P-Term is today's adequacy proof
run on open runs of one thread and its children, with the soup as a proof
device inside the proof. P-Connect is new, a run-level proof by projection
and the descent of section 3.

What it costs. The run-level P-Connect with a dynamic interface (extrusion,
reception that internalizes a channel, links) is the hard part, the same
part that made compat/Connect*.v and Fusion.v large. Section 6 estimates
5k to 9k lines over five to eight new or rewritten files and names the two
places where the paper argument is thinnest.

## 1. Is the gap fundamental

### 1.1 What P reads and why that suffices for deadlock freedom

P reads the interface Σ with points, the labels of the component's steps and
the values a send moves. P-Ready speaks only when the process is stable, and
then only about interface ends. Adequacy at Σ = ∅ is a progress argument on
one stuck state. The waiting chain in a stuck state is finite and lives in
that state, and `sem_p_connect` rebuilds the internal part of the chain from
the two components' readiness at the cut, both read at one world. Nothing
about an internal end has to survive the cut because a stuck state is
analysed where it is.

### 1.2 What lock freedom needs and where the information lives

Lock freedom of a pending thread t on end o at point x is proved today by a
measure that falls at every step of the holder of ō (soup/LFAdequacy.v,
`lf_fuel`, `lf_rank`). Its components are the rank of x, the counter of ō
and the admin measure of the holder. The rank is on t's side of the channel,
the counter on the holder's side. For a cut channel both sides are at the
interface. For an internal channel of a component neither is.

The earlier check (check-lf-as-p.md) concluded that this kills any
interface-only relation, because adequacy at Σ = ∅ must read the three
internal facts. That conclusion holds for a relation of P's shape, an
invariant whose adequacy is a separate theorem. It does not hold once the
relation states the run property itself. Then the three internal facts are
needed only inside the proof that a component satisfies the relation
(P-Term), where E's environment carries them, and composition needs only
what both sides see at the cut.

### 1.3 Circularity and how the shared world breaks it

Plain assume-guarantee for liveness is unsound. Each of two components can be
lock free under the assumption that the other serves every offer, and the
composite can still lock. Kobayashi and Sangiorgi show this with
P1 = ∗a(x).b[x] and P2 = a[c] | ∗b(x).a[x], each robustly deadlock free and
robustly terminating, whose composition is wrongly judged lock free without
their `nocap` condition (kobayashi2010hybrid, p8). In session terms the end c
bounces between the two forever. Namakonov et al. state the general point,
rely-guarantee is not generally sound for liveness, citing Abadi and Lamport
1995 (namakonov2026lawyer, p2).

The standard repair is a well-founded order on obligations. TaDA Live gives
each obligation a layer and lets a thread assume an obligation live only if
every obligation it holds is at a higher layer (dosualdo2021tada, p7).
Kobayashi's deadlock-freedom system has the same shape in rule A, an
obligation of level n is fulfilled using only capabilities of level below n
(kobayashi2006new, p5). Padovani's lock-freedom system restricts priorities
to naturals for the same reason and proves lock freedom by induction on the
measure (priority, tickets, depth) (padovani2014deadlock, p7 and p15).

In our setting the order is the ranked world R. Two components of P-Connect
are already read at every ranked R that models the join (`lf_sems`,
soup/LFCompose.v), so the cut points of both are ordered by one
well-founded relation. That is all the descent of section 3 uses.

### 1.4 What finite N does and does not do

A counter moves only on an action of its holder, so bounded counters bound
how long a holder postpones an end, how often an end is forwarded and how
often a partner is relinked. They do not bound a wait. In a cycle of two
pending threads no action happens. So "a high enough counter and the
argument unfolds" is right for mobility and wrong for cyclic waiting. The
cyclic part needs an order, and the order needs to cover only the cut points
of the two components (plus, inside P-Term, the points of one thread's
environment, which E has anyway).

The author's second sentence, "I would not say you need to order everything
and put everything into the world", is right for the relation and wrong for
the proof of P-Term. A component proven by P-Term is one thread with its
spawned children, and the proof orders their ends in E's world. A component
proven directly (a closed FlagPair, a closed recursive fork-join) orders
nothing.

## 2. The candidate P_LF

### 2.1 Open runs

The open LTS exists. `istep` has `EvOffer i σ` for a session action on a
free end (`p_act_session`, with `subjs σ ## C`, a send extruding `sentc σ`)
and `EvSolo i (SLink …) (PickLink o1 o2)` for a link with a restricted
channel. An open configuration is q = (C, M) with an interface Σ, the ends
held in M whose channel is not in C, each at S_x^{a,m} (session type with
its annotations, point, credit and tickets).

An open run is r : ℕ → config, l : ℕ → option event, Σ : ℕ → senv with

- every position a τ step, a sync, a solo link, an offer event, or a
  stutter at a configuration with no τ step and no enabled sync
  (open maximality, offers may stay pending),
- the interface following the events as P's clauses do (Q-Send with
  `send_split`, Q-Recv with `recv_env` and `recv_back`, Q-Link, Q-Close),
- admissible inputs. At `EvOffer i (SRecv o w)` the value w is in
  V^{R}_j⟦Θ2 ⊢ U⟧ at mode Some N for every index j, with `recv_ok`, where
  the arriving ends carry the credit and tickets their type says and the
  component is read for every counter at least that credit. This is P's
  Q-Recv quantification, so the clauses of P apply along the run.
- open weak fairness. A thread continuously enabled for a τ step, a solo
  link or an internal sync eventually takes part. An offer does not count
  as enabled, because the environment takes it.

Two predicates on an open run, for an end o and a position k.

    starve(o, k)   ∀ j ≥ k.  o ∈ Σ_j, some thread of r j has its redex on o,
                             and the event at j does not act on o
    neglect(o, k)  ∀ j ≥ k.  o ∈ Σ_j, and the event at j does not act on o

"Acts on o" covers a sync or offer with subject o, a link with o among its
ends and a send that moves o. A link is an action on both its ends. A send
that moves o removes o from Σ, so `neglect` fails from then on.

### 2.2 The relation

p ∈ P_LF^{N,R}⟦Σ ⊢ T⟧ holds when

(S) p ∈ P[κ_L, Some N]^{R}_n⟦Σ ⊢ T⟧ for every n. This is P at κ_L with the
    interface read at mode Some N, the shaded Σ of check-lf-as-p.md §1
    without its per-thread conjunct and without ticks. Its annotation
    clauses are

      Q-Send    the payload ends leave with a counter f such that
                f − 1 ≥ credit of the payload type. For an end the
                component created, f and the tickets of the pair are chosen
                here (∃ f ≤ m, m + m′ ≤ N), the staying partner enters Σ at
                its tickets m′. For an end that arrived, f is the counter it
                arrived with.
      Q-Recv    as today, for every arriving counter at least the credit.
      Q-Link    `lok` on the two linked ends with the tickets of the
                interface entries. For a link of an interface end with a
                restricted end, the tickets of the restricted pair are
                chosen (m + m′ ≤ N) and the partner enters Σ at m′.
      Q-Tau, Q-Close, Q-Select, Q-Branch   as today.

    No clause ticks a counter. Section 3 shows ticks are not needed in the
    relation.

(L1) Internal liveness. For every admissible, open-fair, open-maximal run
    from a lifting of p, if no interface end is starved (∀ o k. ¬starve(o,k))
    then every pending thread eventually takes part in an event.

(L2) Ranked obligation. For every such run, every k and every o with
    Σ_k(o) = S_y^{a,m}, if neglect(o, k) then there are o′, k′ and
    Σ_{k′}(o′) = S′_x^{a′,m′} with R ⊢ x ≺ ȳ and starve(o′, k′).

The judgment mirrors `lf_sems`. Σ ⊩^N_W p : T iff for every ranked R that
models W, p ∈ P_LF^{N,R}⟦Σ ⊢ T⟧.

At Σ = ∅, (L1) is `lock_free p` by definition (the assumption is vacuous,
open runs are closed runs) and (L2) is vacuous. So the closed judgment is
P[κ_L] at ∅ and lock freedom, the mirror of P at ∅.

### 2.3 What the relation reads

Σ with its static annotations, the ranked world R, the labels of steps, the
values a send or spawn moves, and thread identities only through `pend` and
fairness, as `lock_free` reads them today. No internal point, no internal
holder, no internal pairing, no counter of a held end. The counters of E at
mode Some N are a proof device of P-Term.

## 3. The three proofs

### 3.1 Adequacy at Σ = ∅

p ∈ P_LF^{N,R}⟦∅ ⊢ T⟧ ⇒ lock_free p. Unfold (L1) at Σ = ∅. Two lines.
`lf_sems_adequacy` keeps its statement.

### 3.2 P-Term, a thread in E at mode Some N is in P_LF

Premises as `lf_p_term` today (t ∈ E[κ_L, Some N]^{R}_n⟦Σ ∪ Θ_B ⊢ T⟧ at
every n, Θ_B the restricted pairs of C0 at their tickets, ranked R).

(S) is `sem_p_term` at κ_L plus the annotation clauses, which O-Send
(`hand`, f − 1 ≥ credit), O-New (m1 + m2 ≤ N) and O-Link (`lok`) of mode
Some N supply directly.

(L1) and (L2) are soup/LFAdequacy.v generalized to open runs. Along an
admissible open run of (C0, {t}) the component is a soup with the interface
Σ_k at position k. `lf_soup_term` gives the state at position 0,
soup/SoupStep.v and SoupSync.v carry it over τ steps and internal syncs,
and a new file carries it over offer events (a send to the environment
removes the moved ends from K and the extruded partners stay with their
channel now free, a receive adds Θ2 at the counters the environment chose,
which O-Recv covers for every counter at least the credit, a close, select
or branch offer updates one end, an offer link removes two). The measure of
`lf_run_criterion` gets one more case. The dependency `wt` of a pending
thread either reaches an enabled thread, as `lp_end` shows by well-founded
induction on the point, or reaches a thread whose redex is on an interface
end. Under the assumption of (L1) that thread is eventually served, and
its step lowers the counter of the dual end it holds exactly as an internal
step does (`lf_fuel`), so the induction on (rank, counter, admin measure)
closes. For (L2), the holder s of a neglected o at point y acts at most
f(o) − 1 times after k (every action ticks f(o), `fspare` keeps it at 1 or
more, a hand-over inside the component passes it on with one unit less and
is bounded by the same counter, a spawn passes it at the same counter and
is bounded by the least fixpoint). So some thread s′ holds o forever and is
pending forever on some o′ at x′, and `ready_t` gives x′ ≺ ȳ. If o′ is
internal, its holder is in the same position (bounded actions, then pending
forever on o″ at x″ ≺ x̄′, and x″ ≺ ȳ by transitivity), and the chain
descends in ≺_R, so it ends. It cannot end at an enabled sync (weak fairness
would fire it), so it ends at a thread pending forever on an interface end
at a point below ȳ, which is `starve`. This is the one place where the
points, holders and pairing of internal ends are read, and they are read
from the soup that the proof builds, not from the relation.

### 3.3 P-Connect, the descent along the cut

Statement as `lf_p_connect` today. p1 ∈ P_LF at Σ1 ∪ ΣC in R, p2 ∈ P_LF at
Σ2 ∪ Σ̄C in R, pfree ΣC, fits_N(ΣC), the channel premises of `p_connect`.
Then p1 ∥_{ΣC} p2 ∈ P_LF at Σ1 ∪ Σ2 in R.

(S) is `sem_p_connect` at κ_L with the annotation clauses, which is the
part check-lf-as-p.md §3 already judged to go through (the cut ends carry
their annotations in both interfaces, Q-Send and Q-Recv across the cut meet
on the payload credit, `fits_N` is the ticket sum that becomes internal).
Without ticks there is no counter update to carry across the cut, only the
choice of counters for extruded ends, which the proof takes from the
sender's side as `ConnectExtMsg` takes Θ2 from the sender's Θe.

Projection. An open run ρ of the composite projects to open runs ρ1, ρ2 of
the components by splitting M by the thread identifiers of each side, with
the cut interface following the events (a cut sync is an offer event on
each side, a send across the cut extrudes on one side and imports on the
other, `recv_back` makes a channel internal to the receiving side when the
partner of an arriving end is already there, a link of a cut end on one
side renames the partner on the other, `csub`). Open fairness projects
because a thread enabled in ρi is enabled in ρ. Open maximality projects
because a τ step or a sync of a component is a step of the composite.
Admissibility of ρ1's inputs at the cut comes from (S) of p2, the Q-Send
clause puts the payload in V at every index with its credit.

Three mobility lemmas on the composite run, for a cut end c whose partner
is outside the component that holds c. Call the partner's holder side the
"server side" of c.

  (M1) The partner changes sides at most N times. A hop is a send across
       the cut, which leaves with f − 1 ≥ credit and arrives at that
       counter, so the counter strictly falls and is bounded by N.
  (M2) The partner is relinked at most N times. A link of the partner d̄
       (tickets m_d, with m_c + m_d ≤ N by `fits_N` or its invariant) with
       an end e of tickets m_e, partner ē of tickets m_ē, m_e + m_ē ≤ N,
       obeys `lok`, f(d̄) + m_e > N, so m_ē ≤ N − m_e < f(d̄) ≤ m_d. The
       new partner has strictly fewer tickets.
  (M3) Points are preserved. A hop keeps the point of the moved end. A
       link joins ends at x and x̄ (`q_link`), so the new partner sits at
       the old partner's point.

By (M1) and (M2), lexicographically (tickets, counter), the partner of a
cut end c is eventually fixed, on one side, forever. Call that side's
component the final server of c.

(L1) for the composite. Take an admissible, open-fair, open-maximal run ρ of
the composite with no outer end starved, and suppose thread u (say in p1)
pends forever from k. If ρ1 starves no cut end, (L1) of p1 makes u step,
contradiction. So p1 starves some cut end c at point x_c. By well-founded
induction on x_c in ≺_R. The final server of c is p2 or the outer
environment. If outer, the composite starves c at its outer interface,
contradiction with the assumption. If p2, then from the position where the
partner c̄ is fixed, p2 neglects c̄ (a sync on it would serve u, a hop or a
link is excluded by finality). c̄ sits at x̄_c by (M3). (L2) of p2 gives a cut
or outer end c2 at x2 ≺ (x̄_c)‾ = x_c starved by p2. If c2 is outer, the
composite starves it, contradiction. If c2 is a cut end, p1 is its final
server or outer is, and the induction hypothesis at x2 closes the case.

(L2) for the composite. Suppose the composite neglects an outer end e at
point y from k. e sits in p1 or p2 at each position and changes sides
finitely often by (M1), so from some k′ one side, say p1, neglects e. (L2)
of p1 gives e1 at x1 ≺ ȳ starved by p1. If e1 is outer, done. If e1 is a cut
end, its final server is p2 or outer. Outer gives starve(e1) for the
composite, done. p2 neglects ē1 at x̄1, (L2) of p2 gives e2 at x2 ≺ x1,
and the descent in ≺_R ends at an outer end at a point below ȳ.

Where internal ends appear in this proof. Nowhere. The descent walks cut
ends only, and every rank it compares is a cut point in R.

Where ticks would have appeared. The composite argument never needs "the
holder of c̄ acts on c̄ within f(c̄) actions". (L2) of the server side
replaces it, and (L2) is proved inside each component (P-Term) with that
component's own counters. So the interface carries credits and tickets, the
static annotations, and no run-time counter of a held end.

Why (L2) alone is not enough and the credit contract is needed. With (L1)
and (L2) and no annotation clauses, `pass` and `back` of rx-delegate are
each in the relation and compose. The bouncing of e is finite only because
each hop lowers its counter against a credit both sides agree on at the cut.
This is the `nocap` lesson of kobayashi2010hybrid (p8) in our terms, and the
reason the cut needs `fits_N` and equal payload credits, which P-Connect's
pfree and dual premise already give.

## 4. Checks

FlagPair. Closed, deadlock free, lock free by the run argument of its
header. In P_LF at ∅ by definition, because P[κ_L] at ∅ holds (every step is
a β or a sync, the least fixpoint over cost-0 steps closes) and (L1) is lock
freedom. Accepted. The component {A, B} at {f, g} is rejected, as P rejects
it today, because an admissible environment sends inl to A and inr to B
and the two closes deadlock, which violates (L1) under a served interface.
A and B separately are each in P_LF at one R (`fp_case_E`), and P-Connect at
the cut {a, b} needs one R with x ≺ ȳ and y ≺ x̄, which `fp_unrealizable`
excludes. So the relation accepts the whole and rejects the composition of
the parts, which is the same shape as P today and is what the author asked
for.

rx-delegate. Closed, not lock free, outside P_LF by (L1). As components,
{pass, closer} at {x, y} violates (L1) in the run where the environment
bounces e back with counter at least the credit of y's payload, which is
admissible. pass alone is in P_LF when the payload credit of x is below that
of y, back alone when the payload credit of y′ is below that of x′, and the
cut needs x, x′ and y, y′ dual with equal credits, so no annotation fits
both. Rejected at the cut, by the same arithmetic the typing uses.

rx-postpone. Closed, not lock free, outside P_LF. The component `loop` at
{a, b} violates (L2) in the run where the environment serves every send on
a, because it neglects b and starves nothing. Rejected without reading a
counter.

rx-relink. Closed, not lock free, outside P_LF. The component `refresh` at
{w, k} satisfies (L1) and (L2) (it acts on every end it holds). It fails
Q-Link of (S) at the second link. The first link of w with the fresh c picks
m_c + m_{c′} ≤ N with f(w) + m_c > N, so m_{c′} < f(w) ≤ m_w. The next round
links c′ with a fresh c2 and needs f(c′) + m_{c2} > N with f(c′) ≤ m_{c′},
and after at most N rounds no choice exists. Rejected by the ticket clause
of the interface, which is the clause the typing's E-Link reflects.

rx-chain. Closed, not lock free, outside P_LF. As P-Term, main is outside E
at mode Some N semantically, because `lf_soup_term` and `lf_adequacy` would
otherwise make the closed program lock free. Unchanged.

Infinite spawn chain. Outside P[κ_L] by its least fixpoint over cost-0
steps, as today (check-lf-as-p.md §2). If the chain also waits, (L1)
rejects it as well.

Fork-join. The one-round worker is in P_LF by P-Term. The recursive worker
closed is lock free (its recursion stops) and is in P_LF at ∅ by definition,
while the soup needs a ranked world for an infinite descending family
(check-lf-forkjoin.md). As a component via P-Term it needs E at a ranked R
and is rejected where E rejects it, unchanged.

Milner's scheduler. Closed, in P_LF at ∅ by definition. As six components
via P-Term and P-Connect at the ranked world of `ms_wf_new`, each agent
satisfies (L2) because it waits on d_i at a point below the duals of a_i and
c_i, which is the order of the Dardha and Gay priorities the header lists.

Kobayashi and Sangiorgi's nocap example. The session rendering is
rx-delegate. Rejected at the cut by the credit contract. This is the example
that shows (L1) plus (L2) without (S) would be unsound.

Not checked against the candidate. The controller #20 (idle end across an
unbounded loop), the copycat and the forwarder, GuardCex, SegmentInterleave,
check-ticket-split.md, check-per-end-capture.md, check-links-without-tickets.md.
The first three are accepted by E today and so by P-Term, which only weakens
the conclusion. The checks on links without tickets stay relevant because
Q-Link keeps `lok`, and I did not rerun them.

## 5. Related work

Every fact below is in the papers store with the anchor given. No new page
was read for this note, so nothing new was recorded.

Padovani proves lock freedom of the linear π-calculus by induction on the
measure (priority, tickets, depth) of the pending channel, with priorities
restricted to naturals so that the measure is well founded, and with tickets
bounding delegation (padovani2014deadlock, p7, p8, p15). The proof is a
whole-process induction through subject reduction, not a composition of
semantic components. His 2013 session system carries priorities per action
and defines progress by reachability (padovani2013lock, p1, p4).

Kobayashi's lock-freedom types guarantee eventual success under strong
fairness, per annotated action, and cannot type the non-tail factorial
(kobayashi2002type, p8, p10, p32). His deadlock-freedom types carry an
obligation and a capability level per action with rule A, an obligation of
level n is fulfilled using capabilities below n (kobayashi2006new, p5),
which is the interface contract (L2) in a static form. The hybrid system of
Kobayashi and Sangiorgi derives lock freedom from robust deadlock freedom,
robust termination and `nocap`, and shows that dropping `nocap` makes
circular assume-guarantee unsound (kobayashi2010hybrid, p8).

PGV proves deadlock freedom by a smallest-priority argument and no
lock-freedom theorem (kokke2021prioritise, p24). Connectivity graphs prove
deadlock freedom by waiting induction over an acyclic graph, and acyclicity
of the whole topology is the invariant (jacobs2022connectivity, p1, p18).
D'Osualdo et al. give a compositional logical relation for deadlock freedom
whose only topological restriction is at the external interface
(dosualdo2026logical, p14), and name "a semantic and compositional logical
relation to prove liveness properties like lock freedom" as an open problem
(p24). P_LF is one answer in the binary setting.

For liveness in separation logics, TaDA Live breaks circular liveness
assumptions by layers on obligations (dosualdo2021tada, p7). Lawyer notes
that rely-guarantee is not generally sound for liveness, after Abadi and
Lamport 1995, and that step-indexing is at odds with liveness
(namakonov2026lawyer, p2), and lets a thread wait only on obligations
smaller than the ones it holds (p3, p10). Lantana burns ordinal fuel of
every obligation in a thread's tree at each step under fair scheduling
(lantana2027, README). All three are shared-memory logics. Van Glabbeek et
al. classify the fairness assumptions under which session typing is
complete for lock freedom (glabbeek2021assuming, abstract). Lange et al.
decide bounded liveness of fenced Go behavioural types by model checking,
not compositionally (lange2016fencing, p1, p8).

## 6. Cost

Statements kept. `lf_soundness`, `lf_soundness_run`,
`lf_soundness_padovani`, `lf_soundness_source`, every `*_lock_free`,
`lf_sems_adequacy` (its proof becomes two lines), `lf_p_term` and
`lf_p_connect` in shape with P_LF in the conclusion, `typed_msem`,
`lf_thread`.

Statements changed. `lf_sems`, `lf_semk`, `Soup`, `SoupK` leave the
judgment and stay as the engine of P-Term. `lf_fundamental` concludes P_LF.
`lf_thread_progress` needs `no_tau_divergence` and `links_restricted` from
(S) and E rather than from the soup, which is a small re-derivation.

Files.

- relation/Relation.v. P at mode Some N. The `MAP` argument gains the mode,
  Q-Send, Q-Recv and Q-Link gain the `cnt` conjuncts of section 2.2, and
  `mnone_indep` extends to P so that `Prel_iff` and the DF proofs are
  untouched, as merged-lr.md did for E. About 300 lines.
- compat/Connect*.v, Fusion.v. P-Connect at mode Some N. The counter-free
  reading is a theorem about mode None, as for E. The question is whether
  the 4500 lines of Connect*.v and 3026 of Fusion.v are generic enough in
  the clause bodies to take the `cnt` conjuncts, or whether mode Some N
  needs its own copy as E did (MRules.v, MFund.v). I did not check. This
  is the largest uncertainty, between 500 and 5000 lines.
- lockfree/OpenRun.v, new. Open runs, admissibility, `starve`, `neglect`,
  open fairness and maximality, P_LF. About 400 lines.
- soup/SoupOffer.v, new. The soup along an offer event. About 500 lines.
- soup/LFOpenAdequacy.v, new, replacing the closed proof of LFAdequacy.v.
  The criterion with the environment case and the proofs of (L1) and (L2).
  About 1200 lines, adapting LFAdequacy.v (668) and Criterion.v (261).
- relation/PLFConnect.v, new. Projection of composite runs, (M1) to (M3),
  the two descents. About 1500 lines. The dynamic interface bookkeeping
  through `send_split`, `recv_env`, `recv_back` and `csub` is where the
  effort of compat/Connect*.v came from, and it returns here at the run
  level.
- soup/LFCompose.v, LFTyped.v, CheckAll.v, the paper's §4.3 lock-freedom
  subsection and def:lf-rel, def:lf-judgment, the map blocks soup, sj-all,
  th-compose, th-adeq.

Total 5k to 9k lines, depending on Connect*.v. Excluded middle and
functional choice stay where they are (P-Term through `exist_prop`, and the
classical case split "starved forever or not" in both descents).

Risk. Medium to high. The two places where the paper argument is thinnest
are (M2) with a link of two interface ends whose partners are on different
sides (the composite's outer interface entry is renamed by `csub` and the
fusion lemmas of compat/Fusion.v have to be re-proved for mode Some N), and
the projection of open maximality when a component has a pending offer link
on two free ends (I take an offer link to fire without the environment,
because in the composite it is a solo step on a restricted channel, and the
open LTS has to be defined that way). Neither looks like a counterexample,
both look like a week each.

## 7. Recommendation

Adopt P_LF as the lock-free judgment if the author wants components to be
reasoned about at the interface. It is the semantic lock-free relation the
field has not had, the closed case is lock freedom by definition, FlagPair
and the closed recursive fork-join enter, and the descent along the cut is
a clean story for the paper. The soup stays as the proof engine of P-Term
and leaves the definitions.

Do it in two stages, both on a branch. Stage one is relation-level, P at
mode Some N and its P-Connect, which is the uncertain cost. If Connect*.v
is not generic in the mode, stop and decide whether a copy is acceptable.
Stage two is the run level, OpenRun, SoupOffer, LFOpenAdequacy and
PLFConnect, in that order, with P-Term before P-Connect because P-Term
reuses today's proofs.

A zero-cost partial step that the author can take now is to state the
closed lock-free judgment as `lock_free p ∧ P[κ_L] at ∅` and keep the soup
only for components. It admits closed FlagPair and closed recursive
fork-join and changes no composition theorem, but it does not answer the
question about components, which is where the author's objection sits.

## 8. What was checked and what was not

Checked on paper. The descent of section 3.3 in both directions, the three
mobility lemmas, P-Term's generalization of the measure, and the examples of
section 4 as listed. The claim that no tick is needed in the relation, by
tracing every use of a counter in the composite argument.

Not checked. Whether compat/Connect*.v and Fusion.v are generic in the mode
(section 6). The exact open LTS for offer links on two free ends. The
controller, copycat, forwarder, GuardCex and SegmentInterleave against the
candidate. Whether `lf_thread_progress` re-derives `no_tau_divergence` from
(S) alone, which needs the least fixpoint over cost-0 steps to exclude a
τ-divergent thread that is never pending. The paper argument for (M1) when
the moved end is a partner that was already fixed by (M2), which I take as
the lexicographic measure (tickets, counter) and did not spell out.
