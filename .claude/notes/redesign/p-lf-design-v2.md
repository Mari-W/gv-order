# P_LF design v2, one process relation with mode

2026-11-28, main at aa6e1742. Write-up only. I read lf-interface-question.md
(P_LF v1), the stage-1 report on branch p-lf (`git show
p-lf:.claude/notes/redesign/p-lf.md`), merged-lr.md, check-lf-as-p.md,
check-lf-forkjoin.md, check-one-rel.md, check-ticket-split.md,
check-per-end-capture.md, check-links-without-tickets.md, lf-sem-example.md,
extensions/liveness.md (the Emanuele-style index on branch liveness),
relation/Relation.v (`q_*`, `mo_*`, `MVbody`, `marg`, `mk_marg`, the `none`
section), relation/Counters.v, relation/Ord.v, relation/ExProp.v,
relation/Readiness.v, compat/Connect.v, ConnectMsg.v, ConnectSendEnv.v,
ConnectExtMsg.v, ConnectCross.v, ConnectLink.v, ConnectP.v, Fusion.v
(header), PTerm.v (header), SemTyped.v, soup/State.v, Soup.v, SoupRun.v,
SoupCompose.v (header, `tkmenv`), LFAdequacy.v (measure, `lp_end`),
LFCompose.v, LFTyped.v, Idle.v, lockfree/Fair.v, Criterion.v,
ThreadProgress.v, TauThread.v, lang/Process.v (`istep`, `event`),
examples/Rejects.v (rx-postpone, rx-delegate), FlagPair.v, ForkJoin.v,
Descent.v, MilnerSched.v, LFController.v, Copycat.v, Forwarder.v,
LFSemSpin.v, LFClientServerSplit.v (headers), paper/4-relation.tex §4.3, and
the papers store entries the notes cite. No paper page was read, so no fact
was recorded. Every argument below is on paper.

## 0. Verdict in one paragraph

Take the orchestrator's design. One process relation P over one interface
type, the `menv` of E, with the mode `cm`. Mode None is today's P
(`Prel := Pm None (mlift Σ)`, `mnone_indep` extended to `MAP`). Mode Some N
adds counter conjuncts to Q-Send, Q-Recv, Q-Link and to the solo link of an
interface end with a restricted end, and two run clauses (L1) (L2) outside
the fixpoint. compat/Connect*.v, Fusion.v and PTerm.v are ported once to the
`menv` interface with `cnt cm` conjuncts, and the deadlock-free theorems
`sem_p_connect`, `sem_p_term`, `Prel_gfuse` become corollaries at mode None.
Four corrections to v1 are needed, the stage-1 report found two of them.
(a) Interface counters and tickets are upper bounds on the real values
(views), never ticked, exact only at arrival. (b) The solo link of an
interface end with a restricted end gets a clause, Q-Link-Mixed, that
lowers the entry's tickets. Without it rx-relink's `refresh` is in P_LF and
P-Connect is unsound. (c) `neglect` excludes ends some thread has its redex
on, and (L2) exempts idle ends. Without the exemption the controller's
client is outside P_LF while P-Term puts it in. (d) Open runs carry a world
trace, and the component's own creation worlds are chosen by a creation
policy (a relation on run prefixes, existential in the relation, universal
over runs that follow it). This is the only quantifier shape under which a
composite run projects to component runs. The soup stays as the engine of
P-Term. Cost 12k to 18k lines, five stop points, every top-level theorem
keeps its statement, `lf_soundness` keeps EM + FC, `lf_p_term` and
`lf_fundamental` gain FC.

## 1. The candidates

### 1.1 Criteria

Generality. Accept everything `lf_sems` accepts (both constructors of the
soup judgment, P-Term from E at mode Some N and P-Connect), plus closed
FlagPair, closed data-bounded fork-join (`fct`, `fib`), LFSemSpin, and
FlagPair-like components where sound.

Principledness. A relation on (W, Σ, T, p), compositional by one P-Connect,
local to the interface, interface entries of the shape the typing uses,
counters read through V as E reads them, no world over internal ends, no
syntactic clause, no semantic premise in a typing rule.

Soundness against the list of section 5. Proof cost. Paper story.

### 1.2 v1-A, a parallel copy of compat/ at mode Some N

Same relation as the recommended design, two codebases. The stage-1 report
measured the sites, 342 in compat/ that touch send and receive bookkeeping,
8706 lines in Connect*.v, Fusion.v, PTerm.v. A copy duplicates all of it
and diverges at every later change. It also inherits v1's four gaps. Not
recommended.

### 1.3 A done generically (recommended)

merged-lr.md made E and V one relation with a mode and kept every
deadlock-free proof through the mode-None equations. The same move for P
needs the interface to be a `menv`, because Q-Send reads the payload in V at
mode Some N at a sub-environment of the interface (`ΨM ⊆ Ψ`, as `mo_send`
reads `mtick ΨM`), and V at mode Some N carries counters and tickets. Once
the interface is a `menv` for both modes, the environment algebra of
compat/ (`send_split`, `recv_ok`, `recv_env`, `recv_back`, `kren`, `sdrop`,
`cut_dual`, `conn`, `dpairs`, `fuse_ok`) is stated once over `menv`. Every
operation but four reads domains only and ports by `mproj`. The four that
read entries (the third clause of `send_split`, the second of `recv_ok`,
`cut_dual`, `dpairs`) compare `mproj` entries for duality and, under
`cnt cm`, ask `tsum_ok N` of the two tickets. The Q clauses are written
once with `cnt cm`, as `mo_*` are. At mode None `cnt` is True, the tickets
of `mlift` are ∞, and `mnone_indep` gives the old equations. One codebase,
one P in the paper with shaded parts, as E and V have now.

What the design does not deliver by itself is the run level. (L1) and (L2)
cannot live inside the step-indexed fixpoint (section 1.6), so P_LF is
`(∀ n. Pm (Some N) n …) ∧ runs`. The mode makes the first conjunct one
relation with P. The second conjunct is lock freedom's own, and at mode None
it is absent. The judgment is one definition over the mode,
`Σ ⊨^{cm}_W p : T := ∀ R models W, kind_cm R → (∀ n. Pm cm n R Ψ T p) ∧ cnt cm (λ N, Runs N R Ψ p)`,
with `kind None = consistent`, `kind (Some N) = ranked`, as conv:lf already
says of P-Term and P-Connect.

### 1.4 B, counters and worlds as run labels chosen by causal strategies

(S) stays at mode None and the hop contract (the counter an end leaves with
is below the counter it arrived with) becomes a run clause with a strategy
that labels sends. Three reasons against. The contract is a per-step
condition between a sender and a receiver, and V at mode Some N is where
that contract already lives (`fle a fm.1`, `fm.2 = mt`), so the LR place
for it is Q-Send meeting Q-Recv on V, not a label. The run-level composition
proof needs the interface to follow `send_split`, `recv_env`, `recv_back`
and `csub` along the run in any case, and with B the counter half of that
bookkeeping is written at the run level where no infrastructure exists,
while with A it is the same `menv` algebra the (S) proof uses. And the paper
loses the shaded P. The one thing B gets right is the quantifier shape for
the component's own creation worlds, which section 3.3 takes over for
worlds alone.

### 1.5 C, the closed judgment `lock_free p ∧ P[κ_L] at ∅`

Subsumed. At Σ = ∅ the recommended P_LF is exactly this (section 3.5), and C
says nothing about components, which is the author's question. It arrives
for free at stop point 3a, before P-Connect exists.

### 1.6 D, liveness by the transfinite index instead of runs

The ordinal index of relation/Ord.v exists for the existential property of
creation choices (relation/ExProp.v, check-transfinite.md), not for
liveness. The liveness branch tried the index as a liveness device and got
exactly τ-convergence and infinitely many channel steps (liveness.md §1),
and its §9 records that lock freedom under a fair scheduler does not follow
and names what is missing, a rank and obligation fuel, both conditions on
the whole configuration or on runs. The obstruction is structural. A
step-indexed clause bounds the number of steps of the thing it indexes. A
pending thread's wait is bounded by the holder's actions (the counter, which
E at mode Some N already indexes per end) and not by the composite's steps,
because weak fairness lets the scheduler delay the holder for any finite
number of composite steps. No ordinal bounds that delay, so the composite
clause has to quantify over runs with the fairness hypothesis. The papers
store records the same point for separation logics, step-indexing is at
odds with liveness (namakonov2026lawyer, p2) and Transfinite Iris's
termination of sequential programs does not extend to blocking concurrency
(namakonov2026lawyer, p24). Lantana's answer is ordinal fuel per obligation
burnt under fair scheduling (lantana2027, README), which is our counter
plus a run-level fairness hypothesis, not an index. Rejected as a
replacement for (L1) (L2). The index stays where it is and does one job in
the new design, it makes the creation policy of section 3.3 total.

### 1.7 Table

| | v1-A copy | A generic | B labels | C closed | D index |
|---|---|---|---|---|---|
| accepts `lf_sems` | yes | yes | yes | closed only | no proof |
| closed FlagPair, fct, fib | yes | yes | yes | yes | no |
| FlagPair-like components | yes | yes | yes | no | no |
| one P, one interface type | no | yes | no | no | no |
| contract in V | yes | yes | no | n/a | n/a |
| sound on section 5 | with 4 fixes | with 4 fixes | unchecked | yes | fails |
| cost | 13k–19k | 12k–18k | ~9k, no infra | 0.3k | n/a |
| paper | two P's | shaded P | labels | nothing new | n/a |

## 2. Why the interface counters are views

This is the point the stage-1 report left open under "(M2) with a link of
two interface ends whose partners are on different sides", and it decides
how the counter half of every compat lemma reads.

Fix a channel with ends o, ō held by two components. Each holder's
interface entry carries (f, m) for its end. Call it the holder's view. Real
counter and real tickets are what the holder's threads read in E at mode
Some N, and P never sees them. The discipline is

    real f ≤ view f,   real m ≤ view m,   view m(o) + view m(ō) ≤ N.

Exactness at arrival. Q-Recv quantifies over every `Ψin` in V, and the
continuation reads the arriving entries at `Ψin`'s values, so an arrived end
has view = real at that moment.

Strict descent at a hop. Q-Send asks the payload in V at some `Ψout` with
`mproj Ψout` the moved entries, `ctr (Ψout o) < view f(o)` for every moved
interface end o, and `tk (Ψout o) ≤ view m(o)`. V at mode Some N fixes
`tk (Ψout o) = m_U` exactly (`fm.2 = mt`) and `a_U ≤ ctr`. The receiver's
view becomes `Ψout`'s values. So the view of a travelling end falls
strictly per hop and the view sum of its channel does not grow.

No ticks. P does not know which thread acts, so it cannot tick the other
ends of the actor. The views stay. Soundness is unaffected because views
are upper bounds and every clause reads them monotonically, Q-Send's bound
is "below the view", `lok` is "counter plus the other end's tickets above
N", a refill after an action sets the view to (m, m). The run-level bound
"the holder acts on o within f(o) actions" is never stated at the
interface. (L2) replaces it, and P-Term proves (L2) with the soup's real
counters.

Links. `lok N φ {o1, o2}` at views, `f(o1) + m(o2) > N ∧ f(o2) + m(o1) > N`.
With view sums at most N, the new partner of each old partner has strictly
fewer tickets than the old one had (`m(ō2) ≤ N − m(o2) < f(o1) ≤ m(o1)`),
which is `sp_tsum` with `lgt_tsum_lt` stated on views. The view sum of the
new channel is below N.

Why views and not reals at the interface. A composite link of a cut end c
with an outer end e (p1 holds both, p2 holds c̄) renames c̄ to e in p2. The
composite's entry for e must then be p2's entry for c̄, whose tickets are
strictly below the old tickets of e. At mode None nothing changes up to ≈
and `q_tau` keeps Σ. At mode Some N the entry must change, so this link is
a clause (section 3.2, Q-Link-Mixed) and its new entry is chosen
existentially, which the composite instantiates with p2's view. Nothing
forces the composite's view of e to equal anything real, only to bound it.

Where `tsum_ok` enters compat/. `cut_dual ΣC ΣD` at mode Some N asks
`tsum_ok N` of the two views of every cut channel, `dpairs` asks it of the
two views of every restricted pair that `fuse_ok` internalizes (the fusion
proof instantiates Q-Link-Mixed's existential with the pair's views), and
the induction invariant of P-Connect carries the view-sum bound across hops
(the receiver's view is at most the sender's) and links (`lok`).
`send_split` and `recv_ok` stay counter-free beyond `mproj`.

P-Term under views. From E at mode Some N at real values and the invariant
real ≤ view, Q-Send takes `Ψout := mtick ΨM_real` (strictly below the real
counter, hence below the view), Q-Recv instantiates O-Recv's universal,
Q-Link's `lok` at views follows from `lok` at reals by monotonicity of
`lgt`, Q-Link-Mixed takes the real tickets of the restricted pair. No
upward-closure lemma of P in the views is needed anywhere I can see. I
list `Pm_cle` in the plan as optional.

## 3. The design

### 3.1 Interface entry

The interface of P is a `menv`, `o ↦ ((S, x), (f, m))`, the type of E's
environment. The judgment reads a typed interface `Σ` with annotations η at
`tkmenv (tenv_ofk η Σ)`, every end at its tickets (counter = tickets), as
`lf_thread` reads a typed thread. At mode None the interface is `mlift Σ`.
`Prel κ n W Σ T p := Pm κ None n W (mlift Σ) T p`.

### 3.2 The safety part, P at mode Some N

`MAP cm W Ψ T p` replaces `MAP W Σ T p` in `marg`. P reads V at mode cm.
Clauses, read in every W1 ⊒ W as today, X the least fixpoint, `Pl` the
levels below, `VN`/`Vl` the value readers at mode cm.

```
P-Stop    pirred p → p = (∅, {v} ⊎ units) ∧ VN W1 Ψ T v           (V at mode cm, Ψ = ∅ at tfree T)
P-Ready   ¬ pirred p → ready_W1 (mproj Ψ, p)
Q-Tau     ev τ, not a mixed link, p'.1 ## chans_of Ψ →
            ∃ W', W ⊑ W' ∧ at_cost (ev_cost ev) W' Ψ T p'
Q-Link-Mixed
          ev = EvSolo i (SLink {o, c}) (PickLink c o), ech c ∈ p.1, Ψ !! o = ((S, x), (f, m)) →
            cnt (∃ m_c m_c' f_c f', tsum_ok N m_c m_c' ∧ f_c ≤ m_c ∧ f' ≤ m_c' ∧
                 lgt N f m_c ∧ lgt N f_c m) ∧
            at_cost (ev_cost ev) W Ψ[o ↦ ((S, x), (f', m_c'))] T p'
          (at mode None the update is the identity on mproj, so this is q_tau)
Q-Send    Ψ !! o = ((S0, x), (f, m)), S0 ≅ !m.U.S, delete o Ψ = Ψv ⊎ Ψr, Θe the restricted ends
          of p in w, send_split (mproj Ψ) (mproj Σe) Θe →
            ∃ Ψout Ψe, mproj Ψout = mproj Ψv ∪ Θe ∧ mproj Ψe = Σe ∧
              cnt (∀ o' ∈ dom Ψv, ctr (Ψout o') < ctr (Ψv o') ∧ tk (Ψout o') ≤ tk (Ψv o')) ∧
              cnt (∀ c ∈ dom Θe, ctr (Ψout c) ≤ tk (Ψout c) ∧
                   (c̄ ∈ dom Ψe → tsum_ok N (tk (Ψout c)) (tk (Ψe c̄)) ∧ ctr (Ψe c̄) ≤ tk (Ψe c̄))) ∧
              at_cost_V κg Ψout (payload_at m U x) w ∧
              at_cost_P κg W (Ψr ∪ Ψe)[o ↦ ((S, x⁺), (m, m))] T p'
Q-Recv    Ψ !! o = ((S0, x), (f, m)), S0 ≅ ?m.U.S →
            ∀ j Ψin, j + κt ≤ n → chans ## p.1 → recv_ok (mproj Ψ[o ↦ (S,x⁺)]) (mproj Ψin) →
              Vl j W Ψin (payload_at m U x) w →
              Pl j W (recv_env Ψ[o ↦ ((S, x⁺), (m, m))] Ψin) T (p'.1 ∪ recv_back …, p'.2)
Q-Close   delete o Ψ.      Q-Select, Q-Branch   Ψ[o ↦ ((S_i, x_i), (m, m))].
Q-Link    both in Ψ, dual on mproj, cnt (lok N (mctr Ψ) os), delete both.
```

`recv_env` and `recv_back` on `menv` filter by domains, so a channel whose
two ends meet in the receiver becomes restricted and both entries leave,
exactly as today. `send_split`'s third clause and `recv_ok`'s second
compare `mproj` entries. Nothing ticks.

### 3.3 Open runs

Configurations are `(C, M)` with thread identifiers, as `config`. The open
LTS is `istep` as it stands, `EvOffer i σ` on free ends (a send extrudes
`sentc σ`), `EvSolo i (SLink os) (PickLink o1 o2)` for a link with at least
one restricted end, `EvSync` and the other `EvSolo` for τ.

An open run of p over Ψ0 at the ranked world R is
`(r, l, Ψ, W) : ℕ → config × option event × menv × world` with
`erase (r 0) = p`, `Ψ 0 = Ψ0`, `W 0 ⊒ R`, every `W k` ranked, `W` nondecreasing,
and at every position one of

- a τ step of `istep` that is not a mixed link, `Ψ (k+1) = Ψ k`, and
  `W (k+1) = W k` unless the step creates a channel, then
  `W (k+1) ∈ A (prefix k)` (the creation policy, below);
- a mixed link, `Ψ (k+1)` the Q-Link-Mixed update with some admissible
  `(f', m_c')`, `W (k+1) = W k`;
- an offer `EvOffer i σ`, `Ψ (k+1)` following σ by the Q clauses of 3.2
  (send with the `Ψout`, `Ψe` the clause names, receive with the arriving
  `Ψin`, close, select, branch, link), and for a receive the environment
  extends the world, `W (k+1) ⊒ W k` ranked, with the input admissible,
  `∀ j. Ψin ∈ V^{W (k+1)}_j⟦payload_at m U x⟧ ∧ recv_ok`, for a send
  `W (k+1) = W k`;
- a stutter at a configuration with no τ step, no mixed link and no enabled
  sync (an offer may stay pending).

A creation policy for p at Ψ0, R is a relation `A : prefix → world → Prop`
that is total (every prefix ending in a creation of p has some
`W' ∈ A prefix`, `W' ⊒ W k`) and valid (for every `W' ∈ A prefix`,
`∀ n. erase (r (k+1)) ∈ Pm (Some N) n W' Ψ (k+1) T`). The run follows A at
its own creations. Existence of a total valid A for a component in (S) is
`exist_prop` at the process level on `q_tau`'s `∃ W'` (EM, FC), the device
soup/SoupRun.v uses for closed runs.

Open weak fairness. A thread continuously enabled for a τ step, a mixed
link or an internal sync eventually takes part. Offers do not count.

Two predicates on a run, for an end o and a position k.

    starve(o, k)   ∀ j ≥ k. o ∈ dom (Ψ j) ∧ (∃ t, redex of t in r j on o) ∧ l j does not act on o
    neglect(o, k)  ∀ j ≥ k. o ∈ dom (Ψ j) ∧ (∀ t, redex of t in r j not on o) ∧ l j does not act on o

"Acts on o" is a sync or offer with subject o, a link with o among its
ends, a send that moves o. A redex on o stays until an event acts on o, so
"o held forever and never acted on" is `∃ k' ≥ k. starve(o, k')` or
`neglect(o, k)`.

### 3.4 The run clauses

`Runs N R Ψ0 p` holds when there is a total valid creation policy A such
that every admissible, open-fair, open-maximal run following A from a
lifting of p satisfies

(L1) if no interface end is starved (`∀ o k. ¬ starve(o, k)`) then every
pending thread eventually takes part in an event.

(L2) for every k and every o with `Ψ k !! o = ((S, y), _)` and `¬ idle S`,
if `neglect(o, k)` then there are o', k', `Ψ k' !! o' = ((S', x), _)` with
`starve(o', k')` and `W k' ⊢ x ≺ ȳ`.

Why the policy is existential and the runs universal. The component's
creations are its choices (`q_tau`'s `∃ W'`), the environment's inputs are
not. In P-Connect the composite's run is projected to the components, and
the projected run of p1 must follow p1's own policy at p1's creations while
p2's creations and the outer inputs are environment extensions for p1. A
universal over all composite-valid traces cannot be projected, because a
composite witness at a p1 creation is not a p1 witness. With policies the
composite's policy is `A1` at p1's creations and `A2` at p2's, both
components read the one trace, and p2's payload mentioning a point p2
created is in V at the trace world, which is the stage-1 gap (4). Classically
the policy is a strategy, but as a relation it needs no choice function in
the definition.

Why idle ends are exempt. An idle end (`idle S`, soup/Idle.v) is never acted
on by its holder and never waited on by its partner, whose protocol is idle
too (`idle_dual`), and no admissible component has a redex on an idle end,
because the offer step exists in the LTS and no Q clause covers it. The
controller's control channel c is held forever at Skip by both loops
(examples/LFController.v). Without the exemption `neglect(c, 0)` holds for
the client component under a serving environment and (L2) demands a starved
end that does not exist, so P-Term would be false. E's `fspare` exempts idle
ends for the same reason.

### 3.5 Judgment, P-Term, P-Connect, adequacy

```
P_LF^{N,R}⟦Ψ ⊢ T⟧ p  :=  (∀ n. p ∈ Pm (Some N) n R Ψ T) ∧ Runs N R Ψ p
Σ ⊩^{N,η}_W p : T    :=  ∀ R. wmodels R W → wranked R → P_LF^{N,R}⟦tkmenv (tenv_ofk η Σ) ⊢ T⟧ p
```

Adequacy (`lf_sems_adequacy`, statement kept). At Σ = ∅ there are no
offers, open runs are the closed runs of lockfree/Fair.v, admissibility and
the starvation hypothesis of (L1) are vacuous, (L2) is vacuous, and (L1) is
`lf_run` for every `wfair` `maximal` run, which is `lock_free p`. Two lines
after `wmodels_exists`.

P-Term (`lf_p_term`, statement kept plus FC). Premises as today. (S) is
`sem_p_term` ported to mode Some N, fed by `lf_thread`. The policy A is the
soup's creation worlds. (L1) and (L2) are soup/LFAdequacy.v run along an
open run of `(C0, {t})`, the soup carried across offer events by a new
soup/SoupOffer.v (a send to the environment removes the moved ends from K
and frees the channels of extruded partners, a receive adds `Ψin` to K at
its counters, close, select and branch update one end, an offer link
removes two). The measure of `lf_run_criterion` gains the case "the holder
of the dual end has its redex on an interface end", which (L1)'s hypothesis
serves. (L2)'s proof is v1 §3.2 with the real counters of K, the holder of
a neglected non-idle o acts at most f(o) − 1 times after k by `fspare`,
`fhand`, `lf_stay`, so some thread holds o forever and pends forever on
some o' at x' ≺ ȳ by `ready_t`, and the chain of internal waits descends in
the ranked trace world and ends at an interface end (a sync would fire by
fairness). The soup's world and the trace world agree because A is the
soup's choice.

P-Connect (`lf_p_connect`, statement kept). (S) is `sem_p_connect` at mode
Some N (the port of section 6). `Runs` by projection and descent. The
policy of the composite is `A1` at p1's creations and `A2` at p2's.
Projection splits M by thread identifiers (`tshift` of soup/LFCompose.v),
the cut interface follows the events by the `menv` operations of 3.2 (a cut
sync is an offer on each side, a cross-cut send extrudes on one side and
imports on the other, `recv_back` internalizes, a mixed link of a cut end
renames and fuses by `Prel_gfuse` at mode Some N), fairness and maximality
project as in v1 §3.3, and admissibility of p1's cut inputs is p2's Q-Send
at the trace world. Three mobility facts on the composite run, at views,
(M1) the partner of a cut end changes sides at most N times (each hop
lowers the view strictly, views are at most N), (M2) it is relinked at most
N times (Q-Link-Mixed lowers the entry's tickets strictly, section 2), (M3)
points are preserved (a hop keeps the point, a link joins x and x̄). The two
descents are v1 §3.3 verbatim with `neglect` in the new sense and
`¬ idle` on the cut end, well-founded on the rank of the cut point in the
trace world (ranks persist along ⊑, `wext_rank`).

## 4. The four corrections to v1, and the stage-1 findings

| | found by | fix |
|---|---|---|
| counters chosen afresh at each send are unsound (rx-delegate split) | stage 1 (2) | `menv` interface, views exact at arrival, Q-Send strictly below the view (section 2) |
| compat/ not generic once entries carry counters | stage 1 (1) | port once to `menv` with `cnt cm`, DF theorems as corollaries at None (section 6) |
| (L2) rejects `close e'` | stage 1 (3) | `neglect` requires no redex on o |
| admissibility at a fixed R fails on fresh-point payloads | stage 1 (4) | trace with a creation policy, inputs admissible at the trace world |
| rx-relink's `refresh` is in v1's (S) | this note | Q-Link-Mixed, the solo link of an interface end with a restricted end is a clause that lowers the entry's tickets. In the Rocq that link is `EvSolo … (PickLink c o)`, hence `ev_tau`, hence `q_tau` in v1, and `q_tau` keeps Σ |
| (L2) rejects the controller's client | this note | idle ends exempt from (L2) |
| (M2) with partners on different sides | stage 1 (risk) | views, section 2. The composite's new entry for e is p2's view of c̄ by Q-Link-Mixed's existential |

## 5. Counterexamples

Every line is on paper against the design of section 3.

| program | whole | as components | clause |
|---|---|---|---|
| rx-delegate | rejected, (L1) at ∅ is lock freedom, `close e'` pends forever | `pass` over {e, x, y} needs `a_x < f` for every arriving `f ≥ a_y`, so `a_x < a_y`; `back` needs `a_y < a_x`; the cut needs one U per channel. Rejected at the cut by (S). Each alone is in P_LF for suitable credits | Q-Send, Q-Recv |
| rx-delegate as pass ∥ back over {e} (stage-1 counterexample) | | the same arithmetic, because the arrival counter is the view and the hop goes strictly below it | Q-Send |
| rx-postpone | rejected, (L1) | `loop` over {a, b}, b non-idle, never a redex on b, environment serves a, `neglect(b, 0)` and nothing starved. Rejected by (L2) without reading a counter | (L2) |
| rx-relink | rejected, (L1) | `refresh` over {w, k}, each round a mixed link of w with a fresh c. Q-Link-Mixed asks `tsum_ok N m_c m_c'` and `lgt N f_w m_c`, so `m_c' < f_w ≤ m_w`, and the entry w continues at tickets `m_c'`. After at most N rounds no choice exists. Rejected by (S) | Q-Link-Mixed |
| rx-chain | rejected, (L1) | `main` is outside E at mode Some N (else `lf_adequacy` would make the closed program lock free), as today | P-Term |
| infinite spawn chain | rejected by the least fixpoint of (S) over cost-0 steps, as today; if it also waits, (L1) | same | (S) |
| Kobayashi–Sangiorgi nocap (kobayashi2010hybrid, p8) | the session rendering is rx-delegate | rejected at the cut by the credit contract of Q-Send meeting Q-Recv. This is the example that shows (L1) ∧ (L2) without (S) is unsound | Q-Send |
| `close e'` over {e'} | | the thread has its redex on e' forever, so `starve(e', 0)`, (L1) vacuous, `neglect(e', 0)` false, (L2) vacuous. Accepted, as P-Term says | fix (c) |
| fresh-point payload (stage-1 gap 4) | | p2's creation is in the composite trace by `A2`, its payload is in V at the trace world, p1's admissibility reads V there | fix (d) |
| FlagPair | accepted, (S) holds (β and syncs) and (L1) is its lock freedom | {A, B} over {f, g} rejected, an admissible environment sends inl to A and inr to B, the two closes deadlock and (L1) fails under a served interface. A alone is in P_LF at R with x ≺ ȳ (`fp_case_E`), B at y ≺ x̄, P-Connect reads both at one R, `fp_unrealizable`. Same shape as P today | (L1), one R |
| fork-join, one round | accepted by P-Term | accepted | |
| fork-join, data-bounded recursion (`fct`, `fib`) | accepted at ∅, (L1) is their lock freedom, (S) holds (every round has a channel step) | as components via P-Term rejected where E rejects (Proposition 7), unchanged | (L1) |
| fork-join, endless (`fjr`) | rejected, not lock free, (L1) at ∅ | | (L1) |
| Milner's scheduler | accepted at ∅ | six components, each typed, P-Term. Directly, A_i under a starved d_i has `neglect(a_i)` and `neglect(c_i)` and `starve(d_i)` at ρ̄ ≺ (ρ·1)‾, ρ̄ ≺ (ρ·2)‾ by `ms_L` | P-Term, (L2) |
| controller #20 | typed at N = 6, P-Term | client over {a, b, c}, c idle and exempt, a and b get a redex every round | fix (c) |
| copycat `fwd o1 o2` | typed, P-Term | over {o1, o2}, while waiting on o1 it holds o2 unacted, `starve(o1)` at x ≺ y‾ if o1 is starved, else o2 gets its redex. Ring rejected, no R, as today | (L2) |
| forwarder `fw`, Q15 dead thunk | typed, P-Term | V exactness unchanged, `dead_thunk_rejected` unchanged | V |
| GuardCex, spin, any force-divergent holder | holding an interface end o, non-idle, forever with no redex on it, `neglect(o)` and nothing starved, rejected by (L2); holding only internal ends with a pending partner, rejected by (L1); holding nothing, accepted and harmless | | (L1), (L2) |
| LFSemSpin | accepted, `lf_p_term_gen` with the hand-made E at mode Some N, then P-Connect, as today | | P-Term |
| SegmentInterleave | not applicable, a creation-facts question of the cfst translation that left the build (SHARP-EDGES 172). P_LF changes no creation clause | | |
| check-ticket-split | not applicable, tickets are per end since 2026-11-21 and a spawn is `q_tau`, the child's view is the parent's | | |
| check-per-end-capture | a closure sent as payload carries its captured ends in `Ψout` with `cabove`/`ccall` of `MVarr`, the hop bound applies to captured ends through `mtick ΨM` | | Q-Send |
| check-links-without-tickets | the `lok` and view-sum discipline of section 2 is `sp_tsum` and `lgt_tsum_lt` stated on views, rx-relink rejected as above, no counter of another holder is lowered | | Q-Link, Q-Link-Mixed |
| offer link on two interface ends never taken | both ends starved, (L1) vacuous, (L2) vacuous, as `pend` counts links | | |

## 6. Rocq plan

### 6.1 What compat/ needs from an entry

Nothing abstract. The port makes the interface `menv` for both modes and
every lemma reads `mproj` where it read the entry. Operations and their
counter half.

| operation | today | on `menv` |
|---|---|---|
| `chans_of`, `sdrop`, `recv_back`, `kren`, `pconn`, `pfree`, `recv_env` | domain only | unchanged shape, `menv` values |
| `send_split`, `recv_ok` | duality of entries | duality of `mproj` entries, no counter clause |
| `cut_dual`, `dpairs` | duality of entries | duality of `mproj` entries ∧ `cnt (tsum_ok N m m')` of the views |
| `conn`, `fuse_ok` | the above | the above |
| `senv_eqv` (≈) | pointwise `seqv` and equal points | pointwise on `mproj`, equal counters and tickets |
| `Pbody`, `Psteps`, `q_*` | counter-free | `mq_*` with `cnt cm`, the counter-free `q_*` stay as the mode-None reading |

Lemmas of the composite proof that gain a counter line. The cross-cut
message (ConnectCross.v, ConnectMsg.v, ConnectSendEnv.v, ConnectExtMsg.v)
threads `Ψout` from Q-Send into Q-Recv and re-splits the cut with views.
The link cases (ConnectLink.v, Fusion.v) instantiate Q-Link-Mixed and
`fuse_ok`'s `tsum_ok` from `lok` and the view-sum invariant. `Prel_conv`
becomes `Pm_conv` on `mproj` with equal counters.

### 6.2 Files and stages

Stage 1, the relation. relation/Relation.v, `MAP cm W Ψ T p`, the clauses
`mq_tau` (with the mixed-link case under `cnt`), `mq_send`, `mq_recv`,
`mq_close`, `mq_select`, `mq_branch`, `mq_link`, `mnone_indep` extended to
`MAP`, `Prel`, `Prel_iff`, `Prel_ind`, `Prel_clauses`, `Prel_0` as theorems
with their statements, ~450 lines. relation/MPClosure.v, `Pm_mono` in the
world, `Pm_down` in the level, `Pm_conv`, exactness of `Ψout` from
`Vm_exact`, optional `Pm_cle`, ~250 lines. Stop point 1. The DF build is
green with compat/, static/, examples/ untouched. Risk low, merged-lr did
this for E.

Stage 2, the port of compat/. In place, one file at a time, each file
generic in cm over `menv`, the DF theorem at the end of the file as a
corollary at None through `mlift` (`mlift (Σ1 ∪ Σ2) = mlift Σ1 ∪ mlift Σ2`,
`conn` on `senv` ↔ `mconn` on `mlift`). Order, Connect.v (751, the
environment algebra), Fusion.v (3026), ConnectSplit.v, ConnectMsg.v,
ConnectSendEnv.v, ConnectExtMsg.v, ConnectCross.v, ConnectLink.v,
ConnectTau.v, ConnectSteps.v, ConnectCtx.v, ConnectRen.v, ConnectExt.v,
ConnectP.v (together 4505), PTerm.v (1200), then relation/Closure.v's P
part and compat/Conv.v's P part. Estimate 6k to 9k lines edited, about 1k
new (corollaries, `tsum_ok` bookkeeping, Q-Link-Mixed cases). Stop point
2a after Connect.v and Fusion.v. If the edit exceeds 1.5 lines per line of
the file, or a proof needs an idea beyond threading `cnt` conjuncts and
views, stop and report. Stop point 2b after ConnectP.v, `sem_p_connect` at
mode Some N. Stop point 2c after PTerm.v.

Stage 3, the run level. lockfree/OpenRun.v, open steps on `istep`, traces,
creation policies, admissibility, open maximality and fairness, `starve`,
`neglect`, `idle` exemption, `Runs`, `P_LF`, ~900 lines. soup/SoupOffer.v,
the soup across an offer event, ~700. soup/LFOpenAdequacy.v, the criterion
with the environment case, (L1) and (L2) for one thread and its children,
the policy from `exist_prop`, ~1.8k, adapting LFAdequacy.v (668) and
Criterion.v (261). relation/PLFConnect.v, projection with `tshift`, the
interface following along the run by the `menv` operations of stage 2,
(M1) to (M3) with the view-sum invariant, the two descents, 2.5k to 3.5k.
soup/LFCompose.v, LFTyped.v, examples/LFSemSpin.v, LFClientServerSplit.v,
CheckAll.v, ~300. Paper §4.3 (def:lf-rel, def:lf-judgment, fig:proc-obl
with shaded parts, the soup to the appendix as the engine of P-Term) and
the map blocks soup, sj-all, th-compose, th-adeq, ~400 lines of TeX and
JSON, not Rocq. Stop point 3a after LFOpenAdequacy.v, P-Term in the new
judgment and `lf_sems_adequacy` in two lines, every closed theorem through
P-Term green, closed FlagPair, `fct`, `fib` enter by (L1). Stop point 3b
after PLFConnect.v.

Total 12k to 18k lines. The stage-1 report's revised figure was 11k to
17k. Nothing here is a week's idea, everything is bookkeeping, except the
projection of composite runs, which is the same bookkeeping at the run
level and the place I would expect to overrun.

### 6.3 Statements

Kept with their statements. `soundness`, `soundness_source`,
`live_soundness`, `lf_soundness` (EM, FC), `lf_soundness_run`,
`lf_soundness_padovani`, `lf_soundness_source`, every `*_lock_free` and
`*_deadlock_free`, `lf_sems_adequacy` (proof two lines),
`lf_connect_adequacy`, `lf_p_connect`, `typed_msem`, `lf_thread`,
`sem_p_connect`, `sem_p_term`, `Prel_gfuse` (now corollaries at mode
None), `Prel_iff`, `Prel_ind`, `Prel_clauses`, `conservative`, every
algorithmic theorem.

Changed. `lf_sems` is `P_LF` at every ranked model (definition). `lf_semk`,
`Soup`, `SoupK`, `soup_gen` leave the judgment and stay as P-Term's engine.
`lf_p_term`, `lf_p_term_gen`, `lf_fundamental` gain `functional_choice`,
because following a run with the soup's choices moves from `lf_adequacy`
into P-Term (`lf_run_state tcs` takes a choice per position, and FC builds
it, as `lf_sems_adequacy` does today). `lf_soundness` already has FC, so no
top-level theorem gains an axiom. Fairness on open runs is a hypothesis on
the quantified runs and needs nothing. `lf_soundness_run` keeps dependent
choice for the existence of a fair run, as today.

### 6.4 Risks

(R1) The edit ratio of stage 2, measured at stop point 2a. (R2) The
projection in PLFConnect.v, the interface following through `send_split`,
`recv_env`, `recv_back`, `csub` along a run, reusing stage 2's lemmas as
functions of the event. (R3) `idle` in (L2) must be `idle` of
types/Types.v, the one `fspare` and `idle_dual` use. (R4) `exist_prop` at
the process level needs the process-level family down-closed in the level,
which is `Pm_down`. (R5) P-Term's soup along an open run reads inputs in V
at the trace world and the soup's world is the trace world by construction
of A, so `soup_inv_mono` is not needed across the two, but SoupOffer.v
must put the environment's extension into `s_W` at a receive. (R6) Whether
`sem_p_connect` at mode Some N needs the view-sum invariant inside `conn`
(I believe yes, as `cut_dual`'s `tsum_ok`) or can derive it per step.

## 7. Paper story

One relation for both properties, P included. fig:proc-obl gains shaded
conjuncts in Q-Send, Q-Recv, Q-Link and the shaded clause Q-Link-Mixed,
as fig:term-rel and fig:value-rel gained theirs. def:lf-rel reads "P at a
finite bound plus two run clauses on the interface", (L1) liveness under a
served interface, (L2) a ranked obligation, if I hold o at y forever and
never serve it, I am starved on an interface end below ȳ. The closed
instance is lock freedom by definition, adequacy is a remark. Composition
is a descent along the cut in the one ranked world both components are
read at, and finite N enters in the mobility of a cut end, a hop lowers its
counter and a link lowers its partner's tickets. The soup moves to the
appendix as the proof of P-Term. The related-work hooks are in the store,
the open problem of a semantic compositional relation for lock freedom
(dosualdo2026logical, p24), the failure of circular assume-guarantee for
liveness and the `nocap` example (kobayashi2010hybrid, p8), layers on
obligations (dosualdo2021tada, p7), obligations smaller than the waiter's
(namakonov2026lawyer, p3), and Padovani's measure (priority, tickets,
depth) over natural priorities (padovani2014deadlock, p7, p15), which (L2)
and the views replace by a rank and a view per interface end.

## 8. Recommendation

Adopt A generically with the four corrections of section 4. Run stages 1
to 3 on branch p-lf with the five stop points of 6.2. Stage 1 first, it is
cheap and makes P one relation with the mode whatever happens later. At
stop point 2a decide on the measured ratio whether the port continues in
place or whether Fusion.v alone is copied. Stop point 3a already delivers
the closed examples that only the relation accepts. Do not take B, it
moves the same bookkeeping to a place without infrastructure and loses the
shaded P. Do not pursue D, the index cannot carry fairness.
