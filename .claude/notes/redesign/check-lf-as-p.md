# Design check, the lock-free relation as P plus shaded components

2026-11-27, branch lf-as-p at 0bafb502. Write-up only, no change to the Rocq,
the paper or the map. I read theories/relation/Relation.v (P, its clauses and
obligations), relation/Readiness.v (`ready_p`, `ready_t`),
relation/Adequacy.v (`sem_ptyped`), soup/State.v, soup/Soup.v,
soup/LFAdequacy.v (header and measure), soup/LFCompose.v (`lf_sems`,
`lf_p_connect`), soup/LFTyped.v, fuel/Fuel.v (obligations F-Send, F-Recv,
F-Link, `Vty` at a session type), compat/ConnectP.v (`sem_p_connect`),
static/FundamentalProc.v, types/Worlds.v (`wranked`, `wstrict`), proposal.md
§2.12 to §2.14 and Q12, and paper/4-relation.tex, paper/5-lock-freedom.tex.
Every argument below is on paper.

## Verdict

Stop after stage 1. The target design does not give adequacy. A relation
that shades only the interface entries and adds a FuelE conjunct per thread
to the step clause accepts two closed processes that are not lock free,
rx-delegate and rx-chain (section 2). The crux is that P at Σ = ∅ knows no
internal end. Lock-freedom adequacy reads three facts about every internal
end, and none of them reaches P on a closed process.

1. Its holder, so that a waiting thread has a unique thread it waits on
   (`wt` in soup/LFAdequacy.v).
2. Its point in the ranked world, so that waiting descends in ≺_W
   (the rank `we` and the readiness of each thread, `ready_t`).
3. The pairing of the two ends of the channel, dual protocols with equal
   credits (`sp_pdual`) and tickets of sum at most N (`sp_tsum`), so that
   the counter of an end that travels between threads falls
   (the measure `fu`, `lgt_tsum_lt`).

P carries an end only while it is in the interface. P-Connect is a theorem
whose conclusion forgets the cut ends, so any shading that lives on
interface entries is gone once the cut closes the process. A per-thread
conjunct can restore the three facts only if it decomposes the process into
threads under one ownership map of all ends, internal ones included. That
decomposition is the soup. So "shaded P at Σ = ∅ implies a soup state" holds
only for a shaded P that already contains the soup.

## 1. The shaded P as asked, as a diff against P

P[κ] at level α in W over Σ (Relation.v, `Pclauses`, `Pobl`).

```
  components   W  α  Σ : end ↦ S_x                          T
+ components   Σ : end ↦ S_x^{f,m}        (counter f, tickets m per interface end)
  P-Stop       pirred p → p = (∅, {v} ⊎ units), v ∈ V⟦Σ ⊢ T⟧
  P-Ready      ¬ pirred p → ready_W(Σ, p)
  P-Step       per event, the obligation q_* at the cost of the event
+ P-Step       per thread t of p', ∃ Π_t φ_t. p'(t) ∈ F^N_α'⟦thread ▷ ∞⟧(Π_t, φ_t)
+ Q-Send       the subject o refills, f(o) := m(o), the other interface ends
               of the sender tick, the payload ends leave with f − 1 ≥ credit
+ Q-Recv       the subject o refills, the arriving ends carry f ≥ credit
+ Q-Close      as Q-Send without payload
+ Q-Select/Q-Branch  the subject refills
+ Q-Link       lok on the two linked interface ends, no counter changes
  q_tau        keeps Σ
+ q_tau        keeps the counters of Σ (an internal step of the process
               touches no interface end)
```

`Π_t` and `φ_t` must cover the internal ends of thread t as well, because
FuelE reads every end a thread holds. P has no source for them, so the
conjunct chooses them per state and per index.

## 2. Adequacy fails for this shaded P

At Σ = ∅ every `+` line on interface entries is vacuous. What remains is
P[κ_L] plus "each thread is in FuelE at protocols and counters chosen for it
alone". Two closed processes from .claude/notes/explorer-attic/gen/rejects.js
satisfy this and are not lock free.

**rx-delegate.** `pass` sends e on x and receives it back on y, `back` does
the converse, the thread `close e′` waits forever. The process never gets
stuck and every round is a session action, so it is in P[κ_L] at every
index. FuelE asks a sender `f(e) − 1 ≥ a` for the credit a of the payload in
its own protocol (F-Send, `fhand`, `Vty` at `TSess`), and gives a receiver
every counter `f ≥ a′` for the credit a′ of its own protocol (F-Recv). With
protocols chosen per thread, `pass` takes `a_x = 0, a_y = 1` and `back`
takes `a_x′ = 1, a_y′ = 0`. Both meet FuelE at every index. Paired
protocols, `a_x = a_x′` and `a_y = a_y′`, give `a_y − 1 ≥ a_x` and
`a_x − 1 ≥ a_y`, a contradiction. The pairing is a fact about the internal
channels x and y, item 3 of the verdict.

**rx-chain.** Each `grow` thread creates c below the point of w, spawns a
child on c′, and waits on c. Each round has a session action, nothing gets
stuck, and FuelE holds per thread. The program is rejected only because the
points of the internal ends c descend forever in a ranked world (E-New,
`wf_new`). P at Σ = ∅ reads no point of an internal end, item 2.

The other cases behave as expected. rx-postpone and rx-relink fail FuelE of
one thread alone (the loop ticks b past 0, the tickets of the relinked end
fall strictly each round), so the per-thread conjunct rejects them. The
infinite spawn chain fails the least fixpoint of P[κ_L] over its cost-0
steps. Fork-join stays accepted. So the gap is exactly the cross-thread
facts.

A variant that pairs the protocols of the two holders of an internal channel
inside the step clause needs a holder for each internal end, item 1. With
holders, points and pairing added as shaded components, the component is
K of today's soup, and P's own clauses add nothing that adequacy reads
(`lf_adequacy_soup` reads the soup alone since Q12).

The converse direction holds per thread. Each thread of a soup is in
E[κ_L], so P-Term puts the one-thread process in P[κ_L]. That the whole
soup is in P[κ_L] is not proved in Rocq. Before Q12 the process conjunct
came from the typing derivation through the live P-Connect, not from the
soup.

## 3. Composition

For the shaded P of section 1 composition goes through as a copy of
`sem_p_connect`. The cut ends carry their counters in both components'
interfaces, Q-Send and Q-Recv across the cut meet as in the DF proof, and
the side condition tk(o) + tk(ō) ≤ N of `lf_p_connect` (`Hts`) is the
ticket bound that becomes internal. The trouble is not composition. The
conclusion at Σ = ∅ remembers nothing that adequacy needs.

## 4. Theorems

Under the target design `lf_sems_adequacy` cannot keep its statement, so
`lf_soundness` and every `*_lock_free` example would lose their proofs. That
is the heavy block of the decision rule. Statements that would change under
any variant: `lf_sems`, `lf_semk`, `Soup`/`SoupK` (or a new wrapper),
`lf_p_term`, `lf_p_connect`, `lf_fundamental`. Statements that must stay:
`lf_soundness`, `lf_soundness_run`, `lf_soundness_padovani`,
`lf_soundness_source` and every `*_lock_free` in theories/examples.

## 5. Options that keep every theorem, and their cost

**B. LF = P[κ_L] ∧ shaded soup.** The judgment becomes
`∀ ranked R ⊨ W. (∀ α. p ∈ P[κ_L]^R_α⟦Σ ⊢ T⟧) ∧ lf_semk N η R Σ p T`.
On paper this is literally the DF judgment plus one shaded conjunct, and it
is the shape the author approved on 2026-11-16 and dropped on 2026-11-18
(Q12). Adequacy ignores the first conjunct. Composition pairs
`sem_p_connect` at κ_L with `lf_soup_connect`. P-Term pairs `sem_p_term` at
κ_L, fed by `live_fundamental_ranked`, with `lf_p_term`. One snag is that
`sem_ptyped_sw` reads strict worlds and `lf_sems` ranked ones (`wranked`
and `wstrict` exclude each other in types/Worlds.v), so the P conjunct has
to be stated with `sem_ptyped` at the ranked R directly. The judgment gets
stronger. It keeps its generality only with a lemma "soup at Σ implies
P[κ_L] at Σ", an n-ary P-Connect over the threads of a soup, which is a
real proof (a channel graph of threads with cycles needs repeated binary
cuts, and the soup is read at one index). Cost: LFCompose.v, LFTyped.v,
CheckAll.v, paper §5 and the map, about one day without the generality
lemma, several days with it. It reverses Q12 and adds a conjunct no proof
uses.

**C. The per-thread conjunct written with P.** Each thread t, as the
one-thread process (∅, {t}), is in P[κ_L] over the interface K_t, with
shaded counters σ^{f,m} on those entries and the FuelE conjunct, all glued
by one ownership map. This reads "P per thread plus shaded components plus
one map". It needs P ⇔ E for a one-thread process without restrictions
(`ready_p` against `ready_t` at F = ∅, which agree because a stable thread
offers one end, and Q-Send against O-Send with no restricted channel). A
thread that holds both ends of one channel breaks it, because P keeps such
a channel restricted while the soup lists both ends. Cost: a new
equivalence file of several hundred lines and a port of soup_gen. Not
recommended without the author.

**A. Presentation only.** Keep the Rocq. Lay out def:lf-rel in the paper as
the anatomy table of def:rel-anatomy with shaded rows for K and the
per-thread clauses, so the reader sees P's components and the additions
side by side. Honest, cheap, but it does not make LF "P plus clauses".

My recommendation is B without the generality lemma only if the author
accepts a stronger semantic judgment, otherwise A. Both need the author,
because B reverses Q12 and C changes what a thread's relation is.

## 6. Follow-up, the presentation route (2026-11-27)

The author chose a presentation route. Commits 66e86ca9 to f1277257.

- Rocq. theories/fuel/Merged.v defines `LFbody`, the clauses of `Ebody`
  at κ_L each paired with the clause of `Fdef` of the same kind at the
  identity renaming, and `Fren`, the counter clauses at each renaming
  injective on the held ends. `lf_term_merge` proves
  `E[κ_L] ∧ FuelE ↔ LFbody ∧ Fren`, `lf_term_merge_l` the direction
  `E[κ_L] ∧ FuelE → LFbody`. The exact form needs `Fren` because `Fdef`
  quantifies over renamings inside its definition. Each part keeps its
  own fixed point and its own levels (E at the cost of the label, FuelE at
  each lower level). make check 301 of 301 closed.
- Paper. fig:term-rel carries the counter clauses as shaded parts.
  def:counters is a short anatomy, lem:lf-merge states the merge with the
  renaming clause. def:lf-rel reads P ∈ L^{N,W}_β⟦Σ ⊢ T⟧ with a numbering,
  W' and K chosen inside, and def:lf-judgment is the mirror of the
  process judgment. P and P-Zero moved to fig:proc-obl because the
  shaded term figure fills its page.
- Map. e-rel and e-obl carry the same shaded parts, fu-vs records the
  merge lemma, soup and sj-all use L, scripts lf-merge-map*.py.
