# A ranking clause for lock freedom, in place of Runs

2026-11-29, main at d2c43ea2, branch p-lf-v2 at checkpoint 3.6. Analysis on
paper. I read p-lf-design-v2.md (§1.6, §2, §3), p-lf-v2-log.md (D1–D21,
Issue S), lockfree/OpenRun.v on the branch (`ooffer`, `ostep`, `tstarve`,
`neglect`, `rl1`, `rl2`, `ptotal`, `pvalid`, `pf2`, `Runs`, `PLF`), the
headers of OTermL1.v, OTermL2.v, CBounce.v, PLFConnectR.v and `cDesc` in
CSide.v, relation/Relation.v (`mo_*`, `mq_*`, `mhop`, `mext`, `mixfit`,
`ctau`, `mrecv_env`), relation/Counters.v, relation/Readiness.v,
lockfree/Criterion.v (the section hypotheses and `core`), soup/LFAdequacy.v
(the measure), soup/Soup.v and soup/State.v (`soup_gen`, `lf_next`),
soup/LFCompose.v and soup/SoupStep.v (headers), relation/ExProp.v,
extensions/liveness.md (§1, §9), check-transfinite.md, and the store entries
for Padovani 2014, D'Osualdo 2021, Namakonov 2026 and Lantana. Manna and
Pnueli 1991 is indexed as metadata only (`manna1991completing`), the resolver
found no PDF, so no fact of theirs is recorded and nothing below is attributed
to a page of theirs. Every argument is on paper.

## 0. Verdict

Two answers, because the question has two readings.

Read as asked, "per-step clauses read only at the interface, without counters
or points for internal channels", the answer is impossible. Section 2 gives
the program. A per-state measure for a thread that waits on an internal end
has to name the thread that holds the dual end, has to carry a budget for
that holder that was already decreasing before the wait began, and has to
rank the holder's own wait below the waiter's. These three are the owner, the
counter and the point of an internal end. Indexing them per waiting thread
instead of per end changes the bookkeeping and not the information. The
interface carries none of it, and at the empty interface it carries nothing.

Read as "per-step clauses with a generic fairness lemma, Runs gone", the
answer is possible with one specific cost. The cost is that P at mode Some N
carries a ghost ownership Ξ over every held end, interface ends and
restricted ends alike, with owner, protocol, point, counter and tickets. This
is the soup's K inside the relation, read semantically. The clauses of
section 4 are the soup's step conditions stated as obligations of P rather
than as facts derived from E, so closed FlagPair, `fct`, `fib` and LFSemSpin
enter. The generic adequacy lemma already exists, it is lockfree/Criterion.v,
and fairness enters there once in `fair_persist`. P-Connect is one induction
at one level, the (S) half the branch already has plus a union of the two
ownerships across the cut. P-Term is the soup step engine the branch already
has (OSoupStep.v, OSoupSync.v, OSoupLink.v, PSoup.v) with its conclusions
moved into the clauses. Runs, policies, (L1), (L2), `tstarve`, `neglect`,
F2, the projection of composite runs and the two descents disappear. What the
author gives up is "local to the interface" and "no world over internal
ends". The paper's shaded P becomes a relation over configurations with an
ownership map.

Cost against the branch. Finishing p-lf-v2 needs the two descents (`cDesc`),
`cF2` and the judgment switch, 3k to 4k lines, with the risk that the
descent, where D15, D17, D18 and D21 all surfaced, hides one more hole.
The ranking design discards stage 3 (19k lines, of which about 1.6k are
reusable) and costs 6k to 10k lines on top of stages 1 and 2. Section 5 has
the breakdown.

## 1. What a ranking clause is here, and what the repository already has

A ranking argument for a response property under weak fairness has three
parts. A well-founded measure on states, read per pending thread. A set of
helpful transitions per state, such that a helpful transition strictly lowers
the measure, every other transition keeps it or lowers it, and a helpful
transition is enabled at every state of the current measure. And one appeal
to fairness. The helpful transition is enabled continuously, so weak fairness
fires it. This is the shape §1.6 did not examine. §1.6 is right about the
index. The index bounds the composite's channel steps, and a waiter's wait is
bounded by the holder's steps, which the scheduler interleaves with any
finite number of other steps. A ranking clause is not an index. Unhelpful
steps do not touch the measure, however many there are.

Three facts about the repository fix the shape of any answer.

lockfree/Criterion.v is the generic adequacy lemma. Its section takes a
dependency `wt k t s` (t pends, s is the thread whose step is helpful), a
measure `fu` in a well-founded decidable order, a rank `we` in a well-founded
order, and nine hypotheses, `Huniq` (one helpful thread), `Hpers` (an enabled
pending thread stays enabled until it steps), `Hfuel` (the helpful thread's
step lowers the measure, or is administrative and lowers `tRs`, or passes the
end to a child), `Hstab` (the rank of a thread that does not step is stable),
`Hrank` (a pending helpful thread has a lower rank, or the waiter is enabled),
`HLP` (the chain of dependencies reaches an enabled thread),
`no_free_divergence`, `links_restricted`, and weak fairness. Fairness enters
in `fair_persist` and nowhere else. The lemma knows nothing about counters or
points. Any relation that supplies the nine hypotheses per step gets
`lf_run`.

The soup is a ranking relation. soup/Soup.v fixes `K`, "every held end to its
holder, its point, its counter and its tickets", and soup/LFAdequacy.v
instantiates the criterion with `wt` = ownership of the dual end, `fu` = its
counter, `we` = the point of the waiter's end. The soup's step conditions
(F-Tick on the actor's other ends, `lok` at links, `lgt_tsum_lt` at a relink,
the rank from `ready_t`) are what `Hfuel` and `Hrank` need. The soup gets
them from E of each thread (`sp_rel`, the one field of `soup_gen` that reads
a term). That field is also what rejects closed FlagPair, because E reads the
receive of the flag at every payload in V.

P at mode Some N in v2 is the soup's K restricted to the interface, with the
counters frozen. Design §2, "No ticks. P does not know which thread acts, so
it cannot tick the other ends of the actor." The views are upper bounds that
move at a hop, at a mixed link and at a refill, and never at a step of the
holder on another end. That is the one piece of the counter discipline the
interface lost, and it is the piece the run clauses (L1), (L2) and the
mobility facts (M1) to (M3) were written to recover at the run level.

## 2. Interface-only is impossible

### 2.1 The delayed server

Closed program Q_k, k ≥ 1, three threads over two restricted channels, c
between t and h, d between h and g.

    t  =  recv c; …                                   pends on c
    h  =  n ← recv d;  (send () on d)^n;  send () on c̄; …
    g  =  send k on d̄;  (recv d̄)^k; …

Every Q_k is typed at tickets m(c̄) ≥ k + 1, counter k + 1 at the start, and
is lock free. Q_∞, where g sends ∞ in the sense that it serves d̄ forever and
h never leaves its loop, is not lock free. t pends forever under every fair
scheduler.

Fix a per-state clause that reads the interface (here ∅), the world, the
step labels, and the semantic per-thread predicates the run clauses use
(`waits`, `pend`, `tenabled`, `link_at`). Along the run of Q_k after g's first
send, every state before h's send on c̄ has the same data. `waits q t c`,
`waits q h d`, `waits q g d̄`, h and g enabled, t not. The only events are the
syncs of h and g on d. The clause has to treat them as helpful for t,
because nothing else is enabled, and a helpful step lowers t's measure
strictly. So t's measure takes k distinct values on k states with identical
data, for every k. The measure is not a function of the data. It has to be a
ghost value carried in the state, and its evolution along the h–g syncs is a
counter for c̄ that h's actions on d tick. A counter for an internal end.

The variant with n received from g rules out reading the measure off h's
term. The remaining number of h's actions before c̄ is not in h's syntax, it
is in h's state after the receive, and the ghost that records it is again
the counter.

### 2.2 The budget exists before the wait

Suppose the measure were attached to the waiting thread only, created when
the wait begins. At the moment t reaches `recv c` in Q_k, the clause has to
choose a value that bounds h's remaining actions on d. That bound depends on
how many syncs h has already done, which the state does not show. So the
ghost budget for c̄ has to exist and tick from the moment c̄ is created,
whether or not anyone waits on c. A per-waiting-thread measure is a
per-held-end counter under another name.

### 2.3 The helpful thread is the owner of the dual end

Weak fairness fires a transition that is enabled continuously. In the
criterion that is `Huniq` and `Hpers`. The helpful thread for t is the one
holding c̄. At states where that thread's redex is on another end, nothing in
the labels or in the redex predicates names it. D17 shows that it cannot be
recovered from history either. s links p_n, the partner of t's end q_n, with
a fresh interface end q_{n+1}, and `csub` moves t's partner to the holder of
q̄_{n+1}, a thread t never exchanged a label with. The owner of the dual end
is ghost state over an internal end.

### 2.4 Across a cut, frozen views carry no measure

Take Q_k cut between p1 = t over {c} and p2 = h ∥ g over {c̄}. In p2's P of
v2 the entry for c̄ stays at (m, m) through every sync of h on d. The
composite restricts c and has no entry for it. A per-step clause of the
composite at an h–g sync has nothing that moves, so there is no composite
measure for t's wait. This is exactly the hole D21 fell into. Side a receives
ō, the channel turns internal, P forgets its counter, and the extrusion
hands ō out at a fresh view. F2 patches it at the run level with the quiet
counter `qstart`, `quiet`, `f2`. A per-step composite needs p2's P to tick
c̄'s entry at every action of h on another subject, and to do that p2's P
must know that h holds c̄. Ghost ownership of an interface end, plus the
tick that design §2 removed.

### 2.5 Conclusion

Every per-step measure for lock freedom needs, for each held end, its owner,
a budget that ticks when the owner acts elsewhere, and a rank below which the
owner's own wait must fall. For interface ends these are an ownership map
over the interface and a ticked view, information at the interface. For
restricted ends they are a world over internal ends. A composite makes its
cut ends restricted, so even if each component only ever carried interface
information, the composite's per-step clause would need the restricted
entries. Interface-only fails at the empty interface, and compositionality
forces internal entries on the composite in any case.

## 3. The interface half on its own, and why it is not worth taking alone

The interface part of section 2.5 can be added to v2's P without touching
internal channels. A ghost owner per interface end, a tick on the view of
every other non-idle end of the actor at a channel action, the requirement
view ≥ 1 before such an action, a refill at an action on the end, the hop at
a send, and per-holder readiness, "if the owner of o at y has its redex on an
interface end o' at x', then W ⊢ x' ≺ ȳ, or the redex is a link". This
clause is (L2) per state. It makes (M2) and (M3) per step, and it deletes
the interface half of the descent in `cDesc`.

It does not delete (L1) at the empty interface, which is where closed
FlagPair enters, and it does not delete the projection of composite runs,
which is where the 7k lines of C*.v went. (L1) needs the internal measure
of section 2. So the hybrid keeps Runs, keeps `tstarve` and the projection,
and removes `neglect` and one descent. It is not worth a stage on its own.

## 4. The possible design, P with an ownership

Call it P_Ξ. It is P at mode Some N with the state extended by a ghost
ownership. Mode None ignores Ξ and is today's P.

### 4.1 State and judgment

    Ξ : gmap cend (nat * mentry)        owner, ((S, x), (f, m))
    Ψ := mentry part of Ξ on interface ends     the interface, as in v2
    MAP cm W Ξ T q                      q a configuration with thread ids

P_Ξ is a relation on configurations and invariant under relabeling of thread
identifiers (soup/Relabel.v has `soup_relabel`; the same lemma for P_Ξ). The
judgment on an erased process picks a lifting and an initial ownership.

    Σ ⊩^{N,η}_W p : T  :=  tfree T ∧ pfree Σ ∧ p.1 ## chans_of Σ ∧ cap η N ∧
      ∀ R, wmodels R W → wranked R →
        ∃ q Ξ0, erase q = p ∧ Ξ0|Σ = tkmenv (tenv_ofk η Σ) ∧ own_ok Ξ0 q ∧
          ∀ n, Pm_Ξ κ (Some N) n R Ξ0 T q

`own_ok Ξ q` is `soup_consistent` without its environment A, every owner is a
thread of q, every end of Ξ is an interface end or an end of a restricted
channel of q, both ends of a restricted channel are in Ξ at dual points and
protocols dual up to ⊑, counters below tickets, tickets below N, the two
tickets of a restricted channel within N (`sp_owner`, `sp_closed`,
`sp_pair`, `sp_sdual`, `sp_pdual`, `sp_cap`, `sp_tsum`, `sp_sigcap`). It is
a clause of P_Ξ at every state, not a premise.

### 4.2 Clauses

Read in every W1 ⊒ W, X the least fixpoint over cost-0 steps, Pl the
levels below, as today. `act i o` means the event has thread i as an actor
with subject o, a sync has two actors. `moves ev` is `fends w` of a sent or
spawned value, as `mq_send` and `mo_spawn` read it today.

```
P-Stop, P-Ready                                           as today on Ψ
K-Ok      own_ok Ξ q
K-Own     act i o in ev → Ξ !! o = Some (i, _);  o ∈ moves ev → Ξ !! o = Some (i, _)
K-Tick    act i o in ev, o not a link end, o' ≠ o, Ξ !! o' = Some (i, en), ¬ idle en →
            fle (Some 1) (ctr en)
          Ξ' on the ends of the actors := refill o, with the moved ends at ftick (lf_next)
K-Rank    waits q s o2, not a link, Ξ !! e = Some (s, ((S, x), _)), e ≠ o2, ¬ idle S →
            W1 ⊢ pt(o2) ≺ x‾
Q-Tau     ev τ, not a mixed link →
            ∃ W' Ξ', W ⊑ W' ∧ knext ev Ξ Ξ' ∧ at_cost (ev_cost ev) W' Ξ' T q'
          knext is lf_next: new  ∃ S π m1 m2, tsum_ok N m1 m2, both ends to the creator
                           spawn  the ends in fends v to the child, counters unchanged
                           sync   K-Tick on both actors, points to x⁺
                           close  both ends leave
                           link   lok N (mctr Ξ) os ∧ plink, both ends leave, csub on q'
Q-Link-Mixed
          ev = EvSolo i (SLink {c, o}) (PickLink c o), ech c ∈ q.1, o ∈ dom Ψ →
            lok N (mctr Ξ) {c, o} ∧ plink ∧
            at_cost 0 W (delete c (delete c̄ Ξ))[o ↦ Ξ c̄] T q'      (owner of c̄ now holds o)
Q-Send    as mq_send, with   Ψout := (ftick ∘ Ξ) on fends w ∩ dom Ξ,  Ψe := Ξ on the duals
          of the moved restricted ends,  K-Tick on i,  o ↦ (i, (S, x⁺), (m, m))
Q-Recv    as mq_recv, ∀ j Ψin admissible (mwf, mrecv_ok, tickets ≤ N, V_j), the arriving
          ends owned by i, the channels of recv_back restricted with both entries kept
Q-Close, Q-Select, Q-Branch, Q-Link (offer)              as mq_*, with K-Tick on i
```

Nothing in these clauses reads a term. Ownership is constrained by the labels
of steps, as the payload's `fends w` is read today in `mq_send` and the
spawned closure's in `mo_spawn`. There is no clause on the free ends of a
thread.

Three things are deterministic here that were existential or run-level in
v2. The mixed link's new entry is Ξ c̄, so D11's "the policy chooses the
interface" goes. The extruded restricted end leaves at `ftick` of its own
entry, which is F1 of D21 and makes F2 unnecessary. And the interface after
any step is a function of Ξ and the event, except at a creation.

### 4.3 How the measure is read at the interface

For an interface end o held by i at ((S, y), (f, m)), the environment's wait
on ō has measure f. K-Tick lowers it at every channel action of i with
another subject and forbids such an action at f = 0, so at f = 0 the next
channel action of i is on o. An action on o refills it to m. A send of o
hands it over at ftick f. A mixed link of o with c replaces it by Ξ c̄,
whose tickets are below f by `lok` and `lgt_tsum_lt`. K-Rank says that while
i waits on o2, pt(o2) ≺ ȳ. These are the five facts the composite needs
about a cut end, and they are per state. In the composite the entry for the
cut end c̄ of p2 is the composite's entry for its restricted end c̄, owner
and all.

### 4.4 The generic adequacy lemma

    Theorem plf_adequacy (EM) (FC) κ N T R Ξ0 q :
      wranked R → dom Ξ0 ⊆ ends of restricted channels of q →
      (∀ n, Pm_Ξ κ (Some N) n R Ξ0 T q) → lock_free (erase q).

Proof sketch. Along a weakly fair maximal run, one state per position.
Every step of P_Ξ gives a successor state at every level below, and the
creation choice is the only non-deterministic part of `knext`. `exist_prop`
(relation/ExProp.v, EM and FC, `Pm_down` for down-closure) turns the
`∀ n ∃ Ξ'` of a creation into one Ξ' for every n, and FC builds the sequence,
as `lf_run_state` and `lfsoup_step_all` do for the soup today. Then
instantiate lockfree/Criterion.v.

- `wt k t s` := t waits on o and `Ξ_k !! ō = Some (s, _)`. `Huniq` is that Ξ
  is a map. `Hwt_holder` is `sp_owner`.
- `fu k t` := ctr of ō in Ξ_k, ordered by < on ℕ (`sp_fin`). `Hfuel`: a step
  of s not involving t is a channel action on another subject, which ticks ō
  by K-Tick, or a send or spawn that moves ō to a child or to another thread
  at ftick or at the same counter (the `tRs` case of the criterion), or a
  link of ō with another end, which gives t the partner's dual end at
  counter ≤ tickets < ctr ō by `lok`, `sp_tsum`, `lgt_tsum_lt`, or
  administrative, which lowers `tRs` of s by `thread_acc`.
- `we k t` := pt of t's end. `Hstab`: a thread that does not step keeps its
  end's point, a link renames the end and keeps the point.
- `Hrank`: s pends on o2 and holds ō at x‾ where x = pt o, so K-Rank gives
  pt(o2) ≺ x‾‾ = x, and rk is monotone on ≺ in a ranked world
  (`wext_ranked` along the run, `wchain_lt_wf`).
- `HLP`: by well-founded induction on the rank of t's end. The owner s of ō
  exists (`sp_pair`, `sp_owner`). If s's redex is administrative, s is
  enabled. If s's redex is on ō, the two redexes fit and t is enabled
  (`compat_enabled`). Otherwise s waits on o2 with a lower rank, and the
  induction hypothesis gives an enabled thread in the chain from s.
- `Hpers` is the existing persistence of an enabled sync.
- `no_free_divergence` from the least fixpoint over cost-0 steps
  (`soup_no_tau_divergence` for P_Ξ, which is the same proof). `links_restricted`
  holds at the empty interface.

Fairness is used in `fair_persist` only. The lemma is generic, nothing in it
reads a counter or a point beyond `fu` and `we`.

### 4.5 P-Connect, per step

Statement as `lf_p_connect`. Premises as today, the composite's interface
ends apart, the cut dual with `cut_dual` at mode Some N (which asks
`mpair`, D5), the caps of D19.

Proof. The induction of `sem_pm_connect` on the branch, one level, both
components read at every world above their base (Kripke, as design §4 of
liveness.md and ConnectP.v do). The composite ownership is
`Ξ1 ∪ tshift Ξ2`, with the cut pairs now entries of restricted channels. Per
clause.

- K-Ok. Owners exist on both sides. Closedness, every end is an interface end
  of the composite or on a restricted channel, the cut channels being the new
  restricted ones. Pairs and duality of the cut pairs are `cut_dual` and
  `mpair`. `sp_tsum` on a cut pair is `tsum_ok` of the two views, which
  `cut_dual` asks. Caps from D19.
- K-Own, K-Tick. An actor is in one side. Its owned ends are that side's
  entries, cut ends included, because a cut end is an interface end of its
  side. The side's K-Tick ticks them, so the composite's does.
- K-Rank. t in p1 waits on cut end c at y. h in p2 owns c̄ at ȳ and waits on
  o2. p2's K-Rank gives pt(o2) ≺ ȳ‾ = y. This is the composite's K-Rank for
  t. The same for a wait inside one side.
- A sync across the cut. p1's Q-Send at level n gives Ψout at ftick of its
  entries and the payload in V at n − c_give. p2's Q-Recv quantifies over
  j + c_take ≤ n and Ψin in V_j. Take Ψin := Ψout, as the (S) half does
  (ConnectMsgM.v on the branch). Ownership of the moved ends passes to the
  receiver. The composite's entries for the moved ends are Ψout, lower than
  before, and `recv_back` of the receiver turns channels whose two ends now
  meet into restricted ones with both entries kept (D13).
- A link in p1 of its cut end c with its own interface end e. For p1 it is
  an offer link, `lok` and both leave. For the composite it is a mixed link
  of e with the restricted c, and Q-Link-Mixed's new entry for e is the
  composite's entry for c̄, which is p2's entry for c̄ with p2's owner. The
  renaming of c̄ to e in p2's threads is `csub`, handled as in ConnectLink.v.
  A link of two cut ends fuses a channel of the other side, `Pm_gfuse`.
- A creation in p2 extends the world. p1's clauses are read at the extended
  world, so no monotonicity move is needed.

No projection, no `tstarve`, no descent. (M1) is per step, each crossing of
the cut lowers the view by the hop. (M2) is per step, each relink lowers the
tickets by `lgt_tsum_lt`. (M3) is the point in Ξ, which a hop keeps and a
link joins.

### 4.6 P-Term, per step

Statement as `lf_p_term`, with `pfree Σ` as the branch already has.

From E at mode Some N of the thread at environment Ψt, take Ξ0 := the
entries of Ψt owned by the one thread. E's environments cover exactly the
held ends (the branch's `oinv` states "the views of Ψ exactly the held ends
outside C"). Per clause, K-Own from the domain of Ψt, K-Tick from `mact` and
`fspare` with the successor at `mtick`, K-Rank from `ready_t`'s `below_rest`,
`knext` at a creation from `mo_new` (its `∃ S π W' m1 m2` is the clause's
existential), at a spawn from `mo_spawn`'s split (the child's environment
ΨM), at a link from `mo_link`'s `lok` and `plink`, Q-Send from `mo_send`
with Ψout := mtick ΨM, Q-Recv from `mo_recv`, Q-Link-Mixed from `mo_link`
with the entry of c̄ in Ψt. This is what soup/OSoupStep.v, OSoupSync.v and
OSoupLink.v prove on the branch for the open soup, and what soup/PSoup.v
(`pm_soup`) turns into P. The difference is that the K conditions are now
conclusions of P_Ξ's clauses rather than invariants of a soup proof. The
spawned child is one more thread of the configuration, and its ends are
owned by it from the spawn on.

### 4.7 The counterexamples of the log

| | in v2 | in P_Ξ |
|---|---|---|
| D11, the (0,0) view at a mixed link and the later `lok` | policy chooses the interface | the entry is Ξ c̄, deterministic, `lok` later holds by `sp_tsum` |
| D12, V at every level at a cross-cut sync | run clause asks `∀ j` | one level, Q-Send's payload at n − c_give meets Q-Recv's `∀ j`, as in `sem_pm_connect` |
| D13, both ends received, child closes | `ooffer` takes K | Q-Recv restricts `recv_back` and keeps both entries, owner the receiver |
| D14, D19, `tfree`, `pfree`, caps | judgment premises | same, and K-Ok carries the caps along |
| D15, D21, the bounce of ō | `starve` "infinitely often", then F2 | the extruded end leaves at ftick of its entry, each crossing lowers `fu`, no `starve` |
| D16, received tickets ≤ N | receive clause | same clause, kept by K-Ok |
| D17, the relink chain | `tstarve` per thread | each relink gives t a partner at counter < old by `lgt_tsum_lt`, the soup's `Hfuel` case |
| D18, a link redex on two interface ends | (L2)'s link disjunct | K-Rank exempts a link redex, as `ready_t` does; in a closed composite the link fires, `admin_fires` with `links_restricted` |
| D20, world growth between a component's events | `ostep` asks `wext` at every position | Kripke premises at every W1 ⊒ W, `wext_ranked` keeps ranks |
| Issue S, strays break the projection | stray-aware projection, 2k lines | no projection; a stray is in no label, so Ξ never names it; a stray in a payload fails V, so it is never sent |
| rx-delegate, rx-postpone, rx-relink, rx-chain, nocap | (S), (L2), (S), P-Term, (S) | K-Tick's budget (delegate, nocap), K-Rank at the holder's wait (postpone has no wait, its holder acts forever on a while holding b, so b's counter runs out and K-Tick forbids the next action), Q-Link-Mixed's `lok` (relink), rank descent (chain) |
| closed FlagPair | (L1) at ∅ | per reachable state only one flag occurs; K-Rank asks x ≺ ȳ on the inl states and nothing on the unreachable inr states; counters at m = 2, N = 4 |
| FlagPair as {A, B} over the flag ends | (L1) under an adversarial environment | an environment that sends inl to A and inr to B reaches a state where K-Rank asks x ≺ ȳ and ȳ ≺ x, rejected |
| `fct`, `fib`, LFSemSpin | (L1) at ∅, P-Term-gen | per reachable state, budgets chosen along the actual run, `lf_p_term_gen` with the hand-made E |

### 4.8 Constraints

No syntactic clause. Ξ is ghost and constrained by labels. The only `fends`
read are those of a sent value and a spawned closure, which `mq_send` and
`mo_spawn` read today. No condition on the free ends of a thread anywhere,
so Issue S's option (a) is not taken.

No semantic premise in a typing rule. P-Term reads `lf_thread` as today.

Generality. Everything `lf_sems` accepts enters through P-Term and
P-Connect. Closed FlagPair, `fct`, `fib`, LFSemSpin as in the table. Every
`*_lock_free` theorem is `plf_adequacy` after P-Term or P-Connect. FlagPair-like
components enter where v2 lets them, the clause that rejects the pair is the
same world fact.

EM and FC. `plf_adequacy` needs both for `exist_prop` and the run sequence,
as `lf_soundness` has today. P-Term and P-Connect need neither, because they
are one induction at one level; the branch's `lf_p_connect` needed EM and FC
for the composite policy, and that need goes.

### 4.9 What is given up

The relation at mode Some N is over configurations with an ownership that
includes restricted channels, their owners, points, counters and tickets. The
design's criteria "local to the interface" and "no world over internal ends"
do not hold. The paper's shaded P carries an ownership map and reads thread
identifiers. The DF reading at mode None is untouched, because `cnt` hides
every K clause and mode None erases. The points of internal ends could be
replaced by ghost ordinal ranks with the same clauses, which removes the
word "world" and not the information.

## 5. Cost

### 5.1 Finishing p-lf-v2

Remaining by the log. `cDesc`, the two descents of item 5, estimated 1.5k to
2k at checkpoint 3.3 and not started at 3.6, now with D21's F2 in the data,
say 2k to 3k. `cF2` of the composite, 0.5k. The judgment switch RS, prepared
in scratch, 0.3k, plus the two statement changes it brought for the author
(`pfree Σ` on `lf_p_term`, the EM/FC guard in `lf_sems`). Examples, CheckAll,
paper §4.3 and the map, 0.5k. Total 3k to 4k lines. Risk. The descent is
where D15, D17, D18 and D21 surfaced, and D21 was found at 3.6 by a closed
composite that both halves accept. One more such hole costs another run-level
device of F2's kind.

### 5.2 P_Ξ

Stages 1 and 2 stay. The `menv` interface, `mq_*`, `Pm`, the generic
compat/ port and `sem_pm_connect`, `sem_pm_term` are what P_Ξ reads at the
interface. Stage 3 goes except OSoupStep.v, OSoupSync.v, OSoupLink.v,
PSoup.v (about 1.6k, the P-Term engine) and Criterion.v (unchanged).

| part | lines |
|---|---|
| relation/Relation.v, Ξ in `MAP` at mode Some N, K-Ok, K-Own, K-Tick, K-Rank, `knext`, Q-Link-Mixed deterministic, Q-Send at ftick of Ξ; MPClosure.v for mono, down, relabel invariance | 1.2k to 1.8k |
| compat/ edits, the Some N conjuncts gain the tick on the actor's other ends and thread Ξ instead of Ψ through ConnectMsgM.v, ConnectCross.v, ConnectLink.v, Fusion.v, ConnectP.v (mode None unchanged) | 1.5k to 3k |
| P-Term, OSoup*.v and PSoup.v turned around, the K conclusions from E | 0.5k to 1k |
| P-Connect, the union of ownerships across the cut, cut pairs as restricted entries, the mixed-link case with the owner from the other side, from SoupCompose.v and LFCompose.v | 1.5k to 2.5k |
| adequacy, LFAdequacy.v adapted so that `Hfuel` and `Hrank` come from the clauses, `exist_prop` at the process level | 0.8k to 1.2k |
| examples, CheckAll, paper, map | 0.5k |
| total | 6k to 10k |

Two to three times the remaining work on the branch, and a second stage 3.
In return every lemma is one induction at one level with the shape the (S)
half already has, no run-level infrastructure exists to hide a hole, and the
adequacy lemma is in the tree. The place I would expect to overrun is the
compat/ edit for the tick, because the views were threaded through the
cross-cut message proofs as frozen values and now move at every action of
the actor.

### 5.3 Recommendation

The author's two objections to the branch, liveness outside the clauses and
Runs outside the index, are met by P_Ξ and by nothing cheaper. The hybrid of
section 3 keeps both. If the objections decide, take P_Ξ and accept the
ownership in the relation. If the cost decides, finish the branch, 3k to 4k
lines, and keep the design note's §1.6 as the record of why the index cannot
do this, with this note added as the record of why the interface cannot
either.
