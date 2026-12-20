# Rewrite review, semantic side, 2026-12-20

Branch worktree-agent-ae7e1a46625f69075 from main 80f8a85e. Review only. No .v file changed, no build. Every line number is from theories/relation/Relation.v unless the file is named. I read the notes state-maps-proposal-2026-12-19.md, held-map-2026-12-18.md, discard-2026-12-19.md, open-split-2026-12-19.md, no-sub-2026-12-19.md, lf-ranking-clause.md, check-lf-as-p.md, lf-interface-question.md, p-xi-design.md and the tail of p-lf-v2-log.md. The report internal-liberality-2026-12-20.md did not exist on its branch when I looked. Literature comes from the papers store. Two facts were added, dosualdo2021tada p12 (the impedance budget) and jung2018iris p4 (what ghost state encodes), from pages I read. Everything else cited was already recorded.

Certainty levels. High means I checked the Rocq definitions and the claim follows from them. Medium means the Rocq supports it but a proof would have to be redone. Low means an experiment is needed.

## 0. Ranked recommendations

1. One relation, parametric in the mode, with deadlock freedom as its instance at mode None. Relation.v today defines the relation twice (lines 283 to 677 and 1091 to 1983) and bridges the copies in 400 lines (3772 to 4204, `Pm_none_rel` at 4173). Gain about 2.5k lines of Relation.v and every `_mapX` duplicate, and the generator reads one definition. High.
2. The entry of the held map as a record with named fields and the protocol as `option sty`. The nested pairs `.2.1.1` have 89 sites, and `sres` is a placeholder on 115 sites. High.
3. Deterministic updates. Every existential credit choice (`hdec` 1605, `hmove` 1619, `hsend_out` 1828) can be the largest decrement, because `Pm_cup` (compat/Fusion.v:3287) proves P closed under raising credits within tickets, so the slack buys nothing. Updates become functions, which a checker computes. Medium-high.
4. One ghost move, released or acquired, applied after every event. Today the ghost step is skipped after offers and links (`cghost` 1779). Whether the exception is needed is an experiment. Low on liberality, high on readability.
5. Split P-Held into a well-formedness predicate of the map alone (`hk_shape`, `hk_dual`, `hk_cap`, `hk_tsum`) and the clauses that read the configuration (`hk_thread`, `hk_redex`, `hk_fit`, `hk_busy`). `hk_tfree` and `hk_ifc` are presuppositions of the judgment and belong to P-Term. High.
6. One readiness shape for terms and threads. `ready_t` (Readiness.v:124) and `hready` (1836) are both the below form over the ends of one holder. Define it once. The process form `ready_p` (Readiness.v:130) stays, because the deadlock-free instance has no owner. High.
7. Harmonize idle ends. E lowers them at a tick (`mtick` 1135, truncated at 0), P keeps them (`hdec`). Keep them in both. Removes `hcup_tick` and the use of `Pm_cup` in P-Term. Medium-high.
8. Names. Keep point, credit, tickets, owner. Rename the Rocq type `fuel` to `credit`, the map `held` to `own`, and drop "counter" as a generic word. Do not adopt obligation, priority or layer. High on the clashes, medium on the choice between credit and budget.
9. A generic checker, proved sound once, for closed finite-state configurations. examples/LFFlagPair.v:941 and LFValueDep.v already have one each, by `vm_compute`. Recommendation 3 is what makes the generic one possible. High.
10. The paper-facing lock-free judgment as the existential over the ghost map, P_LF(Σ, q) iff ∃Ξ. ifc_C(Ξ) = Σ ∧ P(Ξ, q). The primitive stays P(Ξ, q), because adequacy reads Ξ_k along the run. Medium-high.

## 1. Where per-end information lives

### What holds

The static end type is fused, `TSess S x a m` (types/Types.v:35). The one map is `held := gmap cend hentry` with `hentry := nat * mentry` and `mentry := (sty * point) * (fuel * tix)` (1484, 1122). Restricted ends carry `sres := SEnd` (1535), forced by `hk_shape` (1550 to 1563, field four of `hok`), and `hforget` (1795) writes it when a channel becomes restricted. The interface is the view `hifc C Ξ` (1486), the owner-free view is `hview` (1485), the ends of a thread are `holds` (1488), the point is `hpt` (1489). `Pm_none_rel` is at 4173, not 4069, and states P at mode None iff `Prel` at `mproj (hifc q.1 Ξ)` and the erasure. The proposal's design D1, one map per instance with Σ as a view and `·` for the forgotten protocol, is what the Rocq has, and the proposal's reading of it is faithful.

The counter layer is already normalized at its interface. Every condition in relation/Counters.v takes a protocol map `Π : penv` and a counter map `φ : cenv`, and the relation feeds them `mpen Ψ` and `mctr Ψ` (1128, 1129). So the storage is fused and the conditions are normalized, which is the right division.

### What was overstated

"Ends are first-class values without names, so the type is the only place for points and counters statically." Ends do have names in the semantics (`cend`), and a static map from variables to ends is possible, as alias types and L3 do. The reason to reject it is the one the proposal gives, no aliasing, not the absence of names.

"The deadlock-free instance has Ξ = Σ." It has Ξ = Σ by a theorem that bridges two separate definitions of the relation. The plain `Pbody` (659) reads `Σ : senv` and a soup, the mode-parametric `MPbody` (1967) reads `Ξ : held` and a configuration, and `bridge_A`, `bridge_B` (3970, 4067) prove them equivalent at mode None. Everything the proposal says about layering is true of the second copy only.

### Suggestions

S1.1 One relation. Delete the plain copy and the bridge. The deadlock-free theorems that read `Prel W Σ T p` become theorems about `Pm None W (hlift Σ) T q` for any q with `erase q = p` (`Prel_pm` 4191 shows this is a reformulation, not a loss). Cost, the deadlock-free compatibility proofs (compat/Connect.v, Fusion.v) are stated once at every mode, which ConnectP.v:157 already does. Gain, one source of truth and about 2.5k lines. High.

S1.2 Record entries. `Record entry := { own : nat; proto : option sty; pt : point; cr : credit; tk : tix }`. The `·` is `None`. `hview` and `mrecv_ok` then read `option sty` and the proposal's §4.1 worry that `hview` must fill `sres` back in disappears, because in a rewrite nothing downstream expects a protocol on a restricted end. High.

S1.3 Keep one map, D1, over the normalized D3. The owner must be unique per end for the adequacy dependency `wt` (lockfree/PAdequacy.v header), and a map gives this for free where three maps need domain equations. But keep the counter conditions as functions of the entry views, as Counters.v does. Medium-high.

S1.4 The owner at mode None. The tag is present and unread. Either `own : option nat` with `None` at mode None, or keep the tag and never read it. I recommend the second, because an entry type indexed by the mode would spread the mode over every lemma. Medium.

S1.5 Drop the separate `Σ` from every `mq_*` clause. Each offer clause today states the successor interface by an equation `mproj (hifc q'.1 Ξ') = ...` beside the update of Ξ (1881 to 1944). With Σ a view, the equation is a consequence of the update, and the clause states only the update. In the deadlock-free instance the update is the equation. High.

## 2. Ghost state

### What holds

A creation chooses the point and tickets of both ends existentially (`hstep`, case `LNew`, 1737 to 1741). The restricted channels can be released, both ends together (`hrel` 1539), and acquired again at chosen entries (`hacq` 1710), composed as `hghost` (1729) and applied after the event's own update by `hnext` (1786). The ghost touches only `cghost C ev` (1779), which is empty after an offer or a link. Protocols of restricted ends are free (`hreq` 1663).

### What was overstated

"Internal ends move by fixed transitions at actions." After every τ event, any restricted channel neither of whose ends is under a pending wait can be released and acquired again at a new point, new counters and a new owner. The wait is what pins a channel, through `hk_redex` (1559), which says a thread waiting on o holds o, so releasing the channel of a waited end breaks P-Held. So internal entries are re-chosen per τ step for every channel nobody waits on, and "layers chosen per round" of point 3 is already most of what the design does. High.

"Interface entries are fixed by types and the environment." Points and protocols are. Credits are not. `hdec` chooses any `a' < a`, `hmove` any `a'` below the old credit or within the tickets, `hsend_out` likewise. The static type gives a lower bound on the credit and exact tickets (`Vm_sess_iff`, proposal §3.2), and the relation moves below that bound as it likes. High.

"Private ghost state versus shared contract." The framing is right in spirit. What is shared is the type's claim at the interface, the protocol, the point, a lower bound on the credit and the exact tickets. What is private is everything on restricted ends plus the exact credit of interface ends. Iris describes ghost state as fictional state encoding permissions, tokens, capabilities, histories and protocols, tied to physical state by invariants (jung2018iris p4). Our Ξ is the fictional state, `hok` the invariant.

### Suggestions

S2.1 Deterministic updates. Replace the three existential credit choices by the largest decrement, as `hrecv` already does with `hlmax` (1805). The justification is `Pm_cup` (Fusion.v:3287), P at mode Some N is closed under raising credits within tickets, so any Ξ' the existential could pick is below the deterministic one and P at the deterministic one follows. For `hsend_out` the payload is read by V at the chosen credits, and I found no `Vm_cup`, so the V side needs checking. Cost, the fusion proofs that today pick a decrement for q and raise p's choice to it (Fusion.v header, "q fixes the second actor's decrement at the largest one") become simpler. Gain, the update is a function `step_Ξ C ev Ξ`, the checker computes it, and the figures show one map in place of a relation. Medium-high.

S2.2 One ghost move after every event. Define `ghost C Ξ Ξ'` as release then acquire on the restricted channels of the successor and apply it uniformly, without `cghost`. The exception for offers and links is undocumented in the Rocq. The likely reason is that P-Connect matches an offer of one component against a step of the other (ConnectP.v header) and a uniform ghost move would have to be matched too. The cost is one more case in `pc_clauses` per offer and link. The gain is one definition and one sentence in the paper. Low certainty that the proofs stay the same size, high that the definition is cleaner.

S2.3 Idle ends. E ticks every credit at an action, idle ones included, truncated at 0 (`mtick`, `ctick`), and P keeps idle entries (`hdec`). The mismatch is why P-Term reads "the held ends after a step above the environment of E" (compat/PTermLF.v header) and needs `hcup_tick` and `Pm_cup`. Idle ends are exempt from every check (`fspare`, `cact`), so their credit carries no information and keeping it costs nothing. Keep it in both. Medium-high.

S2.4 Where the acquisition invariants live. `hacq` says "P-Held at the result fixes the rest" for dual points, credits within tickets and the ticket sum. State these as the well-formedness of the map (S4.2) and the ghost move reads "acquire any well-formed pair". High.

## 3. Why lock freedom needs an order on internal ends

### What holds

`hready` (1836) asks of a thread waiting on o, not at a link, that pt(o) ≺ pt(e)‾ for every other non-idle end e it holds. Adequacy (lockfree/PAdequacy.v header) instantiates the criterion of lockfree/Criterion.v with the dependency "s holds the dual end of t's pending end", the rank "the point of that end" and the measure "the credit of the dual end". The order makes the chain of waits descend, the credit makes the bottom holder act within a bound, and weak fairness enters once. `Pm_none_rel` shows mode None reads `mproj (hifc q.1 Ξ)` only.

The prior notes settle the hard question on paper. lf-ranking-clause.md §2 gives the delayed server Q_k, three threads on two restricted channels. Any per-state clause over the interface, the world and the step labels sees k states with identical data on which the waiter's measure must take k distinct values, so the measure is a ghost counter of an internal end. check-lf-as-p.md lists the three facts adequacy reads of an internal end, holder, point and pairing, none of which reaches an interface-only P on a closed process. I checked the argument of Q_k and it holds.

The precedents are as stated and one is missing. Padovani's deadlock-free system ignores tickets while the lock-free one "requires a well-founded order on priorities (hence the restriction to natural numbers) and an upper bound on delegations" (padovani2014deadlock p7), and its proof measures a pending channel by priority, tickets and depth (p15). TaDA Live's obligations are ghost state with local and environmental ownership (dosualdo2021tada p6), its layers form a well-founded partial order and a thread may assume an obligation live only if all it owns are above it (p7), and its impedance budget is an ordinal that strictly decreases at each impeding step and is set by the client (p12). The missing precedent is Kobayashi and Sangiorgi's `nocap` condition (kobayashi2010hybrid p8), P1 = *a(x).b[x] and P2 = a[c] | *b(x).a[x] are each robustly deadlock free and terminating and their composition is not lock free, because each assumes the other fulfils an obligation. That is the circular assume-guarantee at a composition boundary, stated and refuted in the literature, and it is the right citation for "liveness across a composition boundary is circular without layers". LiLi's stratified tokens and definite actions (liang2016program p2, p3) are the same pair, a budget for delay and a well-founded stratification for blocking.

### What was overstated

"DF is a property of single states, LF of runs." True, but the mechanism is worth stating exactly. At an empty interface P-Ready makes a stable reducible configuration impossible (`ready_p` with no interface end and no link), so a closed process in P never reaches a stuck state, and no internal structure is read. The order at the interface exists for P-Connect, where the descent along cut ends stops at an interface offer (Connect.v header), not for the property. So the asymmetry is internal versus interface, not order versus no order, and the deadlock-free instance does read an order.

"The budget makes the bottom thread act." The credit bounds the holder's actions on other ends before it acts on the awaited end. The holder may also be blocked, and then the order, not the credit, moves the argument down. Both are needed and neither alone suffices.

### The hard questions

Hide internal obligations behind an existential at Connect. At mode None, yes, this is `Pm_none_rel`. At mode Some N the composite's map is `hforget K (Ξ1 ∪ Ξ2)` (ConnectP.v:22), so the internal entries are kept and only their protocol is forgotten. One can define the paper-facing judgment P_LF(Σ, q) := ∃Ξ. ifc_C(Ξ) = Σ ∧ P(Ξ, q) and prove P-Connect and P-Term for it, with `sem_pm_connect` constructing the composite witness. What cannot be done is to make the existential the primitive, because the criterion reads Ξ_k at every position of the run. So the figures can show Σ at the judgment head and the ghost map inside the definition. Medium-high.

Replace the order by budgets only. No. A budget bounds actions, not waiting, and two threads each waiting on the other with full budgets while a third loops is lock free on no account and violates no budget. The alternative to an order is an acyclicity invariant on the waiting graph, which Jacobs et al. prove by waiting induction over a connectivity graph (jacobs2022connectivity p18, p20), and that excludes the cyclic topologies this work exists to type. High.

Layers chosen per round. Mostly present, see §2. The remaining restriction is that an end under a pending wait keeps its point, because the criterion's hypothesis `Hstab` wants the rank of a thread that does not step to be stable. Allowing the point of a waited end to go down would need the well-founded induction in Criterion.v to be on a decreasing rank, which is a small change to the criterion and an unknown change to Connect. Low certainty, small gain.

Share more between the instances. S1.1 gives the sharing by construction. Beyond it, `hready` cannot replace `ready_p` in the deadlock-free instance because that instance has no owner, and `ready_p` cannot replace `hready` because the above form does not bound the chain per thread. Keep both and present `ready_p` as the owner-free form.

## 4. The process relation

### What holds

`MPbody` (1967 to 1976) has four clauses, P-Held `hok` under `cnt`, P-Stop, P-Ready as `ready_p` at the interface plus `hready` under `cnt`, both under ∀ W1 ⊒ W, and P-Step `MPsteps` (1945). `ready_p` is at Readiness.v:130 and `ready_t` at 124.

### What was overstated

"One obligation per step kind, each restating its Ξ update." Q-Close, Q-Select, Q-Branch, Q-Link and Q-Discard all call `hnext` (1912 to 1944). Only Q-Send and Q-Recv spell out their update, through `hsend_out`, `hsnd` and `hrecv`, and they do so because the payload environment and the arriving environment are read by V. What every clause does restate is the deadlock-free interface equation beside the update, which S1.5 removes.

### Suggestions

S4.1 Readiness into the steps. At the term level this is done. `below_end` (Readiness.v:163) sits in `mo_send`, `mo_recv`, `mo_close`, `mo_select`, `mo_branch`, and `MEsteps_ready` (1351) derives `ready_t` from them, with `MEsteps_r` and `MEsteps_fold` (1384) as the duplicates this leaves behind. In the rewrite keep only the step form and the derived lemma. At the process level `hready` is already stated through `waits`, which reads the redex, so it is a per-thread step condition in all but position. Fold it into the actor's update, an action by i on o lowers the other live ends of i and asks pt(o) ≺ pt(e)‾ for each. `ready_p` stays as the one per-state condition of the deadlock-free instance. High on the fold, medium that nothing in Connect wanted `hready` at non-acting threads (it is stated for every waiting thread, and a waiting thread is about to act).

S4.2 P-Held into the map's type. `hk_shape`, `hk_dual`, `hk_cap`, `hk_tsum` are properties of Ξ and C alone. Make them `wf C Ξ`, a predicate, not a sigma type, because a `gmap` of dependent pairs is painful in Rocq. `hk_thread`, `hk_redex`, `hk_fit`, `hk_busy` relate Ξ to q and remain the P-Held clause. `hk_tfree` and `hk_ifc` are asked by `p_term` (static/Typing.v:444 to 446) and belong to the judgment's presupposition. High.

S4.3 Arrive and matched. `mrecv_ok` (1863) asks `mpairi` of each arriving end with its dual in the union, which is `tpair` plus protocol duality up to ⊑. After `hforget K` the restricted pairs carry no protocol, and interface pairs are forbidden by `pfree`, so the only content that survives into the successor is the ticket pair, which is `hk_tsum` of the successor's `wf`. The duality conjunct is consumed by `hk_fit` of the successor through `skind_fit` (Fusion.v header). So `arrive` may reduce to "the successor is well-formed", which P-Held of the successor already asks, and `matched` of Q-Send likewise. This needs a proof that `hk_fit` of the successor follows from the two protocols being dual at the moment of arrival, which is where the conjunct is used today. Medium-low, worth an experiment.

S4.4 One readiness shape. `below_rest` and `below_end` quantify over the other ends of Θ and over F, `hready` over the other ends of thread i in Ξ and over no future. Define `below W Θ o F` once and set `hready := ∀ i o. waits q i o → ¬ link_at q i → below W (Ξ|_i) o ∅`. The Rocq already has `hpt` and `Ξ(i)` views, so this is a definition change with no new lemma. High.

S4.5 Presentation. Deadlock freedom plus a shaded ghost layer, the invariant `wf`, one readiness condition and one table of updates per event, is the right presentation, and with S1.1 it is the definition and not a theorem about two definitions.

## 5. Terminology

### What the Rocq and the paper say now

Rocq, `held`, `hok`, `hready`, `hnext`, `hstep`, `hghost`, `hrel`, `hacq`, `hforget`, `hlow`, `hdec`, `hmove`, `fuel := option nat` (types/Costs.v:10), `tix`, `point`, and comments that say "holder" and "holding thread". Paper, `\hmap` is Ξ (paper/notation.tex:144), `\howned`, `\hforget`, and the words point (163), tickets (38), counter (44), owner (18), obligation (17), credit (9), priority (2), ghost (2), budget and layer (0). The map linter bans holder, so the paper says owner.

### The proposed names, judged

Held map to owned obligations. An entry records an end's protocol, point, credit and tickets under an owner. It is not an obligation in TaDA Live's sense, where an obligation is a duty to make a state change, is ghost state in a PCM and is fulfilled only by leaving it in the shared region (dosualdo2021tada p6). Nor is it Kobayashi's obligation, which is a level, a requirement on the process paired with a capability level that is an assumption on the environment (kobayashi2006new p5). Both senses are established and neither is ours, so "obligation" would mislead a reader who knows either. The accurate word is ownership. Jacobs et al. write `own(Σ)` for the outgoing edges a vertex owns (jacobs2022connectivity p12), and TaDA Live speaks of local and environmental ownership of obligations (p6). Recommend "ownership map" Ξ, Rocq `own`, entries "owned by i", and keep "owner". High.

Points to priorities or layers. Padovani's priorities are numbers, with the convention that higher priority means a smaller number (padovani2014deadlock p2), Kobayashi's are levels in ℕ ∪ {∞} (kobayashi2006new p5), Dardha and Gay's are naturals on type constructors (dardha2018new p4). Our points are elements of a tree with duality x‾, fields x·κ and a shift x⁺, ordered by a world, and the number is the rank a ranked world assigns (types/Worlds.v:560, `w_rk`). "Priority" would promise a fixed number. "Layer" is TaDA Live's name for the position of an obligation in a user-defined well-founded partial order (p7), and it is static there. Keep "point" for the element and "rank" for its ordinal, as Criterion.v already does. High.

Counters to budgets and tickets. "Tickets" is Padovani's word for the same thing, a bound on the number of times a channel travels, lowered at each send (padovani2014deadlock p2), so keep it. For the per-end credit two established words fit. TaDA Live's impedance budget is an ordinal in the abstract state that strictly decreases at every impeding step and whose initial value the client chooses (p12), and LiLi pays delaying actions with a finite number of tokens (liang2016program p2, p3). The project word is credit, and the Rocq type is `fuel`. One word is needed in Rocq, paper and map. "Credit" is already in the paper and in every example name, "budget" has the closest published meaning. I recommend credit, because the paper and the examples use it, with a sentence in the related work that it plays the role of TaDA Live's impedance budget. Rename the Rocq type to `credit` and drop "counter" as the generic word for credit and tickets. Medium on the choice, high on having one.

### A naming scheme

| Rocq | paper | map | meaning |
|---|---|---|---|
| `own : gmap cend entry` | Ξ, ownership map | Ξ | every held end, with owner, protocol, point, credit, tickets |
| `entry` fields `own proto pt cr tk` | i : S_x^{a,m,u}, · for no protocol | same | one held end |
| `ifc C Ξ` | Σ = ifc_C(Ξ), interface | Σ | the ends off the restricted channels |
| `ends Ξ i`, `env Ξ i` | Ξ(i), Ξ|_i | same | the ends and the environment of thread i |
| `wf C Ξ` | wf | wf | entry and pair invariants |
| `held T q Ξ` | owned(P, Ξ) | owned | the clauses that read the configuration |
| `ready_p`, `below` | ready, below | same | the two readiness forms |
| `step_Ξ C ev Ξ` | Ξ →_ev Ξ' | same | the update of an event, a function |
| `ghost C Ξ Ξ'` | Ξ ⇝ Ξ' | same | release and acquire |
| `forget K Ξ` | forget_K(Ξ) | forget | protocols of K dropped, idle ends of K removed |
| `credit := option nat` | a, credit | credit | the per-end budget |
| `tix` | m, u, tickets and bound | tickets | the travel bound |
| `point`, `rank` | x, ϱ(x) | same | the order element and its ordinal |

## 6. Proof infrastructure

### What holds

theories/examples has 22143 lines, of which the lock-free files have 5803. The largest files are deadlock-free, Descent.v 1793, Copycat.v 1443, ForkJoin.v 1169. LFFlagPair.v (1006 lines) and LFValueDep.v (1291) are not step inversion, they are each a hand-written reflective checker, `fp_ok` at LFFlagPair.v:941 run by `vm_compute` at 944 over 29 states, with soundness lemmas per file and an encoding of the program as a state table (`tW`, `lW`, `tm`, `lab`). So the certificate checker exists twice, specialized, and the proposal is to write it once. D'Osualdo et al. say the same of their artifact, semantic typing proofs reason directly on the LTS and a program-logic layer would make them scalable (dosualdo2026logical p23).

### How to shape the relation

For the program logic over E. `MEbody` (1407) already has weakest-precondition shape, an irreducible term is a value and a reducible one meets one obligation per step. What a logic needs on top is a bind lemma (relation/MBind.v has one), a frame lemma over the disjoint union of environments, and one derived rule per primitive. The derived rules come out of `mo_*` directly if each is stated as precondition on Ψ, action, postcondition on Ψ'. The two things that fight this are the existential credit choices, which S2.1 removes, and the `cnt cm` wrapper on every counter condition, which is fine as long as the derived rules are stated once at the parametric mode. Keep `at_cost` indexing as it is, a logic rule per cost class.

For the checker. A closed configuration q with finite reachable set needs `MPbody` decidable on concrete data. `hok` and `wf` are decidable over finite maps. `hready` needs `W ⊢ x ≺ y` decidable, and `w_lt` (Worlds.v:578) is a disjunction over a rank function, so the checker should take a ranked world given as a computable rank. `hnext` must be a function (S2.1) or the certificate must carry Ξ' per step, and a function is better because the certificate then carries only the state table. `istep` must be enumerable, which `act` gives (Readiness.v, `red_step`). Then one file `Checker.v` proves `ok(s) = true for every reachable s → P at every level`, by the induction on the measure that LFFlagPair.v:952 does by hand, and an example is a state table plus one `vm_compute`. High that this is feasible, because two examples already do it, medium on how much of the deadlock-free examples it absorbs, since those are open components and need E, not P.

## 7. Recommended final design

State. One map `own : gmap cend entry` per judgment, with `entry` a record of owner, optional protocol, point, credit and tickets. The interface Σ, the thread views Ξ(i) and Ξ|_i and `pt` are functions of the map. The deadlock-free instance is the same map at mode None, where the clauses read `ifc` and the protocol and point fields only, so Σ is the map up to a projection, by construction and not by a bridge theorem. The invariant `wf C Ξ` holds the entry and pair conditions, shape, dual points, credit within tickets, ticket pair.

Obligations. P(Ξ, q) at level n holds when `wf C Ξ`, the configuration-reading clauses of P-Held, and either q is irreducible and is a value at `hview Ξ`, or for every W1 ⊒ W, `ready_p` at `ifc` and for every event q →ev q' there is Ξ'' with `step_Ξ C ev Ξ = Ξ'`, `ghost C' Ξ' Ξ''` and P(Ξ'', q') at the cost index of ev. The lock-free conditions of an action by i on o, the order `below` against the other live ends of i and the ability to pay, are premises of `step_Ξ` for that event, so the per-thread readiness is inside the update and not a clause. Q-Send and Q-Recv read V at the payload at the entries `step_Ξ` produces, and arrive and matched are the well-formedness of the successor if S4.3 holds.

Presentation. The deadlock-free rules are the unshaded text at mode None. The lock-free instance adds the owner tag and the counters on every entry, the `·` entries for restricted ends, `wf`, the shaded premises of `step_Ξ` and the ghost move. The paper's judgment head shows Σ through the existential of recommendation 10, and the definition shows Ξ.

### Open questions only the author can decide

1. Credit or budget as the one word for a.
2. Whether the ghost move runs after offers and links too (S2.2), which changes the figures and is an experiment in ConnectP.v.
3. Whether `arrive` and `matched` are replaced by well-formedness of the successor (S4.3), which needs a proof about `hk_fit`.
4. Whether the paper's head shows Σ with the existential or Ξ as the Rocq does (recommendation 10).
5. Whether the owner tag at mode None is an `option` or an unread field (S1.4).
6. Whether the deadlock-free examples move to a checker over P at mode None for their closed parts, or stay on E.
