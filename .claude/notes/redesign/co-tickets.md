# Co-tickets, a design (no implementation)

2026-12-03, main c73a63fa. Paper and code reading only, nothing built.
Background in the worktree agent-a1feeb26720478d65 (branch n-mono),
ordinal-credits-check.md, p-xi-log.md M1 and M2, lockfree/NMono.v. Read
against main's relation/Relation.v, static/Typing.v, types/Costs.v,
relation/Counters.v, lockfree/PAdequacy.v, soup/LFCompose.v, and the WIP
of drop-more (06f968c7, log D1 to D5) and algorithmic (plan §3.3, §6.12).

Claims marked (unverified) were not checked beyond the argument given.

## 0. Verdict

The idea works, with one change of representation. Store in each end
its own bound u, an upper bound on the sum of its tickets and those of
its dual end, and not the co-ticket d. The co-ticket is u − m. The two
readings agree on every inhabited entry, and the bound has three
advantages.

1. The embedding of today's system is the identity with u := N, also
   for annotations above N. The co-ticket form loses those (§3.4, a
   concrete derivation).
2. Every condition that reads N today reads u of an entry instead, in
   the same shape (`tsum_ok`, `lgt`). The proofs change where they read
   a ticket number and nowhere else.
3. u travels with the tickets, never changes during the life of an end,
   and every move, refill and decrement that keeps the tickets keeps it
   too. With tickets and bound stored as one pair t = (m, u), most of
   P's update machinery needs no edit (§6.1).

No clause of V, E or P at mode Some reads a global bound. The typing
judgment keeps only the mode (deadlock-free or lock-free), which E-New,
P-Term, `new_ok`, `wok` and `sinsts` read already. P-Connect asks the
cut condition and no common N, so components typed independently
compose. NMono's composite is accepted. I found no counterexample to the
invariant.

## 1. Definitions

### 1.1 Tickets and bound

An end carries credit a, tickets m and bound u, with a, m, u ∈ ℕ ∪ {∞}.
Write t = (m, u) and call t the tickets of the end. Three predicates
replace every read of N.

```
tcap a t     := a ≤ t.m ∧ t.m < ∞                     (hk_cap, arrivals)
tpair t t'   := t.m + t'.m ≤ t.u ∧ t.m + t'.m ≤ t'.u   (tsum_ok N m m')
tlink a1 t2  := t2.u + 1 ≤ a1 + t2.m                   (lgt N a1 m2)
```

Arithmetic in ℕ ∪ {∞} as `fadd` and `fle` (Costs.v). At u = ∞, `tpair`
holds and `tlink a1 t2` holds only when a1 + m2 = ∞. In the lock-free
mode tickets are finite, so an end at u = ∞ is never linked. In the
deadlock-free instance every annotation is ∞ and both predicates hold.

Today's `lgt None a m = True` must not survive as `tlink`. At a finite
mode with u = ∞ it would let a link through with no bound, and the
relink case of adequacy would fail. This is the only definitional
change beyond renaming.

The invariant, for both ends o, ō of every channel whose two entries
are known and not both idle.

```
(Inv)  m(o) + m(ō) ≤ u(o)     equivalently  m(ō) ≤ d(o) := u(o) − m(o)
```

`tpair t(o) t(ō)` is (Inv) at o and at ō.

### 1.2 Why (Inv) is preserved

- Creation. E-New picks t1, t2 with `tpair t1 t2`.
- Send, refill, decrement, spawn, hand-over. The entry moves or its
  credit changes. t is untouched.
- Re-acquisition (hacq, hopen, hlink's second case). A fresh entry with
  a chosen t. P-Held at the result asks `tpair` for restricted pairs
  (hk_tsum). hopen and hlink acquire an idle end only, and idle pairs
  are exempt as today (`mpairi`).
- Link of o1 with o2 by one thread, at credits a1, a2, tickets m1, m2,
  bounds u1, u2, with dual ends ō1, ō2 at tickets r1, r2 and bounds
  ū1, ū2. The link asks `tlink a1 t2 ∧ tlink a2 t1`. Afterwards ō1
  (renamed to o2) and ō2 are the two ends of one channel.

```
r2 ≤ u2 − m2 < a1 ≤ m1 ≤ ū1 − r1     so  r1 + r2 < ū1
r1 ≤ u1 − m1 < a2 ≤ m2 ≤ ū2 − r2     so  r1 + r2 < ū2
```

  The steps use (Inv) at o2, the link, hk_cap, (Inv) at ō1, and the
  mirror image. All four ends' invariants are read, so each end needs
  its own u. The first line is also the relink fact of adequacy, the
  waiter on ō1 gets ō2 as partner at counter ≤ r2 < a1. This replaces
  `lgt_tsum_lt` and `link_tsum` (Costs.v) by
  `tlink_tpair_lt : tlink a1 t2 → tpair t2 t → a1 < ∞ → t.m < a1` and
  `tlink_tpair : … → tpair t̄1 t̄2`.
- Link where o2 is an interface end. The same computation holds across
  the cut with the environment's (Inv) at ō2, given by P-Connect. The
  interface entry of o2 changes from t2 to t̄1, as it changes from m2 to
  r1 today.
- Cut. (Inv) for a cut channel is `tpair (η o).t (η ō).t`.

### 1.3 Value and term relation

Entries of Ψ become ((S, x), (a, (m, u))). End types become
S_x^{a,m,u}, in Rocq `TSess S x a t` with t : fuel * fuel, so the arity
of `TSess` and `TE` stays four.

- V-Sess. Entry tickets equal to the type's, t_entry = t (today
  `fm.2 = mt`, unchanged text with the new type). Credit at least a,
  `ssub` as today.
- O-New (`mo_new`). `∃ S π W' t1 t2, … ∧ cnt cm (λ _, tpair t1 t2 ∧
  t1.m < ∞ ∧ t2.m < ∞) ∧ …` with entries ((S, π), (t1.m, t1)) and
  ((dual S, π̄), (t2.m, t2)). Finiteness was implied by
  `tsum_ok (Some N)` and must now be stated. P-Held needs it at the
  successor.
- O-Link (`mo_link`, `lok`). `lok φ os` asks `tlink p1.1 p2.2 ∧
  tlink p2.1 p1.2` of the counters p1, p2 of the two linked ends.
- Spare, F-Tick, `cact`, `cabove`, `fspare`. They read credits only. No
  change.
- Refill (`refill`, the continuations of `mo_send`, `mo_recv`,
  `mo_select`, `mo_branch`). The end goes back to (t.m, t), today
  (m, m). `ctick` and `mtick` keep the second component, so they keep u.
- Arrows. `ccall` asks `f'.2 = f.2`, which with the pair covers u. No
  change.
- Boxes. `cnt cm (λ N, sinsts N ss)` reads only whether N is ∞. With the
  mode it reads the mode.

E reads no N. The only number E compares against u is the credit of a
linked end.

### 1.4 Process relation

An entry of Ξ is t:S_x^{a,m,u} for an interface end and t:x^{a,m,u} for a
restricted end (protocol field `sres`, C12).

| today (mode Some N) | with bounds |
|---|---|
| hk_cap: `is_Some a ∧ a ≤ m ∧ m ≤ N` | `tcap a t` |
| hk_tsum: restricted o, `tsum_ok N m m'` | `tpair t t'` |
| hlinkok, hlink case 1: `lgt N a1 m2 ∧ lgt N a2 m1` | `tlink a1 t2 ∧ tlink a2 t1` |
| hstep new: `tsum_ok N m1 m2` (gone on drop-more, D5) | nothing, hk_tsum at the result |
| hacq, hopen, hlink case 2: `≤ N` (gone on drop-more, D5) | nothing, hk_cap and hk_tsum at the result |
| mpair: `tsum_ok N m m' ∧ ssub (dual S) S'` | `tpair t t' ∧ ssub (dual S) S'` |
| mpairi, mrecv_ok | through mpair, no N |
| Q-Recv arrivals: `mwf Ψin ∧ m ≤ N` | `tcap a t` for each arrival |
| Q-Send held sent restricted ends: `tsum_ok N` with the dual | `tpair` |
| Q-Send released sent ends (X19): `a ≤ m ≤ N`, `mpairi N` | `tcap a t`, `mpairi` |
| mode `cm : option fuel`, read as `Some (Some N)` | `cm : option unit` (stage 8) |

`hdec`, `hlow`, `hmove`, `hown`, `hlmax`, `hpay`, `hsend_out`'s carried
part, `hforget`, `hrel`, `hready` keep `en.2.2` and need no edit.
`hsend_out`'s "idle ∧ a' ≤ m" reads `en.2.2.1`.

Paper form (figures proc-conds, proc-obl). held_N becomes held, its
ticket line `m + m' ≤ N` becomes `m + m' ≤ u ∧ m + m' ≤ u'`, the cap
`a ≤ m ≤ N` becomes `a ≤ m < ∞`, matches_N becomes matches with the
same two replacements, hacq_N loses its bounds (as on drop-more), and
Q-Link reads `a1 + m2 > u2 ∧ a2 + m1 > u1`.

### 1.5 Static typing

The judgment Θ ; Γ ; Δ ⊢^F_{W,μ} e : T ▷ c with μ ∈ {df, lf}, Rocq
`option unit` (today `N : fuel` read for its value in E-New, E-Link,
P-Term, P-Connect, and for None-ness in `new_ok`, `wok`, `sinsts`).

```
E-New      tpair t1 t2      μ = lf → t1.m < ∞ ∧ t2.m < ∞     new_ok_μ W Γ C   scontr S
           ⊢ new : ∃ρ. C. S_ρ^{t1.m, t1} ⊗ S̄_ρ̄^{t2.m, t2}
E-New-Fld  the same premises on t1, t2
E-Link     e : S_x^{a1,t1} ⊗ S̄_x̄^{a2,t2}     tlink a1 t2     tlink a2 t1
E-Send/Recv/Sel/Bra   result end at (t.m, t), today (m, m)
Sub-Sess   t' = t (tickets and bound exact, as tickets today)
P-Term     μ = lf → (η o).t.m < ∞ for o ∈ dom Σ   (today (η o).2 ≤ N)
           restricted c ∈ C0 at t, t' with tpair t t' and μ = lf → finite
P-Connect  ∀ o ∈ dom Σ_C. tpair (η o).t (η ō).t   (the cut condition)
```

`iann` becomes `cend → fuel * (fuel * fuel)`, credit and tickets.
`khalf N` (every interface end at N/2) becomes `λ _, (⌊N/2⌋, (⌊N/2⌋,
N))`, a lemma and no rule.

The two finiteness premises are the mode reads that remain. No rule
reads a number other than the annotations of its own types.

E-New has one premise more than a single `tsum_ok`, because `tpair`
checks both bounds. Two bounds at creation are the general form. With a
single u for both ends E-New would lose derivations where the two ends
flow into contexts that fix different bounds. No program of today needs
it, because today all bounds equal N.

Sub-Sess keeps u exact. Raising u is sound (it only makes links harder,
and V would then read u_entry ≤ u). It would need one more monotonicity
lemma in MMono (E closed under lowering u in entries). Nothing needs it
for the embedding, so it stays out (minimal rules). (Unverified that no
example wants it.)

### 1.6 Where N remains

Nowhere in a clause or rule. After stage 8 the relation's mode is
`None` (deadlock-free) or `Some tt` (lock-free), and the typing mode is
df or lf. The soup engine of soup/ (Soup.v, SoupStep.v `ktsum_ok N`,
LFAdequacy.v) states its own results at N and is not on the path of
`lf_soundness` (which goes through PAdequacy). It can stay at N or be
retired. Only `tkmenv` (SoupCompose.v) changes, it places (t.m, t).

## 2. Restricted ends, release and re-acquisition

- Entries. A restricted entry is t:x^{a,m,u}. Tickets on restricted ends
  stay (drop-more D1 kept them with a counterexample). The bound cannot
  replace them, because (Inv) and the relink fact read m(ō) of a
  possibly restricted ō2. D1's lesson carries over. The link must read a
  quantity of the dual end that is constant and closed under raising the
  credit, and that is m. With bounds the link reads a1, m2 and u2, all
  three monotone in the right direction (raising a1 helps, m2 and u2 are
  constant), so `Pm_cup` (raising credits within tickets) stays true.
- Release (hrel, hlink's release case, hforget's idle ends). Entries
  leave Ξ. Nothing to keep.
- Re-acquisition by the ghost (hacq). Both ends at chosen entries, the
  bounds chosen with the tickets. hk_tsum at the result asks `tpair`.
  This is sound because C13 forbids re-acquiring a channel some thread
  waits on, and a later link reads the fresh u under (Inv), which hk_tsum
  guarantees.
- Re-acquisition of one idle end (hopen at an offered send, hlink's
  second case for an interface o2). Chosen t, only `tcap` at the result.
  The pair with the environment's end is idle and exempt, as today.
  Idleness propagates through links (`sdual` with a Skip end gives Skip),
  so an idle pair never feeds a live link. (Unverified for `ssub S2 S'`
  in hlink's second case. Today's design relies on the same property.)
- hforget at a receive. An interface entry becomes restricted with its t.
  `mrecv_ok` gave `tpair` for the pair, so hk_tsum holds at once.
- If drop-more removes restricted tickets after all. Then the bounds
  have nothing to bound, and the design needs restricted tickets back.
  One variant would avoid u on restricted entries. For a restricted
  channel both entries are known, so the tightest bound m(o) + m(ō) is
  computable, and the link could read a2 > m(ō1) directly when o1 is
  restricted. It splits the link clause into restricted and interface
  cases and needs a bound invented at every extrusion (hopen, Q-Send's
  Θe). Not recommended. The uniform field costs one hk_tsum conjunct and
  keeps one link clause.

## 3. The static system

### 3.1 The judgment and soundness

The typing judgment loses N and keeps μ. Lock-free soundness reads

```
lf_soundness η W p T : ∅ ⊩^η_W p : T → lock_free p
```

with EM and FC as today. `lf_semx η R Σ p T` and `lf_sems η W Σ p T`
lose N. A component is typed over its interface at its own annotations
η|Σ. P-Connect asks the cut condition on η over Σ_C and nothing shared,
so two components typed independently compose when their cut
annotations satisfy `tpair`. `connect_n` keeps its shape.

### 3.2 The algorithmic system

The global unknown N goes. Per creation, m1, m2, u1, u2 with
m1 + m2 ≤ u1 and m1 + m2 ≤ u2. Per link, a1 + m2 ≥ u2 + 1 and
a2 + m1 ≥ u1 + 1. Per cut, the two sums. Per lock-free creation and
interface end, m < ∞ (today N ≠ ∞, once). Tickets and bounds are equal
along the flow of an end (Sub-Sess exact), so one (m, u) per created end.
Still linear over ℕ ∪ {∞}, existential Presburger after the ∞ case
split. No constraint mentions a shared unknown, so the system splits by
connected components of the flow graph. The fixed split of §6.12
(N/2 at interface ends) disappears, because interface annotations are
inputs. The algorithmic agent's `lgt N a1 m2` in Algo.v becomes
`tlink a1 t2`, `tsum_ok N m1 m2` becomes `tpair t1 t2`, and `sinsts N`
reads the mode.

### 3.3 Expressiveness

Embedding (forward). Let ⌜·⌝_N map every annotation (a, m) to
(a, (m, N)), in Θ, Δ, T, η, and inside the payload types of session
types. For finite N, `tpair ⌜m⌝ ⌜m'⌝ ⟺ tsum_ok N m m'` and
`tlink a ⌜m⌝ ⟺ lgt N a m`, both literally. So every derivation at a
finite N maps rule by rule to a derivation at lf, including annotations
above N. The deadlock-free instance maps through `conservative`
(Conservativity.v) to `dftyped`, where every annotation is ∞ and both
predicates hold. A derivation at N = ∞ with finite annotations need not
map, because `tlink` at u = ∞ asks a + m = ∞. `dftyped`, the
deadlock-free judgment, is unchanged.

One rule is not a direct translation. E-Box asks the body at every
instance ss with `sinsts`. The target quantifies over instances whose
payload types carry any u, not only ⌜ss⌝_N. The proof would type the
body at the generic instance in the source, translate, and instantiate
with `typed_sinst` in the target. (Unverified. It needs the generic
instance to satisfy `sinsts` and `typed_sinst` to port, which reads only
the annotations at TSess nodes, and those are untouched by an instance.)

Examples. FlagPair, LFFlagPair, LFController, LFValueDep, LFLink
(`lk_typed` at every N ≥ 1) and the rest of examples/ type through the
embedding. LFSemSpin enters through P-Term-gen with a hand-made E and
ports with u := N in its entries. None of this was rebuilt.

Converse fails. NMono's composite, link⟨c⁺, d⁻⟩ ∥ close e⁺ at the fixed
interface c⁺, d⁻ at credit and tickets 1, e⁺ at 2. It is in no
`lf_semx` at any N (`nm_compose_none`). With bounds, η'(c⁺) = η'(d⁻) =
(1, (1, 1)) and η'(e⁺) = (2, (2, u)) for any u. `tlink 1 (1, 1)` holds
(1 + 1 ≥ 2), close reads no bound, and the composite types by P-Term
twice and P-Connect over the empty cut. An environment must then hold c⁻
and d⁺ at tickets 0, as it must at N = 1 today.

Closed programs. I did not find a closed program typable with bounds
and at no N, nor an argument that none exists. Tickets are shared along
flows (recursion, payload types), so per-channel bounds might not fit
one N. (Open.)

### 3.4 Why not the co-ticket field

With d stored and the link reading a1 > d(o2), the derivation at N = 3

```
λp. link p : (S_x^{0,5} ⊗ S̄_x̄^{0,4}) ⊸ 1
```

types today (0 + 4 > 3, 0 + 5 > 3) and has no counterpart, because
0 > d is false for every d. As an internal lambda a derivation can pick
other annotations. As a payload type inside the session type of a fixed
interface it cannot, so the open judgment loses it. The function is
never called at N = 3 (no end with tickets 5 exists), so the loss is
vacuous code only, but it is a loss. d with a bottom value ⊥ (no dual
can exist) repairs it and is then isomorphic to u. The bound u gets the
same without a new type and keeps today's arithmetic.

## 4. Monotonicity and N-freedom

The aim of M1 is reached by removal. No clause reads N, so
P_{Some N} and P_{Some N'} are one relation, and after stage 8 there is
no parameter left.

- Second source of M1, Q-Recv's arrivals. Today Q-Recv admits arrivals
  with tickets ≤ N, so P at N says nothing about larger ones. With
  bounds an arrival needs `tcap` (credit within finite tickets) and,
  when the receiver holds its dual, `mpairi`. Nothing else bounds it.
  V fixes its tickets and bound to the payload annotation exactly, so the
  only arrivals V admits and Q-Recv refuses carry an ∞ ticket, which no
  sender produces at mode lf (hk_cap, X19's `tcap`). The finiteness
  test is a mode fact, not a bound. P must now hold for every finite
  arrival. The receive compat lemma derives Q-Recv from E's `mo_recv`,
  which already quantifies over every Ψin with V and no cap. (Unverified
  that no proof of P, in PTermLF* or Fusion, bounds credits uniformly by
  N. Check the 49 uses of hk_cap and hk_tsum first.)
- V on both sides of P. P-Stop and Q-Send read V positively, Q-Recv
  negatively, and E inside V read `lok N`. With bounds, V and E read the
  entries' (a, t), which are data of Ψ on both sides. There is no
  external parameter, so no step-indexed monotonicity argument is
  needed. P is anti-monotone in an interface entry's u, which is
  harmless because η fixes it and composition never adjusts it.
- Monotonicity in credits stays as today (`Pm_cup`), now with `tlink`
  monotone in a1.

## 5. Ordinal credits afterwards

Bounds remove the only clash between finite N and ordinal credits, the
anti-monotone E-Link. For ordinals the sum a1 + m2 in `tlink` and the
sums in `tpair` need natural sums. Switch the stored field to d with ⊥
at that point (isomorphic, §3.4), and the link compares two ordinals
with no sum. What co-tickets leave is the decrement at a limit credit.
X10/C4 fix the receiver's decrement before the arrival, and E's
`mtick` takes the predecessor at every action. Option (a) asks a
successor credit on every other live end at a receive and changes no
clause of P. Option (b) turns Q-Recv into "∀ arrivals ∃ decrement" and
changes Q-Recv, `mq_recv_uniform` and the compat proofs of the receive.
Both make `mtick` a choice a' < a at a limit and need the choice threaded
through PTermLF* (`hcup_tick`). The static side still needs credit
variables bound to a received number for the delayed server. I would
take (a).

## 6. Implementation plan

### 6.1 Representation

`TSess S x a t` and `TE S x a t` with t : fuel * fuel (tickets, bound).
Counters stay pairs (a, t), entries ((S, x), (a, t)). Consequences.

- Every site that carries tickets unchanged (`en.2.2`, `fm.2`, `mt`)
  carries the bound for free. hdec, hlow, hmove, ccall, ctick, sub_sess
  and the TSess cases of every substitution need no edit.
- Every site that reads the ticket number fails to type-check
  (`fle a en.2.2`, `(m, m)`, `tsum_ok N m m'`) and becomes `en.2.2.1`,
  `(t.1, t)`, `tpair t t'`. Rocq finds them all.
- `fuel * fuel` for t keeps `lia`-friendly projections. A record would
  read better and cost a projection lemma per use. Pair first.

### 6.2 Stages

Branch co-tickets off main after drop-more and algorithmic are merged.
Both touch the same lines (drop-more Relation.v P-part, compat/,
PAdequacy, HeldForms. algorithmic Typing.v, Contexts.v, Algo.v). Starting
earlier means rebasing a mechanical change across two semantic ones.

| stage | files | checkpoint | changed lines |
|---|---|---|---|
| 0 | inventory of hk_cap, hk_tsum, lgt, tsum_ok uses, and of proofs that bound credits by N | list in the log | 0 |
| 1 | types/Costs.v (tcap, tpair, tlink, two link lemmas), Types.v (TSess, iann, khalf), static/Contexts.v (TE, tenv_ofk, tenv_df) | types/ and Contexts build | 150 |
| 2 | static/Typing.v rules, Conservativity, Inversion, Weakening, Sinst, Hiding, ConnectN, Skeleton, Constants, FundamentalProc | static/ builds, `conservative` and `typed_sinst` proved | 350 |
| 3 | relation/Counters.v, Relation.v E and V, MRules, MMono, MRedex, MFund | term fundamental theorem builds | 300 |
| 4 | Relation.v P (hok, hlinkok, hlink, mpair, mq_send, mq_recv), MPClosure, compat/HeldForms | relation/ builds | 250 |
| 5 | compat/ (Fusion, Connect*, PTermLF*, ConnectLink) | compat/ builds | 900 |
| 6 | lockfree/PAdequacy (relink case), soup/LFCompose, LFTyped, LFConnectN, SoupCompose (tkmenv) | `lf_soundness` builds | 150 |
| 7 | examples/ (annotations, η), NMono.v restated as a positive theorem (the composite is in `lf_semx`), CheckAll | full build, CheckAll green, Print Assumptions closed | 500 |
| 8 | mode types, typing `N : fuel` to `option unit`, relation `cm : option fuel` to `option unit`, `cnt cm (λ N, …)` to `cnt cm …` | full build | 600, mostly mechanical |
| 9 | docs/explorer gen and map, paper formulas in figures value-rel, typing-core, process-typing, proc-obl, proc-conds | map check 0 errors, paper 0 errors | 150 |

Total about 3000 to 3500 changed lines, half of them mechanical (stages
1, 7, 8). For comparison, drop-more D4 (a sum type for restricted
entries) was estimated at 5k to 7k. 1535 lines of theories/ match the
affected names today (compat 391, examples 379, soup 189, static 176,
relation 145). Stages 1 to 7 keep `N` as an unused parameter, so every
intermediate build states its theorems with N and can be compared to
main. Stage 8 removes it in one sweep.

### 6.3 Risks

1. Finiteness. Proofs that got `is_Some m` from `m ≤ Some N` need it from
   `tcap` or the two lf premises. Missing a premise shows up late, in
   PTermLF* (P-Term's transfer from E to P).
2. `lgt None` is True today and `tlink` at u = ∞ is not. Lemmas or
   examples that type a link at N = ∞ with finite annotations break.
   They have to go through `dftyped` instead.
3. Uniform credit bounds. If Fusion (`Pm_gfuse`) or PAdequacy bounds a
   set of credit vectors by N (pigeonhole, D1's EM remark), the
   per-entry tickets have to serve instead. They are finite, so the
   argument should survive. (Unverified.)
4. E-Box in the embedding (§3.3). Only needed for a conservativity
   theorem, not for soundness.
5. Merge order. Stage 5 overlaps drop-more's compat/ work line for line.
   Start only after drop-more is on main and built.
6. Paper and map. "the bound N" appears in the paper prose and captions.
   The author writes the prose. Stage 9 changes formulas only and lists
   the sentences that mention N.

### 6.4 Not done here

No Rocq. No check of the closed-program question (§3.3). No check that
Sub-Sess with raised bounds is wanted by any example.
