# Ordinal credits, a design

2026-12-04, branch ordinal-credits off main e7a3bc91. Stage 1 is in the
tree (examples/ThunkWait.v). Stages 2 and 3 of the brief. Read with
co-tickets.md, ordinal-credits-check.md (branch n-mono) and p-xi-log.md
(O1 onwards).

## 0. Verdict

Ordinal credits lift the restriction, statically and semantically, for
one shape of program. A component receives a thunk from its environment,
runs it, and then serves an end whose partner waits. The payload type
?(∗ ⊸^ω ∗) admits every thunk of finite cost, and the served end at
credit ω + 2 pays the receive, the close and the call. Today the payload
cost is a number c or ∞. At ∞ the thread is rejected by counting and by
the relation, and at a number c the environment that sends a thunk of
cost c + 1 is rejected (§1).

The design holds. Credits, tickets, bounds, costs and the frame of E
become elements of ω^ω ∪ {∞} in Cantor normal form, sums become natural
sums, static aging stays exact (natural difference), and every decrement
in E becomes a choice of a lower value made by the E proof after the
step is known. The link argument survives because the natural sum is
commutative, strictly monotone and cancellative (§3). Adequacy keeps its
proof with an ordinal measure in place of a natural one, because Ξ_k is
fixed along the run by exist_prop at a transfinite level (§4). The typing
rules stay syntactic, and the current system embeds rule by rule (§5).

The full change is about 7000 changed lines (§6), above the 6000 of the
brief. The smallest slice that proves the example semantically still
needs the term and process relation over ordinal counters, the App and
receive compatibility lemmas and the P-Term transfer, about 3500 lines.
Stage 3 was not started. §7 lists what remains.

Closed programs gain nothing statically. A thunk built by recursion pays
c ⊕ 1 per round, and c ⊕ 1 ≤ c has no solution below ∞, so recursion
still yields ∞. A cost ω enters a derivation only by subsumption from a
number or from an interface. In a closed derivation every ω can be
replaced by the largest number subsumed into it (unverified beyond this
argument).

## 1. The example (stage 1)

examples/ThunkWait.v.

```
tw_thread  = let (f, t) = recv t⁻ in let ∗ = close t in let ∗ = f ∗ in close s⁺
tw_env k   = let ∗ = close (send ⟨tw_thunk k, t⁺⟩) in close s⁻
tw_thunk k = λu. let ∗ = u in force !∗; …; force !∗          (k forces)
```

tw_thread ∥ tw_env k ends after four synchronizations and k forces, so
every member of the family is lock free. The partner of s⁺ waits k forces.

- `tw_thread_rejected`, `tw_rejected`. At an interface with
  t⁻ : ?(∗ ⊸^∞ ∗).… and s⁺ : End, no world and no annotation type the
  thread in the lock-free mode. The call ages s⁺ by ∞, s⁺ is not idle,
  so its credit is ∞, and credit ≤ tickets makes the tickets ∞, which
  P-Term forbids.
- `tw_thunk_cost`. tw_thunk k types at no arrow of cost below k. So at a
  finite payload cost c the environment tw_env (c + 1) does not type
  against the thread's interface (the payload of a send compares costs
  exactly through crT, and aging leaves the cost of an arrow alone).
- `tw_sem_rejected` (EM). Over tw_Σ x y, with t⁻ : ?(∗ ⊸^∞ ∗).End and
  s⁺ : End, the thread is in lf_semx at no η and no R. Q-Recv admits the
  thunk λu. let ∗ = u in spin (in V through lf_thread, which takes EM),
  every force of the spin lowers the credit of s⁺ (hlow), and the credit
  is a natural number below the tickets η gives s⁺. The proof unfolds P
  along the run at finite levels and needs no adequacy.

Why the closed variant does not separate. A server that runs, in round
i, a thunk of cost i before it sends on one channel is rejected
statically today and with ordinals (the thunk of the next round is built
by recursion, c ⊕ 1 ≤ c). Semantically today's P already accepts it, in
principle, by the ghost. Between two rounds the client of the channel is
not waiting, so the ghost may release the restricted channel and acquire
it again with tickets chosen for the next round (hrel, hacq, C13). The
ghost is a run-time choice of credits for restricted channels. Ordinal
credits give the same choice at the interface, where the ghost has no
access.

## 2. What becomes an ordinal

All of ℕ ∪ {∞} in the cost layer, through one type.

```
ocr  := list nat           Cantor normal form below ω^ω, coefficients from ω^0 up,
                           no trailing zeros
fuel := option ocr         None = ∞
```

- credits a, tickets m, bounds u (co-tickets), arrow cost bounds c, box
  cost bounds, the frame d of E, the counters of Ψ and the credits of Ξ.
- The order fle is the ordinal order (lexicographic from the highest
  exponent), total and decidable.
- fadd is the natural (Hessenberg) sum, pointwise on coefficients.
- fsub a c, read by aging and capture, is the natural difference,
  pointwise, defined when c ≤ a pointwise. Aging asks the pointwise
  order (`cle c a`) in place of `fle c a`.
- fmax is the pointwise maximum, an upper bound in the ordinal order.

Ord.v is not reused. Its Brouwer trees serve as step indices, have no
decidable order and no natural sum, and annotations have to be compared
by the typing and by the algorithmic system. The counters of the
relation have to be compared with annotations (V-Sess reads fle a fm.1
and fm.2 = mt), so they live in the same type. ω^ω is the least closed
choice. The example needs ω + 2 only, and ω^2 as pairs would do for a
first slice, but a thunk that receives thunks needs ω^2 and nesting
grows the exponent.

## 3. Arithmetic

### 3.1 Lowering at a limit

A step at credit or frame ω has to pick a number. The choice is made by
the E proof, existentially, after the step and before the level.

```
mo_force   ∃ Ψ' d', mlow Ψ Ψ' ∧ flt d' d ∧ mat_cost_E n κ(force) El X W Ψ' T F d' e'
mo_send    the same for the busy ends kept and the frame
mo_recv    ∀ j Ψin, … → V j Ψin w → ∃ Ψ' d', mlow … ∧ E j …      (choice after the arrival)
mlow Ψ Ψ'  every busy end of Ψ falls (flt), every idle end keeps its counter within its tickets
```

Today these read mtick Ψ and ftick d, the exact predecessor. At a
successor the exact predecessor is one admissible choice, so every E
proof of today is an E proof of the new clauses.

The choice at a receive comes after the arrival (option (b) of
ordinal-credits-check.md). Option (a), successor credits at every
receive, breaks the monotonicity of E in the frame. E at frame n has to
imply E at frame ω for E-Sub of costs, and a body whose first step is a
receive would then need a successor frame at ω. With (b), E at frame ω
picks n − 1 at the receive.

P already lowers credits by a relation (hdec, `flt a' a`). The one exact
decrement is hrecv with `Ξ1 = hlmax i {[o]} Ξ`, the receiver's decrement
fixed before the arrival (X10). It becomes `∃ Ξ1, hlow i {[o]} Ξ Ξ1`
inside the arrival quantifier, Q-Recv reads "for every arrival, some
decrement", and mq_recv_uniform states the same. X10's counterexample is
against a decrement chosen by the environment, and the new clause leaves
the choice to the receiver. Statically nothing changes at a receive. The
natural difference never lowers a limit by a finite cost, so a typed
receive always meets successor credits (s⁺ at ω + 2 in the example).

### 3.2 tpair and tlink

```
tpair t t'   := t.m ⊕ t'.m ≤ t.u ∧ t.m ⊕ t'.m ≤ t'.u
tlink a1 t2  := t2.u + 1 ≤ a1 ⊕ t2.m
```

The natural sum is commutative, so tpair stays symmetric and the order of
the two ends never matters. The link argument needs three properties of
⊕, all true for the pointwise sum on Cantor normal forms.

- strict monotonicity, x < y → x ⊕ z < y ⊕ z,
- cancellation, x ⊕ z < y ⊕ z → x < y,
- x < y ↔ x + 1 ≤ y.

tlink_tpair_lt. From tpair t2 t, m2 ⊕ r ≤ u2, and from tlink a1 t2,
u2 + 1 ≤ a1 ⊕ m2. So r ⊕ m2 < a1 ⊕ m2, and cancellation gives r < a1.
The waiter on the dual of o1 gets the dual of o2 as partner at a credit
below a1, and the measure drops (the relink case of Hfuel, D17).

tlink_tpair. With r2 < a1 ≤ m1 and m1 ⊕ r1 ≤ ū1, r1 ⊕ r2 < r1 ⊕ m1 ≤ ū1
by strict monotonicity, and symmetrically for ū2. Ordinal addition would
fail both steps. ω + 1 = 1 + ω is false, and 1 + ω = ω breaks strict
monotonicity on the left.

Chains of links. D17's chain of relinks descends in the credits of the
waiter's partner, now in ω^ω, which is well founded.

### 3.3 Costs

E-App costs c1 ⊕ c2 ⊕ c, E-Force c0 ⊕ 1 ⊕ c, E-Case c0 ⊕ max c1 c2. A box
that forces itself needs 1 ⊕ c ≤ c, false below ∞, so spin keeps cost ∞
and LFSemSpin's rejection stands. With ordinal addition and the force
counted on the left, 1 + ω = ω would type spin at cost ω. That is the
one unsound arithmetic to avoid.

## 4. Adequacy

PAdequacy fixes one W_k and Ξ_k at every position of the run by
exist_prop at the Brouwer limit of all levels (lf_semx_uniform). The
credits of Ξ_k are ordinals now, and the measure of a pending thread t is
the credit of the dual end of its redex in Ξ_k, as today. It falls at
every action of the holder on another end (hdec, flt), at a move of the
end (hmove, flt), and at a relink (tlink_tpair_lt). Well-founded
induction on the measure replaces induction on a natural. Nothing else
in PAdequacy reads a number.

Limits are harmless here because Ξ_k is one map for every level. A
spinning thunk at frame ω is in V at every finite level (it can pick the
level as its number), but not at level ω, where the choice has to come
before every finite level below. Q-Recv at level ω + 1 receives at level
ω, so P at every level excludes the spin. lf_semx already quantifies
over all levels, and the adequacy already reads one Ξ for all of them.

The finiteness that P-Held asks (hk_cap, is_Some) reads "below ∞" and
keeps its form. tfin keeps its form.

## 5. Typing rules and conservativity

The rules keep their shape. Annotations are elements of fuel = option
ocr, the arithmetic is that of §2, and no rule gains a premise beyond the
pointwise order in aging.

```
age-sess   cle c a                   S^{a,t} ages to S^{a ⊖ c, t}
thage      cle c (te_cr e) ∨ idle    te_cr e' = te_cr e ⊖ c
E-App      cost c1 ⊕ c2 ⊕ c          fle c2 a1
E-Force    cost c0 ⊕ 1 ⊕ c
E-New      tpair t1 t2, tfin μ t1, tfin μ t2
E-Link     tlink a1 t2, tlink a2 t1
Sub-Sess   credit lowered in the ordinal order, tickets and bound exact
Sub-Arr    cost raised in the ordinal order
```

A lowering that the natural difference cannot express goes through
Sub-Sess first. ω aged by 5 is not defined, but ω lowers to n + 5 by
subtyping and then ages to n. So the pointwise premise loses no
derivation that the ordinal order would allow.

The example types at η(t⁻) with payload ∗ ⊸^ω ∗ and η(s⁺) at credit and
tickets ω + 2. The receive ages s⁺ to ω + 1, the close to ω, the call by
ω to 0, and close s⁺ acts on s⁺ itself.

Conservativity. The map n ↦ [n] on annotations commutes with every
operation on finite values (natural sum, natural difference, max, both
orders), so every derivation of today maps rule by rule, the Embed
theorem of static/Embed.v included. The semantic theorems are re-proven
over the new relation by the same proofs, with the relational
decrements of §3.1 discharged by the exact predecessor wherever a proof
of today uses it. lf_soundness keeps its statement.

## 6. Size

Counted from the lines that read fle, fadd, fsub, ftick, ctick, flt,
fpred or close a goal over fuel with lia (2564 lines today).

| directory | lines today | estimate | what |
|---|---|---|---|
| types | 4032 | 450 | Ocr.v (new, 300), Costs.v lemmas, Types.v, SessSub |
| static | 9914 | 600 | lia over fuel in Weakening, Sinst, Embed, Conservativity, ConnectN, Fundamental |
| relation | 9728 | 1400 | E clauses relational, Counters, MRules, MMono, MRedex, MBind, MFund, MClosure, MPClosure |
| compat | 26496 | 2200 | Q-Recv (b), the receive compat lemmas, PTermLF* (hcup_tick, exact mtick) |
| lockfree | 2268 | 200 | ordinal measure in PAdequacy |
| soup | 6414 | 300 | LFCompose, LFTyped, SoupCompose (or retire the soup engine) |
| examples | 15701 | 1500 | numerals as [n], lia over fuel |
| algorithmic | 2364 | 300 | constraints over coefficient vectors |
| map, paper | | 100 | formulas |
| total | | about 7000 | |

The smallest slice that proves the example semantically needs Ocr.v,
Costs.v, the relation (Relation.v with its unfolding and monotonicity
lemmas), the compatibility lemmas for receive, close and application,
and the P-Term transfer for one thread, about 3500 lines, most of it the
same edit as the full port.

## 7. What remains

- Stage 3, the port of §6.
- The positive typing of tw_thread at a finite payload cost today, as a
  check that the rejection is the uniformity alone. Not built.
- The closed-program claim of §0 (no static gain for closed programs),
  argued only.
- Whether ω^ω suffices for every program the typing accepts, or whether
  an annotation should be any Cantor normal form below ε0. ω^ω is closed
  under ⊕ and ⊖, which is all the rules use.
