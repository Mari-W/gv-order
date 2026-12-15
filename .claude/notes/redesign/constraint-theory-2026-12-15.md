# Constraint theory after D1, 2026-12-15

Branch `constraint-theory-1215` off main efac4287. Analysis only. No Rocq
definition, rule or proof changed. The branch name `constraint-theory` was
taken by the run of 2026-12-10 (commit 7be4fe5d, note
`constraint-theory-2026-12-10.md` on that branch, not on main). That note
works out the general theory (normal forms of points, the undecidable
boundary, the fragments F0, SU, PD, DM, a z3 prototype). This note answers
the narrower question of D1. Which infinite families survive once we retype,
which could become axioms, and what the smallest decidable syntax is.
Section numbers "CT10 §x" point into the 2026-12-10 note.

Status words. **Proved** means the argument is in this note. **Cited** gives
a store key and page. **Conjecture** means neither. Every retyping below is
on paper and has not been checked in Rocq.

## 0. Answer

Three of the five families from the D1 correction, and the three recursive
ForkJoin variants that D1 does not list, go away under retyping with finite
constraints and no rule change. FreshMany needs no recursion argument at all,
its family is wider than its body uses. RxChain, the recursive ForkJoin
workers and GrowRing need finite constraints once the channels that carry the
recursion are created by E-Fresh instead of E-At at a field. GrowRing also
needs its payload protocol changed to a constrained existential.

ClientServer, LFController and LFLinkServer keep a family. Each recurses at
a shift of a parameter, so at an existing point, and the facts among
existing points are fixed when their root is created. No finite Φ is closed
under the self call (proved, §1.1). No new axiom of the point algebra is
sound in every world, and the two natural candidates each contradict a
typed example (§2). The smallest syntax is therefore finite facts plus
one-parameter templates (CT10's SU). Entailment, acyclicity and
well-foundedness are decidable in polynomial time for it. The universal
queries hold_at and cons_open are decidable with a bound on witnesses, and
syntactic for every query the examples pose. Without the bound they are a
conjecture.

## 1. Option 1, finite Φ under recursion

### 1.1 When a finite Φ works

E-Rec types a box at ∀ῑ. (Φ ⇒ U) and the body sees Φ at its own variables.
A self call at instance σ asks `hold_at Γ Φ[σ]`. Γ holds Φ, the hypotheses
of the context, and whatever the body created or opened before the call.

**Criterion (proved).** Call an instance point old when it is a parameter,
a shift of one, a field of one, or any point whose root existed when the box
was entered. Facts between old points come only from Φ and the outer Γ,
because E-Fresh and E-Open add no fact between old points (`cons_open`, and
`cons_open_conservative` in static/PointSubst.v), and E-At adds no fact.

1. If every self call is at new points (roots created by E-Fresh or opened
   by E-Open in this iteration), Φ[σ] mentions only new points and old
   points of Φ's own form. Their creation constraints can supply Φ[σ], and
   a finite Φ suffices whenever each iteration's needs are finite.
2. If some self call is at a pure shift σ: ι ↦ ι + d, d ≥ 1, of a parameter
   that some fact of Φ leaves, no finite Φ works. Let o be the largest
   offset at which a fact of Φ leaves the tree of ι. Φ[σ] contains a fact
   that leaves ι at offset o + d. A path from ι + o + d starts with program
   order, which only raises the offset, and no fact of Φ, of the outer Γ
   (it does not mention ι) or of the body leaves the tree of ι above o. So
   Φ ⊬ Φ[σ]. The case of a field σ: ι ↦ (ι·κ)‾ is the same with depth in
   place of offset.

So the obstruction has two named forms. A **fixed world**, the channel
lives through all iterations and its points at every offset already exist,
so their order is fixed by the laws of its creation. And a **fact relating
all iterations at once**, the body needs at iteration k a fact that only the
creation of the root can state. Both force an infinite family. Algorithmic
plan §6.4 states case 2 for ClientServer.

### 1.2 Per example

**FreshMany, LFFreshMany** (`fmx_P`, ∃k over δ+k with δ = ι·0). No
recursion. The body acts at δ, δ+1, δ+2 (`fut (fmd 0)`, `fut (fmd 1)`,
`fut (fmd 2)` in `fm_body`), so it uses k ≤ 2 only. Program order gives
δ+j ≺ δ+2 for j < 2, so

    Φ = {ι ≺ κ, ι ≺ κ‾, ι ≺ δ‾, δ+2 ≺ κ, δ+2 ≺ κ‾}

entails every fact the body asks. The laws of main become Φ at (ρ, ρ·1),
five facts. No rule change. LF mode needs nothing more, the constraint is
finite and tree-internal at main.

**RxChain** (`rcH`, F(x) = {x·0 ≺ x‾} at x and at (x·w)‾ for all w ≠ []).
The family comes from creating c at the field ι·0 (E-At) and recursing at
(ι·0)‾, which is old. Create c by E-Fresh instead.

    c at fresh π_c,  Φ_c = {π_c ≺ ι‾}                 env [ι]
    d at fresh π_d,  Φ_d = {π_d ≺ y, π_d⁺ ≺ y | y ∈ {ι‾, π_c‾, π_c}}   env [ι, π_c]
    box precondition  ∅
    laws of main      ∅

The body closes c while it holds w, which asks π_c ≺ ι‾ (Φ_c). The send and
close on d ask d's points below the heads of w, c and c′ (Φ_d, the shape of
`rc_P` with π_c for ι·0). The child forces the box at π_c‾, a new point,
with the empty precondition. Φ_c and Φ_d have exits and no entries, so they
have no bridges, and both are tree-acyclic. (acyc-new) holds. RxChain is
typed in DF mode only, so (gen-new) is not asked.

**ForkJoin, recursive** (`fjH`, `faH`, `fbH`, not listed in D1). The same
move.

    wkr   Φ1 = {π1 ≺ ι‾},  Φ2 = {π1 ≺ π2‾, π2 ≺ ι‾},  precondition ∅
    fct   Φa = {πa⁺ ≺ ι‾},  precondition ∅
    fib   Φa = {πa⁺ ≺ ι‾},  Φb = {πb⁺ ≺ πa‾, πb⁺ ≺ ι‾},  precondition ∅

Φ2 has the entry π1 ≺ π2‾ and the exit π2 ≺ ι‾. No tree path leads from π2‾
to π2 (program order raises the offset), so there is no bridge. Even the
would-be bridge π1 ≺ ι‾ holds by Φ1. The worlds no longer descend forever
at creation. They grow by one root per iteration, each below its parent's
dual, and stay finite at every step.

**GrowRing, LFGrowRing** (`rg_P`, five facts at every pair `rreach`able
from (ι₁, ι₂)). The calls are at (X·0, (X·1)‾) and (X·1, (Y·0)‾), all old.
Creating a and b by E-Fresh is not enough on its own. The protocol
`Sch = µα. ?(α@x·0).Close` fixes the payload at the field of the carrier, so
the received end z is at X·0, an old point. The comment of GrowRing.v
already writes the paper protocol with an existential payload. Take

    Sch' = µα. ?(∃κ. C_pay ∧_{(x·0)‾} α@κ).Close
    C_pay = {(x·0)‾ ≺ κ‾,  κ+1 ≺ (κ·0)‾}

where x·0 is the payload point of the carrier (pscoped 1) and the lower
bound (x·0)‾ keeps the payload visible (`hbot` false, so `below_ty` can
hold). Then, conjecture, ring types at

    P(X, Y) = {Y ≺ (Y·0)‾,  X+1 ≺ (X·0)‾}                        precondition
    Φ_a = {X+1 ≺ π_a, (Y·0)‾ ≺ π_a‾, π_a‾ ≺ (π_a·0)‾, π_a+1 ≺ (π_a·0)‾}   env [X, Y]
    Φ_b = {X+1 ≺ π_b, X+1 ≺ π_b‾, π_b+1 ≺ (π_b·0)‾, π_b‾ ≺ (π_b·0)‾}     env [X]
    laws of main = P(ρ, ρ‾) = {ρ‾ ≺ (ρ·0)‾, ρ+1 ≺ (ρ·0)‾}

The send of a on y asks Y ≺ (Y·0)‾ (P), and packing a asks C_pay at π_a with
carrier Y and the lower bound below π_a‾ (Φ_a). Closing x at X+1 asks X+1
below the heads it holds, (X·0)‾ for z (P), π_a for a′ (Φ_a), π_b and π_b‾
(Φ_b). The call at (κ, π_b‾), κ opened from z, asks P there, which C_pay
(κ+1 ≺ (κ·0)‾) and Φ_b (π_b‾ ≺ (π_b·0)‾) give. The call at (π_b, π_a‾)
asks P there, which Φ_b and Φ_a give. The three cross facts of rg_F
(X+1 ≺ Y·0, X·1, (X·1)‾) become the entries of Φ_a and Φ_b. Every Φ has
entries and tree facts and no exit, so no bridge. The tree facts raise the
depth, so each Φ is acyclic and well-founded, and (gen-new) holds by
`wf_new_gen`. Open for LFGrowRing: whether credits and tickets of the
existential payload go through. No rule change, but the type of ring
changes. The term is the same.

**ClientServer, LFClientServer, LFClientServerSplit** (`cs_P`, `cs_L`,
`csw_L`). Self call at (ι⁺, κ⁺, ζ), case 2 of §1.1. The body needs
ι ≺ κ‾ (and κ ≺ ι⁺‾), so Φ ≠ ∅. Obstruction proved. The laws at main are
infinite for the same reason. a and b are created once, and any finite set
of facts from name ρ to name ρ·0 relates ρ+k to (ρ·0+k)‾ only for k up to
the largest source offset.

**LFController** (`ctl_P`, `ctl_L`). ClientServer plus ι+k ≺ χ‾ and
κ+k ≺ χ‾ for the idle control end, held across every action. Obstruction
proved as for ClientServer. The χ facts are ceilings, the whole channel
below one point. No finite set gives them, by the same argument.

**LFLinkServer** (`ls_P`, `ls_L`, ι+k ≺ ((ι+k)·0)‾). Self call at ι⁺, case 2.
The generator sends c, which the protocol places at the field of the
carrier, so every round needs the carrier at offset k below the dual of its
own field. An existential payload does not help here, unlike GrowRing. Its
lower bound must still be a field of the carrier (pscoped), and the carrier
is the long-lived accept channel. Obstruction proved.

## 2. Option 2, built-in axioms

An axiom here means a fact schema added to the generators of `sw_lt` and
`slt` for every world, as program order is now.

**No new axiom is sound in every world (proved).** `sworld` admits any facts
between constant-rooted points. Program order is the only within-name
relation that can be added. Same name and a smaller offset is already
ordered, any polarity, and any other within-name fact closes a cycle with
it. For a schema A that relates two different names, pick an instance
u ≺ v. The world with the single fact v ≺ u is acyclic under program order
alone (one fact between two names) and cyclic with A.

So an axiom would be a restriction on worlds, checked by new_ok, P-Term and
P-Connect with the axiom included. Its price is every typed program whose
laws contradict it. The candidates the families suggest fail on that test.

| candidate | covers | contradicts |
|---|---|---|
| x ≺ (x·κ)‾, a point below the dual of its own field | ls_P and ls_L completely, cy_L, parts of tu_L, bit_L, fwdh_fact, rg_F's Y ≺ (Y·0)‾ | SharedRoots.v `Wop` holds (0·0)‾ ≺ 0, the world of the typed P'(e, f) that closes the field channel first (`hcomp'_typed`, `opposite_df`). With the axiom 0 ≺ (0·0)‾ ≺ 0 |
| x ≺ x·κ and x‾ ≺ x·κ | the existential-payload variant of LinkServer | ForkJoin `fj_L` holds ρ·0 ≺ ρ |
| x·κ ≺ x‾, field below the parent's dual | fjF, rcF | Cycle `cy_L` and LinkServer need ρ ≺ (ρ·0)‾ and ρ‾ ≺ ρ·0 |
| shift invariance, x ≺ y implies x⁺ ≺ y⁺ | cs_L, ctl_L periodic parts | ReplyField `rf_L` holds ρ ≺ ρ·0 and (ρ·0)⁺ ≺ ρ⁺, so the closure gives ρ⁺ ≺ (ρ·0)⁺ ≺ ρ⁺ |
| ceiling, x+k ≺ y for all k once x ≺ y | ctl_L, cs_L ceilings | ReplyField `rf_L` again. From ρ ≺ ρ·0 the ceiling gives ρ⁺ ≺ ρ·0 ≺ (ρ·0)⁺ ≺ ρ⁺ |

Verdict. Option 2 adds nothing beyond program order. Shift invariance per
fact, opted into by the program, is fine. That is a template with a
parameter, which is option 3.

## 3. Option 3, a decidable theory for what remains

### 3.1 What remains

After §1 the families left are those of ClientServer (three files),
LFController and LFLinkServer. Every one is a finite set of templates in one
parameter k ∈ ℕ, and every point term mentions k at most once.

- periodic, k on both sides at the live offset: ι+k ≺ (κ+k)‾, κ+k ≺ (ι+k+1)‾
- ceiling, k on the source only: ι+k ≺ ζ, ι+k ≺ χ‾, α+k ≺ ρ·1
- frozen, k on both sides, once live and once frozen in a field name:
  ι+k ≺ ((ι+k)·0)‾ (LFLinkServer only)

A template with k on the target only is never needed. It is implied by its
instance at k = 0 and program order.

This is CT10's SU. Path families (PD) and the rreach family (DM) are not
needed once the retypings of §1.2 are adopted.

### 3.2 Literature checked

| key | page | used for |
|---|---|---|
| haase2009reachability | pdf:p2, pdf:p3 | one-counter automata (add(a), zero tests). Reachability NL-complete with unary updates |
| kosaraju1988detecting | pdf:p1, pdf:p2 | zero cycles in a static graph with integer labels in polynomial time, by an LP over edge multiplicities |
| horbach2017universal | abstract | Presburger arithmetic decidable in double exponential time |
| bouajjani1997reachability | pdf:p5, pdf:p7 | pre* of pushdown systems polynomial, Büchi emptiness polynomial. Only needed if path families are kept |

No paper in the store states that the reachability relation of a
one-counter automaton is Presburger-definable. Haase et al. reduce the
parametric (existential) question to existential Presburger arithmetic with
divisibility (pdf:p5) and do not settle the universal one. So the unbounded
universal queries stay a conjecture, as in CT10 §3.2.

## 4. Recommendation

### 4.1 Syntax

    Φ ::= {φ₁, …, φₙ}                       finite set
    φ ::= s ≺ t                             a fact
        | ∀k. s ≺ t                         a template, k ∈ ℕ
    s, t ::= point terms over ρ, ι, x⁺, x‾, x·κ, and at most one occurrence
             of k per term, as an offset (x+k) or inside a field ((x+k)·κ)

`bcs` becomes this syntax with a denotation into the current
`fact → Prop`, so every existing proof keeps its statement. Worlds take the
same syntax for their laws, because laws are E-Fresh constraints at
constants. Equality of constraints (`ty_eq_dec`, the `o_bcs` oracle) is
syntactic on a normal form (sorted, duplicates removed).

Together with the retypings of §1.2 (FreshMany, RxChain, recursive
ForkJoin, GrowRing) this keeps every currently typed example. Without them
the syntax has to add path families over field words, and the GrowRing
family needs automatic structures (CT10 §3.4), whose decidability is not
verified in the store.

Smaller variants. Dropping frozen templates loses LFLinkServer only.
Dropping templates altogether loses ClientServer, LFClientServer,
LFClientServerSplit, LFController and LFLinkServer, which include the two
programs that motivated ordinal ranks.

### 4.2 Decision procedures

Let G be the facts and templates of W, of the instantiated Γ and of the
constraint under test.

| query | procedure | complexity | status |
|---|---|---|---|
| `slt` for finite G | graph over facts, edge (a,b) → (a',b') when b ⊑ a', ⊑ the same-name smaller-offset order (`slt_path`, plan §4.1) | O(|G|²) per query | proved |
| `slt` with templates | one-counter automaton, control states = template endpoint patterns, counter = the parameter, program order = add(+1) at live holes | NL in unary encoding (haase2009reachability pdf:p3), so polynomial | proved, CT10 Prop 3.2 |
| `slt` with live templates only | min-offset fixpoint per (name, polarity), edge functions o ↦ max(b, o + d) for periodic, o ↦ b for ceilings, guarded o ≤ a for facts. Values are naturals and only decrease | pseudo-polynomial | proved (finite descending domain) |
| `tree_acyclic`, `sacyc` | a cycle either passes a point below the largest constant (finitely many, each an `slt` query) or stays above and projects to a static cycle of total label 0 | polynomial (kosaraju1988detecting pdf:p1, k = 1) | proved, CT10 Prop 3.3 |
| `well_founded (new_step C)`, `swf` | reverse edges. Infinite descent visits a low point twice (a cycle) or follows a static cycle of label ≥ 0 above all constants | polynomial (max mean cycle) | proved, CT10 Prop 3.4 |
| `hold_at Γ C xs` | per goal fact of C[xs]. A finite goal is one `slt` query. A template goal ∀k. s(k) ≺ t(k) is a universal query. (a) Subsumption: a template of Γ whose instance at k + j covers the goal for all k, a shift check on two terms. (b) Witnesses of at most L facts give a ∀∃ Presburger sentence | (a) linear. (b) decidable, double exponential (horbach2017universal abstract) | (a) proved sound. (b) proved. Unbounded: conjecture |
| `cons_open W Γ m C` | bridges are pairs (entry, tree path, exit). With finite C at most |C|² bridges, each an `slt` query (`cons_bridges`, plan §4.2). With templates each bridge is a one-parameter family, one universal query | as hold_at | finite proved. Templates as hold_at |
| `new_ok None` (DF) | `tree_acyclic` and `cons_open` above | polynomial plus the universal queries | as the parts |
| `new_ok (Some _)` (LF) | `well_founded` above, plus ∃Sr (`gen_new_rel`). If no fact of C leaves the tree, `wf_new_gen` gives Sr. Otherwise Sr is needed only on the finite set D of tree points below an exit source, and partners can be sought in the finite pool of points of G | wf polynomial. Sr exponential search over D and the pool | no-exit case proved. Pool restriction conjecture (CT10 §3.1) |

What the examples need from this table. Every template goal of a `hold_at`
in the examples is discharged by (a). The self calls of ClientServer,
LFController and LFLinkServer instantiate at a uniform shift, and the
instance of a template at k + 1 is in the template (`exists (S k)` in
`ls_gen_body`, k + 1 in `cs_box_typed`). The calls from main instantiate C
at the arguments, and the laws are C at those arguments. Every constraint
with templates in the examples is tree-internal (cs_L, csw_L, ctl_L, ls_L
have no outer point), so `cons_open` is vacuous and (gen-new) follows from
well-foundedness. The partner search meets only finite constraints with
exits (GenNew's tu_C and te_C, and the finite Φ of §1.2 that have exits,
RxChain's Φ_c and Φ_d and ForkJoin's Φ1, Φ2, which are DF only).

### 4.3 Inference

D3 asks constraint solving at the end. For box constraints the orbit of
CT10 §6.2 applies. Collect the needs N of the body, and close N under the
self-call substitutions. With fresh instances (the retyped examples) the
calls add nothing and Φ = N restricted to the parameters. With a uniform
shift by d the orbit is N with ι + dk, a template, and the self-call
`hold_at` is subsumption by construction. Any other call pattern falls back
to the E-Rec annotation, which D3 keeps anyway.

## 5. Open

1. The retypings of §1.2 are on paper. FreshMany is a one-line change of
   `fmx_P`. RxChain and the ForkJoin workers replace `d_new_at` at a field by
   E-Fresh with E-Open. GrowRing changes the protocol, and its LF version has
   unchecked credits and tickets on the existential payload.
2. The unbounded universal queries, ∀k. Γ ⊢ s(k) ≺ t(k), over templates.
   Conjecture: decidable. For live templates only, the function from a start
   offset to the least offset reached in a name is eventually min(C, o + D),
   which would reduce the query to finitely many k and one linear test.
   Sketch only. No cited result on Presburger-definable one-counter
   reachability relations.
3. The partner relation of (gen-new) for constraints with exits, finite or
   with templates (CT10 §3.1). Needed by no example with templates.
4. Whether to adopt the retypings in Rocq before the port of `bcs`, or to
   port with path families first and retype later. The first keeps the
   syntax at F0 plus templates from the start.
5. A rule that lets the world gain facts between existing points
   (lazy laws) would remove the fixed-world obstruction of ClientServer and
   LinkServer. It breaks conservativity of opening, which the soundness proof
   uses. Not pursued.
