# Algorithmic system: decisions, drafted with the author (2026-12-15)

State on main (2c10cf76): theories/algorithmic is bidirectional with every
intro and elim explicit (IGenP/S/C, IInstP/S/C, IPack, IConj, IOpen, IAt,
IFresh, IRec, IAsc). It infers only the tickets of new (finite candidate
search), empty instances and the witness of a pack that binds no point.
It is decidable relative to seven oracles (algorithmic/Oracles.v): slt,
hold_at, cons_open, new_ok, equality of bcs, CFST equivalence and CFST
subtyping.

Open list, in the order we take them:

1. Constraints as syntax.
2. Entailment Γ ⊢ x ≺ y as a graph search.
3. Overall style: bidirectional with local inference, or global constraint generation.
4. Gen nodes inserted when checking against ∀ / ⇒.
5. Inst of ∀ι inferred by matching.
6. Inst of ∀ᾱ: explicit or restricted.
7. Placement of new (E-At or E-Fresh with Φ) inferred, Φ = the generated facts.
8. Costs and bounds (ε, a, h, l) as least solutions.
9. E-Rec keeps its annotation.
10. CFST subtyping: equivalence only, or an oracle.

## D1. Constraints are finite syntax everywhere (decided 2026-12-15)

`bcs` becomes a finite list of facts x ≺ y (with its point environment),
in the declarative system too, not only in the algorithm. Reason: a
constraint as a predicate `fact → Prop` makes equality of types
undecidable (ty_eq_dec compares constraints) and needs the oracles
o_bcs, o_hold, o_cons, o_new and part of o_slt. With finite syntax these
become finite searches, and only the two CFST oracles remain. All
examples already use finite constraints. Cost: a port of Points.v and
everything that builds constraints.

Correction (same day): the claim "all examples use finite constraints" is
wrong. Infinite families occur in LFLinkServer (`ls_P`, ∃k over offsets
sh k), FreshMany (`fmx_P`, ∃k over fmd k), RxChain (`rcH`, ∃w over field
paths), GrowRing (`rg_P`, an inductive reachability `rreach`), and per
algorithmic-plan.md 6.4 also ClientServer (`cs_P`) and LFController with
their lock-free versions. A plain finite list loses these programs. D1 is
reopened: constraints become syntax, but the syntax needs schematic facts
(families over an offset k and over a field path w). Decidability of
entailment over such schemas is open and has to be settled first.

## D3. Bidirectional checking plus constraint solving (decided 2026-12-15)

Checking stays bidirectional. Hidden choices (points of ∀ι instances,
placement Φ of new, costs and bounds) are not guessed. The algorithm
emits order facts and cost inequalities and solves them at the end, as in
region or lifetime inference. Annotations only at recursion (E-Rec) and
at top-level signatures.

## D4. Gen nodes are inserted automatically (decided 2026-12-15)

Checking a λ against ∀ι.T, ∀ᾱ.T or Φ ⇒ T introduces the quantifier.
IGenP, IGenS and IGenC leave the surface syntax.

## D1, settled (2026-12-15)

Constraints become syntax: a finite set of facts plus one-parameter
templates ∀k. s ≺ t, k at most once per point term, live or frozen in a
field (constraint-theory-2026-12-15.md). Order of work: first retype
FreshMany, RxChain, ForkJoin (recursive) and GrowRing with finite Φ in
Rocq, which checks the paper argument; then port `bcs` to the syntax with
templates, with a denotation into the current predicates.

## D11. Two tiers: decidable core plus a solver backend (decided 2026-12-15)

Core: finite facts plus one-parameter templates (D1), decided by graph
search and one-counter reachability, complete. Backend: richer constraints
(inductive families, unrestricted templates) go to a solver that returns
a certificate Rocq checks. Sound, not complete; unknown means rejected.

Encoding by query direction (draft, to discuss):
- Entailment Γ ⊢ x ≺ y and hold_at: `fl` (static/Contexts.v:138) is an
  inductive definition, i.e. Horn clauses. Encode it as constrained Horn
  clauses over linear integer arithmetic (points as tuples of integers:
  name, polarity, offset; field paths need algebraic datatypes). A found
  derivation is an `fl` derivation, the certificate. Inductive families
  such as GrowRing's rreach are Horn rules directly.
- Acyclicity and well-foundedness (sacyc, swf, new_ok): the sound
  direction is a witness. Find a ranking r with r(a) < r(b) for every
  fact. With templates and affine r(k) = αk + β this is ∃∀ linear
  arithmetic, which Farkas' lemma turns into a linear program. The ranking
  is the certificate. Incomplete when no affine ranking exists.
- Bridge condition with templates: a universal entailment ∀k. s(k) ≺ t(k).
  Needs a derivation uniform in k (shift-subsumption or induction). Not a
  standard solver query; open.
- Restricting the model class (e.g. affine ranks) is unsound for
  entailment, because there the solver must refute all counter-models.

D11, which query needs what (2026-12-15):

| query | checks | mode | encoding |
|---|---|---|---|
| bridge condition (cons_open) | opening adds no facts between existing points (conservativity) | DF and LF, premise of E-Open | entailment, Horn clauses; with templates a universal ∀k. s(k) ≺ t(k), open |
| acyclicity (sacyc, acyc_new) | the facts form a strict order | DF and LF | ranking into ℤ |
| well-foundedness (swf, LF part of new_ok) | no infinite descending chain | LF only | ranking into ℕ |

The bridge condition is not about ranks. Ranks appear only for acyclicity
and well-foundedness. With finite facts the two coincide; with templates
they differ (ι ≻ ι⁺ ≻ ι⁺⁺ ≻ … is acyclic and not well founded). In LF the
ranking a solver finds is the rank ϱ that the adequacy proof uses as its
outer measure (lf-presentation-2026-12-15.md), so the certificate is the
object soundness needs. Affine ranks miss families that need faster
growth (e.g. k²); that incompleteness is confined to LF with templates.

D11, revised by the author (2026-12-15): only LP. No Horn-clause solver
tier. Entailment, hold_at and the bridge condition stay with the
combinatorial core of D1 (graph search, one-counter reachability for
templates, uniform derivations for templated bridges). Linear programming
is used only for rankings: acyclicity (ℤ) and LF well-foundedness (ℕ),
affine ranks r(k) = αk + β found via Farkas' lemma, the ranking as the
certificate. Inductive families such as GrowRing's rreach are out of
scope; the retyped GrowRingFin needs none.
