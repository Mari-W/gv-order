# Creation decoupled, 2026-12-14

Branch split-fresh, from split-ex 05658fc2. The first run (below, "Settle-first results") settled that E-Fresh as a context rule over an arbitrary term is unsound, and that creation at any point is sound. The author then decided: freshness is a binder on the type of a computation, and there is one creation rule. The second run implements that. Its design is the first section, the settle-first results follow unchanged.

## Design of the second run

### Notation

The binder is written Иι. T, the "new quantifier" of Gabbay and Pitts (anonndnew, anonndnominal). Reasons.

- The type says what `new` does: it creates a point ι that the program has not seen. Gabbay and Pitts write И a. φ for "φ holds of a fresh a", and prove the some/any property (Prop 4.10 of anonndnew): a fresh name satisfies φ for some name iff for every name outside the support. E-Fresh below is exactly the "any" half read on placements: a fresh point can be placed under every consistent constraint Φ, so `e : Иι. T` gives `e : ∃ι. (Φ ∧_⊥ T)` for every Φ that (wf-new) accepts.
- ν of the π-calculus restricts the scope of a name inside a process. Nothing is restricted here. The scope of ι is the body T, as for ∃ι and ∀ι, and the point escapes through the existential that E-Fresh produces. ν would also collide with the reduction `new → ⟨c⁺, c⁻⟩`, which creates a channel, not a point, and with (νc) in the process syntax.
- Next to the other formers the glyph reads as one more quantifier over points: ∀ι. T chooses a point per use, ∃ι. T hides one, Иι. T has one that does not exist yet. Φ ⇒_l T and Φ ∧_l T keep their place as the constraint formers under the quantifiers.
- Where the design departs from Gabbay and Pitts: E-At places the new point at an existing point p (`e : Иι. T ⟹ e : T[p]`). For a name quantifier this is false (a fresh name differs from every name in the support). Here it is sound because creation at an existing point is sound in both modes (settle-first results, part (b)), and it is what makes field creation a derived form. The note says so where the rule is introduced.

Macro: `\tyfresh` in paper/notation.tex, the Cyrillic И in the colour of types, like `\tyand` and `\tyexists`.

Rule names: E-New (the one creation rule), E-Fresh (placement at a fresh base under Φ), E-At (placement at an existing point). The pair E-Fresh/E-At are the two placements of one principle, and the relation states them as one clause over placements. They are two rules because their side conditions differ (E-Fresh asks (wf-new), E-At asks nothing) and because a single rule would need a syntactic category of placements in the paper.
 ## Settle-first results (first run)

## Settle-first results (first run)

The first brief asked to settle (a) and (b) before porting and to stop if either fails. (a) fails for arbitrary e. This section records the obstruction, the weakest side condition that removes it, and the answers to the follow-up questions.

## Rules under discussion

    E-New-At   Δ unlimited   tpair m1 m2   tfin m1   tfin m2   S contractive
               ⟹ Γ ; Δ ⊢ new : S_p × S̄_p̄                      (any point p)

    E-Fresh    Γ, ι, Φ(ι) ; Θ ; Δ ⊢ e : T    new_ok Φ    ι ∉ Θ, Δ, F, T
               ⟹ Γ ; Θ ; Δ ⊢ e : T                              (scope only, as letregion)

E-New would be the derived form E-Fresh over E-Pack(ι) over E-Conj over E-New-At ι. Its conclusion ∃ι. (Φ ∧_⊥ S_ι × S̄_ι̅) names no free ι, so the escape condition holds.

## (a) The world does not grow before e runs

E and V give a fresh point no place to appear before the first step.

- The stop clause of `MEbody` (relation/Relation.v) reads `irred e → V W Ψ T e` at the world W itself. No world above W is offered.
- Of the step obligations (`mo_beta`, `mo_force`, `mo_new`, `mo_spawn`, `mo_send`, …), only `mo_new` concludes in a world W' ⊒ W. Every other one reads its continuation at the world of the step.
- The fundamental theorems grow the world only inside the creation step. `Erel_new` and `Em_new_any` (compat/Redex.v, relation/MRedex.v) take the step `new → ⟨c⁺, c⁻⟩` first and build the grown world afterwards (`gen_new_ext`, `aw_exists`).

So E-Fresh over a term whose first step is no creation has no world in which Φ(ι) holds. Concretely, in DF mode take Γ with two points x1, x2 and Φ = {x1 ≺ ι, x2 ≺ ι}. Φ is (wf-new), since both facts point into the tree, the tree is acyclic, and Φ has no bridge. Then

    Γ, ι, Φ ⊢ ∗ : ∃ι'. ((x1 ≺ ι' ∧ x2 ≺ ι') ∧_⊥ Unit)    by E-Unit, E-Conj, E-Pack(ι)

and E-Fresh would conclude the same type under Γ. V at that type asks a point π of the current world W with W ⊢ x1 ≺ π and W ⊢ x2 ≺ π. If σ sends x1 and x2 to two roots that W does not rank, the only facts about them are program order on their own roots, so no such π exists and the case of E-Fresh in `typed_sem` cannot be proved. The same holds in LF mode. This is an obstruction of the proof through the relation. I did not look for a closed program that deadlocks.

Φ = true needs no growth, see below.

### The weakest decidable side condition

E-Fresh is sound when every step that e can take first is a creation. Then the world can grow at that step, as at E-New. The argument, at the level of E and so for both modes:

    Em_pregrow  (all steps of e are LNew)  (e has an LNew step)
                (∀ W1 ⊒ W. ∃ W2 ⊒ W1. E W2 Ψ T F d e)   ⟹   E W Ψ T F d e

Proof by `Em_S_intro`. e is not irreducible. It is ready by `ready_tau`. The only obligation is `mo_new` at W1, and `Em_step` at W2 gives `mo_new` at W2, whose world W' ⊒ W2 ⊒ W1 serves for W1. For E-Fresh, W2 is the growth of W1 by `gen_new_ext` (ranked) or `aw_exists` (strict), under `new_sem_of`, and the premise holds at W2 with ι := π. ι ∉ Θ, Δ, F, T lets the type and environments stay as they are.

The syntactic condition is that e = K[new] for an evaluation context K whose left siblings are syntactic values (`is_val`, so no variable there).

    new_first new            = true
    new_first (App e1 e2)    = new_first e1 || (is_val e1 && new_first e2)      (Pair alike)
    new_first (LetU e1 _), (LetP e1 _), (Case e1 _ _), (Inj _ e1), (Op _ e1) = new_first e1
    otherwise false

A variable in a left position is excluded. The relation does not know that a variable of a typed term is grounded by a value. Without that, `App (Var 0) new` under γ 0 = a non-value steps first in γ 0. This is the only gap between `new_first` and "every instance steps first by a creation".

The condition is a syntactic premise of a typing rule, like `is_abs` of E-Gen-Pt. It adds nothing to the relation. But it ties E-Fresh to `new` again. A rule over arbitrary e needs a different relation, one in which every step and the stop clause may move to a world above (∃ W' ⊒ W at each obligation). That is a change of the relation, not a clause about terms, and it touches every lemma of relation/ and compat/. I did not try it.

Cost of `new_first` in the port. E-Fresh then applies to App, Pair, LetU, LetP, Case, Inj and every Op, not only to `new`. Every inversion lemma of those shapes (static/Inversion.v, Skeleton.v, Descent.v `spo_*`, Rejects.v, ThunkWait.v, LFSemSpin.v, SemBranch.v) gets a step that adds a point and its facts to Γ. In Descent this step needs world growth inside `spo_sem`, whose statement keeps one world R today. With the side condition `e = new` instead, only the inversions of `new` change, and E-Fresh is the old E-New with its formers split apart.

## Φ = true is admissible

Scope-only E-Fresh at Φ = true has no side condition. From Γ, ι ⊢ e : T with ι ∉ Θ, Δ, F, T, `typed_pinst` (static/PointSubstTyped.v) at σ = pclose [p] 1 pvar, for any point p, gives Γ ⊢ e : T. `hinst W σ (hc_open 1 bcs_true Γ) Γ` holds because σ fixes the points of Γ and bcs_true has no facts. The shifted Θ, Δ, F and T unshift to themselves. This is the pattern of `hinst_gen_box`. Semantically it needs no growth because V at ∃ asks a witness but no world membership.

## (b) E-New-At at any point

Sound in both modes, with no change to the relation.

- `Em_new_fld` (relation/MRedex.v) and `Erel_new_fld` (compat/Redex.v) are stated for any point y. So are `msem_new_fld` (relation/MRules.v) and `later_new_fld` (compat/LiveRules.v). The cases of `typed_msemL` and `typed_sem` only rewrite `pt_inst_dual` and apply them. The world stays, the ends start at their tickets (`tnew`), and the session type is the one of the rule.
- The skeleton rule `sk_new` is already at any point `pd`. `inv_new` hides the point. Descent's `spo_new` names x·κ, and its field case of `new_PV` reads PV at σ(x·κ), which holds for any point.
- The restriction to fields is a design statement in the header of static/Typing.v ("the facts about x·κ were fixed with the base of x"). No proof depends on it that I found. Two creations at one point were already possible at a field (PointReuse.v), so the widening adds no new kind of sharing.
- At a fresh base ι under E-Fresh, `new` is E-New-At ι, and at run time the channel lands at the point π that the growth placed, by `Em_new_fld` at π. The tree of π is ranked by the growth, so the fields ι·κ are as before. Tickets are untouched by E-Fresh.

What remains to check for (b) is the rejection results. They are statements that certain programs are not typable, and widening a rule can only type more. Rejects.v, ThunkWait.v, LFSemSpin.v and `sbv_rejected` reach `new` through `inv_new`, which already forgets the point, so I expect no change. This was not built.

## Can E-Open split the same way

No. The obstruction of split-ex stays where it was. E-Fresh can be scope only because ι is bound by the rule itself. `typed_pinst` lifts σ under the binder to `pup 1 σ`, so ι stays a point that Γ says nothing about, and new_ok is read outside the binder. An E-Open split into an ∃-open and a separate ∧-elimination puts the ∧-elimination under the binder of the ∃-open. There ι is an ordinary point of Γ. The ∧-elimination alone is the case m = 0 of `cons_open`, which asks Γ ⊢ Φ for every fact of Φ, and Γ does not prove facts about the opened ι. A premise "Γ states no fact about ι" is not stable under `typed_pinst`, which may send ι to a constrained point (split-ex-2026-12-13.md, section on the bridge condition). Freshness in the sense of E-Fresh does not help either. The witness of an opened value is an existing point of the world, whose facts V already put there, and no world grows at an open. The bridge condition serves conservativity (`opened_cons` and the rejections), not the fundamental theorems, and it has to be read where the witnesses are not yet in scope, which is the ∃-open.

## Decision needed

1. Keep E-Fresh with `new_first e`, and port with E-Fresh in every inversion of the evaluation shapes, including world growth in Descent's `spo_sem`.
2. Keep E-Fresh with the side condition `e = new`. The port is then the size of split-ex.
3. Change the relation so that every step and the stop clause may grow the world. E-Fresh then needs no side condition. This reproves relation/ and compat/.
