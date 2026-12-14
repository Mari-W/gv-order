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
 ### Types and rules

    T ::= … | Иι. T                         | TFresh (T : ty)      one point variable, like ∃ι

    E-New    Δ unlimited   tpair m1 m2   tfin m1   tfin m2   S contractive
             ──────────────────────────────────────────────────────────────  (e_new)
             Γ ; Δ ⊢ new : Иι. (S_ι × S̄_ι̅)

    E-At     Γ ; Δ ⊢ e : Иι. T                 ⟹  Γ ; Δ ⊢ e : T[p]            (e_at, any point p)
    E-Fresh  Γ ; Δ ⊢ e : Иι. T   new_ok Γ Φ    ⟹  Γ ; Δ ⊢ e : ∃ι. (Φ ∧_⊥ T)   (e_fresh)

    Sub-Fresh   Γ, ι ⊢ T ≤ T'  ⟹  Иι. T ≤ Иι. T'     (sub_fresh)
    Lower-Fresh (Иι. T) − c = Иι. (T − c)              (age_fresh)

The old rules are the lemmas `e_new_ex` (E-Fresh over E-New, the old E-New word for word), `e_new_at` (E-At over E-New, at any point) and `e_new_fld` (its instance at a field, the old E-New-Field word for word), in static/Typing.v, and `d_new`, `d_new_fld` keep their statements in static/Conservativity.v over the DF rules `d_new_fresh`, `d_at`, `d_fresh`. `tcontr (Иι. T) = tcontr T`, `heads (Иι. T) = heads_down 1 (heads T)` as for ∃ι, И is neither unlimited nor tfree, `skel (Иι. T) = skel T` in the credit skeleton. Sub-Fresh exists so that ≈ stays a subtype step both ways (`teq_tsub_both`), Lower-Fresh so that `tage_df` and `tage_0` stay total; no example needs either. (ii), E-At, is taken: it makes field creation a derived form, and it is sound because creation at any point is sound ([Em_new_fld], [Erel_new_fld]).

Decision on (i) and (ii): two rules. Their side conditions differ, and one rule would need a syntactic category of placements in the paper. The relation states them as one clause over placements ρ ::= p | fresh Φ (`place`, `placed T ρ` in types/Types.v, `place_sem W ρ` in relation/Readiness.v, where `new_sem` moved from compat/Redex.v).

### The E clause and the fundamental theorems

    V⟦Иι. T⟧(v)                 = False                         (Vm_fresh_iff: no value has a И type)
    E⟦Иι. T⟧_W(e)               = ∀ W1 ⊒ W. ∀ ρ. place_sem W1 ρ → E⟦T⟨ρ⟩⟧_{W1}(e)    (Em_fresh_iff)
    T⟨p⟩ = T[p]        T⟨fresh Φ⟩ = ∃ι. (Φ ∧_⊥ T)     place_sem W p = ⊤    place_sem W (fresh Φ) = new_sem W Φ

The body of one unfolding of E (`MEbody`, `Ebody`) is now a conjunction `(plain T → stop ∧ step) ∧ (∀ T0, T = Иι. T0 → E at every placement)`. A `match` on T was rejected by the strict-positivity check of `MEind`. The continuation of a step keeps its type, so the step clause never sees a И type; the И clause reads the inductive E at the placed types, which have fewer leading И or none, and are at most one constructor larger (`fdesc`, `fdesc_tsize`). The monotonicity lemmas of the fixpoint (`MEbody_mono`, `MEtop_mono`) read their type hypothesis at every `fdesc`-descendant of T instead of at T alone.

E-New in the fundamental theorems is `Em_new_fresh` / `later_new_fresh`: at a placement p the world stays and `Em_new_fld` applies, at a placement fresh Φ the world grows and `Em_new_any` applies, with excluded middle only at a ranked world, as before. E-At and E-Fresh are the two projections (`msemL_at`, `msemL_fresh`, `later_at`, `later_fresh`), with `new_sem_of` for the semantic constraint. The rules whose conclusion type flows from a premise (E-LetU, E-LetP, E-Case, E-App, E-Force, E-Open, E-Inst-*) keep their compat lemmas: the primitives they go through (`Em_bind`, `Erel_bind`, `Em_beta`, `Em_fstep`, `Em_ty_mono`, `Em_cle`, `Em_cover`, `ME_step` of the renaming) are proved at every type by induction on the number of leading И, from a `_plain` version at the plain types. E-Sub at a И type is `Em_tsub` / `Erel_tsub`, placement by placement, by the same induction, with the inclusion of values read at the witness of the existential for a fresh placement. Both theorems keep their statements.

### The placement restriction

No value has a И type, so И stands only in computation positions: the type of a judgment, the result of an arrow and the body of a box, where E reads it. In every value position it is excluded by a premise `plain T` (`plain`, types/Types.v, "T is not a И type"):

    E-Abs   plain T   (the argument, the type of the variable)
    E-App   plain T   (the argument)
    E-Pair  plain T1, plain T2
    E-Inj   plain T1, plain T2
    E-Pack  plain T   (the body of the existential)
    E-Conj  plain T

These six are the smallest set. E-App, E-Pair, E-Inj, E-Pack and E-Conj are forced: without them the theorem is false (⟨new, e⟩ at (Иι. T) × U terminates at a value of a type that has no values, and a variable x : (Иι. T) ⊸ U of Δ, which the theorems take as given, could consume `new`). E-Abs is the author's "never as the type of a variable"; soundness does not need it, a variable of a И type is dead, but it keeps И out of Δ by construction. Nothing is asked of E-Var, E-LetU, E-LetP, E-Case, E-Open, E-Sub, E-Inst-* and E-Force, so Иι. T flows through let and case bodies and out of an arrow or a box. An abstraction never has a И type, under any chain of ∀ῑ, ∀ᾱ, ⇒ (`typed_abs_nofr`, static/Inversion.v, with `nofr`), which E-Gen-Pt/Sess/Imp use. The derived E-Let (`e_let`, `d_let`) and `let_intro` gain the premise `plain T1`: a let-bound term of a И type is excluded.

**The refinement from the discussion with the author (И where the relation reads E).** The candidate "И only where the relation reads E: the top of a term's type, the codomain of ⊸, the body of □; never where it reads V: variables, arguments, pair and sum components, payloads, under ∃/∧/∀" is exactly the set of six premises above. The codomain of ⊸ and the body of □ carry no premise (E-Abs restricts the argument only, E-Box and E-Rec restrict nothing), so

    λ_. new : Unit ⊸ Иι. (S_ι × S̄_ι̅)        E-Abs over E-New, plain Unit

types, and `(λ_. new) ∗ : Иι. (…)` by E-App, placed per call by E-At or E-Fresh. A box `□ new : □(Иι. …)` types the same way, placed at each force. It is sound: both fundamental theorems (`typed_sem`, static/Fundamental.v; `typed_msemL`, relation/MFund.v) go through with these premises, because the compatibility lemmas for arrows and boxes read the result through E (`later_app`, `later_force`, `msem_app`, `msem_force` take any result type), while those for pairs, sums, packs and conjunctions read a component through V and take `plain`. It is smaller than "top only": "top only" would add `plain U` to E-Abs and E-Box. Under ∀ῑ/∀ᾱ/⇒ no premise is needed because E-Gen-* type abstractions only, whose types are `nofr` (`typed_abs_nofr`); a И body under a quantifier never arises. Case (1) of the discussion, Иι. T with ι not free in T, is not treated specially: such a type is still excluded from value positions by `plain`, and it is not needed, since E-At at any point gives the body T itself. Decision taken: the refined restriction, as implemented.

### Changed statements

E-New's own statement changed (constructor `e_new`, now at Иι. (S_ι × S̄_ι̅), no constraint); the old one is the derived lemma `e_new_ex`, and E-New-Field is `e_new_fld` (over `e_new_at`). No theorem or example statement changed. Lemmas whose statements changed, with the reason:

- `plain` premises on the constructors E-Abs, E-App, E-Pair, E-Inj, E-Pack, E-Conj (static/Typing.v), on the algorithmic rules `a_app`, `a_pair`, `c_lam`, `c_inj`, `c_pack`, `c_conj` (algorithmic/Algo.v), on the inference rules `i_app`, `i_pair`, `i_lam`, `i_inj`, `i_pack`, `i_conj` (algorithmic/Infer.v), on the embedding rules `n_abs`, `n_app`, `n_pair`, `n_inj`, `n_pack` (static/Embed.v), and on the derived rules `e_let`, `d_let`, `let_intro`, `d_abs`, `d_app`, `d_pair`, `d_inj`, `d_pack`, `d_conj`, `eta`, `eta_df`, `e_pack_ex`, `d_pack_ex`, `box1_typed`, `boxg_typed` (examples/Tools2.v): the value positions (the restriction above).
- `Ebody`, `MEbody` (relation/Relation.v) are now a conjunction (plain case, И case); `Ebody_intro`, `MEbody_intro`, `Ebody_elim`, `Erel_body_elim`, `Em_body_elim`, `Erel_iff_ready`, `Em_iff_ready`, `Erel_step`, `Em_step`, `Erel_stop`, `Em_stop`, `Erel_ty_mono`, `Em_ty_mono`, `Erel_teq_1`, `Erel_teq` (compat/Blind.v), `Erel_bind`, `Em_bind`, `Erel_bind_acts` (plain T and plain U), `Erel_beta`, `Em_beta`, `Erel_fstep`, `Em_fstep`, `Erel_S_intro`, `Em_S_intro`, the `later_*` lemmas of compat/LiveRules.v and the `msem_*` lemmas of relation/MSem.v that read a component through V take `plain T`; their general forms for any type exist where needed (`Erel_bind`, `Em_bind`, `Erel_beta`, `Em_beta`, `Erel_fstep`, `Em_fstep`, `Erel_ty_mono`, `Em_ty_mono`, `Erel_teq_ty`, `Em_fle`, `Erel_step_desc`, `Em_step_desc`, `Erel_teq_desc`, `Em_teq_desc`), proved by induction on the depth of И (`fdepth`).
- `Ebody_mono`, `MEbody_mono`: the hypothesis on X ranges over the И descendants of T (`fdesc`, relation/Readiness.v); `ME_step`, `Econv_step`, `E_step`, `CE_step` take V at every descendant.
- `tsize` (relation/Relation.v) counts Иι. T as two constructors, so that a placement never grows a type (`fdesc_tsize_le`).
- `new_sem`, `gen_new_sem`, `acyc_new_sem` moved from compat/Redex.v to relation/Readiness.v (the relation reads them in `place_sem`).
- examples/Descent.v: `PV R σ (Иι. T) v = False`; `spo_new` takes `plain T` and descends to `Qnew` (a placement of a И derivation of new, `fspo`); `spo_pair` records `plain T1`; `new_PV` takes `plain T` (its callers have it from E-Pair, E-App and E-LetP). New: `fspo`, `fspo_sem`, `typed_new_desc`, `typed_new_shape`.
- The algorithmic layer: `ANew C S m1 m2` and `ANewF x κ S m1 m2` are replaced by `ANew S m1 m2`, `AAt p t`, `AFresh C t` (the old forms are the notations `ANewC`, `ANewF`); rules `a_new`, `a_at`, `a_fresh`; surface forms `INewB`, `IAt`, `IFresh` with `strip_at`, `strip_fresh`. Statements of `algo_sound`, `algo_complete`, `alg_sound`, `alg_complete`, `syn_det`, `chk_det`, `syn_dec`, `chk_dec`, `ssyn_*`, `schk_*`, `styped_iff*`, `syn_df`, `infer_sound`, `infer_complete`, `letnew_principal`, `infC_principal`, `infer_acyc_principal` unchanged.

### Build

Full remote build of theories/ (every file and CheckAll.v) passes. 451 `Print Assumptions` lines, all "Closed under the global context", no axiom. The lemmas added to CheckAll.v for this change: `e_new_ex`, `e_new_at`, `e_new_fld`, `typed_abs_nofr`, `d_new_fresh`, `d_at`, `d_fresh`, `d_new`, `d_new_fld`, `Em_fresh_iff`, `Vm_fresh_iff`, `Em_step_desc`, `Em_teq_desc`, `msem_new_fresh`, `msem_at`, `msem_fresh`, `msemL_at`, `msemL_fresh`, `Erel_step_desc`, `Erel_teq_desc`, `later_new_fresh`, `later_at`, `later_fresh`, `Em_new_fresh`, `Em_new_fld`, `typed_new_desc`, `fspo_sem`, `new_PV`.

### Open

- `map2tex.py` run against the regenerated `paper/rocqrefs.tex` now emits `\rocq{…}` references in the heads of the `appdef` blocks (events, duality, session equivalence, ordinals, annotated terms, algorithmic judgments), and these break the preamble (`Missing number … \mitGamma` at `\begin{document}`). paper/gen is kept as the docs agent generated it, with the revision stamp set to 4895bd0 by hand; the generator or `\mapblockhead` needs a fix before the next regeneration.
- The talk's relation frames do not yet show V-Fresh and E-Place (recorded in .claude/notes/talk/conventions-2026-12-10.md).

### Newly typable programs

A channel factory `λ_. new : Unit ⊸ Иι. (S_ι × S̄_ι̅)` and a boxed one `□ new : □ (Иι. …)`, placed at each call or force by E-At or E-Fresh (E-Abs and E-Box leave the result type free). Under the old rules a factory fixes the constraint or the field at its definition. Nothing in the examples needs this yet; no new example file.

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
