# Fold readiness into the session steps (branch fold-ready, 2026-12-10)

Branch `fold-ready` off main 2aaa01d7. Two changes to E, in the plain
body (`Ebody`, relation/Relation.v) and in the counting body (`MEbody`,
which also carries the lock-free mode). Every statement in CheckAll.v
stays as it is.

## 1. Two cases (task 1)

Before.

    Ebody W Θ T F e := ∀ W1 ⊒ W.
        (irred e → V_W1(Θ ⊢ T, e))
      ∧ (¬ irred e → ready_W1(Θ ∣ F, e))
      ∧ Esteps W1 Θ T F e

After.

    Ebody W Θ T F e :=
        (irred e → V_W(Θ ⊢ T, e))
      ∧ (¬ irred e → ∀ W1 ⊒ W. ready_W1(Θ ∣ F, e) ∧ Esteps W1 Θ T F e)

The value case at W says the same as the value case at every W1 ⊒ W
because V is monotone in the world (`Vm_mono`, relation/MClosure.v, and
`Vrel_mono`, relation/Closure.v). The steps of an irreducible term are
vacuous, so the guard on the step case loses nothing. One-unfolding
lemmas over an abstract reader VN keep the shape. The lemmas that read
the value case at a later world (`Em_mono`, `Erel_mono`) use `Vm_mono`.

## 2. Readiness as step conditions (task 2)

The order condition of a session step on o at point x, in world W, over
Θ and future F:

    below_end W Θ o x F :=
        (∀ o' ≠ o, Θ(o') = S'@x', S' live → W ⊢ x ≺ x'‾)
      ∧ (∀ y ∈ F. W ⊢ x ≺ y)

O-Send, O-Recv, O-Close, O-Select and O-Branch ask it next to the lookup
Θ(o) = S0@x, in both bodies (`mproj Ψ` in the counting body). O-Link
asks no order condition (RT-Link). τ steps ask nothing (RT-Step). The
ready case of E goes away:

    Ebody W Θ T F e :=
        (irred e → V_W(Θ ⊢ T, e))
      ∧ (¬ irred e → ∀ W1 ⊒ W. Esteps W1 Θ T F e)

Readiness is a lemma (`Esteps_ready`, `MEsteps_ready`). Proof: a
stable reducible term has a step, which is a session step. A link step
gives `link_t`. Otherwise the obligation gives Θ(o) = S0@x and
below_end. The term has one redex (`act`, lang/Safety.v), so every
session step acts on o alone, o is the only offered end and the term
has no link step. Then below_end is below_rest at the offered set {o}.

The converse (old E implies new E) holds for the same reason. A term
with a non-link session step on o is stable, has no link step, and
offers o only, so ready gives below_end for o. The equivalence of the
two step clauses is proved at the step level against the old
obligations, kept as reference definitions in relation/ReadyFold.v.

Several ends offered at once do not occur for a single thread term.
`act` names one redex. The only label with two ends is a link, which
asks nothing. So "below every other live end" and "below every live
end not offered" coincide.

## 3. What stays

- P-Ready (`ready_p`, RP-Above) stays a case of P. It asks for an
  offered end below each non-offered live interface end, an existential
  over the offers of the process. It is no condition on one step and
  does not fold.
- `hready` (lock-free P-Ready over Ξ) stays at the process level. It is
  derived from E's readiness (`hready_one`), which is now a lemma.
- Consumers of `Erel_ready` and `Em_ready` see the same statements.

## 4. Stages

1. This note.
2. Task 1 in Ebody and MEbody, all users adapted, build.
3. Task 2: `below_end`, obligations, ready case removed, readiness and
   equivalence lemmas, all users adapted, build -B, Print Assumptions.
