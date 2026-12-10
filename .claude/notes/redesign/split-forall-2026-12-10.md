# ∀ as its own type former, 2026-12-10

Branch split-forall, from merge-main 5ebed702. The author decided that the box loses its binders and that ∀ῑ ᾱ. Φ. T becomes a type former of its own, introduced on values and eliminated by instantiation. Goal is strictly more programs typed and no theorem lost.

## Types

    T ::= … | □^h[ε] U | ∀_l ῑ ᾱ. Φ. T

`TBox (ub : option point) (c : fuel) (U : ty)` is the box with its upper bound h and the cost ε of one force. `TAll (lb : lbound) (n k : nat) (C : bcs) (T : ty)` binds n point variables and k session variables under the constraint C, with the lower bound l. The old box is the abbreviation

    tbox n k C h ε U := ∀_none ῑ ᾱ. Φ. □^h[ε] U        (TAll LNone n k C (TBox ub c U))

`heads (∀_l …) = heads(l)`, the ⊥ flag of ∀_⊥ is set, `∀_none` over an unlimited body is unlimited and holds no end. The box holds no end and is unlimited as before.

## Rules

    E-Box    Δ unlimited    U contractive
             ∀ ss. Γ, Φ(ῑ) ; ∅ ; f : ∀_none ῑ ᾱ. Φ. □^h[ε] U, Δ ⊢^{△h} e : U[ss] ▷ ε
             ──────────────────────────────────────────────────────────────
             ∅ ; Γ ; Δ ⊢^F !e : ∀_none ῑ ᾱ. Φ. □^h[ε] U ▷ 0

    E-Force  Γ ⊢ h ≺ F      Θ ; Γ ; Δ ⊢^F e : □^h[ε] U ▷ c
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F force e : U ▷ c + 1 + ε

    E-Gen    v a value    Γ ⊢ l ≼ heads(Θ, Δ)    T contractive
             ∀ ss. Θ ; Γ, Φ(ῑ) ; Δ ⊢^F v : T[ss] ▷ c         (ῑ fresh)
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F v : ∀_l ῑ ᾱ. Φ. T ▷ c

    E-Inst   Γ ⊢ Φ[x̄]      Θ ; Γ ; Δ ⊢^F e : ∀_l ῑ ᾱ. Φ. T ▷ c
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F e : T[x̄/ῑ][s̄/ᾱ] ▷ c

E-Box concludes at the abbreviation, because the self reference f is used polymorphically. The bodies of the recursive examples (ForkJoin, RxChain, GrowRing) force f at a fresh point in every round, which needs f at the ∀ type. A box with no binders is E-Box at n = k = 0 followed by E-Inst at the empty instance. The old force is E-Inst followed by E-Force, and its premise Γ ⊢ h[x̄] ≺ F is the premise of E-Force at the instance.

There is no term former for instantiation. E-Inst changes only the type, as E-Sub does, so the semantics has no step for it and ℰ needs no clause. Its soundness is the monotonicity of ℰ in V, which E-Sub already uses. A term former with a free β-like step would add a label and a step clause to ℰ and 𝒫 for nothing.

The value restriction is the side condition `is_val v` of E-Gen. V at ∀ is an intersection, and an intersection of ℰ at the instances is not ℰ at the intersection, because the step clauses choose their witnesses per instance.

## Lower bound

∀ needs a lower bound, as ∃ does. A value at ∀ holds its ends at fixed points, because one Ψ serves every instance. Two reasons force a bound in the type.

1. Static. heads(T) speaks of the bound points ῑ, and the futures of E-App, E-Pair, E-Let and E-Case need heads in the outer scope.
2. Semantic. When Φ has no instance in any extension of W the intersection is empty and V at ∀ says nothing about Ψ. The readiness bound lbx_le and the emptiness of Ψ for an unlimited ∀ then have to come from a clause outside the intersection.

The minimal bound is that of E-Abs. E-Gen asks Γ ⊢ l ≼ heads(Θ, Δ) of the ends the value captures, and V at ∀ asks lbx_le W l heads(Ψ) next to the intersection. l = none says the value holds no end, which an unlimited ∀ needs.

## Relation

    V⟦∀_l ῑ ᾱ. Φ. T⟧(W, Ψ, v) = lbx_le W l heads(Ψ) ∧
        ∀ W′ ⊒ W, x̄, s̄. W′ ⊨ Φ[x̄] → V⟦T[x̄][s̄]⟧(W′, Ψ, v)
    V⟦□^h[ε] U⟧(W, Ψ, v)      = Ψ = ∅ ∧ v = !e ∧
        ∀ W′ ⊒ W, j, F. j + κ(force) ≤ n → h ≺_{W′} F → ℰ_j⟦U⟧(W′, ∅, F, ε, e[!e/f])

V at the abbreviation unfolds to the old V-Box (`Vm_tbox_iff`), so the proofs of E-Box carry over. No clause reads a term beyond the existing ones, and no typing rule reads the semantics.

## Files

- types/Types.v and the other files of types/. Constructors, instantiation, renaming, duality, ≈, crT, contractiveness, kinds, ty_df.
- static/. Contexts.v (sub-box without binders, sub-all), Typing.v (E-Box, E-Force, E-Gen, E-Inst), Consts.v, Weakening.v, PointSubst*.v, Sinst.v, ChanRen.v, Hiding.v, Exact.v, LetVar.v, Conservativity.v (the d_* rules), Constants.v (force : □^h U ⊸ U, and the old schema as a derived lemma), Inversion.v, Embed.v, Skeleton.v, Fundamental.v.
- relation/. Relation.v (V at ∀ and at the box), MSem.v, MRules.v, MTeq.v, MRedex.v, MFund.v, and compat/LiveRules.v, Redex.v, LiveDF.v.
- algorithmic/. An annotation node for E-Inst, a checking rule for E-Gen, force without instance.
- examples/. Mechanical adaptation, same programs. New examples/PolyClosure.v.
