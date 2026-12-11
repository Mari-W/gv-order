# ∀ as its own type former, 2026-12-10

Branch split-forall, from merge-main 5ebed702. The author decided that the box loses its binders and that ∀ῑ ᾱ. Φ. T becomes a type former of its own, introduced on values and eliminated by instantiation. Goal is strictly more programs typed and no theorem lost.

## Types

    T ::= … | □^h[ε] U | (∀_l ῑ ᾱ. Φ. T)^a

`TBox (ub : option point) (c : fuel) (U : ty)` is the box with its upper bound h and the cost ε of one force. `TAll (lb : lbound) (n k : nat) (C : bcs) (T : ty) (ac : fuel)` binds n point variables and k session variables under the constraint C, with the lower bound l and the credit a. The credit plays the part of the credit of an arrow. The old box is the abbreviation

    tbox n k C h ε U := (∀_none ῑ ᾱ. Φ. □^h[ε] U)^∞     (TAll LNone n k C (TBox ub c U) None)

`heads (∀_l …) = heads(l)`, the ⊥ flag of ∀_⊥ is set, `∀_none` over an unlimited body is unlimited and holds no end. The box holds no end and is unlimited as before.

## Rules

    E-Box    Δ unlimited    U contractive
             ∀ ss. Γ, Φ(ῑ) ; ∅ ; f : ∀_none ῑ ᾱ. Φ. □^h[ε] U, Δ ⊢^{△h} e : U[ss] ▷ ε
             ──────────────────────────────────────────────────────────────
             ∅ ; Γ ; Δ ⊢^F !e : ∀_none ῑ ᾱ. Φ. □^h[ε] U ▷ 0

    E-Force  Γ ⊢ h ≺ F      Θ ; Γ ; Δ ⊢^F e : □^h[ε] U ▷ c
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F force e : U ▷ c + 1 + ε

    E-Gen    v a λ or a box    Γ ⊢ l ≼ heads(Θ, Δ)    T contractive
             Θh = Θ − a    Δh = Δ − a
             ∀ ss. Θh ; Γ, Φ(ῑ) ; Δh ⊢^F v : T[ss] ▷ c         (ῑ fresh)
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F v : (∀_l ῑ ᾱ. Φ. T)^a ▷ c

    E-Inst   Γ ⊢ Φ[x̄]      Θ ; Γ ; Δ ⊢^F e : (∀_l ῑ ᾱ. Φ. T)^a ▷ c
             ──────────────────────────────────────────────
             Θ ; Γ ; Δ ⊢^F e : T[x̄/ῑ][s̄/ᾱ] ▷ c

    Age-All  l ≠ none    c ≤ a
             ─────────────────────────────────────────
             (∀_l ῑ ᾱ. Φ. T)^a − c = (∀_l ῑ ᾱ. Φ. T)^{a−c}

    Sub-Box  ε ≤ ε′    U ≈ U′
             ─────────────────────
             □^h[ε] U ≤ □^h[ε′] U′

    Sub-All  Γ, Φ ⊢ T ≤ T′    a′ ≤ a    (k = 0, or T, T′ equal, or ≈ and contractive, or boxes alike)
             ──────────────────────────────────────────────
             (∀_l ῑ ᾱ. Φ. T)^a ≤ (∀_l ῑ ᾱ. Φ. T′)^{a′}

A ∀ with lower bound none holds no end and is free, so aging leaves it unchanged. E-Gen captures its context aged by the credit, as E-Abs does. In the DF mode every credit is ∞, so aging by any cost goes through and DF typing loses nothing.

E-Box concludes at the abbreviation, because the self reference f is used polymorphically. The bodies of the recursive examples (ForkJoin, RxChain, GrowRing) force f at a fresh point in every round, which needs f at the ∀ type. A box with no binders is E-Box at n = k = 0 followed by E-Inst at the empty instance. The old force is E-Inst followed by E-Force, and its premise Γ ⊢ h[x̄] ≺ F is the premise of E-Force at the instance.

There is no term former for instantiation. E-Inst changes only the type, as E-Sub does, so the semantics has no step for it and ℰ needs no clause. Its soundness is the monotonicity of ℰ in V, which E-Sub already uses. A term former with a free β-like step would add a label and a step clause to ℰ and 𝒫 for nothing.

The value restriction is the side condition `is_abs v` of E-Gen, a λ or a box. V at ∀ is an intersection, and an intersection of ℰ at the instances is not ℰ at the intersection, because the step clauses choose their witnesses per instance.

## Lower bound

∀ needs a lower bound, as ∃ does. A value at ∀ holds its ends at fixed points, because one Ψ serves every instance. Two reasons force a bound in the type.

1. Static. heads(T) speaks of the bound points ῑ, and the futures of E-App, E-Pair, E-Let and E-Case need heads in the outer scope.
2. Semantic. When Φ has no instance in any extension of W the intersection is empty and V at ∀ says nothing about Ψ. The readiness bound lbx_le and the emptiness of Ψ for an unlimited ∀ then have to come from a clause outside the intersection.

The minimal bound is that of E-Abs. E-Gen asks Γ ⊢ l ≼ heads(Θ, Δ) of the ends the value captures, and V at ∀ asks lbx_le W l heads(Ψ) next to the intersection. l = none says the value holds no end, which an unlimited ∀ needs.

## Relation

    V⟦(∀_l ῑ ᾱ. Φ. T)^a⟧(W, Ψ, v) = v a value ∧ lbx_le W l heads(Ψ) ∧ cabove a Ψ ∧
        ∀ W′ ⊒ W, x̄, s̄, Ψ₀. W′ ⊨ Φ[x̄] → proj Ψ₀ = proj Ψ → ccall a Ψ Ψ₀ →
          V⟦T[x̄][s̄]⟧(W′, Ψ₀, v)

`cabove a` and `ccall a` are the clauses of the arrow and appear only in the counting modes. In the counter free relation (cm = None) the clause is the value condition, the lower bound and the plain intersection at Ψ₀ = Ψ. The value condition and the credit clause are the two clauses the author approved.
    V⟦□^h[ε] U⟧(W, Ψ, v)      = Ψ = ∅ ∧ v = !e ∧
        ∀ W′ ⊒ W, j, F. j + κ(force) ≤ n → h ≺_{W′} F → ℰ_j⟦U⟧(W′, ∅, F, ε, e[!e/f])

V at the abbreviation unfolds to the old V-Box (`Vm_tbox_iff`), so the proofs of E-Box carry over. No clause reads a term beyond the existing ones, and no typing rule reads the semantics.

## Files

- types/Types.v and the other files of types/. Constructors, instantiation, renaming, duality, ≈, crT, contractiveness, kinds, ty_df.
- static/. Contexts.v (sub-box without binders, sub-all), Typing.v (E-Box, E-Force, E-Gen, E-Inst), Consts.v, Weakening.v, PointSubst*.v, Sinst.v, ChanRen.v, Hiding.v, Exact.v, LetVar.v, Conservativity.v (the d_* rules), Constants.v (force : □^h U ⊸ U, and the old schema as a derived lemma), Inversion.v, Embed.v, Skeleton.v, Fundamental.v.
- relation/. Relation.v (V at ∀ and at the box), MSem.v, MRules.v, MTeq.v, MRedex.v, MFund.v, and compat/LiveRules.v, Redex.v, LiveDF.v.
- algorithmic/. An annotation node for E-Inst, a checking rule for E-Gen, force without instance.
- examples/. Mechanical adaptation, same programs. New examples/PolyClosure.v.

## Blocker found while porting the relation (resolved by option 1)

V at ∀ as a pure intersection is not a set of values. When Φ has no instance in any extension of W (worlds are strict orders, so a Φ that orders outer points against W has none), the intersection is indexed by the empty set and V⟦∀ῑ ᾱ. Φ. T⟧(W, Ψ, v) holds of every v, values or not. The development needs V ⊆ values everywhere: `Vm_val` (relation/MClosure.v) and the `vn_ok` interface of compat/Connect.v, and through them every frame lemma of compat/Bind.v, which plugs a value of V into an evaluation context. The old V-Box had no such gap, because its canonical form v = !e stood outside its binders.

Three ways out, none taken yet.

1. V⟦∀⟧ = values ∩ the intersection. One clause "v is a value" next to the intersection, the domain restriction that every other clause states as a canonical form (v = λe, v = !e). Smallest change. It is a clause on the shape of v, so the standing rule asks for the author's agreement.
2. The canonical form of the body, hoisted out of the intersection: v = λe when the body is an arrow, v = !e when it is a box, and ∀ allowed only over arrows and boxes (E-Gen already generalizes only λ and boxes). The old V-Box is exactly this case. Same kind of clause as option 1, fewer types.
3. No clause. A static premise that Φ has an instance, a semantic clause "Φ has an instance in some extension of W", and a world-extension lemma for m fresh bases under Φ (the generalization of `new_sem_of`). E-Box would need the premise too, and the recursive examples create the points of the first round after the box, so their typings would have to change. Largest change.

Recommendation: option 1. The author took option 1.

## Other decisions taken so far

- E-Gen generalizes abstractions only (`is_abs`: λ and box). A ∀ over a product, a sum, a unit or a channel adds nothing a program can use, and the restriction keeps the inversions of pairs, units and channels as they were (static/Inversion.v, static/LetVar.v).
- Aging a ∀ lowers its credit and leaves the body unchanged (`age_all`), so aging stays a subtype step (`tage_tsub`). At N = ∞ every credit is ∞, so DF typing loses nothing.
- Sub-All compares bodies under Γ, Φ and, under session binders, asks them equal, ≈ and contractive, or two boxes whose results are so (`allsub_ok`). This reproduces the old Sub-Box.
- Skeleton: instantiation is a skeleton subtype step (`skl_inst`), so the inversions of non-abstractions keep their statements; E-Gen is a skeleton rule `sk_gen`, and `sk_abs_inv` reads a λ at any instance of its type that is no ∀. The right views of `skle` now ask that the left type is no ∀, and the rejection proofs of examples/Rejects.v must supply that (not yet done).

## Second blocker: aging a ∀ that holds ends (resolved by C)

Option 1 was approved and is in relation/Relation.v (`Vm_all_iff`, `Vm_tbox_iff`). Porting MSub.v shows a second gap, in the counter modes.

Aging needs the counters of the aged value: `Vm_age_above` gives `cabove c` of Ψ, and `GrelM_age_above`, `msem_app`, `msem_pair` and the other compound rules of relation/MSem.v use it for every entry of the aged context. V at ∀ says nothing about the counters of Ψ when Φ has no instance, so `cabove c` follows only when Ψ = ∅ (lower bound none) or c = 0. `typed_msem` reads every derivation, at every mode N, with counters (`Em κ (Some N)`), so the DF mode is read with counters too.

DF typing needs aging by ∞. The DF rules `d_app`, `d_letp`, … age the second context by the cost of a premise at cost ∞ (`lage_df`), and so do algorithmic/Surface.v (`styped_iff_df` and its neighbours). PolyClosure needs f, a ∀ with lower bound d̄, in such a context.

So aging a ∀ with a lower bound other than none by ∞ is needed by DF and unprovable in `typed_msem`. Ways out, each changes something the author fixed.

A. Mode-aware aging. A ∀ with a lower bound other than none ages by any cost in the DF mode and only by 0 in the lock-free mode. `typed_msem` then holds at the lock-free mode only, which is its one use (`lf_thread`), but its statement loses the instance N = None.
B. Aging by 0 only, in both modes. `typed_msem` stays. The DF rules as lemmas (`d_app` …, about 400 uses) and the Surface theorems get a side condition that the aged context has no such ∀.
C. A credit on ∀, as on an arrow, with a semantic clause `cabove a` in V at the counter modes and a call-style intersection over counters Ψ₀ (the arrow's `ccall`). No theorem changes, but V at ∀ is no longer the plain intersection.

Recommendation: A. The author took C. The type carries the credit a, aging by c asks c ≤ a, and V at ∀ gets `cabove a` and the call style intersection in the counting modes. Every theorem keeps its statement.

## Status, 2026-12-11

The static layer, the relation, both fundamental theorems, the algorithmic layer (Annot, Algo, Sound, Complete, Decide, Oracles, Surface, Infer) and every example except examples/Rejects.v build on branch split-forall, with main merged in (d879fd2b).

- Algorithmic. `AForce t`, `AInst xs ss t` and `AGen t`. E-Gen is a checking rule that checks the abstraction once at the fresh instance above `gen_base k T Θ Δ` and asks Θh and Δh contractive. Infer.v has `SForce`, `SInst` and `SGen`, with E-Gen's body facts as a post-check under Γ, Φ, as for the box.
- Descent.v. A box reads as `PBox` at its ∀ type and at every instance of it. V-like reading at ∀ over other bodies is the lower bound and a Kripke intersection. The derivation stack `spo` carries a flag for E-Gen layers. A stack with E-Gen is read forward only, from a parameter that the given type reads (`spo_sem_g`). The parameter of a ∀ is read at some instance where Φ holds, and that instance is the model of the body of E-Gen. Every Descent theorem keeps its statement. `force_step` now returns the box type without instance.
- PolyClosure.v. Typed, deadlock free. It had a looping `spare_tac` on a goal with an existential index. The first bounded check found it.

## The skeleton rejections of examples/Rejects.v (resolved, statements unchanged)

rl_refresh_untyped, rx_postpone_skel, rx_delegate_skel and gp_main_skel read a skeleton derivation through right views of skeleton subtyping (`skle_prod_r`, `skle_sess_r`, `skle_arr_r`). Skeleton subtyping now has an instance step `skl_inst` from a ∀ to any instance. So a type below a product can be a ∀ whose instance is a product, and the right views hold only for a type that is no ∀. The proofs meet such types in two places. The parameter of an abstraction is any type, a ∀ over a product included. The result of a box can be a ∀ over an arrow, because E-Gen now generalizes an abstraction under a box.

Static/Skeleton.v has the tools for the box results: `lcore` (the parameter under the leading ∀), `skle_lcore`, `lcore_inst`, `sk_lam_lcore`, `callbox`, `sk_box_inv_at`. With them the recursive calls compare their argument with an instance of the box parameter.

The four proofs now never take a right view of a type that can be a ∀. Main's call fixes an instance of the box (`callbox`) and an arrow above the box result at an exact instance of its parameter (`skle_lcore`). The body of the box is read at that same instance and against that same arrow (`sk_box_inv_at`, `sk_abs_inv`), so main's argument and the body's parameter meet at one type. Its shape comes from the concrete pair or end that main passes, a left view. A recursive call reads the parameter of the box at another instance, which has the same credits. Chains through the parameter of a λ are composed before any view, so the parameter itself is never taken apart. All four theorems keep their statements.
