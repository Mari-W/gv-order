# Bounds per type former, 2026-12-13

The author asked why the box, the existential and the two quantifiers do not all carry a lower and an upper bound, as the lollipop does, and why E-Box concludes at ∀ῑ. (Φ ⇒ ∀ᾱ. □U) instead of □U. This note answers both from main at 66b7d4e5 (split-quant). The ground rule is the project rule. An annotation that types no further program is unwanted.

Files read. theories/types/Types.v (heads, hbot, unlimited, tfree), theories/static/Typing.v (E-Box, E-Force, E-Gen-*, E-Inst-*, E-Pack, E-Open), theories/static/Contexts.v (tage, tsub, lbx_below_h, ub_below_s, abs_fut, hc_open, ex_wf), theories/relation/Relation.v (MVarr, MVbody), the examples ForkJoin, RxChain, GrowRing, ChoiceLoop, LFLinkServer, TreeSer, SessPoly, PolyClosure, GuardEx, Descent, Rejects, and the two notes split-forall-2026-12-10.md and split-quant-2026-12-11.md.

## 1. What the four annotations do

An annotation earns its place through the rule that reads it. Each of the four has exactly one reader.

- Lower bound l. The reader is `heads`. A thread blocked at u that holds a value of type T owes u ≺ y for every y ∈ heads(T) (E-App, E-Pair, E-Let and E-Case extend the future of the first component by the heads of the context, `sf_unionb`). For an end S_x the head is x̄, exact. For a value that holds ends at points the type does not list, the type carries a single point l with l ≼ every head, and heads(T) = {l}. The flag ⊥ says there is no such point, and a context holding such a value gets the rest `RAll`, which forbids every action (`rest_below`). The relation reads l as `lbx_le W l heads(Ψ)`.
- Upper bound h. Two readers. The elimination asks h ≺ F (E-App through `ub_below_u`, E-Force through `ub_below_s`), and the introduction grants the body the future △h = (∅, RAbove h) (`abs_fut`, `rest_of`). The relation reads h in `MVarr` and in V at □ as the premise `ub_ltu W' h F` of the body's ℰ clause. So h bounds the points at which a suspended body may wait once it runs.
- Latent cost ε. One reader, the elimination that runs the body. E-App adds ε, E-Force adds 1 + ε. The relation passes ε as the frame of the body's ℰ clause.
- Credit a. The readers are aging (`age_arr`, `age_imp`) and the counter clauses `cabove a` and `ccall a` of the relation. A credit says how far the counters of the captured ends may fall before the value is used, so that `Vm_age_above` can read `cabove` of an aged context entry.

Bounds on the quantified points themselves are a fifth thing. ∃_l ῑ. Φ. T states them in Φ, and ∀ῑ. (Φ ⇒ T) states them in Φ as well. Φ ⊆ {x ≺ y} relates two points either way round, so a lower and an upper bound on ῑ are both constraints. Nothing further is needed there.

The lollipop is not the template of the other formers. It is the one former, together with □, whose elimination takes a step and runs a body. ∀ῑ, ∀ᾱ, Φ ⇒ T and ∃ are eliminated by E-Inst-Pt, E-Inst-Sess, E-Inst-Imp and E-Open, which change only the type (no term former, no step, no cost). That is why h and ε have no reader on them. They generalize the lollipop as binders, not as computations.

## 2. The table

needed = the current system has it and loses a program without it. derivable = an encoding in the current system with the same erased term. vacuous = neither the typable programs nor the content of the relation change. harmful = breaks a theorem.

| former | l | h | a | ε |
|---|---|---|---|---|
| T ⊸ U | needed | needed | needed (LF) | needed (LF) |
| □ U | harmful if it admits ends, vacuous otherwise | needed, unused by every example | vacuous | needed (LF) |
| ∀ῑ. T | derivable | vacuous | derivable | vacuous |
| ∀ᾱ. T | derivable | vacuous | derivable | vacuous |
| Φ ⇒ T | needed | vacuous | needed (LF) | vacuous |
| ∃ ῑ. Φ. T | needed | vacuous | vacuous | vacuous |
| T ⊗ U, T ⊕ U | vacuous | vacuous | vacuous | vacuous |
| ∗, S_x | no | no | S_x has its own a, m | no |

### T ⊸ U

The reference row. l is read at every call site that holds the closure (ForkJoin's `d_app` with `sf_unionb F (lb_heads lb) (lb_bot lb)`), h at E-App and in the body's future (GrowRing types its arrow at `UPt (sh 1 (pvar 0))`, a point of the box's own binder), a and ε by aging and the counters in the lock-free mode (LFLinkServer passes ends of credit 1 through arrows of cost 0 and relies on `lage` by the cost of the force).

### □ U

l. A box holds no end. E-Box asks `lenv_unl Δ` and Θ = ∅, V at □ asks Ψ = ∅, and heads(□U) = ∅. A lower bound on an empty set is `none`, the strongest value, so any l other than none says less than the type already says. If the bound were meant to let a box hold ends, it is harmful. E-Contract copies a box (`unlimited (TBox …) = True`), so a box with an end would copy the end, and V at □ with Ψ ≠ ∅ would break the fundamental theorem of E-Box (`Vm_box_iff` fixes Ψ = ∅). The thunk that holds ends is the arrow ∗ ⊸^h_l U, which has l.

h. Needed by the definitions. E-Box gives the body the future (∅, RAbove h), and with h = none the rest is `RAll`, so a box body with h = none can take no action at all. E-Force asks h ≺ F. A box whose body acts (creates a channel and closes it, say) types only at some h = u with the action points below u. Observation, not a verdict. Every box in the examples has h = none (`tbox … None`, `lbox … None`, `ubox`), and the actions sit in a λ inside the box, which carries its own h (⊤ in most examples, ι⁺ in GrowRing). So no example reads the box's h, and the box's h ranges over Point ∪ {none} while the arrow's ranges over Point ∪ {none, ⊤}. The missing ⊤ on boxes is an asymmetry worth a look, labelled conjecture below.

a. Vacuous. Ψ = ∅, so `cabove a ∅` and `ccall a ∅ Ψ0` hold trivially, and a box ages by `age_free` (it is `tfree`). A credit on a box would be read by nothing.

ε. Needed in the lock-free mode. E-Force runs the body, and the body's cost is ε (`fadd c0 (fadd (Some 1) c)`). GuardEx's `div_box` and `pn_fix` type only because the box relation reads the body one force below the level and the force costs a unit.

### ∀ῑ. T

l. Derivable. The quantifier binds points and says nothing about where the value's ends sit, so `heads (∀ῑ. T) = heads_down n (heads T)` reads the body, and a head at a bound point sets the ⊥ flag (`hbnd`). A lower bound l in the outer scope is the type (true ⇒_l ∀ῑ. T)^a, a constraint type over the quantifier with the empty constraint `bcs_true`. Its heads are {l}, its flag is clear, and E-Gen-Imp asks l ≼ heads(Θ, Δ) exactly as a bound on ∀ would. E-Inst-Imp discharges `hold_at W Γ bcs_true []` trivially. This is the bundled type (∀_l ῑ. true. T)^a of split-forall at k = 0, whose relation clause `Vm_all_iff` is the constraint clause followed by the intersection, and `Vm_imp_iff` followed by `Vm_allp_iff` gives the same formula.

h, ε. Vacuous. E-Inst-Pt has no step. An extended rule E-Inst-Pt with premise h ≺ F has one more premise than the current rule and the same conclusion, so every derivation in the extended system is a derivation in the current one after erasing h. The relation has no ℰ clause at ∀ῑ in which h or ε could appear, so V is unchanged. A cost ε on E-Inst-Pt is E-Sub with `fle c (c + ε)`, which the current system has.

a. Derivable, same encoding, (true ⇒_l ∀ῑ. T)^a. Aging goes through `age_imp`. Without the wrapper a ∀ῑ ages inside, `age_allp`, which is complete whenever the body ages, so a credit on ∀ῑ is also redundant with the body's own credits. The point of the wrapper is only the case where the body cannot age by itself, which is the ∀ᾱ case below.

### ∀ᾱ. T

l. Derivable as for ∀ῑ, (true ⇒_l ∀ᾱ. T)^a. `heads (∀ᾱ. T) = heads T` already, because session variables carry no points.

h, ε. Vacuous, as for ∀ῑ.

a. Derivable, and here the wrapper does something. `age_alls` ages a ∀ᾱ with k > 0 only when the body ages to itself (`k = 0 ∨ T' = T`), because Sub-Forall-Sess under binders asks `allsub_ok`, and aging must stay a subtype step (`tage_tsub`). So a session-polymorphic closure that holds ends with finite credit cannot be aged by a positive cost in the current system when it stands alone. Wrapped as (true ⇒_l ∀ᾱ. T)^a it ages through `age_imp` with the body untouched, and V at the wrapper gives `cabove a` without reading the body. That is the construction split-forall's option C chose for the bundled ∀, so it is in the system already.

### Φ ⇒ T

l. Needed. The value is an abstraction that captured ends at fixed points, and after E-Gen-Pt those points can lie under the binder, so the body's heads carry the ⊥ flag (PolyClosure's `pc_fun` has l = ⊥ and `pc_all` has l = ⊥ on the constraint type). The constraint type is where the outer scope can name a point again. Program witness. Take PolyClosure's main and add an action on a third end between forming f and calling it, say `let (e, e′) = new in spawn (λu. let () = u in close e′); close e; f c`. E-Close asks `ub_below_s (Some x) F` with F the future of that `close`, which E-Let builds as `sf_unionb F (lenv_heads Δ2) (lenv_bot Δ2)` with f in Δ2. With l = ⊥ on f's type `lenv_bot Δ2 = true`, the rest is `RAll`, `rest_below x RAll = False`, and the close is rejected. With l = ρ̄ (the head of the captured end d at ρ) the rest stays and the close asks x ≺ ρ̄, which the constraint of the third creation can grant. I did not type this variant in Rocq. The rejection under ⊥ is by the definitions of `sf_unionb` and `rest_below`, and the acceptance under l = ρ̄ is a conjecture about the constraint of the creation. The order of the two layers is free. (true ⇒_l ∀ι. (Φ ⇒_⊥ T)) also has heads {l}, so the lower bound needs to sit on some constraint layer and on no other former.

h, ε. Vacuous. E-Inst-Imp has no step.

a. Needed in the lock-free mode. This is the second blocker of split-forall. When Φ has no instance in any extension of W, V at the constraint type says nothing about the body, so `cabove c` of the captured counters cannot come from the body, and aging a constraint type with l ≠ none by a positive cost is unsound without a credit. DF typing ages by ∞ (`d_app`, `lage_df`), and PolyClosure's f stands in such a context. Option C put the credit on the type, and every theorem kept its statement.

### ∃_l ῑ. Φ. T

l. Needed. The witnesses are hidden, heads(T) names them, and the holder of an unopened existential needs a point in its scope below the ends. E-New concludes at ∃_⊥ (nothing below a fresh base), and ReplyPack packs at `TEx (LPt (pvar 0))` and `TEx (LPt (pvar 0)‾)` (`Tpk1`, `Tpk2`), where the bound is what lets the package be sent. Its header records that ℓ = ⊥ fails E-Send (the payload check asks x ≺ heads and no ⊥ flag) and no bound fails E-Pack (the package holds an end), so ℓ is a point. `ex_wf` checks l ≼ heads(T) under Φ(ῑ) at E-Pack.

h, ε. Vacuous. E-Open has no step and E-Pack has none. A reading of h as a bound on the witnesses is a constraint of Φ (ῑ ≺ h), and E-Pack asks Γ ⊢ Φ[x̄] for it. A reading of h as an upper bound on the heads has no consumer. No rule asks that the ends a value holds lie below anything. E-Send asks x ≺ heads(payload), a lower bound again.

a. Vacuous. The ends inside carry their own credits, `age_ex` ages the body under the binder, and V at ∃ exhibits a witness `xs` with `wholds W C xs` and the body's V at that instance, so `cabove` follows from the body. The emptiness problem of Φ ⇒ T does not arise, because an existential value always comes with a witness.

### T ⊗ U, T ⊕ U, ∗, S_x

Heads of products and sums are unions, exact and more precise than any single bound. A lower bound l ≼ heads(T ⊗ U) would replace the condition u ≺ every head by the sufficient condition u ≺ l, which types fewer programs, not more. Products and sums have no body (h, ε) and their ends carry their own credits (a). ∗ holds nothing. S_x carries its point, credit a, tickets m and bound u, which are not bounds in the sense of this note.

## 3. The translation claims

Claim 1 (bounds on the quantifiers). Let the system be extended by (∀_l ῑ. T)^a and (∀_l ᾱ. T)^a with rules E-Gen-Pt-l (premises of E-Gen-Pt plus l ≼ heads(Θ, Δ) and aging of Θ, Δ by a, as E-Gen-Imp), E-Inst-Pt-l (as E-Inst-Pt), Sub-Forall-Pt-l (bodies under Γ, credits contravariant), Lower-Forall-Pt-l (as Lower-Imp), and the same for ᾱ. Every derivation of the extended system maps to a derivation of the current system with the same erased term, under the type translation ⟦(∀_l ῑ. T)^a⟧ = (true ⇒_l ∀ῑ. ⟦T⟧)^a and ⟦(∀_l ᾱ. T)^a⟧ = (true ⇒_l ∀ᾱ. ⟦T⟧)^a.

Sketch. The translation preserves heads ({l} both sides), hbot (true iff l = ⊥), unlimited (l = none and the body unlimited), tfree, tcontr, pscoped and point instantiation (`bcs_inst σ bcs_true = bcs_true`). E-Gen-Pt-l maps to E-Gen-Imp over E-Gen-Pt. E-Gen-Imp's premises are those added by the extension, its body is the E-Gen-Pt premise under `hc_open 0 bcs_true Γ`, which proves the same facts as Γ (`hyp_fact` of a constraint with no fact is empty). E-Inst-Pt-l maps to E-Inst-Imp (`hold_at W Γ bcs_true []` holds vacuously) over E-Inst-Pt. Subtyping and aging map to Sub-Imp over Sub-Forall-Pt and to Lower-Imp. All other rules are untouched by the translation because they read the type only through heads, hbot, unlimited, tsub and tage, each of which commutes with the translation. Semantically, V at the translated type, by `Vm_imp_iff` then `Vm_allp_iff`, is is_val ∧ lbx_le ∧ cabove a ∧ ∀ W′ ⊒ W, Ψ0 (ccall a) → ∀ xs. V⟦T[xs]⟧(W′, Ψ0, v), which is the clause split-forall gave the bundled ∀ (`Vm_all_iff`), so the relation is unchanged too. Confidence. High on the static part, since split-quant's `e_inst_all`, `Vm_tbox_iff` and the derived rules `d_inst`, `d_force_at` already perform this translation for the box shape and the only new ingredient is C = bcs_true at l ≠ none. The claim about `hc_open 0 bcs_true Γ` proving the same facts as Γ is by the definition of `hyp_fact` and `bcs_true`, not by an existing lemma.

Claim 2 (upper bounds and latent costs on the four step-free formers). Extend any of ∀ῑ, ∀ᾱ, Φ ⇒ T, ∃ by h and ε, with the elimination asking h ≺ F and charging ε. Erasing h and ε maps every extended derivation to a current one with the same erased term. Sketch. The extended elimination differs from the current one by the premise h ≺ F, which is dropped, and by the cost ε, which E-Sub with `fle c c′` re-adds. The introductions do not read h or ε (there is no body to grant a future to). The relation has no clause at these formers in which F or a frame occurs, so an h there could only add a premise under a vacuous quantifier. Confidence. High. This is a syntactic observation about the rules.

Claim 3 (credits on ∀ῑ, ∀ᾱ, ∃, □). A credit on ∀ῑ or ∀ᾱ is Claim 1. A credit on ∃ or □ reads nothing (Ψ = ∅ for □, body credits and a witness for ∃) and its aging rule would coincide with `age_free` or `age_ex`. Confidence. High. For ∃ the argument that `cabove` follows from the body's V through the witness is the `age_ex` case of `Vm_age_above_gen` (relation/MSub.v), an induction on `tage` whose existential case applies the hypothesis to the body at the witness.

Claim 4 (lower bound on □). A box that holds no end gains nothing from l (heads = ∅). A box that holds ends breaks `unlimited`, E-Contract and `Vm_box_iff`. Confidence. High.

No verdict turned out wrong. I found no former that gains a program from an additional bound. The one place where an existing bound is unused is the box's h, which every example sets to none and which the definitions still need for boxes whose bodies act.

## 4. E-Box and the prefix

### Why the prefix is in the rule

The prefix exists for the self reference f, not for the user of the box. E-Box types the body with f : ∀ῑ. (Φ ⇒ ∀ᾱ. □U) in Δ, and the body forces f at an instance of its own choosing. Every recursive example does this at another instance than the one the body runs at.

- ForkJoin `wkr_force_var`, RxChain `rc_force_var`, GrowRing. The body runs at ι and forces f at (ι·κ)‾, the child's point, where H holds by descent (`fjr_desc_hold`, `rc_desc_hold`).
- LFLinkServer `ls_srv_body`. The body receives on a at ι, which moves the end to ι⁺, and forces f at `sh 1 (pvar 0)` to pass a along.
- ChoiceLoop `U_rcv`. The body forces f at the point of the rest of the protocol.
- TreeSer `rcv`. The body forces f at ᾱ := ?∗; T̄ree; ᾱ, a session instance that grows with the tree.
- Descent's Proposition 7 reads exactly this pattern, a body that forces the box at an instance below its own, and derives a rejection from it.

If E-Box concluded at □^h U with f : □^h U, f would be monomorphic inside the body and all of these would be lost. E-Gen applied to the finished box cannot help, because E-Gen generalizes a value after it is typed, and f's type is fixed when the body is typed.

### The alternatives

(a) E-Box at plain □^h U, f : □^h U, quantifiers by E-Gen outside. As stated, loses every polymorphic recursion above. But U is any type, so (a) contains the variant (a′) in which the quantifiers go inside the box, over the λ.

    E-Box″   Δ unlimited    Γ ; f : □^h U, Δ ⊢^{△h} e : U
             ──────────────────────────────────────────
             Γ ; Δ ⊢^F !e : □^h U                         with U = ∀ῑ. (Φ ⇒ ∀ᾱ. T)

Inside the body, `force f : ∀ῑ. (Φ ⇒ ∀ᾱ. T)` and E-Inst-Pt, E-Inst-Imp, E-Inst-Sess pick the instance. The body e is typed at U by E-Gen-Pt, E-Gen-Imp and E-Gen-Sess on the λ, which puts Φ(ῑ) into Γ for the λ's body as E-Box does now. The elimination order flips, force then instantiate instead of instantiate then force. This variant is a derived form of the current system. `e_box` at m = k = 0 and the empty constraint followed by `e_inst_all` at the empty lists gives □^h U for any U, and the generalization rules exist. Section 5 checks it in Rocq on the fork-join worker.

What (a′) loses against the current shape, by the rules.

1. The value restriction. E-Gen-Pt, E-Gen-Sess and E-Gen-Imp ask `is_abs e`, so a box body that is not a λ or a box cannot have a polymorphic type. The current E-Box types any body e : U[ῑ] under fresh ῑ. GuardEx's `cx_box` (a let in the body) and `div_box` (a force in the body) are such bodies, but both are monomorphic (`lbox 0`), so they survive. A polymorphic box whose body is a let would not. The restriction is semantic, not an accident. ℰ at ∀ is stronger than the intersection of ℰ at the instances (split-forall, "V at ∀ is an intersection, and an intersection of ℰ at the instances is not ℰ at the intersection"), and the current E-Box's relation clause `Vm_tbox_iff` is the intersection of ℰ clauses, which a non-value body can satisfy where ℰ at the ∀ type cannot.
2. The box's h must be an outer point. In the current shape h sits under ∀ῑ and `e_force_at` instantiates it (`pt_inst (plist xs) <$> ub`). No example uses a box h other than none, so nothing is lost today.
3. Φ(ῑ) is available only inside the λ, not in a box body outside it. Same cases as 1.

What (a′) costs in proofs. `Vm_tbox_iff`, the `d_force_at`/`e_force_at` lemmas, `k_force`, the `c_box` rule and the `ABox` decision in algorithmic/Decide.v, and the readings `PBox`/`reach`/`force_step` of Descent.v and `sk_box_inv`/`callbox` of Rejects.v are all written for the prefix shape. They would be rewritten, not lost.

(b) E-Box at any quantifier prefix Q. □U, with f : Q. □U. Adds no program. Any prefix of ∀ῑ, ∀ᾱ and (Φ ⇒_l ·)^a layers over □U normalizes to the fixed shape. Point binders move to the front and merge (constraints mention only points in scope, and the merged Φ has every ῑ in scope). Session binders commute with everything, since Φ mentions no session variable and `sinst_ty` leaves constraints alone. Every constraint layer has l = none, forced by E-Box's `lenv_unl Δ` and Θ = ∅ (heads ∅, no ⊥), and a = ∞ because the type is `tfree`. So the merged shape is `tbox`. A prefix grammar, a normalization lemma and a rule schema over prefixes would be added for nothing.

(c) The current fixed shape. One rule, the body typed once under fresh points and session variables with Φ in Γ, no value restriction, h under the binder. The prefix appears once, in the rule, because f needs it there.

Verdict. (b) adds rules and no programs. (a) as literally stated loses polymorphic recursion. (a′) keeps every existing example (checked for one, Section 5) and makes E-Box the plain rule the author asked for, at the price of the value restriction on polymorphic box bodies and of rewriting the box lemmas in the relation, Descent and Rejects. The current shape (c) is the only one of the three that types a polymorphic box over a non-value body. Whether that program class is worth a rule shape is the author's call. My recommendation is to keep (c) and to record (a′) as the derived form it is, because (c) is already the normal form of (b), and (a′) trades a rule shape for a value restriction that the relation forces anyway.

The author's second question, whether T could just need to be a box with separate typing rules, has the answer that T can be a box in (a′), and that the separate rules E-Gen-Pt, E-Gen-Imp and E-Gen-Sess already exist. The box then holds the ∀ inside instead of outside. Nothing else is separable, because f's polymorphism has to be stated somewhere before the body is typed.

## 5. Rocq check (theories/examples/BoxInside.v)

The file types the recursive fork-join worker `wkr` of examples/ForkJoin.v, the same term, at

    wkr_in = tbox 0 0 C0 None None (∀ι. ((bcs_bind 1 fjr_H) ⇒_none wkr_arr)^∞)

a box with no binders over a point-generalized λ, in the deadlock-free judgment, and types `fjr_main` with it (`fjr_in_dftyped`, same statement as `fjr_dftyped`). The derivation is `d_box` at m = k = 0 and the empty constraint, `d_genp`, `d_genc`, `d_abs`, and inside the body the recursive call is `d_instc`, `d_instp` at (ι·κ)‾, `d_force`, `d_inst` at the empty lists, `d_var'`. Main's call is the same chain at ρ‾. The facts of H are read from the hypothesis `(bcs_inst (pshift 0) (bcs_bind 1 fjr_H), ids 0)` that E-Gen-Imp puts into Γ (`Γin_fact`, through `bcs_at_iff`).

Build. Full remote build of the worktree on ahumoa (`tools/remote/build.sh` of the main checkout, the worktree has no copy), EXIT=0, 405 results closed under the global context, no axiom. One iteration was needed. A `rewrite <-` on the bare constant `wkr_bx` found no subterm, and the proof now rewrites the instantiation lemma in the hypothesis instead. So the current system already types the fork-join worker as a plain box over a ∀-typed λ, with the same term, and the derivation uses only `d_box` without binders and the six generalization and instantiation rules.

## 6. Asides, not asked

- The box's h ranges over `option point`, the arrow's over `ubound` with ⊤. A box □^⊤ U would run its body under the empty future and be forced only under the empty future, as an arrow at ⊤ is called. Whether any program needs it is a conjecture I did not check. It is a value of h, not a new bound.
- `age_alls` at k > 0 asks the body to age to itself. A session-polymorphic closure holding ends with finite credit cannot be aged standing alone. The wrapper (true ⇒_l ∀ᾱ. T)^a ages. If such a closure ever appears in an example, the wrapper is the encoding, and no new annotation is needed.
- Lower bounds on products would lose precision. If a product is ever to be sent while it holds an unopened ∃_⊥, the fix is a bound on the existential, not on the product.

## 7. Confidence

High. The readers of each annotation (Section 1), the table rows for □, ∀ῑ, ∀ᾱ, ∃, products (by the rules and the relation clauses quoted), Claim 2, Claim 4, the list of examples with polymorphic recursion through f, and the verdicts on (a) and (b).

Medium. Claim 1's assertion that `hc_open 0 bcs_true Γ` proves the same facts as Γ (by definition, no lemma).

Conjecture. The acceptance of the PolyClosure variant with a third channel under l = ρ̄ (the rejection under ⊥ is by definition). The box at ⊤. That (a′) types every existing example beyond ForkJoin (the mechanism is the same, the file checks one).

## Addendum 2026-12-15, after split-box, split-ex and split-fresh

The note was written against split-quant. Three splits landed on main after it (split-box-2026-12-13.md, split-ex-2026-12-13.md, split-fresh-2026-12-14.md), and branch merge-bounds ports BoxInside.v to them. This section records where the bounds sit now and what is left of Sections 4 and 5.

### Where the bounds sit

| former | Rocq | l | h | a | ε |
|---|---|---|---|---|---|
| T ⊸ U | `TLolli ub lb c T U a` | yes | yes | yes | yes |
| □^h[ε] U | `TBox ub c U` | no | yes | no | yes |
| ∀ῑ. T | `TAllP n T` | no | no | no | no |
| ∀ᾱ. T | `TAllS k T` | no | no | no | no |
| Φ ⇒_l T | `TImp lb C T a` | yes | no | yes | no |
| ∃ῑ. T | `TExP n T` | no | no | no | no |
| Φ ∧_l T | `TAnd lb C T` | yes | no | no | no |
| Иι. T | `TFresh T` | no | no | no | no |

The rows for ⊸, □, the two ∀ and ⇒ are those of Section 2. The row ∃ ῑ. Φ. T of Section 2 has split into two formers. Its lower bound, the one bound the table marked needed, sits on the conjunction Φ ∧_l T, and the bare ∃ῑ carries nothing. A lower bound on a bare existential is ∃ῑ. (true ∧_l T), the same encoding that gives ∀ῑ its bound through true ⇒_l ·. The conjunction carries no credit, because V at Φ ∧_l T always reads its body and `cabove` of the captured counters follows from the body. The old bundled type is the notation `TEx lb n C T = TExP n (TAnd lb' (bcs_bind n C) T)`, with the bound shifted past the binder.

Иι. T carries no bound. No value has a И type (`Vm_fresh_iff`), and the six `plain` premises of E-Abs, E-App, E-Pair, E-Inj, E-Pack and E-Conj keep it out of every value position and out of Δ. So no thread ever holds a value of a И type, and l has no reader. heads(Иι. T) reads the body as for ∃ι (`heads_down 1`), which only matters for the type of a judgment. E-At and E-Fresh change the type and take no step, so h and ε have no reader either, by the argument of Section 2 for the quantifiers. Lower-Fresh exists so that aging stays total, and it reads no credit. The bound of a fresh placement is the ⊥ on the conjunction that E-Fresh produces, ∃ι. (Φ ∧_⊥ T).

### Section 4 after split-box

E-Box now concludes at □^h[ε] U and only suspends the body. E-Rec binds the self f at any type T of the box, and between E-Rec and E-Box any chain of E-Gen-*, E-Inst-*, E-Sub, E-Asc, E-Pack and E-Open may stand. The prefix the author asked about is gone from the rule. Both shapes of Section 4 are now plain uses of the rules.

- Shape (c), the prefix outside, is E-Rec at the tbox type, E-Gen-Pt, E-Gen-Imp and E-Gen-Sess on the box, and E-Box. E-Gen applies to a box because `is_abs (EBox _)` holds. It is the derived lemma `e_box_tbox`, with the old statement. The body of the box may be any term, so the value restriction of (a′) that Section 4 listed as loss 1 does not bind here. Losses 2 and 3 do not arise either, because tbox keeps h and Φ under the binder.
- Shape (a′), the quantifiers inside, is E-Rec at □U with U = ∀ῑ. (Φ ⇒ ∀ᾱ. T), E-Box, and E-Gen-* on the λ under the box. It needs no empty prefix and no instantiation at the empty lists.

The verdict of Section 4 recommended keeping (c) and recording (a′) as a derived form. split-box went further and made E-Box the plain rule of (a′) without losing (c). The point of BoxInside.v, that the box can sit inside, is now the default reading of E-Rec and E-Box. The file stays as a compiled example.

### Section 5 after the port

BoxInside.v types the same term `wkr` and states `fjr_in_dftyped` exactly as before, with the same statement as `fjr_dftyped`. The port changed the following.

- The type. `wkr_in` is now `TBox None None wkr_U`, the box □(∀ι. (H(ι) ⇒ Close_ι ⊸^⊤ ∗)) itself. It was `tbox 0 0 C0 None None wkr_U`, the box under the empty quantifiers and the empty constraint `C0` of the bundled E-Box. `C0`, `C0_hold`, `wkr_bx` and `wkr_bx_inst` are gone.
- The box. `wkr_in_typed` applies `d_rec` at `wkr_in`, then `d_box`, then `dftyped_weaken_head` to move the body past the unused binder of the box, then `d_genp`, `d_genc` and `d_abs`. The body is typed under the same context as before, with f at `wkr_in`.
- The context of the body. `Γin` drops the layer `hc_open 0 C0` that the bundled E-Box opened.
- The recursive call and main's call. `d_force` reads f, or the box, at `wkr_in` directly. The step `d_inst` at the empty lists, which removed the empty prefix, is gone.
- The `plain` premises of split-fresh on `d_abs`, `d_app` and `d_let`, discharged by `exact I`, and `d_open_ex` for the bundled open of split-ex, as in ForkJoin.v.

CheckAll.v lists `wkr_in_typed` and `fjr_in_dftyped`. The explorer map lists the file as the example `ex-box-inside`.
