# Rewrite review of the static side, the language and the infrastructure, 2026-12-20

A second reading of the seven claims that the previous session handed the author before the rewrite. Every claim was checked against the Rocq on this branch (main at 80f8a85e, static side unchanged since new-two and discard) and against the papers store. No Rocq file was changed and no build was run. The store gained one paper, `odersky1999type` (HM(X), four facts recorded from pages 1, 5 to 8). Every other citation below reuses a fact already in the store.

Certainty is given as high, medium or low. High means the Rocq or a recorded fact settles it. Medium means the argument is on paper and I would expect it to survive a Rocq experiment. Low means a guess the author should test before relying on it.

## 0. The ten suggestions that matter, ranked by gain over cost

1. Drop the runtime end environment Θ from the term judgment and type threads as closing instances of source terms. Removes `tenv`, `tsplit`, `thage`, `tenv_pinst`, `tenv_heads`, `tenv_ofk` and the mirrored premise in every binary rule (Typing.v:106 onward, about a thousand lines mention `tenv`, `tsplit` or `thage`). Medium.
2. Make constraints and worlds finite syntax, as D1 of algorithmic-decisions-2026-12-15.md already decided, and build the static world from the finite facts. Removes `sw_facts : fact → Prop` (Worlds.v:47), the `sq` trick (Worlds.v:40 to 51), four of the five oracles (Oracles.v:32 to 35) and the `bcs` predicate records (Points.v:296). High on gain, medium on the template question.
3. Type examples by running `alg` (Decide.v:844, 884, 912) under `vm_compute`, once suggestion 2 lands and the CFST oracle has a fuelled bisimulation checker. Most of the 22k lines of theories/examples are hand derivations (1394 proofs, 61 `vm_compute` sites in 14 files). High on direction, medium on effort.
4. `new ()` as `Op PNew EUnit`. One constructor fewer in `expr` (Syntax.v:105), one case fewer in every `match` and every induction. PGV writes `new ()` the same way (kokke2021prioritise, p8). High, low cost.
5. One E-Op constructor over a table of operation specifications in Rocq, with per-operation rules shown in the paper as its instances. Medium.
6. Keep select and branch primitive. The sum encoding does not respect the CFST equivalence, which distributes choice over sequencing (thiemann2016contextfree, p7), and the earlier Rocq experiment recorded exactly this failure (`tr_breaks_seq`, choice-encoding.md). High.
7. Keep E-New and E-New-At as the two typings of one constant. The two rules do not derive each other without equality facts, and the surface language should infer which one applies instead of annotating it. High on the two rules, medium on the inference.
8. Replace `lhead` by `¬ idle` only if session variables are kept out of E-Link by well-formedness, otherwise keep `lhead`. Replace the six `scontr` and `tcontr` premises by one well-formedness judgment at the boundary. Medium.
9. A generic reflective checker for closed finite-state configurations, generalising `fp_ok` of LFFlagPair.v:941. Readiness is decidable relative to the world order because `act` picks one redex per thread (Safety.v:67, 132). Medium.
10. Keep the curated JSON map and one viewer, but index the Rocq from `.glob` files or a `coq-lsp` query instead of the regex parser of tools/proof-map/lib/rocq-index.js, and add a coverage check that every constructor of `typed` and `ptyped` appears in the map. Medium.

## 1. Language

### What is true

Operations are `Op k e` with `k : prim` (Syntax.v:58, nine primitives after discard) and `ENew` is a separate nullary constructor (Syntax.v:105). Every primitive has one head step (Semantics.v:46 to 85) and one typing rule (Typing.v:154 to 190). Branch already returns a sum, `Inj i (Chan o)` (Semantics.v:79), and select keeps its end at a new point `sel_pt x i` (Typing.v:170). The head normal form `unfoldS` distributes a continuation into the arms of a choice, which is what lets E-Select type `⊕(S1,S2);T` by reading `SPlus S1 S2` off the unfolding (Typing.v:171). The 2026-11-04 experiment on branch choice-encoding encoded `⊕(S1,S2)` as `!(∃ι0 ι1. S̄1@ι0 ⊕ S̄2@ι1).Close` with a fresh channel per selection, proved the translation type preserving on a fragment and recorded that the fragment excludes E-Conv across ≈ because `⊕(Skip,Skip);!∗.Close ≈ ⊕(Skip;!∗.Close, Skip;!∗.Close)` while the translations differ (`tr_breaks_seq`, .claude/notes/extensions/choice-encoding.md, section "Primitive choice translates").

### What was overstated

The claim that select and branch "can be encoded under CFST" was left open as if it were a cost question. It is a correctness question and the answer is no, for the system as it stands. Thiemann and Vasconcelos make distributivity of branching over sequencing a law of type equivalence (Lemma 3.4, thiemann2016contextfree p7), and the tree examples use it, since a select on `TreeChannel;α` reads the head `⊕{Leaf: skip;α, Node: …;α}`. An encoding that puts the arm on a fresh channel and either closes the carrier or keeps it at `T` gives two non-equivalent payload types for the two sides of that law. The choice is between native choice and a weaker E-Eqv, and the author has fixed E-Eqv as full CFST equivalence. Mordido and Pérez keep select and match primitive with priorities (mordido2026deadlockfree, p26, rule T-Sel) in the only other deadlock-free CFST system in the store.

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | `new` as `Op PNew EUnit` | one `expr` constructor and one frame case fewer everywhere, `t_act_new` keeps its label `LNew c` | rename sites, `is_val` unchanged | high |
| 2 | one constructor `e_op k` in Rocq over a specification `opspec k`, giving the argument type, the result type and the extra premise at `(S, x)` | nine rules become one plus a table, inversion is one case, the paper still shows nine instances generated from the table | the table is a large match and the ub premise `ub_below_s` must stay a shared field, not a per-row exception | medium |
| 3 | keep select and branch primitive | nothing lost, two obligations in the relation stay | none | high |
| 4 | keep `Op k e` saturated rather than constants as values with type schemes | PGV types constants by schemes (kokke2021prioritise, p9) and HM(X) puts constraint-using constructs in the initial environment (odersky1999type, p5), but our send needs `x ≺ heads(payload)` which is a per-instance premise, not a scheme | a scheme language with head constraints would have to be invented | high |

## 2. Points and `new`

### What is true

Points occur only in types (Points.v header, Types.v header, decision Q1). Facts are `FLt x y` only (Points.v:262). E-New creates at a fresh base under `new_ok μ W Γ C` and returns `∃ρ. C ∧ S_ρ ⊗ S̄_ρ̄` (Typing.v:192). E-New-At creates at any point y and picks no constraint (Typing.v:197). `e_new_fld` is its instance at a field (Typing.v:239). The semantic lemmas are `Em_new_fld` (MRedex.v:505), which keeps the world and fixes the point, and `Em_new` (MRedex.v:562) through `Em_new_of` (MRedex.v:528), which grows the world and picks the point. Both go through `Em_S_intro`, so they share the shape and differ only in the creation clause. Neither derives the other, because the type of E-New can state no fact `ι = y` and the type of E-New-At grows no world. E-Point was tried and withdrawn for the reasons in e-point-2026-12-17.md (E would move worlds, `Em_mono` breaks, about 350 sites). The surface language annotates the choice (`SNewC`, `SNewAt`, Infer.v:330 to 331) and `SLetNew` infers the constraint of an E-New (Infer.v:344, `letnew_principal`).

Eighteen example files use E-New-At or its field instance (PointReuse, RxChain, ForkJoin, Copycat, LFLinkServer, LFClientServer, LFController, MilnerSched and others). constraint-theory-2026-12-15.md section 1.2 shows that RxChain, the recursive ForkJoin workers and GrowRing need E-New to get finite constraints, and that ClientServer, LFController and LFLinkServer recurse at a shift of a parameter and therefore need E-New-At at an old point with a fact family. So both rules carry examples that the other cannot type with finite constraints.

### What was overstated

"E-New and E-New-At stay two rules" is right, but the reason given, two semantic lemmas, is the symptom. The reason is in the type language. Without equality in facts there is no type that says "the fresh point is y". Option (a), equality facts, was removed deliberately on branch no-eq (no-equality.md) and would bring back `≡` in worlds, constraints and the relation. Option (b) was tried. There is no third option inside the current fact language, so the question is closed, not deferred.

The claim that "programs never mention points" is true of `expr` and false of the algorithmic surface language, where `SNewAt y` and `SInstP xs` name points. That is fine for an elaboration target and should be said that way.

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | present `new` as one constant with two typings, as new-two-2026-12-17.md already does, and never as two primitives | the paper form stays, no syntax | none | high |
| 2 | infer the choice between E-New and E-New-At in the surface language. E-New-At is needed exactly when a later use pins the point, which happens when the end is sent at a payload type without `∃` (`payload_at` fixes the field) or linked to an end at a known dual point. Unification of the expected point with a fresh point variable decides it, and E-New with the emitted constraint is the default | removes `SNewAt y` from source, keeps it in the elaboration | an elaboration pass with point unification, and completeness only relative to the two rules, not relative to all placements | medium |
| 3 | state the DF premise of E-New as (acyc-new) only (Contexts.v:397) and the LF premise as (gen-new) (Contexts.v:321), and drop `wf_new` and `wf_new_plus` (Contexts.v:292, 352) from the development, since they are sufficient conditions the examples no longer need once worlds are finite | two definitions and their lemmas go | examples that prove `wf_new` by a measure switch to a longest-path check, which is the point of suggestion 2 of section 0 | medium |
| 4 | do not reopen E-Point or equality | time | none | high |

## 3. HM(X) and the techniques in use

### What is true

HM(X) is Hindley/Milner parameterised by a constraint system X, with type schemes `∀ᾱ. C ⇒ τ` whose constraint component restricts the instances, judgments `C ; Γ ⊢ e : σ`, and a generic inference algorithm that computes principal types when X has the principal constraint property (odersky1999type, p1, p5, p6, p7 to 8). Our `∀ιs. C ⇒ T` (Typing.v:226, 235 for E-Gen-Pt and E-Gen-Imp) is a constrained type scheme in that sense, with X the theory of points under program order and facts, and `hold_at` (Contexts.v:153) is constraint entailment. The algorithmic layer emits facts and solves them after the fact (Infer.v header, `letnew_principal`, `infC_principal`), which is the HM(X) shape.

### What was overstated

Three things fall outside HM(X) and were not named.

First, HM(X) has no existential types. Its existential is inside constraints, as projection in the cylindric algebra (odersky1999type, p1). Our `∃ιs. C ∧ T` with E-Pack and E-Open is a constrained existential over index objects in the style of DML, where indices are static, quantified by Π and Σ over a constraint domain, and erased at run time (xi1999dependent is in the store without recorded facts, so this is from memory and not cited as a fact). L3 has the same shape for locations, `∃ρ. Cap ρ τ ⊗ !(Ptr ρ)` opened by `let ⟨ρ, x⟩ = e1 in e2`, with location constants kept out of source programs (morrisett2005linear, p6, p9, p10). The closest published analogue of our point fragment is therefore DML over an order domain, not HM(X).

Second, HM(X) generalises at any let (odersky1999type, p6, rule ∀ Intro). We generalise only on abstractions (`is_abs e`, Typing.v:226 to 240), and the memory note forall-only-under-box records that static ∀ sits directly under a box. That is a value restriction plus a linearity restriction, not a difference of constraint theory.

Third, linearity. HM(X) assumes the Damas and Milner term language (odersky1999type, p5). Our Δ is linear with `lenv_split` and `lenv_unl`, and the unlimited types are boxes under quantifiers (Types.v:789).

Fact families, LF well-foundedness and costs are outside HM(X) as the previous session said, and the first of them is why constraints are not yet syntax.

### Which techniques the static system uses

| technique | where in the Rocq | precedent and how ours differs |
|---|---|---|
| linear contexts with unlimited boxes | `lenv_split`, `lenv_unl`, `unlimited` (Contexts.v:54 to 74, Types.v:789) | standard GV |
| a point per end, the dual point per partner, a blocked action at u holding v owes `u ≺ v̄` | heads `x̄` (Types.v, "Heads and the ⊥ flag"), `below_rest` (Readiness.v:111) | Kobayashi's obligation and capability pair, where an obligation of level n is met with capabilities below n (kobayashi2006new, p5). Padovani collapses the pair to one priority with equal priorities for dual actions (padovani2014deadlock, p2, and kokke2021prioritise, p10). We keep two names `x` and `x̄` related by the law `x ≺ x̄⁺`, which is the pair again in a symmetric form |
| relative points by shift and field | `pt_shift`, `pt_field` (Points.v:67, 75) | Padovani's shifting makes priorities relative so that one recursive type denotes infinitely many priorities (padovani2014deadlock, p3, p6). Our offsets do the same, fields add the payload positions |
| polymorphism over points under a box | E-Gen-Pt, E-Inst-Pt | Padovani realises polymorphism by shifting only (padovani2014deadlock, p6). Point variables are the "priority variables" he mentions as the more general route. Mordido and Pérez have `∀ι^φ` over intervals with sequences fixed at `new` (mordido2026deadlockfree, p4, p12) |
| constraints `C ⇒ T` and entailment `Γ ⊢ x ≺ y` | `TImp`, `hold_at`, `fl` (Contexts.v:138) | qualified types and HM(X) schemes (odersky1999type, p5) |
| arrows with lower and upper points | `TLolli ub lb` (Types.v:37), `ub_below_u` | PGV's `T ⊸^{p,q} U` with p a lower bound on captured ends and q an upper bound on communications (kokke2021prioritise, p4). Padovani and Novara's levels on arrows (padovani2015types, p7) |
| costs as a latent effect on arrows and boxes | the cost `c` of `TLolli` and `TBox`, the output `▷ c` | an effect system with latent effects as in Padovani and Novara, where the body effect becomes the arrow's latent effect (padovani2015types, p8). Our effect is a number, theirs a level |
| credits and tickets per end | `TSess S x a m` (Types.v:41), `tpair`, `tlink` (Costs.v:165 to 166) | Padovani's tickets bound how often an end travels (padovani2014deadlock, p2). Our credit is a lower bound on a counter and the ticket an upper bound, with aging `thage` and `lage` |
| CFST equivalence as an oracle | `sequiv`, `SequivOracle` (Oracles.v:36) | bisimilarity on the type LTS, decidable through BPA (thiemann2016contextfree, p6 to 7) and by the simple-grammar algorithm (almeida2020deciding, p3) |
| contractivity | `scontr` (Contractive.v:197) | the premise that makes `sequiv_sinst` true (Contractive.v header), Thiemann and Vasconcelos require it too (thiemann2016contextfree, p5) |

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | describe the point fragment as DML-style indexed types over the order domain of points, with HM(X)-style constraint emission in the algorithm, and cite HM(X) for the inference shape only | an accurate related-work paragraph | read Xi and Pfenning and record facts before writing it | high on the HM(X) half, medium on DML until read |
| 2 | say that `x` and `x̄` are Kobayashi's pair in symmetric form | one sentence that places the design | none | high |

## 4. Where annotations live statically

### What is true

The end type `TSess S x a m` fuses protocol, point, credit and tickets (Types.v:41). Variables in Δ are typed at such types, runtime ends in Θ at `tentry` (Contexts.v:24) with the same four fields. `lenv_split` never duplicates an end and `e_chan` reads a singleton Θ (Typing.v:98). The state-maps proposal of 2026-12-19 (state-maps-proposal-2026-12-19.md, sections 0 and 2) already compared the fused type with the capability split and recommended the fused type, with the L3 and alias-types facts.

### What was overstated

"Ends are first-class values without names" is wrong as stated. Runtime ends have names, `cend = EPos c | ENeg c` (Syntax.v:18), and `Chan o` is a value. What is true is that source programs name ends only through variables and that no point is a name. The right argument against capabilities is the one the state-maps note gives. L3 splits `Cap ρ τ` from `!(Ptr ρ)` because pointers are unrestricted and cells are strongly updated (morrisett2005linear, p9), and alias types keep `{η ↦ τ}` in a constraint set because the store is updated in place (smith2000alias, p6, p10). Ends are linear and never aliased, so the split buys nothing, and the six to eight extra rules are the rules of a name layer the design refused in Q1.

The more consequential observation is the opposite one. The Rocq already has a static map for ends, namely Θ, keyed by `cend`, beside the fused Δ. Every binary rule carries both `tsplit Θ Θ1 Θ2` and `lenv_split Δ Δ1 Δ2`, both `thage c1 Θ2 Θ2'` and `lage c1 Δ2 Δ2'` (Typing.v:106 to 145), and every point instantiation has `tenv_pinst` beside `lenv_pinst` (Typing.v:208 to 231). Θ exists so that P-Term can type a thread that holds restricted ends (Typing.v:444, `tenv_ofk η Σ ∪ ΘB`). It can go if P-Term types a thread as a closing instance `e[o⃗/x⃗]` of a source term over Δ, which is syntactic but static, and the fundamental theorem becomes the usual statement over closing substitutions. The connectivity-graph development reads ownership off a graph under an existentially hidden well-formedness predicate (jacobs2022connectivity, p11, p20), and the semantic session typing of Hinrichsen and others keeps the channel state in Iris resources behind the ownership connective rather than in a typing environment (hinrichsen2021machinechecked, p180).

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | keep the fused end type `S_x^{a,m,u}` | as in the state-maps note | none | high |
| 2 | remove Θ from `typed`, type threads in P-Term as closing instances, and keep channel constants only in the relation | about a thousand lines and one premise per binary rule (`grep -rn "tenv\|tsplit\|thage"` gives 1011 and 1003 lines) | the fundamental theorem is restated over substitutions, `Exact.v` becomes a lemma about instances, the renaming lemmas of Hiding.v (`ptyped_ren_fix`, Hiding.v:247) simplify since the only names are the substituted ones | medium |
| 3 | fold `η` into Σ entries in `ptyped` (Typing.v:443), as the paper already does | the Rocq matches the paper | 36 sites of `iann` in 19 files | medium |

## 5. Restrictions

| restriction | where | what it is for | example that fails without it | can it be lifted | decidable |
|---|---|---|---|---|---|
| `¬ unlimited T` in E-Open | Typing.v:209, used at Exact.v:229 (`typed_tfacts`) and Fundamental.v:670 (`GrelL_pick`) | the exactness bookkeeping. `unlimited` is not structural through `∃` and `∧` (Types.v:789 lists only boxes under quantifiers and `LNone` implications), so an entry `∃ι. □U` is linear while its opening `□U` is unlimited, and the invariant "every linear entry occurs" would break | no program fails. A derivation that opens `∃ι. □U` and then drops the box has no typing today | yes, by making `unlimited (TExP _ T) = unlimited T` and `unlimited (TAnd _ _ T) = unlimited T`, so that an entry and its opening agree. `ex_open_nunl` (Contexts.v:273) then changes to an equivalence and the premise goes | yes, `unlimited` is a fixpoint |
| `lhead S` on E-Link | Typing.v:183, Types.v:660, Conservativity.v:490, MRedex.v:362 | two Skip ends would link into a pair nobody acts on (discard-2026-12-19.md). `lhead` is stronger than `¬ idle` (`lhead_idle`, Types.v:666) because it also rejects a head that is a session variable, whose instance may be Skip | the stuck pair of two linked Skip ends in LF | partly. Under a well-formedness judgment that keeps `∀αs` bodies from linking at a bare variable, `¬ idle` suffices. Otherwise keep `lhead` | yes (`lhead_dec`, Types.v:663) |
| `idle S0` on E-Discard | Typing.v:186 | discard only at Skip, settled 2026-12-19 | an affine drop of a live end | settled, no | yes (`idle_dec`, Oracles.v:57) |
| `scontr` and `tcontr` | Typing.v:103, 135, 147, 193, 202, 232, 242, Contractive.v:197 | `unfoldS` terminates and `sequiv` is closed under instantiation (Contractive.v header, SinstStuck.v) | SinstStuck.v, two equivalent types whose instances are not | no, but it can move. Ask it once of the types that enter a derivation, at P-Term and at every annotation, as a well-formedness judgment, and keep `typed_scontr` as the invariant. Intrinsically contractive syntax is possible but Skip makes guardedness non-syntactic (thiemann2016contextfree, p5, `µx.(skip;x)`) | yes, boolean |
| `new_ok` | Contexts.v:486, (acyc-new) at 397, (gen-new) at 321 | the world of the relation extends by C at every creation. The DF half asks the tree acyclic and the bridges derivable, the LF half asks a partner relation into Γ | without the bridge half a creation would add a fact between two existing points that Γ does not have, and the relation grows the world only inside the tree (check-general-new.md, verdict 1) | no. The exact semantic condition is "every model of W and Γ extends to one of C", and (gen-new) is its static form, exact for finite C (check-general-new.md, verdict 2) | for finite C, W and Γ by longest paths (check-general-new.md, verdict 2). For families, open. `NewOracle` (Oracles.v:34) |
| well-founded worlds in LF | `wok` (Contexts.v:489), `swf` (Worlds.v:80) | the LF measure. Padovani restricts lock freedom to natural priorities because the proof is an induction on a measure containing the priority (padovani2014deadlock, p7, p8) | the LF variants of a descending family | no | for finite worlds it coincides with acyclicity. With templates it differs (`ι ≻ ι⁺ ≻ …`, algorithmic-decisions D11) and needs a ranking, which an LP finds for affine ranks, sound and incomplete |
| `ready_t`, `ready_p` | Readiness.v:124, 130 | the readiness clause of E and P, not of typing | the circular wait | not a typing restriction | relative to the world order and a finite Θ. `stable_t` and `offered_t` reduce to `act` (Safety.v:67, `act_step` at 132), `below_rest` is finitely many order queries |

### What was overstated

"Readiness is decidable exactly when world facts are" is right in spirit and wrong in the letter. Readiness reads the ranked world's order `W ⊢ x ≺ y`, a `Prop` field of `world` (Worlds.v:544), not the static facts, and it reads it only at finitely many pairs. So readiness is decidable relative to a decision procedure for the order on the points of Θ and F, and decidable absolutely once the world is finite data. The reason this matters is not typing but the reflective checker for closed configurations, which LFFlagPair.v:941 already writes by hand.

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | make `unlimited` structural through `∃` and `∧` and drop the E-Open premise | one premise, one lemma | `typed_tfacts` and `GrelL_pick` take the new definition | medium |
| 2 | one well-formedness judgment for contractivity and scoping, asked at the boundary | six premises become one invariant | `typed_scontr` becomes the lemma it already is | medium |
| 3 | keep `lhead` unless suggestion 2 of this table removes bare session variables from link positions | nothing | none | high |
| 4 | keep `new_ok` as (acyc-new) plus (gen-new), drop the other two forms | two definitions | see section 2 | medium |

## 6. Algorithmic system

### What is true

Checking is bidirectional over annotated terms (Algo.v header), decidable relative to five oracles (Oracles.v:32 to 36), sound and complete with respect to `typed` (Decide.v:844, 884, `algo_complete` in Complete.v). The surface language drops three annotations by finite search, the tickets of `new` from `tk_cands`, empty instances and witnesses that bind no point (Surface.v header). Inference exists for one thing, the constraint of a let-bound creation (Infer.v header, `SLetNew`). Everything else is an annotation node, `SInstP`, `SGenP`, `SAsc`, `SPack`, `SOpen`, `SRec` (Infer.v:318 to 345). D3 and D4 of algorithmic-decisions-2026-12-15.md decided that gen nodes are inserted automatically and that hidden choices are emitted as constraints and solved at the end, and D11 restricted the solver to linear programming for rankings.

### What was overstated

The guess that facts with offsets are "linear integer arithmetic over uninterpreted point names" is too coarse. Entailment `Γ ⊢ x ≺ y` is reachability under transitivity and the two laws of program order (Contexts.v:138), so it is a fixpoint query, not a first-order LIA query (program order is the two steps of `swstep`, Worlds.v:57 to 63). For finite facts it is graph reachability. For one-parameter templates the constraint-theory notes reduce it to one-counter reachability and leave universal queries conjectural without a bound (constraint-theory-2026-12-15.md, section 0). Acyclicity and well-foundedness are the queries that an LP answers, by a ranking into ℤ or ℕ, and such a ranking is exactly a Padovani level assignment (padovani2015type, p9, integer programming for levels and tickets), or for finite facts a topological order (kokke2021prioritise, p11). "Negative-cycle check" is right for finite facts and is the same thing.

### What is inferred, what is a parameter, what needs an annotation

| item | today | in the rewrite |
|---|---|---|
| types of λ, pairs, sums, boxes | checked against an expected type | checked, with a top-level signature as the only annotation |
| instances of `∀ι` | annotation `SInstP xs` | inferred by unification of points, emitted as facts (D3) |
| instances of `∀ᾱ` | annotation `SInstS ss` | annotation, or restricted to instances that occur in the expected type. Polymorphic recursion over session types is the undecidable case Padovani avoids by restricting polymorphism to levels (padovani2015type, p15) |
| gen nodes | annotation | inserted when checking against `∀`, `⇒` (D4) |
| E-New against E-New-At | annotation `SNewC`, `SNewAt` | inferred, section 2 suggestion 2 |
| the constraint C of E-New | inferred for let-bound creations (`SLetNew`) | inferred for every creation |
| tickets and bounds | finite search at a given N | parameter N, search as today |
| costs, credits, lower and upper points of arrows | annotation through the expected type | least solutions of the emitted inequalities (D3, item 8) |
| E-Rec type | annotation `SRec T` | annotation (D9) |
| E-Eqv | annotation `SAsc` | the checker compares up to `sequiv` where a type is expected, as `c_eqv` does |
| `∃` witnesses | annotation `SPack xs` unless empty | inferred by unification where the witness is determined by the body, annotation otherwise |

Whether a decidable fragment types all examples in theories/examples has one known gap. ClientServer, LFController and LFLinkServer need fact families that recurse at a shift (constraint-theory-2026-12-15.md, section 1.1, proved). One-parameter templates cover them. The inductive family `rreach` of GrowRing is outside the templates and GrowRingFin retypes it without one (algorithmic-decisions D11, revised). So the fragment finite facts plus one-parameter templates types every example on main after the retypings those notes list, and nothing types `rreach` as written. That is acceptable if GrowRing is kept as the retyped version.

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | implement the oracles as functions once constraints are finite, graph search for `slt` and `hold_at`, longest paths for `new_ok`, and a fuelled bisimulation for `sequiv` that is sound by construction and complete enough for the examples | the algorithmic layer becomes executable and examples run by `vm_compute` | the fuelled check is incomplete and the full algorithm is exponential (almeida2020deciding, p3) | high on the first three, medium on the fourth |
| 2 | rankings by LP only for acyclicity and well-foundedness with templates, certificate checked in Rocq (D11 as revised) | sound, small | a certificate format and a checker | medium |
| 3 | no SMT for entailment | avoids an unsound restriction of the model class (D11, last item) | none | high |

## 7. Infrastructure

### Worlds

The counts were measured again. Outside Worlds.v, `sw_facts` occurs on 26 lines and `sw_consts` on 29, in static/Hiding.v, PointSubst.v, ConnectN.v, Consts.v and eight example files. The ranked world record `world` (Worlds.v:542) has `w_roots` and `w_ord`, and `w_ord` is never read as a field outside Worlds.v, only through `w_ord_rank` (Descent.v, ReplyPack.v, compat/Redex.v). Hiding `sworld` behind a `Module Type` would work but treats the symptom. The examples construct worlds as records with a well-formedness proof in `SProp` (Ring.v:36 to 39, each with an `ltac:` term) because facts are a predicate. With finite facts a static world is a list, equality is decidable, `sq` and `sw_wf` go, and the ranked world of the relation is built from it by one function. That is suggestion 2 of section 0 and it subsumes the module proposal.

### Examples

theories/examples is 22143 lines in 61 files with 1394 proofs. ForkJoin.v:300 to 360 is typical, a hand-built strict order `fjr_lt` with transitivity and irreflexivity proved by case analysis, to discharge (acyc-new). The lock-free closed examples reflect already, LFFlagPair.v:941 (`fp_ok`, `fp_all_ok` by `vm_compute` over 29 states). Two moves replace most of this. Typed examples run `alg` and prove `alg … = Some (T, c)` by `eq_refl` or `vm_compute`, which needs the oracles of section 6. Closed finite-state examples, typed or not, run a generic state checker that enumerates reachable configurations, checks readiness and the step obligations, and feeds one soundness lemma, which is `fp_ok` made parametric in the program. A program logic over E is the third option the previous session proposed. It is the right tool for examples that are not finite state and not typed, such as the semantic examples of SemBranch and FlagPair, and it is the most expensive of the three, so it comes last.

### Proof map and generated TeX

The map is one JSON file of 19886 lines (docs/explorer/map.json) with a 972-line viewer copied from tools/proof-map/page/index.html, a 410-line checker and a regex parser of `.v` files (tools/proof-map/lib/rocq-index.js, header). paper/gen is generated from the map by .claude/notes/paper/tools/map2tex.py (paper/Makefile:6, 20). So the chain today is Rocq by hand into the map, map into TeX by script, and the checker confirms names and a revision stamp.

Full generation of TeX from Rocq is not realistic for the typing rules, because the paper form differs from the Rocq form on purpose (memory note "Map: presentation over Rocq structure"), and a generator would reproduce the bookkeeping premises the paper hides. What can be generated from Rocq are the things that are data, the grammar of types and terms, the list of constructors of each judgment with their names, the statements of the main theorems, and the examples' programs and verdicts. What stays curated is the display form of each rule, with the deviation list the map already has.

Alectryon (pitclaudel2020untangling is in the store without a PDF or facts, so this is from memory) renders a Rocq file with goals interleaved and is a presentation of proofs, not a map of a development, so it fits the examples page and not the paper. coqdoc and coq2html give hyperlinked sources and nothing more. The Lean blueprint idea, a TeX document whose definitions and theorems carry the name of their formal counterpart and a checker that confirms each name exists and is proved, is the closest to what the author wants, and the existing map already is that with JSON in place of TeX.

### Rocq organisation

The static side has almost no sections or modules (`grep "^Section"` finds none in theories/static except Hiding.v, LetVar.v, Weakening.v, PointSubstTyped.v, ChanRen.v, Sinst.v, FundamentalProc.v). The mode is a parameter `μ : mode` with `match μ` in `tfin`, `new_ok` and `wok` (Costs.v:173, Contexts.v:486, 489), and this is the right design. A functor over a `MODE` module type or a typeclass would duplicate instances for no gain, since the DF instance is the mode `None` and `conservative` proves it (Conservativity.v). What would help is to collect the mode-dependent premises in one record so that each has one name and one place, and to put the layer structure of the paper into the file structure, with one file per judgment and its inversion lemmas.

The three binder sorts, terms with `Var`, points with `NVar` and sessions with `SVar`, each have a substitution theory, PointSubst.v 659 lines, PointSubstTyped.v 771, Sinst.v 741, ChanRen.v 217, Hiding.v 309, Weakening.v 739. Autosubst 2 generates renaming and substitution lemmas for multi-sorted syntax and would remove the first-order part of this. Whether it supports Rocq 9.1 and `stdpp` conventions needs one experiment. Low certainty, potentially large gain.

### Suggestions

| rank | suggestion | gain | cost | certainty |
|---|---|---|---|---|
| 1 | finite worlds and constraints, see section 0 item 2 | `sq`, `sw_wf`, four oracles, hand-built world records in every example | the template question for three examples | high on gain |
| 2 | examples by `alg` under `vm_compute`, a generic state checker for closed finite-state configurations | most of 22k lines | oracles as functions, one parametric checker with one soundness lemma | medium |
| 3 | map checker reads `.glob` or asks `coq-lsp`, adds coverage of all constructors of `typed` and `ptyped`, keeps the curated display forms | exact names and kinds, no regex | small | medium |
| 4 | generate from Rocq only what is data, the grammars, constructor lists, theorem statements and examples | one source of truth where it is possible | a small extractor | medium |
| 5 | one `Mode` record for the mode-dependent premises, one file per judgment with its inversion lemmas | readability | a reorganisation | medium |
| 6 | try Autosubst 2 for the three binder sorts | up to three substitution theories | one experiment | low |
| 7 | a program logic over E, after the two cheaper tools, for semantic examples only | the non-finite-state semantic examples | the largest of the three | medium |

## 8. Recommended final design

Language. Terms are the λ-calculus with pairs, sums, unit, a recursive box and saturated operations `Op k v`, with `new ()` among the operations. The operations are send, receive, close, select, branch, link, spawn, force, discard and new. No term mentions a point, a constraint, an instance or a world. Channel constants exist only in the semantics and in the relation.

Static system. One judgment `Γ ; Δ ⊢^F_{W,μ} e : T ▷ c` over variables only, with Γ the facts in force, Δ linear, F the future, W a finite static world, and μ the mode. Types as today, with `S_x^{a,m,u}`, arrows with lower and upper points and a latent cost, boxes with a cost, `∀ιs`, `∀αs`, `C ⇒ T`, `∃ιs`, `C ∧ T`, and E-Eqv up to CFST equivalence with credit and cost slack, never read as subtyping. Constraints are finite sets of facts plus one-parameter templates. The rules are the structural rules, one E-Op rule over a specification table whose instances are the paper's per-operation rules, the two typings of `new`, and the introduction and elimination of each type former. Well-formedness of types, contractivity included, is a separate judgment asked at the boundary. `unlimited` is structural through `∃` and `∧`, so E-Open has no extra premise. E-Link keeps `lhead`. E-Discard keeps `idle`. Process typing types a thread as a closing instance of a source term, so no runtime end environment exists in the static system.

Algorithm. Bidirectional checking over surface terms with top-level signatures and E-Rec annotations only. Point instances, the creation rule and its constraint, and the numeric annotations are inferred by unification and constraint emission, costs and bounds as least solutions. The oracles are functions. Acyclicity and well-foundedness with templates may use an LP ranking checked in Rocq. Entailment never leaves the combinatorial core.

Infrastructure. Finite worlds from finite facts. Examples by computation, with a generic state checker for closed finite-state configurations, and a program logic over E only for the semantic examples. The map stays a curated JSON with one viewer, its checker reads exact Rocq metadata and checks coverage, and the paper's data-like parts are generated from the Rocq. The mode is a parameter collected in one record. Files follow the paper's layers.

## 9. Open questions only the author can decide

1. Whether to remove Θ from the term judgment and type threads in P-Term as closing instances. This changes the interface between the static system and the relation and is the largest single simplification on the list.
2. Whether GrowRing stays as GrowRingFin, so that no inductive fact family is needed and templates are the whole constraint syntax.
3. Whether session-type polymorphism is annotated or restricted, since inferring it is the undecidable case.
4. Whether a fuelled, incomplete decision of CFST equivalence is acceptable for the executable checker, with the full algorithm as a later replacement.
5. Whether `∀ᾱ` bodies may contain a bare session variable in link position. If not, `lhead` can become `¬ idle`.
6. Whether to try Autosubst 2 for the three binder sorts before writing the substitution lemmas by hand again.
7. Whether the paper's related-work paragraph describes the point fragment as DML-style indexed types, which needs Xi and Pfenning read and recorded first.

## Sources and method

Rocq read on this branch, by file. lang/Syntax.v, Semantics.v, Process.v (head), Safety.v (grep). types/Points.v, Types.v, Worlds.v, Costs.v, Contractive.v (headers and definitions cited). static/Typing.v in full, Contexts.v:100 to 560, Exact.v, Fundamental.v:655 to 730. relation/Readiness.v in full, MRedex.v:480 to 620, Ranks.v (head). algorithmic/*.v (headers), Infer.v:290 to 420. examples/Ring.v, LFFlagPair.v, ForkJoin.v, PointReuse.v, Tools.v, LFTools.v (heads). Notes read in full or in part: state-maps-proposal-2026-12-19.md, e-point-2026-12-17.md, new-two-2026-12-17.md, discard-2026-12-19.md, algorithmic-decisions-2026-12-15.md, constraint-theory-2026-12-15.md, check-general-new.md (verdicts), extensions/choice-encoding.md, extensions/context-free.md, extensions/no-equality.md.

Papers used, by store key, with the pages of the facts read.

- odersky1999type (new, p1, p5, p6, p7 to 8)
- kobayashi2006new (p5)
- padovani2014deadlock (p2, p3, p6, p7, p8), padovani2015type (p9, p15), padovani2015types (p7, p8)
- kokke2021prioritise (p4, p8, p9, p10, p11)
- thiemann2016contextfree (p5, p6, p7), almeida2020deciding (p3), mordido2026deadlockfree (p4, p12, p26)
- morrisett2005linear (p6, p9, p10), smith2000alias (p6, p10)
- jacobs2022connectivity (p11, p20), hinrichsen2021machinechecked (p180)
- dardha2018new (p5) for the equal-priority law

xi1999dependent and pitclaudel2020untangling are in the store without facts and are cited from memory, marked as such.
