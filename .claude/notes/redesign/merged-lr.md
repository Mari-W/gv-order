# One relation for deadlock and lock freedom (branch merged-lr)

2026-11-28, from main at 248727cb. Stage 0, the design. Read before it
check-one-rel.md (route (a) and its two obstacles), check-lf-as-p.md,
fuel/Fuel.v, fuel/Merged.v, fuel/FuelUnfold.v, relation/Relation.v,
relation/CostTable.v, soup/State.v, soup/Soup.v, compat/Bind.v,
fuel/FuelBind.v, cost/CostFund.v, static/Fundamental.v.

## 1. The relation

One step-indexed fixed point `MRelA κ`, by `osfix` on the ordinals. Its
argument is one of

```
  MAV cm W Θ φ T v           v ∈ V[κ,cm]^W_n⟦Θ ⊢ T⟧(φ)
  MAE cm W Θ φ T F d e       e ∈ E[κ,cm]^W_n⟦Θ ⊢ T⟧^F(φ ▷ d)
  MAP W Σ T p                p ∈ P[κ]^W_n⟦Σ ⊢ T⟧
```

The mode `cm : option fuel` says whether the counter component is there.
`None` is the relation of deadlock freedom and of liveness, `Some N` the
relation of lock freedom with ticket bound N. φ maps the held ends to
their counter and tickets, d is the frame. The session types of Θ keep
their annotations and are the protocols of the counter clauses, so there
is no separate Π (Π = `spen Θ`, the session-type part of Θ). Every
counter clause is wrapped in `cnt cm`, with `cnt None _ = True` and
`cnt (Some N) P = P N`. P reads V in mode None. A value or a term
recurses into the relation in its own mode.

```
  Vrel κ n W Θ T v     := V[κ,None] at φ = ∅
  Erel κ n W Θ T F e   := E[κ,None] at φ = ∅ and d = ∞
  Prel κ n W Σ T p     := P[κ]
```

So the relation of deadlock freedom and of liveness is the mode None of
the one relation, and lock freedom is the mode `Some N` at κ_L. The
two-component fixed point `LRelA` of fuel/Merged.v, FuelE and Vfuel go.

### Term clauses (one unfolding, in every W1 ⊒ W)

```
  (stop)   irred e → v ∈ V_n⟦Θ ⊢ T⟧(φ)
  (ready)  ¬ irred e → ready_W1(Θ | F, e)
  (step)   per label, the obligation below
```

`at_cost` is E's index use, the relation itself (least fixed point) at
cost 0 and every level j with j + c ≤ n otherwise. LF parts are the
`cnt` conjuncts and the φ, d arguments.

```
  O-Beta    at_cost κβ  (Θ, φ, d)
  O-Force   cnt(spare(φ, dom φ) ∧ 1 ≤ d)
            at_cost κf  (Θ, tick φ, d − 1)
  O-New     cfresh c Θ → cnt(c ∉ dom φ) →
            ∃ S π W' m1 m2. W ⊑ W' ∧ cnt(m1 + m2 ≤ N) ∧
            at_cost κν  (new_env c S π Θ, cnew m1 m2 c φ, d)
  O-Spawn   ∃ ΘM Θr. Θ = ΘM ⊎ Θr ∧ cnt(dom ΘM ⊆ dom φ) ∧
            Varr(v at ∗ ⊸ ∗, ΘM, φ|dom ΘM, frame ∞) ∧
            at_cost κs  (Θr, φ ∖ dom ΘM, d)
  O-Send    ∃ S0 x m U S ΘM Θr. Θ(o) = S0@x ∧ S0 ≅ !m.U.S ∧
            delete o Θ = ΘM ⊎ Θr ∧
            cnt(act(o) ∧ dom ΘM ⊆ dom φ ∖ {o} ∧ spare(φ, dom ΘM)) ∧
            w ∈ at_cost_V κg (ΘM, hand(dom ΘM, φ), U[x/m]) ∧
            at_cost κg  (Θr[o ↦ S@x⁺], refill o (φ ∖ dom ΘM), d − 1)
  O-Recv    ∃ S0 x m U S. Θ(o) = S0@x ∧ S0 ≅ ?m.U.S ∧ cnt(act(o)) ∧
            ∀ j Θin φin. j + κt ≤ n → Θ ## Θin → cnt(φin ## refill o φ) →
              w ∈ V_j⟦Θin ⊢ U[x/m]⟧(φin) →
              e' ∈ E_j⟦Θ[o ↦ S@x⁺] ∪ Θin⟧(refill o φ ∪ φin ▷ d − 1)
  O-Close   … cnt(act(o)) ∧ at_cost κg (delete o Θ, tick(delete o φ), d − 1)
  O-Select  … cnt(act(o)) ∧ at_cost κg (Θ[o ↦ S_i@x_i], refill o φ, d − 1)
  O-Branch  … cnt(act(o)) ∧ at_cost κt (Θ[o ↦ S_i@x_i], refill o φ, d − 1)
  O-Link    … cnt(plink Θ os ∧ os ⊆ dom φ ∧ lok N φ os) ∧
            at_cost κℓ (Θ ∖ os, φ ∖ os, d)
```

`act(o)`, `spare`, `refill`, `hand`, `tick`, `plink`, `lok` are those of
fuel/Fuel.v (`f_act`, `fspare`, `refill`, `fhand`, `ctick`, `plink`,
`lok`) at Π = spen Θ. The moved ends are `dom ΘM`, the ends V fixes for
the value (Q14), so no clause reads `fends` of a term.

### Value clauses (fuel on the size of the type, as `Vbody`)

```
  1          Θ = ∅ ∧ v = ∗ ∧ cnt(φ = ∅)
  S@x^{a,m}  v = o ∧ Θ = {o ↦ s'@x} ∧ s' ≅ s ∧ cnt(∃ f. φ = {o ↦ (f, m)} ∧ s' ⊑ s ∧ a ≤ f)
  T ⊸ U      v = λe ∧ dom Θ = fends e ∧ lb ≤ heads Θ ∧
             cnt(dom φ = dom Θ ∧ every counter of a busy end ≥ a) ∧
             ∀ W' j Θ' φ0 φ' w F. W ⊑ W' → j + κβ ≤ n → Θ ## Θ' → ub < F →
               cnt(dom φ0 = dom φ ∧ φ0 ≥ φ − a at the same tickets ∧ φ0 ## φ') →
               w ∈ V_j⟦Θ' ⊢ T⟧(φ') → e[w] ∈ E_j⟦Θ ∪ Θ' ⊢ U⟧^F(φ0 ∪ φ' ▷ c)
  T × U      Θ = Θ1 ⊎ Θ2 ∧ cnt(φ = φ1 ⊎ φ2) ∧ v1 ∈ V⟦Θ1⟧(φ1) ∧ v2 ∈ V⟦Θ2⟧(φ2)
  T + U      as now, at φ
  !U         Θ = ∅ ∧ cnt(φ = ∅) ∧ v = !e ∧ fends e = ∅ ∧
             ∀ W' xs ss j F. … ∧ cnt(sinsts N ss) → j + κf ≤ n →
               e[!e/self] ∈ E_j⟦∅ ⊢ U[ss][xs]⟧^F(∅ ▷ c)
  ∃          as now, at φ
```

The arrow at κ_L reads its body at level n itself (κβ = 0), through the
same two-reader construction as `Varr` (`VNa`, `ENb`).

## 1b. One environment, one result type (author, 2026-11-28)

The author asked for one environment, one result type and the frame and
future as parameters. The Rocq follows.

- One environment Ψ (`menv`). Each held end o has one entry
  `o ↦ ((S, x), (f, m))`, the protocol with its annotations, the point,
  the counter and the tickets. There is no separate Θ and φ, and no Π.
  `mproj Ψ` is the part the counter-free clauses read, `mlift Θ` puts
  counter and tickets ∞ on every end. A split of an environment splits
  the counters with it, so `mres`/`mrem` leave the clauses. An action on
  o is `<[o := ((S, x⁺), (m, m))]> (mtick (delete o Ψ))`.
- One result type. A thread is a term of result type ∗ at frame ∞ that
  returns holding no end (V at ∗ is Ψ = ∅). The main thread has a type T
  with `tfree T`, whose values hold no end. No `RThread`, no V-Thread.
- E reads `W Ψ T F d e`, V reads `W Ψ T v`. N is the mode `Some N`.
- Mode None reads `mproj Ψ` alone (`mnone_indep`), so
  `Vrel κ n W Θ T v := V[κ,None] at mlift Θ` and
  `Erel κ n W Θ T F e := E[κ,None] at mlift Θ, d = ∞`.

## 2. The three goals

**Merged relation.** One fixed point, one argument type, the counter
clauses are conjuncts of the same clauses, the recursion goes to the
relation itself. DF and live are mode None.

**Joint quantifiers.** O-Recv, the arrow, the box and the spawned thunk
quantify once, over w with `w ∈ V_j⟦Θin ⊢ U⟧(φin)` in the one relation.
The relation of mode `Some N` is not the pair E[κ_L] ∧ FuelE. Neither
includes the other (check-one-rel.md §1), so mode `Some N` gets its own
fundamental theorem. P is only used in mode None, where the quantifier
is the one of today.

**One index.** The counter clauses ride in the clauses of E, so a free
step (β, new, spawn, link at κ_L) keeps the level inside the least fixed
point and a costly step (force, give, take, each 1 at κ_L) goes below.
At-Free and At-Cost have one premise. The S6/S7 failure was the box
`!(f = force f)` running free steps forever. Since F3 a force costs 1 at
κ_L, so every unfolding of a box goes one level down, and the semantic
E-Box recurs on the index exactly as in `typed_sem_live`.

**O-New and F-New.** One existential picks S, π, W', m1 and m2. The
soup then has one environment A and no separate Π. `sp_pdual` reads the
protocols of A.

## 3. The DF side keeps its proofs

Nothing outside relation/Relation.v reads `RelA`, `mk_larg`, `Vbody`,
`Etop`, `Eind`, `Ptop` or `Pind` (grep). Every DF and live proof reads the
relation through `Vrel_*_iff`, `Varr_rel`, `Erel_iff`, `Erel_ind`,
`Prel_iff`, `Prel_ind`, `Prel_clauses`, `Prel_0` and the clause
definitions `Ebody`, `Esteps`, `o_*`, `Varr`, `Pbody`, `Psteps`, `q_*`.
These definitions stay as the counter-free reading of the clauses, and
the lemmas above become theorems about mode None. Their proof is one
lemma, that mode None reads neither φ nor d (`mrel_none_indep`, by
induction on the level and on the least fixed point), plus a clause by
clause comparison. So compat/, static/, the DF examples and the process
level keep their statements and their proofs.

## 4. The LF side, proof plan

New files, all at mode `Some N`, generic in κ where the copy is free.

1. relation/MRel.v (the clause bodies, in Relation.v itself) and
   relation/MClosure.v: unfolding equations of mode `Some N`, values are
   values, exactness (`dom Θ = fends v`, `dom φ = dom Θ`), world
   monotonicity, down-closure in the level, frame and counter
   monotonicity (`cle`, as FuelMono), future antitonicity.
2. lf/MRename.v: renaming of held ends, Rename.v and RenameInd.v with
   the counter clauses at the renamed φ (FuelUnfold.v already shows the
   identity clauses rename).
3. lf/MBind.v: the bind lemma for one frame, Bind.v with the frame
   accounting of FuelBind.v (`fkont`: after i ≤ c1 actions of the hole
   the context's counters are φK − i and the frame d − i).
4. lf/MValues.v, lf/MSub.v: value constructors, subtyping, `teq`,
   `crT` and points (Blind.v, FuelSub.v, FuelValues.v).
5. lf/MRedex.v: the redex lemmas (Redex.v with CostRedex.v).
6. lf/MSem.v, lf/MRules.v, lf/MFund.v: the semantic judgment with marks
   and counters (`sem_later` with `envf`), one compatibility lemma per
   typing rule (LiveRules.v with CostRules.v), the induction of
   `typed_sem` at mode `Some N`, and `lf_thread`, the closed thread at
   its tickets in E[κ_L, Some N] at every level.
7. soup/: `soup_gen` takes one thread relation (A, φ, U, e) and drops Π.
   SoupStep, SoupSync, SoupLink, SoupTau, LFLocal, SoupCompose,
   LFCompose, LFAdequacy read the one relation. `lf_p_term` takes the
   thread from `lf_thread`.
8. CheckAll.v, then delete fuel/, cost/ and fuel/Merged.v, keeping the
   few lemmas the soup still needs about counters (`refill`, `cle`,
   `renk`, …) in one file.

## 5. Counterexamples

Each rejected program is rejected by the soup, each accepted one by the
fundamental theorem of mode `Some N`.

- rx-postpone (the loop ticks b past 0). The receiving thread's own
  O-Recv clause asks `act(o)`, so `spare` of b fails after m rounds. One
  thread, same clause as FuelE. Rejected.
- rx-delegate (sender and receiver pick incompatible credits). The
  soup pairs the protocols of the two ends in A (`sp_pdual`), now the
  same A that E reads. Rejected as before.
- rx-relink (tickets of the relinked end fall). `lok` in O-Link and the
  ticket sum `sp_tsum` of the soup, unchanged. Rejected.
- rx-chain (points of new ends descend forever). The ranked world of
  the soup and the readiness of E, unchanged. Rejected.
- Infinite spawn chain. Spawn costs 0 at κ_L, so the least fixed point
  of E has no derivation, unchanged. Rejected.
- `!(f = force f)`. A force costs 1 and obliges `1 ≤ d` and ticks the
  counters. Typed only with a frame, and every unfolding goes one level
  down. The semantic E-Box recurs on the index. No guard. Accepted where
  it types.
- Fork-join, the controller #20, the copycat and the forwarder. Typed at
  `Some N`, so accepted by the fundamental theorem of mode `Some N`.
  The joint quantifiers only weaken hypotheses at negative positions,
  and every compatibility lemma of today reads its argument values in V
  and in FV at the same time, so it reads them in the one V.

The joint quantifier makes the relation weaker, never stronger, at a
receive: the receiver need only continue for values that satisfy both
components at once, which is what a sender in the soup provides (its
O-Send clause gives the payload in the one V). So adequacy reads the
same facts as today.

## 6. Statements

Kept: `soundness`, `soundness_source`, `live_soundness`, `lf_soundness`
(+ `_source`, `_run`, `_padovani`), `connect_n_*soundness`,
`algo_*`/`alg_*`, every `*_deadlock_free` and `*_lock_free`,
`conservative`, and every DF/live intermediate theorem. Changed (recorded
when they land): `soup_gen`, `soup_inv`, `Soup`, `SoupK`, `lf_p_term`,
`cost_fundamental` and `fsem_of_cost` (replaced by the fundamental theorem
of mode `Some N`), `lf_term_merge`, `lf_unfold` (gone with Merged.v).

## 7. Result (Rocq)

All three goals landed, with the author's additions of 2026-11-28 (one
environment, one result type, frame and future as parameters).

- relation/Relation.v. One fixpoint `MRelA κ` over `marg`, the mode
  `cm` an argument of V and E, P reading V at mode None. `Vrel`, `Erel`,
  `Prel` are mode None at `mlift Θ`. `mnone_indep` shows that mode None
  reads `mproj Ψ` alone, `MEsteps_none_iff` compares its clauses with the
  counter-free `Esteps`, and the old equations (`Vrel_*_iff`, `Erel_iff`,
  `Erel_ind`, `Prel_iff`, `Prel_ind`) are theorems with their old
  statements. compat/, static/ and the DF examples are untouched.
- relation/MClosure.v (values, exactness, world, level, future),
  MBind.v (`Em_bind` with the frame accounting of F1), MRename.v
  (`Em_rename`, `Vm_rename`, any mode), MSub.v (teq, crT, aging,
  subtyping, constructors), MRedex.v (every redex at mode Some N),
  MSem.v and MRules.v (the semantic judgment `msem` and one lemma per
  typing rule), MFund.v (`typed_msem`, `lf_thread`), MMono.v (`Em_cle`,
  `Em_credits`, the relation is upward closed in the counters, so an
  entry `o : S_x^{a,m}` may read its credit as a lower bound).
- soup/. `soup_gen` takes one thread relation over one environment
  `kenv A K t` (protocol and point of A, counter and tickets of K), no Π,
  `sp_pdual` on A. `lf_p_term` keeps its statement, through
  `lf_p_term_gen` and `lf_thread`.
- fuel/ and cost/ are gone. relation/Counters.v keeps the counter
  primitives, static/Exact.v the exactness of typed terms,
  examples/Forwarder.v the forwarder (`dead_thunk_rejected` now reads V
  of the one relation at any mode).

No guard, no new premise in a typing rule, no syntactic clause. The
counter clauses at mode Some N are the clauses of FuelE at the identity
renaming, with the moved ends read off the split of the environment.

Changed statements: `soup_gen`, `soup_inv`, `soup_invk`, `Soup`,
`SoupK`, `soup_term`, `lf_soup_term`, `dead_thunk_rejected`. Gone:
`cost_fundamental`, `fsem_of_cost`, `fw_fsem`, `lf_term_merge`,
`lf_term_merge_l`, `lf_unfold`, `LRel_inl`, `LRel_inr`, `LE_iff`,
`LV_iff`, `FuelE_unfold`, `Vfuel_crT`. New: `typed_msem`, `lf_thread`,
`lf_p_term_gen`, `mnone_indep`, `Em_bind`, `Em_rename`, `Em_cle`,
`Em_credits`, `Vm_crT`. Every top-level result keeps its statement.

Counter updates and the paper's lowering. `mtick Ψ` lowers every counter
by one, truncated at 0, and every clause that lowers asks `fspare` (every
end with S ≭ Skip has counter at least 1) and `1 ≤ d` first, so the
lowering is the partial lowering Θ − 1 of conv:lf exactly where the paper
writes it. The Rocq states it on counters, not through tage/lage/thage,
because a run-time environment has counters, not credits. `Em_cle` makes
the two readings agree.
