# Design check, one term relation and one value relation

2026-11-28, branch one-rel at fb75c0d1 (main after the merge of lf-as-p).
Stage 1 is on paper. I read relation/Relation.v (`Ebody`, `Eobl`, `Varr`,
`Vbody`, `mk_larg`), relation/CostTable.v, fuel/Fuel.v (`Fobl`, `Vty`,
`Fdef`, `mk_flarg`), fuel/FuelMono.v, fuel/FuelValues.v (`Vty_arr_rename`),
fuel/Merged.v, compat/Rename.v and compat/RenameInd.v, cost/CostSem.v,
cost/CostFund.v, static/Fundamental.v (`typed_sem_live`), soup/State.v,
soup/Soup.v, progress.md (S6 one clock, S8 one clock) and check-lf-as-p.md.

## Verdict

Route (a) in its strict form is a heavy block. Route (b) as an index
equivalence is false. The route that works is a variant of (b) and (c).

1. One Rocq fixed point whose argument is either an argument of the
   relation at κ_L or an argument of the counter relation. Its two
   components are `Erel κ_L`, `Vrel κ_L`, `Prel κ_L` and `FuelE`, `Vfuel`
   (lemmas, by well-founded induction on the index). The paper then has
   one E and one V, each with a shaded component, and a premise names the
   component it reads by its arguments.
2. The counter clauses at the identity renaming determine the counter
   component whenever the protocols and the counters have one domain,
   which the single map Φ of the paper always has. This removes the
   renaming conjunct `Fren` of `lf_term_merge`.

The crux is the index. The two components keep their own index use, the
main component the cost of the label and the counter component every lower
index. The figure shows that use in its shaded premises, so nothing is
glossed. No theorem changes its statement.

## 1. Route (a), one relation with counter arguments

A single relation whose clauses carry the counter conditions and recurse
into the relation itself with E's index use has two separate problems.

**Joint quantifiers.** O-Recv, V-Arrow and P-Recv quantify over an incoming
value. In one relation the quantifier is joint, over values in V at Θ_in
and at Φ_in together. That relation is weaker than the pair, because its
hypothesis is stronger. `E ∧ Z ⟹ M` needs `M ⟹ E ∧ Z` at the argument of a
closure, and `M ⟹ E` fails there, because a value in V alone is not in the
joint V. So the fundamental theorem of M has to be proved for M from
scratch, every compatibility lemma of compat/ and static/ again. O-New and
F-New also choose their session types by separate existentials (S8), and a
joint creation picks one.

**One clock.** The counter component with E's index use (free steps at the
same index, a least fixed point over them) is now sound. The S7 failure
does not apply at κ_L any more. In S7 a force was free, so the forced box
`!(f = force f)` ran free steps forever and the least fixed point had no
derivation at index 1. Since F3 (fable-findings.md) κ_L charges a force 1
(`κ_L = CTable 0 1 0 0 0 1 1`), the live fundamental theorem needs no guard
(`typed_sem_live`, "no guard, a force costs one unit"), and every unfolding
of a box costs one index. A semantic E-Box for the counter component then
recurs on the index as it does today, and `cost_fundamental` keeps its
statement. The price is a rewrite. `FuelE` becomes an inductive family per
index, `Vfuel` reads a closure body at every index up to n with fuel on the
size of the type (as `Vbody`), and every proof that unfolds `FuelE` changes,
fuel/ (6 files), cost/ (8 files), soup/ (about 8 files) and CheckAll.v.
Together with the joint relation the count is above 60 files.

Route (a) fails the decision rule.

## 2. Route (b), an index equivalence

`∀ n. Z_n` (every step one index) against `∀ n. Z1_n` (E's index use) is
not an equivalence. The counter relation reads values contravariantly at a
receive and at a closure argument, so an induction on the index needs both
directions at every lower index, and `Z_j ⟹ Z1_j` fails for a term with an
endless run of free steps. The pair `E[κ_L] ∧ Z` against a merged one-clock
relation fails at the joint quantifiers of section 1. No lemma lets the
figure call one relation at one index use.

## 3. The route taken, one fixed point with two components

**Rocq.**

- `LRelA : Ix → larg + flarg → Prop`, `osfix` of the generator that sends
  `inl` to `mk_larg κ_L` and `inr` to `mk_flarg`. Lemmas `LRel_inl` and
  `LRel_inr` prove that the components are `RelA κ_L` and `FLevA` at every
  index, by `oind` and the two extensionality lemmas that exist already
  (`mk_larg_ext`, `Fdef_ext`, `Vres_ext`).
- `FuelE_unfold`. For `dom Π = dom φ`, `FuelE N n σ d Π φ e` holds iff the
  counter clauses hold of e at Π and φ, at the identity renaming. The
  direction from right to left renames one unfolding. It follows
  compat/RenameInd.v (`tstep_emap_act`, `act_offer`, `tstep_emap_back`,
  `fresh_pull` for a creation) and fuel/FuelValues.v (`eprefix`,
  `eunfix` for a received value), and reads the successors through
  `FuelE_rename` and `Vfuel_rename`. The domain condition is needed. Without
  it a renaming may merge an end of Π that φ lacks with an end of φ that Π
  lacks, and the child of a spawn then reads a protocol it never had.
- `lf_term_merge` loses `Fren` and holds under `dom Π = dom φ`.
  `lf_unfold` states rule E with its shaded parts for the one fixed point,
  each premise reading its component of `LRelA`.

Files. One new file (fuel/FuelUnfold.v), fuel/Merged.v, _CoqProject,
CheckAll.v. The soup, the fuel layer and the relation stay as they are.

**What every theorem keeps.** No statement of `lf_soundness`,
`soundness`, any `*_lock_free` or `*_deadlock_free`, `lf_sems_adequacy`,
`cost_fundamental` or `live_fundamental_ranked` changes. `lf_term_merge`
changes. It drops `Fren` and gains `dom Π = dom φ`. Print Assumptions
gains lines for the new theorems.

**Paper and map.** E and V each carry a shaded bracket for the counter
component, `e ∈ E^W_β⟦Θ ⊢ T⟧^F ⟦Φ ⊢ σ ! d⟧^N` and
`v ∈ V^W_β⟦Θ ⊢ T⟧ ⟦Φ ⊢ σ⟧^N`. A premise with only the shaded bracket reads
the counter component. The letters Z and ZV and lem:lf-merge leave the
body. The value figure carries the counter conditions of `Vty` as shaded
premises. The index use of the counter component stays visible in the
shaded premise of At-Free and At-Cost (every γ < β). The map blocks fu, fv,
fu-obls and fu-vs read the same, with the domain condition and the sum
fixed point as recorded deviations.

## 4. Open for the author

- One clock for the counter component is sound now (section 1) and would
  let At-Free and At-Cost read one premise for both components. It is a
  rewrite of fuel/, cost/ and soup/ of about 23 files.
- A relation with joint quantifiers needs its own fundamental theorem.

## 5. Result (stages 2 and 3)

- Rocq. fuel/FuelUnfold.v proves `Fclauses_rename` and `FuelE_unfold`.
  fuel/Merged.v defines `LRelA`, proves `LRel_inl`, `LRel_inr`, `LE_iff`,
  `LV_iff` and `lf_unfold`, and states `lf_term_merge` without `Fren` under
  `dom Π = dom φ`. `lf_term_merge_l` keeps its statement. make check closes
  308 of 308 (301 before, 7 new lines). No other statement changes.
- Paper. fig:term-rel and fig:value-rel carry the counter component as a
  shaded bracket, `\Ecomp`, `\Ecnt` and `\Vcnt` in notation.tex. The value
  figure gains the counter clauses of `Vty` and the shaded rule V-Thread.
  def:counters names one E and one V over both brackets, lem:lf-merge is
  gone, def:lf-rel reads the one relation. 0 undefined references.
  Previews in .claude/notes/paper/previews/one-rel-{10,11,15,27,28}.png.
- Map. Scripts .claude/notes/one-rel-map{,2,3,4}.py. Z and ZV are gone,
  v-rel carries the shaded counter clauses, fu-vs records the one fixed
  point and the domain condition. check.sh 0 errors, page test 15 of 15,
  map-faithfulness regenerated.
