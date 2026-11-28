# Fable review, the merged-relation presentation against the Rocq

2026-11-28, branch paper-merged-view at b072f765 (5834dde9 plus the
obligation figure). Read-only. I read paper/figures/value-rel.tex,
paper/figures/term-rel.tex (fig:term-rel and fig:term-obl), def:rel-anatomy
in paper/4-relation.tex, def:counters, def:lf-rel and def:lf-judgment in
paper/5-lock-freedom.tex, conv:lf and conv:implicit in paper/3-typing.tex,
the previous figures at 5834dde9^, and in the Rocq relation/Relation.v
(`Varr`, `Vbody`, `o_*`, `Ebody`, `at_cost_*`), relation/CostTable.v,
relation/Readiness.v (`ub_ltu`, `lbx_le`), fuel/Fuel.v (`f_act`, `fspare`,
`refill`, `fhand`, `Fobl`, `Vty`, `Vres`, `Fdef`), fuel/FuelMono.v
(`FuelE_mono`, `Vfuel_mono`), fuel/Merged.v, soup/State.v (`soup_gen`),
static/Contexts.v (`sinsts`), types/Types.v (`idle`, `tfree`),
types/SessSub.v (`ssub_df`), types/Costs.v, types/Points.v (`sel_pt`,
`bra_pt`), and the map blocks v-rel, e-rel, e-obl, fu, fu-obls, fv, fu-vs,
soup in docs/explorer/map.json. I built main.pdf at both commits
(0 undefined references) and read pages 11 to 14 and 17.

Classes. (A) a discrepancy the merge agent's goals remove, with what the
Rocq needs. (B) a presentation error independent of those goals. (C) fine.

## Counts

22 items judged. (A) 6 items, cross-cutting, touching every rule that
reads a successor or a value. (B) 6 findings, two of them older than the
branch. (C) everything else.

## Rule by rule

| item | verdict | note |
|---|---|---|
| V-Unit | C | `Θ = ∅` and `Π = ∅ ∧ φ = ∅` collapse into the one `∅`. |
| V-Sess | C, A1 | One entry `S'_x^{f,m}` with `S' ≈ S / S' ⊑ S` and `a ≤ f`. Rocq `Vbody` asks `seqv s' s` of the end in Θ and `Vty` asks `ssub S' s ∧ fle a f` of a second session type in Π with `φ = {o ↦ (f, m)}`, m the tickets of the type. `ssub_df` gives `S' ⊑ S ⇒ S' ≈ S` on erasures, so the replacement is sound for the merged relation. |
| V-Prod, V-Sum | C | Disjoint union and the injection read both components alike. |
| V-Arrow | B1, C | `a ≤ f(o)` for non-idle o, `Θ_c ≥ Θ − a` with the same ends and tickets, body at `Θ_c ∪ Θ'` with cost `c` match `Vty` (`fle a f.1`, `dom φ' = dom φ`, `f'.2 = f.2`, `fle (fsub f.1 a) f'.1`, `El j N (RTy U) c (Π ∪ Πu) (φ' ∪ φu)`). The dropped `fends(e) = dom Φ` and `dom Π = dom φ` are the exactness sentence of def:rel-anatomy ("a closure or a box owns exactly the ends in its body") and the one environment. The joint quantifier over `w` is A3. The index `γ < β` is the documented κ_DF reading (file comment, map v-rel shows `γ + κ_β ≤ β`), see the note under (C). |
| V-Box | C | Dropped `s̄ ∈ sinsts N`. `sinsts N ss = contractive ∧ sscoped ∧ (N = ∞ → sty_df s = s)`. At a finite N this is the well-formedness of conv:implicit that def:rel-anatomy already imposes, and the N = ∞ clause is a Rocq device for the deadlock-free instance of the counter relation, which the paper never reads. The merged premise `U[s̄][x̄] ! c` is `sinst_ty ss (ty_inst xs U)` with frame `c`. |
| V-Ex | C | `Vty` at `TEx` reads `T1` unsubstituted, the merged premise reads `T[x̄]`. The counter part reads no point, so the two agree. |
| E | C, A1, A4 | (stop), (ready), (step) as `Ebody` plus `Fdef` (val) and (step) at the identity renaming (`FuelE_unfold` needs `dom Π = dom φ`, trivial with one map). |
| At-Free, At-Cost | A4 | One premise. Today the counter component reads every successor at every `γ < β` (`f_beta`, `f_send`, ... each `∀ j, olt j n`), also after free steps. |
| Θ↓ | C | `ctick <$> φ`, tickets kept, `∞ ∸ 1 = ∞`. |
| positive(Θ, d) | C | `fspare Π φ (dom φ) ∧ fle (Some 1) d`, idle ends exempt, idle read on the entry (`idle_at`). |
| act_o(Θ, d) | C | `f_act o = ¬ idle_at Π o ∧ o ∈ dom φ ∧ fspare Π φ (dom φ ∖ {o}) ∧ fle 1 d`. `o ∈ dom φ` is the `Θ(o) ≐ …` premise of each action. |
| O-Beta | C, A4 | `at_cost_E (c_beta κ)` plus `f_beta`. |
| O-Force | C | `o_force` is `at_cost_E (c_force κ)`, `f_force` is `fspare Π φ (dom φ) ∧ fle 1 d` and the successor at `ftick d`, `ctick <$> φ`. Matches `positive(Θ, d)` and `e' at Θ↓ ! d ∸ 1`. |
| O-Close | C | `delete o Π`, `ctick <$> delete o φ`, `ftick d` is `(Θ ∖ o)↓ ! d ∸ 1`. |
| O-Spawn | C, A2, A4 | `v ∈ V⟦Θ_M ⊢ (∗ ⊸^⊤_⊥ [∞] ∗)^0⟧` against `∀ γ < β. v ∗ ∈ E_γ⟦Φ_M ⊢ thread ! ∞⟧`. Equivalent for the merged relation. V-Arrow at credit 0 asks nothing of the captured counters, `l = ⊥` asks nothing of the points, `⊤ ≺ F` is `F = ∅` (`ub_ltu W UTop F ↔ F = ∅`), the argument at `∗` is `∗` with `Θ' = ∅`, so the premise reads the body `e[∗/x]` at every `γ < β`, every `W' ⊒ W` and every `Θ_c ≥ Θ_M` at frame `∞` and result `∗`. The Rocq reads `App v EUnit` at the captured counters exactly and at result `RThread`. `App v ∗` at `γ` is the body at every `γ' < γ` by `f_beta`, counters above the captured ones are covered by `FuelE_mono`, and `RThread` (`Π = ∅ ∧ φ = ∅` for any returned value) is `V` at `∗` because the main component already forces the value to be `∗`. `dom Θ_M = fends(v)` is the exactness sentence. |
| O-New | C, A1 | `cfresh`, `∃ S π W'`, `new_env c S π Θ` and `ffresh`, `∃ S m1 m2`, `tsum_ok N m1 m2`, `pnew`, `cnew m1 m2` (counter m1 and tickets m1). The paper picks one `S` where the Rocq picks `S` and `Ŝ` separately (A1). |
| O-Send | B2, C | Counter updates right. Payload at `Θ_M↓` is `fhand (fends w) φ = ctick <$> mres (fends w) φ`, the continuation at `Θ_r↓[o ↦ S_{x⁺}^{m,m}]` is `refill o (mrem (fends w) φ)`, cost `ftick d`. Dropped `positive(Φ_M)`. It is implied, because `f_act o` asks `fspare Π φ (dom φ ∖ {o})` and `fends w ⊆ dom φ ∖ {o}`, so the separate `fspare Π φ (fends w)` of `f_send` is redundant in the Rocq too. The index of the payload is B2. |
| O-Recv | B3, A3, C | `refill o φ ∪ φi` is `Θ↓[o ↦ S_{x⁺}^{m,m}] ∪ Θ_in`, cost `ftick d`, index `γ < β` in both components (`c_take = 1` in both tables, `f_recv` at `j < n`). |
| O-Select, O-Branch | C | `refill o φ` with the chosen branch, `sel_pt x i = (x·κ_i)‾`, `bra_pt x i = x·κ_i`, cost `c_give` and `c_take`, `ftick d`. |
| O-Link | C, A4 | `o1 ≠ o2`, `Θ(o1) = (S, x)`, `Θ(o2) = (S', x̄)`, `sdual S S'` (`S' ≈ dual S`), and `plink` (`ssub S (dual S')`), `lok N φ {o1, o2}` (`f1 + m2 > N ∧ f2 + m1 > N`), successor at `mrem os`, cost `d` unchanged. `ssub_df` makes the `\lfalt` replacement sound. |
| def:rel-anatomy | C, A1 | Table and conventions right. `N` is listed as a component but appears in no relation form (readability, below). |
| def:counters | A1 to A5 | Cites `LRelA`, `LE`, `lf_unfold`, which define the pair with separate environments, result types and index uses. |
| def:lf-rel | C, A1, A2 | `K(o) = (t, x, f, m)` is `hold`. Threads at `T_t ! ∞`, `T_t ∈ {T, ∗}`, future `∅`, match `sp_rel` (`kres K t A`, `U t`, `U t = T ∨ U t = TUnit`) and `sp_fuel` (`kres K t Π`, `ctrs K t`, `RThread`, frame `None`). "Dual points and dual protocols with tickets of sum at most N" is `sp_sdual`, `sp_pdual` (`ssub (dual P) P'`), `sp_tsum`. Not mentioned, as before the branch, are `sp_cap` (`f ≤ m ≤ N`), `sp_fin` and `sp_sigcap`; the pointer to app:soup that carried them is gone at HEAD (B6). |

## (B) findings

B1. paper/figures/value-rel.tex:31 (both commits). The body of V-Arrow
reads `E^{W'}_γ⟦\lf{Θ_c} ∪ Θ' ⊢ U ! c⟧`. Under conv:lf a shaded part is
absent in the deadlock-free instance, so that instance reads `⟦ ∪ Θ' ⊢ U⟧`
and the environment `Θ` of the closure is lost. The caption repairs it in
words ("in the deadlock-free instance Θ_c = Θ"), the formula does not. Fix
`\lfalt{\cTheta}{\cTheta_c} \cup \cTheta'`, the replacement form that
V-Sess and O-Link already use.

B2. paper/figures/term-rel.tex:69 at HEAD (5834dde9:54). O-Send reads the
payload at the index of the obligation, `w ∈ V^W_β⟦Θ_M↓ ⊢ U[x·j̄]⟧`. In
κ_DF a send is free and β is right. In κ_L a send costs one (`c_give κ_L =
1`), `o_send` reads the payload through `at_cost_V n (c_give κ)`, every `γ`
with `γ + 1 ≤ β`, and `f_send` reads it at every `γ < β`. The one-index
merged relation reads it at the cost of the label as At-Cost does for the
successor. Before the branch the main premise had the same κ_DF index and
the shaded counter premise said `∀ γ < β`, so the κ_L reading was on the
page; now it is nowhere, and the premise is unshaded, so conv:lf gives no
second reading. Fix one of: write the payload with the successor's
convention, `w at Θ_M↓`, with an At-Free/At-Cost pair for values (the
Rocq has `at_cost_V`); or `\lfalt{\beta}{\gamma}` with a binder
`\lf{∀ γ. γ + κ(ℓ) ≤ β}`; or one caption sentence "in the lock-free
instance the payload of O-Send is read at each γ with γ + κ(send) ≤ β".

B3. paper/figures/term-rel.tex:75 at HEAD (5834dde9:60). O-Recv binds
`∀ γ < β, w, Θ_in` although `w` is the value of the label `recv o w` in the
conclusion. The Rocq `o_recv o w e'` and `f_recv o w e'` quantify over
`Θin` (`Πi`, `φi`) for the `w` of the label, the step clause quantifies
over labels, and the map's e-obl writes `∀ γ, Θ_in`. With the inner `∀ w`
the premise asks the successor `e'`, which contains the label's `w`, to be
related at the ends of every other value. Older than the branch. Fix drop
`\valB` from the binder.

B4. 5834dde9 only, repaired at b072f765. At 5834dde9 the force obligation
was in neither figure nor appendix. The caption pointed to app:e-obl for
O-Select, O-Branch and O-Link, the map's e-obl has no O-Force ("a force is
in fu-obls"), and the old pointer to app:fu-obls was gone. HEAD adds
O-Force, O-Select, O-Branch and O-Link to fig:term-obl in merged form, and
all four are (C) against the Rocq (table above).

B5. Body against appendix. At 5834dde9 the appendix (Fig. E.3 e-obl, and
the blocks fu, fu-obls, fv, soup, pages 27 to 30) still showed the
two-bracket form, so O-Select, O-Branch and O-Link, to which the caption
sent the reader, existed only with `Φ`, `act o` without `d`, `positive`,
`thread`, `Ŝ`, separate `∀ γ < β` counter premises, `fsem`, FV-Thread,
FV-Arrow with `fends e = dom Φ`, FV-Box with `sinsts N`, and the soup
table with `Δ(o) = (S_x, P^{f,m})` and `⟦Δ^Φ_t ⊢ thread ! ∞⟧^N`. HEAD
removes these five blocks from paper/gen/appendix.tex, so the body is the
only place and the disagreement is gone from the PDF. Two things remain.
paper/gen/appendix.tex is generated ("Do not edit", from map2tex.py and
the map), so `make gen` restores the five blocks until the APPENDIX list
of .claude/notes/paper/tools/map2tex.py changes. And the map blocks
e-rel, v-rel, e-obl, fu, fu-obls, fv, fu-vs, soup, sj-all still carry the
pair with two environments, which under "explorer always current" is
right until the Rocq lands; the body is then ahead of the map by design
of the preview, and PLAN.md should say so.

B6. paper/5-lock-freedom.tex:130 at HEAD. def:lf-rel ends "each end of Σ
is held at its entry" and the cref to app:soup is gone with the block, so
the conditions summarised as "K fits P and Σ" (`sp_owner` to `sp_sigcap`,
among them `f ≤ m ≤ N`, finite counters, interface tickets at most the
annotation) have no written form in the paper any more. Fix list them in
def:lf-rel or keep a soup block in the appendix.

Smaller points, not counted. The header comment of
paper/figures/term-rel.tex:2–4 still says the three choice and link rules
are in the appendix. fig:term-obl has no `\cref` in the body yet. O-New
writes `at_{W'}` although the `at` judgment of fig:term-rel shows no world,
older than the branch.

## (A) items and what the Rocq needs

A1. One environment. Today `senv = gmap cend (sty * point)` for E and V,
`penv = gmap cend sty` and `cenv = gmap cend (fuel * fuel)` for the counter
component, with no link between Θ and Π inside `LE` (`lf_unfold` only
asks `dom Π = dom φ`); the link exists in the soup alone (`sp_dom`,
`sp_pts`, `sp_sdual` on A, `sp_pdual` on Π). The merged relation needs one
map `o ↦ (S, x, f, m)` (static/ has `tentry`), E's clauses reading `S` and
`x`, the counter clauses reading `S`, `f`, `m` of the same entry, V-Sess
with one `S'` under `ssub S' s` (`seqv` follows by `ssub_df`), O-New and
F-New with one existential `S` (S8), O-Link with one duality premise
`ssub S (dual S')`, the soup with one `A`, and `FuelE_unfold`'s domain
condition gone.

A2. One result type. Drop `rty` and `RThread`. Threads run at `RTy TUnit`
or `RTy T` with frame `None`, `Vres RThread` (`Π = ∅ ∧ φ = ∅`) becomes V
at a `tfree` type, which needs the lemma `v ∈ V⟦Θ ⊢ T⟧ → tfree T → Θ = ∅`
(by induction on `tfree`, boxes and unit own nothing). `sp_fuel` reads
`U t`. O-Spawn's child clause becomes the closure premise at
`(∗ ⊸^⊤_⊥ [∞] ∗)^0`; the equivalence uses `FuelE_mono` (counters above the
captured ones) and `f_beta` (`App v ∗` against the body).

A3. Joint quantifiers. O-Recv, V-Arrow and the process rule Q-Recv
quantify once over a value in the joint V. check-one-rel.md §1 shows the
joint relation is not equivalent to the pair at a closure argument
(`M ⇒ E` fails), so the fundamental theorem and the compatibility lemmas
of compat/ and static/ are proved for the merged relation directly.

A4. One index. The counter clauses read a successor at the cost of the
label, inside the least fixed point for the free steps of κ_L (β, new,
spawn, link) and at `γ + κ_L(ℓ) ≤ β` otherwise, instead of `∀ γ < β`
everywhere (`f_beta`, `f_new`, `f_spawn`, `f_link`, `f_send`, `f_recv`,
`f_close`, `f_select`, `f_branch`, `f_force`). The closure body is read
at `γ + κ_L(β) ≤ β`, that is `γ ≤ β` including β (the `ENb` reading of
`Varr` by fuel on the type size), the box body and the send payload at
`γ + 1 ≤ β`. check-one-rel.md §1 argues this is sound since a force costs
one, and counts about 23 files in fuel/, cost/ and soup/. Until then the
figures' γ < β in V-Arrow and β in O-Send's payload describe κ_DF, see B2
and the (C) note.

A5. The citations. def:rel-anatomy cites `Vrel`, `Erel`, `Prel` and
def:counters cites `LRelA`, `LE`, `lf_unfold`. Today these are the pair
and its conjunction. After the merge they name one fixed point with one
argument type, and `LE_iff`, `LV_iff`, `lf_term_merge`, `LFbody` lose
their purpose.

A6. def:lf-rel. `soup_gen` with one `A`, `sp_fuel` folded into `sp_rel`
at result `U t` and frame `∞`, and `SoupK`, `lf_semk`, `lf_sems` restated
over the one relation. thm:lf-fundamental (1) then no longer erases the
annotations (`|Δ|`, `|T|`).

## (C) notes worth keeping

- The κ_DF index arithmetic in the figures (V-Arrow `γ < β`, V-Box
  `γ < β`, O-Send's payload at β) is a documented simplification (comment
  at the top of value-rel.tex, map v-rel shows `γ + κ_β ≤ β`). With the
  appendix blocks gone, the body is now the only statement of the
  relation, so the caption of fig:value-rel should say that κ_L reads
  the closure body at `γ + κ(β) ≤ β`, and B2 covers the payload.
- The `∀ W' ⊒ W` of V-Arrow and E and the readiness clause belong to the
  main component only. def:counters says "the counter parts read no
  point and no world", which is the right sentence for the merged form.
- def:lf-ann already states the run-time counter discipline in words
  (reset to the tickets, every action lowers the others, a send lowers
  each sent end by one), and Θ↓, `act` and the updates of fig:term-obl
  match it.

## Readability and undefined symbols

The one-environment figures read well. Each figure fits one page, the
shaded additions are local (a superscript, a `↓`, one premise), and
`\lfalt` makes the two replaced premises (V-Sess, O-Link) explicit. The
helper box in fig:term-rel defines `Θ↓`, `positive` and `act` before use,
and the caption gives `f(o)` and `idle o`.

Symbols the body uses and never defines.

- `∸` (truncated subtraction) in Θ↓ and in `d ∸ 1`. def:lf-ann has only
  `∞ − c = ∞`.
- `κ_L` itself. fig:term-rel gives the table of κ_DF; the values of κ_L
  (1 for force, send, select, close, recv, branch, 0 for β, new, spawn,
  link) are only in the appendix block ct-costs.
- `N` in the relation. def:rel-anatomy lists it as a component, no
  relation form carries it, def:counters says "at a bound N", and it
  surfaces in O-New and O-Link.
- `W' ⊢ ⊤ ≺ F` in O-Spawn through V-Arrow. That `⊤` admits only `F = ∅`
  is in the appendix (3-typing.tex:62 points to app:t-side).
- `U[x·j̄]`, the payload instance of O-Send and O-Recv, is defined only
  in the appendix block ty-payload.
- `at_{W'}` in O-New, since the `at` judgment shows no world.
- The subtyping `S ⊑ S'` of V-Sess and O-Link is defined in app:t-subs
  and named in the algorithmic section, not in sec:typing's prose.
