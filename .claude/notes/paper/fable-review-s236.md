# Faithfulness review of sections 2, 3 and 6 against the Rocq

Date 2026-11-28. Read-only review of `paper/1-intro.tex`, `2-language.tex`,
`3-typing.tex`, `6-algorithmic.tex`, the body figures `syntax`,
`points-example`, `worlds`, `world-example`, `types`, `typing-core`,
`typing-rest`, `typing-orders`, `typing-boxsub`, `process-typing`, and the
parts of `paper/gen/appendix.tex` and `paper/gen/defs.tex` that belong to
these sections. Ground truth is `theories/static/Typing.v` (constructors
`e_*`, `p_term`, `p_connect`), `static/Contexts.v`, `static/ConnectN.v`,
`types/*.v`, `lang/*.v`, `lockfree/Fair.v`, `algorithmic/*.v`. The map
`docs/explorer/map.json` served as the secondary reference. Sections 4 and 5
were skipped as instructed.

The PDF builds cleanly (`make -C paper` after deleting `rocqrefs.tex`), with
no undefined reference, no overfull box, and every `\rocq{…}` name in scope
resolves in `rocqrefs.tex`. Every `\cref` target in scope has a label (the
`app:<block>` labels come from `\mapblockhead`).

Counts. Wrong 3, missing premise 4, undefined symbol 4, inconsistent
notation 12, harmless simplification not covered by a convention 4.

## Wrong

W1. `paper/3-typing.tex:21` (conv:lf). "A shaded part X belongs to the
lock-free instance at a finite bound N and is ∞ in the deadlock-free
instance." Applied to the shaded premises of E-Link
(`figures/typing-core.tex:33`, `a_1 + m_2 > N`, `a_2 + m_1 > N`) this reads
∞ + ∞ > ∞, which is false. Rocq `lgt` (`types/Costs.v:72`) is `True` at
`N = None` by definition, so the deadlock-free instance drops the premise.
Fix. Say that in the deadlock-free instance every shaded annotation is ∞ and
every shaded premise holds, and name E-Link as the case where this is by
definition rather than by arithmetic.

W2. `paper/figures/worlds.tex:14`. `sel(x, i) = \overline{x·i}` and
`bra(x, i) = x·i`. Everywhere else in the body the branch index is
`i ∈ {1, 2}` (`select_i`, `inj_i`, `S_i`, E-Case writes `i ∈ {1, 2}`), so
the first branch would land at `x·1` and the second at `x·2`. Rocq
`sel_pt x i = (x·bfield i)‾`, `bra_pt x i = x·bfield i` with
`bfield false = 0`, `bfield true = 1` (`types/Points.v:97-99`), used by
`e_select`, `e_branch` and the head steps `t_act_select`, `t_act_branch`.
The labels are 0 and 1. E-Select and E-Branch in
`figures/typing-rest.tex:60-70` write `x·κ_i` and the caption says only
"κ_1 and κ_2 are the field labels of the two branches", so the reader cannot
recover 0 and 1 from the body. Fix. State `κ_1 = 0`, `κ_2 = 1` in the
caption of fig:typing-rest, write `sel(x, i) = \overline{x·κ_i}`,
`bra(x, i) = x·κ_i` in fig:worlds, and either use `sel`/`bra` in the two
rules or drop them from fig:worlds (nothing in the body uses `sel`, `bra` or
`payload(x, n)`).

W3. `paper/3-typing.tex:49` (def:judgment). ε is "the number of actions e
performs before it returns". Rocq `c` is an upper bound. `e_sub` raises it
(`fle c c'`), `e_case` takes `fmax`, and `e_force` adds 1
(`fadd c0 (fadd (Some 1) c)`), so a force counts as well. The map says "an
upper bound on its session actions". Fix. "an upper bound on the number of
session actions and forces of e".

## Missing premise

M1. `paper/3-typing.tex:21` (conv:lf) and every rule that writes `Δ − ε`,
`Δ − a`, `T − ε` (E-App, E-Pair, E-LetP, E-LetU, E-Case, E-Abs, E-Send).
The convention says "Δ − ε is Δ with each credit lowered by ε". Rocq
`tage`, `lage`, `thage` (`static/Contexts.v:530-556`) are partial. A
non-idle end asks `ε ≤ a` (`age_sess`, `fle c a`), a closure asks `ε ≤ a`
(`age_arr`), an idle end truncates at 0 (`age_idle`, `fsub`), and `thage`
asks `a ≤ m` of each end. The map carries this as `def(H − c)` in
t-judgment and as the block t-agecap, which the body never cites. So in the
lock-free instance each rule that writes `Δ − ε` has the hidden premise that
the lowering is defined. Fix. In conv:lf: "Δ − ε lowers each credit of Δ by
ε and is defined only when each non-idle end and each closure of Δ has
credit at least ε; an idle end's credit stops at 0. Writing Δ − ε or T − ε
in a rule asks that it is defined (Appendix t-agecap)." Also define `T − ε`
on types, which conv:lf does not.

M2. `paper/3-typing.tex:29` (conv:implicit) and `figures/process-typing.tex`.
P-Connect in Rocq asks `C1 ## C2`, `C1 ## chans Σ2 ∪ chans Σ_C`,
`C2 ## chans Σ1 ∪ chans Σ_C`, `chans Σ1 ## chans Σ2`, `chans Σ1 ## chans Σ_C`,
`chans Σ2 ## chans Σ_C` (`static/Typing.v`, `p_connect`), and P-Term asks
`chans_of Σ ## C0` (`p_term`). The convention covers only "Contexts". The
definition of `P1 ∥_{Σ_C} P2` (def:proc-judgment) mentions disjoint thread
names but not disjoint restricted channels. Fix. "Contexts, interfaces and
channel sets combined in one rule are disjoint", as the map's convention on
∪ and ⊎ says, or add to the ∥ clause that the restricted channels of P1 are
disjoint from the channels of P2 and of Σ_C.

M3. `paper/figures/typing-boxsub.tex:41-74`. No `∗ ≤ ∗` (Rocq `sub_unit`).
Without it `≤` is not reflexive at unit, and Sub-Prod on `∗ ⊗ S_x` needs
it. Fix. Add "and ∗ ≤ ∗" to the caption or a Sub-Unit axiom.

M4. `paper/6-algorithmic.tex:41` (def:oracles). `Γ ⊢_W C[x̄]` "for
E-Force". Rocq `HoldOracle` is the premise of E-Force, E-Pack and Sub-Ex
(`algorithmic/Oracles.v`, header and `o_hold`). Fix. "for E-Force, E-Pack
and Sub-Ex".

## Undefined symbol

U1. `C(ῑ)`. Used in E-Box (`typing-orders.tex:21`), E-Open
(`typing-boxsub.tex:23`), Sub-Ex (`typing-boxsub.tex:70`), def:creation
(`3-typing.tex:117`) and def:oracles. The body defines only `C[x̄]`
(def:judgment, "instances C[x̄]") and `C[ρ]` (fig:worlds caption). E-Pack
(`typing-boxsub.tex:17`) writes `Γ, C ⊢ l ≼ T` without `(ῑ)` for the same
thing (Rocq `ex_wf` opens `hc_open m C Γ`). Fix. One sentence in def:side:
"C(ῑ) is the instance of C at the bound point variables ῑ, added to Γ as a
hypothesis", and write `Γ, C(ῑ)` in E-Pack.

U2. `S ⊑ S'`. Sub-Sess (`typing-boxsub.tex:43`) and def:oracles
(`6-algorithmic.tex:45`) use it for the lock-free session subtyping (Rocq
`ssub`, `types/Types.v:579-594`), which the body never defines. The
appendix caption of t-subs is the only description. The same symbol is
world extension in fig:worlds (`\wext`, `worlds.tex:28`). Fix. Define it in
conv:lf ("S ⊑ S' is S ≈ S' except that a received payload may lose credit
and a sent payload may gain it, Appendix t-subs") and give one of the two
relations another symbol.

U3. `unl T` on a type. E-Open writes `¬unl T` (`typing-boxsub.tex:23`) and
E-Contract `unl U` (`typing-boxsub.tex:36`). def:side defines `unl Δ` on
contexts only. Rocq `unlimited T` is "T is a box type"
(`types/Types.v:638`). Fix. "unl T holds when T is a box type, and unl Δ
when every entry of Δ is."

U4. `n` and `j̄` in payload instantiation. `figures/types.tex:19` defines
`T[x·j̄] = T[x·0, …, x·(n−1) / ι_0, …, ι_{n−1}]`. The macro `\payload`
prints `j̄` as the index, the definition uses `ι`, and `n` is `|ῑ|` without
being named. Fix. `T[x·ῑ]` or "for ῑ = ι_0 … ι_{n−1}". Also `Point` in
`C ⊆ {x ≺ y | x, y ∈ Point}` is never introduced, only `Point_A`.

## Inconsistent notation

I1. Cost composition. The body writes `+` (E-App `ε_1 + ε_2 + ε`, E-Force
`ε_0 + 1 + ε`, E-Send `ε + 1`, E-Pair `ε_1 + ε_2`). The appendix, generated
from the map, writes `·` and defines `ε_1 · ε_2 = c_1 + c_2` in t-judgment.
Fix. Change the map's t-judgment and r-* blocks to `+` and regenerate, or
define `·` in def:judgment. The body form is the simpler one.

I2. Γ in subtyping. Sub-Ex concludes `Γ ⊢ ∃… ≤ ∃…` and its premises write
`Γ, C(ῑ) ⊢`, while Sub-Sess, Sub-Prod, Sub-Sum, Sub-Arr, Sub-Box and every
`≤` premise of a typing rule (E-Sub, E-Send `T' − 1 ≤ T[x·j̄]`) omit Γ. Rocq
`tsub W Γ` carries W and Γ throughout (`static/Contexts.v:587`). The map has
the same mix. Fix. In def:side: "T ≤ U is read under the Γ and W of the
rule, and Sub-Ex shows Γ because it extends it."

I3. Credit `a` and variable `a`. E-Abs reads
`Γ ; Δ − a, a : T ⊢^{△u} e : U` and concludes `(T ⊸ U)^a` for `λa.e`
(`typing-rest.tex:24-26`); E-Chan's `a ≤ m` sits beside E-Var's `a : T`.
The credit and the term variable share the letter and differ by colour only.
Rocq and the map use `a` for credits. Fix. Rename the term metavariable
(`\vr` in `lrlight.sty`), since the credit is fixed by the map.

I4. Latent cost `[c]` versus `[ε]`. fig:types, E-Spawn and conv:lf write
`[c]`; E-App, E-Abs, E-Box, E-Force, Sub-Arr, Sub-Box write `[ε]`. conv:lf
distinguishes "the latent cost [c] of a closure, the cost ε of a term", and
E-App then contradicts it. Fix. `[c]` in the types and rules, conclusions
`ε_1 + ε_2 + c`, and `[ε]` only in E-Abs and E-Box where it is the body's
cost, said once in the caption.

I5. E-New binds a constant. `typing-orders.tex:11` picks
`(y, ῑ, C) ∈ {(ρ, ρ, C)}`, so the existential `∃^⊥ ῑ` binds `ρ`, which
fig:worlds declares a constant base (`b ::= ρ | ι`, "constant bases ρ and
point variables ι"). Rocq binds `pvar 0` (`e_new`, `TEx LBot 1 C …`). The
appendix writes `(p, ρ̄, C)`. Fix. `(ι, ι, C)` with ι fresh, or say in the
caption that ρ is the name the existential binds, and align the body's `y`
with the appendix's `p`.

I6. `rankable`. def:creation's `rankable_Γ(ῑ, C)` includes
well-foundedness of the tree order. The appendix (map r-new) writes
`new_ok_N ⟺ acyc_new ∧ (N ∈ ℕ ⇒ wf(≺^ρ_C) ∧ rankable_Γ(ρ, C))` with the
well-foundedness outside `rankable`. Body and appendix also split
`acyc_new` differently (body `acyc_ῑ(C) ∧ conserv_Γ(ῑ, C)`, appendix one
name). def:oracles follows the body. Fix. Align the map's r-new with the
body, or the body with the map.

I7. Empty constraint. Body E-New writes `∅` for the field case, the
appendix `⊤`.

I8. conv:implicit says "Contexts combined in one rule are disjoint". Rocq
`lenv_split` gives an unlimited entry to both sides (`lsplit_unl`,
`static/Contexts.v:66`), and def:algo (`6-algorithmic.tex:22`) says the
algorithmic split gives box entries to both. With E-Contract the two
presentations derive the same judgments, but the stated convention
contradicts def:algo and the Rocq rule. Fix. "… disjoint, except that both
sides of a split may hold an entry of box type."

I9. Context combination. Term contexts use the comma (`Δ_1, Δ_2`,
`Σ, Θ_B`), interfaces use `∪` (`Σ_1 ∪ Σ_C`) in the same figure. The map
does the same. Low priority.

I10. `figures/process-typing.tex:30` `\Description` says "Inference rules
P-Term and P-Connect" for three rules.

I11. `figures/typing-boxsub.tex:30` heads the second block with the boxed
judgment `T ≤ T'`, but E-Sub, E-Weak and E-Contract under it conclude
typing judgments.

I12. `figures/types.tex` lets a box carry `⊸^u` with
`u ∈ Point ∪ {⊥, ⊤}`. Rocq `TBox … (ub : option point)`
(`types/Types.v:37`) has no ⊤, and the map says "a point or ⊥". One clause
in the caption.

## Harmless simplification not covered by a convention

H1. E-Weak and E-Contract (`typing-boxsub.tex:32-38`) appear as rules of
the system. Rocq `typed` has no such constructors; they are the lemmas
`e_weak` (`static/Weakening.v:554`) and `e_contract`
(`static/Weakening.v:563`). The map's caption says "admissible", the
paper's does not. Fix. "E-Weak and E-Contract are admissible" in the
caption.

H2. `W ⊑ W'` in fig:worlds compares orders; Rocq `swext`
(`types/Worlds.v:144`) compares facts. A recorded map deviation, and no rule
of section 3 reads it. Nothing to do unless section 4 relies on the fact
form.

H3. The body never says that no point lies below ⊥. fig:types gives only
`⊥ ≺ u ≺ ⊤`. That one fact is what makes `x ≺ F` and `x ≺ T` fail when a
held value has ⊥ in `ap` (Rocq `hbot`, `RAll`, `below_ty`,
`static/Contexts.v:159-192`). One clause in def:side.

H4. E-Sub drops `contr T ⇒ contr T'` (`e_sub`), E-Box and E-Force drop
`sinsts s̄` (`static/Contexts.v:611`). Both are covered by conv:implicit
(every type and instance contractive) except the clause
`N = ∞ → sty_df s = s` of `sinsts`, an artefact of the shared judgment.
Fine as is.

## Checked and found correct

- Every premise of E-Unit, E-Var, E-Chan, E-Abs, E-App, E-Pair, E-LetU,
  E-LetP, E-Inj, E-Case, E-Send, E-Recv, E-Close, E-Select, E-Branch,
  E-Link, E-Spawn, E-New (both constructors), E-Box, E-Force, E-Pack,
  E-Open, E-Sub against the constructors of `typed`, including the futures
  `F ◁ Δ_2`, `F ◁ T_1`, `F ◁ (T ⊸ U)`, `△u`, the aging points, the result
  points `x⁺`, `x·κ`, the payload instantiation at `x·0 … x·(m−1)` for both
  ends, and the costs. Side conditions `u ≺ F`, `x ≺ T[x·ῑ]`, `l ≼ Δ`,
  `l ≼ T[x̄]`, `Γ, C ⊢ l ≼ T` match `ub_below_u`, `ub_below_s`, `below_ty`,
  `lbx_below_h`, `ex_wf` case by case under the ⊥/⊤ reading of the map.
- Sub-Sess, Sub-Prod, Sub-Sum, Sub-Arr, Sub-Box, Sub-Ex against `tsub`,
  including `lb_lower` and the opened context of Sub-Ex.
- def:creation. `acyc` is `tree_acyclic`, `conserv` is `conserv` (the rule
  checks `cons_open`, a recorded deviation), and the four clauses of
  `rankable` are the four clauses of `gen_new_rel` plus
  `well_founded (new_step C)` (`static/Contexts.v:288-299, 461`).
- P-Term, P-Connect against `p_term`, `p_connect` (`tfree`, `pfree`,
  `pairs^N`, `tk(o) ≤ N`, `tsum_ok` at each cut, `wok N (W_1 ⊔ W_2)`,
  empty hypotheses and empty future for the thread). P-Connect^n against
  `pcomps` and `p_connect_n` (`static/ConnectN.v`).
- def:runs and def:df against `istep`, `ev_tau`, `ev_parts`, `run_step`,
  `maximal`, `wfair`, `tenabled`, `pend` (`is_sess` includes `ALink`),
  `terminated`, `deadlock_free`, `lock_free`. The paper's "run" plus
  "maximal" equals Rocq `maximal`.
- fig:worlds against `sworld`, `swstep`, `sw_lt`, `sacyc`, `swjoin`,
  `sworld_wf`. fig:types against `ty`, `sty`, `heads`, `hbot`,
  `payload_at`. fig:syntax against `expr`, `prim`, `is_val`, `ELet`.
- ex:milner-typed, fig:points-example and fig:world-example against
  `ms_base`, `ms_L`, `msk` and the end numbering in
  `theories/examples/MilnerSched.v`. All nine facts, their shifts, the
  twelve points and the three groups A_1, A_2, A_0 agree. Panel (b) agrees
  with `payload_at` and E-Send's `T' ≤ T[x·0]`.
- Section 6. def:algo matches `syn`/`chk` and `tpart`/`lpart`, the oracle
  table matches the seven oracle classes, thm:algo-sound is `algo_sound`,
  thm:algo-complete is `algo_complete_at` with `tenv_contr ∧ lenv_contr`,
  thm:algo-dec is `alg_sound`, `alg_complete`, `syn_dec`, `chk_dec`
  (uniqueness is `syn_det`, `chk_det`, which the `\rocq` list could add).
- Appendix parts for sections 2, 3 and 6 are generated from the map and
  agree with the Rocq up to the recorded deviations. The differences to the
  body are I1, I5, I6, I7 above and de Bruijn indices versus names.

## Resolution

Branch `fix-s236`, 2026-11-28. Every finding was checked against the Rocq
before the fix. All findings hold. None was rejected.

- W1. conv:lf says that in the deadlock-free instance every shaded
  annotation is ∞ and every shaded premise holds (`lgt` is `True` at
  `N = None`).
- W2. fig:worlds drops `sel`, `bra` and `payload(x, n)`, which nothing in
  the body used, and states `κ_1 = 0`, `κ_2 = 1` (`bfield false = 0`,
  `bfield true = 1`, `e_select` gives branch 1 at `false`). The caption of
  fig:typing-rest repeats the two values. The map's syn-moves, t-consts and
  r-act write `κ_1`, `κ_2`, `S_i` and `⊕(S_1, S_2)`, and the note
  `sx.kappai` records the booleans as a deviation.
- W3. def:judgment and the map's t-judgment say "an upper bound on the
  number of session actions and forces".
- M1. conv:lf defines `T − ε` and `Δ − ε` as partial (`tage`, `lage`,
  `thage`). Closures and ends that are not idle need credit at least ε,
  entries `o : S^{a,m}` need `a ≤ m`, idle ends truncate at 0, and a rule
  that writes the lowering asks that it is defined.
- M2, I8. conv:implicit covers contexts, interfaces and channel sets, with
  the one exception that both sides of a split may hold the same box entry
  (`lsplit_unl`). The ∥ clause of def:proc-judgment states the disjointness
  of the restricted channels (`p_connect`). The map's ∪/⊎ convention reads
  the same.
- M3. The caption of fig:typing-boxsub says that subtyping has `∗ ≤ ∗`. The
  map's t-subs shows Sub-Unit (`sub_unit`).
- M4. def:oracles names E-Force, E-Pack and Sub-Ex (`o_hold`).
- U1. def:side defines `C(ῑ)`. E-Pack and the map's r-ex write
  `Γ, C(ῑ) ⊢ l ≼ T`.
- U2. conv:lf defines session subtyping. It is written `S ≲ S'` (macro
  `\ssub`) in Sub-Sess, def:oracles, and the map's t-subs, alg-oracles,
  ty-equiv and notes `sty.ssub`, `tp.sub-sess`. World extension keeps ⊑,
  which sections 4 and 5 use far more often.
- U3. def:side defines `unl T` on types (`unlimited`).
- U4. `\payload` prints `T[x·ῑ]`, the caption of fig:types names
  `ῑ = ι_0 … ι_{n−1}`, and fig:worlds defines `Point`. The map writes
  `T[x·ῑ]` in place of `T[x·i]`.
- I1. The map writes costs with `+` (`fadd` is addition with ∞ absorbing).
  Note `tj.seq` changed with it.
- I2. def:side and the caption of the map's t-subs read `≤` under the Γ and
  W of the rule.
- I3. The term metavariables `\vr`, `\vrB` print `w` and `w'`.
- I4. E-App, E-Force, Sub-Arr and Sub-Box write the latent cost `[c]`, the
  conclusions add `c`. E-Abs and E-Box keep `[ε]`, the cost of the body, as
  their captions say. The map's r-fun, r-boxes, t-subs, alg-elim
  (Syn-App) and alg-struct (Syn-Force) follow.
- I5, I7. E-New picks `(ι, ι, C)` with ι a point variable (`pvar 0`). The
  map's r-new, alg-leaves (Syn-New) and the creation notes use `y`, `ι` and
  the empty constraint `∅`.
- I6. The map's r-new now has the body's premises `acyc_ῑ(C)`,
  `conserv_Γ(ῑ, C)` and `N ∈ ℕ ⇒ rankable_Γ(ῑ, C)`, with `wf` inside
  `rankable`. A deviation records `acyc_new` and `new_ok`. def:oracles and
  alg-oracles use `ῑ`.
- I9. Not changed. Contexts use the comma and interfaces use ∪ throughout,
  in the body and in the map, so each sort has one notation.
- I10. The `\Description` of fig:process-typing names the three rules.
- I11. fig:typing-boxsub heads E-Sub, E-Weak and E-Contract with the typing
  judgment and the Sub-* rules with `T ≤ T'`.
- I12. The caption of fig:types says that the upper point of a box is a
  point or ⊥.
- H1. The caption of fig:typing-boxsub says that E-Weak and E-Contract are
  admissible (`e_weak`, `e_contract`), as the map's t-subs does.
- H2, H4. Nothing to do, as the review says.
- H3. def:side says that no point lies below ⊥.

Left for the agent that owns the relation (off limits here):
`figures/value-rel.tex` (V-Sess) and the map blocks v-rel, e-obl, fu-obls
and fv still write session subtyping as ⊑. The notes of the relation
(O-Select, O-Branch, V-Sum, the labels) keep the booleans, which the note
`sty.choice` explains. `5-lock-freedom.tex` def:lf-ann defines `Δ − ε`
without the idle truncation and `a ≤ m`. The `\payload` macro change also
shows `T[x·ῑ]` in term-rel and proc-obl. The map still writes constant bases
`a` where the paper writes ρ.
