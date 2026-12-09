# Letters applied (2026-12-09)

Branch `letters-apply` from `fuel` 98350a6d. The proposal is `letters:.claude/notes/paper/letters-2026-12-08.md`. Numbers below follow the proposal's table. The brief calls W → R change 7, C → Φ change 6 and the calligraphic relations change 23. In the proposal these are changes 19, 16 and 18.

Each map edit is a raw replacement in `docs/explorer/map.json` by a script that asserts its count. Scripts work per string value of the JSON and skip code listings, `source` and `names` arrays, backtick spans, `\sym{…}` ids and `[[…]]` links. Map counts are replacements in map.json. Paper counts are replacements in hand-written files, never on `% PAR:` lines or comment lines. `paper/gen` follows from the map. After each commit `docs/explorer/check.sh` reports 0 errors and 0 warnings, `make -C paper` builds with no undefined reference and `make -C paper check` passes.

## Done

| # | Change | Commit | Map | Paper | Notes |
|---|---|---|---|---|---|
| 1 | step label β → `\mathsf{beta}` | 5e3862f0 | 76 | 10 | `κ_β` and `κ(β)` became `κ_{\mathrm{beta}}`, matching `κ_{\mathrm{force}}`. `κ(\mathsf{beta})` made check.sh warn `rename-undeclared` |
| 2 | cost table κ → χ | 856efe62 | 237 | 19 | κ stays for field labels, including `κ_i`, `κ_b`, `κ_1`, `κ_2` |
| 3 | upper point u → h | ad045746 | 199 | 43 | u stays for the bound in `S_x^{a,m,u}`, for term variables in examples, for the Rocq argument in `$h = u$ for RAbove u`, and for generic points in pt.dual, new.rank, th.hinst, ty.heads, ex-milner |
| 4 | future bound v in `▵v` → h | ad045746 | 65 | 9 | where an upper point and the future bound meet (ty-heads, t-side, side.ub, ty.up, fig:side line 25) the bound is h' |
| 5 | surface term u → t | a74bb2fc | 5 | 12 | in 6-algorithmic the elaboration, before t, is now t' |
| 6 | `\valB` u → v' | a74bb2fc | 0 | 1 macro | in proc-conds `send o \valB ⋈ recv o' \valB'` became `send o v ⋈ recv o' v'` |
| 7 | payload value w → v | 9729379f | 47 | 0 | |
| 8 | run events l → ev | ef6de839 | 30 | 0 | |
| 9 | solo pick k → p | ef6de839 | 15 | 0 | |
| 10 | world kind k → q | ef6de839 | 11 | 0 | |
| 11 | natural numbers k, m → n, n' | 54e9b3df | 33 | 3 | session-variable counts take n' and point-variable counts n. The bound in the p-typing caption is n' beside P-Connect^n. The constant k stays in alg-struct and alg.prem. Conventions now read `k` a constant and `n, n'` natural numbers |
| 12 | counter f(o) → `\mathsf{ct}(o)` | 10fa95a4 | 8 | 7 | |
| 13 | limit family → `\sup_{g \in I} \beta_g` | 10fa95a4 | 5 | 0 | the sr-ord caption names g and I, which check.sh asked for |
| 14 | f' → e'' | cdad712b | 15 | 0 | |
| 15 | channel set K → D | cdad712b | 44 | 27, plus 3 R | the R ⊆ K of p-next and proc-conds became D' ⊆ D, the p-next part of change 20 |
| 16 | constraint C → Φ | 34f8e0b6 | 340 | 71 | the paper writes `\cPhi`, and `\cstr` prints Φ. C stays in the process and theorem entities. `Σ_C` stays. `≺^{ῑ}_C` and `ϱ_C` became `≺^{ῑ}_Φ` and `ϱ_Φ` |
| 18 | relations → 𝒱, ℰ, 𝒫, 𝒢 | 3a32fe5c | 235 | 3 macros, 7 | a conventions entry names the four relations, so check.sh has no var-before-intro. The E entry drops its sentence on the term relation. The 4-relation prose "V, E and P" is now math |

## Not done, out of time

| # | Change | State |
|---|---|---|
| 17 | cost c → ε | open, 114 map and 36 paper places by the proposal. Note that χ now holds the table, so `c = χ(ℓ)` will read `ε = χ(ℓ)` |
| 19 | W → R in the relation | open. The largest change. It needs the split between the semantic blocks and the typing rules plus "R models W" in the fundamental theorems |
| 20 | other R | only the p-next part is done (with 15). se.acc, new.wf and `\styB` remain |
| 21 | `!P` and `P x β` | open |
| 22 | ζ̄ → ᾱ' | open |
| 23 | example point variables ι, κ, ζ → ι₁, ι₂, ι₃ | open (tj.Gamma, ctx.hyps, side.hold, E-Box.open, V-Box.inst, tj.Delta, E-Abs.body, tp.sub-exbody and others) |
| 24 | γ → δ for value substitutions | open |
| 25 | σ → θ for point substitutions | open |
| 26 | π → y | open |
| 27 | i → b for choice sides | open |
| 28 | base nonterminal b | open |
| 29 | payload ῑ → ξ̄ | open, `\payload` in notation.tex is the one paper macro |
| 30 | B → T | open |
| 31 | small clashes | only X → I of a limit is done (with 13) |
| 32 | keep s̄ | nothing to do |

The comment in `.claude/notes/paper/tools/map2tex.py` near line 169 still says that a beta step keeps its letter.

## PAR lines with an old letter

These lines keep the letters as they were. The author rewrites them.

- 3-typing.tex:16, upper point u
- 3-typing.tex:73, `u < F`
- 3-typing.tex:79, the future of u
- 3-typing.tex:83, `u, u < F`
- 4-relation.tex:43, F above u
- 3-typing.tex:107 and 6-algorithmic.tex:5, constraint `C_m`
- 4-relation.tex:149 and 4-relation.tex:214, "a thread in E" for the term relation. 214 also says "three beta steps"
- 4-relation.tex:317 and 4-relation.tex:329, `kappa_L` for the cost table, and E for the term relation
- 4-relation.tex:318, 4-relation.tex:319 and 4-relation.tex:324, E for the term relation
- 4-relation.tex:330, P for the process relation, and "one map K"
- 4-relation.tex:108, P as the figure name of the process relation
