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

## Done in the second run

| # | Change | Commit | Map | Paper | Notes |
|---|---|---|---|---|---|
| 17 | cost c → ε | 5ea0e771, 69cb8a7a | 196 | 50 | the cost of an arrow or a box and the latent cost of a closure are ε. A step cost `χ(ℓ)` is the natural number n in e-rel, sr-reading, sr-ord, ord.add and rel.atcost, because e-rel already writes ε and ε' for the cost bound of the term. `ε = c` in t-judgment, tj.eff and E-Sub.cost became ε. 3-typing now says E-Abs and E-Box set the latent cost of the closure to the cost ε of the body. The leftover `κ = χ_DF` and `κ = χ_L` of 4-relation.tex:93 read `χ = χ_DF` and `χ = χ_L` |
| 19 | W → R in the relation | f83509b9 | 351 | 149 | V, E, P, readiness, the obligations, the step conditions, groundings and the relation-side order facts read R and R'. Typing, the world blocks w-world to w-ext and their generic notes (w.ext, w.rlt, w.acyc, w.join and the rest) keep W. The term judgment ⊨ reads R, as `sem_typed` takes a relation world. The process judgments ⊨_W and ⊩_W keep W and quantify over R ⊒ W. The theorems state W ⊑ R ∧ cons R (∧ strict R), the map's form of `wmodels R W`, so no new symbol R ⊨ W. A conventions entry reads "W, R". The paper writes `\ordW[R]` for the order of the relation |
| 20 | other R | 890f8c4a | 18 | 1 macro | Acc and wf take the relation ≺. The functional choice note cl.fc also had a relation R and now has φ. `\styB` is gone |
| 21 | `!P`, `P x β` | 5b24a1da | 17 | 0 | duality keeps the payload `ῑ. T`, which change 29 then turned into `ξ̄. T`. The existential property reads a family φ |
| 22 | ζ̄ → ᾱ' | c945bfac | 10 | 2 | alg-intro now introduces α' |
| 23 | example point variables → ι₁, ι₂, ι₃ | 42be77bf | 15 | 0 | as in the listings of ex-cs and ex-between. tp.sub-exbody binds ι, and the κ of V-Arrow.ub, rd.below-future, t-contexts and ctx.fl-h is ι₂ |
| 24 | γ → δ for groundings | 3d3fc5af | 18 | 5 | rel.atcost writes β = γ + n |
| 25 | σ → θ for point substitutions | a9b2cff5 | 21 | 0 | |
| 26 | π → y | 55c279ae | 37 | 10 | proc.same and syn-procs keep π for the bijection |
| 27 | i → b for choice sides | eecb3669 | 173 | 38 | the components of a pair (V-Prod, tp.sub-agg) also take b. Committed after 28, so b was free |
| 28 | base nonterminal b | 42406908 | 2 | 1 line | the point grammar reads `x ::= ρ \| ι \| …`. A conventions entry names b the side of a choice, which check.sh needs |
| 29 | payload ῑ → ξ̄ | 8027fe7b, 8bbb6cac | 102 | 11, 1 macro | ty-session introduces ξ. pt.var keeps ι for boxes and existentials and names the payload binders ξ̄ |
| 30 | box type B → T | 7d296f49 | 11 | 5 | a conventions entry names the subscript of `Θ_B`, because check.sh flagged B in p-typing and th-compose once r-boxes no longer wrote B |
| 31 | small clashes | 6c200884 | 43 | 7, 1 macro | readiness writes X ≺_R Y. The shared bases are A₀ instead of the proposed A', because w.ext already writes A' for the bases of W'. sr.head writes `Θ(o) ≐ S'_x`. The mode is ⇔. P-Connect.wf has ρ'. th.Erel-bind has γ. `\tyC` is gone |
| 32 | keep s̄ | none | 0 | 0 | |
| | map2tex comment | 628cf91d | | | the comment near line 169 names the label `\mathsf{beta}` |

Each commit was checked: check.sh 0 errors and 0 warnings, paper/gen regenerated, `make -C paper` with no undefined reference, `make -C paper check` passes. Head 628cf91d.

## Left as they are

- The listings of ex-many and ex-between name a point δ, and the meaning of ex-many follows its listing. δ is now also the grounding of change 24. The listings are code, so I left them.
- rd still writes `Θ|_A` for a set of ends. The proposal moved only the point sets of `≺_R`.
- ord.exprop says "a choice of n at each index n", which reads oddly. It predates these changes.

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

Changes 17 to 31 add no PAR line. The PAR lines that mention worlds use the word, never the letter W, and "the credit of b" in 4-relation.tex:257 names an end.
