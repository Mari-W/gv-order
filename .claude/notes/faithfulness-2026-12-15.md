# Faithfulness audit, 2026-12-15

Branch faithful-2026-12-15 from lf-presentation b587e873. The Rocq in theories/ at that commit is the reference. Checked against it are the map, the paper figures, notation.tex, the supplement, the talk and the design notes of split-box, split-ex, split-fresh and lf-presentation. The four design notes agree with the Rocq on every rule checked.

## Fixed

- κ_DF is `CTable 1 1 1 1 1 1 1` since d01d151a (relation/CostTable.v). The map still had (1,1,1,1,0,0,1). Fixed in ct-costs (formula and DF variant), the symbols ct.table, ct.give-take, ct.DF, ct.link, ct.give, ct.sync, O-Send.payload ("excludes β", `mo_send` through `mat_cost_V n (c_give κ)`) and Q-Tau (a message costs two levels, `ev_cost`). paper/figures/term-rel.tex:59 χ_DF row. paper/gen regenerated.
- E-Spawn latent cost. `e_spawn` (static/Typing.v) has the latent cost c' independent of the cost c0 of e. paper/figures/typing-rest.tex:56 and the map block r-threads now write [ε'].
- paper/figures/proc-conds.tex:70, forget_D read `\ech(o) ∈ K` with K unbound. Now D (relation/Relation.v `hforget`).
- talk/main.tex, the `plain` premises of split-fresh were missing on every slide. Added on E-Pair, E-App, E-Abs, E-Inj, E-Pack, E-Conj in the deadlock-free frames (336, 342, 468, 493, 526, 530) and the lock-free frames (1374, 1380, 1502, 1533, 1571, 1575), with the definition of plain on "Typing: new" (320), `plain` in types/Types.v.
- talk/main.tex:281–283 and 1324–1326, the ap table lacked ⇒, ∀ᾱ, ∀ῑ, ∃ῑ and Иι. Copied from paper/figures/types.tex (types/Types.v `heads`, `hbot`).
- talk/main.tex:594 and 1644 Sub-Fresh added (static/Contexts.v `sub_fresh`), talk/main.tex:1683 Lower-Fresh added (`age_fresh`). Both are in the paper figures. Revert if the talk should not show them.
- talk/main.tex:148 `ok(…)` to `consistent(…)`, as on the P-Connect frame (`p_connect`, `wok_overlap`).
- Stale source comments. talk/main.tex:748 and 870 (κ_DF costs), talk/figures/reply-code.tex:3 (E-New then E-At). .claude/notes/talk/conventions-2026-12-10.md:65 (κ_DF).

## Deferred to the author

### Map (docs/explorer/map.json)

1. Fixed on faithful-fixes, the caption says each step costs one level. map.json:2328 (ct-costs, why). "In χ_DF a send costs nothing, so the payload is passed on at the level of the continuation" is false since κ_DF is all ones (CostTable.v `κ_DF`, Relation.v `mo_send`). Prose.
2. Fixed on faithful-fixes, the reason is the ordinary step index. map.json:12585 (symbol ct.DF, why). "A link and the give actions cost nothing …" is false for the same reason. Needs a new reason for the uniform table. Prose.
3. Fixed on faithful-fixes by an `omitted` deviation on rel.placesem (`new_sem`, `wranked_strict`). map.json:2481 (e-rel, rel.placesem). The conjunct ranked R ⇒ rankable_R(ι, Φ) shows only in the LF view. relation/Readiness.v `new_sem W C := acyc_new_sem W C ∧ (wranked W → gen_new_sem W C)` has it in both modes. Vacuous at strict worlds (`wranked_strict`, types/Worlds.v), but no deviation records the omission. Show it in DF or record a deviation.
4. Fixed on faithful-fixes, the caption now says E-Rec types a box at a contractive T. map.json:679 (ty-grammar, caption). "A recursive box has the type ∀ῑ. Φ ⇒_⊤ ∀ᾱ. □^h U" is stale after split-box. `e_rec` binds the self at any contractive T, the quoted shape is only `tbox` of the derived `e_box_tbox` (static/PointSubstTyped.v). Prose.
5. Fixed on faithful-fixes, the caption says E-At asks nothing of x. map.json:1977 (r-new, caption). "E-At places ι at a point x that exists, a point of the context or a field y·κ of one". `e_at` takes any point p with no premise. Decide whether the presentation restricts E-At to points in scope.
6. Fixed on faithful-fixes, the caption states a plan, not a result. map.json:3844 (alg-oracles, caption). "For finite constraints the first five oracles reduce to finite searches over the facts" is not proved. Only a comment in algorithmic/Oracles.v says so. For `new_ok` in LF mode (`well_founded (new_step C) ∧ ∃ Sr, gen_new_rel W Γ C Sr`) a finite search is not evident. Weaken or mark as unmechanized.
7. Fixed on faithful-fixes, the LF view shows S ≲ S′ alone (\inmodeplain{df} ≈ / \inmode{lf} ≲), deviation reworded. Same fix in typing-boxsub.tex and the talk. map.json:2054 (t-subs, LF Sub-Sess). Shows S ≈ S' and S ≲ S'. `sub_sess` (static/Contexts.v) asks only `ssub s s'`. No lemma ssub → seqv found in types/SessSub.v. Drop ≈ or state the implication.
8. Fixed on faithful-fixes, with the paper item 2. map.json t-subs (gen/defs.tex:529), Sub-Forall-Sess. Same omission as paper item 2 below.
9. For information. th-terms (about map.json:3540) states the DF fundamental theorem with extra hypotheses `world_wf W` and `cons R`. `fundamental` (static/Fundamental.v) assumes only `wmodels R W` and `wstrict R`. The map is weaker than the Rocq, not an overclaim.

### Paper figures

1. Fixed on faithful-fixes, unfold(S) ∈ \lfalt{{Close, Skip}}{{Close}} in typing-core, term-rel, proc-obl and the lock-free talk frames for O-Close and Q-Close. The map was already faithful. E-Close, O-Close, Q-Close drop the DF Skip case. paper/figures/typing-core.tex:32 (`\unfold(S) = \Close`), term-rel.tex:80 (O-Close), proc-obl.tex:68 (Q-Close). types/Types.v `close_ok μ S := unfoldS S = SEnd ∨ (μ = None ∧ idle S)`, premise of `e_close`, `mo_close`, `mq_close`, `a_close`. The DF reading of the figures is stricter than the Rocq, the map shows "Close or Skip" in DF. Needs a notation, e.g. unfold(S) ∈ {Close, Skip} with a shaded lf premise S ≄ Skip.
2. Fixed on faithful-fixes, the premise has the disjunct T = □^h[ε] U ∧ T′ = □^h[ε′] U′ ∧ U ≡ U′, in the paper, the map (formula, symbol tp.sub-allsame) and both talk frames. paper/figures/typing-boxsub.tex:130, Sub-Forall-Sess premise ᾱ ≠ · ⇒ T ≡ T'. `allsub_ok k T T' := k = 0 ∨ T = T' ∨ (teq ∧ tcontr ∧ tcontr) ∨ boxsame T T'` (static/Contexts.v). `boxsame` allows two boxes with the same h and different latent costs, which ≡ forbids. Needs a disjunct and a notation.
3. `plain` has no definition in a figure or in the body. Used at typing-core.tex:14, typing-rest.tex:27, 34, 51, typing-boxsub.tex:50, 55, term-rel.tex:24. Иι.T in fig:types has no gloss either. Probably overlaps prose-stale-split-fresh.md.
4. `!e` (`\tboxn`) of E-Box and E-Rec (typing-orders.tex:28, 32) is not in fig:syntax (syntax.tex:13–14 lists only !(f = e)). One Rocq term `EBox e`.
5. The ascription (e : T) of E-Asc (typing-boxsub.tex:79) is not in fig:syntax. static/Conservativity.v `EAsc`, `e_asc`.
6. value-rel.tex:58, `\mathsf{Val}` in V-Imp is defined only in the appendix (gen). Relation.v `MVbody`, `is_val`.
7. ρ means point constants in fig:worlds (worlds.tex:73, 96) and placements ρ ::= x | fresh Φ in fig:term-rel (term-rel.tex:30–40, types/Types.v `place`). Naming decision.
8. Contractivity (`tcontr`, `scontr`) is omitted from every rule in paper and talk (e_rec, e_box, e_new, e_abs, e_inj, e_gens). split-box calls "T contractive" the only side condition of E-Rec. If intended, record it as a convention.
9. paper/4-relation.tex:88 (prose) still speaks of "a step of cost 0" in the generic reading. True only for χ_L now.

### Talk (talk/main.tex)

1. 365 and 1399 E-Rec, and E-Box, E-New, E-Abs, E-Inj, E-Gen-Sess, contractivity missing. Same as paper item 8.
2. 739 and 1835, `W ⊨ x` has an empty right-hand side. `place_sem (PAt _) = True` (Readiness.v). Presentation choice.
3. 1055 (postponement frame), "Δ − ε defined when ε ≤ a" leaves out idle ends (`age_idle`, `thage` with `∨ idle`) and closures (`age_arr`, `age_imp`). Intro simplification, the lowering frame is complete.
4. 141–171 "Example: connecting client and server" comes before "Typing: processes" (422) and uses the process judgment, P-Connect, ⊔ and W|_B. Needs reordering or a definition.
5. 446 and 1480, `\base(x)` in W|_B is never defined.
6. 318 and 1358, "new x" and "old x" in acyc and conserv are explained only in a source comment.
7. 856, 1053, 1225, 1974, `\mathsf{subj}` is never defined.
8. 920, 922, 928 and the LF counterparts, `\ech` is never defined.
9. 782 onward (O-*, Q-*, Lower-Skip, V-Arrow, live), `\doteq` is never defined.
10. 1052 (postponement frame, first LF frame), the bound u appears in S_x^{a,m,u} but is defined only on the link-refresh frame.
11. 1180, in `\rankable` the relation ≺^ι_Φ (`new_step`) is never defined and the partner relation 𝒮 is elided with "…".
12. 1187, H in "E-Fresh (main)" is never defined (examples/Descent.v `rcH_desc`).
13. 2005–2008 (obligations frame), `\ends(ℓ)`, `\fit`, `\hpt` never defined. `\hnext` and `\sendenv` already carry a TODO(author) at about 1993.
14. 2115, `\erasethr{Σ'}` and Σ^⊤ are explained only in the TEXT comment.
15. V-Conj, V-Arrow, V-Imp use ap(Θ) of an environment, only ap of a type is defined.
16. 1238, TEXT comment of "Lock freedom: the link server" says "which refills its fuel". Forbidden word, TEXT is the author's.
17. 1339, source comment says rankable is "not on a slide". The chain frame defines it partially.

### Rocq comments (fixed on faithful-fixes, comments only)

1. Fixed. theories/static/Typing.v:19–21, header says E-Box types a box at ∀ιs. C ⇒ ∀αs. □^u[c] U with its self at the same type. Stale after split-box.
2. Fixed, also the finite-search sentence is now a plan pointing to algorithmic-decisions-2026-12-15.md D1. theories/algorithmic/Oracles.v header, "[o_new] decides the creation premise of E-New ([new_ok])". new_ok is the premise of E-Fresh (`e_fresh`, `a_fresh`) now.

## Checked and clean

- Coined lingo. The map's writing check (docs/explorer/ext/gv-check.js) lists slot, soup, hop, tick, refill, holder and finds none. The paper figures have none. The talk has one, in a TEXT comment (talk item 16).
- "decidable" and "newly typable" appear on no slide and in no figure. The map's algorithmic claims say decidable relative to the oracles, except map item 6.
- Link-server numbers on the talk match examples/LFLinkServer.v. Milner and reply world figures match `ms_base` and `rf_L`.

## Builds

- paper/gen regenerated by map2tex.py from the edited map (only the κ_DF rows and E-Spawn changed). It ran with paper/rocqrefs.tex of the main checkout (gitignored), and the preamble problem noted in split-fresh did not appear.
- paper/main.pdf 31 pages, supplement.pdf 8 pages, talk/main.pdf 70 pages, no LaTeX errors. The talk keeps its two old overfull boxes.
- docs/explorer/check.sh 0 errors, 0 warnings, 7 info.
- No Rocq file changed, so no Rocq build was run.
