# Definition order audit of the paper body

Branch `def-order`, based on main 7efc31d2. Reading order: main.tex inputs 1-intro, 2-language, 3-typing, 4-relation, 5-lock-freedom, 6-algorithmic, 8-related-work, 9-conclusion, figures at their `\input`. Pages are those of the 27-page main.pdf. Most body prose is `% PAR:` slots, so the checked material is the definitions, conventions, figures, captions and listings.

Floats: every figure lands inside its section (`\FloatBarrier` and `flafter`). Figures that land after their subsection heading but inside the section: Fig. 18 (5.1, on p20 after 5.2 begins on p19), Fig. 20 (5.2, p21). No figure precedes its section heading.

## Forward uses fixed

| # | symbol | first use | definition | fix |
|---|--------|-----------|------------|-----|
| 1 | process P = (C, E), thread names, ev | Def 2.1, 2-language.tex:20, p1 | Fig 1, figures/syntax.tex:21, p2 (Fig 1 floats past the page break) | pointer `(\cref{fig:syntax})` after "Processes" |
| 2 | points x, fields x.k, shift x+, dual x-bar, facts, order | Fig 3, figures/points-example.tex:20-77, p4 | Fig 4, figures/worlds.tex:8-37, p5 | pointer `(\cref{fig:worlds})` in the Fig 3 caption at "point x" |
| 3 | lock-free shading, `\lfalt`, `\ranked` | Fig 4, figures/worlds.tex:31-37, p5 | conv:lf 3-typing.tex:20, p6, and def:ranked 5-lock-freedom.tex:87, p21 | the caption already pointed to def:ranked, now also `conv:lf` |
| 4 | held context (Delta), end type S_x^{a,m} | Conv 3.1, 3-typing.tex:22, p6 | Def 3.3 3-typing.tex:38 p6, Fig 7 figures/side.tex:7 p7, Fig 6 figures/types.tex p6 (below the convention) | pointers `(\cref{fig:types})` and `(\cref{def:judgment})` |
| 5 | type of `new`, existential at a constant base rho | Ex 3.5, 3-typing.tex:92, p8 | E-New, figures/typing-orders.tex:7, Fig 10 p10 | pointer `(\ruleref{E-New})` after the type of new |
| 6 | step costs kappa_DF, kappa_L | Fig 13 caption, figures/value-rel.tex:50, p14 | Fig 14, figures/term-rel.tex:30-36, p15 | pointer `(\cref{fig:term-rel})` |
| 7 | counters f(o), credit a, tickets m | Fig 18, figures/lf-failures.tex:15-26, p20 | Def 5.3, 5-lock-freedom.tex:37, p19 (source order: the figure input precedes it) | pointer `(\cref{def:lf-ann})` in the caption |
| 8 | `unlimited` | Fig 21 (Syn-Unit etc.), p23, generated from the map | the body wrote `unl` (Def 3.4, 3-typing.tex:61, p7) | `\unl` in notation.tex now prints `\mathsf{unlimited}`, the map's name, so one symbol is used throughout |
| 9 | `contr` | Fig 21 (Syn-New), p23 | Fig 6 caption, figures/types.tex:28, p6 (in words "contractive") | caption of Fig 21 names `contr` with pointer to fig:types |
| 10 | `sinsts`, `#` (fresh) | Fig 22 (Syn-Force, Chk-Box, Syn-Open), p24 | conv:implicit, 3-typing.tex:25, p6 ("well-formed instances", "fresh point variables") | caption of Fig 22 names both with pointer to conv:implicit |
| 11 | pair patterns `lam <a,b>.`, `lam _.`, `<e,x,y>`, `case z of inl w => .. | inr w => ..` | listings Ex 5.1, 5.2 (p19), Ex 4.7 (p17) | Fig 1 grammar has `lam x.e`, binary pairs, `case e (x.e1) (x.e2)`, `inj_i` | the three map examples ex-flag, rx-postpone, rx-delegate rewritten in the Fig 1 syntax (map.json code only, no change of meaning), gen/examples regenerated |

## Forward uses left

| symbol | first use | definition | why left, proposed fix |
|--------|-----------|------------|------------------------|
| points rho, rho.1 ... in comments | Ex 1.1, p1 (generated listing) | Fig 4, p5 | intended, the PAR slot says "used from section 2 on". A pointer needs a sentence in the author's prose |
| `chan o` (the channel of an end) | Fig 2 P-Act-Close and P-Act-Link, figures/reduction.tex:37-38, p3; Fig 16 Q-Send, Q-Recv | nowhere in the body (map note "Channel of an end") | add to the Fig 2 caption "chan o is the channel of o", next to the sentence on `chans(E)` |
| `irred t`, `irred P` | rule E and rule P, figures/term-rel.tex:12, figures/proc-obl.tex:15, p15 and p18 | nowhere in the body (Rocq `irred`, `pirred`) | one row in the legend of Def 4.2 (4-relation.tex:72): "irred t, irred P: t, P has no step" |
| `x+k` (k-fold shift) | Ex 3.7 listing comment, p10 | Fig 4 defines only x+ | one clause in the Fig 4 caption, "x+k is the k-fold shift" |
| `pi` as a point | O-New, figures/term-rel.tex:74, p16 | Fig 4 grammar has x, y, z only | rename to x or add "pi ranges over points" to the Fig 15 caption. The map carries the symbol |
| `[\bar s][\bar x]` instances | E-Box p10, E-Force p11 | never glossed (conv:implicit says "instances") | one clause in conv:implicit or the Fig 6 caption, "s-bar instantiates the session variables of a box and x-bar its point variables" |
| "W' that models W" | Thm 5.12, 5-lock-freedom.tex:169, p22 | none (Rocq `wmodels`) | define or replace by the extension order of Fig 4 |
| `W_a`, `W_b` | Fig 17, figures/composition-example.tex:15, p19 | Prop 4.10, 4-relation.tex:167, p17 | fine in PDF order, only the source order is reversed |
| f(o), credit, ticket, latent cost | Conv 3.1, p6, and the shaded parts of Figs 4-12 | Def 5.3, p19 | intended forward use, conv:lf carries `\cref{def:lf-ann}` |
| legend after the rules | Def 4.2, stable, link, O in RT-*, RP-* before the table | same definition, p13 | acceptable, one definition |

Overloaded symbols (no forward use): kappa is a field label index (Fig 4), the step cost (Fig 14) and a point variable in the Ex 3.7 listing. `\ix`, `\ixs` and `\ell` have one meaning each.

## Checks

`make -C paper`: 0 undefined references, 0 overfull boxes, 27 pages. `docs/explorer/check.sh`: 0 errors, 1 warning (bare-word, not from these edits). gen/appendix.tex regenerated with `\rocq` links after rocqrefs.tex was rebuilt, not committed here.
