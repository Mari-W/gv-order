# Prose made stale by new-two, 2026-12-17

Branch new-two removes the binder И (`TFresh`, macro `\tyfresh`) and types `new` by two rules. E-New creates at a fresh base ι under Φ with $\acyc$, $\conserv$ and $\lf{\rankable}$ and concludes at $\exists_{\bot}\iota.\ \Phi.\ (S_{\iota} \otimes \overline{S}_{\overline{\iota}})$. E-New-At creates at any point $x$ with no premise on $x$ and concludes at $S_x \otimes \overline{S}_{\overline{x}}$. The creation at a field of the earlier development is the instance `e_new_fld`. E-At, E-Fresh, Sub-Fresh, Lower-Fresh, V-Fresh, E-Place, the placements $\rho$ and the premise $\plain$ are gone. The figures, paper/gen, the map and the talk are updated. The prose is not.

The entries of prose-stale-split-fresh.md describe prose that never followed split-fresh. That prose now matches the Rocq again, apart from the entries below. prose-stale-split-fresh.md is obsolete.

## Paragraphs

- paper/6-algorithmic.tex:24. "Syn-At and Syn-Fresh place the new point at the point $x$ of $\mathsf{at}[x]$ or under the constraint $\cPhi$ of $\mathsf{fresh}[\cPhi]$, by E-At and E-Fresh." True now: the annotated forms are $\mathsf{new}[\Phi, S]$ (Rocq `ANew C S m1 m2`, rule `a_new`, E-New) and $\mathsf{new}[x, S]$ (Rocq `ANewAt y S m1 m2`, rule `a_new_at`, E-New-At). Each synthesizes the type of its rule with the same premises. There is no placement node.
- paper/3-typing.tex:127 (def:creation). "A creation (\ruleref{E-New}) takes a fresh point variable $\iota$ as its base with facts $\cPhi$ or a field $\fld{x}{\kappa}$ with no new facts, where the existential over no base is its body." True now: two rules. E-New takes a fresh base with facts $\cPhi$. E-New-At takes any point $x$, a field being the usual case, and states no facts. The three conditions belong to E-New.
- paper/3-typing.tex:120 (PAR). "E-New, fresh base with a constraint or a field of a held point". True now: E-New at a fresh base with a constraint, E-New-At at any point, a field of a held point included.
- paper/3-typing.tex:108, 135, 137, 148 (PAR). The field creations named "E-New" are E-New-At. 148 ("one creation, two typings") is E-New against E-New-At.
- paper/4-relation.tex:88 (def:term-rel). "In O-New the point $y$ is the position of $\ch{}^{+}$, a fresh base or a field." True now: a fresh base (E-New) or any point (E-New-At).

## Figure captions and tables edited here

- paper/figures/typing-orders.tex: rules E-New and E-New-At with labels rule:E-New and rule:E-New-At, caption "Creation and recursion". The labels rule:E-At and rule:E-Fresh are gone.
- paper/figures/lf-failures.tex:29: \ruleref{E-New} asks $\rankable$.
- paper/6-algorithmic.tex:40 (oracles table): "creation at a fresh base, for E-New".
- paper/figures/types.tex, typing-core.tex, typing-rest.tex, typing-boxsub.tex, value-rel.tex, term-rel.tex and paper/notation.tex are back to their form before split-fresh. No $\plain$, no $\tyfresh$, no Sub-Fresh, Lower-Fresh, V-Fresh or E-Place.

## New material without prose

- E-New-At at any point. The prose speaks only of fields.
