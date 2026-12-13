# Prose made stale by split-box, 2026-12-13

Branch split-box splits E-Box. E-Box types a box $!e$ whose body does not name the box, under ${\vartriangle}h$, at $\Box^{h}[\varepsilon]\,U$. E-Rec types $!(f = e)$ at a type $T$ of the box from a derivation of $!e$ with $f : T$ in the context. Polymorphic recursion is E-Rec at $\forall\bar\iota.\ (\Phi \Rightarrow \Box U)$ over E-Gen-Pt, E-Gen-Imp and E-Box. The bundled box type $\forall\bar\iota.\ (\Phi \Rightarrow_{\top} \forall\bar\alpha.\ \Box^{h}[\varepsilon]\,U)^{\infty}$ is no longer a rule. The algorithmic system has Chk-Box at $\Box^{h}[\varepsilon]\,U$ and the new Syn-Rec with the annotation $\mathsf{rec}_{T}\,t$. Figure typing-orders.tex and paper/gen are updated. paper/notation.tex has the new macro `\tboxn` for $!e$. The prose is not updated.

Every entry of prose-stale-split-quant.md that names the box type still applies, with the changes below.

## Paragraphs

- paper/3-typing.tex:13. The paragraph under fig:types reads the recursive box type as one type. A box type is now $\Box^{h}[\varepsilon]\,U$, and the quantifiers come from E-Rec over the generalizations.
- paper/3-typing.tex:26. "E-Abs and E-Box set the latent cost of the closure to the cost of the body." Still true of E-Box. E-Rec keeps the cost of its premise.
- paper/3-typing.tex:65. "$\unl\,\ty$ holds when $\ty$ is a box type". The type of the self of E-Rec is unlimited, a box under quantifiers and constraint types at $l = \top$.
- paper/3-typing.tex:136 (PAR). Boxes and recursion. Recursion is now its own rule, E-Rec, and the self has the type E-Rec states.
- paper/3-typing.tex:137 (PAR). Creation inside a box. The box body opens no constraint any more. E-Gen-Imp under E-Rec opens it.
- paper/3-typing.tex:139 and 144 (PAR). The fork-join worker and the two loops. Their typing is E-Rec over E-Gen-Pt, E-Gen-Imp, E-Gen-Sess and E-Box. A recursive call instantiates $f$ and forces it.
- paper/4-relation.tex:30. "A closure or a box owns exactly the ends in its body." Unchanged. The self of E-Rec owns no end.
- paper/4-relation.tex:44 (PAR). V-Box is unchanged. The fundamental theorem of E-Rec reads the self of the premise below the current level (a marked variable of the grounding) and unrolls the box once (`later_rec`, `msemL_rec`, `Vm_box_eq`). The paragraph that explains why the box relation reads its body below the index should name E-Rec as the place where the self enters.
- paper/6-algorithmic.tex:28 (PAR). "one check of a box body at fresh session variables". Chk-Box checks the body once at $U$. Only Chk-Gen-Sess checks at fresh session variables. Syn-Rec is new and needs a sentence on the annotation $\mathsf{rec}_{T}$ and its side condition that the body does not name its own binder.
- paper/10-appendix.tex. The appendix blocks come from the map and are regenerated. Prose that refers to E-Box with a self variable is stale.
