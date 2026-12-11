# Prose made stale by split-quant, 2026-12-11

Branch split-quant splits the bundled $(\forall_{l}\bar\iota\,\bar\alpha.\ \Phi.\ T)^{a}$ of split-forall into three types. $\forall\bar\iota.\ T$ quantifies over points, $\forall\bar\alpha.\ T$ over session types, and the constraint type $(\Phi \Rightarrow_{l} T)^{a}$ carries the constraint, the lower bound and the fuel. A recursive box has the type $\forall\bar\iota.\ (\Phi \Rightarrow_{\top} \forall\bar\alpha.\ \Box^{h}[\varepsilon]\,U)^{\infty}$. E-Inst and E-Gen are each three rules (Pt, Sess, Imp), Sub-Forall is Sub-Forall-Pt, Sub-Forall-Sess and Sub-Imp, Lower-Forall is Lower-Imp and Lower-Forall-Sess, and V-Forall is V-Forall-Pt, V-Forall-Sess and V-Imp. The ascription $(e : T)$ and its rule E-Asc are new. The figures and paper/gen are updated. The prose is not.

Every entry of prose-stale-split-forall.md still applies, with the names changed as below.

## Paragraphs

- paper/3-typing.tex:13. The paragraph under fig:types explains nothing of the quantifiers. The figure now has $\forall\bar\iota$, $\forall\bar\alpha$ and $\Phi \Rightarrow_{l} T$.
- paper/3-typing.tex:17 (PAR). Planned paragraph on boxes that quantify over points and session variables. The box now sits under three separate types.
- paper/3-typing.tex:22 (PAR). Contractivity at session instances. The rule that compares bodies under session variables is Sub-Forall-Sess.
- paper/3-typing.tex:26. Fuel sits on ends, closures and constraint types. Lowering passes through both quantifiers (Lower-Forall-Sess and the equation for $\forall\bar\iota$ in fig:typing-core) and lowers a constraint type by Lower-Imp.
- paper/3-typing.tex:34. "each instance $\bar x$, $\bar s$". The instances now belong to two separate rules.
- paper/3-typing.tex:65. "$\unl\,\ty$ holds when $\ty$ is a box type". Unlimited types are now box types under any nesting of $\forall\bar\iota$, $\forall\bar\alpha$ and constraint types at $l = \top$.
- paper/3-typing.tex:72 (PAR). Hypotheses come from E-Box, E-Gen-Imp and E-Open. E-Gen-Pt adds fresh points and no fact.
- paper/3-typing.tex:136, 144 (PAR). A recursive call instantiates the self variable by E-Inst-Pt, E-Inst-Imp and E-Inst-Sess and then forces it by E-Force.
- paper/3-typing.tex:169. $\tfree$ now holds for constraint types at $l = \top$ and for quantifiers over $\tfree$ types.
- paper/4-relation.tex:30. A value of a constraint type owns the ends of its value, as a closure does. A quantifier owns the ends of its body.
- paper/4-relation.tex:44 (PAR). V-Forall is now V-Forall-Pt (each point instance, same world), V-Forall-Sess (each session instance) and V-Imp (each extension where $\Phi$ holds, the lower bound, the floor and $\Theta_c \geq \Theta - a$, and a value). Only V-Imp asks a value.
- paper/4-relation.tex:289 (PAR). The instance of a loop is now three rules E-Inst.
- paper/6-algorithmic.tex:5 (PAR). The annotations are $t[\bar x]$, $t[\bar s]$, $t[\Phi]$ and $\mathsf{gen}_{\iota}\,t$, $\mathsf{gen}_{\alpha}\,t$, $\mathsf{gen}_{\Phi}\,t$. The ascription $(t : T)$ erases to the term ascription $(|t| : T)$ of E-Asc.
- paper/6-algorithmic.tex:24, 27 (PAR). Unlimited entries go to both premises, see 3-typing.tex:65.
- paper/6-algorithmic.tex:28 (PAR). Checked forms are Chk-Gen-Pt, Chk-Gen-Sess and Chk-Gen-Imp. Only Chk-Gen-Sess checks at fresh session variables.
- paper/6-algorithmic.tex:38. Table row "an instance, for E-Force, E-Pack and Sub-Ex". Now E-Inst-Imp asks $\cGamma \vdash \cPhi$, E-Pack and Sub-Ex ask $\cPhi[\bar x]$.
- paper/8-related-work.tex:44 (PAR). Polymorphism over points and over session types are separate types, and a constraint is a type of its own.

## Figure captions and headings (left for the author)

- paper/figures/typing-boxsub.tex:5. Heading "Boxes and existentials" holds the six rules E-Inst and E-Gen.
- paper/figures/typing-boxsub.tex, caption. Does not mention generalization, instantiation or the ascription E-Asc.
- paper/figures/types.tex. The table of lock-free annotations has no row for the fuel $a$ of $\Phi \Rightarrow_{l} T$.
- paper/figures/typing-orders.tex:24. Caption names E-Force, E-Open and E-Pack in fig:typing-boxsub. The rules E-Inst and E-Gen are there too.

## New material without prose

- Rules E-Inst-Pt, E-Inst-Sess, E-Inst-Imp, E-Gen-Pt, E-Gen-Sess, E-Gen-Imp, Sub-Forall-Pt, Sub-Forall-Sess, Sub-Imp, E-Asc (fig:typing-boxsub), Lower-Imp, Lower-Forall-Sess (fig:typing-core), V-Forall-Pt, V-Forall-Sess, V-Imp (fig:value-rel).
- The equation for $\mathsf{ap}(\forall\bar\iota.\ T)$ in fig:types, which keeps the heads that do not mention $\bar\iota$ and adds $\bot$ for the others.
