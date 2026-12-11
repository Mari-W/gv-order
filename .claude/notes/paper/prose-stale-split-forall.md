# Prose made stale by split-forall, 2026-12-11

Branch split-forall moves the binders off the box. A box is now $\Box^{h}[\varepsilon]\,U$ without binders, and $(\forall_{l}\bar\iota\,\bar\alpha.\ \Phi.\ T)^{a}$ is a type of its own, with a lower bound $l$ and a fuel $a$. E-Inst instantiates a $\forall$ and changes no term. E-Gen generalizes a $\lambda$ or a box. E-Force runs a box without binders and asks $h \prec F$. A recursive box has the type $(\forall_{\top}\bar\iota\,\bar\alpha.\ \Phi.\ \Box^{h}[\varepsilon]\,U)^{\infty}$. The figures and the generated material are updated. The paragraphs below still describe the old box.

## Paragraphs

- paper/3-typing.tex:13. The paragraph under fig:types explains $h$ of a box and nothing of $\forall$. The figure now has $\forall_{l}$ with a lower bound and a fuel.
- paper/3-typing.tex:17 (PAR). Planned paragraph on boxes that quantify over points and session variables. Quantification now sits on $\forall$, around the box or around a closure.
- paper/3-typing.tex:22 (PAR). Contractivity at session instances names Sub-Box. The rule that compares bodies under session variables is now Sub-Forall.
- paper/3-typing.tex:26. The list of shaded annotations names the fuel of ends and closures. A $\forall$ now has fuel too, and $\ty - \varepsilon$ lowers it (Lower-Forall in fig:typing-core). "E-Abs and E-Box set the latent cost" still holds.
- paper/3-typing.tex:33. "may hold the same entry of box type". Unlimited types are now box types and $\forall_{\top}$ of a box type.
- paper/3-typing.tex:65. "$\unl\,\ty$ holds when $\ty$ is a box type". Now also a $\forall$ at $l = \top$ over a box type.
- paper/3-typing.tex:72 (PAR). Hypotheses "from boxes and existentials". The hypothesis $\Phi(\bar\iota)$ now comes from E-Box, E-Gen and E-Open.
- paper/3-typing.tex:136, 137, 139, 144 (PAR). Boxes and recursion are listed with E-Box and E-Force. A recursive call now instantiates the self variable by E-Inst and forces the instance by E-Force.
- paper/3-typing.tex:169. "$\tfree\,\ty$ holds when $\ty$ is built from $\tyunit$, box types, products and sums". Now also $\forall$ types at $l = \top$.
- paper/4-relation.tex:30. "A closure or a box owns exactly the ends in its body". A box owns no end (V-Box asks $\Theta = \varnothing$). A value of a $\forall$ owns the ends of its value, as a closure does.
- paper/4-relation.tex:44 (PAR). "V-Box, every instance of the constraint at every extension". V-Box no longer has instances. V-Forall quantifies over extensions, instances and, in the lock-free instance, environments $\Theta_c \geq \Theta - a$, and asks a value.
- paper/4-relation.tex:289 (PAR). Loops charged one force, figure E-Force. Still true. The instance is now E-Inst.
- paper/6-algorithmic.tex:5 (PAR). Annotations "record the choices of E-New, E-Force, E-Sub, E-Pack and E-Open". The force annotation is now an instantiation $t[\bar x, \bar s]$ for E-Inst, and $\mathsf{gen}\,t$ marks E-Gen.
- paper/6-algorithmic.tex:24. "gives the entries of box type to both". Unlimited entries go to both, box types and $\forall_{\top}$ of box types.
- paper/6-algorithmic.tex:27 (PAR). "boxes to both". Same as line 24.
- paper/6-algorithmic.tex:28 (PAR). Checked forms list $\lambda$, inj, case, box. Generalization $\mathsf{gen}\,t$ is checked too, once at fresh session variables (Chk-Gen).
- paper/6-algorithmic.tex:38. Table row "an instance, for E-Force, E-Pack and Sub-Ex". Now E-Inst, E-Pack and Sub-Ex.
- paper/8-related-work.tex:44 (PAR). Padovani and Novara, "polymorphic recursion as boxes". Polymorphism is now a $\forall$ on its own, and a closure that holds an end may be polymorphic (example ex-poly-closure). A box alone has no binders.

## Figure captions and headings (left for the author)

- paper/figures/typing-orders.tex:24. Caption ends "E-Force, E-Open and E-Pack are in fig:typing-boxsub". E-Inst and E-Gen are there now too.
- paper/figures/typing-boxsub.tex:5. Heading "Boxes and existentials" now holds E-Inst and E-Gen.
- paper/figures/typing-boxsub.tex:99. Caption "Typing rules for boxes, existentials, subtyping and structure" does not mention generalization and instantiation.
- paper/figures/types.tex. The table of lock-free annotations has rows for ends and arrows. The fuel $a$ of a $\forall$ has no row.

## New material without prose

- Rules E-Inst, E-Gen (fig:typing-boxsub), Sub-Forall (fig:typing-boxsub), Lower-Forall (fig:typing-core), V-Forall (fig:value-rel).
- Example ex-poly-closure (gen/examples/ex-poly-closure.tex, map example of the same id), a closure that holds an end, generalized over the point of its argument and instantiated at a base created later. No paragraph introduces it.
