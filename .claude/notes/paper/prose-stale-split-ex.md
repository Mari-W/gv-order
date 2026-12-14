# Prose made stale by split-ex, 2026-12-14

Branch split-ex splits the bundled existential $\exists_{l}\bar\iota.\ \Phi.\ T$ into two types. $\exists\bar\iota.\ T$ abstracts points and carries no annotation. Its active points are those of $\forall\bar\iota.\ T$. The conjunction $\Phi \wedge_{l} T$ carries the constraint and the lower bound, with active points $\{l\}$. The old type is the abbreviation $\exists_{l}\bar\iota.\ \Phi.\ T \triangleq \exists\bar\iota.\ (\Phi \wedge_{l} T)$, and E-New still concludes at it. E-Pack has the single premise $e : T[\bar x]$. The new rule E-Conj asks $\Gamma \vdash \Phi$ and $\Gamma \vdash l \preccurlyeq T$. E-Open reads its entry through the opening $T_0 \rightsquigarrow (\bar\iota, \Phi, T)$ with three cases. They open an existential alone, eliminate a conjunction alone, or open an existential right above a conjunction in one step. Sub-Ex compares bodies at fresh points, and the new Sub-Conj holds the constraint, lower bound and body premises of the old Sub-Ex. V-Ex is a value at some witness, and the new V-Conj asks the lower bound, $R \vdash \Phi$ and a value. The algorithmic system checks $\mathsf{pack}[\bar x]\,t$ (Chk-Pack, no type annotation any more) and $\mathsf{conj}\,t$ (Chk-Conj), and Syn-Open takes a mark $\mathsf{open}^{o}$ with $o \in \{\exists, \wedge\}$. The figures types.tex, typing-boxsub.tex, typing-core.tex, value-rel.tex, notation.tex (`\tyand`, `\opens`) and paper/gen are updated. The prose is not.

## Paragraphs

- paper/3-typing.tex:11 (def:types). The paragraph under fig:types does not explain $\exists\bar\iota.\ T$, $\Phi \wedge_{l} T$ or the abbreviation $\exists_{l}\bar\iota.\ \Phi.\ T$, which the figure now shows.
- paper/3-typing.tex:17 (PAR). "existentials". The planned paragraph should introduce two types, the bare existential and the conjunction, and the abbreviation that E-New uses.
- paper/3-typing.tex:26. "$\ty - \varepsilon$ lowers the fuel of each end and closure". Lowering passes through $\exists\bar\iota$ and through $\Phi \wedge_{l} T$ to the body (equations in fig:typing-core).
- paper/3-typing.tex:65 (def:contexts). "$\cPhi(\bar\iota)$ is the instance of $\cPhi$ at its bound point variables $\bar\iota$, added to $\cGamma$ as a hypothesis." E-Open adds $\cPhi(\bar\iota)$ in the joint case, $\cPhi$ alone when it eliminates a conjunction, and nothing when it opens an existential alone.
- paper/3-typing.tex:72 (PAR). "hypotheses from boxes and existentials". The hypothesis now comes from the conjunction that E-Open eliminates.
- paper/3-typing.tex:99. $\tnew : \tyexists_{\bot}\iota.\ \cPhi_m.\ \ldots$ is the abbreviation $\exists\iota.\ (\cPhi_m \wedge_{\bot} \ldots)$. Still correct once the abbreviation is introduced.
- paper/3-typing.tex:127 (def:creation). "the existential over no base is its body". Still correct for the abbreviation with no variable and $\varnothing$, which is $\varnothing \wedge_{\bot} T$ under no binder. The text may want to say so.
- paper/3-typing.tex:138 (PAR). "existentials abstract the points of a fresh base, E-Open conservative". The paragraph should say that E-Open opens an existential, eliminates a conjunction, or does both in one step, and why the joint step is needed. Conservativity is read in $\cGamma$ outside the binder, where the witnesses are fresh. In two steps the opened points are free and the elimination asks $\cGamma$ to derive every fact of $\cPhi$. A condition read relative to the bound variables is not stable under point substitution (`typed_pinst`). See .claude/notes/redesign/split-ex-2026-12-13.md.
- paper/3-typing.tex:148 (PAR). "figure/rule: E-New, E-Pack". The factory packs by E-Pack over E-Conj (`e_pack_ex`, `d_pack_ex`).
- paper/4-relation.tex:45 (PAR). "V-Ex, witness points in the world". V-Ex is now a value at some witness with no constraint and no lower bound. The constraint and the lower bound are read by V-Conj. `Vm_ex_open` / `Vrel_ex_open` read an opened entry at witnesses where the constraint holds.
- paper/6-algorithmic.tex:5 (PAR). "annotations record the choices of ... E-Pack and E-Open". The annotations are $\mathsf{pack}[\bar x]\,t$ without a type, $\mathsf{conj}\,t$ for E-Conj, and $\mathsf{open}^{o}$ whose mark selects the case of the opening.
- paper/6-algorithmic.tex:23 (def:algo). "The rules only check a $\lambda$, an injection, a case and a box". Pack and conjunction are checked too (Chk-Pack, Chk-Conj). Syn-Pack is gone.
- paper/6-algorithmic.tex:28 (PAR). "checked forms lambda, inj, case, box". Add pack and conj.
- paper/6-algorithmic.tex:38 (def:oracles). Table row "$\cGamma \vdash_W \cPhi[\bar x]$, an instance, for E-Force, E-Pack and Sub-Ex". E-Pack and Sub-Ex no longer ask a constraint. E-Inst-Imp, E-Conj and Sub-Conj ask $\cGamma \vdash \cPhi$.
- paper/6-algorithmic.tex:77 (PAR). "inference of the annotations of new and open". The inference (algorithmic/Infer.v) now also places $\mathsf{pack}$ and $\mathsf{conj}$ (`SPack`, `SConj`) and the mark of $\mathsf{open}$ (`SOpen b`).
- paper/10-appendix.tex. The appendix blocks come from the map and are regenerated. Prose that names Syn-Pack or $\mathsf{pack}[\bar x]\,t : T$ is stale.

## Figure captions and headings (left for the author)

- paper/figures/typing-boxsub.tex:5. Heading "Boxes and existentials" also holds E-Conj and the opening $T_0 \rightsquigarrow (\bar\iota, \Phi, T)$.
- paper/figures/typing-boxsub.tex:148-149. Description and caption "boxes, existentials, subtyping and structure" do not mention conjunctions.
- paper/figures/typing-orders.tex:28. Caption "E-Force, E-Open and E-Pack are in fig:typing-boxsub". E-Conj is there too.

## New material without prose

- Types $\exists\bar\iota.\ T$, $\Phi \wedge_{l} T$ and the abbreviation $\exists_{l}\bar\iota.\ \Phi.\ T$ (fig:types), with $\mathsf{ap}(\Phi \wedge_{l} T) = \{l\}$ and $\mathsf{ap}(\exists\bar\iota.\ T) = \mathsf{ap}(\forall\bar\iota.\ T)$.
- Rules E-Conj, Sub-Conj and the opening $T_0 \rightsquigarrow (\bar\iota, \Phi, T)$ with its three cases (fig:typing-boxsub), V-Conj (fig:value-rel), the lowering of $\exists\bar\iota.\ T$ and $\Phi \wedge_{l} T$ (fig:typing-core), Chk-Pack, Chk-Conj and Syn-Open with its mark (fig:alg-b, generated).
- The old rules are derived lemmas with their old statements: `e_pack_ex`, `d_pack_ex`, `e_open_ex`, `d_open_ex`, `sub_ex`, `tsub_open_pack`, `age_ex`, `Vm_ex_iff`, `Vrel_ex_iff`. A sentence that the earlier E-Pack at $\exists_{l}\bar\iota.\ \Phi.\ T$ is E-Pack over E-Conj would let the factory example keep its reading.

## Layout

- fig:typing-boxsub was already taller than the page before split-ex (Sub-Ex ran into the footer, caption below it). With split-ex it is the same height, Sub-Conj in the last row. Splitting the figure or moving the subtyping rules is the author's call.
