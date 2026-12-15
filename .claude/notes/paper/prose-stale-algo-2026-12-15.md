# Prose made stale in the algorithmic section, 2026-12-15

Branch algo-p5 (package P5 of .claude/notes/redesign/algo-review-2026-12-15.md) brings the map section `algorithmic`, Definition 6.1 and the oracles table of paper/6-algorithmic.tex up to main 7936c0de. The map grammar of annotated terms gains $\mathsf{rec}_{T}\,t$. The note `alg.recable` states the side condition of Syn-Rec exactly, $|t| = !(g = e)$ with $g \notin e$. The caption of `alg-annot` says that the mark of $\mathsf{open}^{o}$ is a choice only on $\exists\bar\iota.\ (\Phi \wedge_{l} T)$. The deviations of `alg-annot` and `alg-thms` call `elabs` and the empty instances `IInstP None`, `IInstS None`, `IPack … None` interim. A new block `alg-infer` states the constraint inference of Infer.v (`infer_sound`, `infer_complete`, `infer_det`, `letnew_principal`). It is in the supplement, not in the paper body. The `% PAR:` lines and the theorems are not touched.

## Paragraphs

- paper/6-algorithmic.tex:5 (PAR). "annotations record the choices of E-New, E-Force, E-Sub, E-Pack and E-Open ... the scheduler's first new carries C_m". True now. $\mathsf{new}[S\lf{, (m_1, u_1), (m_2, u_2)}]$ records E-New, $\mathsf{at}[x]\,t$ and $\mathsf{fresh}[\Phi]\,t$ record E-At and E-Fresh, $t[\bar x]$, $t[\bar s]$, $t[\Phi]$ record E-Inst-Pt, E-Inst-Sess, E-Inst-Imp, $\mathsf{gen}_{\iota}$, $\mathsf{gen}_{\alpha}$, $\mathsf{gen}_{\Phi}$ record E-Gen-Pt, E-Gen-Sess, E-Gen-Imp, $(t : T)$ records E-Sub, $\mathsf{pack}[\bar x]$, $\mathsf{conj}$, $\mathsf{open}^{o}$ record E-Pack, E-Conj, E-Open, and $\mathsf{rec}_{T}\,t$ records E-Rec. $\mathsf{force}\,t$ carries no instance. The constraint $C_m$ of the scheduler's first creation sits on $\mathsf{fresh}[C_m]$, not on $\mathsf{new}$.
- paper/6-algorithmic.tex:28 (PAR). "checked forms lambda, inj, case, box, one check of a box body at fresh session variables". True now. A generalization, a pack and a conjunction are checked as well, and the single check at fresh session variables is Chk-Gen-Sess, not Chk-Box. Chk-Box checks the body against the result of the box type.
- paper/6-algorithmic.tex:65 to 75 (thm:algo-surface). The statement is current. It does not say that the enumeration of elaborations is an interim procedure, exponential in the number of creations, and that surface synthesis may give more than one result. The map deviation of `alg-thms` says so. The author decides whether the theorem or a paragraph says it.
- paper/6-algorithmic.tex:77 (PAR). "not done, inference of credits, tickets and N as linear constraints, inference of the annotations of new and open". Partly done. Infer.v infers the constraint $\Phi$ of a let-bound $\mathsf{new}$ (`SLetNew`, elaborated to $\mathsf{fresh}[\Phi]\,\mathsf{new}[S]$ opened at once by $\mathsf{open}^{\wedge}$), sound, complete, deterministic and principal (`infer_sound`, `infer_complete`, `infer_det`, `letnew_principal`, map block `alg-infer`). The result type $U$ of the open is still annotated, and tickets, credits and costs are still enumerated or written.
- paper/1-intro.tex:27 (PAR). "algorithmic typing sound, complete over contractive contexts, decidable relative to oracles". Current. Constraint inference for a let-bound creation is a fourth result the contribution could name.
- paper/9-conclusion.tex:8 (PAR). "future work, inference of the lock-free annotations". Current. The first piece of inference by emitted constraints exists (Infer.v), for the constraint of a creation.

## Definition 6.1 (edited, for the author to check)

Def. 6.1 sits inside a definition environment, so it was edited. Old text, "$\tnew$ synthesizes the type of \ruleref{E-New} at the base or field, constraint\lf{, tickets and bounds} its annotation names. The rules only check a $\lambda$, an injection, a case and a box, and Chk-Box checks the body once at fresh session variables $\bar\alpha'$." and "$\ty$ in Chk-Box names the box type that the rule checks against." New text names the protocol for $\tnew$, Syn-At and Syn-Fresh for the placements, the seven checked forms, and Chk-Gen-Sess for the single check and for $\ty$. Please reword as you like.

## Map, left to the parallel branch

- `alg-struct` formula, Syn-Rec. The formula still writes `\sym{alg.recable}{|t| = !e}`. Under the map convention $!e$ is a box whose binder does not occur (E-Box), and the hover `alg.recable` now says so and shows $|t| = !(g = e),\ g \notin e$. If the formula itself should show the condition, replace `|t| = !e` by `|t| = !(g = e),\ g \notin e` inside that `\sym{alg.recable}{…}` after the merge. The same rule omits the premise $\mathsf{contr}\,T$ of `a_rec` (`tcontr T`), as the declarative E-Rec of the map does.
- `alg-struct` caption. "The mark $o$ of $\mathsf{open}^{o}$ fixes the case of the opening" is current. The choice on $\exists\bar\iota.\ (\Phi \wedge_{l} T)$ is in the `alg-annot` caption and the notes `alg.open`, `alg.aopen`.

## Fig. 11 split (2026-12-15)

fig:typing-boxsub is now two figures: part 1 (boxes, existentials, structure)
keeps the label, part 2 (subtyping) is fig:typing-boxsub-sub. Two prose
references in 3-typing.tex cite fig:typing-boxsub for subtyping and should
cite fig:typing-boxsub-sub: line 26 (session subtyping) and line 65
($\ty \leq \tyB$ is subtyping). Captions and the oracles table are updated.
