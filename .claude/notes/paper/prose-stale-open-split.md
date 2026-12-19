# Prose made stale by open-split, 2026-12-19

Branch open-split replaces E-Open by two rules and drops its conservativity premise. E-Open-Ex opens $\Delta(w) = \exists\bar\iota.\ T$ to $T$ under fresh $\bar\iota$ and adds no fact. E-Open-And opens $\Delta(w) = \Phi \wedge_{l} T$ to $T$ and adds $\Phi$ to $\Gamma$. Both keep $\neg\,\mathsf{unlimited}\,T$. The joint case $\exists\bar\iota.\ (\Phi \wedge_{l} T)$ is gone. It is derivable in two steps (`e_open_ex`, static/PointSubstTyped.v). $\mathsf{conserv}$ is now a premise of E-New only. The figures, paper/gen, the map, the talk and the oracle table of paper/6-algorithmic.tex are updated. The prose is not.

The main consequence for the paper: the self-computed flag of sec:flag is statically typable (`sbv_df_typed`), and so is the flag pair (`fp_df_typed`). Neither witnesses a gap between the relation and the type system any more.

## Formal blocks that are false now

- paper/4-relation.tex:207-211, prop:flag-rejected "The flag is untypable \rocq{sbv_rejected}". False. `sbv_rejected` is gone, and `rocqrefs.py check` reports it. True now: `sbv_df_typed` derives $\varnothing \vdash_{W_a \sqcup W_b} (\{c, d\}, \{\mathit{thread}, \mathit{other}\}) : \ast$. The flag $\mathsf{not}\,(\mathsf{inj}_2\,\ast)$ has type $\ast \oplus (\{y \prec \overline{x}\} \wedge_{\top} \ast)$ (`flagv_typed`), and the arm that never runs opens its binder by E-Open-And and gets $y \prec \overline{x}$ from $\Gamma$.
- paper/4-relation.tex:202-205, lem:two-closes. Still true as stated (`cl2_needs`). Its proof no longer needs conservativity of the openings, because the term has no variable.

## Paragraphs and PAR lines

- paper/4-relation.tex:201 (PAR). "static rejection, E-Case types both arms in one world, the arm that never runs asks y < xbar". The arm still asks $y \prec \overline{x}$, but E-Open-And supplies it from the binder type.
- paper/4-relation.tex:212 (PAR). "the cycle xbar < y < xbar in the joined world, no world and no bound". False now.
- paper/4-relation.tex:214 (PAR). "the thread in E without a typing derivation". The thread now has a typing derivation. The semantic proof still works and does not read the dead arm.
- paper/4-relation.tex:225 (PAR). "consistent because the arm that never runs adds no fact". Still true of the semantic proof.
- paper/4-relation.tex:227 (PAR). "limit, a whole-process proof where per-thread proofs fail" (ex-flagpair). The flag pair is statically typable now (`fp_df_typed`), so the fundamental theorem puts each thread in $\mathcal{E}$ at the payload types $\ast \oplus (\{y \prec \overline{x}\} \wedge_{\top} \ast)$ and $\ast \oplus (\{\overline{y} \prec x\} \wedge_{\top} \ast)$. Per-thread proofs fail only at the payload $\ast \oplus \ast$ (`fp_unrealizable`).
- paper/4-relation.tex:4, 144, 153, 175, 192 (PAR) and paper/1-intro.tex:17, 25, paper/8-related-work.tex:64, paper/9-conclusion.tex:4 (PAR). They use the flag as the showcase of a program outside the type system. It is inside now.
- paper/3-typing.tex:138 (PAR). "existentials abstract the points of a fresh base, E-Open conservative". True now: E-Open-Ex and E-Open-And, neither conservative. E-New is conservative.
- paper/3-typing.tex:124 and 130 (def:creation). Still true. $\conserv$ is now read by E-New only, which the definition already says.
- paper/6-algorithmic.tex:5 (PAR). "annotations record the choices of ... E-Open". True now: E-Open-Ex and E-Open-And, marks $\mathsf{open}^{\exists}$ and $\mathsf{open}^{\wedge}$, one per rule.

## Figure captions and tables edited here

- paper/figures/typing-boxsub.tex: E-Open replaced by E-Open-Ex (label rule:E-Open-Ex) and E-Open-And (label rule:E-Open-And). The line of the three openings $T_0 \rightsquigarrow (\bar\iota, \Phi, T)$ is gone.
- paper/figures/typing-orders.tex: comment and caption name E-Open-Ex and E-Open-And.
- paper/6-algorithmic.tex:39 (def:oracles): the row "conservativity, for E-Open" is gone, with the oracle `ConsOracle`. The row for E-New keeps $\conserv$.

## New material without prose

- The flag and the flag pair as statically typed programs, and what makes them typable: a dead branch whose binder type is a conjunction that no world of the process satisfies. A binder that is never read cannot carry the conjunction, because its type has to be unlimited, so the binder-free flag (sb_thread) stays untypable.
- Constraint inference (alg-infer): an opening of a conjunction emits no fact and checks the facts of its scope as a post-check.
