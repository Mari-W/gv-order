"""Paper edits of branch merged-lr: the figures and definitions read the one
relation of relation/Relation.v. Run once from the repository root."""
import os
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'paper'))


def rep(p, a, b, cnt=1):
    s = open(p).read()
    assert s.count(a) == cnt, (p, a[:70], s.count(a))
    open(p, 'w').write(s.replace(a, b))


rep('figures/value-rel.tex', """% PRESENTATION OF THE MERGE TARGET (branch merged-lr): one environment,
% one result type, joint quantifiers, one index. Not yet the Rocq.
""", """% One relation (relation/Relation.v, MVbody and MVarr), the shaded parts
% are the clauses of mode Some N. Rocq environments carry exact counters,
% the credits here are lower bounds, equivalent by Em_cle.
""")
rep('figures/term-rel.tex', """% obligations are in figures/proc-obl.tex. PRESENTATION OF THE MERGE TARGET
% (branch merged-lr): one environment, one result type, joint quantifiers,
% one index. Not yet the Rocq.
""", """% obligations are in figures/proc-obl.tex. One relation
% (relation/Relation.v, MEbody, mo_*, mat_cost_E, mat_cost_V), the shaded
% parts are the clauses of mode Some N, Theta - 1 is mtick after fspare.
""")
rep('figures/proc-obl.tex', r"""       \forall \ixs < \ix.\ \forall \valB, \cTheta_2. \\""",
    r"""       \forall \ixs < \ix,\ \cTheta_2. \\""")
rep('4-relation.tex', r"""\begin{definition}[The relations \rocq{Vrel} \rocq{Erel} \rocq{Prel}]""",
    r"""\begin{definition}[The relations \rocq{MRelA} \rocq{Vrel} \rocq{Erel} \rocq{Prel} \rocq{mnone_indep}]""")
rep('4-relation.tex', r"""and $\cTheta(o) \doteq \sty_x$ compares up to $\unfold$.
\end{definition}""", r"""and $\cTheta(o) \doteq \sty_x$ compares up to $\unfold$. V and E are one relation whose shaded part is absent in the deadlock-free instance, which reads only the session types and points of $\cTheta$. P reads V of the deadlock-free instance.
\end{definition}""")
rep('5-lock-freedom.tex', r"""\begin{definition}[Lock-free term relation \rocq{LRelA} \rocq{LE} \rocq{lf_unfold}]
\label{def:counters}
The lock-free term and value relations are $\tm \in E[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty\ !\ \varepsilon \rrbracket^{F}$ and $\val \in V[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket$ at a bound $N$, \cref{fig:value-rel,fig:term-rel} read with their shaded parts under the cost table $\kappa_L$. The components are those of \cref{def:rel-anatomy}, where each end of $\cTheta$ carries a credit $a$, a lower bound on its counter, and its tickets $m$, written $\sty_x^{a,m}$ as in a typing context. The counter parts read no point and no world.
\end{definition}""", r"""\begin{definition}[Lock-free term relation \rocq{Vm} \rocq{Em} \rocq{Em_iff} \rocq{Em_cle}]
\label{def:counters}
The lock-free term and value relations at a bound $N$ are $\tm \in E[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty\ !\ \varepsilon \rrbracket^{F}$ and $\val \in V[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket$, \cref{fig:value-rel,fig:term-rel,fig:term-obl} with their shaded parts under $\kappa_L$.
\begin{center}
\small
\begin{tabular}{@{}l@{\quad}l@{}}
  $\eo{} : \sty_x^{a,m}$ in $\cTheta$ & credit $a$, a lower bound on the counter of $\eo{}$, tickets $m$ \\
  $\varepsilon$ & cost bound, the actions and forces left before the term returns \\
  $\spare(\cTheta, \varepsilon)$ & each end with $\sty \not\doteq \Skip$ and the cost bound can spare one step \\
  $\cTheta - 1$, $\varepsilon - 1$ & lowering after a step of cost $1$, as in \cref{conv:lf} \\
  $N$ & bound on $a_1 + m_2$ and $a_2 + m_1$ at a link and on $m_1 + m_2$ at a creation
\end{tabular}
\end{center}
The shaded parts read no point and no world. $E$ is upward closed in the credits of $\cTheta$ and in $\varepsilon$.
\end{definition}""")
rep('5-lock-freedom.tex', r"""\begin{definition}[Lock-free process relation \rocq{SoupK}]""",
    r"""\begin{definition}[Lock-free process relation \rocq{SoupK} \rocq{soup_gen}]""")
rep('5-lock-freedom.tex', r"""a world $W' \sqsupseteq W$ and a map $K$ with $K(o) = (t, x, f, m)$, the owner, point, counter and tickets of each held end $o$, such that""",
    r"""a world $W' \sqsupseteq W$, a map $A$ of the held ends to their session types and a map $K$ with $K(o) = (t, x, f, m)$, the owner, point, counter and tickets of each held end $o$, such that""")
rep('5-lock-freedom.tex', r"""for some session type of each held end. Here $\cTheta_t$ has the ends $K$ gives $t$, at their points, with their counters as credits and their tickets, and""",
    r"""Here $\cTheta_t$ has the ends $K$ gives $t$, at their session types in $A$ and their points, with their counters as credits and their tickets, and""")
rep('5-lock-freedom.tex', r"""\begin{theorem}[Lock-free fundamental theorems and adequacy \rocq{live_fundamental_ranked} \rocq{lf_fundamental} \rocq{lf_sems_adequacy}]""",
    r"""\begin{theorem}[Lock-free fundamental theorems and adequacy \rocq{typed_msem} \rocq{lf_thread} \rocq{lf_fundamental} \rocq{lf_sems_adequacy}]""")
rep('5-lock-freedom.tex', r"""  \item If $\varnothing ; \lenv \vdash^{F}_{W,N} \tm : \ty\ !\ \varepsilon$, then $|\lenv| \semt[\kappa_L]^{F}_{W'} \tm : |\ty|$ for each consistent $W' \sqsupseteq W$, where $|{\cdot}|$ erases the annotations and $\semt[\kappa_L]$ is the term judgment of \cref{def:sem-judgments} over $E[\kappa_L]$.""",
    r"""  \item If $\varnothing ; \lenv \vdash^{\varnothing}_{W,N} \tm : \ty\ !\ \varepsilon$ and $\lenv$ holds only ends, then $\tm \in E[\kappa_L]^{W'}_{\ix}\llbracket \lenv^{\top} \vdash \ty\ !\ \infty \rrbracket^{\varnothing}$ for each ranked $W'$ that models $W$ and each $\ix$, where $\lenv^{\top}$ puts the credit of each end at its tickets.""")
print('ok')
