"""One relation (branch one-rel), second pass: the value figure carries the
counter component of V, def:counters reads one E and one V, lem:lf-merge
leaves the body, def:lf-rel reads the one relation."""
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'


def edit(path, reps):
    p = f'{ROOT}/{path}'
    s = open(p, encoding='utf-8').read()
    for a, b in reps:
        assert s.count(a) == 1, (path, s.count(a), a)
        s = s.replace(a, b)
    open(p, 'w', encoding='utf-8').write(s)


edit('paper/figures/value-rel.tex', [
    (r'''% beta + kappa <= alpha is in the appendix (PLAN.md, simplifications).''',
     r'''% beta + kappa <= alpha is in the appendix (PLAN.md, simplifications).
% The shaded parts are the counter component of V, map block fv
% (fuel/Fuel.v, Vty, one fixed point with V by fuel/Merged.v, LRelA, LV).'''),
    (r'''\judghead{Values}{\val \in \Vrel{W}{\ix}{\cTheta}{\ty}}''',
     r'''\judghead{Values}{\val \in \Vrel{W}{\ix}{\cTheta}{\ty}\Ecomp{N}{\cPhi}{\sigma}}'''),
    (r'''\infer*[lab=V-Unit]{ }{\tunit \in \Vrel{W}{\ix}{\varnothing}{\tyunit}}''',
     r'''\infer*[lab=V-Unit]{ }{\tunit \in \Vrel{W}{\ix}{\varnothing}{\tyunit}\Ecomp{N}{\varnothing}{\tyunit}}'''),
    (r'''\infer*[lab=V-Sess]{\sty' \approx \sty}{\eo{} \in \Vrel{W}{\ix}{\{\eo{} \mapsto \sty'_x\}}{\sty_x}}''',
     r'''\infer*[lab=V-Sess]{\sty' \approx \sty \\ \lf{\hat{\sty} \sqsubseteq \sty,\ a \leq f}}{\eo{} \in \Vrel{W}{\ix}{\{\eo{} \mapsto \sty'_x\}}{\sty_x\lf{^{a,m}}}\Ecomp{N}{\{\eo{} \mapsto \hat{\sty}^{f,m}\}}{\sty_x^{a,m}}}'''),
    (r'''      {\val_1 \in \Vrel{W}{\ix}{\cTheta_1}{\ty_1} \\ \val_2 \in \Vrel{W}{\ix}{\cTheta_2}{\ty_2}}
      {\tpair{\val_1}{\val_2} \in \Vrel{W}{\ix}{\cTheta_1 \uplus \cTheta_2}{\ty_1 \tyotimes \ty_2}}''',
     r'''      {\val_1 \in \Vrel{W}{\ix}{\cTheta_1}{\ty_1}\Ecomp{N}{\cPhi_1}{\ty_1} \\ \val_2 \in \Vrel{W}{\ix}{\cTheta_2}{\ty_2}\Ecomp{N}{\cPhi_2}{\ty_2}}
      {\tpair{\val_1}{\val_2} \in \Vrel{W}{\ix}{\cTheta_1 \uplus \cTheta_2}{\ty_1 \tyotimes \ty_2}\Ecomp{N}{\cPhi_1 \uplus \cPhi_2}{\ty_1 \tyotimes \ty_2}}'''),
    (r'''      {\val \in \Vrel{W}{\ix}{\cTheta}{\ty_i}}
      {\tinj_i\,\val \in \Vrel{W}{\ix}{\cTheta}{\ty_1 \tyoplus \ty_2}}
    \label{rule:V-Sum}''',
     r'''      {\val \in \Vrel{W}{\ix}{\cTheta}{\ty_i}\Ecomp{N}{\cPhi}{\ty_i}}
      {\tinj_i\,\val \in \Vrel{W}{\ix}{\cTheta}{\ty_1 \tyoplus \ty_2}\Ecomp{N}{\cPhi}{\ty_1 \tyoplus \ty_2}}
    \label{rule:V-Sum}
    \and
    \infer*[lab=V-Thread]{ }{\lf{\val \in \Vcnt{N}{\ix}{\varnothing}{\mathsf{thread}}}}
    \label{rule:V-Thread}'''),
    (r'''       \Rightarrow\ \tm[\valB/\vrB{}] \in \Erel{W'}{\ixs}{\cTheta \cup \cTheta'}{\tyB}{F}}
      {\tlam{\vrB{}}{\tm} \in \Vrel{W}{\ix}{\cTheta}{\ty \arr{u}{l} \tyB}}''',
     r'''       \Rightarrow\ \tm[\valB/\vrB{}] \in \Erel{W'}{\ixs}{\cTheta \cup \cTheta'}{\tyB}{F} \\\\
       \lf{\fends(\tm) = \mathrm{dom}\,\cPhi,\ \forall o.\ \cPhi(o) = \sty^{f,m} \land \neg\mathsf{idle}\,\sty \Rightarrow a \leq f} \\\\
       \lf{\forall \ixs < \ix,\ \cPhi' \geq \cPhi - a,\ \cPhi_{u},\ \valB.\ \valB \in \Vcnt{N}{\ixs}{\cPhi_{u}}{\ty} \Rightarrow \tm[\valB/\vrB{}] \in \Ecnt{N}{\ixs}{\cPhi' \uplus \cPhi_{u}}{\tyB\ !\ c}}}
      {\tlam{\vrB{}}{\tm} \in \Vrel{W}{\ix}{\cTheta}{(\ty \arr{u}{l}\lf{[c]}\, \tyB)\lf{^{a}}}\Ecomp{N}{\cPhi}{(\ty \arr{u}{l}[c]\, \tyB)^{a}}}'''),
    (r'''       \Rightarrow\ \tm[\tbox{\tmB{}}{\tm}/\tmB{}] \in \Erel{W'}{\ixs}{\varnothing}{\tyB[\bar s][\bar x]}{F}}
      {\tbox{\tmB{}}{\tm} \in \Vrel{W}{\ix}{\varnothing}{\tyBox(\tyforall\bar\iota\,\bar \tvar{}.\,C.\ \tyunit \tymultimap^{u} \tyB)}}''',
     r'''       \Rightarrow\ \tm[\tbox{\tmB{}}{\tm}/\tmB{}] \in \Erel{W'}{\ixs}{\varnothing}{\tyB[\bar s][\bar x]}{F} \\\\
       \lf{\forall \ixs < \ix,\ \bar s \in \mathsf{sinsts}\,N.\ \tm[\tbox{\tmB{}}{\tm}/\tmB{}] \in \Ecnt{N}{\ixs}{\varnothing}{\tyB[\bar s]\ !\ c}}}
      {\tbox{\tmB{}}{\tm} \in \Vrel{W}{\ix}{\varnothing}{\tyBox(\tyforall\bar\iota\,\bar \tvar{}.\,C.\ \tyunit \tymultimap^{u}\lf{[c]}\, \tyB)}\Ecomp{N}{\varnothing}{\tyBox(\tyforall\bar\iota\,\bar \tvar{}.\,C.\ \tyunit \tymultimap^{u}[c]\, \tyB)}}'''),
    (r'''      {l \preccurlyeq_W \ap(\cTheta) \\ W \vdash C[\bar x] \\ \val \in \Vrel{W}{\ix}{\cTheta}{\ty[\bar x]}}
      {\val \in \Vrel{W}{\ix}{\cTheta}{\tyexists^{l}\bar\iota.\,C.\,\ty}}''',
     r'''      {l \preccurlyeq_W \ap(\cTheta) \\ W \vdash C[\bar x] \\ \val \in \Vrel{W}{\ix}{\cTheta}{\ty[\bar x]}\Ecomp{N}{\cPhi}{\ty}}
      {\val \in \Vrel{W}{\ix}{\cTheta}{\tyexists^{l}\bar\iota.\,C.\,\ty}\Ecomp{N}{\cPhi}{\tyexists^{l}\bar\iota.\,C.\,\ty}}'''),
    (r'''Each rule is one clause, and $W' \sqsupseteq W$ ranges over the larger worlds of \cref{fig:worlds}.}''',
     r'''Each rule is one clause, and $W' \sqsupseteq W$ ranges over the larger worlds of \cref{fig:worlds}. The shaded parts give the counter component of $V$ at $\kappa_L$ (\cref{def:counters}), which reads the annotations of the type and no point. A premise with only the shaded bracket reads that component, and $\cPhi' \geq \cPhi - a$ keeps the ends and tickets of $\cPhi$ with each counter at least its counter in $\cPhi$ minus $a$.}'''),
])

edit('paper/5-lock-freedom.tex', [
    (r'''\begin{definition}[Lock-free term relation \rocq{FuelE} \rocq{LFbody}]
\label{def:counters}
The lock-free term relation is $\tm \in E[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket^{F} \cap \Fuel{N}{\ix}{\cPhi}{\sigma\ !\ d}$, rule E of \cref{fig:term-rel} with its shaded parts under the cost table $\kappa_L$, with the components of \cref{def:rel-anatomy} and''',
     r'''\begin{definition}[Lock-free term relation \rocq{LRelA} \rocq{LE} \rocq{lf_unfold}]
\label{def:counters}
The lock-free term relation is $\tm \in E[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket^{F}\llbracket \cPhi \vdash \sigma\ !\ d \rrbracket^{N}$, rule E of \cref{fig:term-rel} with its shaded parts under the cost table $\kappa_L$, and the lock-free value relation is $\val \in V[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket\llbracket \cPhi \vdash \sigma \rrbracket^{N}$, \cref{fig:value-rel} with its shaded parts. Each has the components of \cref{def:rel-anatomy} and a second bracket with'''),
    (r'''The counter relation $Z^N$ alone consists of the shaded parts (\cref{app:fu,app:fu-obls,app:fv}). It reads no point and no world and has no readiness clause.
\end{definition}''',
     r'''$E$ and $V$ are one fixed point over both brackets. A membership with both brackets holds when both components hold, and $\Ecnt{N}{\ix}{\cPhi}{\sigma\ !\ d}$ and $\Vcnt{N}{\ix}{\cPhi}{\sigma}$, the second bracket alone, read the counter component (\cref{app:fu,app:fu-obls,app:fv}). The counter component reads no point and no world and has no readiness clause.
\end{definition}'''),
    (r'''% PAR: the merge, one figure for the pair, each clause of E with its counter clause, the renamings of a link | example: - | figure/rule: lem:lf-merge, fig:term-rel | map: fu-vs

\begin{lemma}[One figure for both relations \rocq{lf_term_merge}]
\label{lem:lf-merge}
$\tm \in E[\kappa_L]^{W}_{\ix}\llbracket \cTheta \vdash \ty \rrbracket^{F}$ and $\tm \in \Fuel{N}{\ix}{\cPhi}{\sigma\ !\ d}$ if and only if the premises of rule E of \cref{fig:term-rel} hold with their shaded parts, and the shaded parts hold of $g(\tm)$ at $g(\cPhi)$ for each map $g$ of ends that is injective on $\mathrm{dom}\,\cPhi$.
\end{lemma}
''',
     r'''% PAR: the merge, one figure for the pair, each clause of E with its counter clause, the renamings of a link | example: - | figure/rule: fig:term-rel | map: fu-vs
'''),
    (r'''  \tm \in E[\kappa_L]^{W'}_{\ix}\llbracket \cTheta_t \vdash \ty_t \rrbracket^{\varnothing} \cap \Fuel{N}{\ix}{\cPhi_t}{\mathsf{thread}\ !\ \infty}''',
     r'''  \tm \in E[\kappa_L]^{W'}_{\ix}\llbracket \cTheta_t \vdash \ty_t \rrbracket^{\varnothing}\llbracket \cPhi_t \vdash \mathsf{thread}\ !\ \infty \rrbracket^{N}'''),
])
