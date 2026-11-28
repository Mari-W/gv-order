"""One relation (branch one-rel): the counter component of E and V in the
paper. Exact replacements, each asserted to match once or more."""
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'


def edit(path, reps):
    p = f'{ROOT}/{path}'
    s = open(p, encoding='utf-8').read()
    for a, b in reps:
        assert a in s, (path, a)
        s = s.replace(a, b)
    open(p, 'w', encoding='utf-8').write(s)


edit('paper/notation.tex', [(
    r'''\DeclareRobustCommand{\Fuel}[4]{Z^{#1}_{#2}\llbracket #3 \vdash #4 \rrbracket}
\DeclareRobustCommand{\FuelV}[4]{ZV^{#1}_{#2}\llbracket #3 \vdash #4 \rrbracket}
''',
    r'''% The counter component of E and V at kappa_L (def:counters): a shaded
% bracket after the main one (\Ecomp), or the bracket alone (\Ecnt, \Vcnt).
\DeclareRobustCommand{\Ecomp}[3]{\lf{\llbracket #2 \vdash #3 \rrbracket^{#1}}}
\DeclareRobustCommand{\Ecnt}[4]{E_{#2}\llbracket #3 \vdash #4 \rrbracket^{#1}}
\DeclareRobustCommand{\Vcnt}[4]{V_{#2}\llbracket #3 \vdash #4 \rrbracket^{#1}}
''')])

edit('paper/figures/term-rel.tex', [
    (r'\lf{\,\cap\,\Fuel{N}{\ix}{\cPhi}{\sigma\ !\ d}}', r'\Ecomp{N}{\cPhi}{\sigma\ !\ d}'),
    (r'\lf{\,\land\,\tm \in \FuelV{N}{\ix}{\cPhi}{\sigma}}', r'\Ecomp{N}{\cPhi}{\sigma}'),
    (r'\FuelV{', r'\Vcnt{'),
    (r'\Fuel{', r'\Ecnt{'),
    (r'''% obligations are in the appendix. The shaded parts are the counter clauses
% of map blocks fu and fu-obls, merged per clause (fuel/Merged.v,
% lf_term_merge).''', r'''% obligations are in the appendix. The shaded parts are the counter
% component of E, map blocks fu and fu-obls, one fixed point with E
% (fuel/Merged.v, LRelA, lf_unfold).'''),
    (r'The shaded parts give the lock-free term relation of \cref{def:counters} at $\kappa = \kappa_L$.',
     r'The shaded parts give the counter component of the lock-free term relation of \cref{def:counters} at $\kappa = \kappa_L$, and a premise with only the shaded bracket reads that component.'),
])
