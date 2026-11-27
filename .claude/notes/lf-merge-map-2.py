"""Map edit of 2026-11-27, branch lf-as-p, after lf-merge-map.py.

The shaded counter parts made the rows of e-obl too wide for the appendix
figure. In the lock-free mode each rule gets a row of its own, and the
long premises of O-New and O-Send break before their counter part.
"""
import json, sys

PATH = sys.argv[1] if len(sys.argv) > 1 else 'docs/explorer/map.json'
m = json.load(open(PATH))
blocks = {}
def walk(x):
    if isinstance(x, dict):
        if 'id' in x and 'title' in x:
            blocks[x['id']] = x
        for v in x.values():
            walk(v)
    elif isinstance(x, list):
        for v in x:
            walk(v)
walk(m['sections'])

o = blocks['e-obl']
s = o['formula']
SEP = '\\\\[2ex]'
for nxt in ('{\\sym{O-Spawn.split}', '{\\sym{O-Link.distinct}', '{\\sym{sr.head}{\\Theta(o) \\doteq (\\sym{sty.with}'):
    old = ' \\qquad \\dfrac{\\begin{array}{c}' + nxt[1:]
    assert s.count(old) == 1, nxt
    s = s.replace(old, ' ' + SEP + ' \\dfrac{\\begin{array}{c}' + nxt[1:])
BR = '\\inmodeplain{lf}{\\\\}'
old = "\\overline{S}_{\\overline{\\pi}}]}\\inmode{lf}{,\\ \\sym{F-New.cnew}"
assert s.count(old) == 1
s = s.replace(old, "\\overline{S}_{\\overline{\\pi}}]}" + BR + "\\inmode{lf}{,\\ \\sym{F-New.cnew}")
old = "\\sym{O-Send.shift}{\\Theta_r[o \\mapsto \\sym{ty.sess}{S_{x}^{+}}]}\\inmode{lf}{,\\ \\sym{fu.tick}"
assert s.count(old) == 1
s = s.replace(old, "\\sym{O-Send.shift}{\\Theta_r[o \\mapsto \\sym{ty.sess}{S_{x}^{+}}]}" + BR + "\\inmode{lf}{,\\ \\sym{fu.tick}")
old = "\\inmode{lf}{\\sym{F-Recv.forall}{\\forall \\gamma, \\Phi_{in}.\\ \\gamma < \\beta,\\ \\Phi_{in} \\mathbin{\\#} \\Phi,\\ w \\in \\sym{sr.FV}{ZV^{N}_{\\gamma}\\llbracket \\Phi_{in} \\vdash \\hat T \\rrbracket}} \\ \\Longrightarrow\\ "
assert s.count(old) == 1
s = s.replace(old, old[:-len(" \\ \\Longrightarrow\\ ")] + "}" + BR + "\\inmode{lf}{\\Longrightarrow\\ ")
o['formula'] = s
open(PATH, 'w').write(json.dumps(m, ensure_ascii=False, indent=1) + '\n')
print('ok')
