"""One relation (branch one-rel): the map reads one E and one V, each with a
counter component, in place of the counter relations Z and ZV.

Pass 1 replaces the shaded intersections of e-rel, then every Z / ZV
membership by the bracket of the counter component, then the prose name
"counter relation". Pass 2 (one-rel-map2.py) rewrites the blocks whose
captions and deviations state the design."""
import json
import re
import sys

PATH = sys.argv[1] if len(sys.argv) > 1 else 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))

SPECIFIC = [
    (r'\inmode{lf}{\cap \sym{sr.FE}{Z^{N}_{\beta}\llbracket \Phi \vdash \sigma\ !\ \sym{fu.frame}{d} \rrbracket}}',
     r'\inmode{lf}{\sym{sr.FE}{\llbracket \Phi \vdash \sigma\ !\ \sym{fu.frame}{d} \rrbracket^{N}}}'),
    (r'\inmode{lf}{\land e \in \sym{sr.FV}{ZV^{N}_{\beta}\llbracket \sym{fu.Phi}{\Phi} \vdash \sym{fu.rty}{\sigma} \rrbracket}}',
     r'\inmode{lf}{\sym{sr.FV}{\llbracket \sym{fu.Phi}{\Phi} \vdash \sym{fu.rty}{\sigma} \rrbracket^{N}}}'),
]

SUB = r'(\{[^{}]*\}|\\[A-Za-z]+)'
RULES = [
    # ZV^{N}_{x}[[A]] and ZV^N_x[[A]]
    (re.compile(r'ZV\^\{N\}_' + SUB + r'\\llbracket(.*?)\\rrbracket'), r'V_\1\\llbracket\2\\rrbracket^{N}'),
    (re.compile(r'ZV\^N_' + SUB + r'\\llbracket(.*?)\\rrbracket'), r'V_\1\\llbracket\2\\rrbracket^N'),
    (re.compile(r'ZV\\llbracket(.*?)\\rrbracket'), r'V\\llbracket\1\\rrbracket^{N}'),
    (re.compile(r'Z\^\{N\}_' + SUB + r'\\llbracket(.*?)\\rrbracket'), r'E_\1\\llbracket\2\\rrbracket^{N}'),
    (re.compile(r'Z\^N_' + SUB + r'\\llbracket(.*?)\\rrbracket'), r'E_\1\\llbracket\2\\rrbracket^N'),
    (re.compile(r'Z\^\{4\}_' + SUB + r'\\llbracket(.*?)\\rrbracket'), r'E_\1\\llbracket\2\\rrbracket^{4}'),
]

PROSE = [
    ('The counter relation', 'The counter component of $E$'),
    ('the counter relation', 'the counter component of $E$'),
    ('in $ZV$', 'in the counter component of $V$'),
]


def fix(s):
    for a, b in SPECIFIC:
        s = s.replace(a, b)
    for rx, b in RULES:
        s = rx.sub(b, s)
    for a, b in PROSE:
        s = s.replace(a, b)
    return s


def walk(x):
    if isinstance(x, dict):
        return {k: walk(v) for k, v in x.items()}
    if isinstance(x, list):
        return [walk(v) for v in x]
    if isinstance(x, str):
        return fix(x)
    return x


m = walk(m)
open(PATH, 'w', encoding='utf-8').write(json.dumps(m, indent=1, ensure_ascii=False) + '\n')
