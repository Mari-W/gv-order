"""Map edit of 2026-11-27, branch lf-as-p, after lf-merge-map-2.py.

The soup table got too wide for the appendix: row 0 declares only K, and
the two parts of the lock-free term relation of a thread take a row each.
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

rows = blocks['soup']['table']['rows']
assert rows[0]['cells'][0]['formula'].startswith('\\sym{sp.state}{\\exists P(\\cdot), K, W\'}')
rows[0]['cells'][0]['formula'] = "\\sym{sp.hold}{K(o) = (t, x, f, m)}"
r2 = rows[2]['cells']
a, b = r2[2]['formula'].split(" \\cap ")
r2[2]['formula'] = a
rows.insert(3, {"cells": [{"text": ""}, {"text": ""},
                          {"formula": "\\quad {}\\cap " + b},
                          {"text": ""}]})
open(PATH, 'w').write(json.dumps(m, ensure_ascii=False, indent=1) + '\n')
print('ok')
