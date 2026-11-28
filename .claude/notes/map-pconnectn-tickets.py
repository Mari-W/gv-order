"""P-Connect^n shows the ticket premise of each cut, as in the paper (2026-11-28)."""
import json
PATH = 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))
OLD = "(2 \\leq i \\leq n) \\\\ \\inmodeplain{df}"
NEW = ("(2 \\leq i \\leq n) \\\\ \\inmode{lf}{\\forall i.\\ \\forall o \\in \\mathrm{dom}\\,\\Sigma_{C,i}.\\ "
       "\\mathsf{tk}(o) + \\mathsf{tk}(\\overline{o}) \\leq N}\\inmodeplain{lf}{\\quad }\\inmodeplain{df}")
hits = 0
def walk(o):
    global hits
    if isinstance(o, dict):
        for k, v in o.items():
            if isinstance(v, str) and 'P-Connect$^{n}$' in v and OLD in v and '\\inmode{lf}' in v:
                o[k] = v.replace(OLD, NEW); hits += 1
            else:
                walk(v)
    elif isinstance(o, list):
        for v in o: walk(v)
walk(m)
assert hits >= 1, hits
json.dump(m, open(PATH, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
print('replaced', hits)
