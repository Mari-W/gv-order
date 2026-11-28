"""One relation (branch one-rel), pass 4: the writing check (sentence
length, no picture words) on the text of passes 1 to 3."""
import json
import sys

PATH = sys.argv[1] if len(sys.argv) > 1 else 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))
PP = "\\Phi'"
REPS = [
    (r'A premise with only the shaded bracket reads that component, $' + PP + r' \geq \Phi - a$ keeps the ends and tickets of $\Phi$ with each counter at least its counter in $\Phi$ minus $a$, and both components are one fixed point, [[fu-vs]].',
     r'A premise with only the shaded bracket reads that component. $' + PP + r' \geq \Phi - a$ keeps the ends and tickets of $\Phi$ with each counter at least its counter in $\Phi$ minus $a$. Both components are one fixed point, [[fu-vs]].'),
    (r'`lf_unfold` proves `LE` equivalent to `LFbody`, the clauses of `Ebody` each paired with the clause of `Fdef` at the identity renaming, when the protocols and the counters have one domain, as the single map $\Phi$ has (`FuelE_unfold`).',
     r'`lf_unfold` proves `LE` equivalent to `LFbody` when the protocols and the counters have one domain, as the single map $\Phi$ has (`FuelE_unfold`). `LFbody` pairs each clause of `Ebody` with the clause of `Fdef` at the identity renaming.'),
    (r'a session type $S$ at the point $x$ for the relation and a protocol $P$ at the counter $f$ and tickets $m$ for the counter component of $E$, $\Delta(o) = (S_x, P^{f,m})$.',
     r'a session type $S$ at the point $x$ and a protocol $P$ at the counter $f$ and tickets $m$, one for each component of $E$, $\Delta(o) = (S_x, P^{f,m})$.'),
    (r'At $\kappa_L$, $E$ and $V$ carry a second component,', r'At $\kappa_L$, $E$ and $V$ have a second component,'),
]
count = {a: 0 for a, _ in REPS}


def walk(x):
    if isinstance(x, dict):
        return {k: walk(v) for k, v in x.items()}
    if isinstance(x, list):
        return [walk(v) for v in x]
    if isinstance(x, str):
        for a, b in REPS:
            if a in x:
                count[a] += 1
                x = x.replace(a, b)
    return x


m = walk(m)
assert all(count.values()), [a for a, c in count.items() if not c]
open(PATH, 'w', encoding='utf-8').write(json.dumps(m, indent=1, ensure_ascii=False) + '\n')
