"""One relation (branch one-rel), pass 2: the captions, sources and
deviations of the blocks that state the design. Each replacement must
match at least once."""
import json
import sys

PATH = sys.argv[1] if len(sys.argv) > 1 else 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))

REPS = [
    # sr-reading
    (r'The counter component of $E$ is a second predicate on each thread, which holds the ends $\Phi$ with their counters and returns within $d$ actions, the cost bound. The lock-free process relation requires both of each thread.',
     r'At $\kappa_L$, $E$ and $V$ carry a second component, the counter component, which holds the ends $\Phi$ with their counters and returns within $d$ actions, the cost bound. The lock-free process relation requires both components of each thread.'),
    (r'each thread of $a$ is in $E[\kappa_L]$ and in the counter component of $E$, under one ownership map',
     r'each thread of $a$ is in both components of $E[\kappa_L]$, under one ownership map'),
    # e-rel
    (r' The shaded parts give the lock-free term relation, a term in $E$ under $\kappa_L$ and in the [[fu|counter relation]] $Z^N$ at the held ends $\Phi$ with their counters and tickets. The counter part reads its successor at each $\gamma < \beta$. [[fu-vs]] states that the pair is exactly these clauses.',
     r' The shaded parts give the [[fu|counter component]] of the lock-free term relation, at the held ends $\Phi$ with their counters and tickets. A premise with only the shaded bracket reads that component, and it reads its successor at each $\gamma < \beta$. Both components are one fixed point, [[fu-vs]].'),
    # fu-vs
    (r'The relation gives each end a point, $S_x$, and the [[fu|counter relation]] gives it a counter and tickets, $S^{f,m}$. The [[soup|lock-free process relation]] asks both of each thread. The two stay separate fixed points. The pair is exactly the clauses of [[e-rel]] with their shaded parts, together with the counter clauses at each renaming that is injective on the held ends.',
     r'The main component gives each end a point, $S_x$, and the [[fu|counter component]] gives it a counter and tickets, $S^{f,m}$. The [[soup|lock-free process relation]] asks both of each thread. The two components are one fixed point, and one unfolding of it is exactly the clauses of [[e-rel]] with their shaded parts.'),
    (r'The relation and the counters side by side', r'The two components of the relation side by side'),
    (r'`lf_term_merge` proves `Erel` at `κ_L` and `FuelE` together equivalent to `LFbody`, the clauses of `Ebody` each paired with the clause of `Fdef` at the identity renaming, together with `Fren`. `Fren` asks the counter clauses at each renaming `g` injective on the held ends. Each part reads its own fixed point at its own levels, so a receive reads values in $V$ and in the counter component of $V$ separately and a creation chooses one session type for each part.',
     r'`LRelA` is one `osfix` over the arguments of the relation at `κ_L` and of the counters, and `LRel_inl` and `LRel_inr` prove its components equal to `RelA κ_L` and `FLevA`. `LE` and `LV` hold both components (`LE_iff`, `LV_iff`). `lf_unfold` proves `LE` equivalent to `LFbody`, the clauses of `Ebody` each paired with the clause of `Fdef` at the identity renaming, when the protocols and the counters have one domain, as the single map $\Phi$ has (`FuelE_unfold`). Each component keeps its own index use, so a receive reads values in each component separately and a creation chooses one session type for each component.'),
    # fu
    (r'Its clauses are the shaded parts of [[e-rel]] and [[e-obl]], and [[fu-vs]] states that the pair is exactly the merged clauses.',
     r'Its clauses are the shaded parts of [[e-rel]] and [[e-obl]], and [[fu-vs]] states that both components of $E$ are one fixed point.'),
    (r'`Fdef` states both clauses for each renaming `g` of ends injective on the held ends (`kinj`, `renk`), at the term `emap g e`. The map shows the identity renaming. The closure under renamings is a proof device for a link, which renames the dual end of a removed end in another thread.',
     r'`Fdef` states both clauses for each renaming `g` of ends injective on the held ends (`kinj`, `renk`), at the term `emap g e`. The map shows the identity renaming. `FuelE_unfold` proves the two readings equivalent when the protocols and the counters have one domain, as the single map $\Phi$ has. The closure under renamings is a proof device for a link, which renames the dual end of a removed end in another thread.'),
    (r'Z, ZV, d', r'E, V, d'),
    (r'The Rocq calls $Z$ and $ZV$ fuel (`FuelE`, `Vfuel`, `fsem`) and the argument $d$ the frame. The map calls $Z$ the counter component of $E$, $ZV$ the counters of values and $d$ the cost bound, because $d$ bounds the actions of the term as its cost does. The letter $Z$ keeps $F$ for futures.',
     r'The Rocq calls the counter components of $E$ and $V$ fuel (`FuelE`, `Vfuel`, `fsem`) and the argument $d$ the frame. The map calls $d$ the cost bound, because $d$ bounds the actions of the term as its cost does. `LRelA` holds them with the relation at `κ_L` as one fixed point (`LRel_inr`).'),
    # fv
    (r'The [[fu-obls|counter obligations]] read $ZV$ at payloads and thunks.',
     r'The [[fu-obls|counter obligations]] read the counter component of $V$ at payloads and thunks.'),
    # soup
    (r'Each thread is then in the [[e-rel|lock-free term relation]] at the ends $K$ gives it, $E[\kappa_L]$ and the [[fu|counter relation]] $Z^N$, merged as in [[fu-vs]].',
     r'Each thread is then in the [[e-rel|lock-free term relation]] at the ends $K$ gives it, in both components of $E[\kappa_L]$ ([[fu-vs]]).'),
    (r'a session type for $E$ and a protocol for $Z^N$.',
     r'a session type for the main component and a protocol for the [[fu|counter component]].'),
    (r'\quad {}\cap \sym{sp.fuel}{\sym{sr.FE}{E_{\beta}\llbracket \Delta^{Z}_t \vdash \sym{fu.rty}{\mathsf{thread}}\ !\ \infty \rrbracket^{N}}}',
     r'\quad \sym{sp.fuel}{\sym{sr.FE}{\llbracket \Delta^{\Phi}_t \vdash \sym{fu.rty}{\mathsf{thread}}\ !\ \infty \rrbracket^{N}}}'),
    (r'\Delta^{Z}', r'\Delta^{\Phi}'),
    (r'Each thread in the lock-free term relation, part $Z^N$', r'Each thread in the counter component of the lock-free term relation'),
    # th-terms
    (r'and it is in the [[fu|counter relation]] under the annotations of [[ty-ann]].',
     r'and it is in the [[fu|counter component]] under the annotations of [[ty-ann]].'),
    # glossary
    (r'$ZV$ reads no point, so the raw payload type and its placed form agree.',
     r'The counter component of $V$ reads no point, so the raw payload type and its placed form agree.'),
    (r'$ZV$ at $S_x$', r'Counter component of $V$ at $S_x$'),
    (r'$ZV$ at an arrow', r'Counter component of $V$ at an arrow'),
    (r'$ZV$ at a box', r'Counter component of $V$ at a box'),
    (r'ZV\ \mathsf{at}\  \otimes, \oplus, \exists', r'V\llbracket \cdot \rrbracket^{N}\ \mathsf{at}\ \otimes, \oplus, \exists'),
    (r'Counter relation $E_\beta\llbracket\Phi \vdash \sigma\ !\ d\rrbracket^N$', r'Counter component $E_\beta\llbracket\Phi \vdash \sigma\ !\ d\rrbracket^N$'),
]

count = {a: 0 for a, _ in REPS}


def fix(s):
    for a, b in REPS:
        if a in s:
            count[a] += s.count(a)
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
missing = [a for a, c in count.items() if c == 0]
assert not missing, missing


def blocks(x):
    if isinstance(x, dict):
        if isinstance(x.get('id'), str):
            yield x
        for v in x.values():
            yield from blocks(v)
    elif isinstance(x, list):
        for v in x:
            yield from blocks(v)


ids = {b['id']: b for b in blocks(m['sections'])}

for src in ids['fu-vs']['source']:
    if src['file'] == 'fuel/Merged.v':
        src['names'] = ['LRelA', 'LRel_inl', 'LRel_inr', 'LE', 'LV', 'LE_iff', 'LV_iff', 'lf_unfold', 'LFbody', 'lf_term_merge']
ids['fu-vs']['source'].append({'file': 'fuel/FuelUnfold.v', 'names': ['FuelE_unfold', 'Fclauses', 'Fclauses_rename']})
dev = ids['fu-vs']['deviations'][0]
dev['part'] = 'one fixed point'
dev['names'] = ['LRelA', 'LRel_inl', 'LRel_inr', 'LE', 'LV', 'lf_unfold', 'LFbody', 'Ebody', 'Fdef', 'FuelE_unfold', 'o_recv', 'f_recv', 'o_new', 'f_new']

ids['fu']['source'].append({'file': 'fuel/Merged.v', 'names': ['LRelA', 'LRel_inr']})
ids['fu']['source'].append({'file': 'fuel/FuelUnfold.v', 'names': ['Fclauses', 'FuelE_unfold']})
for d in ids['fu']['deviations']:
    if d['part'] == '(stop), (step)':
        d['names'] = ['Fdef', 'kinj', 'renk', 'FuelE_unfold']
    if d['part'] == 'E, V, d':
        d['names'] = ['FuelE', 'Vfuel', 'fsem', 'LRelA', 'LRel_inr']

ids['fv']['source'].append({'file': 'fuel/Merged.v', 'names': ['LV', 'LV_iff']})

open(PATH, 'w', encoding='utf-8').write(json.dumps(m, indent=1, ensure_ascii=False) + '\n')
