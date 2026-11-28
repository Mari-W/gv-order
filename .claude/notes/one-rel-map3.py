"""One relation (branch one-rel), pass 3: v-rel carries the counter
component of V as shaded parts, as paper/figures/value-rel.tex does."""
import json
import sys

PATH = sys.argv[1] if len(sys.argv) > 1 else 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))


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
v = ids['v-rel']
f = v['formula']

LF = r'\inmode{lf}'
NL = r'\inmodeplain{lf}{\\}'
PP = "\\Phi'"

REPS = [
    # V-Unit
    (r'\sym{V-Unit}{\ast \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \varnothing \vdash \ast \rrbracket}}',
     r'\sym{V-Unit}{\ast \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \varnothing \vdash \ast \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \varnothing \vdash \ast \rrbracket^{N}}}}'),
    # V-Sess
    ("S' " + r'\mathrel{\sym{sty.seqv}{\approx}} S\end{array}',
     "S' " + r'\mathrel{\sym{sty.seqv}{\approx}} S' + LF + r'{\quad \hat{S} \mathrel{\sym{sty.ssub}{\sqsubseteq}} S\quad \sym{FV-Sess.counter}{a \leq f}}\end{array}'),
    (r'\vdash \sym{ty.sess}{S_x} \rrbracket}}}\;\textsf{V-Sess}',
     r'\vdash \sym{ty.sess}{S_x}' + LF + r'{^{a,m}} \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \{o \mapsto \hat{S}^{f,m}\} \vdash S_x^{a,m} \rrbracket^{N}}}}}\;\textsf{V-Sess}'),
    # V-Prod
    (r'v_1 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_1 \vdash T_1 \rrbracket}',
     r'v_1 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_1 \vdash T_1 \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi_1 \vdash T_1 \rrbracket^{N}}}'),
    (r'v_2 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_2 \vdash T_2 \rrbracket}',
     r'v_2 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_2 \vdash T_2 \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi_2 \vdash T_2 \rrbracket^{N}}}'),
    (r'\vdash T_1 \otimes T_2 \rrbracket}}}\;\textsf{V-Prod}',
     r'\vdash T_1 \otimes T_2 \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi_1 \uplus \Phi_2 \vdash T_1 \otimes T_2 \rrbracket^{N}}}}}\;\textsf{V-Prod}'),
    # V-Sum and V-Thread
    (r'v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T_i \rrbracket}',
     r'v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T_i \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi \vdash T_i \rrbracket^{N}}}'),
    (r'\vdash T_1 \oplus T_2 \rrbracket}}}\;\textsf{V-Sum}',
     r'\vdash T_1 \oplus T_2 \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi \vdash T_1 \oplus T_2 \rrbracket^{N}}}}}\;\textsf{V-Sum}'
     + LF + r'{\qquad \dfrac{\begin{array}{c}\phantom{x}\end{array}}{\sym{FV-Thread}{v \in \sym{sr.FV}{V_{\beta}\llbracket \varnothing \vdash \sym{fu.rty}{\mathsf{thread}} \rrbracket^{N}}}}\;\textsf{V-Thread}}'),
    # V-Arrow
    (r'\vdash U \rrbracket^{F}}}\end{array}}{\lambda e',
     r'\vdash U \rrbracket^{F}}}' + NL + LF + r'{\sym{FV-Arrow.exact}{\sym{syn.fends}{\mathsf{fends}}\,e = \mathrm{dom}\,\Phi}\quad \sym{FV-Arrow.floor}{\Phi(o) = S^{f} \land \neg\sym{fu.idle}{\mathsf{idle}}\,S \Rightarrow a \leq f}}'
     + NL + LF + r'{\forall \gamma < \beta,\ \sym{FV-Arrow.call}{' + PP + r' \geq \Phi - a},\ \Phi_u.\ u \in \sym{sr.FV}{V_{\gamma}\llbracket \Phi_u \vdash T \rrbracket^{N}} \ \Longrightarrow\ \sym{FV-Arrow.body}{e[u] \in \sym{sr.FE}{E_{\gamma}\llbracket ' + PP + r' \uplus \Phi_u \vdash U\ !\ c \rrbracket^{N}}}}'
     + r'\end{array}}{\lambda e'),
    (r'\vdash T \mathrel{\sym{ty.arrow}{\multimap}}^{u}_{l} U \rrbracket}}\;\textsf{V-Arrow}',
     r'\vdash (T \mathrel{\sym{ty.arrow}{\multimap}}^{u}_{l}' + LF + r'{[c]}\, U)' + LF + r'{^{a}} \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi \vdash (T \multimap^{u}_{l}[c]\, U)^{a} \rrbracket^{N}}}}\;\textsf{V-Arrow}'),
    # V-Box
    (r'\rrbracket^{F}}}\end{array}}{!e',
     r'\rrbracket^{F}}}' + NL + LF + r'{\forall \gamma < \beta,\ \bar s \in \sym{tp.sinsts}{\mathsf{sinsts}}\,N.\ \sym{FV-Box.body}{e[!e] \in \sym{sr.FE}{E_{\gamma}\llbracket \varnothing \vdash U[\bar s]\ !\ c \rrbracket^{N}}}}\end{array}}{!e'),
    (r'\ast \mathrel{\sym{ty.arrow}{\multimap}}^{u} U) \rrbracket}}\;\textsf{V-Box}',
     r'\ast \mathrel{\sym{ty.arrow}{\multimap}}^{u}' + LF + r'{[c]}\, U) \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \varnothing \vdash \Box(\forall\bar\iota\,\bar \alpha.\,C.\ \ast \multimap^{u}[c]\, U) \rrbracket^{N}}}}\;\textsf{V-Box}'),
    # V-Ex
    (r'v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T[\bar x] \rrbracket}\end{array}',
     r'v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T[\bar x] \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi \vdash T \rrbracket^{N}}}\end{array}'),
    (r'\vdash \exists^{l}\bar\iota.\,C.\,T \rrbracket}}\;\textsf{V-Ex}',
     r'\vdash \exists^{l}\bar\iota.\,C.\,T \rrbracket}' + LF + r'{\sym{sr.FV}{\llbracket \Phi \vdash \exists^{l}\bar\iota.\,C.\,T \rrbracket^{N}}}}\;\textsf{V-Ex}'),
]
for a, b in REPS:
    assert f.count(a) == 1, (f.count(a), a)
    f = f.replace(a, b)
v['formula'] = f
v['caption'] += (r'\inmode{lf}{ The shaded parts give the [[fv|counter component]] of $V$ at $\kappa_L$, which reads'
                 r' the annotations of the type and no point. A premise with only the shaded bracket reads that'
                 r' component, $' + PP + r' \geq \Phi - a$ keeps the ends and tickets of $\Phi$ with each counter at least'
                 r' its counter in $\Phi$ minus $a$, and both components are one fixed point, [[fu-vs]].}')
v['source'].append({'file': 'fuel/Fuel.v', 'names': ['Vty', 'Vres']})
v['source'].append({'file': 'fuel/Merged.v', 'names': ['LV', 'LV_iff']})
if 'fv' not in v['usedIn']:
    pass
open(PATH, 'w', encoding='utf-8').write(json.dumps(m, indent=1, ensure_ascii=False) + '\n')
