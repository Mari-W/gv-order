"""Readiness as rules R-Step, R-Value, R-Link, R-Below / R-Done, R-Above, as in the paper (2026-11-28).
Equivalent to ready_t / ready_p (relation/Readiness.v): stable -> (off = ∅ -> val) ∧ (link ∨ below_rest),
and stable -> link ∨ ((off = ∅ -> terminated) ∧ above_offered)."""
import json
PATH = 'docs/explorer/map.json'
m = json.load(open(PATH, encoding='utf-8'))
def find(o, i):
    if isinstance(o, dict):
        if o.get('id') == i: return o
        for v in o.values():
            r = find(v, i)
            if r: return r
    elif isinstance(o, list):
        for v in o:
            r = find(v, i)
            if r: return r
b = find(m, 'rd')
T = r"\sym{sr.ready}{\mathsf{ready}_W(\Theta \mid F, t)}"
P = r"\sym{sr.readyp}{\mathsf{ready}_W(\Sigma, P)}"
O = r"\sym{rd.offered}{O}"
def rule(prem, concl, name):
    return r"\dfrac{\begin{array}{c}" + prem + r"\end{array}}{" + concl + r"}\;\textsf{" + name + "}"
rows_t = [
  rule(r"\neg\sym{rd.stable}{\mathsf{stable}\,t}", T, "R-Step"),
  rule(r"\sym{rd.value}{t \in \mathsf{Val}}", T, "R-Value"),
  rule(O + r" \neq \varnothing\quad \sym{rd.link}{\mathsf{link}\,t}", T, "R-Link"),
  rule(O + r" \neq \varnothing\quad \sym{rd.below-rest}{\Theta|_{O} \prec_W \sym{rd.below-held}{\overline{\Theta \setminus O}} \cup \sym{rd.below-future}{F}}", T, "R-Below"),
]
rows_p = [
  rule(r"\neg\sym{rd.p-stable}{\mathsf{stable}\,P}", P, "R-Step"),
  rule(r"\sym{rd.link}{\mathsf{link}\,P}", P, "R-Link"),
  rule(r"\sym{rd.p-term}{\sym{prop.terminated}{\mathsf{terminated}}\,P\quad \Sigma = \varnothing}", P, "R-Done"),
  rule(O + r" \neq \varnothing\quad \sym{rd.above-offered}{\forall y \in \overline{\Sigma \setminus O}.\ \exists x \in \Sigma|_{O}.\ W \vdash x \prec y}", P, "R-Above"),
]
b['formula'] = (r"\begin{array}{c}" + r" \qquad ".join(rows_t[:2]) + r" \qquad " + rows_t[2] + r"\\[3ex]" + rows_t[3]
                + r"\\[3ex]" + r" \qquad ".join(rows_p[:3]) + r"\\[3ex]" + rows_p[3] + r"\end{array}")
cap = b['caption']
cap = cap.replace(r"$\mathsf{offered}\,t$ is the set of ends on which $t$ can act.",
                  r"$O = \mathsf{offered}\,t$ is the set of ends of $\Theta$ on which $t$ can take a session step, and $O = \mathsf{offered}\,P$ the set of ends of $\Sigma$ on which $P$ can. Each case is one rule.")
b['caption'] = cap
dev = b.setdefault('deviations', [])
dev.append({"kind": "notation", "text": "The Rocq states each readiness as one implication, ready_t as stable t → (no offered end → value) ∧ (link ∨ below_rest) and ready_p as stable p → link ∨ ((no offered end → terminated) ∧ above_offered). The rules R-Step to R-Above split it into cases and are equivalent to it."})
json.dump(m, open(PATH, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
print('ok')
