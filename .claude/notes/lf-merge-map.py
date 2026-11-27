"""Map edit of 2026-11-27, branch lf-as-p.

The counter clauses of fu and fu-obls go into e-rel and e-obl as shaded
(lf-mode) parts, backed by fuel/Merged.v (lf_term_merge). The lock-free
process relation drops the annotated process a = (P_a, K, W_a) and reads
P in L^{N,W}_beta[Sigma |- T] with a numbering, K and W' chosen inside.
Every replacement asserts its anchor occurs exactly once.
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
notes = m['notes']

def rep(obj, key, old, new):
    s = obj[key]
    assert s.count(old) == 1, (key, old[:80], s.count(old))
    obj[key] = s.replace(old, new)

LF = lambda s: '\\inmode{lf}{' + s + '}'
BR = '\\inmodeplain{lf}{\\\\}'

# ---------------------------------------------------------------- e-rel
e = blocks['e-rel']
rep(e, 'formula',
    "\\sym{th.Vrel}{V^{W'}_{\\beta}\\llbracket \\Theta \\vdash T \\rrbracket}}",
    "\\sym{th.Vrel}{V^{W'}_{\\beta}\\llbracket \\Theta \\vdash T \\rrbracket}"
    + LF("\\land e \\in \\sym{sr.FV}{ZV^{N}_{\\beta}\\llbracket \\sym{fu.Phi}{\\Phi} \\vdash \\sym{fu.rty}{\\sigma} \\rrbracket}") + "}")
rep(e, 'formula',
    "{e \\in \\sym{th.Erel}{E^{W}_{\\beta}\\llbracket \\Theta \\vdash T \\rrbracket^{F}}}\\;\\textsf{E}",
    "{e \\in \\sym{th.Erel}{E^{W}_{\\beta}\\llbracket \\Theta \\vdash T \\rrbracket^{F}}"
    + LF("\\cap \\sym{sr.FE}{Z^{N}_{\\beta}\\llbracket \\Phi \\vdash \\sigma\\ !\\ \\sym{fu.frame}{d} \\rrbracket}") + "}\\;\\textsf{E}")
rep(e, 'formula',
    "\\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta' \\iff \\begin{cases}",
    "\\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta'" + LF(",\\ \\Phi'\\ !\\ d'") + " \\iff \\begin{cases}")
rep(e, 'formula',
    "\\end{cases} \\qquad c =",
    "\\end{cases}" + LF("\\land\\ \\sym{fu.at}{\\forall \\gamma < \\beta.\\ e' \\in \\sym{sr.FE}{Z^{N}_{\\gamma}\\llbracket \\Phi' \\vdash \\sigma\\ !\\ d' \\rrbracket}}") + " \\qquad c =")
rep(e, 'caption',
    "This matters only for the steps of cost $0$, whose successor is read at $\\beta$ itself.",
    "This matters only for the steps of cost $0$, whose successor is read at $\\beta$ itself."
    + LF(" The shaded parts give the lock-free term relation, a term in $E$ under $\\kappa_L$ and in the [[fu|counter relation]] $Z^N$ at the held ends $\\Phi$ with their counters and tickets. The counter part reads its successor at each $\\gamma < \\beta$. [[fu-vs]] states that the pair is exactly these clauses."))

# ---------------------------------------------------------------- e-obl
o = blocks['e-obl']
rep(o, 'formula',
    "\\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta\\end{array}}{\\sym{O-Beta}",
    "\\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta" + LF(",\\ \\Phi\\ !\\ d") + "\\end{array}}{\\sym{O-Beta}")
rep(o, 'formula',
    "\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta_r\\end{array}}{\\sym{O-Spawn}",
    "\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta_r" + LF(",\\ \\Phi_r\\ !\\ d") + BR
    + LF("\\sym{F-Spawn.held}{\\Phi = \\Phi_M \\uplus \\Phi_r,\\ \\mathrm{dom}\\,\\Phi_M = \\sym{syn.fends}{\\mathsf{fends}}(v)}\\quad \\sym{F-Spawn.child}{\\forall \\gamma < \\beta.\\ v\\,\\ast \\in \\sym{sr.FE}{Z^{N}_{\\gamma}\\llbracket \\Phi_M \\vdash \\sym{fu.rty}{\\mathsf{thread}}\\ !\\ \\infty \\rrbracket}}")
    + "\\end{array}}{\\sym{O-Spawn}")
rep(o, 'formula',
    "\\sym{O-New.cfresh}{c^{\\pm} \\notin \\mathrm{dom}\\,\\Theta}",
    "\\sym{O-New.cfresh}{c^{\\pm} \\notin \\mathrm{dom}\\,\\Theta}" + LF("{} \\cup \\mathrm{dom}\\,\\Phi"))
rep(o, 'formula',
    "\\sym{O-New.grow}{\\exists S, \\pi, W'.\\ W \\sym{w.ext}{\\sqsubseteq} W'}",
    "\\sym{O-New.grow}{\\exists S, \\pi, W'" + LF(", \\hat S, m_1, m_2") + ".\\ W \\sym{w.ext}{\\sqsubseteq} W'}" + LF(",\\ m_1 + m_2 \\leq N"))
rep(o, 'formula',
    "\\sym{O-New.dual}{\\Theta[c^{+} \\mapsto S_{\\pi},\\ c^{-} \\mapsto \\overline{S}_{\\overline{\\pi}}]}",
    "\\sym{O-New.dual}{\\Theta[c^{+} \\mapsto S_{\\pi},\\ c^{-} \\mapsto \\overline{S}_{\\overline{\\pi}}]}"
    + LF(",\\ \\sym{F-New.cnew}{\\Phi[c^{+} \\mapsto \\hat S^{m_1,m_1},\\ c^{-} \\mapsto \\overline{\\hat S}^{m_2,m_2}]}\\ !\\ d"))
rep(o, 'formula',
    "\\sym{O-Send.shift}{\\Theta_r[o \\mapsto \\sym{ty.sess}{S_{x}^{+}}]}\\end{array}}{\\sym{O-Send}",
    "\\sym{O-Send.shift}{\\Theta_r[o \\mapsto \\sym{ty.sess}{S_{x}^{+}}]}"
    + LF(",\\ \\sym{fu.tick}{\\Phi_r{\\downarrow}}[o \\mapsto \\hat S^{m,m}]\\ !\\ d \\mathbin{\\dot-} 1") + BR
    + LF("\\sym{sr.act}{\\mathsf{act}}\\,o\\quad \\sym{fu.head}{\\Phi(o) \\doteq (\\sym{sty.send}{!(\\bar\\iota.\\ \\hat T)}.\\hat S)^{f,m}}\\quad \\sym{F-Send.notsubj}{\\Phi \\setminus o = \\Phi_M \\uplus \\Phi_r,\\ \\mathrm{dom}\\,\\Phi_M = \\sym{syn.fends}{\\mathsf{fends}}(w)}") + BR
    + LF("\\sym{fu.fspare}{\\mathsf{positive}}(\\Phi_M)\\quad \\sym{F-Send.payload}{\\forall \\gamma < \\beta.\\ w \\in \\sym{sr.FV}{ZV^{N}_{\\gamma}\\llbracket \\sym{fu.tick}{\\Phi_M{\\downarrow}} \\vdash \\hat T \\rrbracket}}")
    + "\\end{array}}{\\sym{O-Send}")
rep(o, 'formula',
    "\\Theta_{in} \\vdash T \\rrbracket^{F}}}\\end{array}}{\\sym{O-Recv}",
    "\\Theta_{in} \\vdash T \\rrbracket^{F}}}" + BR
    + LF("\\sym{sr.act}{\\mathsf{act}}\\,o\\quad \\sym{fu.head}{\\Phi(o) \\doteq (\\sym{sty.recv}{?(\\bar\\iota.\\ \\hat T)}.\\hat S)^{f,m}}") + BR
    + LF("\\sym{F-Recv.forall}{\\forall \\gamma, \\Phi_{in}.\\ \\gamma < \\beta,\\ \\Phi_{in} \\mathbin{\\#} \\Phi,\\ w \\in \\sym{sr.FV}{ZV^{N}_{\\gamma}\\llbracket \\Phi_{in} \\vdash \\hat T \\rrbracket}} \\ \\Longrightarrow\\ e' \\in \\sym{sr.FE}{Z^{N}_{\\gamma}\\llbracket \\sym{fu.tick}{\\Phi{\\downarrow}}[o \\mapsto \\hat S^{m,m}] \\cup \\Phi_{in} \\vdash \\sigma\\ !\\ d \\mathbin{\\dot-} 1 \\rrbracket}")
    + "\\end{array}}{\\sym{O-Recv}")
rep(o, 'formula',
    "\\sym{sr.head}{\\Theta(o) \\doteq \\sym{sty.close}{\\mathsf{Close}}_{x}}\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta \\setminus o\\end{array}}{\\sym{O-Close}",
    "\\sym{sr.head}{\\Theta(o) \\doteq \\sym{sty.close}{\\mathsf{Close}}_{x}}"
    + LF("\\quad \\sym{sr.act}{\\mathsf{act}}\\,o\\quad \\sym{fu.head}{\\Phi(o) \\doteq \\sym{sty.close}{\\mathsf{Close}}^{f,m}}")
    + "\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta \\setminus o"
    + LF(",\\ \\sym{fu.tick}{(\\Phi \\setminus o){\\downarrow}}\\ !\\ d \\mathbin{\\dot-} 1") + "\\end{array}}{\\sym{O-Close}")
rep(o, 'formula',
    "\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta \\setminus \\{o_1, o_2\\}\\end{array}}{\\sym{O-Link}",
    "\\quad \\sym{rel.atcost}{e'\\ \\mathsf{at}}\\ \\Theta \\setminus \\{o_1, o_2\\}" + LF(",\\ \\Phi \\setminus \\{o_1, o_2\\}\\ !\\ d") + BR
    + LF("\\sym{F-Link.plink}{\\Phi(o_1) = \\hat S_1^{f_1,m_1},\\ \\Phi(o_2) = \\hat S_2^{f_2,m_2},\\ \\hat S_1 \\mathrel{\\sym{sty.ssub}{\\sqsubseteq}} \\overline{\\hat S_2}}\\quad \\sym{F-Link.ticket}{f_1 + m_2 > N,\\ f_2 + m_1 > N}")
    + "\\end{array}}{\\sym{O-Link}")
CH = "\\sym{sty.choice}{(\\mathsf{if}\\ i\\ \\mathsf{then}\\ \\hat S''\\ \\mathsf{else}\\ \\hat S')}^{m,m}"
rep(o, 'formula',
    "_{\\sym{pt.sel}{\\overline{x\\cdot\\kappa_i}}}]\\end{array}}{\\sym{O-Select}",
    "_{\\sym{pt.sel}{\\overline{x\\cdot\\kappa_i}}}]"
    + LF(",\\ \\sym{fu.tick}{\\Phi{\\downarrow}}[o \\mapsto " + CH + "]\\ !\\ d \\mathbin{\\dot-} 1") + BR
    + LF("\\sym{sr.act}{\\mathsf{act}}\\,o\\quad \\sym{fu.head}{\\Phi(o) \\doteq \\sym{sty.plus}{\\oplus(\\hat S',\\hat S'')}^{f,m}}")
    + "\\end{array}}{\\sym{O-Select}")
rep(o, 'formula',
    "_{\\sym{pt.bra}{x\\cdot\\kappa_i}}]\\end{array}}{\\sym{O-Branch}",
    "_{\\sym{pt.bra}{x\\cdot\\kappa_i}}]"
    + LF(",\\ \\sym{fu.tick}{\\Phi{\\downarrow}}[o \\mapsto " + CH + "]\\ !\\ d \\mathbin{\\dot-} 1") + BR
    + LF("\\sym{sr.act}{\\mathsf{act}}\\,o\\quad \\sym{fu.head}{\\Phi(o) \\doteq \\sym{sty.with}{\\&(\\hat S',\\hat S'')}^{f,m}}")
    + "\\end{array}}{\\sym{O-Branch}")
rep(o, 'caption',
    "A creation places $c^{+}$ at a position $\\pi$, and a message has a payload value $w$.",
    "A creation places $c^{+}$ at a position $\\pi$, and a message has a payload value $w$."
    + LF(" The shaded parts are the [[fu-obls|counter obligations]] of the same step. They read the held ends $\\Phi$ with protocols $\\hat S$, counters $f$ and tickets $m$, and the counter part of the successor at each $\\gamma < \\beta$. A force is in [[fu-obls]]."))

# ---------------------------------------------------------------- fu, fu-obls, fu-vs
f = blocks['fu']
rep(f, 'caption',
    "[[fu-vs]] sets the counter relation beside the relation.",
    "Its clauses are the shaded parts of [[e-rel]] and [[e-obl]], and [[fu-vs]] states that the pair is exactly the merged clauses.")
fo = blocks['fu-obls']
rep(fo, 'caption',
    "[[fu]] asks these obligations at each step.",
    "[[fu]] asks these obligations at each step, and [[e-obl]] shows each of them, but the force, as the shaded part of its counterpart.")
fv = blocks['fu-vs']
rep(fv, 'caption',
    "The Rocq keeps the two as separate predicates, and the map does too, because one judgment with a counter component is a different fixed point.",
    "The two stay separate fixed points. The pair is exactly the clauses of [[e-rel]] with their shaded parts, together with the counter clauses at each renaming that is injective on the held ends.")
fv['source'].append({"file": "fuel/Merged.v", "names": ["LFbody", "lf_term_merge", "lf_term_merge_l", "Fren"]})
fv['deviations'] = [{
    "kind": "other",
    "part": "the merged clauses",
    "reason": "`lf_term_merge` proves `Erel` at `κ_L` and `FuelE` together equivalent to `LFbody`, the clauses of `Ebody` each paired with the clause of `Fdef` at the identity renaming, together with `Fren`. `Fren` asks the counter clauses at each renaming `g` injective on the held ends. Each part reads its own fixed point at its own levels, so a receive reads values in $V$ and in $ZV$ separately and a creation chooses one session type for each part.",
    "names": ["lf_term_merge", "LFbody", "Fren", "Ebody", "Fdef", "o_recv", "f_recv", "o_new", "f_new"]
}]

# ---------------------------------------------------------------- soup
s = blocks['soup']
s['caption'] = ("A process $P$ is in the lock-free process relation at the ordinal index $\\beta$ when there are a numbering of its threads, an ownership map $K$ and a world $W' \\sqsupseteq W$ that fit together. "
                "Each thread is then in the [[e-rel|lock-free term relation]] at the ends $K$ gives it, $E[\\kappa_L]$ and the [[fu|counter relation]] $Z^N$, merged as in [[fu-vs]]. "
                "$K$ gives each held end its owner, point, counter and tickets. The annotations $\\Delta$ add to each end of $K$ a session type for $E$ and a protocol for $Z^N$. $\\mathsf{wa}$ asks them to fit $P$ and $\\Sigma$, and it bounds the tickets by $N$ of the [[t-lf-counters|counters block]]. The lock-free relation replaces the [[p-rel|process relation]] by this condition on the whole configuration.")
rows = s['table']['rows']
assert rows[0]['cells'][0]['formula'].startswith('\\sym{sp.state}')
rows[0]['cells'][0]['formula'] = "\\sym{sp.state}{\\exists P(\\cdot), K, W'} \\qquad \\sym{sp.hold}{K(o) = (t, x, f, m)}"
r1 = rows[1]['cells']
r1[0]['formula'] = "P \\in \\sym{th.soup}{L^{N,W}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket}"
r1[2]['formula'] = ("\\sym{sp.state}{\\exists P(\\cdot), K, W'}.\\ \\sym{sp.world}{W \\sqsubseteq W'} \\land \\sym{sp.tfree}{\\sym{ty.tfree}{\\mathsf{tfree}}\\,T} \\land \\sym{sp.exists}{\\exists \\sym{sp.delta}{\\Delta : K},\\ U}.\\ "
                    "\\sym{sp.own}{\\mathsf{wa}^{N}_{\\Sigma}(P, K, \\Delta)} \\land \\forall t.\\ P(t) = e \\Rightarrow")
r2 = rows[2]['cells']
assert 'sp.rel' in r2[2]['formula']
r2[2]['formula'] = ("\\quad \\sym{sp.rel}{e \\in \\sym{th.Erel}{E[\\kappa_L]^{W'}_\\beta\\llbracket \\Delta^{E}_t \\vdash U_t\\rrbracket^{\\varnothing}}} "
                    "\\cap \\sym{sp.fuel}{\\sym{sr.FE}{Z^{N}_{\\beta}\\llbracket \\Delta^{Z}_t \\vdash \\sym{fu.rty}{\\mathsf{thread}}\\ !\\ \\infty \\rrbracket}}")
r2[3]['text'] = "the lock-free term relation at the ends $t$ holds"
del rows[3]
rows[1]['cells'][0]['formula']  # keep
s['introduces'] = ['L']
s['why'] = ("The lock-free process relation reads each thread in the lock-free term relation over one ownership map. "
            "Lock-free adequacy reads the points and counters that $K$ records, and the bound on tickets makes the measure fall at a link.")
s['deviations'].append({
    "kind": "notation",
    "part": "\\exists P(\\cdot), K, W'",
    "reason": "The Rocq packs the numbered configuration, `K` and the world into one state `a : lfstate` and states `erase (s_q a) = p` in `lf_semk`. The map writes the state as the three witnesses of the relation and $P(t)$ for the thread with number $t$.",
    "names": ["lfstate", "s_q", "s_K", "s_W", "erase", "lf_semk"]
})

# ---------------------------------------------------------------- sj-all
j = blocks['sj-all']
rep(j, 'formula',
    "\\Rightarrow \\forall \\beta.\\ \\exists a.\\ \\sym{proc.same}{\\sym{th.qa}{P_a} \\sim P}} \\land a \\in \\sym{th.soup}{S^{N,W'}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket}}",
    "\\Rightarrow \\forall \\beta.\\ P \\in \\sym{th.soup}{L^{N,W'}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket}}}")
rep(j, 'caption',
    "chooses the annotated process of the [[soup|lock-free process relation]] at each index.",
    "reads $P$ in the [[soup|lock-free process relation]] at each index. That relation chooses the numbering, the ownership map and the world inside.")

# ---------------------------------------------------------------- notes
n = notes['th.soup']
n['title'] = "The lock-free process relation $L^{N,W}_{\\beta}$"
n['meaning'] = ("$P \\in L^{N,W}_{\\beta}\\llbracket\\Sigma \\vdash T\\rrbracket$ holds when there are a numbering of the threads of $P$, an ownership map $K$ and a world $W' \\sqsupseteq W$ that fit $P$ and $\\Sigma$. Each thread is then in the lock-free term relation at the ordinal index $\\beta$ at the ends $K$ gives it.Ownership, points, counters and tickets are those that $K$ records.")
n['why'] = "The lock-free judgment reads $P$ in this relation at each index, and the existential property gives one numbering, map and world for each index."
n['signature'] = "L^{N,W}_{\\beta}\\llbracket\\Sigma \\vdash T\\rrbracket \\subseteq \\mathsf{Proc}"
n = notes['sp.state']
n['title'] = "Witnesses $P(\\cdot)$, $K$, $W'$"
n['meaning'] = "A numbering of the threads of $P$, written $P(t)$ for the thread with number $t$, an ownership map $K$ and the world $W'$ of the run so far, chosen at each index."
n['example'] = "$P(0) = e$, $K(c^{+}) = (0, x, 2, 3)$ and $W' = W$."
n['signature'] = "\\exists P(\\cdot) : \\mathbb{N} \\rightharpoonup \\mathsf{Expr},\\ K \\in \\mathsf{Own},\\ W' \\in \\mathsf{World}"
n['args'] = [{"name": "P(\\cdot)", "meaning": "the numbering of the threads of $P$"},
             {"name": "K", "meaning": "the ownership map"},
             {"name": "W'", "meaning": "the world of the run so far"}]
n = notes['sp.world']
n['title'] = "$W \\sqsubseteq W'$"
n['meaning'] = "The world $W'$ of the process extends the ranked world $W$ the relation is read at."
n['breaks'] = "Asking $W' = W$ would make each component start at the world of the composite, which only a common ranked world of both sides provides."
n['example'] = "$W' = W \\oplus (a, \\varrho_a)$ after one creation at the fresh base $a$."
n['signature'] = "W \\sqsubseteq W'"
n['args'] = [{"name": "W", "meaning": "the ranked world the relation is read at"},
             {"name": "W'", "meaning": "the world of the process"}]
n['why'] = n['why'].replace("grows $W_a$", "grows $W'$")
n = notes['sp.rel']
n['title'] = "Each thread in the lock-free term relation, part $E$"
n['meaning'] = "$\\forall t.\\ P(t) = e \\Rightarrow e \\in E[\\kappa_L]^{W'}_\\beta\\llbracket \\Delta^{E}_t \\vdash U_t\\rrbracket^{\\varnothing}$, where $\\Delta^{E}_t$ maps the ends that $K$ gives $t$ to their types."
n['example'] = "$P(0) \\in E[\\kappa_L]^{W'}_\\beta\\llbracket \\Delta^{E}_0 \\vdash T\\rrbracket^{\\varnothing}$."
n['signature'] = "\\forall t, e.\\ P(t) = e \\Rightarrow e \\in E[\\kappa_L]^{W'}_{\\beta}\\llbracket \\Delta^{E}_t \\vdash U_t \\rrbracket^{\\varnothing}"
n = notes['sp.fuel']
n['title'] = "Each thread in the lock-free term relation, part $Z^N$"
n['meaning'] = "$\\forall t.\\ P(t) = e \\Rightarrow e \\in Z^N_\\beta\\llbracket \\Delta^{Z}_t \\vdash \\mathsf{thread}\\ !\\ \\infty\\rrbracket$, where $\\Delta^{Z}_t$ maps the ends that $K$ gives $t$ to their protocols, counters and tickets."
n['example'] = "$\\Delta^{Z}_0 = \\{a \\mapsto S^{2,3}\\}$."
n = notes['sp.lfsem']
n['meaning'] = "$\\forall W' \\sqsupseteq W.\\ \\mathsf{ranked}\\,W' \\Rightarrow \\forall \\beta.\\ P \\in L^{N,W'}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket$, at each ranked extension $W'$ of the world $W$ and each ordinal index $\\beta$."
n['args'] = [a for a in n['args'] if a['name'] != 'a']
n['deviations'] = [d for d in n['deviations'] if 'P_a' not in d['reason']]
n = notes['sp.exists-before-forall']
n['title'] = "$\\forall \\beta$ before the witnesses"
n['meaning'] = "The bound $N$ is a parameter of the judgment, and the numbering, the ownership map and the world of the lock-free process relation are ordinary existentials at each ordinal index $\\beta$. The creation of a channel chooses its position, facts and tickets inside O-New."
n['why'] = n['why'].replace("$\\forall \\beta.\\ \\exists a$ into $\\exists a.\\ \\forall \\beta$", "$\\forall \\beta.\\ \\exists$ into $\\exists.\\ \\forall \\beta$")
n['example'] = "$\\forall \\beta.\\ P \\in L^{N,W'}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket$ for the fixed bound $N$."
n['signature'] = "\\exists N \\in \\mathbb{N}.\\ \\forall \\beta.\\ \\exists P(\\cdot), K, W'.\\ \\ldots"
n['args'] = [a if a['name'] != 'a' else {"name": "P(\\cdot), K, W'", "meaning": "the witnesses of the lock-free process relation"} for a in n['args']]
n = notes['sp.own']
n['title'] = "Well annotated, $\\mathsf{wa}^{N}_{\\Sigma}(P, K, \\Delta)$"
n['meaning'] = n['meaning'].replace("fit the process $P_a$ of $a$ and", "fit the numbered process $P$, the ownership map $K$ and").replace("a thread of $P_a$ and is restricted in $P_a$", "a thread of $P$ and is restricted in $P$")
n['signature'] = "\\mathsf{wa}^{N}_{\\Sigma} : \\mathsf{Proc} \\times \\mathsf{Own} \\times (\\sym{type.End}{\\mathsf{End}} \\rightharpoonup (\\sym{type.STy}{\\mathsf{STy}} \\times \\sym{type.Point}{\\mathsf{Point}}) \\times (\\sym{type.STy}{\\mathsf{STy}} \\times \\mathbb{N} \\times \\mathbb{N})) \\to \\mathsf{Prop}"
n['args'] = [a if a['name'] != 'a' else {"name": "P, K", "meaning": "the numbered process and the ownership map"} for a in n['args']]
n = notes['sp.delta']
n['args'] = [a if a['name'] != 'K' else {"name": "K", "meaning": "the ownership map"} for a in n['args']]
del notes['th.qa']

for k, v in list(notes.items()):
    for fld in ('why', 'meaning'):
        if fld in v and 'annotated process' in v[fld]:
            v[fld] = (v[fld]
                      .replace("chooses an annotated process at each index", "chooses the witnesses of the lock-free process relation at each index")
                      .replace("such as the annotated process of the lock-free judgment", "such as the witnesses of the lock-free process relation")
                      .replace("fixes one annotated process that serves each index", "fixes one set of witnesses that serves each index"))
for b in blocks.values():
    for fld in ('why', 'caption'):
        if fld in b and 'annotated process' in b[fld]:
            b[fld] = (b[fld]
                      .replace("chooses an annotated process at each index", "chooses the witnesses of the lock-free process relation at each index")
                      .replace("such as the annotated process of the lock-free judgment", "such as the witnesses of the lock-free process relation"))

open(PATH, 'w').write(json.dumps(m, ensure_ascii=False, indent=1) + '\n')
print('ok')
