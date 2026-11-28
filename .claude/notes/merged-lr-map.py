"""Map edits of branch merged-lr: the relation blocks read the one relation of
relation/Relation.v (one fixpoint MRelA with a counter mode, one environment,
joint quantifiers, one index). The blocks fu, fu-obls and fv go, their
clauses are the shaded parts of v-rel, e-rel and e-obl. fu-vs becomes the
anatomy of the two instances. Run once from the repository root."""
import json
import os
import re

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
P = os.path.join(ROOT, 'docs', 'explorer', 'map.json')
m = json.load(open(P))
notes = m['notes']
blocks = {b['id']: (s, b) for s in m['sections'] for b in s['blocks']}

REL = 'relation/Relation.v'
CNT = 'relation/Counters.v'

# ---------------------------------------------------------------- v-rel
VREL = r"""\begin{array}{c}\begin{array}{c}
\dfrac{\begin{array}{c}\phantom{x}\end{array}}{\sym{V-Unit}{\ast \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \varnothing \vdash \ast \rrbracket}}}\;\textsf{V-Unit} \qquad \dfrac{\begin{array}{c}S' \mathrel{\sym{sty.seqv}{\approx}}\inmode{lf}{\,/\,\sym{sty.ssub}{\lesssim}} S\inmode{lf}{\quad \sym{V-Sess.counter}{a \leq a'}}\end{array}}{\sym{V-Sess}{o \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \sym{V-Sess.exact}{\{\sym{rel.entry}{o : \sym{ty.sess}{{S'}_x}\inmode{lf}{^{a',m}}}\}} \vdash \sym{ty.sess}{S_x}\inmode{lf}{^{a,m}} \rrbracket}}}\;\textsf{V-Sess} \\[2ex]
\dfrac{\begin{array}{c}v_1 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_1 \vdash T_1 \rrbracket}\quad v_2 \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_2 \vdash T_2 \rrbracket}\end{array}}{\sym{V-Prod}{\langle v_1, v_2\rangle \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \sym{V-Prod.split}{\Theta_1 \mathbin{\sym{ctx.tsplit}{\uplus}} \Theta_2} \vdash T_1 \otimes T_2 \rrbracket}}}\;\textsf{V-Prod} \qquad \dfrac{\begin{array}{c}v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T_i \rrbracket}\end{array}}{\sym{V-Sum}{\sym{syn.inj}{\mathsf{inj}_i}\,v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T_1 \oplus T_2 \rrbracket}}}\;\textsf{V-Sum}
\end{array}\\[3ex]\dfrac{\begin{array}{c}\sym{V-Arrow.exact}{\mathrm{dom}\,\Theta = \sym{syn.fends}{\mathsf{fends}}(e)}\quad \sym{V-Arrow.lb}{l \mathrel{\sym{ty2.le}{\preccurlyeq}} \sym{ty.heads}{\mathsf{ap}}\,\Theta}\inmode{lf}{\quad \sym{V-Arrow.floor}{\forall (o : S_y^{a',m}) \in \Theta.\ S \not\doteq \sym{sty.skip}{\mathsf{Skip}} \Rightarrow a \leq a'}} \\ \sym{V-Arrow.kripke}{\forall W' \mathrel{\sym{w.ext}{\sqsupseteq}} W},\ \sym{V-Arrow.level}{\inmodeplain{df}{\gamma < \beta}\inmode{lf}{\gamma + \kappa_{\beta} \leq \beta}},\ \sym{V-Arrow.ub}{F,\ \sym{w.rlt}{W' \vdash u \prec F}}\inmode{lf}{,\ \sym{V-Arrow.call}{\Theta_c \geq \Theta - a}},\ \Theta'. \\ w' \in \sym{th.Vrel}{V^{W'}_{\gamma}\llbracket \Theta' \vdash T \rrbracket} \ \Longrightarrow\ \sym{V-Arrow.body}{e[w'/w] \in \sym{th.Erel}{E^{W'}_{\gamma}\llbracket \inmodeplain{df}{\Theta}\inmode{lf}{\Theta_c} \cup \Theta' \vdash U\inmode{lf}{\ !\ c} \rrbracket^{F}}}\end{array}}{\lambda w.\,e \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash (T \mathrel{\sym{ty.arrow}{\multimap}}^{u}_{l}\inmode{lf}{[c]}\, U)\inmode{lf}{^{a}} \rrbracket}}\;\textsf{V-Arrow}\\[3ex]\dfrac{\begin{array}{c}\sym{V-Box.empty}{\Theta = \varnothing}\quad \sym{V-Box.noends}{\sym{syn.fends}{\mathsf{fends}}(e) = \{f\}} \\ \sym{V-Box.kripke}{\forall W' \mathrel{\sym{w.ext}{\sqsupseteq}} W},\ \sym{V-Box.inst}{\bar x,\ W' \vdash C[\bar x]},\ \sym{V-Box.hc}{\bar s}.\quad \sym{V-Box.body}{\forall \gamma, F.\ \gamma + \kappa_{\mathrm{force}} \leq \beta \land u[\bar x] \prec F \Rightarrow e[!(f = e)/f] \in \sym{th.Erel}{E^{W'}_{\gamma}\llbracket \varnothing \vdash U[\bar s][\bar x]\inmode{lf}{\ !\ c} \rrbracket^{F}}}\end{array}}{!(f = e) \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \varnothing \vdash \Box(\forall\bar\iota\,\bar \alpha.\,C.\ \ast \mathrel{\sym{ty.arrow}{\multimap}}^{u}\inmode{lf}{[c]}\, U) \rrbracket}}\;\textsf{V-Box}\\[3ex]\dfrac{\begin{array}{c}\sym{V-Ex.lb}{l \mathrel{\sym{ty2.le}{\preccurlyeq}} \sym{ty.heads}{\mathsf{ap}}\,\Theta}\quad \sym{V-Ex.witness}{W \vdash C[\bar x]}\quad v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash T[\bar x] \rrbracket}\end{array}}{v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta \vdash \exists^{l}\bar\iota.\,C.\,T \rrbracket}}\;\textsf{V-Ex}\end{array}"""

# ---------------------------------------------------------------- e-rel
EREL = r"""\begin{array}{c}\dfrac{\begin{array}{l}\sym{E.kripke}{\forall W' \mathrel{\sym{w.ext}{\sqsupseteq}} W}. \\ \quad \sym{E.stop}{(\mathsf{stop})\ \sym{sr.irred}{\mathsf{irred}}\,e \Rightarrow e \in \sym{th.Vrel}{V^{W'}_{\beta}\llbracket \Theta \vdash T \rrbracket}} \\ \quad \sym{E.ready}{(\mathsf{ready})\ \neg\mathsf{irred}\,e \Rightarrow \sym{sr.ready}{\mathsf{ready}_{W'}(\Theta \mid F, e)}} \\ \quad \sym{E.step}{(\mathsf{step})\ \forall \ell, e'.\ e \xrightarrow{\ell} e' \Rightarrow \sym{sr.obl}{\mathsf{Obl}_\ell(e')}}\end{array}}{e \in \sym{th.Erel}{E^{W}_{\beta}\llbracket \Theta \vdash T\inmode{lf}{\ !\ \sym{rel.cost}{\varepsilon}} \rrbracket^{F}}}\;\textsf{E}\\[3ex]\sym{rel.atcost}{e'\ \mathsf{at}}\ \Theta'\inmode{lf}{\ !\ \varepsilon'} \iff \begin{cases} \sym{rel.lfp}{X(W, \Theta', T, F, e')} & c = 0 \\ \forall \gamma.\ \gamma + c \leq \beta \Rightarrow e' \in \sym{th.Erel}{E^{W}_{\gamma}\llbracket \Theta' \vdash T\inmode{lf}{\ !\ \varepsilon'} \rrbracket^{F}} & c > 0 \end{cases} \qquad c = \inmodeplain{df}{\sym{ct.DF}{\kappa_{DF}}(\ell)}\inmode{lf}{\sym{ct.table}{\kappa}(\ell)}\inmodeplain{lf}{\\[2ex]}\inmode{lf}{\sym{rel.spare}{\mathsf{spare}(\Theta, \varepsilon) \iff 1 \leq \varepsilon \land \forall (o : S_x^{a,m}) \in \Theta.\ S \not\doteq \sym{sty.skip}{\mathsf{Skip}} \Rightarrow 1 \leq a}}\end{array}"""

# ---------------------------------------------------------------- e-obl
LOW = r"\sym{rel.lower}{-1}"
EOBL = (r"""\begin{array}{c}\begin{array}{c}
\dfrac{\begin{array}{c}\sym{rel.atcost}{e'\ \mathsf{at}}\ \Theta\inmode{lf}{\ !\ \varepsilon}\end{array}}{\sym{O-Beta}{\sym{sr.obl}{\mathsf{Obl}_{\beta}(e')}}}\;\textsf{O-Beta} \qquad \dfrac{\begin{array}{c}\inmode{lf}{\sym{O-Force.spare}{\sym{rel.spare}{\mathsf{spare}}(\Theta, \varepsilon)}\quad }\sym{rel.atcost}{e'\ \mathsf{at}}\ \Theta\inmode{lf}{""" + LOW + r"""\ !\ \varepsilon """ + LOW + r"""}\end{array}}{\sym{O-Force}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{force}}(e')}}}\;\textsf{O-Force} \\[2ex] \dfrac{\begin{array}{c}\sym{O-Spawn.split}{\Theta = \Theta_M \mathbin{\sym{ctx.tsplit}{\uplus}} \Theta_r}\quad \sym{O-Spawn.thunk}{v \in \sym{th.Vrel}{V^{W}_{\beta}\llbracket \Theta_M \vdash (\ast \mathrel{\sym{ty.arrow}{\multimap}}^{\sym{ty.ubound}{\top}}_{\bot}\inmode{lf}{[\infty]}\, \ast)\inmode{lf}{^{0}} \rrbracket}}\quad \sym{rel.atcost}{e'\ \mathsf{at}}\ \Theta_r\inmode{lf}{\ !\ \varepsilon}\end{array}}{\sym{O-Spawn}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{spawn}\,v}(e')}}}\;\textsf{O-Spawn} \\[2ex]
\dfrac{\begin{array}{c}\sym{O-New.cfresh}{c^{\pm} \notin \mathrm{dom}\,\Theta} \\ \sym{O-New.grow}{\exists S, \pi, W'\inmode{lf}{, m_1, m_2}.\ W \sym{w.ext}{\sqsubseteq} W'}\inmode{lf}{,\ \sym{O-New.tickets}{m_1 + m_2 \leq N}},\ \sym{rel.atcost}{e'\ \mathsf{at}}_{W'}\ \sym{O-New.dual}{\Theta[c^{+} \mapsto S_{\pi}\inmode{lf}{^{m_1,m_1}},\ c^{-} \mapsto \overline{S}_{\overline{\pi}}\inmode{lf}{^{m_2,m_2}}]}\inmode{lf}{\ !\ \varepsilon}\end{array}}{\sym{O-New}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{new}\,c}(e')}}}\;\textsf{O-New}
\end{array}\\[3ex]\begin{array}{c}
\dfrac{\begin{array}{c}\sym{sr.head}{\Theta(o) \doteq (\sym{sty.send}{!(\bar\iota.\ U)}.S)_{x}\inmode{lf}{^{a,m}}}\inmode{lf}{\quad \sym{rel.spare}{\mathsf{spare}}(\Theta \setminus o, \varepsilon)}\quad \sym{O-Send.split}{\Theta \setminus o = \Theta_M \mathbin{\sym{ctx.tsplit}{\uplus}} \Theta_r} \\ \sym{O-Send.payload}{\forall \gamma.\ \gamma + \kappa(\mathsf{send}) \leq \beta \Rightarrow w \in \sym{th.Vrel}{V^{W}_{\gamma}\llbracket \Theta_M\inmode{lf}{""" + LOW + r"""} \vdash \sym{ty.payload-at}{U[x\cdot\bar\imath]} \rrbracket}}\quad \sym{rel.atcost}{e'\ \mathsf{at}}\ \sym{O-Send.shift}{\inmodeplain{df}{\Theta_r[o \mapsto \sym{ty.sess}{S_{x}^{+}}]}\inmode{lf}{\Theta_r""" + LOW + r""",\ o : \sym{ty.sess}{S_{x^{+}}^{m,m}}}}\inmode{lf}{\ !\ \varepsilon """ + LOW + r"""}\end{array}}{\sym{O-Send}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{send}\,o\,w}(e')}}}\;\textsf{O-Send} \\[2ex]
\dfrac{\begin{array}{c}\sym{sr.head}{\Theta(o) \doteq (\sym{sty.recv}{?(\bar\iota.\ U)}.S)_{x}\inmode{lf}{^{a,m}}}\inmode{lf}{\quad \sym{rel.spare}{\mathsf{spare}}(\Theta \setminus o, \varepsilon)} \\ \sym{O-Recv.forall}{\forall \gamma, \Theta_{in}.\ \gamma + \kappa(\mathsf{recv}) \leq \beta,\ \Theta_{in} \mathbin{\#} \Theta,\ w \in \sym{th.Vrel}{V^{W}_{\gamma}\llbracket \Theta_{in} \vdash \sym{ty.payload-at}{U[x\cdot\bar\imath]} \rrbracket}} \ \Longrightarrow\ \sym{O-Recv.level}{e' \in \sym{th.Erel}{E^{W}_{\gamma}\llbracket \inmodeplain{df}{\Theta[o \mapsto \sym{ty.sess}{S_{x}^{+}}]}\inmode{lf}{(\Theta \setminus o)""" + LOW + r""",\ o : \sym{ty.sess}{S_{x^{+}}^{m,m}}} \cup \Theta_{in} \vdash T\inmode{lf}{\ !\ \varepsilon """ + LOW + r"""} \rrbracket^{F}}}\end{array}}{\sym{O-Recv}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{recv}\,o\,w}(e')}}}\;\textsf{O-Recv}
\end{array}\\[3ex]\begin{array}{c}
\dfrac{\begin{array}{c}\sym{sr.head}{\Theta(o) \doteq \sym{sty.close}{\mathsf{Close}}_{x}\inmode{lf}{^{a,m}}}\inmode{lf}{\quad \sym{rel.spare}{\mathsf{spare}}(\Theta \setminus o, \varepsilon)}\quad \sym{rel.atcost}{e'\ \mathsf{at}}\ \inmodeplain{df}{\Theta \setminus o}\inmode{lf}{(\Theta \setminus o)""" + LOW + r"""\ !\ \varepsilon """ + LOW + r"""}\end{array}}{\sym{O-Close}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{close}\,o}(e')}}}\;\textsf{O-Close} \\[2ex] \dfrac{\begin{array}{c}\sym{O-Link.distinct}{o_1 \neq o_2}\quad \sym{O-Link.dual}{\Theta(o_1) = \sym{ty.sess}{S_x}\inmode{lf}{^{a_1,m_1}},\ \Theta(o_2) = \sym{ty.sess}{{S'}_{\overline{x}}}\inmode{lf}{^{a_2,m_2}},\ S' \mathrel{\sym{sty.seqv}{\approx}} \overline{S}}\inmode{lf}{\,/\,S \mathrel{\sym{sty.ssub}{\lesssim}} \overline{S'}} \\ \inmode{lf}{\sym{O-Link.ticket}{a_1 + m_2 > N,\ a_2 + m_1 > N}\quad }\sym{rel.atcost}{e'\ \mathsf{at}}\ \Theta \setminus \{o_1, o_2\}\inmode{lf}{\ !\ \varepsilon}\end{array}}{\sym{O-Link}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{link}\,o_1\,o_2}(e')}}}\;\textsf{O-Link} \\[2ex]
\dfrac{\begin{array}{c}\sym{sr.head}{\Theta(o) \doteq (\sym{sty.plus}{\oplus(S_1,S_2)})_{x}\inmode{lf}{^{a,m}}}\inmode{lf}{\quad \sym{rel.spare}{\mathsf{spare}}(\Theta \setminus o, \varepsilon)} \\ \sym{rel.atcost}{e'\ \mathsf{at}}\ \inmodeplain{df}{\Theta[o \mapsto (S_i)_{\sym{pt.sel}{\overline{x\cdot\kappa_i}}}]}\inmode{lf}{(\Theta \setminus o)""" + LOW + r""",\ o : (S_i)_{\sym{pt.sel}{\overline{x\cdot\kappa_i}}}^{m,m}\ !\ \varepsilon """ + LOW + r"""}\end{array}}{\sym{O-Select}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{select}_i\,o}(e')}}}\;\textsf{O-Select} \qquad \dfrac{\begin{array}{c}\sym{sr.head}{\Theta(o) \doteq (\sym{sty.with}{\&(S_1,S_2)})_{x}\inmode{lf}{^{a,m}}}\inmode{lf}{\quad \sym{rel.spare}{\mathsf{spare}}(\Theta \setminus o, \varepsilon)} \\ \sym{rel.atcost}{e'\ \mathsf{at}}\ \inmodeplain{df}{\Theta[o \mapsto (S_i)_{\sym{pt.bra}{x\cdot\kappa_i}}]}\inmode{lf}{(\Theta \setminus o)""" + LOW + r""",\ o : (S_i)_{\sym{pt.bra}{x\cdot\kappa_i}}^{m,m}\ !\ \varepsilon """ + LOW + r"""}\end{array}}{\sym{O-Branch}{\sym{sr.obl}{\mathsf{Obl}_{\mathsf{branch}_i\,o}(e')}}}\;\textsf{O-Branch}
\end{array}\end{array}""")


def setb(bid, **kw):
    b = blocks[bid][1]
    for k, v in kw.items():
        if v is None:
            b.pop(k, None)
        else:
            b[k] = v


setb('v-rel',
     formula=VREL,
     caption=r"""Each rule is one clause of $V$ at a type of [[ty-grammar]], by recursion on the ordinal index and, within a level, on the type, the measure $\sym{rel.vsize}{(\beta, \sym{sr.size}{\mathsf{size}}\,T)}$. $\Theta$ maps exactly the ends the [[syn-values|value]] owns, $\mathrm{dom}\,\Theta = \mathsf{fends}(v)$ of [[syn-fends]]. An end is related at a session type [[ty-equiv|up to $\approx$]]. A closure is safe when its body is safe in each larger world of [[w-ext]], at each lower level, for each argument $w'$ and each future of the caller above $u$. This is the semantic form of [[r-fun|E-Abs]]. A thunk, the closure that [[r-threads|$\mathsf{spawn}$]] runs, is read at the empty future. A box owns no end, and it is safe when its unrolled body is safe at each instance, as [[r-boxes|E-Force]] may pick, at each level a force below. An existential value is a value of the body at witness points whose facts hold, as [[r-ex|E-Pack]] states.\inmode{lf}{ The shaded parts belong to the lock-free instance at the bound $N$. An entry $o : S_x^{a,m}$ has a credit $a$, a lower bound on the counter of $o$, and its tickets $m$, as in a typing context. $\Theta_c \geq \Theta - a$ keeps the ends, points, session types and tickets of $\Theta$ with each credit at least its credit in $\Theta$ minus $a$. $V$ and $E$ are one relation, read in both instances with one quantifier over the argument.}""",
     source=[{"file": REL, "names": ["MVbody", "MVarr", "MVtop", "MRelA", "Vm", "Vm_lolli_iff", "Vm_box_iff", "Vm_ex_iff", "Vrel", "Vrel_box_iff", "Vrel_ex_iff", "tsize"]},
             {"file": REL, "names": ["MVbody"], "qualifier": "TBox"},
             {"file": REL, "names": ["MVbody"], "qualifier": "TEx"},
             {"file": "relation/Ord.v", "names": ["osfix"]},
             {"file": "relation/MMono.v", "names": ["Em_cle", "Em_credits"]}],
     usedIn=["e-rel", "p-rel", "r-fun", "r-boxes", "r-ex"],
     deviations=[
         {"kind": "simplified", "part": "o : S_x^{a,m}", "reason": "The Rocq environment `menv` gives each end its session type, point, exact counter and tickets, and the clauses read the exact counter. The map reads the counter entry as a credit, a lower bound. The relation is upward closed in the counters and the cost bound (`Em_cle`, `Vm_cle`), so a premise at counters equal to the credits gives each larger counter (`Em_credits`).", "names": ["menv", "Em_cle", "Vm_cle", "Em_credits"]},
         {"kind": "omitted", "part": "deadlock-free instance", "reason": "The deadlock-free relation is mode `None` of one fixpoint at counters and tickets $\\infty$ (`Vrel` at `mlift`). It reads only the session types and points (`mproj`, `mnone_indep`).", "names": ["Vrel", "mlift", "mproj", "mnone_indep"]},
         {"kind": "omitted", "part": "\\bar s", "reason": "V-Box asks of each instance $\\bar s$ `Forall contractive`, `Forall sscoped` and, in the lock-free instance, `sinsts N`. The map leaves them to the convention on implicit premises.", "names": ["sinsts", "contractive", "sscoped"]}])

setb('e-rel',
     formula=EREL,
     caption=r"""A term in $E$ is a [[syn-values|value]] in [[v-rel|$V$]] when it is irreducible and [[rd|ready]] when it is reducible. Each of its steps meets its [[e-obl|obligation]]. This holds at each index, $0$ included, and in each larger world of [[w-ext]]. After a step of cost $c > 0$ from [[ct-costs]] at the ordinal index $\beta$ the successor is read at each $\gamma$ with $\gamma + c \leq \beta$, and after a free step at $\beta$ itself. At a limit index this is each smaller index. The three rows of [[sr-reading]] say the same in words. At a fixed index the rule is read inductively, so $E_\beta$ is the least relation closed under the rule. This matters only for the steps of cost $0$, whose successor is read at $\beta$ itself.\inmode{lf}{ In the lock-free instance the term has a cost bound $\varepsilon$, the actions and forces left before it returns, and its successor is read at one index with one premise. $\mathsf{spare}(\Theta, \varepsilon)$ says that the ends of $\Theta$ with $S \not\doteq \mathsf{Skip}$ and the cost bound have at least one unit left.}""",
     source=[{"file": REL, "names": ["MEbody", "MEind", "MEsteps", "mat_cost_E", "mat_cost_V", "Em", "Em_iff", "Em_ind", "Erel", "Erel_iff", "Ebody", "at_cost_E", "at_cost_V", "at_cost_P"]},
             {"file": CNT, "names": ["fspare", "cact", "idle_at"]}],
     deviations=[
         {"kind": "renamed", "part": "\\varepsilon", "reason": "The Rocq calls the cost bound the frame `d` of `Em`, a value in $\\mathbb{N} \\cup \\{\\infty\\}$.", "names": ["Em"]},
         {"kind": "simplified", "part": "\\mathsf{spare}", "reason": "`cact` asks of an action on o that o is held and `idle_at` fails, and `fspare` of each other end and `1 ≤ d`. The map writes $\\mathsf{spare}(\\Theta \\setminus o, \\varepsilon)$ and leaves the rest to $\\Theta(o) \\doteq$ the action type. The Rocq name of $S \\doteq \\mathsf{Skip}$ is `idle`.", "names": ["cact", "fspare", "idle_at", "idle"]}])

setb('e-obl',
     formula=EOBL,
     caption=r"""Each step $e \xrightarrow{\ell} e'$ of a term holding $\Theta$ must meet $\mathsf{Obl}_\ell(e')$, and the successor is read at the lower indices the cost of [[ct-costs]] allows, as [[e-rel]] states. A $\beta$ step and a force keep the ends. A [[r-threads|spawn]] gives the child exactly the ends of its thunk, and a [[r-new|creation]] adds two dual ends at a fresh base or at a field. A send gives away exactly the ends of its payload, $\\mathsf{fends}$ of [[syn-fends]], instantiated as in [[ty-payload]], read at the cost of the send. A receive is safe for each environment of the value it receives. A close removes the end, a choice moves it to the field of the branch, and a link removes two dual ends. These are the semantic counterparts of the [[r-act|action rules]]. A creation places $c^{+}$ at a position $\pi$, and a message has a payload value $w$.\inmode{lf}{ In the lock-free instance each step of cost $1$ lowers the credits of the ends it does not act on and the cost bound by one, written $\Theta - 1$ and $\varepsilon - 1$. It asks $\mathsf{spare}$ first, so the lowering is defined. The end it acts on gets its tickets back as credit. A creation picks the tickets of its two ends with the session type, and a link asks each credit to exceed $N$ minus the tickets of the other end.}""",
     source=[{"file": REL, "names": ["mo_beta", "mo_force", "mo_new", "mo_spawn", "mo_send", "mo_recv", "mo_close", "mo_select", "mo_branch", "mo_link", "MEobl", "mnew", "mtick", "o_beta", "o_new", "o_spawn", "new_env", "o_send", "o_recv", "o_close", "o_select", "o_branch", "o_link"]},
             {"file": CNT, "names": ["plink", "lok", "fspare", "cact"]}],
     deviations=[
         {"kind": "notation", "part": "\\Theta - 1", "reason": "$\\Theta - 1$ is `mtick`, which lowers each counter by one with truncation at 0, after `fspare` asked each end with $S \\not\\doteq \\mathsf{Skip}$ for a counter of at least 1. The end acted on is reset to its tickets by an insert of `(fm.2, fm.2)`.", "names": ["mtick", "fspare"]},
         {"kind": "simplified", "part": "O-Link", "reason": "`plink` asks $S \\lesssim \\overline{S'}$ for the two linked ends in either order, the map writes the order of $o_1, o_2$.", "names": ["plink"]},
         {"kind": "simplified", "part": "O-Spawn", "reason": "`mo_spawn` reads the thunk through `MVarr` at credit 0, frame $\\infty$, upper point $\\top$ and lower point $\\bot$, which is V-Arrow at that type.", "names": ["mo_spawn", "MVarr"]},
         {"kind": "simplified", "part": "O-Send", "reason": "`mat_cost_V` reads the payload at each level $\\gamma < \\beta$ with $\\gamma + \\kappa(\\mathsf{send}) \\leq \\beta$ or $\\gamma = 0$, and at $\\beta$ when the send is free. The level 0 is the truncated level of finite indices.", "names": ["mat_cost_V"]}])

# fu-vs: anatomy of the two instances
setb('fu-vs',
     title="The two instances of the relation",
     caption=r"""$V$ and $E$ are one relation with a mode. The deadlock-free instance has no shaded part. The lock-free instance at a bound $N$ adds credits, tickets and the cost bound in the clauses of [[e-rel]], [[e-obl]] and [[v-rel]], read at the index use of $E$. A receive and a closure argument quantify once, over the values of the one relation. A creation picks session type, point, world and tickets by one existential. The [[soup|lock-free process relation]] reads each thread in the lock-free instance.""",
     why=r"""The relation makes a stuck thread ready, and the credits bound how often the thread holding a dual end acts on other ends first. Lock freedom needs both, and one relation states both.""",
     source=[{"file": REL, "names": ["MRelA", "marg", "mk_marg", "Vm", "Em", "Vrel", "Erel", "mnone_indep", "Vm_none", "Em_none", "MEsteps_none_iff"]},
             {"file": "relation/MBind.v", "names": ["Em_bind"]},
             {"file": "relation/MRename.v", "names": ["Em_rename"]},
             {"file": "relation/MMono.v", "names": ["Em_cle"]},
             {"file": "soup/Soup.v", "names": ["Soup"]}],
     usedIn=["soup"],
     table={"header": ["", "deadlock free", "lock free"], "rows": [
         {"label": "a term", "cells": [{"formula": "e \\in \\sym{th.Erel}{E^{W}_{\\beta}\\llbracket \\Theta \\vdash T \\rrbracket^{F}}"}, {"formula": "e \\in \\sym{th.Erel}{E[\\kappa_L]^{W}_{\\beta}\\llbracket \\Theta \\vdash T\\ !\\ \\varepsilon \\rrbracket^{F}}"}]},
         {"label": "an end", "cells": [{"text": "$o : S_x$ in $\\Theta$"}, {"text": "$o : S_x^{a,m}$ in $\\Theta$"}]},
         {"label": "a step $e \\xrightarrow{\\ell} e'$", "cells": [{"text": "$\\sym{sr.obl}{\\mathsf{Obl}_\\ell(e')}$ at the cost of $\\kappa_{DF}$"}, {"text": "$\\sym{sr.obl}{\\mathsf{Obl}_\\ell(e')}$ at the cost of $\\kappa_L$, with $\\mathsf{spare}$ and the lowering"}]},
         {"label": "a receive", "cells": [{"text": "each value in $V$"}, {"text": "each value in $V$ of the same instance"}]}]},
     deviations=[{"kind": "other", "part": "one fixed point", "reason": "`MRelA` is one `osfix` over `marg`, whose value and term arguments have the mode `cm : option fuel`. Mode `None` is the relation of deadlock freedom and of liveness, mode `Some N` the lock-free one. `MEsteps_none_iff` and `mnone_indep` show that mode `None` reads only the session types and points, so the counter-free clauses `Ebody` and `Erel_iff` keep their statements.", "names": ["MRelA", "marg", "mnone_indep", "MEsteps_none_iff", "Ebody", "Erel_iff"]}])

# soup
sb = blocks['soup'][1]
sb['caption'] = r"""A process $P$ is in the lock-free process relation at the ordinal index $\beta$ when a numbering of its threads, an ownership map $K$, session types $A$ and a world $W' \sqsupseteq W$ fit together. Each thread is then in the [[e-rel|lock-free term relation]] at the ends $K$ gives it, at their session types in $A$, with their counters as credits and their tickets, at cost bound $\infty$. $K$ gives each held end its owner, point, counter and tickets. $\mathsf{wa}$ asks them to fit $P$ and $\Sigma$, and it bounds the tickets by $N$ of the [[t-lf-counters|counters block]]. The lock-free relation replaces the [[p-rel|process relation]] by this condition on the whole configuration, and [[fu-vs]] compares the two instances of the term relation."""
sb['source'] = [{"file": "soup/State.v", "names": ["hold", "lfstate", "soup_gen", "soup_consistent", "kres", "ctrs", "kenv"]}, {"file": "soup/Soup.v", "names": ["soup_inv", "Soup", "SoupK", "soup_invk"]}]
sb['usedIn'] = ["sj-all", "th-adeq"]
sb['table'] = {"align": "rcll", "rows": [
    {"cells": [{"formula": "\\sym{sp.hold}{K(o) = (t, x, f, m)}"}]},
    {"cells": [{"formula": "P \\in \\sym{th.soup}{L^{N,W}_\\beta\\llbracket\\Sigma \\vdash T\\rrbracket}"}, {"formula": "\\iff"}, {"formula": "\\sym{sp.state}{\\exists P(\\cdot), K, W'}.\\ \\sym{sp.world}{W \\sqsubseteq W'} \\land \\sym{sp.tfree}{\\sym{ty.tfree}{\\mathsf{tfree}}\\,T} \\land \\sym{sp.exists}{\\exists \\sym{sp.delta}{A : K},\\ U}.\\ \\sym{sp.own}{\\mathsf{wa}^{N}_{\\Sigma}(P, K, A)} \\land \\forall t.\\ P(t) = e \\Rightarrow"}, {"text": ""}]},
    {"cells": [{"text": ""}, {"text": ""}, {"formula": "\\quad \\sym{sp.rel}{e \\in \\sym{th.Erel}{E[\\kappa_L]^{W'}_\\beta\\llbracket \\Theta_t \\vdash U_t\\ !\\ \\infty\\rrbracket^{\\varnothing}}}"}, {"text": "the lock-free term relation at the ends of $t$"}]},
    {"cells": [{"formula": "\\sym{sp.delta}{A : K}"}, {"formula": "\\iff"}, {"formula": "\\sym{sp.delta}{\\mathrm{dom}\\,A = \\mathrm{dom}\\,K \\land (K(o) = (t, x, f, m) \\Rightarrow A(o) = S_x)}"}, {"formula": "\\sym{sp.ty}{U_t \\in \\{T, \\ast\\}}"}]},
    {"cells": [{"formula": "\\sym{sp.delta}{\\Theta_t}"}, {"text": ""}, {"text": "the entries $o : S_x^{f,m}$ for the ends that $K$ gives $t$, with $A(o) = S_x$"}]}]}
sb['deviations'] = [
    {"kind": "merged", "part": "\\Theta_t", "reason": "The Rocq builds the thread environment `kenv A K t` from the session types and points of `A` and the counters and tickets of `K` (`ctrs`, `kres`). `sp_pts` gives `A` the points of `K`.", "names": ["kenv", "sp_pts", "ctrs", "kres"]},
    {"kind": "simplified", "part": "\\mathsf{wa}", "reason": "$\\mathsf{wa}$ names the other conjuncts of `soup_consistent`, the fields `sp_owner` to `sp_sigcap` of `soup_gen`. Its note lists each conjunct.", "names": ["soup_consistent", "soup_gen"]},
    {"kind": "notation", "part": "\\exists P(\\cdot), K, W'", "reason": "The Rocq packs the numbered configuration, `K` and the world into one state `a : lfstate` and states `erase (s_q a) = p` in `lf_semk`. The map writes the state as the three witnesses of the relation and $P(t)$ for the thread with number $t$.", "names": ["lfstate", "s_q", "s_K", "s_W", "erase", "lf_semk"]}]

# th-terms
tb = blocks['th-terms'][1]
tb['formula'] = r"""\begin{array}{l}\sym{th.fundamental}{\begin{array}{l}\sym{w.wf}{\mathsf{world\_wf}}\,W \land \varnothing ; \Delta \mathrel{\sym{tp.vdash}{\vdash}}^{F}_{W} t : T \land W \mathrel{\sym{w.ext}{\sqsubseteq}} W' \land \sym{w.acyc}{\mathsf{cons}}\,W'\inmode{lf}{ \land \sym{w.strict}{\mathsf{strict}}\,W'} \\ \quad\Longrightarrow\ \Delta \mathrel{\sym{sj.term}{\vDash}}^{F}_{W'} t : T\end{array}}\inmodeplain{lf}{ \\[1.5ex] }\inmode{lf}{\sym{th.lf-thread}{\begin{array}{l}\sym{w.wf}{\mathsf{world\_wf}}\,W \land \varnothing ; \Delta \mathrel{\sym{tp.vdash}{\vdash}}^{\varnothing}_{W,N} t : T\ !\ \varepsilon \land N \in \mathbb{N} \land W' \models W \\ \quad\Longrightarrow\ \forall \beta.\ t \in \sym{th.Erel}{E[\kappa_L]^{W'}_{\beta}\llbracket \Delta^{\top} \vdash T\ !\ \infty \rrbracket^{\varnothing}}\end{array}}}\end{array}"""
tb['caption'] = r"""A typed term is in the semantic term judgment of [[sj-all]] at each consistent extension of its world. The proof is one induction on the derivation. \inmode{lf}{A thread typed at a finite bound, holding only ends $\Delta$, is in the lock-free term relation at each world that models its own, with $\Delta^{\top}$ putting the credit of each end at its tickets. Its proof is the same induction for the lock-free instance, reading the annotations of [[ty-ann]].}"""
tb['source'] = [{"file": "static/Fundamental.v", "names": ["typed_sem", "fundamental", "live_fundamental_ranked"]}, {"file": "relation/MFund.v", "names": ["typed_msem", "lf_thread", "tkm"]}]

# sr-reading rows of the old counter component
def fix_sr(rows):
    for r in rows:
        if isinstance(r, dict) and 'sr.FE' in r.get('formula', ''):
            r['formula'] = "\\sym{th.Erel}{e \\in E[\\kappa_L]^{W}_{\\beta}\\llbracket \\Theta \\vdash T\\ !\\ \\varepsilon \\rrbracket^{F}}"
            r['text'] = "the term $e$, holding $\\Theta$ with credits and tickets, is safe and returns within $\\varepsilon$ actions and forces"
        if isinstance(r, dict) and 'both components of' in r.get('text', ''):
            r['text'] = "each thread of $a$ is in $E[\\kappa_L]$, under one ownership map"
        for v in (r.values() if isinstance(r, dict) else r):
            if isinstance(v, (list, dict)):
                fix_sr(v if isinstance(v, list) else [v])
fix_sr([blocks['sr-reading'][1]])

# drop fu, fu-obls, fv
for bid in ['fu', 'fu-obls', 'fv']:
    s, b = blocks[bid]
    s['blocks'] = [x for x in s['blocks'] if x['id'] != bid]

# ---------------------------------------------------------------- notes
def note(key, **kw):
    notes[key] = kw


note('rel.entry', title=r"An entry $o : S_x\inmode{lf}{^{a,m}}$",
     meaning=r"The end $o$ is owned at the session type $S$ and the point $x$.\inmode{lf}{ In the lock-free instance it has a credit $a$, a lower bound on its counter, and its tickets $m$, as in a typing context.}",
     why=r"\inmode{lf}{The relation is upward closed in the counters, so a clause reads a lower bound.}",
     breaks="Nothing. It is a definition.",
     example=r"$c^{+} : S_{\rho}\inmode{lf}{^{1,2}}$.",
     signature=r"o : S_x\inmode{lf}{^{a,m}}",
     args=[{"name": "S", "meaning": "the session type of the end"}, {"name": "x", "meaning": "the point of the end"}, {"name": "a", "meaning": "the credit, a lower bound on the counter", "modes": ["lf"]}, {"name": "m", "meaning": "the tickets", "modes": ["lf"]}],
     source=[{"file": REL, "names": ["menv", "mproj", "mctr"]}, {"file": "relation/MMono.v", "names": ["Em_cle"]}])
note('rel.cost', title=r"The cost bound $\varepsilon$",
     meaning=r"The actions and forces the term may take before it returns.",
     why=r"It is the cost of the typing judgment read at run time.",
     breaks="A term that acts more often than its cost bound has no credit left for the ends it holds.",
     example=r"$\mathsf{close}\,o$ at cost bound $1$.",
     signature=r"\varepsilon \in \mathbb{N} \cup \{\infty\}",
     args=[],
     source=[{"file": REL, "names": ["Em"]}])
note('rel.spare', title=r"$\mathsf{spare}(\Theta, \varepsilon)$",
     meaning=r"The cost bound is at least $1$ and each end of $\Theta$ with $S \not\doteq \mathsf{Skip}$ has credit at least $1$.",
     why=r"A step of cost $1$ lowers them by one, and this premise makes the lowering defined. An end with $S \doteq \mathsf{Skip}$ has no action left and needs no unit.",
     breaks=r"[[rx-postpone|Postponement]] lowers the credit of an end past $0$.",
     example=r"$\mathsf{spare}(\{a : S^{1,2},\ b : \mathsf{Skip}^{0,2}\}, 1)$.",
     signature=r"\mathsf{spare}(\Theta, \varepsilon) \iff 1 \leq \varepsilon \land \forall (o : S_x^{a,m}) \in \Theta.\ S \not\doteq \mathsf{Skip} \Rightarrow 1 \leq a",
     args=[{"name": "\\Theta", "meaning": "the ends not acted on"}, {"name": "\\varepsilon", "meaning": "the cost bound"}],
     source=[{"file": CNT, "names": ["fspare", "cact", "idle_at"]}])
note('rel.lower', title=r"$\Theta - 1$ and $\varepsilon - 1$",
     meaning=r"Each credit of $\Theta$ and the cost bound one lower, as the partial lowering of typing.",
     why=r"A step of cost $1$ uses one unit of each end it does not act on and of the cost bound.",
     breaks="Nothing. It is a definition.",
     example=r"$\{a : S^{2,3}\} - 1 = \{a : S^{1,3}\}$.",
     signature=r"\Theta - 1,\quad \varepsilon - 1",
     args=[],
     source=[{"file": REL, "names": ["mtick"]}, {"file": CNT, "names": ["ctick", "ftick"]}])
note('O-Force', title="O-Force",
     meaning=r"A force keeps the ends and is read at the cost of a force.\inmode{lf}{ In the lock-free instance it lowers each credit and the cost bound by one.}",
     why=r"A force costs one level in each table, so a box reads its body below its level.",
     breaks="Nothing. It is a definition.",
     example=r"$\mathsf{force}\,!(f = e)$ steps to $e[!(f = e)/f]$.",
     signature=r"\mathsf{Obl}_{\mathsf{force}}(e')",
     args=[],
     source=[{"file": REL, "names": ["mo_force", "o_force"]}])
note('O-Force.spare', title=r"$\mathsf{spare}(\Theta, \varepsilon)$ at a force",
     meaning=r"The ends and the cost bound have one unit for the force.",
     why=r"A force lowers each credit.",
     breaks="Nothing. It is a definition.",
     example=r"A box forced at cost bound $0$ fails the premise.",
     signature=r"\mathsf{spare}(\Theta, \varepsilon)",
     args=[],
     source=[{"file": REL, "names": ["mo_force"]}, {"file": CNT, "names": ["fspare"]}])
note('O-New.tickets', title=r"$m_1 + m_2 \leq N$",
     meaning=r"A creation picks the tickets of its two ends with sum at most $N$, and each end starts at its tickets.",
     why=r"The ticket bound of a channel is what makes the adequacy measure fall at a link.",
     breaks="Nothing. It is a definition.",
     example=r"$m_1 = 2$, $m_2 = 2$ at $N = 4$.",
     signature=r"m_1 + m_2 \leq N",
     args=[],
     source=[{"file": REL, "names": ["mo_new", "mnew"]}, {"file": "types/Costs.v", "names": ["tsum_ok"]}])
note('O-Link.ticket', title=r"$a_1 + m_2 > N$, $a_2 + m_1 > N$",
     meaning=r"The credit of each linked end exceeds what the bound leaves the dual end of the other, as E-Link asks.",
     why=r"After the link the two dual ends form one channel whose tickets sum to at most $N$.",
     breaks=r"[[rx-relink|Relinking]] would keep the tickets of a relinked end from falling.",
     example=r"$a_1 = 3$, $m_2 = 2$ at $N = 4$.",
     signature=r"a_1 + m_2 > N \land a_2 + m_1 > N",
     args=[],
     source=[{"file": CNT, "names": ["lok"]}, {"file": REL, "names": ["mo_link"]}])
note('V-Sess.counter', title=r"$a \leq a'$",
     meaning=r"The credit of the owned end is at least the credit of the type.",
     why=r"The type states its credit as a lower bound on the counter.",
     breaks="Nothing. It is a definition.",
     example=r"$o \in V\llbracket \{o : S_x^{3,4}\} \vdash S_x^{2,4}\rrbracket$.",
     signature=r"a \leq a'",
     args=[],
     source=[{"file": REL, "names": ["MVbody"], "qualifier": "TSess"}])
note('V-Arrow.floor', title=r"Credits of the captured ends",
     meaning=r"Each captured end with $S \not\doteq \mathsf{Skip}$ has credit at least the credit $a$ of the closure.",
     why=r"The body may lower them by $a$ before it acts.",
     breaks="Nothing. It is a definition.",
     example=r"A closure at credit $1$ capturing $o : S^{2,3}$.",
     signature=r"\forall (o : S_y^{a',m}) \in \Theta.\ S \not\doteq \mathsf{Skip} \Rightarrow a \leq a'",
     args=[],
     source=[{"file": REL, "names": ["MVarr"]}, {"file": CNT, "names": ["cabove"]}])
note('V-Arrow.call', title=r"$\Theta_c \geq \Theta - a$",
     meaning=r"At the call each captured end has its session type, point and tickets of the creation and a credit at least its credit at creation minus $a$.",
     why=r"Lowering a closure by $c \leq a$ lowers $a$ and the credits by $c$ together, so the difference stays, and the body was typed at each credit minus $a$.",
     breaks="Nothing. It is a definition.",
     example=r"A closure at credit $1$ created with credit $3$ on $o$ is called with credit $2$ or more on $o$.",
     signature=r"\Theta_c \geq \Theta - a",
     args=[{"name": "\\Theta", "meaning": "the captured ends at creation"}, {"name": "\\Theta_c", "meaning": "the captured ends at the call"}, {"name": "a", "meaning": "the credit of the closure", "modes": ["lf"]}],
     source=[{"file": REL, "names": ["MVarr"]}, {"file": CNT, "names": ["ccall"]}, {"file": "relation/MSem.v", "names": ["msem_abs"]}])

# notes of the old counter blocks go
for k in list(notes):
    if re.match(r'^(F-|FV-|fu\.)', k) or k in ('sr.FV', 'sr.FE', 'sr.act', 'sr.fobl', 'sr.fvagg', 'sp.fuel'):
        del notes[k]

# remaining notes that cite removed Rocq names
NAME_MAP = {
    ('fuel/Fuel.v', 'f_act'): (CNT, 'cact'),
    ('relation/Relation.v', 'Vbody'): (REL, 'MVbody'),
    ('relation/Relation.v', 'Vtop'): (REL, 'MVtop'),
    ('relation/Relation.v', 'RelA'): (REL, 'MRelA'),
    ('relation/Relation.v', 'Eind'): (REL, 'MEind'),
    ('relation/Relation.v', 'Etop'): (REL, 'MEind'),
    ('soup/State.v', 'sp_psig'): ('soup/State.v', 'sp_sig'),
    ('soup/LFCompose.v', 'typed_live'): ('relation/MFund.v', 'lf_thread'),
}


def fix_sources(obj):
    if not isinstance(obj, dict) or 'source' not in obj:
        return
    new = []
    for src in obj['source']:
        f = src['file']
        names = []
        moved = {}
        for nm in src['names']:
            if (f, nm) in NAME_MAP:
                nf, nn = NAME_MAP[(f, nm)]
                if nf == f:
                    names.append(nn)
                else:
                    moved.setdefault(nf, []).append(nn)
            else:
                names.append(nm)
        if names:
            d = dict(src)
            d['names'] = list(dict.fromkeys(names))
            new.append(d)
        for nf, nn in moved.items():
            d = {k: v for k, v in src.items() if k not in ('file', 'names')}
            d['file'] = nf
            d['names'] = nn
            new.append(d)
    obj['source'] = new


for k, v in notes.items():
    fix_sources(v)

# the thunk, the lock-free fundamental theorem and P-Term
notes['th.lf-thread'] = {
    "title": "The lock-free thread",
    "meaning": r"A thread typed at a finite bound and holding only ends is in the lock-free term relation at each index and each world that models its own. The credit of each end is its tickets.",
    "why": r"It is the induction of the fundamental theorem for the lock-free instance, and P-Term of the lock-free judgment reads this thread.",
    "breaks": "Nothing. It is a theorem.",
    "example": r"One thread closing its end $c^{+}$.",
    "signature": r"\varnothing ; \Delta \vdash^{\varnothing}_{W,N} t : T\ !\ \varepsilon \land W' \models W \Rightarrow \forall \beta.\ t \in E[\kappa_L]^{W'}_{\beta}\llbracket \Delta^{\top} \vdash T\ !\ \infty \rrbracket^{\varnothing}",
    "args": [],
    "source": [{"file": "relation/MFund.v", "names": ["lf_thread", "typed_msem"]}]}

# lowering text in notes: positive, act, idle
def walk(o, f):
    if isinstance(o, dict):
        return {k: walk(v, f) for k, v in o.items()}
    if isinstance(o, list):
        return [walk(v, f) for v in o]
    if isinstance(o, str):
        return f(o)
    return o


def links(s):
    s = s.replace('[[fu-obls|', '[[e-obl|').replace('[[fu-obls]]', '[[e-obl]]')
    s = s.replace('[[fu|', '[[e-rel|').replace('[[fu]]', '[[e-rel]]')
    s = s.replace('[[fv|', '[[v-rel|').replace('[[fv]]', '[[v-rel]]')
    return s


m = walk(m, links)
for s in m['sections']:
    for b in s['blocks']:
        if 'usedIn' in b:
            b['usedIn'] = [x for x in b['usedIn'] if x not in ('fu', 'fu-obls', 'fv')]

# the forwarder example
for ex in m['examples']:
    if ex['id'] == 'ex-forwarder':
        ex['lead'] = r"A thread that receives closures and spawns them types in the lock-free judgment. A received closure owns the ends it mentions, by the exactness of the [[v-rel|value relation]]."
        ex['meaning'] = r"The forwarder receives a closure on $o$ and spawns the closure as a new thread. $\mathsf{dead\_thunk}\,q$ mentions the end $q$ without owning it, so it is a value of the relation at no environment without $q$ and cannot arrive on $o$. Each closure the forwarder receives therefore owns its ends, and $\mathsf{fw}$ is in the lock-free term relation at each bound."
        ex['source'] = [{"file": "examples/Forwarder.v", "names": ["dead_thunk_rejected", "fw_ptyped"]}, {"file": "relation/MFund.v", "names": ["lf_thread"]}]
        ex['x-gv-accepts'] = {"lf": {"ok": True, "N": "every", "part": "typing and the lock-free term relation of the open thread, no closed program", "rocq": "fw_ptyped, lf_thread, dead_thunk_rejected", "claim": "typed"}}

open(P, 'w', encoding='utf-8').write(json.dumps(m, indent=1, ensure_ascii=False) + '\n')
print('ok')
