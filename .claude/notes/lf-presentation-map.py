"""Lock-free presentation of 2026-12-15, the map part. Edits docs/explorer/map.json
in place by exact text replacement, never through json.dump. Run from the repo
root with python3 -I. Each replacement asserts that its anchor occurs once."""
import sys

P = 'docs/explorer/map.json'
t = open(P, encoding='utf-8').read()


def rep(old, new):
    global t
    n = t.count(old)
    assert n == 1, (n, old[:80])
    t = t.replace(old, new)


# --- block t-lf-counters: title, rows in the order of the story, caption ---
rep('"title": "Counters, fuel and tickets",', '"title": "Counters, the four ways to wait forever",')

old_rows = t[t.index('       {\n        "formula": "\\\\sym{lfi.counter}{o : S_x'):t.index('      ]\n     },\n     "caption": "Each held end $o$ has a counter')]
assert old_rows.count('"formula"') == 11, old_rows.count('"formula"')

R = []


def row(formula, text, label=None, key=None):
    s = '       {\n'
    if formula is None:
        s += '        "cells": [\n         {\n          "text": ""\n         },\n         {\n          "text": %s\n         }\n        ]' % j(text)
    else:
        s += '        "formula": %s,\n        "text": %s' % (j(formula), j(text))
    if label:
        s += ',\n        "label": %s' % j(label)
    if key:
        s += ',\n        "labelKey": %s' % j(key)
    s += '\n       }'
    R.append(s)


def j(s):
    import json
    return json.dumps(s, ensure_ascii=False)


row(r"\sym{lfi.counter}{o : S_x\inmode{lf}{^{a,m,u}} \Rightarrow a \leq \mathsf{ct}(o) \leq m}",
    r"at run time each held end $o$ has a counter $\mathsf{ct}(o)$, the actions and forces its owner may still take on other ends before it acts on $o$. An action on $o$ resets it to the tickets $m$, each other action or force of the owner lowers it by one, and an action needs $\mathsf{ct} \geq 1$ on each other end with $S \not\doteq \mathsf{Skip}$. The fuel $a$ and the tickets $m$ of the type bound it",
    'counter', 'lfi.counter')
row(r"\sym{ty.credit}{S_x\inmode{lf}{^{a}},\ (T \mathrel{\sym{ty.arrow}{\multimap}} U)\inmode{lf}{^{a}}}",
    r"a static lower bound on the counter of an end, or of the ends a closure captured. The owner of $\overline{o}$ that acts elsewhere forever lowers $\mathsf{ct}(\overline{o})$ forever, and [[rx-postpone]] shows how the fuel rejects it",
    'fuel', 'lfi.credit')
row(r"\sym{tj.eff}{e : T\ !\ \varepsilon}",
    r"the term performs at most $\varepsilon$ actions and forces before it returns. A force costs one, so a loop that holds an end costs $\infty$ ([[ex-guard-pos]], [[ex-spin]])",
    'cost', 'lfi.cost')
row(r"\sym{age.ctx}{\Delta - \varepsilon}",
    r"what is held while $e$ runs loses $\varepsilon$ of fuel, and each end with $S \not\doteq \mathsf{Skip}$ and each closure must have fuel at least $\varepsilon$ ([[t-agecap]])")
row(r"\sym{E-Send.floor}{T' - 1 \leq T[x\cdot\bar\xi]}",
    r"a sent end loses one. The owner of $\overline{o}$ that sends it on forever lowers $\mathsf{ct}(\overline{o})$ forever, and [[rx-delegate]] shows how the payload premise of [[r-act|E-Send]] rejects it",
    'send of an end', 'lfi.transfer')
row(r"\sym{ty.tickets}{S_x\inmode{lf}{^{a,m,u}},\ a \leq m}",
    r"the reset value of the counter and hence an upper bound on it, constant along the life of the end. $a \leq m$ is an invariant, kept by [[r-base|E-Chan]] and by the lowering",
    'tickets', 'lfi.tickets')
row(r"\sym{act.reset}{S_{x^{+}}\inmode{lf}{^{m,m,u}}}",
    r"an action on the end returns it with fuel $m$, the value the counter is reset to")
row(r"\sym{ann.tsum}{\mathsf{tk}(o) + \mathsf{tk}(\overline{o}) \leq \min(\mathsf{bd}(o), \mathsf{bd}(\overline{o}))}",
    r"the two ends of a channel have together at most as many tickets as the bound of each end, so the dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$",
    'bound')
row(r"\sym{E-Link.tickets}{a_1 + m_2 > u_2,\ a_2 + m_1 > u_1}",
    r"after a link the new dual end of a waiting end has a lower counter than the old one. The owner of $\overline{o}$ that links it to a fresh end forever would give the waiting thread a full counter each time, and [[rx-relink]] shows how the premise of [[r-act|E-Link]] rejects it",
    'link', 'lfi.link')
row(r"\sym{lfi.measure}{\varrho(x)}",
    r"the owner of $\overline{o}$ may itself wait, one level lower, and the chain of waits may grow forever ([[rx-chain]]). The ranks of [[t-lf-wf]] exclude it. They order the waits and are the fourth bound, outside the counters",
    'ranks')
row(r"\sym{E-Abs.cap}{(T \mathrel{\sym{ty.arrow}{\multimap}} U)\inmode{lf}{^{a}} : \Delta - a}",
    r"the body of a closure is typed with each captured end at its fuel minus $a$, and [[r-fun|E-App]] asks the cost of the argument below $a$. The fuel of a closure is read twice, at its creation and at its call, and no program fails on this row alone",
    'capture')
row(r"\sym{age.skip}{\mathsf{Skip}_x\inmode{lf}{^{a}} - \varepsilon}",
    r"an end with $S \doteq \mathsf{Skip}$ loses fuel without the premise $\varepsilon \leq a$, because no thread waits on it. The [[ex-controller|controller]] holds such an end across a loop of unbounded cost",
    'idle end')

new_rows = ',\n'.join(R) + '\n'
t = t.replace(old_rows, new_rows)

old_cap_start = '"caption": "Each held end $o$ has a counter $\\\\mathsf{ct}(o)$ at run time, the number of actions the thread holding $o$ may still perform on other ends before it acts on $o$.'
i = t.index(old_cap_start)
k = t.index('",\n     "why": "The two bounds serve the two threads', i)
new_cap = (
    r"Each held end $o$ has a counter $\mathsf{ct}(o)$ at run time, the number of actions and forces the thread holding $o$ may still perform on other ends before it acts on $o$. "
    r"An action on $o$ resets it to the tickets $m$ of [[ty-ann]], each other action or force of the thread lowers it by one, and an action needs $\mathsf{ct} \geq 1$ on each other end with $S \not\doteq \mathsf{Skip}$. "
    r"Typing bounds the counter from both sides, $a \leq \mathsf{ct}(o) \leq m$. A thread waiting on $o$ waits forever in four ways, and the rows follow them. "
    r"The owner of $\overline{o}$ acts elsewhere forever ([[rx-postpone]]). The fuel $a$ is a static lower bound on $\mathsf{ct}(\overline{o})$, a cost $\varepsilon$ lowers it to $a - \varepsilon$ by [[t-agecap]], and a loop costs $\infty$, so the thread holding $\overline{o}$ postpones it only finitely often. "
    r"The owner sends $\overline{o}$ on forever ([[rx-delegate]]). A sent end loses one, which the payload premise of [[r-act|E-Send]] asks. "
    r"The owner links $\overline{o}$ to a fresh end forever ([[rx-relink]]). Each end has tickets $m$, the value an [[r-act|action]] resets the counter to, and a bound $u$ on the tickets of both ends of its channel, so the dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$. [[r-act|E-Link]] asks $a_1 + m_2 > u_2$ and $a_2 + m_1 > u_1$, so the new dual end has a lower counter than the old one. "
    r"The owner waits itself, one level lower, forever ([[rx-chain]]), which the ranks of [[t-lf-wf]] exclude. "
    r"The last rows record the same counting at the other rules. [[r-fun|Closures]] have fuel, a lower bound on the counters of their captured ends, and their body is typed at the captured fuel minus $a$. A [[r-threads|spawn]] is no action and costs nothing, so the child takes the captured ends at their counters. A [[r-new|creation]] gives the two new ends tickets and bounds with the sum of the tickets at most each bound, finite in the lock-free instance. "
    r"An interface end has its fuel, tickets and bound in $\Sigma$, $o : S_x^{a,m,u}$, which [[p-typing|P-Term]] reads, and P-Connect asks the tickets of the two ends of each cut channel to sum to at most each of their bounds. The [[v-rel|counters of values]] and the [[p-held|obligations]] of the lock-free process relation read these numbers at run time.")
t = t[:i] + '"caption": ' + j(new_cap)[:-1] + t[k:]

# --- note lfi.measure keeps t-lf-wf as its defining block, the row above only hands over ---
rep('  "lfi.measure": {\n   "title": "The measure, rank of the awaited end",',
    '  "lfi.measure": {\n   "def": "t-lf-wf",\n   "title": "The measure, rank of the awaited end",')

# --- block t-lf-wf: the fourth way ---
rep('"caption": "A waiting thread waits on the thread holding its dual end, which may itself wait at a lower point.',
    '"caption": "The fourth way to wait forever of [[t-lf-counters]]. A waiting thread waits on the thread holding its dual end, which may itself wait at a lower point.')
rep('"example": "The [[rx-chain|growing waiting chain]] has no lock-free typing. Its box would have to call itself at a strictly lower dual point in each round, and ranks admit no infinite descent.",',
    '"example": "The [[rx-chain|growing waiting chain]] has no lock-free typing. Its box would have to call itself at a strictly lower dual point in each round, and ranks admit no infinite descent. Its counters pass, because each round acts once on a fresh channel and holds the awaited end at full fuel.",')

# --- block ty-ann: point at the story ---
rep('The fuel is a static lower bound on the counter of the end, and the tickets are the reset value of the counter. [[t-lf-counters]] defines the counters.",',
    'The fuel is a static lower bound on the counter of the end, and the tickets are the reset value of the counter. [[t-lf-counters]] defines the counter and shows which of the four ways to wait forever each number excludes.",')

# --- note lfi.counter: the floor of an action ---
rep('"why": "An action on the end resets the counter to $m$, and each other action of the owner lowers it by one.",',
    '"why": "An action on the end resets the counter to $m$, and each other action or force of the owner lowers it by one. An action needs a counter of at least $1$ on each other end with $S \\\\not\\\\doteq \\\\mathsf{Skip}$. The counter of the dual end of an awaited end is the inner measure of lock-free adequacy, the rank of the awaited point the outer one.",')


# --- second pass, the writing rules of check.sh (sentences over 35 words, pronoun endings) ---
def e(s):
    """A raw TeX string as it stands in the JSON text."""
    return j(s)[1:-1]


rep(e(r"A thread waiting on $o$ waits forever in four ways, and the rows follow them. "),
    e(r"A thread waiting on $o$ waits forever in four ways, and the rows follow these four ways. "))
rep(e(r"Each end has tickets $m$, the value an [[r-act|action]] resets the counter to, and a bound $u$ on the tickets of both ends of its channel, so the dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$. "),
    e(r"Each end has tickets $m$, the value an [[r-act|action]] resets the counter to, and a bound $u$ on the tickets of both ends of its channel. So the dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$. "))
rep(e(r"An interface end has its fuel, tickets and bound in $\Sigma$, $o : S_x^{a,m,u}$, which [[p-typing|P-Term]] reads, and P-Connect asks the tickets of the two ends of each cut channel to sum to at most each of their bounds. The [[v-rel|counters of values]]"),
    e(r"An interface end has its fuel, tickets and bound in $\Sigma$, $o : S_x^{a,m,u}$, which [[p-typing|P-Term]] reads. P-Connect asks the tickets of the two ends of each cut channel to sum to at most each of their bounds. The [[v-rel|counters of values]]"))
rep(e(r"the two ends of a channel have together at most as many tickets as the bound of each end, so the dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$"),
    e(r"the two ends of a channel have together at most as many tickets as the bound of each end. The dual end of an end with $m$ tickets and bound $u$ has a counter of at most $u - m$"))
rep(e(r"The ranks of [[t-lf-wf]] exclude it. They order the waits and are the fourth bound, outside the counters"),
    e(r"The ranks of [[t-lf-wf]] order the waits and exclude the chain, a fourth bound outside the counters"))
rep(e(r"because no thread waits on it. The [[ex-controller|controller]] holds such an end across a loop of unbounded cost"),
    e(r"because no thread waits on such an end. The [[ex-controller|controller]] holds one across a loop of unbounded cost"))

open(P, 'w', encoding='utf-8').write(t)
print('ok', len(t))
