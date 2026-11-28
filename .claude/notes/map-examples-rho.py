# Examples name constant bases with the paper's rho, not with numerals.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
X={e['id']:e for e in m['examples']}
def sub(e,key,pairs):
    s=X[e][key]
    for a,b in pairs:
        assert a in s,(e,key,a)
        s=s.replace(a,b)
    X[e][key]=s
sub('ex-point-reuse','code',[('x the point of the constant 0','x the point of the base ρ')])
sub('ex-shared','code',[('c and e at the constant 0, d and f at its field 0·0','c and e at ρ, d and f at its field ρ·0')])
sub('ex-shared','meaning',[('Each component uses the constant $0$ privately. The first closes of $P(c, d)$ ask $0 \\prec \\overline{0\\cdot 0}$ and $\\overline{0} \\prec 0\\cdot 0$.','Each component uses the base $\\rho$ privately. The first closes of $P(c, d)$ ask $\\rho \\prec \\overline{\\rho\\cdot 0}$ and $\\overline{\\rho} \\prec \\rho\\cdot 0$.'),
 ('join to a cycle at $0$','join to a cycle at $\\rho$'),("renaming $0$ to $1$ in its derivation","renaming $\\rho$ to $\\rho'$ in its derivation"),('shares no constant with','shares no base with')])
sub('ex-copycat','code',[('the constant of y for that of x','the base of y for that of x')])
sub('ex-copycat','meaning',[('when the base of $y$ is no constant of its world','when the base of $y$ is no base of its world'),
 ('the constant of $y$ for that of $x$, by the renaming of channels and of constants','the base of $y$ for that of $x$, by the renaming of channels and of bases'),
 ('only have to miss the constant of $y$','only have to miss the base of $y$')])
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
