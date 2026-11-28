# Replace "idle" by the paper's S \doteq Skip / S \not\doteq Skip in the map outside the relation.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
D=r'S \doteq \mathsf{Skip}'
ND=r'S \not\doteq \mathsf{Skip}'
def sub(o,key,pairs):
    s=o[key]
    for a,b in pairs:
        assert a in s,(key,a)
        s=s.replace(a,b)
    o[key]=s
N=m['notes']
# t-lf-counters table row
b=m['sections'][3]['blocks'][3]; assert b['id']=='t-lf-counters'
sub(b['table']['rows'][4],'text',[('an idle end loses credit without the check',f'an end with ${D}$ loses credit without the check')])
# t-agecap
b=m['sections'][3]['blocks'][5]; assert b['id']=='t-agecap'
sub(b,'formula',[(r'\sym{age.idle}{\sym{fu.idle}{\mathsf{idle}}\,S}',r'\sym{age.idle}{'+D+'}'),('Lower-Idle','Lower-Skip')])
sub(b,'caption',[('for ends that are not idle and for closures',f'for ends with ${ND}$ and for closures'),('Lower-Idle','Lower-Skip')])
sub(b,'why',[('No thread waits for an action on an idle end, so its credit','No thread acts on an end with $'+D+'$, so its credit'),('counters]] of idle ends stay','counters]] of such ends stay')])
for d in b['deviations']:
    if 'Lower-Idle' in d.get('part',''): d['part']=d['part'].replace('Lower-Idle','Lower-Skip')
    if 'Lower-Idle' in d['reason']: d['reason']=d['reason'].replace('Lower-Idle','Lower-Skip')
b['deviations'].append({"kind":"renamed","part":D,"reason":"The Rocq writes the predicate $"+D+"$ as `idle S`, and `idle_at` for the end entry of a context of ends. The map follows the paper, an end at such an $S$ has no action left.","names":["idle","idle_at"]})
# notes
n=N['ty.credit']; sub(n,'meaning',[('each captured end that is not idle has counter at least $a$',f'each captured end with ${ND}$ has counter at least $a$')])
n=N['sty.skip']
sub(n,'meaning',[('The empty protocol, and an end at $S$ with $\\mathsf{unfold}(S) = \\mathsf{Skip}$ is idle.',f'The empty protocol. ${D}$ says that $S$ unfolds to $\\mathsf{{Skip}}$, and an end at such an $S$ has no action left.')])
sub(n,'why',[('No thread waits for an action on an idle end. \\inmode{lf}{The counter component of $E$ drops for idle ends the checks that counters are at least $1$, so they may be held indefinitely.}',f'No thread acts on an end with ${D}$. \\inmode{{lf}}{{The counter component of $E$ drops for these ends the checks that counters are at least $1$, so they may be held indefinitely.}}')])
n.setdefault('deviations',[]).append({"kind":"renamed","reason":"The Rocq writes $"+D+"$ as `idle S`, and `idle_dual` states that dual types agree on it.","names":["idle","idle_dual"]})
n=N['tj.hage']; sub(n,'meaning',[('each end and closure in $H$ that is not idle has credit',f'each closure and each end with ${ND}$ in $H$ has credit')])
n=N['lfi.cost']; sub(n,'meaning',[('Idle ends, $\\mathsf{Skip}$, lose credit without the check, because no thread waits on an idle end.',f'Ends with ${D}$ lose credit without the check, because no thread acts on them.')])
n=N['age.idle']
sub(n,'title',[('Lowering an idle end',f'Lowering an end with ${D}$')])
sub(n,'meaning',[('when $\\mathsf{unfold}(S) = \\mathsf{Skip}$',f'when ${D}$')])
sub(n,'why',[('No thread acts on an idle end, so no action counter bounds an idle end.',f'No thread acts on an end with ${D}$, so no action counter bounds it.')])
sub(n,'breaks',[('an idle end held across a loop',f'an end with ${D}$ held across a loop')])
sub(n,'signature',[(r'\mathsf{idle}\,S',D)])
n['args'][0]['meaning']=f'a session type with ${D}$'
n.setdefault('deviations',[]).append({"kind":"renamed","reason":"The Rocq writes the premise as `idle S`.","names":["idle"]})
n=N['E-Force.one']
sub(n,'why',[('a loop that holds a non-idle end has',f'a loop that holds an end with ${ND}$ has')])
sub(n,'breaks',[('hold a non-idle end forever',f'hold an end with ${ND}$ forever')])
E=m['examples']
sub(E[9],'lead',[('holds a non-idle end',f'holds an end with ${ND}$')])
sub(E[9],'meaning',[('unless the protocol of $c$ is idle','unless $c$ has $'+D+'$'),('So the protocol of $a$ is not idle and',f'So $a$ has ${ND}$ and')])
sub(E[11],'lead',[('truncates the credit of an idle end',f'truncates the credit of an end with ${D}$')])
sub(E[11],'code',[('an idle end','no action left')])
sub(E[11],'meaning',[('only of ends that are not idle',f'only of ends with ${ND}$'),('The idle end $k$ therefore',r'The end $k$ with $S \doteq \mathsf{Skip}$ therefore')])
sub(E[26],'meaning',[('makes the session of $b$ not idle',f'gives the session of $b$ ${ND}$')])
sub(E[27],'meaning',[('makes the session of $e$ not idle',f'gives the session of $e$ ${ND}$')])
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
