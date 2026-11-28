# Constant bases are written rho, as in the paper (figures/worlds.tex, E-New), not a.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
B={b['id']:b for s in m['sections'] for b in s['blocks']}
N=m['notes']
def sub(o,key,pairs):
    s=o[key]
    for a,b in pairs:
        assert a in s,(key,a)
        s=s.replace(a,b)
    o[key]=s
R=r'\rho'
b=B['syn-points']
sub(b,'formula',[(r'\sym{pt.const}{a}',r'\sym{pt.const}{\rho}')])
sub(b,'caption',[('The base is a constant $a$ or','The base is a constant $\\rho$ or')])
b=B['w-ext']
sub(b,'formula',[(r'W \oplus_{a} C = (A \cup \{a\},\ {\prec_A} \cup C[a])',r'W \oplus_{\rho} C = (A \cup \{\rho\},\ {\prec_A} \cup C[\rho])'),
                 (r'W \oplus (a, \varrho_a)',r'W \oplus (\rho, \varrho_\rho)')])
sub(b,'caption',[('at a fresh base $a$ adds $a$ and the facts $C[a]$','at a fresh base $\\rho$ adds $\\rho$ and the facts $C[\\rho]$'),
                 ('ranks $\\varrho_a$ of','ranks $\\varrho_\\rho$ of')])
n=N['pt.const']
sub(n,'title',[('Constant $a$','Constant $\\rho$')])
sub(n,'meaning',[('base $a \\in A$','base $\\rho \\in A$')])
n['signature']=r'\rho \in \mathbb{N}'
n['args'][0]['name']=r'\rho'
sub(n['args'][0],'meaning',[('$a \\in A$','$\\rho \\in A$')])
n['deviations']=[{"kind":"renamed","reason":"The Rocq writes a constant as a natural number, `NConst n`. The map writes $\\rho$, as the paper does.","names":["NConst"]}]
n=N['w.ext']; sub(n,'example',[('W \\oplus_a C','W \\oplus_\\rho C')])
n=N['w.grow']
sub(n,'meaning',[('fresh base $a$ grows $W$ to $W \\oplus_a C$, which adds the base $a$ and the facts $C[a]$','fresh base $\\rho$ grows $W$ to $W \\oplus_\\rho C$, which adds the base $\\rho$ and the facts $C[\\rho]$'),
                 ('W \\oplus (a, \\varrho_a)$, which ranks the tree of $a$ by $\\varrho_a$','W \\oplus (\\rho, \\varrho_\\rho)$, which ranks the tree of $\\rho$ by $\\varrho_\\rho$')])
sub(n,'signature',[('\\oplus_{a}','\\oplus_{\\rho}')])
for a in n['args']:
    if a['name']=='a': a['name']='\\rho'; a['meaning']='The fresh base, $\\rho \\notin A$.'
    elif a['name']=='C': a['meaning']='The facts of the creation, $C[\\rho]$ at the base $\\rho$.'
    elif a['name']=='\\varrho_a': a['name']='\\varrho_\\rho'; a['meaning']='At a ranked world, the ranks of $\\mathsf{tree}(\\rho)$.'
sub(n['deviations'][0],'reason',[('the facts $C[a]$','the facts $C[\\rho]$')])
n=N['w.tree']
sub(n,'title',[('Tree $\\mathsf{tree}(a)$','Tree $\\mathsf{tree}(\\rho)$')])
sub(n,'meaning',[('whose base is $a$, that is $a$,','whose base is $\\rho$, that is $\\rho$,')])
n['args'][0]['name']='\\rho'
sub(n['deviations'][0],'reason',[('$\\mathsf{tree}(a)$ is the set of points with base $a$','$\\mathsf{tree}(\\rho)$ is the set of points with base $\\rho$')])
n=N['lfi.wf']
sub(n,'signature',[('\\varrho_a : \\mathsf{tree}(a)','\\varrho_\\rho : \\mathsf{tree}(\\rho)')])
n['args'][0]['name']='\\rho'
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
