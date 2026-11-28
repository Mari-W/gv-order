# Payload instantiation as in the paper (fig:types): T[x.iota-bar] with n binders, not m (m is the tickets).
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
B={b['id']:b for s in m['sections'] for b in s['blocks']}
N=m['notes']
def fix(s):
    return (s.replace('(m{-}1)','(n{-}1)').replace('\\iota_{m-1}','\\iota_{n-1}'))
b=B['ty-payload']
b['formula']=fix(b['formula']).replace(r'\mathsf{payload\_at}\,m\,T\,x',r'T[x\cdot\bar\iota]')
b['caption']=fix(b['caption'])
b['deviations']=[{"kind":"renamed","part":r"T[x\cdot\bar\iota]","reason":r"The Rocq function `payload_at m T x` takes the number $n$ of binders as its argument $m$. The map writes $T[x\cdot\bar\iota]$, as the paper does, and keeps $m$ for tickets.","names":["payload_at"]}]
for k in ['sty.recv','sty.send']:
    n=N[k]; n['meaning']=fix(n['meaning'])
    for a in n.get('args',[]): a['meaning']=fix(a['meaning'])
for k in ['prim.send','prim.recv']:
    for a in N[k]['args']:
        if a['name']=='T, m':
            a['name']='T, n'
            a['meaning']=r'The payload type and the number $n$ of point variables it binds, instantiated at the fields $x\cdot 0, \ldots, x\cdot(n{-}1)$.'
n=N['ty.payload-at']
n['title']=r'$T[x\cdot\bar\iota]$'
n['meaning']=r'$T[x\cdot\bar\iota] = T[x\cdot 0, \ldots, x\cdot(n{-}1) / \iota_0, \ldots, \iota_{n-1}]$ for the $n$ binders $\bar\iota$ of the payload.'
n['signature']=r'T[x\cdot\bar\iota] : \sym{type.Ty}{\mathsf{Ty}}'
n['args']=[{"name":"n","meaning":"The number of point variables of the payload."},
           {"name":"T","meaning":r"The payload type over $\iota_0, \ldots, \iota_{n-1}$."},
           {"name":"x","meaning":"The point of the carrier end."}]
n['deviations']=[{"kind":"renamed","reason":r"The Rocq function `payload_at m T x` takes the number $n$ of binders first. The map writes $T[x\cdot\bar\iota]$, as the paper does.","names":["payload_at"]}]
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
