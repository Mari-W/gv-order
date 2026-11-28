# Follow-up of map-named-vars.py. The lemma on two closes names its ends o_1, o_2,
# notes of dropped implicit premises go, three prose endings change.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
B={b['id']:b for s in m['sections'] for b in s['blocks']}
N=m['notes']
b=B['t-lemmas']
f=b['formula']
for old,new in [(r'a \neq b \land',r'o_1 \neq o_2 \land'),
                (r'\Delta(a) = S_x \land \Delta(b) = {S\'}_y'.replace("\\'","'"),r'\Delta(o_1) = S_x \land \Delta(o_2) = {S'+"'"+r'}_y'),
                (r'\sym{prim.close}{\mathsf{close}}\,a\ ',r'\sym{prim.close}{\mathsf{close}}\,o_1\ '),
                (r'\sym{prim.close}{\mathsf{close}}\,b : T',r'\sym{prim.close}{\mathsf{close}}\,o_2 : T')]:
    assert old in f,old
    f=f.replace(old,new)
b['formula']=f
dead=['E-Abs.contr','E-Inj.contr','E-Box.contr','E-Box.inst','E-New.contr','E-Sub.contr','P-Term.contr','tp.sub-boxc']
txt=json.dumps({k:v for k,v in m.items() if k!='notes'},ensure_ascii=False)+json.dumps({k:v for k,v in N.items() if k not in dead},ensure_ascii=False)
gone=[]
for k in dead:
    if ('\\\\sym{'+k+'}') in txt or ('[['+k) in txt:
        print('still used',k)
    else:
        del N[k]; gone.append(k)
print('deleted',gone)
def sub(o,key,old,new):
    assert old in o[key],(key,old)
    o[key]=o[key].replace(old,new)
sub(N['sty.skip'],'why','No thread acts on an end with $S \\doteq \\mathsf{Skip}$.','No thread acts on an end at $\\mathsf{Skip}$.') if False else None
for d in N['sty.skip']['deviations']:
    if 'idle_dual' in d['reason']:
        d['reason']='The Rocq writes $S \\doteq \\mathsf{Skip}$ as `idle S`, and the lemma `idle_dual` states that dual types agree on the predicate.'
sub(N['lfi.cost'],'meaning','because no thread acts on them.','because no thread acts on an end with that protocol.')
sub(N['age.idle'],'why','so no action counter bounds it.','so no action counter bounds the credit of such an end.')
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
