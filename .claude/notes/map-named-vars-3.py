# Point variables are written iota in the paper, the Rocq indexes them. Record it.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
n=m['notes']['pt.var']
n['meaning']=n['meaning'].replace('A de Bruijn point variable,','A point variable,')
for a in n['args']:
    a['meaning']=a['meaning'].replace('A de Bruijn index over points,','A point variable,')
n.setdefault('deviations',[]).append({"kind":"notation","reason":"The Rocq names point variables by de Bruijn indices, and the map writes $\\iota$ as the paper does.","names":["pvar"]})
json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
