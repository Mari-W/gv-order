# The paper names variables (w, w', box self f), the Rocq uses de Bruijn indices.
# The map outside the relation follows the paper and records the Rocq form.
# The paper also leaves contractivity, payload scope, instance well-formedness
# and freshness of point variables to conv:implicit. The map drops these
# premises from the rules and records an omitted deviation.
import json
PATH='docs/explorer/map.json'
m=json.load(open(PATH))
B={b['id']:b for s in m['sections'] for b in s['blocks']}
N=m['notes']
fails=[]
def rep(o,key,old,new,all=True):
    s=o[key] if isinstance(key,str) else o
    if old not in s:
        fails.append((key,old[:70])); return
    o[key]=s.replace(old,new)
def blk(i): return B[i]
OM=lambda names,extra='': {"kind":"omitted","reason":"The Rocq states contractivity of session types, the scope of payloads, the well-formedness of instances and the freshness of point variables as premises"+extra+". The paper leaves them to the convention of implicit premises, and the map follows.","names":names}
DB=lambda names,r: {"kind":"notation","reason":r,"names":names}
DBR="The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box."

# ---------------------------------------------------------------- syntax
b=blk('syn-terms')
rep(b,'formula',r'\sym{syn.var}{i}',r'\sym{syn.var}{w}')
rep(b,'formula',r'\sym{syn.lam}{\lambda e}',r'\sym{syn.lam}{\lambda w.\,e}')
rep(b,'formula',r'\langle a,b\rangle = e_1',r'\langle w,w\rq\rangle = e_1'.replace(r'\rq',"'"))
rep(b,'formula',r'\mathsf{case}\ e\,(e_1)\,(e_2)',r'\mathsf{case}\ e\,(w.\,e_1)\,(w.\,e_2)')
rep(b,'formula',r'\sym{syn.box}{!e}',r'\sym{syn.box}{!(f = e)}')
b['caption']=("Thirteen term formers. A variable $w$ is bound by $\\lambda w.\\,e$, by each branch of a $\\mathsf{case}$, by $\\mathsf{let}\\ \\langle w, w'\\rangle$, which binds two, and by a box $!(f = e)$, which binds itself as $f$ in $e$. "
 "A [[syn-prims|constant]] $k$ always comes with its argument $e$, so a constant passed as a function is written $\\lambda w.\\,k\\,w$. The one-variable [[syn-let|$\\mathsf{let}$]] is notation.")
b.setdefault('deviations',[]).append(DB(['Var','Lam','LetP','Case','Box'],DBR))
b=blk('syn-values')
rep(b,'formula',r'\lambda e \mid\ !e',r'\lambda w.\,e \mid\ !(f = e)')
b.setdefault('deviations',[]).append(DB(['is_val'],DBR))
b=blk('syn-let')
rep(b,'formula',r'\mathsf{let}\ a = e_1\ \mathsf{in}\ e_2 \ \triangleq\ \mathsf{let}\ \langle a, u\rangle',r'\mathsf{let}\ w = e_1\ \mathsf{in}\ e_2 \ \triangleq\ \mathsf{let}\ \langle w, u\rangle')
b=blk('sem-head')
rep(b,'formula',r'(\lambda e)\,v \xrightarrow{\beta} \sym{se.subst}{e[v]}',r'(\lambda w.\,e)\,v \xrightarrow{\beta} \sym{se.subst}{e[v/w]}')
rep(b,'formula',r'\mathsf{let}\ \langle a, b\rangle = \langle v_1, v_2\rangle\ \mathsf{in}\ e \xrightarrow{\beta} e[v_1, v_2]',r"\mathsf{let}\ \langle w, w'\rangle = \langle v_1, v_2\rangle\ \mathsf{in}\ e \xrightarrow{\beta} e[v_1/w, v_2/w']")
rep(b,'formula',r'\mathsf{case}\ (\mathsf{inj}_i\,v)\,(e_1)\,(e_2) \xrightarrow{\beta} e_i[v]',r'\mathsf{case}\ (\mathsf{inj}_i\,v)\,(w.\,e_1)\,(w.\,e_2) \xrightarrow{\beta} e_i[v/w]')
rep(b,'formula',r'\mathsf{force}\,(!e) \xrightarrow{\mathsf{force}} e[!e]',r'\mathsf{force}\,(!(f = e)) \xrightarrow{\mathsf{force}} e[!(f = e)/f]')
b.setdefault('deviations',[]).append(DB(['Var','Lam','LetP','Case','Box'],DBR+" Substitution $e[v/w]$ is the Rocq `subst`."))

# notes of the syntax
n=N['syn.var']
n['meaning']='A variable $w$, bound by a $\\lambda$, a $\\mathsf{let}$, a branch of a $\\mathsf{case}$ or a box.'
n['why']='A plain term former. Examples write named binders, such as $\\lambda w.\\,w$.'
n['example']="In $\\lambda w.\\,e$ the variable $w$ of $e$ is the argument."
n['signature']=r'w \in \mathsf{Expr}'
n['args']=[{"name":"w","meaning":"A variable, bound by the nearest binder of that name."}]
n.setdefault('deviations',[]).append(DB(['Var'],"The Rocq variable is a de Bruijn index $i \\in \\mathbb{N}$, the number of binders between the occurrence and its binder, and substitution and renaming need no side condition on fresh names."))
n=N['syn.lam']
n['meaning']='A one-argument closure $\\lambda w.\\,e$, a value for each $e$ because no frame has its hole under $\\lambda$.'
n['signature']=r'\lambda w.\,e \in \mathsf{Val}'
n['args']=[{"name":"w","meaning":"The argument, bound in $e$."},{"name":"e","meaning":"The body, $e \\in \\sym{type.Expr}{\\mathsf{Expr}}$."}]
n.setdefault('deviations',[]).append(DB(['Lam'],"The Rocq abstraction `Lam e` has no name, and the argument is the index $0$ of $e$."))
n=N['syn.app']
rep(n,'meaning',r'$(\lambda e)\,v \xrightarrow{\beta} e[v]$',r'$(\lambda w.\,e)\,v \xrightarrow{\beta} e[v/w]$')
n=N['syn.letp']
rep(n,'meaning',r'$\mathsf{let}\ \langle a, b\rangle = e_1\ \mathsf{in}\ e_2$ evaluates $e_1$ to $\langle v_1, v_2\rangle$ and steps to $e_2[v_1, v_2]$ by $\beta$.',r"$\mathsf{let}\ \langle w, w'\rangle = e_1\ \mathsf{in}\ e_2$ evaluates $e_1$ to $\langle v_1, v_2\rangle$ and steps to $e_2[v_1/w, v_2/w']$ by $\beta$.")
n['signature']=r"\mathsf{let}\ \langle w, w'\rangle = e_1\ \mathsf{in}\ e_2 \in \mathsf{Expr}"
for a in n['args']:
    if a['name']=='a, b': a['name']="w, w'"; a['meaning']="The bound variables, $w$ for $v_1$ and $w'$ for $v_2$."
    if a['name']=='e_2': a['meaning']="The body, in scope of $w$ and $w'$."
n.setdefault('deviations',[]).append(DB(['LetP'],"The Rocq binds the two variables as the indices $1$ for $v_1$ and $0$ for $v_2$."))
n=N['syn.let']
rep(n,'meaning',r'$\mathsf{let}\ a = e_1\ \mathsf{in}\ e_2 := \mathsf{let}\ \langle a, u\rangle',r'$\mathsf{let}\ w = e_1\ \mathsf{in}\ e_2 := \mathsf{let}\ \langle w, u\rangle')
rep(n,'breaks',r'Written as $(\lambda a.\,e_2)\,e_1$',r'Written as $(\lambda w.\,e_2)\,e_1$')
n['signature']=r'\mathsf{let}\ w = e_1\ \mathsf{in}\ e_2 \in \mathsf{Expr}'
for a in n['args']:
    if a['name']=='a': a['name']='w'; a['meaning']='The bound variable, standing for the value of $e_1$.'
n=N['syn.case']
rep(n,'meaning',r'$\mathsf{case}\ e\,(a.e_1)\,(a.e_2)$',r'$\mathsf{case}\ e\,(w.\,e_1)\,(w.\,e_2)$')
rep(n,'example',r'(a.\,\mathsf{close}\,a)\,(a.\,\mathsf{close}\,a)',r'(w.\,\mathsf{close}\,w)\,(w.\,\mathsf{close}\,w)')
n['signature']=r'\mathsf{case}\ e\,(w.\,e_1)\,(w.\,e_2) \in \mathsf{Expr}'
for a in n['args']:
    if a['name']=='a': a['name']='w'; a['meaning']='The variable bound to $v$ in each branch.'
n.setdefault('deviations',[]).append(DB(['Case'],"The Rocq branch binds the index $0$."))
n=N['syn.box']
n['title']='Box $!(f = e)$'
n['meaning']='A recursive thunk value whose body binds the box as $f$, $\\mathsf{force}\\,(!(f = e)) \\xrightarrow{\\mathsf{force}} e[!(f = e)/f]$.'
n['signature']=r'!(f = e) \in \mathsf{Val}'
n['args']=[{"name":"f","meaning":"The box itself, bound in $e$."},{"name":"e","meaning":"The body."}]
rep(n,'why','of a box, so copying','of a box, so copying')
n.setdefault('deviations',[]).append(DB(['Box'],"The Rocq box `Box e` binds itself as the index $0$ of $e$."))
n=N['syn.values']
rep(n,'meaning',r'\lambda e \mid\ !e',r'\lambda w.\,e \mid\ !(f = e)')
rep(n,'args' if False else 'signature','v \\in \\mathsf{Val}','v \\in \\mathsf{Val}')
n=N['syn.fends']
rep(n,'why',r'\mathsf{fends}(\lambda e)',r'\mathsf{fends}(\lambda w.\,e)')
for k,old,new in [('T-Act-App',r'$(\lambda e)\,v \xrightarrow{\beta} e[v]$.',r'$(\lambda w.\,e)\,v \xrightarrow{\beta} e[v/w]$.')]:
    rep(N[k],'meaning',old,new)
n=N['T-Act-Let']
rep(n,'example',r'\mathsf{let}\ \langle a, b\rangle = \langle \ast, c^{+}\rangle\ \mathsf{in}\ \mathsf{close}\,b',r"\mathsf{let}\ \langle w, w'\rangle = \langle \ast, c^{+}\rangle\ \mathsf{in}\ \mathsf{close}\,w'")
rep(N['ct.beta'],'example',r'$(\lambda e)\,v \xrightarrow{\beta} e[v]$',r'$(\lambda w.\,e)\,v \xrightarrow{\beta} e[v/w]$')
rep(N['ty.ubound'],'example',r'$\mathsf{spawn}\,(\lambda e)$ uses $\lambda e :',r'$\mathsf{spawn}\,(\lambda w.\,e)$ uses $\lambda w.\,e :')
rep(N['tj.zero'],'example',r'$\lambda e$ has effect',r'$\lambda w.\,e$ has effect')
n=N['E-Abs.body']
rep(n,'example',r'$\lambda e : \ast',r'$\lambda w.\,e : \ast')
rep(n,'meaning','the captured $\\Delta$ extended by the argument $T$','the captured $\\Delta$ extended by the argument $w : T$')
for a in n['args']:
    if a['name']=='T': a['meaning']='the type of the argument $w$'
rep(n,'signature',r'\Delta\inmode{lf}{ - a}, T \vdash',r'\Delta\inmode{lf}{ - a}, w : T \vdash')

# ---------------------------------------------------------------- contexts
b=blk('t-contexts')
rep(b,'formula',r'\Delta : o \mapsto \sym{ty.sess}{S_x\inmode{lf}{^{a,m}}},\ i \mapsto T',r'\Delta : o \mapsto \sym{ty.sess}{S_x\inmode{lf}{^{a,m}}},\ w \mapsto T')
n=N['tj.Delta']
rep(n,'meaning',r'and de Bruijn indices $i$ to types $T$, with empty entries for indices another part owns.',r'and variables $w$ to types $T$, with empty entries for variables another part owns.')
rep(n,'why',r'A split puts an empty entry at index $i$ in the half that does not own variable $i$, so no index shifts.',r'A split puts an empty entry at $w$ in the half that does not own the variable $w$.')
rep(n,'example',r'0 : S_{\iota} \otimes {S\'}_{\kappa}'.replace("\\'","'"),r'w : S_{\iota} \otimes {S'+"'"+r'}_{\kappa}')
for a in n['args']:
    if a['name']=='\\Delta(i)': a['name']='\\Delta(w)'; a['meaning']='the entry of the variable $w$, empty or a type $T$'
n.setdefault('deviations',[]).append(DB(['Var'],"The Rocq context lists the types of the variables by de Bruijn index, and a split leaves an empty entry at an index the other half owns."))
n=N['ctx.lsplit']
rep(n,'meaning','For each index $i$, a linear entry','For each variable $w$, a linear entry')
for a in n['args']:
    if 'de Bruijn indices with types' in a['meaning']: a['meaning']=a['meaning'].replace('de Bruijn indices with types','variables with types')
    if a['name']=='i': a['name']='w'; a['meaning']='a variable, linear entries go to one side, unlimited entries to both'
    if 'index lists' in a['meaning']: a['meaning']='the contexts of the two subterms, the ends disjoint'
for k in ['ctx.empty','E-Box.unl','tp.vdash']:
    for a in N[k]['args']:
        if 'de Bruijn indices with types' in a['meaning']: a['meaning']=a['meaning'].replace('de Bruijn indices with types','variables with types')
rep(N['ctx.empty'],'signature',r'\forall i.\ \Delta(i) = \bot \lor \mathsf{unlimited}\,\Delta(i)',r'\forall w.\ \Delta(w) = \bot \lor \mathsf{unlimited}\,\Delta(w)')
rep(N['E-Box.unl'],'signature',r'\forall i.\ \Delta(i) = T',r'\forall w.\ \Delta(w) = T')
n=N['E-Open.entry']
rep(n,'meaning',r'$\Delta(i) = ',r'$\Delta(w) = ')
rep(n,'why','Opening replaces entry $i$ in place','Opening replaces the entry of $w$ in place')
rep(n,'signature',r'\Delta(i) = ',r'\Delta(w) = ')
for a in n['args']:
    if a['name']=='i': a['name']='w'; a['meaning']='the opened variable'
rep(N['E-Box.fresh'],'why',' The Rocq uses de Bruijn indices and shifts the context instead.',' The Rocq shifts the point variables of the context instead.')

# ---------------------------------------------------------------- typing rules
b=blk('r-base')
rep(b,'formula',r'\sym{ctx.only}{\Delta, i : T} \mathrel{\sym{tp.vdash}{\vdash}}^{F} i : T',r'\sym{ctx.only}{\Delta, w : T} \mathrel{\sym{tp.vdash}{\vdash}}^{F} w : T')
b=blk('r-fun')
rep(b,'formula',r'\quad \sym{E-Abs.contr}{\sym{sty.contr}{\mathsf{contr}}\,T}','')
rep(b,'formula',r'\inmode{lf}{ \sym{E-Abs.cap}{- a}}, T \mathrel',r'\inmode{lf}{ \sym{E-Abs.cap}{- a}}, w : T \mathrel')
rep(b,'formula',r'\lambda e : (T',r'\lambda w.\,e : (T')
b.setdefault('deviations',[]).append(OM(['contr']))
b.setdefault('deviations',[]).append(DB(['e_abs','e_app'],DBR))
b=blk('r-data')
rep(b,'formula',r'\sym{tp.letp}{\Gamma ; T_2, T_1, \Delta_2\inmode{lf}{ \sym{age.ctx}{- \varepsilon_1}} \mathrel',r"\sym{tp.letp}{\Gamma ; \Delta_2\inmode{lf}{ \sym{age.ctx}{- \varepsilon_1}}, w : T_1, w' : T_2 \mathrel")
rep(b,'formula',r'\ \langle a, b\rangle = e_1\ ',r"\ \langle w, w'\rangle = e_1\ ")
rep(b,'formula',r'\quad \sym{E-Inj.contr}{\sym{sty.contr}{\mathsf{contr}}\,(T_1 \oplus T_2)}','')
rep(b,'formula',r'\sym{E-Case.branches}{\Gamma ; T_i, \Delta_2\inmode{lf}{ \sym{age.ctx}{- \varepsilon_0}} \mathrel',r'\sym{E-Case.branches}{\Gamma ; \Delta_2\inmode{lf}{ \sym{age.ctx}{- \varepsilon_0}}, w : T_i \mathrel')
rep(b,'formula',r'e\,(e_1)\,(e_2) : T',r'e\,(w.\,e_1)\,(w.\,e_2) : T')
b.setdefault('deviations',[]).append(OM(['contr']))
b.setdefault('deviations',[]).append(DB(['e_letp','e_case'],DBR+" The Rocq context lists the new entries before $\\Delta_2$."))
b=blk('r-boxes')
rep(b,'formula',r'\quad \sym{E-Box.contr}{\sym{sty.contr}{\mathsf{contr}}\,U}\quad \sym{E-Box.fresh}{\bar\iota \mathrel{\#} \Gamma, \Delta, F}\quad \sym{E-Box.inst}{\forall \bar s.\ \sym{tp.sinsts}{\mathsf{sinsts}}\,\bar s}','')
rep(b,'formula',r'\sym{E-Box.body}{\sym{E-Box.open}{\Gamma, C(\bar\iota)}',r'\sym{E-Box.body}{\forall \bar s.\ \sym{E-Box.open}{\Gamma, C(\bar\iota)}')
rep(b,'formula',r'\ !e : B\inmode',r'\ !(f = e) : B\inmode')
rep(b,'formula',r'\quad \sym{E-Box.inst}{\sym{tp.sinsts}{\mathsf{sinsts}}\,\bar s}\quad \sym{E-Force.ub}',r'\quad \sym{E-Force.ub}')
b.setdefault('deviations',[]).append(OM(['contr','sinsts','fresh_pvars'],' (`contr`, `sinsts`, `#`)'))
b=blk('r-threads')
rep(b,'formula',"[c']","[c]")
rep(b,'caption',r'$\mathsf{spawn}\,(\lambda e)$',r'$\mathsf{spawn}\,(\lambda w.\,e)$')
b=blk('r-ex')
rep(b,'formula',r'\sym{side.hold}{\vdash_W}',r'\sym{side.hold}{\vdash}')
rep(b,'formula',r'\Gamma, C(\bar\iota) \mathrel{\sym{ctx.slt}{\vdash_W}} l \preccurlyeq T',r'\Gamma, C(\bar\iota) \mathrel{\sym{ctx.slt}{\vdash}} l \preccurlyeq T')
rep(b,'formula',r'\Delta(i) = \exists',r'\Delta(w) = \exists')
rep(b,'formula',r'\quad \sym{E-Box.fresh}{\bar\iota \mathrel{\#} \Gamma, \Delta, F}','')
rep(b,'formula',r'\Delta[i \mapsto T]',r'\Delta[w \mapsto T]')
b.setdefault('deviations',[]).append(OM(['fresh_pvars'],' (`#`)'))
b=blk('r-new')
rep(b,'formula',r'\quad \sym{E-New.contr}{\sym{sty.contr}{\mathsf{contr}}\,S}','')
b.setdefault('deviations',[]).append(OM(['contr']))
b=blk('r-act')
b['formula']=b['formula'].replace(r'\quad \sym{ty.pscoped}{\mathsf{pscoped}\,\bar\iota\,T}','')
assert 'pscoped' not in b['formula']
b.setdefault('deviations',[]).append(OM(['pscoped']))
b=blk('t-consts')
rep(b,'formula',r',\ \sym{ty.pscoped}{\mathsf{pscoped}}\,\bar\iota\,T','')
b['formula']=b['formula'].replace(r'\sym{ty.sess}{{S\'}_{x}^{+}}'.replace("\\'","'"),r'{S'+"'"+r'}_{\sym{pt.shift}{x^{+}}}')
b.setdefault('deviations',[]).append(OM(['pscoped']))
b=blk('t-subs')
rep(b,'formula',r'\sym{tp.sub-sess}{S \mathrel{\sym{sty.ssub}{\lesssim}} S\'}'.replace("\\'","'"),r'\sym{tp.sub-sess}{\inmodeplain{df}{S \approx S'+"'"+r'}\inmode{lf}{S \mathrel{\sym{sty.ssub}{\lesssim}} S'+"'"+r'}}')
rep(b,'formula',r'\sym{E-Sub.cost}{c \leq c\'}\quad \inmode{lf}{\sym{tp.sub-credit}'.replace("\\'","'"),r'\inmode{lf}{\sym{E-Sub.cost}{c \leq c'+"'"+r'}}\quad \inmode{lf}{\sym{tp.sub-credit}')
rep(b,'formula',r'\sym{E-Sub.cost}{c \leq c\'}\quad \sym{tp.sub-teq}{U \equiv U\'}\quad \sym{tp.sub-boxc}{\bar \alpha \neq \varnothing \Rightarrow U = U\' \vee \sym{sty.contr}{\mathsf{contr}}\,U, U\'}'.replace("\\'","'"),r'\inmode{lf}{\sym{E-Sub.cost}{c \leq c'+"'"+r'}}\quad \sym{tp.sub-teq}{U \equiv U'+"'"+r'}')
rep(b,'formula',r'\quad \sym{E-Sub.contr}{\sym{sty.contr}{\mathsf{contr}}\,T \Rightarrow \mathsf{contr}\,T\'}'.replace("\\'","'"),'')
rep(b,'formula',r'\Gamma ; \Delta, U, U \mathrel',r"\Gamma ; \Delta, w : U, w' : U \mathrel")
rep(b,'formula',r'\Gamma ; \Delta, U \mathrel{\sym{tp.vdash}{\vdash}}^{F} e[1 \mapsto 0]',r"\Gamma ; \Delta, w : U \mathrel{\sym{tp.vdash}{\vdash}}^{F} e[w/w']")
b.setdefault('deviations',[]).append(OM(['contr'],' (`contr`)'))
b.setdefault('deviations',[]).append(DB(['e_contract'],DBR+" The Rocq contraction renames the index $1$ to $0$."))
b=blk('p-typing')
rep(b,'formula',r'\quad \sym{P-Term.contr}{\sym{sty.contr}{\mathsf{contr}}\,\Sigma, \Theta_B}','')
b.setdefault('deviations',[]).append(OM(['contr']))

# ---------------------------------------------------------------- algorithmic
b=blk('alg-annot')
rep(b,'formula',r't ::= & i \mid \ast \mid o \mid \lambda t \mid',r't ::= & w \mid \ast \mid o \mid \lambda w.\,t \mid')
rep(b,'formula',r'\langle a,b\rangle = t_1',r"\langle w,w'\rangle = t_1")
rep(b,'formula',r'\mathsf{case}\ t\,(t_1)\,(t_2)',r'\mathsf{case}\ t\,(w.\,t_1)\,(w.\,t_2)')
rep(b,'formula',r'\sym{syn.box}{!t}',r'\sym{syn.box}{!(f = t)}')
rep(b,'formula',r'\sym{alg.open}{\mathsf{open}\ i : U',r'\sym{alg.open}{\mathsf{open}\ w : U')
rep(b,'formula',r'|\mathsf{open}\ i : U\ \mathsf{in}\ t| = |t|',r'|\mathsf{open}\ w : U\ \mathsf{in}\ t| = |t|')
for d in b['deviations']:
    if 'AOpen i U t' in d['reason']:
        d['reason']=d['reason'].replace('The Rocq names the opened variable by its index, `AOpen i U t`.','The Rocq names the opened variable by its de Bruijn index, `AOpen i U t`, and the map writes $w$.')
b=blk('alg-leaves')
rep(b,'formula',r'\sym{ctx.only}{\Delta, i : T} \mathrel{\sym{tp.vdash}{\vdash}}^{F} i \mathrel',r'\sym{ctx.only}{\Delta, w : T} \mathrel{\sym{tp.vdash}{\vdash}}^{F} w \mathrel')
b=blk('alg-elim')
rep(b,'formula',r'\Gamma ; T_2, T_1, \sym{alg.split}{\Delta{\setminus}t_1}\inmode{lf}{ \sym{age.ctx}{- \varepsilon_1}} \mathrel',r"\Gamma ; \sym{alg.split}{\Delta{\setminus}t_1}\inmode{lf}{ \sym{age.ctx}{- \varepsilon_1}}, w : T_1, w' : T_2 \mathrel")
rep(b,'formula',r'\ \langle a, b\rangle = t_1\ ',r"\ \langle w, w'\rangle = t_1\ ")
b=blk('alg-intro')
rep(b,'formula',r'\lambda t \mathrel{\sym{alg.chk}{\Leftarrow}}',r'\lambda w.\,t \mathrel{\sym{alg.chk}{\Leftarrow}}')
rep(b,'formula',r'\inmode{lf}{ \sym{E-Abs.cap}{- a}}, T \mathrel',r'\inmode{lf}{ \sym{E-Abs.cap}{- a}}, w : T \mathrel')
rep(b,'formula',r'\Gamma ; T_j, \sym{alg.split}{\Delta{\setminus}t}\inmode{lf}{ \sym{age.ctx}{- \varepsilon_0}} \mathrel',r'\Gamma ; \sym{alg.split}{\Delta{\setminus}t}\inmode{lf}{ \sym{age.ctx}{- \varepsilon_0}}, w : T_j \mathrel')
rep(b,'formula',r'\mathsf{case}\ t\,(t_1)\,(t_2)}',r'\mathsf{case}\ t\,(w.\,t_1)\,(w.\,t_2)}')
rep(b,'formula',r'^{F} !t \mathrel{\sym{alg.chk}{\Leftarrow}}',r'^{F} !(f = t) \mathrel{\sym{alg.chk}{\Leftarrow}}')
rep(b,'formula',"t \\neq \\lambda t', \\mathsf{inj}_i\\,t', \\mathsf{case}\\ldots, !t', \\mathsf{let}\\ldots","t \\neq \\lambda w.\\,t', \\mathsf{inj}_i\\,t', \\mathsf{case}\\ldots, !(f = t'), \\mathsf{let}\\ldots")
b=blk('alg-struct')
rep(b,'formula',r'\sym{alg.open}{\mathsf{open}\ i : U\ \mathsf{in}\ t}',r'\sym{alg.open}{\mathsf{open}\ w : U\ \mathsf{in}\ t}')
rep(b,'formula',r'\Delta(i) = \exists',r'\Delta(w) = \exists')
rep(b,'formula',r'\Delta[i \mapsto T]',r'\Delta[w \mapsto T]')
for k in ['alg-leaves','alg-elim','alg-intro','alg-struct']:
    B[k].setdefault('deviations',[]).append(DB(['aexpr'],DBR))
print('FAILS',fails)
if not fails:
    json.dump(m,open(PATH,'w',encoding='utf-8'),ensure_ascii=False,indent=1)
