# Where per-end information lives, 2026-12-19

Suggestions only. Worktree branch from main 46fc5f87, no Rocq, paper, talk or map file changed. The pending commit 604d79f0 (points of interface ends only in Σ) was read through `git show`.

## 0. Recommendation in four lines

Static side. Keep the fused end type $S_x^{a,m,u}$ (option A). Ends are linear, points are not names, and a capability split (option B) adds a name layer the design refused in decision Q1.

Semantic side. One obligation map per instance, read through views, in place of the pair $\Sigma ; \Xi$ with the glue $\Sigma \sim_C \Xi$. The deadlock-free instance has $\Xi = \Sigma$, entries $S_x$ on interface ends. The lock-free instance refines every entry to $i{:}\,S_x^{a,m,u}$ and adds the restricted ends as $i{:}\,\cdot_x^{a,m,u}$, with the protocol forgotten. The interface is the view $\Sigma = \mathsf{ifc}_C(\Xi)$, and every deadlock-free premise keeps its text.

This is the structure the Rocq has (`held`, `hifc`, `mproj`, Theorem `Pm_none_rel`), with the placeholder `sres` made honest as a $\cdot$. It is also the structure the value and term relations already use in the paper, one map $\Theta$ whose lock-free annotations are shaded.

The normalized design (model 3) and the two-shape design (604d79f0) are weaker on the definitions, see §2 and §3. Model 3 is out of reach in the Rocq (§4).

## 1. What the Rocq keeps where (verified)

| Information | Static, term level | Static, process level | Semantic, value and term | Semantic, process |
|---|---|---|---|---|
| protocol $S$ | `TSess S x a m` (types/Types.v:35) | `senv` entry `(S, x)` (static/Contexts.v:93) | `mentry = ((S,x),(a,m))` (relation/Relation.v:1106) | `hentry = (i, mentry)` (Relation.v:1456), `sres` on restricted ends (`hk_shape`, 1530) |
| point $x$ | same | same | same | same, every entry |
| credits $a$ | same | `iann = cend → fuel * tix` (types/Types.v:686), joined by `tenv_ofk η Σ` (Contexts.v:99) | same | same |
| tickets $(m,u)$ | same | same | same | same |
| owner $i$ | none | none | none, the term is the thread | first component of `hentry` |
| duality | the end name $o$ against $\bar o$ (`cend = EPos c | ENeg c`, lang/Syntax.v:18) | same | same | same, plus `hk_dual` on points |

Three observations drive the proposal.

The value and term relations read the one map through projections. `mproj` gives the deadlock-free part $(S,x)$, `mpen` the protocols, `mctr` the counters. Every counter condition in relation/Counters.v takes `(Π : penv) (φ : cenv)`, so the counter layer is already normalized at its interface while the storage is fused. The clause for an end type is `Vm_sess_iff` (Relation.v:2780), one singleton with the deadlock-free part unconditional and the counter part under `cnt cm`.

The process relation at mode None reads $\Xi$ only through the interface. `Pm_none_rel` (Relation.v:4069) states $P_{\mathrm{None}}(\Xi) \iff P_{DF}(\mathsf{mproj}\,(\mathsf{hifc}\,C\,\Xi))$. So the deadlock-free instance is the projection of the lock-free one, and the figure shows it that way.

The Rocq static process judgment splits by information kind, `ptyped μ η W Σ` with $\eta$ beside $\Sigma$ (static/Typing.v:439). The paper folds $\eta$ into $\Sigma$ ($\mathsf{tk}(o)$, $\mathsf{bd}(o)$ in P-Term). This is the one place where the Rocq is normalized and the paper fused. It is recorded in process-typing.tex and costs nothing to keep.

The restricted end is the only end whose information set differs. The relation never constrains its protocol (`hreq`, Relation.v:1637, lets it vary, and `hk_shape` pins it to `sres` only to make $\Xi$ canonical). It needs owner, point, counters and the fact that it is never idle (`hk_busy` with `sres ≠ Skip`). This asymmetry, not the information kinds, is what every design has to place.

## 2. Candidate designs

The table lists where each piece sits and what the figures then read. $\Sigma$ always denotes the interface, $S_x$ on ends off $C$. A $\lf{}$ marks the lock-free instance.

| | D1 One map, refinement (recommended) | D2 $\Sigma ; \Xi$ as on main | D2' $\Sigma ; \Xi$ as in 604d79f0 | D3 Normalized $\Sigma, X, K, O$ | B Capability types (static only) |
|---|---|---|---|---|---|
| static end type | $S_x\lfann{a}{m}{u}$ | same | same | same | $\mathsf{End}\,\rho$ in $\Delta$, $\Theta(\rho) = S_x^{a,m,u}$ |
| static process interface | $\Sigma$ with annotations | same | same | same | $\Sigma$ unchanged |
| map(s) of P | $\Xi$ only. DF entries $S_x$. LF entries $i{:}\,S_x^{a,m,u}$ off $C$, $i{:}\,\cdot_x^{a,m,u}$ on $C$ | $\Sigma$ and $\lf{\Xi : o \mapsto i{:}\,x^{a,m,u}}$ on all held ends | $\Sigma$ and $\lf{\Xi}$ with $i{:}\,{}^{a,m,u}$ off $C$, $i{:}\,x^{a,m,u}$ on $C$ | $\Sigma$, $\lf{X : \text{restricted} \mapsto x}$, $\lf{K : \text{held} \mapsto (a,m,u)}$, $\lf{O : \text{held} \mapsto i}$ | as D1 or D2 |
| protocol of an interface end | in $\Xi$, read as $\Sigma(o)$ | $\Sigma$ | $\Sigma$ | $\Sigma$ | |
| protocol of a restricted end | $\cdot$ in $\Xi$ | absent | absent | absent | |
| point of an interface end | once, in $\Xi$ | twice, $\Sigma$ and $\Xi$ | once, $\Sigma$ | once, $\Sigma$ | |
| point of a restricted end | $\Xi$ | $\Xi$ | $\Xi$ | $X$ | |
| counters | $\Xi$ | $\Xi$ | $\Xi$ | $K$ | |
| owner | tag of the entry, $\Xi(i)$ the thread view | $\Xi$ | $\Xi$ | $O$ | |
| glue invariant | none ($\Sigma$ is a view) | $\Sigma \sim_C \Xi$, domain and point agreement | $\Sigma \sim_C \Xi$, domain only, plus the entry-shape convention | three domain equations | none |
| $\mathsf{pt}(o)$ | one lookup | one lookup, two sources agree | by cases on $C$ | by cases on $C$ | |
| an offer rule updates | one map | two maps, $\mapsto$ and $\mapsto^{\circ}$ | two maps | $\Sigma$, $K$ and sometimes $X$ | |
| a $\tau$ rule updates | one map | $\Xi$, plus $\Sigma$ at a link | $\Xi$, plus $\Sigma$ at a link | $X$, $K$, $O$ as the case needs, $\Sigma$ at a link | |
| $\mathsf{forget}_D$ | one line over $\Xi$ | one line, reads $\Theta$ for idle | two lines, moves points from $\Theta$ into $\Xi$ | writes $X$ from $\Sigma$, deletes from $\Sigma$, $K$, $O$ | |
| arrive at Q-Recv | $\mathsf{arrive}(\lfloor\Xi_0\rfloor, \Theta_2)$, faithful to `mrecv_ok` | $\mathsf{arrive}(\Sigma_0^{\Xi_0}, \Theta_2)$, deviation recorded | same | needs $\Sigma_0$ and $K_0$ | |
| matches the Rocq | yes, $\cdot$ is `sres` | by projection, deviation recorded | by projection, two deviations | no | no |

Designs I considered and dropped.

Ends as records with partial fields. This is D1. The one partial field is the protocol, and $\cdot$ is its absent value. Making every field optional buys nothing, no other field is ever absent.

Per-thread family $\Xi = (\Theta_i)_i$ as storage. The owner becomes the index and the lowering of thread $i$ becomes the term-level lowering of $\Theta_i$. The Rocq chose the per-end map because the owner of $\bar o$ must be unique for the adequacy dependency `wt` (lockfree/PAdequacy.v header), which a family needs as an extra disjointness invariant. Keep the family as the view $\Xi(i)$, which the figures already use, and present lowering and move through it (§3.4).

Ghost record $G = \{\Sigma; \Xi\}$ indexing P. Packaging only. It hides which component a rule reads and does not remove the glue.

Authoritative and fragment presentation. The fragment a thread owns is $\Xi(i)$ and the authority is $\Xi$. The connectivity-graph work writes this first order as a local predicate over outgoing edges (jacobs2022connectivity, p12 and p20) and gets owner uniqueness from the graph type. For us the per-end map gives uniqueness for free, and the thread view is the fragment. No separate mechanism is needed.

Per-thread budgets (E/7). The adequacy measure is the credit of $\bar o$ in $\Xi_k$, per end (PAdequacy.v header). A budget per thread loses that measure. Out of scope.

Option B for the static side. `lenv_split` never duplicates an end and `e_chan` reads a singleton $\Theta$, so there is no aliasing to separate from a capability. The split in L3 exists for unrestricted pointers next to linear capabilities, $\mathsf{Cap}\,\rho\,\tau \otimes {!}(\mathsf{Ptr}\,\rho)$ (morrisett2005linear, p9), and in alias types for a store with strong update, $\mathsf{ptr}(\eta)$ in $\Gamma$ and $\{\eta \mapsto \tau\}$ in $C$ (smith2000alias, p6 and p10). Neither pressure exists here. B would also introduce end names $\rho$ into types, against decision Q1, and the point sharing of E-New-At and of choice continuations is sharing of a position, not of a name, so nothing is looked up by it.

## 3. The recommended design, concretely

### 3.1 Judgment forms and map signatures

Static, unchanged.
$$\Gamma ; \Delta \vdash^{F} e : T \lf{\,!\,\varepsilon} \qquad \Sigma \vdash_W P : T \qquad S_x\lfann{a}{m}{u}$$
The annotations of an end type are claims, $a$ a lower bound and $m, u$ exact. The Rocq's $\Theta$ of channel constants and its $\eta$ beside $\Sigma$ stay recorded deviations.

Semantic.
$$v \in \mathcal{V}^R_\beta\llbracket \Theta \vdash T \rrbracket \qquad e \in \mathcal{E}^R_\beta\llbracket \Theta \vdash T \lf{\,!\,\varepsilon} \rrbracket^F \qquad P \in \mathcal{P}^R_\beta\llbracket \Xi \vdash T \rrbracket$$
with
$$\Theta : o \mapsto S_x\lfann{a}{m}{u} \qquad \Xi : o \mapsto \lfalt{S_x}{\;i{:}\,S_x^{a,m,u} \;\mid\; i{:}\,\cdot_x^{a,m,u}}$$
An entry $i{:}\,\cdot_x^{a,m,u}$ is an end of a restricted channel whose protocol the relation does not track. A match $\Xi(o) = i{:}\,S_x^{a,m,u}$ asks a protocol and fails on $\cdot$. A match $\Xi(o) = i{:}\,?_x^{a,m,u}$ accepts both. The deadlock-free instance has no $\cdot$ entries and no owners, so its $\Xi$ is the interface.

Views, all derived.
$$\begin{array}{ll}
\Sigma = \mathsf{ifc}_C(\Xi) = \{ o \mapsto S_x \mid \Xi(o) = i{:}\,S_x^{a,m,u},\ \mathsf{chan}(o) \notin C \} & \text{the interface, } \Sigma = \Xi \text{ in the deadlock-free instance} \\
\lfloor \Xi \rfloor (o) = S_x^{a,m,u} \text{ for } \Xi(o) = i{:}\,S_x^{a,m,u} & \text{owners dropped, a } \Theta \text{ (Rocq: hview)} \\
\Xi(i) = \{ o \mid \Xi(o) = i{:}\,?_x^{a,m,u} \} & \text{the ends of thread } i \\
\Xi|_i = \lfloor \Xi \rfloor \text{ on } \Xi(i) & \text{the environment of thread } i \\
\mathsf{pt}(o) = x \text{ for } \Xi(o) = i{:}\,?_x^{a,m,u} & \text{one lookup} \\
\mathsf{idle}\,o \iff \Xi(o) = i{:}\,S_x^{a,m,u} \land S \doteq \mathsf{Skip} & \cdot \text{ is never idle} \\
i{:}\,\Theta & \text{tags every entry of } \Theta \text{ with } i
\end{array}$$
Correspondence to the Rocq. $\cdot$ is `sres`, $\Sigma$ is `mproj (hifc C Ξ)`, $\lfloor\Xi\rfloor$ is `hview`, $\Xi(i)$ is `holds`, $\mathsf{pt}$ is `hpt`. Nothing else is needed, and $\Sigma \sim_C \Xi$, $\Sigma^{\Xi}$, $\mapsto^{\circ}$ and the entry convention of 604d79f0 go.

### 3.2 The clause for end types

$$\infer{S' \approx S \qquad \lf{S' \lesssim S} \qquad \lf{a \leq a'}}{o \in \mathcal{V}^R_\beta\llbracket \{ o \mapsto S'_x\lfann{a'}{m}{u} \} \vdash S_x\lfann{a}{m}{u} \rrbracket}$$
Unchanged. This is the one place where a static claim meets a map entry. The type gives the bound $a$ and the exact $m, u$, the entry gives the exact $a'$, and the point and the tickets are equal. At P-Term the thread's $\Theta$ becomes $i{:}\,\Theta$, and at P-Connect the cut channels are forgotten, $\Xi = \mathsf{forget}_{C}(\Xi_1 \uplus \Xi_2)$.

### 3.3 Rule P and P-Stop

$$\infer[P]{\beta > 0 \qquad \mathsf{irred}\,P \Rightarrow \exists v.\ P = (\varnothing, \{v, (), \ldots, ()\}) \land v \in \mathcal{V}^R_\beta\llbracket \lfloor\Xi\rfloor \vdash T \rrbracket \\
\neg\mathsf{irred}\,P \Rightarrow \forall R' \sqsupseteq R.\ \mathsf{ready}_{R'}(\Sigma, P) \lf{{} \land \mathsf{ready}^{\Xi}_{R'}(P)} \land \forall ev, P'.\ P \xrightarrow{ev} P' \Rightarrow \mathsf{Step}^{R'}_{ev}(P') \\
\lf{\mathsf{tfree}\,T \land \mathsf{owned}(P, \Xi)}}{P \in \mathcal{P}^R_\beta\llbracket \Xi \vdash T \rrbracket}$$
P-Stop reads $\lfloor\Xi\rfloor$. An irreducible configuration has no restricted channel (`hifc_stop`), so $\lfloor\Xi\rfloor$ has no $\cdot$ and is a $\Theta$. The notation $\Sigma^{\Xi}$ is not needed anywhere else, so it goes.

### 3.4 Lowering and move through the thread view

$$\begin{array}{l}
\lf{\Xi' \leq \Xi -_{i,X} 1 \iff \mathrm{dom}\,\Xi' = \mathrm{dom}\,\Xi \land (\forall o \notin \Xi(i) \setminus X.\ \Xi'(o) = \Xi(o)) \land {}} \\
\qquad \lf{\forall o \in \Xi(i) \setminus X.\ \Xi(o) = i{:}\,?_x^{a,m,u} \Rightarrow \Xi'(o) = i{:}\,?_x^{a',m,u} \land (\mathsf{idle}\,o \Rightarrow a' = a) \land (\neg\mathsf{idle}\,o \Rightarrow a' < a)} \\
\lf{\Xi' = \Xi -_{i,X} 1 \text{ adds } a' + 1 = a \text{ where } a' < a} \qquad \lf{\Xi -_i 1 = \Xi -_{i,\varnothing} 1} \\[2pt]
\lf{\Xi' \leq \Xi -^{M}_{i \to j} 1 \iff \mathrm{dom}\,\Xi' = \mathrm{dom}\,\Xi \land (\forall o \notin M.\ \Xi'(o) = \Xi(o)) \land {}} \\
\qquad \lf{\forall o \in M.\ \Xi(o) = i{:}\,?_x^{a,m,u} \Rightarrow \exists a'.\ \Xi'(o) = j{:}\,?_x^{a',m,u} \land ((\mathsf{idle}\,o \land a' \leq m) \lor a' < a)}
\end{array}$$
These are `hdec`, `hlow`, `hlmax` and `hmove` with $?$ in place of the two shapes. The term-level $\Theta - 1$ of fig:term-rel lowers idle ends too, truncated at 0 (Lower-Skip), while `hdec` keeps them. So the two lowerings are not the same operation, and the figure should not claim reuse. Harmonizing them is a separate decision.

### 3.5 Readiness

$$\lf{\mathsf{ready}^{\Xi}_R(P) \iff \forall i, \ell, o, o'.\ E(i) \xrightarrow{\ell} \land o \in \mathsf{ends}(\ell) \land \neg\mathsf{atlink}\,E(i) \land o' \in \Xi(i) \setminus \{o\} \land \neg\mathsf{idle}\,o' \Rightarrow \mathsf{pt}(o) \prec_R \overline{\mathsf{pt}(o')}}$$
Identical to `hready`. $\mathsf{pt}$ is one lookup, which is what `hpt` does.

### 3.6 Q-Select, one update

$$\infer[Q\text{-}Select]{\Xi(o) \doteq \lf{i{:}\,}\oplus(S_1, S_2)_x\lfann{a}{m}{u} \qquad \lf{\Xi' \leq \Xi -_{i,o} 1} \qquad P'\ \mathsf{at}\ \Xi'[o \mapsto \lf{i{:}\,}(S_b)_{\overline{x \cdot \kappa_b}}\lfann{m}{m}{u}]}{\mathsf{Step}^R_{\lf{i:}\,\mathsf{select}_b\,o}(P')}$$
The result entry has the shape of the static result type of E-Select, $S'_{y}\lfann{m}{m}{u}$. Q-Branch, Q-Close and Q-Link read the same way. In the deadlock-free instance the shaded parts vanish and the rule is the one on main, with $\Xi$ for $\Sigma$.

### 3.7 Q-Send, lock-free part

$$\begin{array}{l}
\Xi(o) \doteq \lf{i{:}\,}(!\bar\xi\,U.S)_x\lfann{a}{m}{u} \qquad \Sigma \setminus o = \Sigma_v \uplus \Sigma_r \qquad \mathsf{sent}(\Theta_e, \Sigma_e) \\
\lf{\mathsf{out}_i(\Xi, \Sigma_v \cup \Theta_e, \Theta_v)} \qquad \lf{\Xi_1 \leq \Xi -_{i, \{o\} \cup \mathrm{dom}\,\Theta_v} 1} \qquad \lf{\Xi' = \mathsf{open}_{\Sigma_e}\big((\Xi_1 \setminus \mathrm{dom}\,\Theta_v)[o \mapsto i{:}\,S_{x^+}^{m,m,u}]\big)} \qquad \lf{\mathsf{matched}(\Xi, \Xi', \Theta_v, \Theta_e, \Sigma_e)} \\
\forall \gamma.\ \gamma + \chi(\mathsf{send}) \leq \beta \Rightarrow w \in \mathcal{V}^R_\gamma\llbracket \lfalt{\Sigma_v \cup \Theta_e}{\Theta_v} \vdash \mathsf{payload}(U, x) \rrbracket \\
(C \setminus \mathsf{chan}[\mathrm{dom}\,\Theta_e], E')\ \mathsf{at}\ \Xi' \qquad \Sigma' = (\Sigma_r \cup \Sigma_e)[o \mapsto S_{x^+}]
\end{array}$$
with
$$\begin{array}{l}
\lf{\mathsf{out}_i(\Xi, \Theta, \Theta_v) \iff \mathrm{dom}\,\Theta_v = \mathrm{dom}\,\Theta \land \forall o.\ \Theta(o) = S_y \Rightarrow \exists a', m, u.\ \Theta_v(o) = S_y^{a',m,u} \land {}} \\
\qquad \lf{(\Xi(o) = i{:}\,?_y^{a,m,u} \Rightarrow (\mathsf{idle}\,o \land a' \leq m) \lor a' < a)} \\
\lf{\mathsf{open}_{\Sigma_e}(\Xi) = \Xi[\bar o \mapsto j{:}\,S_y^{a,m,u} \mid \Sigma_e(\bar o) = S_y,\ \Xi(\bar o) = j{:}\,\cdot_y^{a,m,u}] \ \uplus\ \{\bar o \mapsto j{:}\,S_y^{a,m,u} \mid \Sigma_e(\bar o) = S_y \doteq \mathsf{Skip},\ \bar o \notin \mathrm{dom}\,\Xi\}}
\end{array}$$
$\mathsf{out}_i$ is `hsend_out` and the point of $\Theta_v(o)$ is read off $\Theta$, as the Rocq does. $\mathsf{open}$ is `hopen` written as what it does, the forgotten protocol of a dual that stays is filled in from $\Sigma_e$, and a channel with neither end held enters with an idle end at a chosen owner and counters. The last line states the interface of the successor as the deadlock-free rule does, $\Sigma' = \mathsf{ifc}_{C'}(\Xi')$ in the lock-free instance and $\Xi' = \Sigma'$ in the deadlock-free one. $\mathsf{matched}$ is unchanged.

### 3.8 Q-Recv and forget

$$\begin{array}{l}
\Xi(o) \doteq \lf{i{:}\,}(?\bar\xi\,U.S)_x\lfann{a}{m}{u} \qquad \lf{\Xi_0 = (\Xi -_{i,o} 1)[o \mapsto i{:}\,S_{x^+}^{m,m,u}]} \qquad \Sigma_0 = \Sigma[o \mapsto S_{x^+}] \\
\forall \gamma < \beta, \Theta_2, D.\ \mathsf{recv}(\Sigma_0, \Theta_2, D) \lf{{} \land \mathsf{arrive}(\lfloor\Xi_0\rfloor, \Theta_2)} \land w \in \mathcal{V}^R_\gamma\llbracket \Theta_2 \vdash \mathsf{payload}(U, x) \rrbracket \\
\qquad \Rightarrow (C' \cup D, E') \in \mathcal{P}^R_\gamma\llbracket \lfalt{(\Sigma_0 \cup \Theta_2) \setminus D}{\mathsf{forget}_D(\Xi_0 \uplus i{:}\,\Theta_2)} \vdash T \rrbracket \\[2pt]
\lf{\mathsf{forget}_D(\Xi) = \{ o \mapsto \Xi(o) \mid \mathsf{chan}(o) \notin D \} \cup \{ o \mapsto i{:}\,\cdot_x^{a,m,u} \mid \Xi(o) = i{:}\,S_x^{a,m,u},\ \mathsf{chan}(o) \in D,\ S \not\doteq \mathsf{Skip} \}}
\end{array}$$
$\mathsf{arrive}(\lfloor\Xi_0\rfloor, \Theta_2)$ is `mrecv_ok` on `hview` with $o$ at its next entry, exactly. The deviation recorded at p-obls ($\Xi_1$, "mrecv_ok reads hview of the whole map") disappears. $\mathsf{forget}_D$ is `hforget` in one line and takes no $\Theta$, because the point and the protocol it needs are in the entry.

### 3.9 Internal steps

$\Xi \longrightarrow_\tau \Xi'$ in place of $(\Sigma; \Xi) \longrightarrow_\tau (\Sigma'; \Xi')$. The link case writes the renamed entry once, $\Xi'(o_2) = j{:}\,S'_y{}^{a,m,u}$ with $S \lesssim S'$ when $o_2$ is an interface end and $\cdot$ when it is restricted, which is `hsty1` with `sres`. The creation case writes $\Xi \uplus \{c^+ \mapsto i{:}\,\cdot_y^{m_1,m_1,u_1},\ c^- \mapsto i{:}\,\cdot_{\bar y}^{m_2,m_2,u_2}\}$. The send and select cases write the acted ends as $i{:}\,\cdot_{x^+}^{m,m,u}$, the shape `hstep` has. No case touches a second map.

### 3.10 Layers

The deadlock-free instance is the unshaded text with $\Xi = \Sigma$. The lock-free instance adds, in this order, the owner tag and counters on every entry, the restricted ends as $\cdot$ entries, and the shaded premises. The theorem that makes the layering exact is `Pm_none_rel`, the deadlock-free relation reads $\Xi$ only through $\mathsf{ifc}_C$. The prose can say this in one sentence in def:rel-anatomy and drop the bullets on $\Sigma$ versus $\Psi$ in def:lf-rel.

### 3.11 What the author gives up

The judgment head no longer shows $\Sigma$ beside $\Xi$. The interface is present as a view, and every deadlock-free premise still reads $\Sigma(o)$, but the reader learns that $\Sigma$ is $\mathsf{ifc}_C(\Xi)$ from one line of notation instead of from the head. The $\cdot$ entries are visible in the lock-free figures. They are the honest content of the Rocq, and the alternative is the glue of D2 or the two shapes of D2'.

## 4. Costs

### 4.1 Rocq

D1 as presentation. No `.v` file changes. The map records $\cdot$ as `sres` (the p.xi note already says this) and drops the deviations on $\Sigma \sim_C \Xi$ and on $\Xi_1$ at p-obls.

D1 with an honest Rocq, the protocol field of `hentry` as `option sty`. Sites by `grep -rw` over theories/. `sres` 115 sites in 15 files, `hk_shape` 33 in 11, `hview` 162 in 23 (its codomain `menv` needs a protocol, so `mrecv_ok`, `hk_cap`, `hk_tsum` and `mpairi` move to an option-protocol entry or `hview` fills `sres` back in, which defeats the change), `hentry` 104 in 14, the projection `.2.1.1` 89 sites. Estimate 350 to 450 lines across relation/Relation.v, compat/HeldForms.v, compat/ConnectLink.v, compat/Fusion.v and lockfree/PAdequacy.v. Not worth doing for the paper. The deviation is one word.

D2 and D2'. No Rocq change, as now. The deviations stay.

D3. Every definition over `held` in Relation.v 1450 to 1900 (about 40 definitions with a `held` argument, 23 with `menv`) changes signature, and 3809 lines outside Relation.v mention $\Xi$ (compat/Fusion.v 1483, HeldForms.v 328, ConnectLink.v 284, ConnectSteps.v 253, ConnectCross.v 211, PAdequacy.v 163). This is a rewrite of the lock-free compatibility layer.

The static process split $\eta$ beside $\Sigma$. `iann` has 36 sites in 19 files. Folding it into `senv` entries is feasible but touches `ptyped`, `tenv_ofk` and ConnectN.v for no gain in the figures. Keep it recorded.

### 4.2 Figures and map

Math lines without comments. Main has proc-conds.tex at 89 and proc-obl.tex at 72, 604d79f0 has 92 and 72 (its own count).

D1 removes from fig:proc-conds the $\Sigma \sim_C \Xi$ line, the $\Sigma^{\Xi}$ and $\mapsto^{\circ}$ notations, the entry convention and the $\mathsf{pt}$ line of 604d79f0, and the $\Theta$ argument of $\mathsf{forget}$ (one line in place of two). $\mathsf{open}$ gains one explicit line. Estimate 92 to about 82. In fig:proc-obl the offers lose one update each and Q-Recv loses the $\Sigma_0$ and $\Xi_0$ pair in its successor, estimate 72 to about 66. In fig:proc-next the pair $(\Sigma; \Xi)$ becomes $\Xi$ throughout and the link cases stop writing $\Sigma'$ separately, estimate 3 lines fewer. The talk frames on the process relation follow one for one.

Map. Blocks p-rel, p-obls, p-held, p-next and sj-all. Notes p.cons, p.withc and p.reset go, p.xi records $\cdot$ as `sres`, p.open returns as the one-line $\mathsf{open}$, the p-obls deviation on $\Xi_1$ goes. The prose list in .claude/notes/paper/prose-stale-held-map.md grows by def:rel-anatomy (table rows $\Sigma$ and $\Psi$ become one row $\Xi$) and def:lf-rel (bullets two and three merge).

## 5. Literature precedents

Fused end types with ordering and counting annotations are the norm in the syntactic systems. Padovani's linear channel types carry polarity, message type, multiplicity, priority and tickets in one type (padovani2014deadlock, p3), and a send removes a ticket from every linear channel type in the message (p7). Kobayashi's usages attach the obligation level as superscript and the capability level as subscript to each action inside the channel type (kobayashi2006new, p5). Dardha and Gay annotate every type constructor with a priority, $A \otimes^{o} B$ (dardha2018new, p4). None of them keeps a static map beside the context for per-channel data. Kobayashi's judgment $\Gamma \vdash_{\prec} P$ carries a creation-order relation on names (kobayashi2006new, p10), which is the analogue of our $W$, a relation and not per-end state.

The capability split has its own motive. L3 types allocation as $\exists\rho.\ \mathsf{Cap}\,\rho\,\tau \otimes {!}(\mathsf{Ptr}\,\rho)$ and hides location constants under the existential (morrisett2005linear, p9). Alias types keep $\mathsf{ptr}(\eta)$ in $\Gamma$ and $\{\eta \mapsto \tau\}$ in a constraint set $C$ (smith2000alias, p6 and p10). Both exist for unrestricted pointers and strong update, which linear ends do not have.

Semantic session typing fuses the protocol into the type and hides the state behind an ownership connective. Hinrichsen et al. define $\mathsf{chan}\,S \triangleq \lambda w.\ w \rightarrowtail S$ (hinrichsen2021machinechecked, Fig. 1, p180), and a channel creation yields $c \rightarrowtail prot$ and $c' \rightarrowtail \mathsf{dual}(prot)$ (p181), so duality is two ends and no stored field. The state behind $\rightarrowtail$ is Iris ghost state, not a map in the relation. In our first-order setting the entry $\Xi(o)$ is that state, and $\mathcal{V}$ at an end type is the connective. Actris is affine and proves no deadlock freedom (hinrichsen2022actris, p18), so it has no analogue of $\Xi$.

The deadlock-free relation this work extends indexes $\mathcal{P}$ by the interface $\Sigma$ and restricts topology only there. Q-Send splits $\Sigma$ into the part of the continuation and the part of the extruded ends (dosualdo2026logical, p15), and the interface is the only place the relation constrains topology (p14). D1 keeps $\Sigma$ as that interface, now a view.

Connectivity graphs keep ownership as graph edges labelled with protocols. $\mathsf{out}(G, v)$ is a finite map from vertices to labels, what $v$ owns and at which type, and $\mathsf{in}(G, v)$ forgets who owns $v$ (jacobs2022connectivity, p11). Well-formedness is a local predicate over outgoing edges under an existentially hidden graph (p20), and the separation-logic $\mathsf{own}(\Sigma)$ replaces disjointness side conditions (p12). This is the thread view $\Xi(i)$ with the owner as the edge source, and the reason D1 keeps the owner as a tag rather than a map of its own.

All facts cited are in the store under the keys given. No new page was read in this run, so no fact was added.

## 6. Order of work, if adopted

1. Decide D1 against D2'. The decision is about the judgment head and the visible $\cdot$ entries, everything else follows.
2. Figures proc-obl.tex, proc-conds.tex, proc-next (second figure of proc-conds.tex), notation.tex (drop `\hcons`, `\erasethr` stays, add a macro for $\cdot$ and for $\mathsf{ifc}_C$).
3. Map blocks and notes as in §4.2, check.sh, gen, paper, supplement, talk.
4. Prose def:rel-anatomy and def:lf-rel last, by the author.
