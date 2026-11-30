# Faithfulness of the map

Generated from docs/explorer/map.json at 88f0ae7f by map-faithfulness.py. Do not edit by hand.

check.sh confirms that every cited Rocq name exists. No tool compares a formula with the statement it cites. The formulas are checked by hand. The differences below are the recorded ones.

| kind | count |
|---|---|
| other | 1 |
| simplified | 13 |
| merged | 13 |
| renamed | 56 |
| notation | 74 |

## Statements with no Rocq counterpart (other, 1)

- **block fu-vs** (`MRelA`, `marg`, `mnone_indep`, `MEsteps_none_iff`, `Ebody`, `Erel_iff`). `MRelA` is one `osfix` over `marg`, whose value and term arguments have the mode `cm : option fuel`. Mode `None` is the relation of deadlock freedom and of liveness, mode `Some N` the lock-free one. `MEsteps_none_iff` and `mnone_indep` show that mode `None` reads only the session types and points, so the counter-free clauses `Ebody` and `Erel_iff` keep their statements.

## The map says less than the Rocq (simplified, 13)

- **block t-lf-wf** (`wok`, `swf`, `wfit`, `wstrict`, `wranked`). The Rocq asks `wok N W` of process typing, which is `swf W` at a finite bound. The induction behind the fundamental theorems reads worlds under `wfit N W`, which is `wstrict W`, or `wranked W` with $N$ finite and excluded middle. The lock-free view shows the ranked case only.
- **block p-typing** (`wok`, `sacyc`, `swf`). The Rocq premise is `wok N W`, which is `sacyc W` at $N = \infty$ and `swf W` at a finite $N$. The lock-free view shows the finite case as $\mathsf{ranked}\,W$, and the deadlock-free view the case $N = \infty$ as $\mathsf{cons}\,W$.
- **block p-typing** (`iann`, `tenv_ofk`, `ptyped_iann_local`, `p_connect_iann`). The Rocq keeps the credits and tickets of the interface ends in a map `iann` beside $\Sigma$ and lifts $\Sigma$ to a context of ends by `tenv_ofk`. The map writes them into $\Sigma$, $o : S_x^{a,m}$ with $\mathsf{tk}(o) = m$. A derivation reads `iann` only at the ends of its interface and of its restricted channels (`ptyped_iann_local`, `p_connect_iann`), so each component may annotate its own interface.
- **block v-rel** (`menv`, `Em_cle`, `Vm_cle`, `Em_credits`). The Rocq environment `menv` gives each end its session type, point, exact counter and tickets, and the clauses read the exact counter. The map reads the counter entry as a credit, a lower bound. The relation is upward closed in the counters and the cost bound (`Em_cle`, `Vm_cle`), so a premise at counters equal to the credits gives each larger counter (`Em_credits`).
- **block e-rel** (`cact`, `fspare`, `idle_at`, `idle`). `cact` asks of an action on o that o is held and `idle_at` fails, and `fspare` of each other end and `1 ≤ d`. The map writes $\mathsf{spare}(\Theta \setminus o, \varepsilon)$ and leaves the rest to $\Theta(o) \doteq$ the action type. The Rocq name of $S \doteq \mathsf{Skip}$ is `idle`.
- **block e-obl** (`plink`). `plink` asks $S \lesssim \overline{S'}$ for the two linked ends in either order, the map writes the order of $o_1, o_2$.
- **block e-obl** (`mo_spawn`, `MVarr`). `mo_spawn` reads the thunk through `MVarr` at credit 0, frame $\infty$, upper point $\top$ and lower point $\bot$, which is V-Arrow at that type.
- **block e-obl** (`mat_cost_V`). `mat_cost_V` reads the payload at each level $\gamma < \beta$ with $\gamma + \kappa(\mathsf{send}) \leq \beta$ or $\gamma = 0$, and at $\beta$ when the send is free. The level 0 is the truncated level of finite indices.
- **block soup** (`soup_consistent`, `soup_gen`). $\mathsf{wa}$ names the other conjuncts of `soup_consistent`, the fields `sp_owner` to `sp_sigcap` of `soup_gen`. Its note lists each conjunct.
- **note se.r0** (`lock_free`, `erase`). `lock_free` asks `erase (r 0) = p` of the `config` `r 0` and the `proc` `p`, so a run may start at each naming of the threads of $P$. The map starts it at $P$. The Rocq form implies the map form, which takes $r_0 = P$.
- **note tp.msunion** (`proc`, `erase`). The Rocq composes two `proc`s and adds their multisets of terms. The map composes processes at disjoint thread names, whose union erases to that sum.
- **note P-Term.ann** (`iann`, `p_term`). The Rocq reads the credit and tickets from `iann`, the map from the entry of $\Sigma$.
- **note tp.tk** (`iann`). The Rocq reads the tickets as the second component of `iann` at $o$.

## One notion in the map, two in the Rocq (merged, 13)

- **block syn-procs** (`proc`, `config`, `erase`). The Rocq has two kinds of processes. `proc` pairs a set of channels with a multiset of terms, `config` with a finite map from thread names to terms, and `erase` forgets the names. The map shows one kind, `config`. Where the Rocq states a definition for `proc`, the map states it for $P$ and means `erase` of $P$.
- **block w-world** (`sworld`, `world`, `wmodels`, `wstrict_of`). The Rocq has two types of world, `sworld` with constants and facts for typing and `world` with bases and a strict order `w_ord` for the relation, linked by `wmodels`. The map shows one notion. A world of the relation is the world whose facts are its order, because a strict order that contains program order is the order it generates, so no generality is lost. A consistent world of typing gives a world of the relation with its own order, `wstrict_of`, as [[w-ext]] states.
- **block w-order** (`sw_lt`, `w_lt`). The Rocq orders a world of typing by `sw_lt`, the closure `tc (swstep W)`, and a world of the relation by `w_lt`, which is program order or `w_ord` between points of its bases. Both are $\prec_W$ of the one notion, because `w_ord` is transitive and contains program order on the points of its bases.
- **block w-ext** (`swext`, `wext`, `wmodels`, `aw_W`, `dmodels_exists`, `wstrict_of`). The Rocq extends a world of typing by `swext`, which asks the facts themselves, and a world of the relation by `wext`, which asks the order. Inclusion of facts implies inclusion of orders, and the map uses the order for both. The Rocq relates a world of typing to a larger world of the relation by `wmodels`, the constants among the bases and each fact in the order of the larger world. That is the inclusion of orders, because that order is transitive and contains program order, and the map writes it $W \sqsubseteq W'$ with $W'$ consistent. The growth `aw_W` of a world of the relation closes its order transitively, and the map adds the facts, whose order is the same closure. The consistent extension of a consistent world is `dmodels_exists`, through `wstrict_of`.
- **block r-new** (`e_new`, `e_new_fld`). The Rocq has two constructors, e_new for a fresh base with a constraint and e_new_fld for a field without one. The map shows one rule whose triple $(y, \bar\iota, C)$ picks the case. The fresh base is the point variable $\iota$, which the Rocq writes `pvar 0` under the one binder of `TEx LBot 1 C`. With no bound point and the empty constraint $\varnothing$ the existential is the plain product, so the field case is e_new_fld as stated.
- **block soup** (`kenv`, `sp_pts`, `ctrs`, `kres`). The Rocq builds the thread environment `kenv A K t` from the session types and points of `A` and the counters and tickets of `K` (`ctrs`, `kres`). `sp_pts` gives `A` the points of `K`.
- **note proc.proc** (`proc`, `config`). The Rocq keeps `proc`, with a multiset of terms, beside `config`, with named threads. The map shows `config` and reads each definition on `proc` at the erasure of $P$.
- **note w.world** (`sworld`, `world`). The Rocq has `sworld` for typing and `world` for the relation, shown as one notion in [[w-world]].
- **note w.rlt** (`w_lt`, `sw_lt`). `w_lt` orders a world of the relation and `sw_lt` a world of typing. Both are $\prec_W$ of [[w-order]].
- **note w.ext** (`swext`, `wext`). `swext` extends worlds of typing by their facts and `wext` worlds of the relation by their order. The map uses the order for both, as [[w-ext]] states.
- **note w.ext** (`wmodels`, `wmodels_lt`). `wmodels` relates a world of typing to a world of the relation, which is consistent by its type. It asks the constants among the bases and each fact in the order of the larger world, which is ${\prec_W} \subseteq {\prec_{W'}}$ by `wmodels_lt`. The map writes this relation as $W \sqsubseteq W'$ with $\mathsf{cons}\,W'$.
- **note E-New.pos** (`e_new`, `e_new_fld`). The two constructors e_new and e_new_fld are the two cases of the triple.
- **note sp.delta** (`kenv`, `sp_pts`). The Rocq builds $\Theta_t$ as `kenv A K t` from the session types and points of `A` and the counters and tickets of `K`. `sp_pts` gives `A` the domain and the points of `K`.

## Renamed (renamed, 56)

- **block ty-payload** (`payload_at`). The Rocq function `payload_at m T x` takes the number $n$ of binders as its argument $m$. The map writes $T[x\cdot\bar\iota]$, as the paper does, and keeps $m$ for tickets.
- **block w-wf** (`sacyc`). $\mathsf{cons}$ is `sacyc`. A world is consistent exactly when its order has no cycle.
- **block w-wf** (`swf`). $\mathsf{ranked}$ for a world of typing is `swf`, which is `wf` of relation/Ranks.v at the order of the world, the existence of a rank function.
- **block t-agecap** (`tage`, `lage`, `thage`). The Rocq calls $T - c$ aging (`tage`, `lage`, `thage`). The map says that the credits drop by the cost and names the rules Lower-Free, Lower-Credit, Lower-Skip and Lower-Arr.
- **block t-agecap** (`idle`, `idle_at`). The Rocq writes the predicate $S \doteq \mathsf{Skip}$ as `idle S`, and `idle_at` for the end entry of a context of ends. The map follows the paper, an end at such an $S$ has no action left.
- **block e-rel** (`Em`). The Rocq calls the cost bound the frame `d` of `Em`, a value in $\mathbb{N} \cup \{\infty\}$.
- **note syn.values** (`is_val`). The Rocq writes the injections as `Inj`, shown as $\mathsf{inj}_i$, and `is_val` decides which terms are values.
- **note end.ech** (`ech`). The Rocq calls $\mathsf{chan}$ `ech`.
- **note proc.proc** (`config`). The Rocq type `gmap nat expr` of the threads is shown as $\mathbb{N} \rightharpoonup \mathsf{Expr}$, with $\mathsf{Expr}$ for the type `expr` of terms.
- **note pt.const** (`NConst`). The Rocq writes a constant as a natural number, `NConst n`. The map writes $\rho$, as the paper does.
- **note sx.kappai** (`bfield`). The Rocq indexes the two branches by booleans, `false` for the first and `true` for the second. `bfield false` is $0$ and `bfield true` is $1$, shown as the fields $\kappa_1$ and $\kappa_2$. The relation keeps the booleans and writes $(\mathsf{if}\ i\ \mathsf{then}\ S''\ \mathsf{else}\ S')$ for $S_i$.
- **note ev.event** (`event`). The constructors `EvSolo`, `EvSync` and `EvOffer` of `event` are shown as $\mathsf{solo}$, $\mathsf{sync}$ and $\mathsf{offer}$.
- **note ev.tau** (`ev_tau`, `itstep`). `ev_tau` holds of the events whose process label is `PTau`, shown as a set of events. $\mathsf{Event}$ is the type `event`.
- **note sty.skip** (`idle`, `idle_dual`). The Rocq writes $S \doteq \mathsf{Skip}$ as `idle S`, and the lemma `idle_dual` states that dual types agree on the predicate.
- **note sty.seqv** (`seqv`). The relation `seqv` is shown as $\approx$. It is `sequiv` after `sty_df`, which is the identity on the types of the deadlock-free view.
- **note ty.payload-at** (`payload_at`). The Rocq function `payload_at m T x` takes the number $n$ of binders first. The map writes $T[x\cdot\bar\iota]$, as the paper does.
- **note ann.tsum** (`tsum_ok`). $\mathsf{tk}(o)$ reads the tickets of the end $o$, and `tsum_ok` states the bound on their sum.
- **note w.tree** (`in_tree0`, `in_tree`, `pt_unroot`). $\mathsf{tree}(\rho)$ is the set of points with base $\rho$, which `in_tree0` states for the base of the variable $0$ and `in_tree m` for the variables below $m$.
- **note w.lt** (`sw_lt`, `swstep`). `sw_lt` is defined as `tc (swstep W)`, shown as $\mathsf{tc}$ of the facts and program order.
- **note w.lfworld** (`swf`, `wf`). $\mathsf{ranked}$ is `swf`, which is `wf` of relation/Ranks.v at the order of the world.
- **note w.restrict** (`croot_in`). $\mathsf{base}(x) \in A \cap S$ is the Rocq predicate `croot_in`, which asks the base of $x$ to be a constant in the set.
- **note w.R7** (`acyc_join_iff`, `wf_join_iff`, `wok_join_iff`). $\mathsf{cons}$ is `sacyc` and $\mathsf{ranked}$ is `swf`. `acyc_join_iff` and `wf_join_iff` state the two equivalences, and `wok_join_iff` combines them by the bound.
- **note w.acyc** (`sacyc`, `w_ord_irrefl`). $\mathsf{cons}$ is `sacyc` for worlds of typing. A world of the relation is consistent by `w_ord_irrefl`.
- **note w.models** (`dmodels_exists`, `wstrict_of`, `wmodels_exists`). $\mathsf{world\_wf}$ and $\mathsf{cons}$ stand for `sworld_wf` and `sacyc`\inmode{lf}{, and $\mathsf{ranked}$ for `swf`}. `dmodels_exists` gives a strict world of the relation that extends $W$, `wstrict_of`, which is $W$ with its own order.
- **note new.rank** (`new_ok`, `gen_new_rel`, `in_tree0`, `ctx_pt`). $\mathsf{rankable}_{\Gamma}(\bar\iota, C)$ names `well_founded (new_step C) ∧ ∃ Sr, gen_new_rel W Γ C Sr`, the part that `new_ok` adds at a finite bound. $\mathsf{tree}(\iota)$ stands for the points that `in_tree0` describes, and $\mathsf{Point}_{\Gamma}$ for the points of the context that `ctx_pt` gives.
- **note tj.hage** (`thage`, `lage`). $\mathsf{def}(H - c)$ stands for the Rocq relations `thage` and `lage`, which lower the credits of the ends and the closures of $H$ by $c$ and which the Rocq calls aging.
- **note lfi.measure** (`we`, `lf_rank`, `lf_adequacy`). $x$ is the point of $o$ that `we` reads from the ownership map.
- **note age.idle** (`idle`). The Rocq writes the premise as `idle S`.
- **note ct.give** (`c_give`). The cost field `c_give` applies to $\mathsf{send}$, $\mathsf{select}$ and $\mathsf{close}$, which the formula names by their keywords.
- **note ct.takek** (`c_take`). The cost field `c_take` applies to $\mathsf{recv}$ and $\mathsf{branch}$, which the formula names by their keywords.
- **note ct.sync** (`ev_cost`). $\kappa_\ell$ is `tcost κ ℓ` and $\kappa_\sigma$ is `scost κ σ`.
- **note rel.lfp** (`Eind`, `Pind`). $(\mathsf{lfp})$ marks the least fixpoints, the inductive types `Eind` and `Pind`.
- **note rel.vsize** (`tsize`, `Vtop`, `RelA`, `osfix`). The Rocq builds the levels with `osfix` in `RelA` and measures types with `tsize`, written $\mathsf{size}$. `Vtop` unfolds `Vbody` with the bound $\mathsf{size}\,T + 1$, which is the recursion on the size within a level.
- **note E.stop** (`Ebody`). $(\mathsf{stop})$ labels the first clause of `Ebody`.
- **note E.ready** (`Ebody`). $(\mathsf{ready})$ labels the second clause of `Ebody`, and $\mathsf{irred}$ is the Rocq predicate `irred`.
- **note E.step** (`Esteps`, `Eobl`). $(\mathsf{step})$ labels the clause that `Esteps` and `Eobl` state.
- **note rd.offered** (`offered_t`, `offered_p`). `offered_t`$\,\Theta\,t\,o$ also asks $o \in \mathrm{dom}\,\Theta$. The map writes it as $o \in \mathsf{offered}\,t$ and takes the restriction to $\Theta$ in $\Theta|_{\mathsf{offered}\,t}$ and $\Theta \setminus \mathsf{offered}\,t$.
- **note rd.value** (`ready_t`). $\mathsf{Val}$ is the set of terms that `is_val` accepts, and $\Theta|_{\mathsf{offered}\,t} = \varnothing$ stands for $\forall o.\ \neg$`offered_t`$\,\Theta\,t\,o$.
- **note rd.below-rest** (`below_rest`). $\Theta|_{\mathsf{offered}\,t} \prec_W \overline{\Theta \setminus \mathsf{offered}\,t} \cup F$ writes `below_rest` with sets of points in place of its two quantified clauses.
- **note rd.p-term** (`ready_p`). $\Sigma|_{\mathsf{offered}\,P} = \varnothing$ stands for $\forall o.\ \neg$`offered_p`$\,\Sigma\,P\,o$.
- **note rd.above-offered** (`above_offered`). The map quantifies over the dual points $\overline{\Sigma \setminus \mathsf{offered}\,P}$ and the points $\Sigma|_{\mathsf{offered}\,P}$, where `above_offered` quantifies over the ends.
- **note P-Stop** (`Pclauses`). $(\mathsf{stop})$ labels the first clause of `Pclauses`.
- **note P-Ready** (`Pclauses`). $(\mathsf{ready})$ labels the second clause of `Pclauses`, and $\mathsf{pirred}$ is the Rocq predicate `pirred`.
- **note P-Step** (`Psteps`). $(\mathsf{step})$ labels the clause that `Psteps` states.
- **note Q-Send.split** (`send_split`). The Rocq calls $\mathsf{opened}$ `send_split`.
- **note Q-Recv.ok** (`recv_ok`). The Rocq calls $\mathsf{matches}$ `recv_ok`.
- **note Q-Recv.back** (`recv_back`). The Rocq calls $\mathsf{closed}$ `recv_back`.
- **note Q-Recv.env** (`recv_env`). The Rocq calls $\mathsf{iface}$ `recv_env`.
- **note Q-Link** (`q_close`, `q_select`, `q_branch`, `q_link`). Q-Close, Q-Select, Q-Branch and Q-Link are the clauses `q_close`, `q_select`, `q_branch` and `q_link`, shown as the term obligations they repeat.
- **note sp.hold** (`hold`). $K$ maps an end to a record `hold` of thread, point, counter and tickets, shown as a tuple in $\mathbb{N} \times \mathsf{Point} \times \mathbb{N} \times \mathbb{N}$.
- **note sp.own** (`soup_consistent`). $\mathsf{wa}$ names the conjuncts of `soup_consistent` other than `sp_pts`, which $A : K$ states.
- **note new.wf** (`new_ok`). $\mathsf{wf}$ is `well_founded` of the Rocq standard library, which `new_ok` applies to `new_step C`.
- **note sem.frames** (`frame`, `fill_frame`). The constructors `FAppL`, `FAppR`, `FPairL`, `FPairR`, `FLetU`, `FLetP`, `FInj`, `FCase` and `FOp` of `frame` are written as terms with a hole, and `fill_frame f e` as $f[e]$.
- **note p.hop** (`mhop`). The Rocq calls $\mathsf{hop}$ `mhop`.
- **note p.pair** (`mext`, `mrecv_ok`, `mpair`, `mwf`). The Rocq calls $\mathsf{pair}_N$ `mext` at a send and `mrecv_ok` at a receive, both through `mpair`, and states the bound on views as `mwf`.
- **note p.relink** (`mixfit`, `mtau_env`). The Rocq calls $\mathsf{relink}_N$ `mixfit`, and `mtau_env` applies it at a mixed link.

## Notation (notation, 74)

- **block syn-terms** (`Var`, `Lam`, `LetP`, `Case`, `Box`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block syn-let** (`ELet`). Derived form. Syntax.v defines `ELet e1 e2` as `LetP (Pair e1 EUnit) (LetU (Var 0) (rename S e2))`, the pair elimination and unit elimination shown.
- **block syn-values** (`is_val`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block syn-procs** (`erase`). $P \sim P'$ stands for `erase` $P$ $=$ `erase` $P'$. Two finite maps have the same multiset of terms exactly when a bijection of their domains maps one to the other.
- **block sem-head** (`Var`, `Lam`, `LetP`, `Case`, `Box`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box. Substitution $e[v/w]$ is the Rocq `subst`.
- **block ty-equiv** (`seqv`, `sequiv`, `sty_df`). The deadlock-free view shows one equivalence, $\approx$ for `seqv`. `seqv` compares two session types after `sty_df`, which is the identity on the types of that view, so `seqv` and `sequiv` coincide there. The lock-free view shows both.
- **block ty-heads** (`heads`, `hbot`, `lbound`, `ubound`, `lb_heads`). The Rocq has `heads T`, a finite set of points, and `hbot T`, a flag set when $T$ holds a closure or an existential at the lower bound `LBot`. The bounds are `lbound` with `LNone`, `LBot`, `LPt x` and `ubound` with `UNone`, `UPt x`, `UTop`. The map writes $l = \top$ for `LNone`, $l = \bot$ for `LBot`, $u = \bot$ for `UNone` and $u = \top$ for `UTop`. It writes $\mathsf{ap}(T)$ for `heads T` with $\bot$ added when `hbot T` holds and $\top$ added for each closure or existential at `LNone`. $\bot$ lies below each bound and $\top$ above each bound. Each check that reads a bound is then one comparison with a set, as [[t-side]] states, and it agrees with the Rocq case by case.
- **block w-wf** (`sworld_wf`, `sacyc`, `swf`). The map folds `sworld_wf` into $\mathsf{cons}$ and $\mathsf{ranked}$. The Rocq states `sworld_wf W` as a separate conjunct next to `sacyc W` and `swf W`, and the term-level theorems ask `sworld_wf W` alone, which the map writes $\mathsf{world\_wf}\,W$.
- **block t-judgment** (`sf_unionb`). The Rocq writes $F \triangleleft H$ as `sf_unionb F (heads H) (hbot H)`, which adds the heads and sets the rest to `RAll` when `hbot H` holds. The map adds $\bot$ to the set instead. Both make each $x \prec F$ fail, as [[t-side]] states.
- **block t-contexts** (`sfuture`, `frest`). The Rocq future `sfuture` is a pair of a finite set of points and an optional rest, with `frest` = `RAbove u | RAll`. The map writes $X \cup {\vartriangle}v$, with $v = u$ for `Some (RAbove u)`, $v = \bot$ for `Some RAll` and $v = \top$ for `None`. The map lets $X$ hold the bounds $\bot$ and $\top$ as well, where the Rocq sets the rest to `RAll` for a held value with `hbot` and adds nothing for a closure at `LNone`. The rules read a future only through $u \prec F$ of [[t-side]], the union of [[t-judgment]] and the instantiation of points, and each comparison agrees. The semantic judgment of [[sj-all]] denotes a future by a set of points, which drops the bounds of $X$ and reads $\bot \in X$ as the rest `RAll`.
- **block t-contexts** (`hctx`, `hyps`, `fl`, `slt`). $\Gamma$ is `hctx`, a list of pairs `(C, xs)` that the map writes $C[\bar x]$. The three rules are the constructors `fl_w`, `fl_h` and `fl_trans` of `fl`, and `slt` is `fl`. Program order enters through `fl_w`, because the order of each world contains program order.
- **block t-side** (`ub_below_u`, `ub_below_s`, `rest_below`, `below_ty`, `lbx_below_h`). The Rocq states these checks by cases on the bounds, and the map reads each case as one comparison, with $\bot$ below and $\top$ above each bound. `ub_below_u` gives `UNone` no condition, which is $\bot \prec F$, and `UTop` the empty future `(∅, None)`, which is $\top \prec F$. For `UPt x` it asks `ub_below_s`, $x$ below each point of the set and `rest_below x r`. That is $x \preccurlyeq u$ for `RAbove u`, false for `RAll` and nothing for no rest, the three values of $x \preccurlyeq v$ at $v = u$, $v = \bot$ and $v = \top$. `below_ty` asks `hbot T = false` and $x$ below each head, which is $x \prec \mathsf{ap}(T)$ with $\bot \in \mathsf{ap}(T)$ for `hbot`. `lbx_below_h` gives `LBot` no condition, `LNone` no head and no `hbot`, and `LPt x` the bound $x \preccurlyeq y$ for each head and no `hbot`. Each case is $l \preccurlyeq \mathsf{ap}(H)$, because $\bot \preccurlyeq y$ holds for each $y$, $\top \preccurlyeq y$ only for $y = \top$, and $x \preccurlyeq \bot$ for no point $x$.
- **block r-fun** (`e_abs`, `e_app`, `abs_fut`, `lbx_below_h`, `ub_below_u`). E-Abs types the body under `abs_fut ub`, which is `(∅, Some RAll)` for `UNone`, `(∅, Some (RAbove u))` for `UPt u` and `(∅, None)` for `UTop`. Each is the future ${\vartriangle}u$ of [[ty-heads]]. Its premise on $l$ is `lbx_below_h`, which is $l \preccurlyeq \Delta$ of [[t-side]] in each case, and E-App asks `ub_below_u`, which is $u \prec F$.
- **block r-fun** (`e_abs`, `e_app`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block r-data** (`e_letp`, `e_case`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box. The Rocq context lists the new entries before $\Delta_2$.
- **block r-boxes** (`e_box`, `e_force`, `rest_of`, `ubound_of`, `ub_below_s`). The upper point of a box is an optional point in the Rocq, and the map writes $\bot$ for none. The body runs under `(∅, Some (rest_of ub))`, which is ${\vartriangle}u$. The thunk of a forced box has the arrow upper point `ubound_of ub`, which is $u$ itself, and E-Force asks `ub_below_s`, which is $u[\bar x] \prec F$.
- **block r-ex** (`cons_open`, `bridge_at`, `cons_open_conservative`, `conserv`, `cons_open_iff`). $\mathsf{conserv}_{\Gamma}(\bar\iota, C)$ is `conserv W Γ m C`, stated over the points of $\Gamma$ shifted past the $m$ binders, which are the points outside the tree. The typing rules check the finite form `cons_open W Γ m C`. It asks $\Gamma$ to derive $z \prec y$ for each path `bridge_at` from an old point $z$ to an old point $y$. Such a path uses one fact of $C$, or it enters the tree by a fact of $C$, follows facts of $C$ and program order inside the tree and leaves by a fact of $C$. `cons_open_iff` proves `cons_open` and `conserv` equivalent for a world whose facts lie at constant bases.
- **block r-new** (`acyc_new`, `cons_open`, `cbridge`). The Rocq bundles the premises as `acyc_new W Γ C`, which is $\mathsf{acyc}_{\bar\iota}(C) \land \mathsf{conserv}_{\Gamma}(\bar\iota, C)$, and `new_ok N W Γ C`, which adds $\mathsf{rankable}_{\Gamma}(\bar\iota, C)$ at a finite bound as `well_founded (new_step C) ∧ ∃ Sr, gen_new_rel W Γ C Sr`. The second clause of `acyc_new` is `cons_open W Γ 1 C`, the finite form of $\mathsf{conserv}_{\Gamma}(\bar\iota, C)$ at one base, as [[r-ex]] states. The field case has no such premise in the Rocq, and $\mathsf{acyc}_{\cdot}(\varnothing)$ and $\mathsf{conserv}_{\Gamma}(\cdot, \varnothing)$ hold.
- **block t-subs** (`e_contract`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box. The Rocq contraction renames the index $1$ to $0$.
- **block e-obl** (`mtick`, `fspare`). $\Theta - 1$ is `mtick`, which lowers each counter by one with truncation at 0, after `fspare` asked each end with $S \not\doteq \mathsf{Skip}$ for a counter of at least 1. The end acted on is reset to its tickets by an insert of `(fm.2, fm.2)`.
- **block rd** (`ready_t`, `ready_p`). The Rocq states term readiness as one implication, $\mathsf{stable}\,t \Rightarrow (O = \varnothing \Rightarrow t \in \mathsf{Val}) \land (\mathsf{link}\,t \lor \mathsf{below})$, and process readiness likewise. The rules RT-Step to RT-Below and RP-Step to RP-Above split each implication into its cases and are equivalent to the implication.
- **block soup** (`lfstate`, `s_q`, `s_K`, `s_W`, `erase`, `lf_semk`). The Rocq packs the numbered configuration, `K` and the world into one state `a : lfstate` and states `erase (s_q a) = p` in `lf_semk`. The map writes the state as the three witnesses of the relation and $P(t)$ for the thread with number $t$.
- **block th-compose** (`conn`, `sem_p_connect_sw`). The Rocq states P-Connect with a second interface $\Sigma_D$ and asks in `conn` that $\Sigma_D$ has the domain of $\Sigma_C$ with dual types up to $\approx$. The map writes this interface as $\overline{\Sigma_C}$.
- **block alg-annot** (`aexpr`). The Rocq names the opened variable by its de Bruijn index, `AOpen i U t`, and the map writes $w$. The annotations inside $t$ use de Bruijn point variables as the premise of `e_open` does, the opened ones at $0, \ldots, m - 1$ and the others shifted by $m$. `AAsc T c t` has the cost $c$ in both modes, at $\infty$ in the deadlock-free one.
- **block alg-judgment** (`tpart`, `lpart`). The Rocq keeps the ends in their own context $\Theta$, as [[t-contexts]] records, and splits it by the ends of the erased first subterm (`tpart`), and the variables by `lpart`. The map writes both as one split of $\Delta$.
- **block alg-leaves** (`aexpr`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block alg-elim** (`aexpr`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block alg-intro** (`box_inst`, `box_base`). The fresh variables $\bar\zeta$ are `box_inst M k` with `M = box_base k U Δ`, the session variables $M, \ldots, M + k - 1$ above the free session variables of the box context. Checking returns the cost of the body, and Chk-Lam and Chk-Box ask it at most the cost in the type, which E-Sub then raises.
- **block alg-intro** (`aexpr`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block alg-struct** (`aexpr`). The Rocq names variables by de Bruijn indices. The map names them as the paper does, $w$ and $w'$, and the self variable $f$ of a box.
- **block alg-thms** (`algo_complete`). Completeness is stated for each weakening of $\Delta$ by unlimited entries (`algo_complete`), and `algo_complete_at` is the form shown. The contractive context is `tenv_contr Θ` and `lenv_contr Δ`.
- **note syn.var** (`Var`). The Rocq variable is a de Bruijn index $i \in \mathbb{N}$, the number of binders between the occurrence and its binder, and substitution and renaming need no side condition on fresh names.
- **note syn.lam** (`Lam`). The Rocq abstraction `Lam e` has no name, and the argument is the index $0$ of $e$.
- **note syn.letp** (`LetP`). The Rocq binds the two variables as the indices $1$ for $v_1$ and $0$ for $v_2$.
- **note syn.case** (`Case`). The Rocq branch binds the index $0$.
- **note syn.box** (`Box`). The Rocq box `Box e` binds itself as the index $0$ of $e$.
- **note pt.var** (`pvar`). The Rocq names point variables by de Bruijn indices, and the map writes $\iota$ as the paper does.
- **note ty.ubound** (`ubound`). `UNone` is $\bot$, `UPt x` is $x$ and `UTop` is $\top$.
- **note ty.heads** (`heads`, `hbot`, `lb_heads`). The map writes $\mathsf{ap}$ for the Rocq function `heads`, with $\bot$ added when `hbot` holds and $\top$ added for a closure or existential at `LNone`, whose `lb_heads` is empty.
- **note ty.lbound** (`lbound`). `LBot` is $\bot$, `LNone` is $\top$ and `LPt x` is $x$.
- **note w.facts** (`sw_facts`, `fact`). $\mathsf{Point}$ is the Rocq type `point` of [[syn-points]]. The facts `sw_facts` of a world are a predicate on `fact`, the pairs of points, and the map writes that predicate as a subset of $\mathsf{Point}^{2}$.
- **note w.lfworld** (`sworld_wf`). Well-formedness `sworld_wf` is a separate conjunct in the Rocq, folded in here.
- **note w.grow** (`wgrow`, `wgrow_ext`, `aw_W`, `aw_W_ext`, `Erel_new_acyc`, `Erel_new`). The Rocq growth `aw_W` builds the order as the transitive closure of the old order, the facts $C[\rho]$ and program order. The map adds the facts, whose order is that closure.
- **note w.acyc** (`sworld_wf`). Well-formedness `sworld_wf` is a separate conjunct in the Rocq, folded in here.
- **note tj.Delta** (`Var`). The Rocq context lists the types of the variables by de Bruijn index, and a split leaves an empty entry at an index the other half owns.
- **note tj.F** (`sfuture`, `frest`). `sfuture` is the pair of $X$ and an optional `frest`, written $X \cup {\vartriangle}v$ as [[t-contexts]] states.
- **note ctx.hyps** (`hyps`, `hc_open`). The Rocq stores the pair `(C, xs)`.
- **note side.ub** (`ub_below_s`, `ub_below_u`, `rest_below`). The Rocq gives the cases by `ub_below_u`, `ub_below_s` and `rest_below`, as [[t-side]] states.
- **note side.lb** (`lbx_below_h`). `lbx_below_h` gives `LBot` no condition, `LNone` no head and no `hbot`, and `LPt x` the bound for each head and no `hbot`, as [[t-side]] states.
- **note side.top** (`lbound`, `ubound`). The Rocq has no order on bounds. It states each check by cases on `lbound` and `ubound`, and the map reads the cases as this one order, as [[t-side]] states.
- **note E-Abs.body** (`abs_fut`). The future `abs_fut ub` is ${\vartriangle}u$, as [[r-fun]] states.
- **note E-Send.heads** (`below_ty`, `hbot_payload_at`, `heads`, `hbot`). `below_ty` asks `hbot T = false` and $x$ below each point of `heads T`, which is $x \prec \mathsf{ap}(T)$ with $\bot \in \mathsf{ap}(T)$ for `hbot`.
- **note E-Open.cons** (`cons_open`, `bridge_at`, `cons_open_conservative`, `conserv`, `cons_open_iff`). $\mathsf{conserv}_{\Gamma}(\bar\iota, C)$ is `conserv W Γ m C`, stated over the points of $\Gamma$ shifted past the $m$ binders, which are the points outside the tree. The typing rules check the finite form `cons_open W Γ m C`. It asks $\Gamma$ to derive $z \prec y$ for each path `bridge_at` from an old point $z$ to an old point $y$. Such a path uses one fact of $C$, or it enters the tree by a fact of $C$, follows facts of $C$ and program order inside the tree and leaves by a fact of $C$. `cons_open_iff` proves `cons_open` and `conserv` equivalent for a world whose facts lie at constant bases.
- **note P-Connect.wf** (`p_connect`, `ptyped_wf`). The rule asks `wok N (W1 ⊔ W2)` only. The join of the two component worlds is well formed by `ptyped_wf`, so the folded $\mathsf{cons}$\inmode{lf}{ and $\mathsf{ranked}$} of the join ask nothing more.
- **note P-Term.wf** (`p_term`). `p_term` asks `sworld_wf W ∧ wok N W`. The map folds `sworld_wf` into $\mathsf{cons}$\inmode{lf}{ and $\mathsf{ranked}$}, and it shows `wok N W` as $\mathsf{cons}$ at $N = \infty$\inmode{lf}{ and as $\mathsf{ranked}$ at a finite bound}.
- **note P-Connect.n** (`p_connect_n`). `p_connect_n` concludes a derivation at some world $W$ with $W \sqsubseteq W_1 \sqcup \cdots \sqcup W_n$ and $W_1 \sqcup \cdots \sqcup W_n \sqsubseteq W$, the join `sw_joins` of the list, because the binary joins of the fold nest to the left. Both have the same bases and the same facts, and the map writes the join.
- **note sj.sw** (`sem_ptyped_sw`). The Rocq quantifies over the Rocq worlds of type `world` that `wmodels` relates to $W$, and the map writes them as consistent extensions. At each of them it reads `sem_ptyped`, whose Rocq notation is $\Sigma \vDash_W P : T$. The map writes that judgment out as $\forall \beta.\ P \in P^{W'}_{\beta}\llbracket \Sigma \vdash T \rrbracket$, so that $\vDash_W$ names this judgment alone.
- **note sj.sw** (`sem_ptyped_sw`, `sem_ptyped`). At $\kappa_L$ the Rocq writes `⊫`. The map writes $\vDash[\kappa_L]$, the instance of the family $\vDash[\kappa]$, as for terms.
- **note sj.den** (`sf_den`, `rest_ok`). `sf_den Y F` adds $Y$ when $F$ has a rest, and `rest_ok` asks each point of $Y$ above $u$ for the rest `RAbove u`. With no rest the Rocq still quantifies over $Y$ and adds nothing, which the map writes as $Y = \varnothing$. The Rocq future has no bounds in its set. A future with $\bot \in X$ is the Rocq future with the rest `RAll`, for which `rest_ok` asks nothing of $Y$, as [[t-contexts]] states.
- **note sj.term** (`sem_typed`). The Rocq writes the judgment at $\kappa_L$ with a turnstile of its own, `⊫`, for `sem_typed κ_L` and `sem_ptyped κ_L`. The map writes $\vDash[\kappa_L]$, the instance of the family $\vDash[\kappa]$ at $\kappa_L$, so that one symbol serves each cost table.
- **note sj.proc** (`sem_ptyped`). The Rocq calls it `sem_ptyped`, with the notation $\Sigma \vDash_W P : T$. The map writes the quantifier out and keeps $\Sigma \vDash_W P : T$ for the judgment at each consistent extension of [[sj-all]].
- **note sp.allR** (`lf_sems`). `lf_sems` quantifies over the ranked Rocq worlds of type `world` that `wmodels` relates to $W$, which the map writes as ranked extensions.
- **note sp.lfsem** (`lf_sem`, `lf_sems`). The Rocq reads `lf_sem` at each ranked world, with the notation $\Sigma \Vvdash^{N}_W P : T$. The map writes it out and keeps $\Sigma \Vvdash^{N}_W P : T$ for `lf_sems`, the judgment at each ranked extension. `lf_sems` reads `lf_semk`, the judgment at the annotations `iann` of the interface, which the map writes into $\Sigma$.
- **note sp.own** (`soup_invk`, `SoupK`, `soup_inv`, `khalf`). The map reads `soup_invk`, which bounds the tickets of an interface end by the tickets of its entry of $\Sigma$, as `SoupK` and `lf_sems` do. `soup_inv` and `lf_sem` fix the bound to $\lfloor N/2 \rfloor$ by `khalf`.
- **note E-New.vanish** (`e_new_fld`). The Rocq types the field case at the product directly, and the map writes it as an existential with no bound point and no facts.
- **note ty.up** (`frest`, `rest_of`, `abs_fut`, `rest_below`). The Rocq writes the rest of a future as `RAbove v` for ${\vartriangle}v$, `RAll` for ${\vartriangle}\bot$ and no rest for ${\vartriangle}\top$, and compares by `rest_below`, which is $x \preccurlyeq v$, false and true in the three cases.
- **note alg.erase** (`erase`). The Rocq function `erase` maps each annotation constructor of `aexpr` to the term former it marks or to its subterm.
- **note alg.new** (`aexpr`). The Rocq writes this form as a constructor of `aexpr`.
- **note alg.newf** (`aexpr`). The Rocq writes this form as a constructor of `aexpr`.
- **note alg.force** (`aexpr`). The Rocq writes this form as a constructor of `aexpr`.
- **note alg.pack** (`aexpr`). The Rocq writes this form as a constructor of `aexpr`.
- **note alg.open** (`aexpr`). The Rocq writes this form as a constructor of `aexpr`.
- **note alg.bysub** (`by_sub`). The Rocq tests the head constructor with the boolean function `by_sub`.
- **note proc.same** (`erase`). The Rocq writes `erase` $P$ $=$ `erase` $P'$.
