# Fable review of map and paper, 2026-12-08

Branch fable-review-2, from main 99ad7595. The three artefacts are theories/
(ground truth, untouched), docs/explorer/map.json with its page in
tools/proof-map, and paper/*.tex with paper/figures and the generated
paper/gen. The audit covered every section of the map and every example,
the paper figures, definitions and theorem statements, and the Rocq
definitions they cite. The writing review on branch writing-review
(.claude/notes/paper/writing-review-2026-12-08.md) was applied on top.

Status at the head of the branch. docs/explorer/check.sh passes with 0
errors, 0 warnings and 7 informational findings (uncovered constructors and
one unreviewed source, as before). `make -C paper` builds main.pdf (29
pages) and supplement.pdf (7 pages) with no undefined reference, and
`make -C paper check` resolves every `\rocq{...}` name. The PDFs are
committed. The main checkout was not touched, so paper/main.pdf there is
not updated.

## A. What was fixed

Commits. 50099689 is the author's uncommitted map cleanup, committed as
the first step with paper/gen regenerated. 81d1309e, 4350fe53, 9343feeb,
917f7cf9 and 5008250e are the review.

### paper/3-typing.tex (81d1309e, 5008250e)

- conv:lf names the lock-free instance and no bound N. The shaded
  annotations now include the bound u of an end type with its meaning,
  and the latent cost reads "the cost $[c]$ that a call of the closure
  incurs". The lowering $T - c$ is defined in the convention, moved there
  from the caption of fig:typing-core.
- def:judgment reads "linear context, the ends $o : S_x$ and variables
  $w : T$ the term may use".
- def:side is split into def:contexts (unlimited, splits, the order
  judgment, subtyping) and def:side (futures and side conditions), which
  opens with what a future is for. The caption of fig:side now points at
  both and carries no definitions.
- def:creation points at fig:side for the order judgment, and the rankable
  item is restated in short sentences with the sets $Y$ and the
  quantifiers of `gen_new_rel` (Contexts.v, `gen_new_iff`).
- def:proc-judgment. `pairs` asks finite tickets summing to at most the
  bound of each end (Typing.v:312, `tpair`, `tfin`). The last item is
  split into the dual interface and the composition.
- def:types is new and holds the reading of fig:types (constraints, the
  defaults of arrows and boxes, payload instantiation, unfold,
  contractivity, duality, $S \doteq \mathsf{Skip}$). The caption of
  fig:types is a noun phrase.

### paper/2-language.tex (81d1309e)

- def:steps is new and holds the reading of fig:reduction. The link
  renaming now says "the continuation of the linking thread included"
  (Process.v:192-197). def:runs keeps the runs.
- def:worlds is new and holds the reading of fig:worlds.
- The pending item of def:runs gives the reason for "a link included".

### paper/4-relation.tex (81d1309e, 5008250e)

- def:rel-anatomy names the bound u, says that V, E and P are one relation
  each whose shaded parts count actions and never compare points, and
  that each instance of P reads V of the same instance (Relation.v
  `mk_marg`, `Pm_none_rel`). The old "P reads V of the deadlock-free
  instance" was wrong for the lock-free P.
- def:readiness. RP-Done asks $\Sigma^{\mathsf{live}} = \varnothing$,
  because `ready_p` with no offered end asks `terminated` and
  `above_offered`, which forces each interface end idle (Readiness.v:
  118-132). The gloss names live ends in RT-Below and RP-Above and gives
  the reason why restricted channels play no part.
- lem:bind states $\Theta_v \mathbin{\#} \Theta_2$ and writes the unions as
  $\uplus$ (Bind.v:93-95).
- def:proc-conds uses the names $\mathsf{send}$ and $\mathsf{recv}$ of
  fig:proc-conds and notation.tex.
- def:sem-judgments quantifies $\Theta' \mathbin{\#} |\Delta|$
  (SemTyped.v:43).
- prop:flag-rejected reads "In both instances and for all $W$"
  (`sbv_rejected N η W`).
- The gloss before def:lf-ann, def:counters, def:lf-rel, thm:lf-compose,
  thm:lf-fundamental and thm:lf name the lock-free instance where they
  said "at a bound N", "Let N ∈ ℕ" or "at a finite bound" (`lf_soundness`,
  `lf_p_term`, `lf_p_connect`, `lf_sems_adequacy` take no N).
- ex:cycle is "Cycle with bounds 4".
- def:lf-rel. The renaming $\Xi[\overline{o_1} := o_2]$ is gone, because
  the offered link deletes both ends and renames nothing (Relation.v:
  1330-1331). The reading of fig:proc-conds and fig:proc-next moved into
  the bullets, without "idle", "released", "acquired" or "ghost step".
  An end is at $\mathsf{Skip}$, a channel has neither end in $\Xi$, and
  the update after an internal step is $\mathsf{ghost}^{K}$ of
  fig:proc-next.
- thm:lf-fundamental (1) writes $W' \sqsupseteq W$ for `wmodels`, as
  fig:worlds and the map do. The measure of the adequacy proof is a
  sentence after the theorem, not part of its statement.
- def:value-rel, def:term-rel and def:proc-rel are new and hold the
  readings that the captions of fig:value-rel, fig:term-rel,
  fig:term-obl, fig:proc-obl, fig:proc-conds and fig:proc-next carried.
  Each caption is a noun phrase with a pointer.

### paper/6-algorithmic.tex (81d1309e)

- def:algo lists no N.
- thm:algo-surface matches `styped_iff`, `styped_iff_any` and
  `styped_iff_df` (Surface.v:412, 424, 667). It defines surface terms and
  elaborations at a candidate bound $n$, states the agreement for each
  $n$ in the lock-free instance with the ticket-free case as the
  restriction to derivations with tickets and bounds at most $n$, and
  the deadlock-free case over annotations that carry no number.

### paper/figures (81d1309e, 5008250e)

- value-rel.tex. V-Arrow quantifies $\Theta' \mathbin{\#} \Theta_c$
  (Relation.v:888).
- term-rel.tex. O-Recv quantifies $\Theta_{in} \mathbin{\#} \Theta$
  (Relation.v:928). The head "A spare step" reads "One unit left".
- proc-obl.tex. Q-Link does not rename. Q-Send reads the payload at each
  $\gamma$ with $\gamma + \kappa(\mathsf{send}) \leq \beta$ (Relation.v:
  1453, `mat_cost_V`), which the old figure read at $\beta$ in both
  instances.
- typing-rest.tex. E-Abs gloss says active points.
- lf-failures.tex. The pointer to the supplement sits in the table cell of
  the third row.
- points-example.tex, world-example.tex. Captions are one sentence of
  legend each, with the facts about the shifts and the field labels kept.
- types.tex, typing-core.tex, side.tex, worlds.tex, reduction.tex. Captions
  are noun phrases, content moved to the definitions above.

### docs/explorer/map.json

Edited by field-level raw replacement (scripts in the scratchpad, not
kept). check.sh stays at 0 errors.

Faithfulness (81d1309e, 4350fe53, 9343feeb, 917f7cf9).

- Force is its own label. lbl.beta, prim.force, T-Act-Force and P-Act-Beta
  no longer file force under $\beta$ (Semantics.v:28-29, Process.v:
  167-168).
- sem-events. An administrative event involves one thread alone (a link
  is administrative and a session label), and maximality allows a real
  $\tau$ step with $r_{i+1} = r_i$ (Fair.v:157-160).
- sem-proc why names the two rules that remove a restricted channel.
- syn-csub and T-Act-Link. The renaming applies to each thread, the linking
  thread included, and E-Link asks dual types at dual points.
- syn.new binds a point variable $\iota$, not a constant (Typing.v
  `e_new`). ty.ex carries no credit. ty2.stydf, sty.seqv and ann.tydf
  show annotated end types in their examples. ty.arrow and ty.arrow.lb
  say "only if" for $l = \top$ (Contexts.v:188-193). ty.arrow.cost counts
  forces. sty.mu and sty.contr write $\approx$ in the deadlock-free view,
  and the variable rule of contractivity is no longer lock-free text.
  Binder counts use $n$, tickets keep $m$. prim.branch, ev.event,
  pt.payload, O-Send, E-New.dual, E-New.pos, th.cl2-needs name their
  arguments as their signatures do.
- ty.sess, rel.entry, th.Erel, th.Prel, th.sem-p-term. Lock-free arguments
  carry `modes: ["lf"]`, and ty.sess has an argument for the bound u.
- rd. RP-Done asks $\Sigma^{\mathsf{live}} = \varnothing$ in the formula,
  the caption and rd.p-term.
- p-obls. Q-Link does not rename, Q-Send quantifies the payload index, and
  an omitted deviation records the two disjointness premises of Q-Tau
  and Q-Recv (Relation.v:1441, 1460).
- e-bind states $\Theta_v \mathbin{\#} \Theta_2$ and writes $\uplus$.
- th-terms writes `wmodels` as $W \sqsubseteq W'$ in the formula and in
  th.lf-thread, as the w.ext deviation says.
- th-compose lists `lf_p_connect_sub` with a deviation for the cut up to
  subtyping.
- The theorems intro and th-sound name excluded middle and functional
  choice for the lock-free results.
- E.stop reads index 0 included, rel.lfp's counterexample takes $\beta$
  steps, th.adequacy-h matches the formula, O-Send.payload matches its
  signature, V-Box.hc writes contractive and pscoped, ct.spawn and
  O-Spawn.thunk are lock-free text, deviations say cost bound instead of
  frame, the e-obl caption renders $\mathsf{fends}$.
- E-Abs.cap reads $\Delta - a$ (Typing.v:70). E-Force.one, tj.eff and
  tj.one write $+$. Examples use the bound 4 in place of the retired N.
  alg-struct hovers tp.sinsts at Syn-Force. r-ex says that conservativity
  orders two old points only as $\Gamma$ already does (Contexts.v:251).
  alg-judgment, alg-elim, alg-thms, tp.sub-agg, tp.sub-var, tp.sub-sess
  and tp.vdash show no lock-free text in the deadlock-free view.
- new.acyc has the arity of $\mathsf{acyc}_{\bar\iota}(C)$. The Rocq bundle
  names acyc_new, new_ok, gen_new, typed_sinst, box_body_all and sty_df
  left the prose of the notes.
- usedIn lists of syn-prims, syn-terms, syn-points, ty-session, ty-heads,
  ty-ann, ty-kinds, w-world, w-wf and w-ext are complete.
- Deviation reasons with lock-free content are wrapped in `\inmode{lf}`.
  File names left the deviation reasons.
- Examples. ex-cycle and ex-cs name the first creation as the one that
  states the facts (Cycle.v, ClientServer.v `cs_L`). ex-bit, ex-gennew,
  ex-guard-pos, ex-forwarder, rx-relink and rx-chain consume the unit
  argument of each spawned thunk. ex-close, ex-ring3, ex-cs-split,
  ex-gennew and ex-flagpair state what the Rocq proves. ex-cs, ex-cycle,
  ex-between, ex-many and ex-factory state their lock-free results, which
  their sources prove. ex-link marks its negative claim as argued. The
  unmechanized sentences of ex-flagpair and ex-tree are deviations.

Writing (81d1309e, 4350fe53, 9343feeb, 917f7cf9, 5008250e).

- The 338 "breaks: Nothing. It is a definition." fields and the 15
  "Nothing. It is a theorem." fields are removed. The 25 "A plain …"
  openers are cut.
- The rewrites of the writing review are applied, see the list below.
- Banned words left the prose. "spare step" reads "one unit left",
  "ghost step" reads $\mathsf{ghost}^{K}$, "idle" reads "at
  $\mathsf{Skip}$", "released" reads "with neither end in $\Xi$",
  "acquired" reads "enters $\Xi$ again", "the holding thread" reads "the
  thread holding $o$", "dead arm" reads "the arm that never runs",
  "partner" reads "the thread holding the dual end", "relaying" is gone.
- The lint warnings the rewrites raised (metaphor words, quantifiers,
  pronoun endings, long sentences) are fixed.

### Writing review items

Applied as proposed, modulo the prose lint. Syntax intro, end.cend,
prim.send, prim.spawn, prim.select, prim.force, syn.unit, syn.let, syn.new,
syn.box, syn.fends, syn-points, pt.field, lbl.send, lbl.beta, lbl.spawn,
T-Act-Case, se.subst, prop.wfair, prop.notau, prop.nofree, ty.arrow.ub,
ty.arrow.lb, ty.bound, ty.tickets, sty.skip, ty-equiv, ty-heads, side.top,
ty.up, ty.ubound, ann.tsum, w.rank, w.kind, w.R7, w.grow, w-ext,
t-judgment example, tj.eff, tj.one, E-Force.one, tj.F, t-contexts,
E-Send.heads, t-lf-counters row label and row text, E-Abs.cap, new.rank,
new.gen, ctx.only, E-App.ub, tp.letp, E-Case.branches, E-Box.self,
E-Force.hold, E-Box.unl, E-Open.cons, t-consts, sty.choice, E-New.bot,
E-New.field, E-New.wf, E-New.facts, th.pinst, pfree, P-Connect.wf,
P-Connect.n, rel.atcost, ct-costs, V-Arrow.exact, V-Arrow.body,
V-Prod.split, V-Box.hc, O-Link.ticket, rd caption, p-rel, p.held, p-obls,
Q-Send.env, fu-vs, p-next, sj-all notes, th-sound, th-fund-proc, th-terms,
alg.asc, alg.open, alg-intro, ex-cs, ex-ring, ex-branch-ext, ex-flagpair,
ex-cs-split, ex-tree. Paper items conv:lf, def:judgment, def:side,
def:creation, def:proc-judgment, def:runs, def:rel-anatomy, def:readiness,
def:proc-conds, def:counters, def:lf-rel, thm:lf-fundamental,
thm:algo-surface, lf-failures, points-example, world-example, and the
figure captions.

Merged with the audit. ty-heads (bound and ap paragraphs, plus the
$\prec_W$ reference the checker asks for), new.rank (quantifiers of
`gen_new_rel` kept), rd (RP-Done at Skip), p-obls and def:lf-rel (words
replaced instead of defined), E-Abs.cap (arguments renamed instead of
deleted), lbl.field breaks (kept with a link to ex-point-reuse instead of
moving it), ctx.fvarF breaks (replaced by a failure instead of deleted).

Skipped, with reason.
- e-rel, rename $\mathsf{spare}$. A new name for a concept is a decision
  for the author, see R2.
- Boilerplate args of the O-, V-, Q- and P- notes. Deleting arguments is a
  structural change of 60 notes. Only the lock-free modes were fixed.
- r-new and p-typing captions split into paragraphs, p-typing "halves"
  sentence merged, ex-copycat split into four paragraphs, rx-chain
  reordered. These are restructurings of long texts that stay correct.
  Left for a later pass.
- Paper captions moved into `% PAR:` slots. Not allowed. The content went
  into definitions instead.
- tab:subsume with GAP rows. The author's decision, see R12.

## B. Open findings for the author

R1. Typing worlds have no kind, but the map gives them one. Map w.kind,
w.strict, the lf caption of w-world and the lf line of w-ext ask a kind
$k \sqsubseteq k'$ of an extension, and w.lfworld defines ranked for a
world of typing. Rocq `sworld` (Worlds.v:21-24) has no kind, the kind
lives on the relation's `world` (`w_rk`, Worlds.v:520-531), and the step
from a typing world to a relation world is `wmodels`, which reads no
kind. Recommendation. Give typing worlds no kind, drop $k \sqsubseteq k'$
from the extension of a typing world, and stop saying that typing writes
strict worlds.

R2. The predicate $\mathsf{spare}(\Theta, \varepsilon)$ (map e-rel, e-obl,
paper fig:term-rel, notation.tex `\spare`) carries a coined name. The prose
now says "one unit left". Recommendation. Rename the predicate, for
example $\mathsf{unit}(\Theta, \varepsilon)$ or $\mathsf{left}(\Theta,
\varepsilon)$, in the map, notation.tex and the figures.

R3. The lock-free bookkeeping names $\mathsf{ghost}^{K}$, $\mathsf{acq}$,
$\mathsf{forget}_K$ (map p-next, paper fig:proc-next, notation.tex
`\hghost`, `\hacq`, `\hforget`) are the Rocq names `hghost`, `hacq`,
`hforget` typeset. The prose no longer says "ghost step", but the symbol
still reads ghost. Recommendation. Choose names that say what they do,
such as $\mathsf{reheld}^{K}$ or $\mathsf{update}^{K}$ for the whole step,
$\mathsf{enter}$ for the channels that re-enter $\Xi$, and keep
$\mathsf{forget}_K$.

R4. Letters with two or more meanings across map and paper. $\beta$ is the
thread label and the ordinal index. $\kappa$ is the field label, the cost
table $\kappa$, $\kappa_1$, $\kappa_2$ and $\kappa_L$. $k$ is the constant,
the pick in sem-events, the kind in w-world and a natural number. $C$ is
the set of restricted channels and a constraint. $u$ is the upper point,
the bound of an end (notation.tex `\bnd` prints $u$) and a surface term.
$l$ is the lower point and the event sequence of a run $(r, l)$. $P$ is a
process and a payload in ty-dual. Recommendation. Rename the label $\beta$
(for example $\mathsf{app}$), the event sequence, the bound letter or the
surface-term letter, and say in the conventions which reading applies
where.

R5. Example notation differs between listings. `case e of inl w ⇒ … |
inr w ⇒ …` (ex-branch-ext, ex-point-reuse, ex-flagpair, ex-tree, ex-bit)
against the syntax `case e (w. e₁) (w. e₂)`; `close c; close d` (ex-tree)
and `α ; X` (ex-sinst) for sequencing; `let (a, ā) = new`, `select i ā`
and the labels `l`, `r` (ex-point-reuse); `λ⟨w, k⟩.` (rx-relink); `∥` and
$\parallel_{a,b}$ without a definition (ex-close, ex-cs-split, ex-link,
ex-copycat, ex-ring3, ex-shared); the offset `+k` (ex-cs, ex-many,
ex-ring, w.rank) where the map defines only $x^{+}$; Ω (ex-forwarder),
`wait` (ex-factory, rx-chain), `srv` (ex-controller) and $\chi$ undefined;
the ends of one channel written c′, c̄, c⁻ and ā; $\kappa$, $\zeta$ as
point variables and x, y, Y as term variables or capitalized points.
Recommendation. One convention for ends ($c^{+}$, $c^{-}$), one for
sequencing, $\iota_1, \iota_2, \iota_3$ for point variables, $w$ for term
variables, a convention "$x^{+k}$ is $x$ shifted $k$ times", and a lint
rule for the listings. This is presentation, so it was not changed.

R6. The deadlock-free theorems hide two hypotheses. Rocq `sem_ptyped_sw`
(FundamentalProc.v:104), `fundamental` (Fundamental.v:791) and the
SemBranch section (SemBranch.v:222) take `wstrict R`, and `fundamental`
and `lf_thread` (MFund.v:214) take `sworld_wf W`. The map shows strict
only inside lf and folds `sworld_wf` into cons by a deviation. The paper
thm:fundamental-terms and thm:lf-fundamental (1) state neither.
Recommendation. Either an omitted deviation on sj-all and th-terms
("every consistent world of the deadlock-free view is strict") plus a
convention sentence in the paper, or show strict and well-formed.

R7. Lock-free formulas omit their classical hypotheses. `lf_soundness`,
`lf_sems_adequacy` take EM and FC, `lf_fundamental`, `lf_p_term`,
`lf_thread` take EM. The theorems intro and the th-sound caption now say
so in words. Recommendation. Add $\mathsf{EM} \Rightarrow$ and
$\mathsf{FC} \Rightarrow$ to the lf formulas of th-sound, th-compose,
th-fund-proc, th-adeq and th-terms, or record an omitted deviation per
block.

R8. Rocq bundle names in formulas. r-new shows `new_ok ⟺ …` and
`gen_new ⟺ new_ok`, and the t-lf-wf row for new.gen shows
$\mathsf{gen\_new}\,\Gamma\,\rho\,C$, where r-new and the paper write
$\mathsf{rankable}_\Gamma(\bar\iota, C)$. Recommendation. Write rankable in
t-lf-wf and drop the two bundle equations from the r-new formula into its
deviation.

R9. Shorthand end types $S_x^{a}$ and $S_x^{2}$ beside $S_x^{a,m,u}$ in
age.idle, age.credit, age.agg, tj.hage, sty.ssub, tp.sub-credit, sub.tsub,
and the right side of Lower-Credit, $S_x^{a - c,m,u}$, which sits outside
`\inmode{lf}` while its left side is inside. Recommendation. Declare the
shorthand once in t-lf-counters or expand each occurrence.

R10. The algorithmic blocks show contractivity premises (Syn-New
`contr S`, Chk-Lam, Chk-Inj, Chk-Box, Chk-Sub) while the declarative
blocks and the paper leave contractivity to conv:implicit. The caption of
fig:alg-a mentions contr, so this is a choice, but the map states no
reason. Recommendation. Add a deviation or a sentence.

R11. Two formulas are weaker than the Rocq without a recorded deviation.
The df line of alg-thms drops `df_annot u` (Surface.v:667, `styped_iff_df`).
e-bind and sr-ord have no usedIn field, although e-bind's caption names
r-fun and sr-ord is used by ct-costs and e-rel. Recommendation. Add the
deviation and the two usedIn lists.

R12. paper/8-related-work.tex, tab:subsume. Seven rows read GAP.
Recommendation. Fill or drop before a reader sees the table.

R13. Stale `% PAR:` lines, the author's. paper/4-relation.tex lines near
def:counters and def:lf-rel cite the map ids fu, fv, fu-obls, soup, which
no longer exist (the blocks are fu-vs, e-rel, e-obl, p-held). paper/
6-algorithmic.tex, the two PAR lines after thm:algo-surface, say "at each
bound N" and "inference of … N". paper/4-relation.tex, PAR before
ex:cycle, says "the cycle at N = 4". paper/3-typing.tex, the PAR line of
def:side, cites def:side for the fact theory, which is now def:contexts.

R14. Stale comments in the Rocq, not edited. types/Costs.v header,
"The judgment bound N bounds the tickets of the two ends of every
channel"; static/Typing.v header, "Θ ; Γ ; Δ ⊢^F_{W,N} e : T ▷ c" and
"[dftyped] … defined as the instance N = ∞"; relation/MFund.v:3,
"⊢^F _{W,N}"; relation/Readiness.v header cites its own file name. The
co-ticket design has no N, and Costs.v says so 60 lines later.

R15. Minor map items from the audit, left for the author. ty-dual omits
$\mathsf{dual}(\overline\alpha) = \alpha$ and the & case. w.grow's
signature uses an undefined type Bcs. The rank function $\varrho$ maps
into `rank_ord`, a lower universe than the step indices, while w.rank
types it as Ord (a deviation would record it). The deviation on ty-payload
keeps $m$ for tickets, now wrapped in `\inmode{lf}`. The note tp.vdash
has an argument $H$ that is no argument of the turnstile. P-Term.ann's
breaks now describes the failure without finite interface tickets.

R16. Quirk of the theory. RP-Done is never read, because readiness is asked
only of a reducible process and a terminated process is irreducible. The
rule is kept for faithfulness to `ready_p`. A formulation of `ready_p` as
"stable and not terminated ⇒ link or offered end with above_offered"
would drop the case.

R17. Quirk of the theory. `lf_p_connect` asks `(∀ o ∈ dom ΣC, o‾ ∉ dom ΣC)`
and pfree of the components, while the paper's thm:lf-compose (2) asks
only pfree of $\Sigma_C$. The components' pfree follows from the lock-free
judgment (hok has pfree), so the statement is right, but a reader
comparing with thm:compose (2), which asks pfree of all three, will
wonder. Recommendation. State the same hypotheses in both.

## C. Not checked

- The rendering of the page tools/proof-map/page/index.html after the
  author's uncommitted change (committed as 50099689) was not viewed in a
  browser. check.sh renders every formula through MathJax, which passes.
- The examples ex-copycat, ex-ring3, ex-shared, ex-sinst, ex-spin,
  ex-controller and the four rejected programs were checked only for the
  existence of their theorems and for the words of their meaning, not
  line by line against the Rocq terms.
- The algorithmic rules were compared with algorithmic/Algo.v by the
  subagent, not re-read by me.
- paper/8-related-work.tex and 9-conclusion.tex hold only PAR lines and
  the table, so nothing beyond R12 was checked there.
- The supplement's generated blocks were built and read for compile errors
  only.
