# Fable full faithfulness review of paper, map and Rocq

Date 2026-11-28. Branch main at 36ae9edc. Read-only. The three artefacts
are theories/ (ground truth), paper/*.tex with paper/figures/*.tex and
paper/gen/* (generated from the map by .claude/notes/paper/tools/map2tex.py),
and docs/explorer/map.json.

What I read. Relation.v (menv, MVbody, MVarr, MEbody, mo_*, mat_cost_*,
Pclauses, q_*, send_split, recv_ok, Vrel/Erel/Prel, mnone_indep, Em_iff),
Counters.v, CostTable.v, Readiness.v, MClosure.v, MSem.v (mcle, threal,
msem), MMono.v (Em_cle, Em_credits, crmenv), MFund.v (typed_msem, lf_thread,
tkm), soup/State.v (soup_gen), soup/Soup.v (SoupK, lf_semk), soup/LFCompose.v
(lf_sems, lf_p_term, lf_p_connect, lf_sems_adequacy), soup/LFTyped.v,
static/Typing.v (typed, ptyped), static/Contexts.v, static/Fundamental.v,
static/FundamentalProc.v, compat/SemTyped.v, compat/PTerm.v, compat/Connect.v,
compat/Bind.v, types/Worlds.v, types/Costs.v, types/Types.v, lang/Process.v,
lang/Safety.v, lockfree/Fair.v, the examples the paper cites, every body
section and figure of the paper, paper/gen/appendix.tex and
supplement-blocks.tex, the map's semantic, theorem and typing blocks with
their notes and all 52 recorded deviations outside those sections.

Build. `rm paper/rocqrefs.tex; make -C paper` succeeds, every `\rocq{…}`
name resolves (`rocqrefs.py check`), no undefined reference, one overfull
hbox of 52pt at paper/6-algorithmic.tex:35-43 (the oracle table). The PDFs
were rebuilt in place and are not committed. `docs/explorer/check.sh`
passes with 0 errors, 1 warning (bare word "Connect" in p-typing) and 11
notes (5 unused notes, among them th.live-fundamental-ranked and
type.LFState). The explorer has no generated pages. index.html loads
map.json at run time, so "current" means check.sh passes, which it does.

Counts. Wrong 3, missing premise 4, citation mismatch 2, undefined symbol 1,
notation inconsistency 5, unrecorded deviation 3, stale text 7.

## Wrong

W1. paper/figures/term-rel.tex:109 (O-New) and map e-obl, premise
`O-New.cfresh`. Both write `c^± ∉ dom Θ` as a premise of the obligation,
one conjunct beside `∃ S, π, W' …`. Rocq `mo_new` (relation/Relation.v,
section mbodies) reads `cfresh c (mproj Ψ) → ∃ S π W' m1 m2, …`, a
hypothesis, and the term semantics lets `new` step with every name,
`head_step ENew (LNew c)` for all c (lang/Semantics.v:64). Read as a
conjunct, a term that can step `new c` for a name c already in Θ would
violate E, so no term containing `new` would be in E. Fix. Write
`c^± ∉ dom Θ ⇒ ∃ S, π, W' ⊒ W. …` in the figure and in the map formula,
as O-Recv writes its implication.

W2. map v-rel, V-Box premise `V-Box.noends`, `fends(e) = {f}`. Rocq
`MVbody` at `TBox` asks `fends e = ∅` (relation/Relation.v, mbodies). f is
the self variable, not an end, and the map's own note says "the body of a
box mentions no end". Fix. `fends(e) = ∅`. The paper's fig:value-rel has no
such premise and covers it by the exactness sentence of def:rel-anatomy.

W3. map sr-reading, caption, last two sentences. "At κ_L, E and V have a
second component, the counter component, which holds the ends Φ with their
counters and returns within d actions, the cost bound. The lock-free process
relation requires both components of each thread." After the merge there
is one relation `MRelA κ` with a mode `cm : option fuel`, one environment
and no Φ (relation/Relation.v header, "The one relation"). The block fu-vs
and e-rel say so. The sentence is printed in the supplement
(gen/supplement-blocks.tex, block sr-reading). Fix. "At κ_L the same
relation is read in mode N, with credits, tickets and the cost bound ε in
its clauses. The lock-free process relation reads each thread in that
mode."

## Missing premise

M1. paper/figures/proc-obl.tex:173-175, Q-Tau, `p' at Σ`. Rocq `q_tau`
(relation/Relation.v, qobligations) is
`p'.1 ## chans_of Σ → ∃ W', W ⊑ W' ∧ at_cost_P n (ev_cost κ ev) Pl X W' Σ T p'`.
The successor is read in some larger world W', because a τ step may be a
creation and O-New grows the world. The paper reads it in W. The map's
p-obls formula has the same omission while its note Q-Tau says "continues
in some world W' ⊒ W" (see D1). Fix. `∃ W' ⊒ W. p' at_{W'} Σ`, with the
cost of U1.

M2. paper/5-lock-freedom.tex:154-161 thm:lf-compose and :164-172
thm:lf-fundamental. Rocq `lf_p_term` (soup/LFCompose.v:192), `lf_thread`
(relation/MFund.v:213) and `lf_fundamental` (soup/LFTyped.v:32) take
`EM : excluded_middle`, and `lf_sems_adequacy` (soup/LFCompose.v:210) takes
EM and `functional_choice`. The two theorems state neither. Only thm:lf
(:181) says "Assume excluded middle and functional choice". `lf_p_connect`
(soup/LFCompose.v:130) takes neither, so thm:lf-compose (2) is right. Fix.
"Assume excluded middle" before (1) of thm:lf-compose and before
thm:lf-fundamental, and "and functional choice" at (3).

M3. paper/4-relation.tex:97 and :104, def:sem-judgments. The judgment at a
future quantifies `∀ Y` and glosses den_Y(F) as "the finite set of points
that F stands for when the finite set Y stands for its part △u". Rocq
`sem_typed` (compat/SemTyped.v:60) quantifies only over R with
`rest_ok W F R`, each point of R above u (compat/SemTyped.v:57). E is
antitone in the future (`Em_future`, relation/MClosure.v:171), so the
unrestricted ∀ Y is a stronger judgment than the one the fundamental
theorem proves. The appendix sj-all formula has the same `∀ Y`, and the
restriction lives only in the explorer note sj.den, which the paper does
not print. Fix. "for each finite set Y of points above u, which stands for
the part △u of F", and the same words in the caption of sj-all.

M4. paper/5-lock-freedom.tex:141, def:lf-rel, "the two ends of a
restricted channel are held at dual points and dual protocols". Rocq
`soup_gen` asks `sp_sdual` (dual points, duality up to ≈ on erasures) and
`sp_pdual`, `ssub (dual P) P'` (soup/State.v:68-70). The protocols with
their annotations are dual up to session subtyping, as O-Link writes
`S ≲ dual S'`. "dual protocols" reads as ≈ and drops the credit direction.
Fix. "at dual points with protocols dual up to ≲, \overline{P} ≲ P'".

## Citation mismatch

C1. paper/5-lock-freedom.tex:86 def:ranked cites `\rocq{wranked}`. The
formula `∃ ϱ. ∀ x y. x ≺_W y ⇒ ϱ(x) < ϱ(y)` is `swf W := wf (sw_lt W)`
(types/Worlds.v:55) with `wf := ∃ ρ, ranked ρ` (relation/Ranks.v:28-30).
`wranked W := is_Some (w_rk W)` (types/Worlds.v:538) says that a world of
the relation carries a rank function, the kind of world `lf_sems` reads.
The map's w-wf records `ranked` as `swf`. Fix. Cite `swf` (and `wf`), and
`wranked` only where the text speaks of the worlds the lock-free judgment
quantifies over.

C2. paper/4-relation.tex:71-74 lem:bind, "Let 𝓔 be an evaluation context
… whose ends are Θ_2", cites `Erel_bind`. compat/Bind.v:92 states the lemma
for one frame f with `frame_val f` and `fill_frame f`, and asks nothing of
the ends of f beyond `Θ1 ##ₘ Θ2`. The appendix block e-bind writes `f[e]`
and says "evaluation frames". Fix. "Let f be an evaluation frame
(app:sem-ctx)", or keep the context and say that the frame lemma iterates.

## Undefined symbol

U1. The cost of a process event. Q-Tau (paper/figures/proc-obl.tex:174)
reads `p' at Σ`, and `at` is defined in fig:term-rel with κ(ℓ) for a term
label ℓ. For an event the Rocq uses `ev_cost` (relation/CostTable.v), the
label's cost for a solo event, `c_give + c_take` for a synchronisation and
the action's cost for an offer. The body never defines κ(ev). The appendix
ct-costs has the row κ_give + κ_take and the map's p-obls writes
`at_{κ(ev)}`. Fix. One sentence in the caption of fig:proc-obl, "a τ event
of one thread costs κ of its label, a synchronisation of two threads
κ(send) + κ(recv)", and `at_{κ(ev)}` in Q-Tau.

## Notation inconsistency

N1. The lock-free term relation has two spellings in the body. def:counters
(paper/5-lock-freedom.tex:115), def:lf-rel (:139) and thm:lf-fundamental
(:168) write `E[κ_L]^{W}_β⟦Θ ⊢ T ! ε⟧^F` without N, and `V[κ_L]^{W}_β`.
The figures write `E^{W,N}_β⟦…⟧` through `\Erel`, with the shaded N and no
`[κ_L]`. Fix. One form, for instance `E[κ_L]^{W,N}_β`, or `\Erel` with a
caption sentence that the lock-free instance is κ = κ_L.

N2. def:proc-conds (paper/4-relation.tex:86) writes `opened(Σ_e, Θ_e)`
with two arguments. Rocq `send_split Σ Σe Θe` and the appendix p-obls write
three, and the first conjunct reads Σ (no end of Θ_e or its dual in Σ).
Fix. `opened(Σ, Σ_e, Θ_e)` in the body and in Q-Send.

N3. map e-obl and p-obls, deadlock-free variants. O-Send writes
`Θ_r[o ↦ S_{x}^{+}]`, O-Recv `Θ[o ↦ S_{x}^{+}]`, Q-Send, Q-Recv and Σ'
the same, S with subscript x and superscript +. The lock-free variants
write `S_{x^{+}}^{m,m}` and the paper `S_{x^+}`. Rocq inserts `(S, x⁺)`.
Fix. `S_{x^{+}}` in all five places.

N4. paper/figures/term-rel.tex:85, caption. "κ_L charges 1 for force and
each session action and 0 for β, new, spawn and link", while def:runs
(paper/2-language.tex:26) counts a link as a session action. Rocq
`c_link κ_L = 0`, `c_give = c_take = 1`. Fix. "each session action other
than link".

N5. map sr-reading, last row, `a ∈ S^{N,W}_β⟦Σ ⊢ T⟧` for the lock-free
process relation. The soup block and the paper (`\LFrel`) write
`P ∈ L^{N,W}_β⟦Σ ⊢ T⟧`, and the row's text "each thread of a" names a
state a that the soup block hides behind its three witnesses. Fix. The L
form with P.

## Unrecorded deviation

D1. map p-obls, Q-Tau. The formula `P' at_{κ(ev)} Σ` drops the `∃ W' ⊒ W`
of Rocq `q_tau` and reads the successor in W. The disjointness
`p'.1 ## chans_of Σ` is covered by the omitted-disjointness rule, the
world growth is not. The note Q-Tau states it in words. Fix. Put
`∃ W' ⊒ W. P' at_{κ(ev), W'} Σ` in the formula, or record a deviation.

D2. map th-compose (lf-p-term), th-terms (lf-thread), th-fund-proc
(lf-fundamental), th-adeq (lf-sems-adequacy), th-sound (lf-soundness). The
Rocq theorems take excluded middle, and the two adequacy results
functional choice (M2). The formulas show no hypothesis, and the section
intro of theorems says "a tag on each names the classical hypotheses it
takes" while no block carries a tag. Fix. Add the hypotheses to the
formulas or a deviation of kind omitted, and drop or fulfil the sentence
in the intro.

D3. map example ex-forkjoin. The listing writes
`spawn (λu. (force wk) w′)`. Rocq `fjr_main` (examples/ForkJoin.v:396)
spawns `Lam (LetU (Var 0) (App (EForce wkr) (Var 1)))`, that is
`λu. let ∗ = u in (force wk) w′`. The listing of ex-cycle keeps the
`let ∗ = u in`. Fix. Add it, or record the dropped unit elimination as the
listing's deviation (the examples ex-milner, ex-factory and rx-chain record
theirs).

## Stale text

S1. docs/explorer/map.json, `source.revision` is `deffac9`, a commit 1912
commits before HEAD 36ae9edc, and paper/gen/defs.tex:2 prints "map source
revision deffac9". Fix. Bump the revision when the map changes next.

S2. map notes sp.own and sp.rel. sp.own speaks of "the annotations Δ",
`wa^N_Σ(P, K, Δ)`, "dual up to ⊑" and of `sp_dom`, sp.rel of `Δ^E_t`. The
soup block now writes A, Θ_t and the subtyping ≲, and `soup_gen`
(soup/State.v:59) has no field `sp_dom`. Fix. Rewrite both notes on the
current block.

S3. paper/5-lock-freedom.tex:41-42 def:lf-ann. "Every action of the thread
lowers the counters of its other held ends by one" omits the force, which
also lowers every counter and the cost bound (`mo_force`, `mtick Ψ`,
`ftick d`, and `c_force κ_L = 1`). "The cost of a term bounds the number of
actions it takes before it returns" counts actions only, where def:judgment
(paper/3-typing.tex:116) and def:counters (:120) say "session actions and
forces" (`e_force` adds 1). Fix. "Every action or force of the thread
lowers …" and "the number of session actions and forces".

S4. paper/5-lock-freedom.tex:168 thm:lf-fundamental (1), "for each ranked
W' that models W". `lf_thread` (relation/MFund.v:213-215) asks `wmodels R W`
of any world R and `sworld_wf W`, no rank. The paper states a special case.
The map's th-terms writes `W' ⊨ W` without a rank. Fix. Drop "ranked", or
say that the ranked case is the one the soup needs.

S5. paper/5-lock-freedom.tex:159 thm:lf-compose (2) asks pfree Σ_1 and
pfree Σ_2. `lf_p_connect` (soup/LFCompose.v:130-136) asks only
`∀ o ∈ dom ΣC, ō ∉ dom ΣC`, the pfree of Σ_C, and the channel disjointness.
The two extra hypotheses weaken the theorem for no reason. thm:compose (2)
needs them, because `conn` asks `pfree Σ1`, `pfree Σ2`, `pfree ΣC`
(compat/Connect.v:31-37). Fix. Drop them from thm:lf-compose or keep them
and say the lock-free rule needs only pfree Σ_C.

S6. paper/figures/value-rel.tex:1-3 header comment, "The lock-free index
arithmetic beta + kappa <= alpha is in the appendix". The block v-rel is in
neither APPENDIX nor SUPPLEMENT of map2tex.py, so the appendix has no
v-rel and the body's caption is the only statement. paper/figures/
term-rel.tex:55-56 repeats a sentence about proc-obl.tex with a broken
capital. Comments only. Fix. Delete or correct.

S7. theories/examples/LFCycle.v:3-5, header comment, "The thunk loses 1 at
the spawn". E-Spawn costs nothing (`e_spawn`, static/Typing.v:153-155,
cost c0 of the thunk term), the map's r-threads says so, and fig:lf-example
keeps c and d at credit 2 across the spawn. Outside the three artefacts,
noted because fig:lf-example cites this file.

## The three known open points

(a) O-Send payload index. The paper reads the payload at every γ with
γ + κ(send) ≤ β. Rocq `mat_cost_V` reads VN at β when the send is free and
every γ < β with γ + c ≤ β or γ = 0 when it costs c. Under κ_DF (c = 0) the
two agree by `Vm_down` (relation/MClosure.v:86, V is down-closed in the
index). Under κ_L (c = 1) the disjunct γ = 0 adds nothing, because γ < β
and β > 0 give γ + 1 ≤ β. The map records it (e-obl, deviation on O-Send).
Nothing to change in the paper.

(b) Θ − 1 as `mtick` after `fspare`. Recorded in the map (e-obl, deviation
of kind notation) and stated in the caption of fig:term-rel. `Em_cle`
(relation/MMono.v:115) makes the credit reading a lower bound. Fine.

(c) `% PAR` lines were ignored. One of them (paper/5-lock-freedom.tex:183)
plans the footnote "excluded middle and functional choice enter only here
and in thm:lf-fundamental", which M2 contradicts for thm:lf-compose (1).

## Checked and found faithful

- fig:value-rel against `MVbody` and `MVarr` at both modes. V-Unit, V-Sess
  (one entry, `seqv s' s`, in mode N `ssub s' s ∧ fle a fm.1 ∧ fm.2 = mt`),
  V-Prod, V-Sum, V-Arrow (`lbx_le`, `cabove a` for the shaded floor,
  `ccall a` for Θ_c ≥ Θ − a with the same ends and tickets, `ub_ltu`,
  index j + c_beta ≤ n with the γ ≤ β reading at κ_L through VNa and ENb),
  V-Box (`wholds`, `ub_ltu` at `ub[xs]`, index j + c_force ≤ n, which is
  γ < β in both tables), V-Ex. The replacement forms `≈ / ≲` of V-Sess and
  O-Link are sound because `ssub_df` gives ≈ on erasures from ≲.
- fig:term-rel and fig:term-obl against `MEbody`, `mat_cost_E` and the ten
  `mo_*` clauses, premise by premise, with `cact` as `spare(Θ ∖ o, ε)` plus
  the head of the type, `fspare (dom ΨM)` of O-Send redundant, `mnew`,
  `tsum_ok`, `sel_pt`, `bra_pt`, `plink`, `lok` (f_1 + m_2 > N read at the
  credit as a lower bound), the thunk of O-Spawn as V-Arrow at
  `(∗ ⊸^⊤_⊥ [∞] ∗)^0`. The cost tables κ_DF and κ_L match CostTable.v.
- def:readiness against `ready_t`, `ready_p`, `below_rest`,
  `above_offered`, `stable_t`, `stable_p`, `link_t`, `link_p`.
- fig:proc-obl P-Zero, P, Q-Send, Q-Recv against `Ptop`, `Pclauses`,
  `q_send`, `q_recv`, `send_split`, `recv_ok`, `recv_back`, `recv_env`
  (the payload at β because `c_give κ_DF = 0`, γ < β because
  `c_take = 1`).
- def:rel-anatomy. P reads V at mode None (`mk_marg`, MAP case), mode
  None reads `mproj Ψ` alone (`mnone_indep`), `Vrel`, `Erel` at `mlift`.
- def:sem-judgments against `sem_typed_at`, `sem_typed`, `sem_ptyped_sw`
  (strict relation worlds are the paper's consistent worlds, ranked ones
  carry a rank, both recorded in the map under w-world, w-ext, t-lf-wf),
  up to M3.
- thm:compose against `sem_p_term` (`sth`) and `sem_p_connect_sw`
  (`conn`), thm:fundamental-terms against `fundamental` (`sworld_wf W` is
  the paper's `≺_A ⊆ Point_A × Point_A`, `wstrict R` the consistent W'),
  thm:fundamental-proc, thm:adequacy (`sacyc` plus well-formedness),
  thm:df, lem:two-closes (`facts_const` is well-formedness), prop:flag-*
  (the section context of SemBranch.v fixes R with `wmodels R (Wa ⊔ Wb)`
  and `wstrict R`), cor:flag-df.
- def:lf-ann table against Counters.v and Costs.v, def:counters against
  `Em_cle` and `Em_credits`, def:lf-rel against the fields of `soup_gen`
  with η folded into Σ (recorded in p-typing and sp.lfsem), def:lf-judgment
  against `lf_sems`, `lf_semk`, `SoupK`, thm:lf-compose against
  `lf_p_term` and `lf_p_connect`, thm:lf-fundamental against `lf_thread`,
  `lf_fundamental`, `lf_sems_adequacy`, thm:lf against `lf_soundness`,
  thm:conserv against `conservative`, each up to M2, M4, S4 and S5.
- The listings ex-cycle, ex-flag, rx-postpone and rx-delegate against
  `cy_main`, `sbv_thread`, `sb_partner`, `sb_not`, `pp_*`, `dl_*`, and
  the rows of fig:lf-example against `cy_typedN` at N = 4.
- Sections 2, 3 and 6 after the fixes of fable-review-s236.md. E-Spawn,
  E-New, P-Term, P-Connect, def:runs, def:df and the oracle table were
  re-read against `e_spawn`, `e_new`, `p_term`, `p_connect`, `run_step`,
  `maximal`, `wfair`, `lock_free`. The leftovers that review listed for the
  relation are done. V-Sess and the map write ≲, def:lf-ann points to the
  partial lowering of conv:lf.
- Every `\rocq{…}` name in the body names a declaration that states the
  cited fact, with the two exceptions C1 and C2.
- Of the 52 recorded deviations outside the semantic and theorem sections
  and the 14 inside them, each one describes a real difference correctly. The real
  differences without a record are D1, D2 and D3.

## Resolution

Branch fix-full, 2026-11-28. Each finding was checked against theories/
before the fix.

- W1 fixed. `mo_new` is `cfresh c (mproj Ψ) → ∃ …`. O-New in
  fig:term-obl and e-obl reads `c^± ∉ dom Θ ⇒ ∃ S, π, W' ⊒ W. …`; the
  note O-New.cfresh says it is a hypothesis.
- W2 fixed. V-Box.noends is `fends(e) = ∅`, as `MVbody` at `TBox`.
- W3 fixed. sr-reading caption reads the one relation in mode N.
- M1 fixed. Q-Tau reads `∃ W' ⊒ W. P' at_{W'} Σ` in fig:proc-obl and
  p-obls (`q_tau`), the p-obls caption says a creation may grow the world.
- M2 fixed. thm:lf-compose (1) assumes excluded middle (`lf_p_term`), (2)
  nothing (`lf_p_connect`). thm:lf-fundamental assumes excluded middle for
  (1)-(3) (`lf_thread`, `lf_fundamental`) and functional choice in
  addition at (3) (`lf_sems_adequacy`).
- M3 fixed. def:sem-judgments quantifies over Y with `W ⊢ u ≺ Y`
  (`rest_ok`), sj-all formula, df variant and caption the same.
- M4 fixed. def:lf-rel: session types S, S' of the two ends with
  `\overline{S} ≲ S'` (`sp_pdual`).
- C1 fixed. def:ranked cites `swf` and `wf`, def:lf-judgment adds
  `wranked`.
- C2 fixed. lem:bind is stated for one evaluation frame f, as `Erel_bind`.
- U1 fixed. The caption of fig:proc-obl defines κ(ev) (`ev_cost`), κ(ℓ)
  for a step of one thread, κ(send) + κ(recv) for a message between two.
- N1 fixed. The body writes `\Erel`, `\Vrel` (E^{W,N}_β) in def:counters,
  def:lf-rel and thm:lf-fundamental. The map keeps its own E[κ_L].
- N2 fixed. `opened(Σ, Σ_e, Θ_e)` in def:proc-conds and Q-Send.
- N3 fixed. `S_{x^{+}}` in e-obl (O-Send, O-Recv) and p-obls (Q-Send, Σ').
- N4 fixed. "each session action other than link" (`c_link κ_L = 0`).
- N5 fixed. The sr-reading row reads `P ∈ L^{N,W}_β⟦Σ ⊢ T⟧`.
- D1 fixed with M1 (formula, no deviation needed).
- D2 partly wrong. The tags exist: the page shows the `assumes` of the
  notes a block hovers (tools/proof-map/page/index.html, assumesOf), and
  th.lf-p-term, th.lf-fundamental, th.lf-sems-adequacy and th.lf-soundness
  carry EM or EM, FC. So th-compose, th-fund-proc, th-adeq and th-sound
  have their tags and the intro sentence holds. The one gap was
  th.lf-thread (`lf_thread` takes EM), which now assumes EM, so th-terms
  shows the tag too.
- D3 fixed. The ex-forkjoin listing keeps `let ∗ = u in` in its three
  thunks (`fjr_main`, `wkr_body`).
- S1 fixed. source.revision 7e04acd, the commit with the final theories/
  of the branch (only a comment changed). gen/defs.tex prints it.
- S2 fixed. Notes sp.own, sp.rel and sp.delta read A, Θ_t and ≲, and cite
  no `sp_dom`.
- S3 fixed. def:lf-ann counts forces in both items.
- S4 fixed. thm:lf-fundamental (1) at each W' that models W.
- S5 fixed. thm:lf-compose (2) asks pfree of Σ_C only.
- S6 fixed. Comments of value-rel.tex and term-rel.tex.
- S7 fixed. LFCycle.v header: the spawn costs nothing.
- The overfull box of the oracle table is gone (second column p{0.4\linewidth}).
- Open. The PAR line at paper/5-lock-freedom.tex after thm:lf ("excluded
  middle and functional choice enter only here and in
  thm:lf-fundamental") now contradicts thm:lf-compose (1).
