# Review of main f1368425, 2026-12-03

Scope. The lock-free process relation P_Ξ (theories/relation/Relation.v,
theories/soup/LFCompose.v, theories/lockfree/PAdequacy.v, theories/compat),
the ticket arithmetic (theories/types/Costs.v), the embedding
(theories/static/Embed.v), the surface algorithm
(theories/algorithmic/Surface.v), the paper figures and prose that render
them, the map blocks p-rel, p-obls, p-held, p-next, sj-all, th-compose,
th-conserv, alg-thms, and the quirks list. Every definition cited below was
read in the Rocq source at f1368425, not in a note.

Each finding gives the file and line, what is wrong or redundant, and what
would change. CONFIRMED means the claim was checked against the code or by
a search over the tree. SUSPECTED means the direction is clear and the
check is named but not done.

## What holds

The two mistakes of the earlier review are gone, and the class is clean.

- Restricted entries carry no protocol. Every path that writes an entry of
  a restricted end writes the constant `sres` (Relation.v:1282 at a
  creation, :1291 and :1299 after a synchronisation, :1220 in the first
  case of `hlink`, :1339 in `hforget`), and `hk_shape` (Relation.v:1124)
  forces it at every state. The only reads of a protocol field of a
  restricted end are `idle` tests, which `sres = SEnd` answers with
  "live" uniformly. Points, credits and tickets of restricted ends are
  stored and are not protocol-derived. CONFIRMED.
- P-Connect reads its components through P alone. `lf_p_connect`
  (LFCompose.v:283) takes `Pm` of each side at level n+1, extracts `hok`
  by `Pm_hok` and goes down to n, and `sem_pm_connect`
  (compat/ConnectP.v:155) is an induction over the steps of both sides.
  `lf_fundamental_names` (soup/LFTyped.v:35) reads the typing derivation
  of a component only for `pfree Σ_C`, a fact about its interface.
  CONFIRMED.
- P-Term reads the thread through E alone (compat/PTermLF4.v:207,
  `sem_pm_term_lf`, premise `Em ... Θ T ∅ None t`). CONFIRMED.
- `ntyped` (Embed.v:473) is a faithful transcription of `typed` at
  9cd6d958. A normalised diff of the two rule lists differs only in the
  projections `.1` and in `Some N` (scratch diff, not kept). CONFIRMED.
- The map formulas of P, Q-Tau to Q-Link, held, ready^Ξ and the update
  agree with the Rocq up to the recorded deviations. The one unrecorded
  gap is harmless. The map's first link case requires the entry of
  $\overline{o_1}$ and the Rocq `hlink` (Relation.v:1219) does not, and
  the two coincide under `hk_restr`, which `hlink_iff4` already states.
  CONFIRMED.
- Quirks marked resolved that hold at f1368425. A2, A3, A4, A9, B6, B9,
  C1, C2, C5, D5, F2, G3, H5, I1, J1 (both comments are fixed, Fair.v:172
  and Contexts.v:17), J2, J3. CONFIRMED.

## Findings, ranked

### 1. The soup is a second lock-free engine that stores protocols of restricted ends

theories/soup, 6414 lines in 24 files. `soup_gen` (soup/State.v:72) keeps
an environment `A : senv` with a protocol for every end, and `sp_sdual`
and `sp_pdual` (State.v:81, :83) read `A !! o` for `ech o ∈ (s_q a).1`,
the restricted channels. That is the design principle 2 violation that
P_Ξ removed, kept alive in a parallel judgment `lf_semk`/`SoupK`
(soup/SoupCompose.v). The main chain does not use it. `lf_soundness`
(LFTyped.v:52) goes through `lf_sems_adequacy` and `plf_adequacy`, and
PAdequacy.v imports soup/ only for `Relabel`, `LinkMaps` and
`LFRunFacts`, none of which read `soup_gen`. The soup is still public.
CheckAll.v prints `lf_soup_connect`, `lf_soup_term`, `lfsoup_step`,
`soup_no_free_divergence`, `lf_adequacy` and `lf_thread_progress`, and
LFCompose.v:29 exports soup/SoupCompose into every file that imports
the judgment. The notes still call it the judgment (finding 6).

Simplification. Move `Relabel`, `LinkMaps` and `LFRunFacts` next to
PAdequacy.v, drop the rest of theories/soup and the six CheckAll lines, and
keep `lf_soup_connect` and `lf_soup_term` only if a paper statement needs
them, which none does (4-relation.tex cites `lf_p_term`, `lf_p_connect`,
`lf_sems_adequacy`, `plf_adequacy`). What it removes. One of the two
places where a restricted end has a session type, and the stale verdicts
built on it. CONFIRMED for the dependency structure, SUSPECTED for the
exact set of soup lemmas PAdequacy.v needs, which a build after the move
settles.

### 2. The paper's surface theorem states what the Rocq does not prove

paper/6-algorithmic.tex:66 to :75 (thm:algo-surface) states
$\Gamma;\Delta \vdash e : T \iff \exists u.\ |u| = e \land \Gamma;\Delta
\vdash u \Rightarrow T$ for surface terms $u$ whose `new` carries no
tickets, "at every finite bound N", and cites `styped_iff`. The Rocq
`styped_iff` (Surface.v:412) relates `syn` on annotated terms whose
creations take candidate tickets (`tk_in (Some n) t`) to tk-free surface
synthesis. It does not mention `typed`. `styped_iff_any` (Surface.v:424)
relates `typed` to surface synthesis, and there $u$ carries ticket
annotations. No theorem relates `typed` to tk-free surface terms, and
none can at a fixed $n$. A derivation of `typed W (Some tt)` with a
creation at tickets $(7, (7, \infty))$ has no tk-free elaboration at
$n = 5$, because `tk_cands (Some 5)` (Surface.v:94) stops at 5. The
co-tickets log records this (T6, p-xi-log.md) and the paper was not
updated. The map block alg-thms is correct here, its last line shows
$\mathsf{cand}_n(t)$.

Mismatch. Replace the body of thm:algo-surface by the two Rocq statements,
`styped_iff_any` for the biconditional with annotated `new`, and
`styped_iff` for the tk-free form restricted to candidate tickets, and
drop "at every finite bound N". CONFIRMED.

### 3. A relation mode nobody reads, and E and P disagree on it

The relation mode is `option mode` with three values. `None` is the
counter-free instance, `Some (Some tt)` the lock-free one, and
`Some None` exists so that `typed_msem` (relation/MFund.v:29) holds at
every typing mode. That is the only reason for `tfin` inside the relation.
`mo_new` asks `cnt cm (λ N, tnew N m1 m2)` (Relation.v:900) and
`tnew μ` (Costs.v:235) makes finiteness conditional on `μ ≠ None`. P does
not follow. `hk_cap` (Relation.v:1128) asks finite tickets of every entry
at every `Some _`, as the co-tickets log T3 records. So at mode
`Some None` a thread typed at mode None, with tickets $\infty$, is in E and
fails P-Term. No theorem reads that mode. `typed_msem` has one client,
`lf_thread` (MFund.v:213), at `Some tt`, and the literal `Some None` does
not occur as a relation mode anywhere in theories (grep).

Simplification. Make the relation mode `option unit` (or a `bool`), state
`typed_msem` at `Some tt`, and let E's creation ask `tpair m1 m2 ∧ is_Some
m1.1 ∧ is_Some m2.1` outright. What it removes. `tfin` and `tnew` from
the relation (they stay in typing, where mode None is real), the `cnt cm
(λ N, ...)` binders that read the inner mode, and one case split from
every lemma that is generic over `N : mode` in relation/ and compat/.
CONFIRMED that the mode is dead, SUSPECTED that the generic lemmas
specialise without new proof work.

### 4. Excluded middle in the lock-free fundamental theorems comes from the rank type

thm:lf-compose (1) and thm:lf-fundamental (1) and (2) assume excluded
middle. The only source is the creation at a ranked world. `Erel_new`
(compat/Redex.v:525) takes `EM` for `list_max_rank` (relation/Ranks.v:140),
which needs `ole_total` (Ranks.v:125), and `Em_new` (relation/MRedex.v:555)
inherits it. `wfit` (static/Fundamental.v:406) packs the hypothesis into
a Prop definition, `wstrict W ∨ (wranked W ∧ is_Some N ∧ excluded_middle)`,
and `lf_thread` (MFund.v:213) threads it. `two_below_gd` (Ranks.v:159)
shows the obstacle is the rank type itself. With Brouwer-tree ranks, the
principle "two ranks below $c$ have a common bound below $c$" implies
Gödel–Dummett logic, so no proof over `rank_ord` avoids a classical
principle at a creation that has to sit below a given point.

Simplification. Ranks with a decidable order (ordinals below $\varepsilon_0$
in Cantor normal form, or any well-ordered type with decidable comparison)
make `ole_total` a lemma, remove `EM` from `Erel_new`, `Em_new`,
`lf_thread`, `lf_p_term`, `lf_fundamental` and `live_fundamental_ranked`,
and remove the definition `wfit`. The paper's "assume excluded middle" then
survives only in adequacy, where `exist_prop` (relation/ExProp.v:18) needs
EM and FC with the present index type, because the limit that bounds the
failing levels must be indexed one universe below `Ix`, so a sigma type
over `Ix` does not fit and a choice function is the way out. Dependent
choice (lockfree/FairRun.v:73) serves non-vacuity only. SUSPECTED. The
check that is missing is whether `wchain_lt_wf` (types/Worlds.v) and the
rank constructions of `gen_new_sem` go through at a smaller rank type.

### 5. Paper prose and figure comments still state the bound N

The co-tickets merge of 2026-12-03 removed N from `typed` and `ptyped`
and from the relation, and the paper figures follow (proc-conds.tex shows
$m + m' \leq \min(u, u')$). The prose and three comments do not.

- 4-relation.tex:345 and :355, "Let $N \in \mathbb{N}$", and :367, "well
  typed at a finite bound". `lf_p_connect`, `lf_fundamental` and
  `lf_soundness` have no N (LFCompose.v:283, LFTyped.v:52, :55).
- 4-relation.tex:281, "$\vdash^{F}_{W,\infty}$". `conservative`
  (static/Conservativity.v:572) is at mode None.
- 3-typing.tex:22, "the lock-free instance at a finite bound N", and :163,
  "two tickets summing to at most N". P-Term asks `tpair m m'`
  (Typing.v:312).
- paper/figures/process-typing.tex, caption, "bounds the tickets of each
  interface end by N". The formula above it says $\tk(o) < \infty$, which
  is `tfin` (Typing.v:314).
- paper/figures/proc-conds.tex:83, "The Rocq hacq and hghost keep an
  unused parameter N". `hacq` (Relation.v:1251) and `hghost`
  (Relation.v:1269) take `K : gset chan` and nothing else.

CONFIRMED. The author writes the prose, so this lists the places.

### 6. Stale text in the map and the notes

- Map block p-next, deviation on $\rightharpoonup_\tau$, "`hacq` and
  `hghost` keep the mode argument `N` as an unused parameter". False at
  Relation.v:1251 and :1269. CONFIRMED.
- Map block alg-thms, second deviation, "The Rocq takes the number $n$ of
  the candidates from the mode argument `Some n` of `typed`". The mode of
  `typed` is `option unit` (Costs.v:14) and carries no number. The number
  is the fuel argument `N` of `ssyn` (Surface.v:187), read as `fmode N`
  for the mode and as the bound of `tk_cands`. CONFIRMED.
- lock-freedom-quirks.md:73 (A6 verdict) and :83 (A7 verdict) say the
  lock-free judgment is the soup, `lf_sem` in soup/Soup.v. At the commit
  the verdicts cite, d632ff82, LFCompose.v:21 already says the soup is no
  longer the judgment and defines `lf_semx` over P_Ξ. The quirk A6 is
  resolved, for the reason that `LFP` no longer exists, and the stated
  reason is wrong. CONFIRMED.
- lock-freedom-quirks.md:381 (F4 verdict), "The local fix, `kren` defined
  as `kmapr`, sits in Relation.v". `kren` (Relation.v:125) is still its
  own `list_to_map` definition next to `kmapr` (Relation.v:1062) with the
  same body. The fix is not applied. CONFIRMED.

### 7. A redundant conjunct in P-Held and in the thread invariant

`hk_cap` (Relation.v:1128) asks `is_Some en.2.1 ∧ fle en.2.1 en.2.2.1 ∧
is_Some en.2.2.1`. The first conjunct follows from the other two, because
`fle None (Some _)` is `False` (Costs.v:16). The same three conjuncts are
`mcap` (compat/PTermLF.v:85). The two-conjunct form already exists as
`tcap` (Costs.v:164), and the arrival and payload caps of `mq_send` and
`mq_recv` (Relation.v:1435, :1448) use the two-conjunct form. The map
block p-held writes $a \leq m < \infty$, the two-conjunct form.

Simplification. `hk_cap : ∀ o en, hview Ξ !! o = Some en → tcap en.2.1
en.2.2` and the same for `mcap`. What it removes. One conjunct, one
spelled-out predicate at two sites, and the small gap between the map and
the Rocq. CONFIRMED.

### 8. The credit component of the interface annotations is never read by the semantics

`iann := cend → fuel * tix` (types/Types.v:541). The first component, the
credit, is read in one place, `tenv_ofk` (static/Contexts.v:98), which
feeds P-Term's typing premise. The judgment `lf_semx` (LFCompose.v:204)
puts the credit of every interface end at its tickets (`tkmenv`,
soup/SoupCompose.v:426), and so does `lf_thread` (`tkm`, MFund.v:203),
which is sound because E is upward closed in credits (`Em_credits`,
CheckAll.v). The paper's $\Sigma^{\top}$ says the same (4-relation.tex,
def:lf-judgment). A credit $a < m$ on an interface end only restricts the
typing premise, so the general choice is $a = m$. P-Connect reads only
`(η o).2` (Typing.v:323).

Simplification. `iann := cend → tix`, `tenv_ofk η Σ` at credit `(η o).1`,
`khalf N := λ _, (fhalf N, N)`, `iann_bd` (Embed.v:276) drops a component.
What it removes. One field of every interface annotation, the premise
`fle (η o).1 (η o).2.1` of examples such as `fw_ptyped`
(examples/Forwarder.v:84), and the question what the paper's $a$ on an
interface entry means. CONFIRMED that the semantics ignores it, SUSPECTED
that no example relies on an interface end below its tickets.

### 9. A redundant conjunct inside the offered receive

`hrecv` (Relation.v:1359) asks `hlow i {[o]} Ξ Ξ1 ∧ Ξ1 = hlmax i {[o]} Ξ`.
The equation fixes Ξ1, and `hlmax_hlow` (compat) derives the `hlow`
conjunct from the X7 conjunct `∃ Ξ1, hlow i {[o]} Ξ Ξ1` of the same clause
(Relation.v:1443). The log D5 says so and keeps it as "the Rocq form
only". Minimal rules say drop it. CONFIRMED.

### 10. A global ticket bound survives in the surface algorithm

`ssyn W N` (Surface.v:187) takes `N : fuel`, used both as the mode
(`fmode N`) and as the bound of the candidate tickets (`tk_cands`,
Surface.v:94). This is the one place where a single number bounds the
tickets of every channel of a term. It is explicit, not hidden, and
finding 2 is its consequence in the paper. A per-creation bound, or
inference of tickets as linear constraints as the paper's open item says,
would remove it. CONFIRMED that it exists, no simplification proposed.

## Checked and found in order

- `hready` (Relation.v:1378) reads `hpt Ξ o` with a default point when `o`
  is unheld. Under `hk_redex` a non-link redex end is held by its thread,
  so the map's form with $\Xi(o) = t{:}\eta_x$ is equal under P-Held.
- `hk_fit` and `hk_busy` are needed, by the X9 counterexample in
  p-xi-log.md, which PAdequacy.v:5 restates.
- `tlink a1 (m2, ∞)` holds only at $a_1 + m_2 = \infty$ (Costs.v:166), so
  an end with bound $\infty$ is never linked at finite credits. That is
  what the paper's $a_1 + m_2 > u_2$ says.
- `lf_semx` chooses Ξ per level and `lf_semx_uniform` (LFCompose.v:216)
  recovers one Ξ under EM and FC. P-Term supplies one Ξ for every level
  anyway (`pm_term_lf`, compat/PTermLF5.v:87).
- `Em_credits` and `Pm_cup` (compat/Fusion.v:3210) give the upward
  closure in credits that findings 3 and 8 rely on.
- No scratch file was left under theories/.
