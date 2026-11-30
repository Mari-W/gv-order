# P_Ξ, the lock-free process relation with held ends

2026-11-29, main at d2c43ea2, branch p-lf-v2 at 2eda0c40 (checkpoint 3.7).
Author decision of the same day, P_Ξ replaces the run-based P_LF. This note
is the design the implementation agent switches to. Analysis on paper. It
builds on lf-ranking-clause.md (why the interface alone cannot carry the
measure) and reads the Rocq named there plus soup/State.v (`soup_gen`,
`kenv`), soup/Soup.v (`own_next`, `lf_next`, `lf_run_state`), soup/Relabel.v,
soup/PSoup.v (`kfull`), the headers and imports of OSoupStep.v, OSoupSync.v,
OSoupLink.v, lockfree/Criterion.v (the section hypotheses), relation/Ord.v
(`ord`, `ole`, `olt`, `olt_wf`, `oadd`, `onat`), types/Costs.v (`fuel`, `fle`,
`lgt`, `tsum_ok`, `ncap`, `lgt_tsum_lt`), soup/LFCompose.v (the statements of
`lf_sems`, `lf_p_term`, `lf_p_term_gen`, `lf_p_connect`, `lf_sems_adequacy`,
`lf_connect_adequacy`), soup/LFTyped.v, and paper/figures/proc-obl.tex,
proc-conds.tex on the branch. Stage 3 of p-lf-v2 changed nothing under
relation/, compat/, types/, lang/, static/ or examples/ (empty diff
da523b71..2eda0c40 on those directories), so the stage-2 state is the branch
tip minus soup/ and lockfree/ additions. No paper page was read, so no fact
was recorded.

## 0. Summary

P at mode Some N is read over a configuration q (threads with identifiers)
and a map Ξ of held ends. An entry of Ξ names the thread holding the end and
the end type with its credit and tickets, `o ↦ (i, S_x^{a,m})`. The interface
is the part of Ξ on channels that are not restricted, so there is no
separate Ψ. Four things are new against P at mode Some N of p-lf-v2. P-Held
asks the consistency of Ξ at every state. The update `Ξ --ev--> Ξ'` replaces
`ctau`, `mhop`, `mext`, `mixfit`, `mrecv_env` and F2 by one relation per
event, in which every channel action of a thread lowers the credit of each
other non-idle end it holds. P-Ready gains the per-thread form of readiness
over Ξ. Q-Link and Q-Link-Mixed become one Q-Link, whose effect on Ξ is the
soup's `csub` renaming. Everything run-level goes. Adequacy is
lockfree/Criterion.v with `wt` = the thread holding the dual end, `fu` = its
credit, `we` = the point. P-Term is the soup from E followed by "a soup is in
P_Ξ" (PSoup.v adapted). P-Connect is `sem_pm_connect` with Ξ1 ∪ Ξ2.

Counters stay finite. Section 2 gives the reason and the counterexample.
K-Tick is written as a strict decrease, so the switch to ordinals, if ever
wanted, is confined to the fuel type and the pair bound.

Every `*_lock_free`, `lf_soundness`, `lf_sems_adequacy`,
`lf_connect_adequacy`, `lf_p_connect` and every DF theorem keeps its
statement. `lf_p_term` and `lf_p_term_gen` gain `pfree Σ`, which `p_term`
supplies, so `lf_fundamental` is unchanged. EM and FC appear in the adequacy
theorems only, as today.

## 1. Definitions

### 1.1 Held ends

```
Abbreviation hentry := (nat * mentry)%type.          (* holding thread, ((S, x), (a, m)) *)
Abbreviation held   := (gmap cend hentry).

Definition hview (Ξ : held) : menv := snd <$> Ξ.                       (* the entries *)
Definition hifc  (C : gset chan) (Ξ : held) : menv :=                  (* the interface *)
  filter (λ oe : cend * mentry, ech oe.1 ∉ C) (hview Ξ).
Definition holds (Ξ : held) (i : nat) (o : cend) : Prop := ∃ en, Ξ !! o = Some (i, en).
Definition hpt (Ξ : held) (o : cend) : point := default (pvar 0) ((λ e : hentry, e.2.1.2) <$> Ξ !! o).
```

`mproj`, `mpen`, `mctr`, `mwf`, `mlift`, `tkmenv` apply to `hview Ξ` and
`hifc C Ξ` unchanged. At mode None the relation reads `mproj (hifc C Ξ)`
only, so `Prel` is a theorem-level reading as today (section 1.7).

### 1.2 P-Held, the consistency of Ξ (Rocq `hok`)

```
Record hok (N : fuel) (T : ty) (q : config) (Ξ : held) : Prop := {
  h_tfree  : tfree T;
  h_thread : ∀ o i en, Ξ !! o = Some (i, en) → is_Some (q.2 !! i);
  h_restr  : ∀ o, ech o ∈ q.1 → o ∈ dom Ξ ∧ edual o ∈ dom Ξ;
  h_dual   : ∀ o i i' S x S' x' fm fm', ech o ∈ q.1 →
             Ξ !! o = Some (i, ((S, x), fm)) → Ξ !! edual o = Some (i', ((S', x'), fm')) →
             x' = x‾ ∧ ssub (dual S) S';
  h_ifc    : pfree (mproj (hifc q.1 Ξ));                     (* no channel has both ends in the interface *)
  h_cap    : ∀ o en, hview Ξ !! o = Some en → is_Some en.2.1 ∧ fle en.2.1 en.2.2 ∧ fle en.2.2 N;
  h_tsum   : ∀ o en en', ech o ∈ q.1 → hview Ξ !! o = Some en → hview Ξ !! edual o = Some en' →
             tsum_ok N en.2.2 en'.2.2;
  h_redex  : ∀ s o, waits q s o → holds Ξ s o
}.
```

This is `soup_consistent` of soup/State.v with the environment A folded
into the entries (`kfull A K` of PSoup.v is exactly a `held`), `sp_closed`
replaced by the definition of the interface, and one new field, `h_redex`,
a thread's redex end is held by it. `h_redex` reads `waits`, the step-based
predicate OpenRun.v already uses, so it is not a condition on the free ends
of a term. `h_tfree` and `h_ifc` move the judgment conjuncts of D14 into the
relation.

### 1.3 The update, `Ξ --ev-->_N Ξ'` (Rocq `hnext`)

One relation, by cases on the event. `moves ev` is `fends w` of a sent
value or `fends v` of a spawned closure, as `mq_send` and `mo_spawn` read
them today. "i acts on o" is the subject of a message, close, select or
branch of thread i. A link and a β step act on nothing.

The decrement of one actor i, acting on the ends O (one end, or none at a
force), with the moved ends M:

```
Definition hdec (i : nat) (O M : gset cend) (Ξ Ξ' : held) : Prop :=
  ∀ o en, Ξ !! o = Some (i, en) → o ∉ O → o ∉ M →
    (idle en.1.1 → Ξ' !! o = Some (i, en)) ∧
    (¬ idle en.1.1 → ∃ a', Ξ' !! o = Some (i, (en.1, (a', en.2.2))) ∧ flt a' en.2.1).
```

`flt a' a` is strict, `fle (fadd a' (Some 1)) a`. A strict decrease from
`Some 0` is impossible, so at credit 0 the next channel action of i is on o.
This is F-Count of E (`fspare` and `mtick`) in one line, and E's instance is
`a' = a − 1`.

The cases.

```
β, let, case, …          Ξ' = Ξ
force by i               hdec i ∅ ∅ Ξ Ξ'  ∧  Ξ' agrees with Ξ off i
new c by i               ∃ S π m1 m2, tsum_ok N m1 m2 ∧
                         Ξ' = Ξ[c⁺ ↦ (i, ((S, π), (m1, m1))), c⁻ ↦ (i, ((dual S, π‾), (m2, m2)))]
spawn v by i, child j    Ξ' = Ξ with the owner of every e ∈ fends v set to j, entries unchanged
sync i on o, j on o‾,    Ξ !! o = Some (i, ((S0, x), (a, m))), S0 ≅ !ξ.U.S, dual for o‾,
  payload w              hdec i {o} (fends w) Ξ Ξ'  ∧  hdec j {o‾} ∅ Ξ Ξ'  ∧
                         Ξ' !! o = Some (i, ((S, x⁺), (m, m)))  ∧  Ξ' !! o‾ = Some (j, ((S‾, x⁺‾), (m', m')))  ∧
                         ∀ e ∈ fends w, Ξ !! e = Some (i, en) → ∃ a', Ξ' !! e = Some (j, (en.1, (a', en.2.2))) ∧ (idle en.1.1 ∨ flt a' en.2.1)
sync close               both ends leave, hdec on both actors
sync select i / branch   as the message with no payload, points sel_pt x b and bra_pt x‾ b, protocols the branch
link o1 o2 by i          Ξ !! o1 = Some (i, ((S1, x), (a1, m1))), Ξ !! o2 = Some (i, ((S2, x‾), (a2, m2))),
  (τ with PickLink,      ssub S1 (dual S2) ∧ lgt N a1 m2 ∧ lgt N a2 m1 ∧
   or an offer)          Ξ' = kmapr (csub o1 o2) (delete o1 (delete o2 Ξ))
offer send i on o, w     hdec i {o} (fends w) Ξ Ξ'  ∧  Ξ' !! o = Some (i, ((S, x⁺), (m, m)))  ∧  dom Ξ' = dom Ξ ∖ fends w
offer recv i on o, Ψin   hdec i {o} ∅ Ξ Ξ'  ∧  Ξ' !! o = Some (i, ((S, x⁺), (m, m)))  ∧  Ξ' = … ∪ ((λ en, (i, en)) <$> Ψin)
offer close / sel / bra  as the sync cases for the one actor
```

Everything not named keeps its entry. `kmapr (csub o1 o2) ∘ delete o1 ∘
delete o2` is `own_next`'s link case verbatim (soup/Soup.v). For an internal
link it renames the end o1‾ to o2, so the thread holding o1‾ now holds the
entry under the name o2. For a link of a restricted end c with an interface
end o (PickLink c o) it renames c‾ to o, so the interface entry of o becomes
the entry of c‾ with its holder, protocol, point, credit and tickets, which
is what Q-Link-Mixed and `mixfit` chose existentially. For an offer link of
two interface ends neither dual is in Ξ, so both entries leave and nothing
is renamed. One case covers the three links, and the paper's Q-Link is one
rule.

F1 is built in. A restricted end leaves at a send with its own entry
lowered, and its dual end stays with its entry and is an interface end from
then on because its channel is no longer restricted. There is no Ψe, no
`send_split`'s Σe at mode Some N, no `mext`, and no F2.

### 1.4 P-Ready over Ξ (Rocq `hready`)

```
Definition hready (W : world) (q : config) (Ξ : held) : Prop :=
  ∀ s o, waits q s o → ¬ link_at q s →
    ∀ e i en, Ξ !! e = Some (s, en) → e ≠ o → ¬ idle en.1.1 →
      W ⊢ hpt Ξ o ≺ (en.1.2)‾.
```

A thread whose redex is on o, holding e at x, has pt(o) ≺ x‾. This is
`below_rest` of `ready_t` with the future F empty, read per thread through
the holders in Ξ. A link redex is exempt, as in `ready_t` (`link_t t ∨
below_rest …`), because E-Link has no point premise. The exemption is the
one `ready_t` has, not a run-level disjunct.

### 1.5 The clauses of P at mode Some N

Read in every W1 ⊒ W, X the least fixpoint over cost-0 steps, Pl the levels
below, as `MPclauses` today. The process argument is a configuration q.

```
P-Stop    pirred q → ∃ v E, erase q = (∅, {[+ v +]} ⊎ E) ∧ VN W1 (hview Ξ) T v ∧ ∀ e ∈ E, e = EUnit
P-Ready   ¬ pirred q → ready_W1 (mproj (hifc q.1 Ξ), erase q)   ∧   cnt (hready W1 q Ξ)
P-Held    cnt (hok N T q Ξ)
Q-Tau     istep q ev q', ev_tau ev →
            ∃ W' Ξ', W ⊑ W' ∧ cnt (hnext N ev Ξ Ξ') ∧ ctau None (mproj ∘ hifc) ∧ at_cost (ev_cost ev) W' Ξ' T q'
Q-Send    istep q (EvOffer i (SSend o w)) q', Ξ !! o = Some (i, ((S0, x), (a, m))), S0 ≅ !ξ.U.S →
            ∃ Ψout Ξ', mproj Ψout = … (send_split, mode None) ∧
              cnt (dom Ψout = fends w ∧ (∀ e en, Ξ !! e = Some (i, en) → e ∈ fends w →
                     ∃ a', Ψout !! e = Some (en.1, (a', en.2.2)) ∧ (idle en.1.1 ∨ flt a' en.2.1)) ∧
                   hnext N (EvOffer i (SSend o w)) Ξ Ξ') ∧
              at_cost_V (c_give κ) W Ψout (payload_at ξ U x) w ∧
              at_cost_P (c_give κ) W Ξ' T q'
Q-Recv    istep q (EvOffer i (SRecv o w)) q', Ξ !! o = Some (i, ((S0, x), (a, m))), S0 ≅ ?ξ.U.S →
            ∀ j Ψin Ξ', j + c_take ≤ n → set_map ech (dom Ψin) ## q.1 →
              recv_ok (mproj (hifc q'.1 Ξ)[o ↦ (S, x⁺)]) (mproj Ψin) →
              cnt (mwf Ψin ∧ (∀ o' en, Ψin !! o' = Some en → fle en.2.2 N) ∧
                   mrecv_ok N (hview Ξ)[o ↦ …] Ψin ∧ hnext N (EvOffer i (SRecv o w)) Ξ Ξ') →
              Vl j W Ψin (payload_at ξ U x) w →
              Pl j W Ξ' T (q'.1 ∪ recv_back (mproj (hifc …)) (mproj Ψin), q'.2)
Q-Close, Q-Select, Q-Branch    as today, with cnt (hnext N ev Ξ Ξ') fixing Ξ'
Q-Link    istep q (EvOffer i (SLink os)) q' →  the link case of hnext, at_cost (c_link κ) W Ξ' T q'
```

At mode None `cnt` is True and the clauses are today's `mq_*` read on
`mproj (hifc q.1 Ξ)`. At mode Some N the existential Ψe of `mq_send`, the
`mrecv_env` of `mq_recv` and the `mtau_env`, `mheld`, `mlinked`, `mixfit`
of `mq_tau` are gone. The channels of `recv_back` are added to the
configuration's restricted set as today (D13), and both ends of such a
channel stay in Ξ' with their holders.

Q-Recv quantifies over Ξ' as well as Ψin because `hnext` at a receive has
one free choice, the decrement of i's other ends, which the environment does
not fix. Everything else in Ξ' is determined.

### 1.6 The judgment

```
P_Ξ^{N,R}⟦Ξ ⊢ T⟧ q    :=  ∀ n, Pm κ_L (Some N) n R Ξ T q

Σ ⊩^{N,η}_W p : T    :=  ∀ R, wmodels R W → wranked R →
                           ∃ q Ξ, erase q = p ∧ hifc q.1 Ξ = tkmenv (tenv_ofk η Σ) ∧ P_Ξ^{N,R}⟦Ξ ⊢ T⟧ q
```

The lifting q and the holders of the interface ends and the entries of the
restricted channels are chosen once. `hok` inside P carries `tfree T`,
`pfree Σ`, the caps `fle (η o).2 (Some N)` and the disjointness of the
interface from the restricted channels (by the definition of `hifc`), so
the judgment has no further conjuncts and no guard. Relabel invariance
(`Pm_relabel`, from soup/Relabel.v's `krelabel`) makes the choice of lifting
immaterial.

### 1.7 Mode None and the DF results

`MAP cm W Ξ T q` replaces `MAP cm W Ψ T p`. At mode None every clause reads
`mproj (hifc q.1 Ξ)` and `erase q`, nothing else of Ξ or of the identifiers,
and `mnone_indep` extends to this. Then

```
Prel κ n W Σ T p  :=  ∀ q Ξ, erase q = p → mproj (hifc q.1 Ξ) = Σ → Pm κ None n W Ξ T q
```

and `Prel_iff`, `Prel_ind`, `Prel_clauses`, `Prel_0`, `Prel_mono`,
`Prel_down`, `Prel_conv`, `Prel_gfuse`, `sem_p_connect`, `sem_p_term` are
theorems with their statements, as stage 1 and 2 of p-lf-v2 did for the
menv interface. Every DF theorem is a corollary at mode None.

### 1.8 Statements

```
Theorem plf_adequacy (EM : excluded_middle) (FC : functional_choice) N T R Ξ q :
  wranked R → hifc q.1 Ξ = ∅ → P_Ξ^{N,R}⟦Ξ ⊢ T⟧ q → lock_free (erase q).

Theorem lf_sems_adequacy (EM) (FC) N η W p T :                         (* statement kept *)
  sworld_wf W → swf W → lf_sems N η W ∅ p T → lock_free p.

Theorem lf_connect_adequacy (EM) (FC) N η W1 W2 ΣC C1 C2 E1 E2 T : …     (* statement kept *)

Theorem lf_p_term_gen W N η Σ ΘB C0 t T :
  tfree T → pfree Σ →
  (∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) → chans_of Σ ## C0 →
  (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) →
  (∀ c, c ∈ C0 → ∃ S x m m', tsum_ok (Some N) m m' ∧ ΘB !! c⁺ = Some (TE S x m m) ∧ ΘB !! c⁻ = Some (TE (dual S) x‾ m' m')) →
  (∀ R, wmodels R W → wranked R → ∀ n, Em live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t) →
  lf_sems N η W Σ (C0, {[+ t +]}) T.                                    (* gains pfree Σ *)

Theorem lf_p_term (EM) W N η Σ ΘB C0 t T c : … → pfree Σ → … → lf_sems N η W Σ (C0, {[+ t +]}) T.

Theorem lf_p_connect N η W1 W2 Σ1 Σ2 ΣC C1 C2 E1 E2 T :                  (* statement kept *)
  lf_sems N η W1 (Σ1 ∪ ΣC) (C1, E1) T → lf_sems N η W2 (Σ2 ∪ senv_dual ΣC) (C2, E2) TUnit →
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) → (∀ o, o ∈ dom ΣC → o‾ ∉ dom ΣC) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  lf_sems N η (W1 ⊔ W2) (Σ1 ∪ Σ2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) T.

Theorem lf_fundamental (EM) N η W Σ p T : Σ ⊩^N,η _ W p : T → lf_sems N η W Σ p T.   (* kept *)
Theorem lf_soundness N η W p T : excluded_middle → functional_choice → ptyped (Some N) η W ∅ p T → lock_free p.   (* kept *)
```

`lf_p_term` gains `pfree Σ` because `h_ifc` holds at the start only if Σ
pairs no channel. `p_term` has the premise, so `lf_fundamental` is
unaffected. The author left this open at checkpoint 3.6, and P_Ξ needs it
for the same reason the soup's `st_free` did.

### 1.9 Adequacy, the proof

Along a weakly fair maximal run of a closed q, one Ξ per position. Each step
of P_Ξ gives `∃ W' Ξ'` at every level below, `exist_prop` (relation/ExProp.v,
EM and FC, `Pm_down`) gives one (W', Ξ') for every level, and FC builds the
sequence, as `lfsoup_step_all` and `lf_run_state` do in soup/SoupRun.v. The
witness type is `world * held`, the type `tchoice` already passes through
`exist_prop`. Then lockfree/Criterion.v, unchanged, with

- `wt k t s` := t waits on o and `Ξ_k !! o‾ = Some (s, _)`. `Huniq` because Ξ
  is a map. `Hwt_holder` is `h_thread`.
- `fu k t` := the credit of o‾ in Ξ_k, `Rm` = `<` on ℕ (`h_cap` gives
  `is_Some`). `Hfuel`: a step of s not involving t is a channel action with
  another subject, which lowers the credit by `hdec`, or a send or spawn
  that moves o‾ to another thread at a lower or equal credit (the `tRs` case
  of the criterion for a spawn, `lf_stay`), or a link of o‾ with o2, after
  which t's partner end is o2's dual at credit ≤ tickets < the old credit
  by `lgt N a m2` and `tsum_ok N m2 m(o2‾)` (`lgt_tsum_lt`), or
  administrative, which lowers `tRs` (`thread_acc`).
- `we k t` := `hpt Ξ_k o`. `Hstab`: a thread that does not step keeps the
  point of its end, a link renames the end and keeps the point (the renamed
  entry is the dual's, at the dual point of the removed end, which is the
  point of o).
- `Hrank`: s pends on o2 and holds o‾ at x‾ with x = pt o, `hready` gives
  pt(o2) ≺ x‾‾ = x, and ranks are monotone on ≺ in a ranked world
  (`wext_ranked`, `wchain_lt_wf`).
- `HLP`: well-founded induction on the rank of t's end. The holder s of o‾
  exists by `h_restr` and `h_thread`. If s's redex is administrative, s is
  enabled. If it is on o‾, the two redexes fit and t is enabled
  (`compat_enabled`). Otherwise s waits on o2 of lower rank, and the
  induction hypothesis gives an enabled thread in the chain from s.
- `Hpers` is the persistence of an enabled sync, as today.
- `no_free_divergence` from the least fixpoint over cost-0 steps
  (`soup_no_tau_divergence` with P_Ξ in place of the soup).
  `links_restricted` holds at the empty interface.

Fairness enters in `fair_persist` only.

### 1.10 P-Connect, the proof

The induction of `sem_pm_connect` (compat/ConnectP.v on the branch), one
level, both components read at every world above their base. The composite
is `(C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2)` with Ξ := Ξ1 ∪ tshift Ξ2, where the
cut pairs are now entries of restricted channels. Per clause.

- P-Held. `h_thread` from both sides. `h_restr` and `h_dual` on a cut pair
  from `cut_dual` at mode Some N (`mpair`, D5). `h_tsum` on a cut pair from
  the `tsum_ok` premise on η, kept along the run because the composite's
  pair invariant is each side's `h_cap` and the two views agree with the
  entries at a message. `h_ifc` from the premises on Σ1, Σ2, ΣC. `h_redex`
  from both sides.
- P-Ready. The interface reading is today's `conn` argument. `hready`: a
  thread of p1 waiting on cut end c at y, holding e, has pt(c) ≺ pt(e)‾ by
  p1's `hready`, and the composite's `hready` asks the same.
- Q-Tau, local step in one side. That side's `hnext` is the composite's on
  its entries, and the other side's entries are untouched.
- A sync across the cut. p1's Q-Send gives Ψout with each moved entry
  lowered, p2's Q-Recv with Ψin := Ψout and Ξ2' with p2's decrement. The
  composite's `hnext` for the sync is p1's decrement on p1's entries, p2's
  on p2's, the moved ends re-owned to the receiver at the lowered entries,
  and the two ends of the cut channel at x⁺ and x⁺‾ back at their tickets.
  No `Pm_cle`, no `mle` transport (D2, D8, D10 go), because the composite's
  entry for a moved end is the lowered entry on both sides.
- A link in p1 of its cut end c with its interface end e. For p1 it is an
  offer link, `lgt` both ways and both entries leave. For the composite it
  is a τ link with `PickLink c e`, and `kmapr (csub c e)` moves p2's entry
  of c‾ under the name e with p2's holder. `csub` on p2's threads is the
  renaming compat/ConnectLink.v already performs. A link of two cut ends
  fuses a channel of p2, `Pm_gfuse` with the same `kmapr`.
- A creation in p2 extends the world, p1's clauses are read there.

(M1), (M2), (M3) of the old design are now per step. A crossing lowers the
credit of the moved end, a relink lowers the tickets of the renamed entry
by `lgt_tsum_lt`, and the point travels with the entry.

### 1.11 P-Term, the proof

`lf_soup_term` (soup/LFCompose.v) gives a soup state from E, as today. Then
one new theorem, a soup is in P_Ξ at its own `kfull A K`.

```
Theorem pm_soup' N η W Σ T a : (∀ n, ∃ A U, soup_invk N η n W Σ T a A U) → ∀ n, Pm κ_L (Some N) n W (kfull A (s_K a)) T (s_q a).
```

This is soup/PSoup.v's `pm_soup` with the K conditions as conclusions.
P-Held is `soup_consistent` plus `h_redex`, which E gives because a thread's
redex end is in its environment (`sp_rel` with `kenv`). `hnext` at each
event is `own_next` (soup/Soup.v), and the step lemmas OSoupStep.v,
OSoupSync.v, OSoupLink.v (closed on the branch, importing only soup/) show
that `own_next` meets `hdec` (F-Count of the actor, `fspare`, `mtick`), the
message case (`fhand`), the creation case (`mo_new`), the spawn case
(`kspawn`), and the link case (`lok`, `plink`, `csub`). `hready` is
`ready_t`'s `below_rest` of each thread, read through `kenv`. The
existential of Q-Tau at a creation is E's `∃ S π W' m1 m2`.

## 2. Ordinal counters, decision

Decision. Counters and tickets stay `fuel`, finite at mode Some N. K-Tick is
written as a strict decrease (`flt a' a`), which is the ordinal-ready form,
so a later move to ordinals changes types/Costs.v and the pair bound and
nothing in P_Ξ's clauses.

Reason. Ordinals enter P_Ξ only through the ghost entries, never through
P-Term, because E's annotations S_x^{a,m} are finite. Under one global bound
N they are vacuous, because `h_tsum` forces every ticket of a restricted
channel below N and `h_cap` every interface ticket below N, and N is E's
finite bound. Making N an ordinal does not help, and here is the
counterexample. Take the typed thread t1 over the cut end c with E at bound
N_E = 4 and a semantic component t2 over c‾ whose budget needs ω. P-Connect
reads both at one N. At N = N_E the ω budget is excluded by `h_tsum`. At
N ≥ ω the typed side's `lok` from E-Link, `a + m > N_E`, does not give
`a + m > N`, so `sem_pm_term` at N fails for t1 (E's F-Link at `lgt (Some
4)` says nothing at `lgt ω`). No rescaling of t1's entries repairs this,
because `tsum_ok` has to hold at the same N. So a component with an
unbounded budget composes with typed code only if the bound is per channel
and not global.

What a per-channel bound would need. Each entry carries the tickets of its
dual end as a third component, S_x^{a,m,m̄}, with `m̄ ≥ m(o‾)` as the pair
invariant and `m̄(o2) < a1 ∧ m̄(o1) < a2` as the link condition. P-Term sets
`m̄ := ncap N m` (types/Costs.v), and E's F-Link `a + m2 > N` is exactly
`ncap N m2 < a`. Then counters may be any ordinal, the delayed server with n
from outside enters as a component with c‾ at (ω, ω), and the environment's
end that may later be linked with it needs a counter above ω. The costs are
three. The end type of P's entries gains a component that the paper's
S_x^{a,m} does not have. The fuel of `mentry` is shared with V at mode Some
N, which reads Ψout's counters against the finite annotations of the
payload type (`fle a fm.1`, `fm.2 = mt` in `Vm_sess_iff`), so either `fuel`
becomes `ord` throughout types/, static/ and relation/, a type-system-wide
change, or every V read goes through a conversion layer, a guard inside the
definition. And ordinals above ω are needed on the environment's side, so
the domain is not "below a bound" but all of `ord`.

What ordinals would not break. `hdec` as a strict decrease (`olt`,
`olt_wf`). `hrank` and the ranked world, untouched. P-Connect, no arithmetic
beyond the link. Criterion.v, generic in `M` and `Rm` with `well_founded Rm`
and a decidable `Rm`, which EM supplies in adequacy. The choice of a smaller
ordinal at a limit is one more existential of `hnext`, covered by
`exist_prop` as creations are.

Given the gain (semantic components only, none typed) against the cost (a
third component in every entry, the fuel type of V), the answer is no for
now, and the clauses are written so that yes later costs nothing in P_Ξ.

## 3. Simplifications taken

| gone | replaced by |
|---|---|
| F2, F2', `qstart`, `quiet`, `f2`, `pf2`, `or_X` | an extruded end leaves at its own entry lowered (F1, inside `hnext`) |
| `mixfit`, Q-Link-Mixed, `mlinked`, `mtau_env`, `mheld` | one Q-Link, `kmapr (csub o1 o2)` |
| `mhop`, `mext`, Ψe, `send_split`'s Σe at mode Some N | the moved entries are Ξ's, lowered; the duals stay |
| `mrecv_env` | both ends stay in Ξ, the interface is `hifc` |
| `ctau`, policies, `ptotal`, `pvalid`, `pcausal`, creation worlds in runs | Q-Tau's `∃ W' Ξ'` |
| `starve`, `tstarve`, `neglect`, (L1), (L2), the link disjunct | `hready` per thread, Criterion.v |
| `Pm_cle`, `mle`, `Pm_crel`, `Pm_ind_fuse_wf` | exact entries on both sides of a message |
| `tfree`, `pfree`, disjointness, caps, EM/FC guard in `lf_sems` | `hok` inside P, EM and FC on adequacy only |
| open runs, projection, side runs, `cutinv`, `jinv`, `comp`, `cDesc`, `cF2` | `sem_pm_connect` on Ξ1 ∪ Ξ2 |

Kept with a reason. The idle exemption in `hdec` and `hready`, because E's
`fspare` has it and P-Term needs it (D1). The link exemption in `hready`,
because `ready_t` has it and E-Link has no point premise (D18 is the same
fact). `tsum_ok N` and `lgt N`, because they are E-Link's conditions and
the paper has them. `recv_back` into the restricted set at a receive (D13),
because the LTS does not restrict and P must. The cap `fle m N` on arrivals
(D16), because `h_cap` is an invariant and a receive is where new entries
enter.

## 4. Paper form

The figure fig:proc-obl keeps P-Zero and P. The shaded additions, in the
notation of the paper (end types S_x^{a,m}, interface Σ, the lock-free
instance at bound N). Proposed names, P-Held for the consistency of the held
ends, and "the held ends after an event" for the update, written
Ξ ⟶_{ev} Ξ'. Q-Link is one rule. No other new rule name.

```
Processes                                    q ∈ P^{R}_{n}⟦Ξ ⊢ T⟧            (Ξ the held ends, Σ = Ξ|interface)

P   n > 0
    ∀ R' ⊒ R.  irred q  ⇒  q = (∅, {v, (), …, ()}) ∧ v ∈ V^{R'}_n⟦Ξ ⊢ T⟧
    ∀ R' ⊒ R.  ¬irred q ⇒  ready_{R'}(Σ, q)  ∧  \lf{∀ thread s offering o, every other non-idle end e held by s: pt(o) ≺_{R'} pt(e)‾}
    \lf{held_N(Ξ, q)}                                                                     (P-Held)
    ∀ R' ⊒ R, ev, q'.  q —ev→ q'  ⇒  Pobl^{R'}_{ev}(q')
    ────────────────────────────────────────────────
    q ∈ P^{R}_{n}⟦Ξ ⊢ T⟧

held_N(Ξ, q)  ⟺   the thread named by every entry is a thread of q
                 ∧ both ends of every restricted channel are held, at dual points, S‾ ⊑ S'
                 ∧ no channel has both ends in the interface
                 ∧ every entry S_x^{a,m} has a ≤ m ≤ N, and m + m' ≤ N for the two ends of a restricted channel
                 ∧ the end a thread offers is held by it

Q-Tau       \lf{Ξ ⟶_{τ} Ξ'}    ∃ R' ⊒ R.  q' at_{R'} Ξ'
Q-Send      Ξ(o) = (i, (!^{ξ}(U).S)_x^{a,m})     \lf{Ξ ⟶_{i sends v on o} Ξ'}
            v ∈ V^{R}_{n}⟦Ξ_v ⊢ U^{ξ↦x}⟧  where \lf{Ξ_v = the moved ends of Ξ, each a' < a}
            q' at (Ξ' ∖ fends v)[o ↦ (i, S_{x⁺}^{m,m})]
Q-Recv      Ξ(o) = (i, (?^{ξ}(U).S)_x^{a,m})     ∀ j < n, Θ₂, \lf{Ξ'}.  matches(Σ', Θ₂) \lf{∧ pairs_N(Θ₂, Ξ) ∧ Ξ ⟶_{i receives Θ₂ on o} Ξ'}
            ∧ v ∈ V^{R}_{j}⟦Θ₂ ⊢ U^{ξ↦x}⟧  ⇒  (C' ∪ closed(Σ', Θ₂), E') ∈ P^{R}_{j}⟦Ξ' ⊢ T⟧
Q-Link      Ξ(o₁) = (i, S_x^{a₁,m₁})   Ξ(o₂) = (i, S'_{x‾}^{a₂,m₂})   S ⊑ S'‾   \lf{a₁ + m₂ > N}   \lf{a₂ + m₁ > N}
            q' at (Ξ ∖ {o₁, o₂})[o₁‾ renamed to o₂]
Q-Close, Q-Select, Q-Branch   as today, with \lf{Ξ ⟶_{ev} Ξ'}

The held ends after an event, Ξ ⟶_{ev} Ξ'   (shaded, the lock-free instance)
  a channel action of thread i on o lowers the credit of every other non-idle end held by i, a' < a,
    and sets o back to its tickets at its next protocol and point, S_{x⁺}^{m,m};
  a sent or spawned end moves to the receiver or the child, a sent end with a' < a;
  a creation adds both ends to the creator, S_π^{m₁,m₁} and S‾_{π‾}^{m₂,m₂} with m₁ + m₂ ≤ N;
  a link removes its two ends and renames the dual of the removed channel, o₁‾ becomes o₂;
  nothing else changes.
```

The DF reading erases the shading and the holders. The caption says what
the earlier one said about views, now about held ends. An entry S_x^{a,m}
of Ξ records the credit a and the tickets m of a held end, a channel action
on another end lowers a, a is at most m, and a link of two ends whose
credits exceed what the bound N leaves their duals gives each dual a partner
with fewer tickets. Adequacy is stated as a theorem with the measure named
in words, the credit of the dual end and the point of the end.

## 5. Implementation plan

Start at the branch tip 2eda0c40 (it is da523b71 plus stage 3 under soup/
and lockfree/ only). New branch `p-xi`.

### Stage 0, retire and keep

Remove from the build. lockfree/OpenRun.v, OpenPolicy.v, RunsOf.v, CStep.v,
CRen.v, CBack.v, CSplit.v, CCut.v, CMsg.v, CMsg2.v, CJinv.v, CComp.v,
CPm.v, CKc.v, CRun.v, CSide.v, CBounce.v. soup/OpenInv.v, OpenRuns.v,
OpenOffer.v, OpenInit.v, OpenTau.v, OpenSend.v, OpenTerm.v, OpenRunFacts.v,
OLocal.v, OCriterion.v, OTermL1.v, OTermL2.v, SoupOffer.v, SoupOfferMsg.v,
LFOpenAdequacy.v, PLFConnect.v, PLFConnectR.v. About 17k lines. Keep the
corresponding counterexample programs as comments in the log, not as files.

Keep and reuse. relation/Relation.v, MPClosure.v, MTeq.v and all of
compat/ at the stage-2 state (the menv interface, `Pm`, `sem_pm_connect`,
`sem_pm_term`, `Pm_gfuse`). soup/ of main (State.v, Soup.v, SoupStep.v,
SoupSync.v, SoupLink.v, SoupTau.v, SoupRun.v, SoupCompose.v, LFCompose.v,
LFAdequacy.v, LFTyped.v, Relabel.v, OwnFacts.v, Idle.v) as the P-Term
engine and as the source of the adequacy and composition proofs.
soup/OSoupStep.v, OSoupSync.v, OSoupLink.v (the soup across τ steps, mixed
links and offers at an interface, importing only soup/) and soup/PSoup.v
(`kfull`, `ownd`, `pm_soup`) for the theorem of 1.11. lockfree/Criterion.v,
TauThread.v, ThreadProgress.v, Fair.v, FairRun.v unchanged. CCut.v's
`cutinv` is the shape of P-Held across the cut (disjoint images, paired
ends with dual points, caps), to be read for the P-Connect cases and then
dropped.

Checkpoint 0. Full build green at the stage-2 state plus OSoup*.v and
PSoup.v. `lf_sems` is still the soup judgment.

### Stage 1, the relation

relation/Relation.v. `held`, `hview`, `hifc`, `holds`, `hpt`, `hok`, `hdec`,
`hnext` (one inductive or one match on the event), `hready`. `MAP cm W Ξ T
q` on configurations. `mq_tau`, `mq_send`, `mq_recv`, `mq_close`,
`mq_select`, `mq_branch`, `mq_link` rewritten as in 1.5, the old `mixfit`,
`mlinked`, `mtau_env`, `mheld`, `ctau`, `mhop`, `mext`, `mrecv_env`
deleted, `mpair`, `mrecv_ok`, `mwf` kept. `MPclauses` gains P-Held and the
`hready` conjunct of P-Ready. Section none, `mnone_indep` on `MAP` over
`mproj ∘ hifc`, `Prel` as in 1.7 with `Prel_iff`, `Prel_ind`,
`Prel_clauses`, `Prel_0` as theorems. relation/MPClosure.v, `Pm_mono`,
`Pm_down`, `Pm_relabel` (from `krelabel`), `mat_cost_P_down`; `Pm_cle`,
`mle` and its algebra deleted. About 1.2k to 1.8k lines.

Checkpoint 1. DF build green through relation/, the `Prel_*` theorems with
their statements, CheckAll's DF part unchanged. Risk low, stage 1 of
p-lf-v2 did the same move for the menv interface.

### Stage 2, compat/ on Ξ

The generic files take Ξ and q in place of Ψ and p. Where a lemma read the
interface it reads `hifc q.1 Ξ`, and the mode-None corollaries are
unchanged in statement. Order. compat/Conv.v (`Pm_crel` deleted, conversion
on `mproj ∘ hifc` only). compat/Connect.v (the environment algebra on
`hifc`, `Pshape`). compat/Fusion.v (`Pm_gfuse` with `kmapr` on Ξ, `mfz`
over held). compat/ConnectCtx.v (`mconn`, `mcut` with Ξ1 ∪ tshift Ξ2, the
cut pairs as restricted entries, `cctx`). compat/ConnectSteps.v,
ConnectMsgM.v (the counter half of a cross message becomes "the receiver
takes the sender's lowered entries"), ConnectCross.v, ConnectLink.v (the
`PickLink` renaming is `kmapr (csub …)` on both the threads and Ξ),
ConnectTau.v, ConnectExt.v, ConnectExtMsg.v, ConnectP.v (`sem_pm_connect`
with P-Held and `hready` of the composite, one case per clause as in 1.10).
compat/RenameInd.v. compat/PTerm.v is not needed for P-Term any more (1.11
goes through the soup) but keeps `sem_p_term` at mode None as a corollary of
the stage-2 `sem_pm_term` read at None, so either keep `sem_pm_term` on Ξ
or prove `sem_p_term` from the soup at mode None. Keep it, the edit is
mechanical.

Checkpoint 2a after Connect.v and Fusion.v, 2b after ConnectP.v
(`sem_pm_connect` on Ξ at mode Some N, `sem_p_connect` as its None
corollary with its statement), 2c after PTerm.v. Stop rule as before, an
edit ratio above 1.5 lines per file line or a proof needing an idea beyond
threading `hnext` and `hok` is a report. The place to expect trouble is
ConnectMsgM.v and ConnectCross.v, where the views were threaded as frozen
values and now the moved entries lower at the sync. About 3k to 5k lines
edited, 1k to 1.5k new (the composite's P-Held and `hready` cases, read off
CCut.v's `cutinv` lemmas).

### Stage 3, judgment, P-Term, adequacy

soup/PSoup.v, `pm_soup'` of 1.11 from `pm_soup`, with OSoupStep.v,
OSoupSync.v, OSoupLink.v supplying `hnext` from `own_next` and `hready`
from `sp_rel`. soup/LFCompose.v, `lf_sems` as in 1.6, `lf_p_term_gen` and
`lf_p_term` through `lf_soup_term` and `pm_soup'` (with `pfree Σ`),
`lf_p_connect` through `sem_pm_connect` with the Ξ union (statement kept),
`lf_sems_adequacy` and `lf_connect_adequacy` (statements kept) through
`plf_adequacy`. soup/LFAdequacy.v becomes lockfree/PAdequacy.v,
`plf_adequacy` as in 1.9, the run state by `exist_prop` from SoupRun.v's
`lfsoup_step_all` over `world * held`, the instantiation of Criterion.v
with `wt`, `fu`, `we` from Ξ. LFTyped.v unchanged but for `pfree` in the
P-Term case, which `ptyped_pfree` gives. Soup.v's `lf_sem`, `lf_semk`,
`Soup`, `SoupK` stay as the P-Term engine and leave the judgment. About 1k
to 1.5k lines new, 0.5k edited.

Checkpoint 3. Every `*_lock_free` theorem, `lf_soundness`,
`lf_soundness_run`, `lf_soundness_padovani`, `lf_soundness_source`,
`lf_sems_adequacy`, `lf_connect_adequacy`, `lf_fundamental`,
`lf_p_connect` green with their statements, `lf_p_term` with `pfree Σ`.
CheckAll closed under the global context, `Print Assumptions` shows EM and
FC on the adequacy-derived theorems only, as today. No Admitted, Axiom or
Parameter.

### Stage 4, examples, paper, map

examples/LFSemSpin.v and LFClientServerSplit.v through `lf_p_term_gen`.
FlagPair closed as a new semantic example in P_Ξ (the first program lock
free in the relation and outside E, `fp_closed_lock_free` by
`plf_adequacy`), with the fixed flag. paper/figures/proc-obl.tex and
proc-conds.tex as in section 4, paper/4-relation.tex §4.3 (def:lf-rel,
def:lf-judgment, the theorem of adequacy with the measure in words), the
map blocks p-rel, p-obls, sj-all, th-compose, th-adeq, docs/explorer by
gen/, the log. About 0.5k Rocq plus TeX and JSON.

Total 7k to 11k lines, two of them edits of stage 2. The branch's remaining
work was 3k to 4k with the descent risk. P_Ξ is one more stage 2 and no
run-level infrastructure.

## 6. The counterexamples through the final definitions

| | what happened | in P_Ξ |
|---|---|---|
| D1 idle end at credit 0 handed over | strict hop failed for idle ends | `hdec` and the moved-end clause exempt idle ends, as `fspare` |
| D2 composite keeps its interface above the receiver's view | `Pm_cle` | the composite's entry is the lowered one; no upward closure |
| D3 mixed link adopts the protocol of c‾ | `mixfit` with ⊑ | `kmapr (csub c o)` carries c‾'s entry, protocol included |
| D4 credit ≤ tickets | `mwf` | `h_cap` |
| D5 dual protocols up to ⊑ on cut pairs | `mpair` | `h_dual`, `mrecv_ok` at arrivals, `cut_dual` at the cut |
| D6 offer link asks annotated duality | `plink` in `mq_link` | Q-Link asks `ssub S1 (dual S2)` |
| D7 a solo link names a held end | `mheld` | `h_redex`, both linked ends held by the actor |
| D8 transport along views | `Pm_crel` | gone, exact entries |
| D9 both ends of a channel in one message | union lookups | both entries move to the receiver; the channel is not restricted in either side afterwards or both ends are held by the receiver and `recv_back` restricts it |
| D10 induction variant with `mwf` transport | `Pm_ind_fuse_wf` | gone |
| D11 the (0,0) view at a mixed link, later `lok` | policy chooses the interface | the entry is c‾'s, `lok` later holds by `h_tsum` and `h_cap` |
| D12 V at every level at a cross-cut sync | `∀ j` in `ooffer` | Q-Send at n − c_give meets Q-Recv's `∀ j`, one level |
| D13 both ends received, child closes | `ooffer` takes K | `recv_back` into q'.1, both entries stay in Ξ |
| D14 `tfree`, `pfree`, disjointness in the judgment | conjuncts | `h_tfree`, `h_ifc`, `hifc` by definition |
| D15 the bounce of ō, `starve` infinitely often | `tstarve`, then F2 | the extruded end leaves at its own entry lowered, each crossing lowers `fu` |
| D16 received tickets ≤ N | receive clause | Q-Recv asks it, `h_cap` keeps it |
| D17 the relink chain renames t's end | `tstarve` per thread | each relink lowers t's measure (`lgt_tsum_lt`), `Hfuel`'s link case |
| D18 a link redex on two interface ends | (L2)'s link disjunct | `hready` exempts a link redex, as `ready_t`; in a closed composite the link fires by `admin_fires` |
| D19 interface tickets capped | judgment premise | `h_cap` at the start from `lf_p_term`'s premise, kept |
| D20 the environment grows the world between events | `wext` at every position | Kripke premises at every W1 ⊒ W, `wext_ranked` |
| D21 the bounce | F2 | F1 inside `hnext` |
| D22 the late restriction, F2' with `or_X` | run records payload environments | gone, the entry of a received end is in Ξ from its arrival |
| Issue S strays break the projection | stray-aware projection | no projection; a stray is in no label, never in Ξ, and a stray in a payload fails V |
| rx-delegate, nocap | (S) at the cut | Q-Send's lowered entries meet Q-Recv's arrivals, the same arithmetic |
| rx-postpone | (L2) | the loop's actions on a lower b's credit; at 0 `hdec` admits no further action on a; rejected by Q-Tau or Q-Recv |
| rx-relink `refresh` | Q-Link-Mixed | each round Q-Link renames w to c‾'s entry with tickets ≤ N − m_c < a_w ≤ m_w; after at most N rounds no entry meets `lgt` |
| rx-chain | P-Term | `hready` asks a descending chain of points in a ranked world, impossible |
| infinite spawn chain | least fixpoint | the same, cost-0 steps |
| `close e'` over {e'} | fix (c) | `hready` vacuous, accepted |
| fresh-point payload (stage-1 gap 4) | trace world | Q-Tau's `∃ W'` at a creation, V read at W' |
| FlagPair closed, fixed flag | (L1) at ∅ | only one branch is reachable; `hready` asks x ≺ ȳ on it, tickets 2 at N = 4; accepted |
| FlagPair as {A, B} over the flag ends | (L1) under an adversary | Q-Recv's `∀ Ψin` reaches the state with inl at A and inr at B, where P-Ready asks a terminated process of a stable one; rejected |
| A alone over {a, b, f} | `fp_case_E` | `hready` asks x ≺ ȳ and y ≺ x̄, one ranked R holds both; accepted |
| fork-join one round, `fct`, `fib` | (L1) at ∅ | per reachable state, creation entries chosen along the run; accepted |
| `fjr` endless | (L1) | its waits outlast every credit; rejected by `hdec` |
| Milner's scheduler, controller #20 | P-Term | P-Term; the controller's idle c is exempt |
| copycat ring | no R | `hready` cycle; rejected |
| forwarder `fw`, Q15 dead thunk | V exactness | unchanged, V |
| GuardCex, spin, force-divergent holder of a non-idle end | (L1), (L2) | a force lowers every end of the actor (`mo_force`'s `mtick`); rejected by Q-Tau |
| LFSemSpin, LFClientServerSplit | `lf_p_term_gen` | `lf_p_term_gen` with the hand-made E |
| offer link on two interface ends never taken | both ends starved | a pending thread waiting on the environment; nothing to show at an open interface |

## 7. Constraints

No syntactic clause. Ξ is ghost, every condition on it is stated through
step labels (`istep`, `waits`, `fends` of a sent or spawned value as
today). No clause reads the free ends of a thread. No semantic premise in a
typing rule, P-Term reads `lf_thread`. Generality, everything `lf_sems`
accepted enters by P-Term and P-Connect, and closed FlagPair, `fct`, `fib`,
LFSemSpin enter as in section 6. EM and FC in `plf_adequacy` and the
theorems derived from it, nowhere else. No Admitted, Axiom or Parameter at
the end.
