# Talk faithfulness audit, 2026-12-17

Read-only audit of talk/main.tex (branch new-two, head efe7a698) against
theories/. Every frame in both readings was compared rule by rule. The DF
typing frames were read against the constructors of `typed` at mode None
and the `d_*` lemmas (static/Conservativity.v). The LF typing frames were
read against `typed` at mode `Some tt`. The DF relation was read against
`MVbody`/`MEbody` at cm = None and `Pbody`/`q_*`. The LF relation was read
against `MVbody`/`MEbody`/`MPbody` and `mq_*` at `Some (Some tt)`.

Conventions assumed throughout, consistent with the Rocq: an arrow's
upper point `UNone` is the slides' h = ⊥ (body future "everything"), `UTop`
is h = ⊤. A lower point `LNone` is l = ⊤ (no heads, `unlimited`), `LBot` is
l = ⊥ (the `hbot` flag). Under that reading ap, E-App, E-Abs, Lower-Imp
(l ≠ ⊤) and unl agree with the Rocq.

## Findings

1. **E-Gen-Sess, premise has a different form.** wrong.
   talk 397 (Typing: quantifiers) and 1396 (Lock freedom: quantifiers),
   against static/Typing.v:219 `e_gens`.
   - Slide: one premise `Γ; Δ ⊢^F v : T` with ᾱ abstract.
   - Rocq: `∀ ss, length ss = k → sinsts μ ss → typed … (sinst_ty (slist ss) T)`,
     a derivation at every contractive instance.
   - The slide form is admissible only through `typed_sinst`
     (static/Sinst.v:535), under contractive contexts and with the
     substitution also acting on Θ, Δ. No lemma states the slide's rule.

2. **E-Open, freshness of ῑ missing.** missing.
   talk 527 (Typing: existentials and conjunctions) and 1539 (LF copy),
   against static/Typing.v:196 `e_open`.
   - Rocq types the body under `pshift m` of Θ, Δ, F and the result
     `pinst_ty (pshift m) U`. The ιs are fresh for the context and the
     future, and U cannot mention them (escape condition).
   - The slide states no side condition, while E-Gen-Pt on the same deck
     does state `ῑ # Γ, Δ, F`. The missing part with logical content is
     ῑ ∉ B.

3. **LF Q-Recv, decrement and arrival conditions differ.** wrong / missing.
   talk 2024–2029 (Lock freedom: messages across the interface), against
   relation/Relation.v:1870 `mq_recv` and :1789 `hrecv`.
   - (a) Rocq `hrecv` fixes `Ξ1 = hlmax i {[o]} Ξ`, so each other non-idle
     end of the receiver loses exactly one unit. The slide only asks
     `(Σ'; Ψ') ≤ (Σ ∖ o; Ψ) hdec_i`, which allows any strict decrement,
     with Σ' picked before the ∀.
   - (b) Rocq's ∀ over arrivals Ψin has hypotheses `mwf Ψin` (counter ≤
     tickets), finite tickets on every arrival, and `mrecv_ok`: an arriving
     end whose dual the receiver holds is paired with it by `tpair` plus
     `ssub (dual S) S'`, or both ends are idle. The slide keeps only the DF
     `recv(Σ0, Θ2, K)`.

4. **LF Q-Send premise and LF Q-Tau update are not defined on any slide.** missing.
   - talk 2018 (`\sendenv`), against `mq_send` (Relation.v:1852):
     `hsend_out`, `hsnd`, the ssub, tpair and mpairi clauses.
   - talk 1963 (`\hnext{\tau}`), against `hnext` = `hstep` followed by
     `hghost` (Relation.v:1711, 1757).
   - The source TODO at talk 1937–1938 already records this.

5. **tfree defined too narrowly.** missing.
   talk 436 (Typing: processes) and 1437 (Lock freedom: process typing),
   against types/Types.v:798 `tfree`.
   - Slide: `T0 ::= ∗ | □(…) | T0 ⊗ T0 | T0 ⊕ T0`.
   - Rocq adds `∀ιs. T0`, `∀αs. T0` and `(C ⇒_⊤ T)^a` (`tfree_allp`,
     `tfree_alls`, `tfree_imp` at `LNone`).
   - This matters for P-Term and for Lower-Free (talk 1623).

6. **Box upper point listed with ⊤.** cosmetic.
   talk 90–95 (Language: types), against types/Types.v:39.
   - `TBox (ub : option point)`: a point or none (none = ⊥). A box has no ⊤.
   - The slide's `l, h ∈ Point ∪ {⊥, ⊤}` covers □^h too.

7. **Ascription shown as a term former.** cosmetic / stale name.
   talk 44 (Language: syntax), 545–548 and 1556–1559 (E-Asc).
   - Rocq has no constructor. `EAsc e T := e` is a definition and E-Asc is
     the lemma `e_asc` (static/Conservativity.v:193–201), an instance of
     E-Sub.
   - E-Weak and E-Contract are lemmas too (`e_weak`, `e_contract`,
     static/Weakening.v:565, 574). The slides present them as rules, which
     is acceptable, but no constructor sits behind them.

8. **Stale source comment on the live filter.** cosmetic, comment only.
   talk 687–688.
   - The comment says "the Rocq filters them, below_rest". It no longer
     does: `below_end` and `below_rest` (relation/Readiness.v:108–114,
     163–165) count ends at Skip ("An end at Skip counts").
   - The slide formulas `x ≺_W dual(Θ∖o) ∪ F` match the Rocq exactly.

9. **¬rankable for the growing chain is not a Rocq lemma.** cosmetic.
   talk 1148 (Lock freedom: ranks against a growing chain).
   - `acyc ∧ conserv` is proved (`rc_acyc`, examples/RxChain.v:114).
   - ¬rankable(H) is stated nowhere. The Rocq proves non-typability
     semantically (`rx_chain_rejected`, examples/Descent.v:1729). That
     proof takes EM and a ranked model of Γ as hypotheses and uses
     `gen_new_ext`.

10. **DF semantic judgment quantifies differently.** cosmetic.
    talk 917, against static/FundamentalProc.v:103 `sem_ptyped_sw`.
    - Rocq: `∀ R, wmodels R W → wstrict R → ∀ n, Prel …`, which ranges over
      relation worlds that model W and carry no rank.
    - Slide: `∀ W' ⊒ W. consistent W'`. Every relation world is
      irreflexive, so the slide's form drops the `wstrict` tag rather than
      a real condition.

11. **Implicit side conditions in the LF obligations.** cosmetic.
    talk 1783–1795 and 1810–1863 (LF O-Force, O-Send, O-Recv, O-Close,
    O-Select, O-Branch).
    - Rocq `mo_force` asks `fspare` on all of dom Ψ and `1 ≤ d`. `mact`
      asks `fspare` on dom ∖ {o}, `1 ≤ d` and o not idle.
    - The slides carry these only through the partiality of `Θ − 1`
      (Lower-Fuel, 1623) and the note `1 ≤ ε` on talk 1765. No premise
      states them.

12. **Dropped premises already acknowledged in source comments.** cosmetic, listed for completeness.
    - `q_tau`'s freshness premise `p'.1 ## chans_of Σ` (talk 832ff, 1958ff).
    - The chans and thread-name disjointness of P-Connect and the semantic
      P-Connect.
    - `pfree`.
    - `tcontr` and `scontr` everywhere.

## Frames checked and found faithful

- 25–27 title (no content)
- 35–48 Language: syntax (except finding 7)
- 52–76 Language: semantics (labels and P-Act-New/Spawn/Choice vs lang/Process.v istep, Semantics.v head_step)
- 85–99 Language: types (except finding 6)
- 105–117 Example: Milner (figures only)
- 122–134 Example: request and reply (figures only)
- 141–171 Example: connecting client and server (P-Connect instance, wok_overlap on {ρ}, not stated in Rocq as the comment says)
- 176–204 Example: a link server (types vs LFLinkServer.v ubox, ls_P, ls_Sacc)
- 215–248 Typing: judgment (fl, sw_lt, sacyc)
- 257–286 Typing: send, receive, close (e_send/below_ty, e_recv, e_close/close_ok None, ap = heads/hbot)
- 297–316 Typing: new (e_new/acyc_new = tree_acyclic ∧ cons_open, cons_open_iff; e_new_at)
- 322–340 Typing: pair, application
- 349–368 Typing: recursion (e_box, e_rec, e_force; abs_fut/rest_of)
- 374–408 Typing: quantifiers (except finding 1)
- 415–442 Typing: processes (except finding 5)
- 450–464 Typing: values and variables
- 466–490 Typing: let, injection, case, spawn
- 492–510 Typing: choice and link (sel_pt, bra_pt)
- 515–537 Typing: existentials and conjunctions (except finding 2; ex_open cases exact)
- 539–558 Typing: subsumption and structure (except finding 7)
- 560–591 Typing: subtyping (all 11 tsub constructors present and matching)
- 600–628 Semantic typing: values
- 633–652 Semantic typing: closures (MVarr, TBox clause)
- 658–677 Semantic typing: quantifiers
- 689–704 Semantic typing: expressions (MEbody; comment finding 8)
- 712–733 Semantic typing: internal steps (κ_DF all costs 1)
- 737–755 Semantic typing: send and receive
- 758–781 Semantic typing: close, link and choice
- 788–825 Semantic typing: processes (Pbody, ready_p, offered_p, Ptop)
- 832–854 Semantic typing: process steps (ev_cost κ_DF: solo 1, sync 2)
- 857–870 Semantic typing: process choice
- 874–905 Semantic typing: messages across the interface (q_send/ifc_send, q_recv/ifc_recv/recv_env exact)
- 913–930 Semantic typing: theorems (sem_p_connect_sw, fundamental_proc, adequacy_sw, soundness; finding 10)
- 944–980 Lock freedom: the property (Fair.v lock_free, maximal, wfair, lf_run, pend, tenabled, stuck)
- 999–1028 Lock freedom: fuel against postponement (κ_L costs, refill, Sub-Sess)
- 1042–1068 Lock freedom: payload fuel against delegation
- 1084–1108 Lock freedom: bounds against link refresh (tpair, tlink, tfin)
- 1126–1151 Lock freedom: ranks against a growing chain (except finding 9)
- 1165–1189 Lock freedom: types (cabove, ccall, κ_L)
- 1198–1214 Lock freedom: the link server (numbers match LFLinkServer.v)
- 1222–1256 Lock freedom: judgment (wok Some = swf, equivalent)
- 1263–1290 Lock freedom: send, receive, close
- 1302–1322 Lock freedom: new (new_ok Some, tpair, tfin, ends at fuel = tickets)
- 1329–1345 Lock freedom: pair, application (lage/thage c1, tage c2, fle c2 a1)
- 1352–1369 Lock freedom: recursion
- 1374–1407 Lock freedom: quantifiers (except finding 1; e_genc ages by a)
- 1417–1444 Lock freedom: process typing (except finding 5; capped = tfin, fits = tpair)
- 1451–1465 Lock freedom: values and variables
- 1473–1497 Lock freedom: let, injection, case, spawn
- 1504–1522 Lock freedom: choice and link
- 1527–1544 Lock freedom: existentials and conjunctions (except finding 2)
- 1550–1569 Lock freedom: subsumption and structure
- 1577–1608 Lock freedom: subtyping
- 1619–1650 Lock freedom: lowering (all 11 tage constructors, lage, thage)
- 1658–1685 Lock freedom: values (TSess at Some)
- 1697–1718 Lock freedom: closures (MVarr: cabove, ccall, c_beta = 0)
- 1723–1741 Lock freedom: quantifiers in the relation
- 1749–1768 Lock freedom: expressions
- 1779–1799 Lock freedom: internal steps (mo_spawn at (∗ ⊸^⊤_⊥[∞] ∗)^0, tnew)
- 1808–1825 Lock freedom: send and receive
- 1835–1849 Lock freedom: close and link (plink, lok)
- 1852–1864 Lock freedom: choice
- 1875–1910 Lock freedom: process relation (MPbody, hready)
- 1924–1943 Lock freedom: obligations (all hok clauses, hdec/hlow, hforget)
- 1958–1982 Lock freedom: process steps (except finding 4; ev_cost κ_L, hlinkok)
- 1986–1998 Lock freedom: process choice
- 2011–2030 Lock freedom: messages across the interface (except findings 3, 4)
- 2040–2057 Lock freedom: theorems (lf_sems/tkmenv, lf_p_connect, lf_fundamental, lf_sems_adequacy, lf_soundness)
