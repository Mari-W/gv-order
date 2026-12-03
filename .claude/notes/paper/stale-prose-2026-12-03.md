# Stale paper prose, 2026-12-03

Checked against main f1368425 (co-tickets, thread names, P_Ξ clean-up)
on branch final-cleanup. The author writes the prose, so nothing below
was edited. Each entry gives file:line, the stale claim and the current
Rocq. Lines are those of final-cleanup.

## Paragraphs and `% PAR:` lines

1. 2-language.tex:29. "Typing and the relations ... read only the
   restricted channels and the terms of a process, not the names of its
   threads." Only typing and the deadlock-free relation ignore names. The
   lock-free relation and `lf_semx`/`lf_sems` (soup/LFCompose.v:204-208)
   take a named configuration q. `lf_fundamental` (soup/LFTyped.v:52)
   holds at every naming, Σ ⊩ erase q : T → lf_sems … q T.
2. 3-typing.tex:22 (conv:lf). "the lock-free instance at a finite bound
   N". The typing has no N. It carries a mode (`mode := option unit`,
   None deadlock-free, Some tt lock-free). Each end type carries its own
   bound u in S_x^{a,m,u}. The list of shaded annotations names a and m
   and leaves out u.
3. 3-typing.tex:163. "the two tickets summing to at most N". P-Term asks
   `tpair m m'` (m + m' ≤ u and ≤ u') and `tfin μ` (finite tickets in the
   lock-free mode), static/Typing.v:312-313.
4. 4-relation.tex:29. "P reads V of the deadlock-free instance". Only the
   deadlock-free P (`MAR`) does. The lock-free P reads V at its own mode
   (relation/Relation.v, comment of `mk_marg`).
5. 4-relation.tex:81. "Restricted channels have no points". True of the
   interface readiness only. In the lock-free relation restricted entries
   t:x^{a,m,u} keep their point (`hk_dual`), and `hready` reads it through
   `hpt`. Low priority.
6. 4-relation.tex:106-107. The names opened(Σ, Σe, Θe), matches(Σ', Θ2),
   closed(Σ', Θ2). fig:proc-conds defines send(Σ, Σe, Θe) and
   recv(Σ, Θ2, K). The Rocq names are `ifc_send`, `ifc_matches`, `ifc_closed` (gives
   K), `ifc_recv` (relation/Relation.v:208-229).
7. 4-relation.tex:196 (prop:flag-rejected). "For all N and W".
   `sbv_rejected N η W` quantifies over every mode N, every interface
   annotation η and every W, no bound.
8. 4-relation.tex:254 (PAR). "a wait meets at most N links". Each link
   hands the waiter a partner with a lower counter, so a wait meets at
   most f(ō) links (fig:lf-failures now says this).
9. 4-relation.tex:263-264 (PAR and the example title "Cycle at N = 4") and
   4-relation.tex:370 (PAR "lock free at N = 4"). No global N. Each end of
   the cycle has tickets 2 and bound 4 (examples/LFCycle.v), typed in the
   lock-free mode. fig:lf-example now says "with tickets 2 and bound 4".
10. 4-relation.tex:273 (PAR). "link tickets, a1 + m2 > N". Now
    `tlink a1 t2`, a1 + m2 > u2 per end (types/Costs.v:166).
11. 4-relation.tex:274 (PAR). "creation splits the tickets,
    m1 + m2 <= N". Now `tnew μ t1 t2`, so m1 + m2 ≤ min(u1, u2), finite
    tickets in the lock-free mode.
12. 4-relation.tex:276 (PAR). "process typing at N". Process typing in
    the lock-free mode. P-Connect asks `tpair` at the cut and no common
    bound, so independently typed components compose
    (examples/NMonoPos.v).
13. 4-relation.tex:281 (thm:conserv). The judgment ⊢^F_{W,∞}. `conservative`
    reads `typed W None …`, the deadlock-free mode
    (static/Conservativity.v:572), not a bound ∞.
14. 4-relation.tex:291. "At a finite N, P-Term, P-Connect and the
    lock-free judgment read ranked". In the lock-free mode,
    `wok μ W = swf W` for μ = Some _ (static/Contexts.v:464), likewise
    `new_ok`.
15. 4-relation.tex:298 (PAR). "rejected at a finite bound". Rejected in
    the lock-free mode.
16. 4-relation.tex:308 (def:counters). "lock-free term and value relations
    at a bound N". `Vm`/`Em` at the relation mode Some (Some tt), no N.
17. 4-relation.tex:319 (def:lf-rel). "lock-free process relation at a
    bound N". `Pm live (Some (Some tt))`, no N.
18. 4-relation.tex:336 (def:lf-judgment). "The names of the threads of p
    and Ξ are chosen once for all ι". The judgment is on the given named
    configuration q, and Ξ is chosen per index:
    `lf_semx η R Σ q T := ∀ n, ∃ Ξ, hifc q.1 Ξ = Σ^⊤ ∧ Pm n R Ξ T q`
    (soup/LFCompose.v:204). The displayed formula is right, the sentence
    contradicts it.
19. 4-relation.tex:345 and 347 (thm:lf-compose). "Let N ∈ ℕ", "premises of
    P-Term at N". `lf_p_term` takes no N. Its premises are those of P-Term
    in the lock-free mode (tnew (Some tt), tfin on interface ends) plus EM.
    `lf_p_connect` also asks M1 ##ₘ M2, which the definition of the
    composite covers.
20. 4-relation.tex:355 (thm:lf-fundamental). "Let N ∈ ℕ". No N. `lf_thread`
    and `lf_fundamental` take EM and the typing in the lock-free mode.
    Item 2 (line 358) holds at every naming q of the typed process.
21. 4-relation.tex:367 (thm:lf). "well typed at a finite bound … If N ∈ ℕ
    and ∅ ⊢_W p : T". `lf_soundness η W p T : EM → FC →
    ptyped (Some tt) η W ∅ p T → lock_free p` (soup/LFTyped.v:55).
22. 4-relation.tex:369 (PAR). "EM and FC enter only here and in
    thm:lf-fundamental". EM also enters thm:lf-compose (1), `lf_p_term`
    takes `(EM : excluded_middle)`. Not new, but false.
23. 6-algorithmic.tex:15. "Γ, Δ, F, W and N as in def:judgment".
    def:judgment has no N. `syn`/`chk` carry the mode.
24. 6-algorithmic.tex:74 (thm:algo-surface). "at every finite bound N, and
    at N = ∞ with annotations that carry no number". `styped_iff W n`
    (algorithmic/Surface.v:412) relates surface synthesis at the
    enumeration bound n (with `tk_free u`) to annotated synthesis in the
    lock-free mode whose creations take candidate tickets
    (`tk_in (Some n) t`). `styped_iff_any` covers every mode with surface
    terms that keep their tickets. `styped_iff_df` (mode None) is
    unchanged.
25. 6-algorithmic.tex:76 (PAR). "the three theorems at each bound N …
    deadlock-free instance at N = infinity". The theorems hold at each
    mode, the deadlock-free instance is mode None.
26. 6-algorithmic.tex:77 (PAR). "inference of credits, tickets and N". No
    N. What is left to infer is the bound u of each end.

## Captions corrected on final-cleanup

- figures/process-typing.tex:40. "capped(Σ) bounds the tickets of each
  interface end by N" became "asks finite tickets of each interface end".
- figures/proc-conds.tex (fig:proc-conds). "In the lock-free instance at a
  bound N" became "In the lock-free instance".
- figures/proc-conds.tex (fig:proc-next). "for Q-Tau in the lock-free
  instance at a bound N" became "for Q-Tau in the lock-free instance".
- figures/lf-example.tex:21. "The main thread of ex:cycle at N = 4" became
  "… with tickets 2 and bound 4 at each end".

Not a caption, also corrected. The table cell of figures/lf-failures.tex:21
"so o meets at most N links" became "at most f(ō) links".

## Caption spots that are incomplete, not false

- fig:proc-conds names the thread, the credit a and the tickets m of an
  entry t:S_x^{a,m,u} and does not name the bound u.
