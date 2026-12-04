# Plan: the offer chooses its extrusion (lifting A1, closed semantics unchanged)

Status: draft, 2026-12-04. Nothing built. Follows the author's requirement
that the closed semantics stay exactly as it is, with a proof that it does.

## 1. The change to the step relation

Only `p_act_session` (lang/Process.v:198-201) and `pspec`'s `ps_session`
(Process.v:234-237) change. Every τ rule stays as it is, including
`ech o ∈ C` in `p_act_close` and `p_act_link`, freshness in `p_act_new`, and
`C = ∅` in `terminated`.

```
| p_act_session C M i e σ e' D :
    M !! i = Some e → tstep e (LSess σ) e' → subjs σ ## C →
    D ⊆ sentc σ ∩ C →
    istep (C, M) (EvOffer i σ D) (C ∖ D, <[i := e']> M)
```

- The event gets the extrusion: `EvOffer (i : nat) (σ : slabel) (D : gset chan)`.
  `ev_plabel` stays `PSess σ`. `pstep` does not show D, which is
  recovered from the C of the two configurations.
- `D ⊆ sentc σ ∩ C`. An offer extrudes only restricted channels that the
  value names. Ends a value can use are always among the ends it names,
  so this bound loses nothing.
- Today's rule is the instance `D = sentc σ ∩ C`, because
  `C ∖ sentc σ = C ∖ (sentc σ ∩ C)`. Every old step is a new step.

## 2. Decidability

- Closed reduction is the τ fragment, and it is unchanged (section 3).
- An offer has at most `2^|sentc σ ∩ C|` successors. `sentc σ = fchans v`
  is finite, so the open step relation is finitely branching, and the set
  of successors of a configuration is computable by enumerating the subsets.
- Determinism was never a property of the open step relation (spawn and
  new pick names). `erase` stays deterministic.

## 3. The closed-world theorem (to prove first)

```
Lemma itstep_unchanged q ev q' : itstep q ev q' ↔ itstep_old q ev q'.
Lemma preduction_unchanged p p' : preduction p p' ↔ preduction_old p p'.
```

Both hold because `ev_tau (EvOffer _ _ _)` is false and the τ
constructors are identical. Consequences: `pred_star`, `safe`,
`deadlock_free`, runs, `wfair`, `lf_run` and `lock_free` are the same
predicates. Keep the old relation as `istep_old` in a test file only for
this lemma, or state it as an inversion lemma on the τ events.

## 4. The change to the relation

- Q-Send (relation/Relation.v, `q_send` near line 389). Today the moved
  restricted ends are fixed as `o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ p.1`.
  New: the clause quantifies over the offer steps and constrains only the
  one whose D matches its choice.
  ```
  ∃ … Θe …, set_map ech (dom Θe) ⊆ sentc σ ∩ p.1 ∧ … ∧
    V W (Σv ∪ Θe) … w ∧
    ∀ p', step with D = set_map ech (dom Θe) to p' → P W … p'
  ```
  Steps with another D are real steps of the open semantics. P asks
  nothing of them, and no closed run takes them.
- V. `Varr` drops `dom Θ = fends e`, the box drops `fends e = ∅` (keeps
  `Θ = ∅`). `Vm_exact`, `Vrel_exact`, `GrelM_fends`, `GrelL_fends` go.
  Fable note §4.2 lists the same V changes, and they carry over unchanged.
- No ghost set. C stays exact, because the step relation extrudes
  what the relation chose.
- Q-Recv is unchanged. Arrivals are disjoint from `p.1`.

## 5. Composition

A τ step of the composite across the cut is `p_act_msg`, which has no D.
ConnectCross.v splits it into p1's offer and p2's receive. The split may
give p1's offer the D that p1's Q-Send chose. The composite C is
`C1 ∪ C2 ∪ chans_of ΣC`. After the step the extruded channels leave C1
and enter the cut, as `recv_back` does today with `fends w ∩ C1`.
The identity is the same set identity with `set_map ech (dom Θe)` in
place of `fends w ∩ C1`.

Dead mention: p1 sends a closure naming c only in a dead branch and keeps
c and c̄. P1 picks D without c, c stays in C1, and the later
`close c ∥ close c̄` is an ordinary τ close. Today this program is
rejected by A1.

## 6. Open points to check before porting

1. Does any proof use P, or a closure property, at every successor of an
   offer? Candidates are `Psteps`, `pspec_lift`, `istep_pspec` and the
   readiness lemmas. Readiness and `offered_p` need some offer to exist,
   which still holds.
2. Fable note §3.2 rejects the existential oracle because "runs with a
   wrong D are runs". Deadlock and lock freedom quantify over τ runs only
   (Process.v:217-227, lockfree/Fair.v:169), so no closed run contains an
   offer. Confirm that no adequacy statement quantifies over open runs.
3. Under-extrusion (a D that omits a channel whose end the value carries)
   lets two components name one channel along a step that P ignores.
   Check that no invariant of `conn` is required on such steps.
4. Alias counterexample of Fable note §6. Check that it is still excluded
   with D chosen by Q-Send.

## 7. Order of work

1. Change Process.v and prove section 3. Small, and it settles the
   requirement.
2. Relation.v Q-Send and V. Rebuild to find every broken proof.
3. Connect, ConnectCross and Fusion with the chosen D.
4. Rename, MRename, Fusion, Occ: re-prove without exactness, the main
   cost per Fable note §5.
5. The dead-mention example as a positive test in examples/.
6. Map blocks for the step relation and Q-Send, paper figure for
   P-Act-Session.

Files touching `sentc` today: lang/Semantics.v, Process.v, Safety.v,
relation/Relation.v, compat/{PTerm, PTermLF, PTermLF2, PTermLF3, Fusion,
ConnectCross, ConnectExt, ConnectMsgM, HeldForms}.v, lockfree/PAdequacy.v,
examples/LFValueDep.v.
