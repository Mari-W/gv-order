# Re-choice of points under composition (branch repoint-compat, 2026-12-28)

Starting point: `repoint` at aedb7d44. At a τ step in mode `Some`, `htau cm W ev q q' Ξ Ξ'`
is `∃ Ξ0, hnext q.1 ev Ξ Ξ0 ∧ hrepoint W q' Ξ0 Ξ'`. This branch carries the change
through the composition proofs (P-Connect and fusion). Nothing was added to the relation.

## What the composite re-chooses

**P-Connect, a τ step of one side** (`tau_l1`, `tau_l2`, compat/ConnectSteps.v). The composite
takes the update of the side up to its re-choice, `hforget K (Ξ10 ∪ Ξ2)`, and then the side's
re-choice, `hforget K (Ξ1' ∪ Ξ2)`. Three facts make this a re-choice of the composite
(`hrepoint_frame`, `hrepoint_forget`, compat/Repoint.v). The restricted channels of the side are
restricted in the composite. The cut channels are disjoint from them (`istep_local`), so their
entries keep their points, and so does the pairing of the cut (`hcut_repoint_l`). A thread of the
other side waits on no re-chosen end. Its redex is an end it holds (`hk_redex`) or, for a link, an
end it holds or one of its own restricted channels (`link_held_side`, moved from ConnectTau.v to
Repoint.v), and both are disjoint from the re-chosen ends. The renaming of a link (`ev_ren`) fixes
these ends (`tstep_emap_sess`).

**P-Connect, a message, close or choice across the cut** (ConnectCross.v, ConnectMsgM.v,
ConnectLink.v). Both sides take offers, not τ steps, so neither side re-chooses, and the composite
takes the identity (`hrepoint_refl`). Point (2) of the brief therefore does not arise: the two
re-choices never have to be combined.

**Fusion** (`tau_by`, compat/Fusion.v). Every τ step of q that is a τ step of p is transported
through `tau_by`. The successor of q is `hforget D' (gren h' Ξp')`, the renamed successor of p.
The renaming keeps the re-choice (`hrepoint_gren`) when every thread of q' that waits on the image
`h' u` of a re-chosen restricted end u waits on u in p'. This need not hold. A non-held end of p may
stand opposite any end of q (`hrel`), so a thread of q' may wait on `h' u` while its thread in p'
waits on an end that p' does not hold. If p' is in the clauses at a positive level, P-Held of p'
rules this out (`waits_fused`). Otherwise the cost clause of p' is vacuous, and q keeps its own
points. The proof decides between the two cases (`waits_img_dec`, by `waits_dec`, a decision
procedure for `waits` from the redex of a thread, `waits_act`); no axiom is used. A τ step of q on a
fused channel is an offer pair of p, and q takes the identity there. `Pm_cup` raises the credits of
a re-choice with `hrepoint_cup`.

**Link swap** (`link_swap`, ConnectLink.v). The re-choice of the swapped link `o2 o1` is renamed by
`csub o1 o2`; the threads after the swapped link hold no end of `ech o2`, where `csub o1 o2` is
injective (`csub_inj_off2`).

## Worlds

No join of worlds is needed anywhere in P-Connect. A τ step is taken by one side, which extends
the world to W', and the other side follows by monotonicity (`Pm_mono`). A step across the cut is
a pair of offers at the current world. Fusion relates two configurations at one world. A world
extension that adds `p ≺ s1` and `s2 ≺ p` over interface points s1, s2 therefore reaches the other
side only through `Pm_mono`, which holds for every extension. Since every world is a strict order,
the extension cannot contradict an order the other side already relies on, and an added fact
`s2 ≺ s1` only strengthens what the other side may assume. No conservativity condition on the
world of a τ step is needed for composition. (Whether adequacy or the static side need one is not
examined here.)

## Files

- new `theories/compat/Repoint.v` (before Fusion.v in `_CoqProject`): re-choice lemmas,
  `waits_act`, `waits_dec`, `waits_img_dec`, and `notlink_at`, `link_held_side` (moved from
  ConnectTau.v; the names are unchanged and still exported to every Connect file).
- `theories/compat/Fusion.v`: `hrepoint_cup`, `waits_back_gen`, `waits_fused`, `tau_by`, the
  identity re-choices.
- `theories/compat/ConnectSteps.v`, `ConnectCross.v`, `ConnectMsgM.v`, `ConnectLink.v`,
  `ConnectTau.v`.

## Build status

Targeted remote build on apua of `compat/ConnectP.vo` and everything it needs (Repoint, Fusion,
ConnectCtx, ConnectSteps, ConnectMsgM, ConnectCross, ConnectTau, ConnectLink, ConnectExt,
ConnectExtMsg, ConnectP): passes, no `Admitted`, no new axiom (the decision of `waits` is
constructive). Not built here: the files of the other branch (PTermLF*, PAdequacy, examples,
soup/LFCompose.v, which imports PTermLF5 and PAdequacy) and the full build.

For PTermLF*: an `htau` goal at mode `Some` is now closed by
`exists Ξ'; split; [<old hnext proof>|apply hrepoint_refl]`, and an `htau` hypothesis is destructed
as `(Ξ0 & Hnext & Hrp)`; `hrepoint_hifc`, `hrepoint_lookup_off` and `hrepoint_dom` in Repoint.v
carry facts from Ξ0 to the re-chosen map.
