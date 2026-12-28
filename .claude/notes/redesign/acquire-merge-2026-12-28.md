# Acquisition at the send merged with the re-choice of points (2026-12-28)

Branch `acquire-merge`, from main at 161e7d8e (the re-choice of points at
τ steps, with the composition port and the flag example), merged with
`acquire-ifc` at 92155006 (acquisition at the send). Merge commit 86db8cbe.

## The combined τ step

At mode `Some`, a τ step is the update followed by a re-choice,

    htau (Some μ) W' ev q q' Ξ Ξ' = ∃ Ξ0, hnext q.1 ev Ξ Ξ0 ∧ hrepoint W' q' Ξ0 Ξ'

where the update of a synchronised send is now

    Ξ0 = Ξ[o ↦ …][ō ↦ …] (Ξc ∪ Ξn),   hacqs C M Ξ Ξn.

The two features meet only in this composition. The update decides
which ends are held, and the re-choice then moves points of ends of
channels restricted in q', keeping holder, protocol, credit and tickets.

## Conflicts

Git reported one textual conflict, in lockfree/PAdequacy.v, in the
assertion `Hdc` of the message case of `lf_fuel`. Main passes the
re-choice to `Hdrop` (`Hdrop Ξ2 o … Hrp Hr'`), and acquire-ifc reads the
dual's entry from the left operand of `Ξc ∪ Ξn`
(`lookup_union_Some_l`). The resolution keeps both: the re-choice
arguments of main and the union lookup of acquire-ifc.

Relation.v, MPClosure.v, Fusion.v, HeldForms.v, ConnectSteps.v,
ConnectCross.v, ConnectExt.v, PTermLF3.v, LFFlagPair.v and LFValueDep.v
merged without conflict, and all of them build unchanged. ConnectMsgM.v,
ConnectLink.v, ConnectTau.v and compat/Repoint.v were touched by one
branch only.

One semantic conflict appeared at build time. examples/LFFlagRepoint.v,
new on main, builds a synchronised send in `hnext_send` and did not
provide the acquired map. It now takes Ξn = ∅ (`hacqs_empty`), as
LFFlagPair.v and LFValueDep.v do on acquire-ifc. No other proof needed a
change, and no statement was weakened.

## The checks asked for

Fusion, `tau_by`. The lemma takes the update of q from its hypothesis
`HS` and applies the re-choice to the map after the update and the
ghost step, so an acquired key of p is renamed like any held end.
Injectivity of the renaming on that map is `fuse_kinj_held`, which
covers acquired keys, and `hrepoint_gren` needs only that the restricted
channels of p' go to restricted channels of q' and that waits on images
come from waits in p'. The fused send of q (`self_msg_some`) acquires
through `hstep_fsync_send` and takes the identity re-choice, as before.

Composition, `tau_l1` and `tau_l2`. The frame lemmas of Repoint.v
(`hrepoint_frame`, `hrepoint_forget`, `hcut_repoint_l`) are stated over
the side's map before and after its re-choice and never read the shape
of the update, so a side whose τ step is a send with acquisition is
framed in the same way. A message across the cut is two offers, and the
composite takes the identity re-choice; its acquisition is the one built
in `hnext_msg_cut`.

Which ends a re-choice may move. An acquired end k satisfies
`ech k ∈ C` by `hacqs`, and `cpost C` of a synchronised send is C, so
k belongs to a channel restricted in q' and the re-choice may move its
point. This adds no freedom: acquisition already chooses the whole
entry of k, its point included, and the re-choice can only lower the
point of an end a thread waits on. The re-choice keeps the interface
(`hrepoint_hifc`) and the holder, credit and tickets of every entry, so
it can move neither an interface end nor the pairing of tickets that
Q-Send asks for a released sent end and its dual.

## Build

Remote, ahumoa, fresh tree, targeted: relation/Relation, MPClosure,
compat/Repoint, Fusion, HeldForms, ConnectSteps, ConnectCross,
ConnectMsgM, ConnectExt, ConnectLink, ConnectTau, ConnectP,
PTermLF2–PTermLF5, lockfree/Criterion, PAdequacy, Fair, soup/LFAdequacy,
LFTyped, LFCompose, examples/LFValueDep, LFFlagPair, LFFlagRepoint,
ThunkWait, LFSemSpin, each with its dependencies. No error. CheckAll.v
and the full build were not run.

`Print Assumptions` gives "Closed under the global context" for
`plf_adequacy`, `pm_term_lf`, `sem_pm_connect` and `Pm_gfuse`.

## Open

- docs/explorer/map.json merged without conflict and carries the
  entries of both branches; the map checks were not run.
- The paper still describes the release-only Q-Send and the τ clause
  without the re-choice.
