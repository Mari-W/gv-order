# How liberal is P_Ξ about restricted channels (2026-12-20)

Branch `worktree-agent-a43940a1fc709a3d2`. Experiments in
`theories/examples/InternalGhost.v`, checked in `theories/CheckAll.v`. No
definition in `theories/relation/` or `theories/static/` changed. Line numbers
below are those of `theories/relation/Relation.v` unless a file is named.

Build: see the last section.

## Summary

The proof of a P_Ξ judgment fixes the point and counters of a restricted
channel when the channel enters Ξ, and it may renew them only by releasing the
channel in one step and acquiring it again in a later one. Release is possible
exactly when no thread has an action other than a link pending on either end,
and it never breaks P-Held or hready. Release therefore lets the proof reorder
two restricted channels arbitrarily over time, which Rocq confirms on the level
of Ξ and worlds. We found no closed program in which a reordering is necessary,
because points advance with every action and a time-stamp ranking covers
alternating roles. The treatment is already close to ghost state. What keeps it
from being literally so is that ghost updates are tied to step boundaries and
switched off after offers and links, that release and acquisition run in a
fixed order within one step, and that some updates at actions are relations
rather than functions.

## 1. When the point and counters are committed, and when they change

Certainty: high for what the definitions say, read and partly proved.

At creation, `hstep` at `LNew c` (line 1740) adds both ends at an
existentially chosen point π, its dual π‾, and tickets m1, m2 with credits
m1.1 and m2.1, held by the creator. The proof commits to these values in the
step that creates the channel. The same step may release the channel at once,
because `cghost` after a creation is `cpost C ev = C ∪ {c}` (lines 1715, 1779),
but it cannot acquire it anew, because `hacq` runs before `hrel` and asks that
neither end be held (`hacq`, line 1710; `hghost`, line 1729).

At Connect, the composite holds `hforget K (Ξ1 ∪ Ξ2)`
(`theories/compat/ConnectP.v`, line 11; `hforget`, line 1795). A cut end that
is idle leaves Ξ, and every other cut end keeps its holder, point, credit and
tickets and forgets its protocol, which becomes `sres`. The point is the one
the interface types gave the end. Nothing keeps it after the composite's first
ghost step, since the cut channel is then an ordinary restricted channel.

While a channel stays held, no ghost step changes its entry. This is
`ghost_frozen` (proved), a restatement of `hghost_keep`
(`theories/lockfree/PAdequacy.v`, line 218). The entry changes only through
the event:

- an action on the end moves the point to x⁺, or to `sel_pt x b` and
  `bra_pt x b` at a choice, and resets the credit to the tickets m.1 (`hstep`,
  lines 1758 to 1770);
- an action of the holder on another end lowers the credit by at least one,
  with the new credit chosen (`hdec`, line 1605, inside `hlow`);
- a send of the end moves it to the receiver at a lower credit, or within its
  tickets if idle (`hmove`, line 1619);
- a spawn hands a chosen set of the spawner's held ends to the child
  (`hown`, line 1627), whatever the syntax of the child says;
- a link renames it (`hlink`, line 1649).

The tickets never change while the channel is held.

After a release, the channel can be acquired again with arbitrary entries,
subject only to P-Held at the result: dual points (`hk_dual`), credits within
finite tickets (`hk_cap`), tickets that fit together (`hk_tsum`), and holders
that are threads able to step (`hk_thread`, `hk_busy`). `ghost_acquire`
(proved) shows that `hghost K` allows any such map of new entries for channels
of K whose ends are both unheld. A release and an acquisition of the same
channel need two different steps, since one ghost step keeps a held entry or
drops it (`flip_not_one_step`, proved). The acquisition needs a step whose
`cghost` contains the channel, so a τ step other than a link; after an offer
or a link, `cghost` is ∅ and the ghost step is the identity (`cghost_offer`,
`cghost_link`, `hghost_empty`, proved).

## 2. When hrel may release a restricted channel

Certainty: high, proved for the current state and read for later obligations.

A channel cannot be released while some thread has a pending action other than
a link on either of its ends. The clause `hk_redex` (line 1562) asks the end of
such an action to be held, and `hk_restr` asks the same of the other end.
`redex_not_released` (proved) states it for a single end. A pending link on an
unheld end does not count, because `hk_redex` asks the end to be held only if
it already is in Ξ or the redex is not a link.

Every other restricted channel may be released. `hok_release` and
`hready_release` (proved) show that dropping any set R ⊆ q.1 of restricted
channels with no such pending action keeps P-Held and hready. The interface is
unchanged, and hready loses only constraints.

Later obligations do not forbid a release either, but they can make it
unwise. Every later step accepts a released channel: a send carries released
ends unchecked (`hsnd`, line 1699; the `SSend` case of `hstep`), a spawn moves
only held ends, a link of a released end releases the channels involved (the
second disjunct of `hlink`), and a discard deletes. An action needs its end
held, but the channel is acquired again in the ghost step of the step that
creates the redex, provided that step is a τ step other than a link. If the
redex appears right after an offer or a link, for instance in
`send (recv d, c)`, where the receive on the interface end d leaves a send on
c with no β step between, no ghost step is available, so the channel must
already be held before the offer. The proof that released it too early cannot
continue. Release is safe in the present, and the proof has to look ahead only
across offers and links.

Answer to the last part of the question: a channel that some thread is about
to act on, in the sense that the action is its current redex, is never
released, unless the action is a link. A channel that a thread will act on
after some β steps may be released.

## 3. Reordering through release and re-acquisition

Certainty: high for the Rocq statements, medium for the claim that no closed
program needs a reordering.

The points of Ξ, not the channels, are ordered, and hready asks only
`pt(o) ≺ pt(e)‾` for a thread waiting on o while it holds a non-idle e ≠ o
(line 1836). In `InternalGhost.v`, Ξ1 holds a at offset 0 and b at offset 1 of
root 0, and Ξ2 holds b at offset 0 and a at offset 1 of a fresh root 1.
`flip_before` shows that in every world Ξ1 puts a below b‾ and refuses b below
a‾, and `flip_after` shows the opposite for Ξ2. `flip_not_one_step` shows that
no ghost step goes from Ξ1 to Ξ2, and `flip_two_steps` that a release followed
by an acquisition does. A world extension keeps every rank of a root it already
ranks (`wk_ext`, `theories/types/Worlds.v`, line 635), so without
release the relative order of two channels is fixed for all their offsets once
their roots are ranked. With release the proof may move a channel to a fresh
root, ranked when it is acquired, and so place it anywhere.

We did not build a whole program in P_Ξ whose proof needs this, and we think
no closed program needs it. Take the program in which two threads swap the
roles of sender and receiver on a and b each round. Points advance at every
action, so the constraint of round k is between offsets other than those of
round k + 1, and a single ranked world can interleave them, as in

  x ≺ x‾ ≺ y ≺ y‾ ≺ y⁺ ≺ y‾⁺ ≺ x⁺ ≺ x‾⁺

for two rounds of a then b followed by b then a. Credits do not force a
release either, because an action on an end resets its credit to its tickets,
so an end that its holder uses every other action needs tickets 1.

The general argument ranks every point by the time of the synchronisation at
that point. A constraint `pt(o) ≺ pt(e)‾` arises when thread s waits on o at
offset k and holds e at offset l. The l-th action on e comes after the action
on o, whether s performs it or some later owner does, so the synchronisation at
the l-th point of e‾ comes later than the one at o. Program order, x ≺ x⁺ and
x ≺ x‾⁺, agrees with time as well. GV is confluent on closed configurations, so
these happens-before facts do not depend on the schedule, and any linear
extension of them gives ranks that can be fixed when a root enters the world.
A reordering at the same offsets would need a thread waiting on a while holding
b together with a thread waiting on b‾ while holding a‾, which is a deadlock in
the configuration where both happen. Two points of the argument are not checked
in Rocq: that the holders in Ξ can be the syntactic owners throughout, and that
the ranks can be fixed before the run continues. Release remains necessary for
the credits of an end that is held across unboundedly many actions of its
holder without being used, but it is never needed to reorder.

The existing examples agree. `LFFlagPair.v` and `LFValueDep.v` never release a
channel and use one ranked world.

## 4. Restricted ends as ghost state

Certainty: high for what matches, medium for the list of changes.

The intended statement has allocation at `new` with a chosen value, fixed
transitions at actions, release, and re-acquisition, and the interface entries
fixed by the types.

Already as intended:

- allocation, the `LNew` case of `hstep` (line 1740), with chosen point and
  tickets;
- release, `hrel` (line 1539), and re-acquisition at chosen entries, `hacq`
  (line 1710), both up to P-Held;
- the entry of a restricted end carries no protocol (`sres`, line 1535;
  `hk_shape`);
- the interface part read by the environment, `hifc` and `hk_ifc`, which
  `htau` at mode None (line 1842) and `Pm_none_rel` (line 4069) keep to.

Different, and what would have to change for the statement to be literal:

- `hghost` (line 1729) is one acquisition followed by one release per step.
  A ghost update would be the reflexive and transitive closure of single
  releases and acquisitions, so that a release and an acquisition of the same
  channel could happen at once.
- `cghost` (line 1779) is ∅ after offers and links, and `mq_send` (`hsnd`) and
  `mq_recv` (`hrecv`, line 1818) use no ghost step at all. A ghost update would
  be allowed around every step on the restricted channels, because the
  environment cannot see them. `hnext` (line 1786) and the clauses `mq_send`,
  `mq_recv`, `mq_close`, `mq_select`, `mq_branch`, `mq_link` and `mq_discard`
  would then take it.
- The transitions at actions are relations. `hdec` (line 1605) lowers a credit
  by some amount of at least one, `hmove` (line 1619) and `hsend_out` choose
  the credit of a moved end, `hown` (line 1627) moves a chosen set of held ends
  at a spawn, and the restricted case of `hlink` (line 1649) chooses holders
  and credits. A literal statement would make each a function, for instance
  `hlmax` (exactly one unit, already used by `hrecv`) in place of `hdec`, and
  would move the remaining choice into the ghost update.
- The holder field of a restricted end is itself ghost. Only `hk_redex` ties it
  to the syntax, and only for an end with a pending action, so the proof
  chooses who pays for an end that nobody acts on. A literal statement would
  say so instead of presenting the holder as the owner.
- `hpre` (`theories/lockfree/PAdequacy.v`, line 388) renames a released channel
  when `new` reuses its name. A ghost formulation would need the same renaming,
  or names that are never reused.

The interface entries are not ghost and should stay as they are. Their points
and protocols come from the types, and their counters are bounded by them.

## 5. A deadlock-free program that starves is outside P_Ξ

Certainty: high, by `plf_adequacy` and two proved lemmas, not by a Rocq proof
for the concrete program.

In the program, A sends on c forever, B receives on c forever, and C waits on
the restricted end d‾ whose other end d A holds and never uses. It is deadlock
free, since A and B always progress, and it is not lock free. `plf_adequacy`
(`theories/lockfree/PAdequacy.v`, line 1420) shows that a closed configuration
in P_Ξ at every level and a ranked world is lock free, so the program is
outside P_Ξ.

The mechanism is visible in the lemmas. While C waits on d‾, the channel is
never released (`redex_not_released`), the end d is held by a thread other than
C (`waiter_not_holder`), and the ghost step of any later step leaves the entry
of d exactly as the event left it (`ghost_keeps_partner`). Its credit is finite
(`hk_cap`), never reset because nobody acts on d, and lowered by every action of
its holder (`hdec`). The holder cannot be C, because C would then wait on d‾
below its own point (`waiter_not_holder`), so it is A or B, which act forever. At a level of at least ω the
successor Ξ of a step is chosen once for all lower levels
(`mq_tau`, line 1877), so the credit runs out.

## Rocq

`theories/examples/InternalGhost.v`, all lemmas listed in its header:
`ghost_release`, `ghost_acquire`, `ghost_frozen`, `hghost_empty`,
`cghost_offer`, `cghost_link`, `redex_not_released`, `hok_release`,
`hready_release`, `flip_before`, `flip_after`, `flip_not_one_step`,
`flip_two_steps`, `waiter_not_holder`, `ghost_keeps_partner`.

Build result: an incremental remote build on ahumoa, on top of a full build of the same tree, gave EXIT=0, closed=508 and no "Axioms:" line. A full rebuild with -B was running when this note was committed, and the coordinator verifies it.
