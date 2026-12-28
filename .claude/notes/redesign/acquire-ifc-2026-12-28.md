# Acquisition at the interface (2026-12-28)

Branch `acquire-ifc`, off `main` at `869da58b`. The restriction that a
released sent end be idle is lifted, by acquisition at the send. All
touched files and their direct dependents build, nothing is admitted,
and lock-free adequacy holds with its statement unchanged.

## 1. The change

Since `57e05db5` the ghost step only releases, and Q-Send asks every
released sent end of a restricted channel to be idle. The branch lifts
that condition. A released channel whose end is sent is acquired again
at the send, in two places and nowhere else.

- At an offered send (`hsnd`, through `hopen`), the dual of a released
  sent end that stays with the sender re-enters Ξ at a chosen holder,
  credit and tickets, and with the protocol that Σe gives it. Before,
  the acquired entry had to be idle; that conjunct of `hopen` is gone.
- At a synchronised send (`hstep` at `EvSync i j (SSend o w)`), the
  update may add a map Ξn of entries (`hacqs C M Ξ Ξn`): every key of Ξn
  is an end of a restricted channel that the payload M carries, and
  none is held before the step. The update is
  `Ξ' = Ξ[o ↦ …][ō ↦ …] (Ξc ∪ Ξn)`, where Ξc is the result of the
  decrements and the move as before.

The ghost step stays `hrel`, so acquisition after other internal
events, after links and after offers other than a send remains
impossible.

Q-Send (`mq_send`) replaces the idle conjunct on a released sent end e
with a disjunction: e is idle, or its tickets pair with those of its
dual wherever the dual is after the send,

    ∀ e en, ech e ∈ C → e ∉ dom Ξ → Ψout(e) = en →
      idle en.1.1 ∨ ∀ en', (hview Ξ' ∪ Ψout)(ē) = en' → tpair en.2.2 en'.2.2

This is the ticket half of the old pairing condition (X19), now asked
for the dual that stays (in Ξ', acquired by `hopen`) as well as for a
dual that is sent with it. The protocol half is the ⊑-duality conjunct
of Q-Send on Θe and Σe, which was already there. The credit conjunct
(credit within finite tickets) is unchanged.

Holders are never read from terms. The holder of an acquired entry is
existentially chosen by whoever proves P (the sender at Q-Send, the
prover of the composite at a synchronised send) and then constrained
only by P-Held at the result: `hk_busy` asks that the holder of a live
entry can step, `hk_redex` that a thread waiting on the end holds it,
`hk_restr`, `hk_dual`, `hk_cap` and `hk_tsum` fix both ends together.
This is how the old `hacq` chose them. No syntactic clause was added,
and no typing rule changed.

## 2. What was proved

The relation changes are in `relation/Relation.v` (`hopen`, `hacqs`,
`hacqs_empty`, `hstep`, `mq_send`). The repairs:

- `compat/ConnectCross.v`, `hnext_msg_cut`: the composite's message
  across the cut acquires the released channels that the two sides hold
  after the message, Ξn = the entries of the target on restricted
  channels of the sender that the sender did not hold. The former
  contradiction case is now the acquired case. The premise that
  released sent ends are idle is no longer needed and is gone.
  `msg_cut_sn` proves Q-Recv's `mrecv_ok` and the new cut's pairing from
  the disjunction, using the ⊑-duality conjunct for protocols.
- `compat/Fusion.v`, the fused message (`self_msg_some`): q's
  synchronisation acquires the entries of p's receive result whose ends
  p did not hold before (Ξn = those entries of ΞR). The receive's
  decrement `hpay` is now taken from Q-Recv of P after p's send, since
  that map contains the acquired ends. `hstep_fsync_send` takes Ξn and
  proves `hacqs` after renaming; `hnext_fsend` is now a corollary of it.
  The renamed offered send transports the new disjunct, the `hcup`
  monotonicity of P transports it too, and the `hopen` lemmas lose the
  idle component.
- `compat/ConnectSteps.v` (frame, forget, interface and cut-shape
  lemmas), `compat/ConnectExt.v` (the composite's offered send),
  `compat/HeldForms.v` (`hnext_msg` and `mq_send_u` in the paper form,
  and `mq_send_uniform`), `compat/PTermLF3.v` (the typed sender proves
  the left disjunct), `relation/MPClosure.v` (renaming),
  `examples/LFFlagPair.v`, `examples/LFValueDep.v` (Ξn = ∅).
- `lockfree/PAdequacy.v`: `closed_next`, `next_keep` and the message
  case of `lf_fuel`. The statement of `plf_adequacy` is unchanged.

Build. Remote, ahumoa, fresh tree: `relation/Relation.vo`,
`relation/MPClosure.vo`, `compat/Fusion.vo`, `compat/HeldForms.vo`,
`compat/ConnectSteps.vo`, `compat/ConnectCross.vo`,
`compat/ConnectMsgM.vo`, `compat/ConnectExt.vo`, `compat/ConnectLink.vo`,
`compat/ConnectP.vo`, `compat/PTermLF2.vo` to `PTermLF5.vo`,
`soup/LFTyped.vo`, `lockfree/PAdequacy.vo`, `examples/LFValueDep.vo`,
`examples/ThunkWait.vo` and `examples/LFFlagPair.vo` with their
dependencies, no error. `CheckAll.v` and the full build were not run.
`Print Assumptions` reports "Closed under the global context" for
`plf_adequacy`, `plf_thread_progress`, `pm_term_lf`, `sem_pm_connect`,
`Pm_gfuse`, `hnext_msg_cut`, `msg_cut_sn`, `hnext_msg`,
`mq_send_uniform` and `hopen_cap`.

The τ clause is untouched apart from the shape of the message update,
and `lockfree/Criterion.v` is not touched.

## 3. Why adequacy is not affected

Lock freedom of closed configurations reads the measure of a waiting
thread t, the credit of the dual of the end o it waits on. Acquisition
cannot raise that credit. A thread that waits on o holds o (`hk_redex`),
so the channel of o is held at the predecessor of every step and is not
among the acquired channels, whose ends are not held before the step.
Since the update puts the acquired entries in the right operand of a
left-biased union, every held entry is kept as the step's own update
leaves it; the three changed cases of `PAdequacy.v` read only that. A
new waiter can appear on an acquired end after the step, and its measure
starts there, as for an end created by `new`.

The counterexample G1 of the ghost-arrive report needs acquisition after
a link, of a channel that a thread waits on; neither is possible here.
G2 needs acquisition after an offer other than a send; it is not
possible either.

## 4. The example

The brief's program, with d̄ kept by A:

    A = let (d, d̄) = new in let n = recv c_in in send f (); discard f;
        repeat n (act on c); send out d; recv d̄; close d̄
    B = recv f̄; discard f̄

c_in, c and out are interface ends, f : !Unit.Skip is restricted between
A and B, and d : !Unit.End. The program is lock free: B waits only on f̄,
and A sends on f before anything that depends on n.

After `57e05db5` it is outside P. A must hold d and d̄ from their
creation, or release them. If A holds them, both are live, every action
of A lowers both credits, and the credits are fixed before n is known,
while P quantifies over every n that may arrive (Q-Recv); so for large n
the decrement `hlow` of some action has no successor. If A releases the
channel, Q-Send of `send out d` asks d to be idle, and d is not.

With the change it is in P, argued on paper and not formalised. A
releases (d, d̄) in the ghost step after `new` (no thread waits on
either end). Nothing in A's n actions touches the channel. At Q-Send of
`send out d`, Ψout gives d an entry at credit m.1 with tickets m within
finite bounds, `hopen` acquires d̄ with holder A at credit m'.1 and
tickets m' with m and m' paired, and the disjunction holds by its right
side. At the result, A's next redex is `recv d̄`, so `hk_redex` and
`hk_busy` hold with A as the holder, and the readiness of A compares
only d̄ with A's other live ends, of which there are none. The typed
fundamental theorem does not admit this program, since the type of d
would need a credit above n.

A variant that the change does not admit: B receives on d̄ right after f
while A performs its n actions. Then B waits on d̄ throughout, so the
channel of d cannot be released (`hk_redex`), and d's credit, fixed at
creation, must cover A's n actions. Admitting it needs acquisition in
the ghost step of the internal send on f, which is exactly the general
acquisition the brief excludes.

## 5. Open

- `docs/explorer/map.json` is updated (Q-Send's sender update and
  `matched` in `p-obls`, the message in `p-next`). Schema, proof-map and
  writing checks pass; the MathJax step did not run here, because
  mathjax-full is not installed.
- The paper (`paper/figures/proc-conds.tex`) describes the
  release-only Q-Send. Not touched.
- The example is argued, not formalised.
