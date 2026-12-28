# A flag from the environment orders two closes (repoint-flag, 2026-12-28)

Branch `repoint-flag`, from `aedb7d44` on `repoint`. One new file,
`theories/examples/LFFlagRepoint.v`, added to `theories/_CoqProject`.

## The program

Bool is ∗ + ∗. The interface is d : (?Bool.End)_u. A and B share three
restricted channels f, c and e.

    A = let ⟨b, d⟩ = recv d in close d; close (send (b, f));
        case b of inl _ ⇒ close c; close e | inr _ ⇒ close e; close c
    B = let ⟨b, f‾⟩ = recv f‾ in close f‾;
        case b of inl _ ⇒ close c‾; close e‾ | inr _ ⇒ close e‾; close c‾

The configuration is the one after the creation of f, c, e and the spawn
of B, with A as thread 0 and B as thread 1. As in LFValueDep, the steps
before it are not part of the theorem. The environment chooses the flag
at the receive on d, so both flags are reached from one configuration.

## The theorem

    Theorem fr_P : ∀ n, Pm live (Some (Some tt)) n fr_R fr_Ξ0 TUnit fr_q0.

The proof follows LFValueDep. A boolean checker reads each of the 41
reachable states (both flags) and checks P-Held, `hready`, the interface,
every τ step with its update of Ξ, the offered receive and close on d, and
a smaller measure, and `vm_compute` runs it. The one change to the
LFValueDep scheme is that a τ step is checked against a re-choice
(`repb`) instead of an equality of tables. `repb s' L0 L` accepts L when
it agrees with L0 on keys, holders, protocols, credits and tickets, and
differs in a point only on an end of a channel restricted in s' on which
no thread of s' waits. `repb_sound` turns it into `hrepoint`; the waiting
end keeps its point, so `w_le` holds by equality.

The world `fr_R` ranks root k at 3k plus the offset of the point, so a
point and its dual have one rank. The points are d at root 0, f at root 1,
and c, e at roots 2 and 3 at their creation. The re-choice happens at the
β step of A right after the receive on d, when the flag is in the state
and A waits on d, B on f‾. At inl it keeps c at root 2 and e at root 3,
at inr it swaps them (`fr_rechoice` records the swap). After that, at the
first close of each thread the end it waits on has the smaller rank,
which is what P-Ready asks.

Credits are 5 for A's c and e, 3 for B's c‾ and e‾, 2 for A's f, at
tickets 5, 3, 2 and bound 8.

## Why the process is outside the relation without re-choice

At inl A waits on c while it holds e, and B waits on c‾ while it holds e‾.
With x the point of c and y the point of e, P-Ready asks x ≺ y‾ and
x‾ ≺ y. At inr it asks y ≺ x‾ and y‾ ≺ x. Without `hrepoint` an action
moves only the points of the ends it acts on, and neither c nor e is
sent, so x and y at either close are the points the held map gave c and
e before the flag was received. The two flags lead to two runs, each with
its own extension of the world at the receive, W1 for inl and W2 for inr.
A at inl needs W1 ⊢ x ≺ y‾ and B at inr needs W2 ⊢ y‾ ≺ x.

If x and y‾ are ranked in the world W at the receive, an extension keeps
their ranks (`wext_rank`), so the two facts give rank x < rank y‾ < rank x.
`fr_no_fixed` proves exactly this step in Rocq. They are ranked there, or
lie on one root with d: before the flag A waits on d holding c and e, so
P-Ready asks d ≺ x‾ and d ≺ y‾. If the root of d is in W, x and y are
ranked or share the root of d, which is then ranked too. If it is not,
both orders are program order, so x and y have the root of d. In that
case program order fixes the order of points with different offsets, and
x ≺ y‾ in one run with y‾ ≺ x in the other leaves only equal offsets, where
either x = y (then x ≺ x‾ and x‾ ≺ x) or y = x‾ (then x ≺ x), both
excluded in a strict order.

The argument needs a ranked world. In a strict world an extension may
add new order between points it already has, so W1 could add x ≺ y‾ and
W2 could add y‾ ≺ x. Adequacy (`plf_adequacy`) asks a ranked world, so
this does not reach lock freedom.

The full negative in Rocq would extract P-Ready at the two closes from
Pm through the offered receive at both payloads and the τ steps up to
the case. That is the LFValueDep machinery run backwards, and I did not
do it; `fr_no_fixed` is the core step.

## Build

`examples/LFFlagRepoint.vo` builds on ahumoa, and `Print Assumptions`
gives "Closed under the global context" for `fr_P` and `fr_no_fixed`.
At `aedb7d44` compat/Fusion.v does not build (line 3217, in the proof
that Pm is closed under `hcup`), and lockfree/PAdequacy.v requires it.
The file therefore imports the modules PAdequacy exports, without
PAdequacy, and repeats its one-line `hnext_of`. Once compat builds, the
import can go back to `lockfree.PAdequacy` and the local `hnext_of` can
be dropped.

## What the relation asked of the example

Nothing blocked. The re-choice is needed at a τ step after the offered
receive, never at the receive itself, because the receive only has to
deliver the flag into the state and the first τ step after it can choose
the points. The condition that a waiting end keep its point or go below
does not bite here, since no thread waits on c or e when the points move.
