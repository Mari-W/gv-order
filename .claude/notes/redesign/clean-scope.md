# Version 2, clean scope (branch clean-scope)

Status: design, 2026-12-04, off main 99ad7595. Version 1 is
offer-extrusion-plan.md (the offer picks D ⊆ sentc σ ∩ C and the event
carries D). The Fable design is fable-ownership-2026-12-04.md (no C, a
ghost I in P). Decisions are logged as S1, S2, … in p-xi-log.md.

## 1. Reading of C

C is the set of hidden channels. The semantics reads it in exactly one
way. A hidden channel admits no observable action. Every scope change at
the interface is a matter between a component and its environment, and
only the relation sees both. So the step relation never moves the scope
boundary at an offer, in either direction. The relation moves it in both
directions.

- At a receive the relation already does this today. Q-Recv continues at
  `(p'.1 ∪ K, p'.2)`, with K the channels that the arrival makes
  internal, chosen by `ifc_recv`. No step of the semantics adds K.
- At a send the step relation does it today, by `C ∖ sentc σ`. Version 2
  moves it into Q-Send, which continues at
  `(p'.1 ∖ set_map ech (dom Θe), p'.2)` with Θe the restricted ends the
  sender chooses to give away. This is the mirror of Q-Recv.

Inside a configuration the semantics keeps C exact as today. `new` adds
the channel, a τ close and a τ link remove it.

I object to the reading "C guards synchronisation". The guards on close
and link are not about hiding. On every configuration that matters they
are the retirement check of a deallocated name (section 4). That is why
they stay, and why `subjs σ ## C` stays too, which is the hiding rule of
ν and reads no syntax.

## 2. The step relation

Only P-Act-Session changes. Its successor keeps C.

```
| p_act_session C M i e σ e' :
    M !! i = Some e → tstep e (LSess σ) e' → subjs σ ## C →
    istep (C, M) (EvOffer i σ) (C, <[i := e']> M)
```

- `sentc` leaves the semantics. Nothing in `istep` reads the payload.
- The event is unchanged. No D on the label, no change of `event`.
- Every τ rule is unchanged, including `ech o ∈ C` in close and link and
  freshness in new.
- The open step relation is the interface of P, not a standalone LTS.
  After an offered send its successor still hides the extruded channels.
  P never evaluates that successor. It evaluates the one Q-Send names.

Premises of the semantics after version 2.

| premise | rule | kind | verdict |
|---|---|---|---|
| `C ∖ sentc σ` | session | syntactic (`fchans` of the payload) | gone |
| `subjs σ ## C` | session | hiding, reads C | stays (ν) |
| `ech o ∈ C` | close | retirement, reads C | stays (section 4) |
| `ech o1 ∈ C` | link | retirement and direction | stays (section 4) |
| `c ∉ C`, `c ∉ echans` | new | freshness | stays (α-renaming of ν) |

## 3. The agreement theorem

Old relation `istep_old` is today's `istep`, kept verbatim in
lang/ScopeAgree.v. The scope update of the old offer is
`scope_old ev q := (q.1 ∖ sentc_old ev, q.2)` with `sentc_old (EvOffer _ σ)`
the channels of the payload of a send and ∅ otherwise.

```
Theorem istep_agree q ev q' :
  istep_old q ev q' ↔ ∃ q0, istep q ev q0 ∧ q' = scope_old ev q0.
Corollary itstep_agree q ev q' : itstep_old q ev q' ↔ itstep q ev q'.
Corollary preduction_agree p p' : preduction_old p p' ↔ preduction p p'.
Corollary deadlock_free_agree p : deadlock_free_old p ↔ deadlock_free p.
```

`lock_free`, `wfair`, `maximal` and `stuck` read `itstep` alone, so
`itstep_agree` covers them without a second copy of each definition.

The class is every configuration. No restriction on duplicated ends or
on restriction is needed, because the τ fragment is literally the old
one. This is stronger than a class defined by typing and stronger than
a class defined by the configuration.

## 4. The two objections, and the guards on close and link

### 4.1 Objection 1, closing one name several times

Dropping `ech o ∈ C` from close changes the closed semantics on a
program with no channels in it. Take

```
let (x, y) = new in spawn (λ_. close y; close y); close x; close x
```

It reaches `q_init = ({c}, {0 ↦ close c⁺; close c⁺, 1 ↦ close c⁻; close c⁻})`,
in which every channel is restricted and every end sits in one thread.
Today the first close is τ and removes c, and the second pair is stuck.
The state is not terminated, so the program is not deadlock free. Without
the guard the second pair closes again as a τ step and the program
terminates. So no class that contains the reachable states of channel
free programs, and that is closed under steps, gives agreement for a
guard free close. Linearity would exclude `q_init`, but it is not closed
under untyped β. The same program with `link` in place of the second
close shows the same for the link guard. ScopeAgree.v proves the
disagreement (`guard_free_close_disagrees`).

### 4.2 The growing set of retired names

Configurations `(C, K, M)` with K the retired names. Close and link ask
`ech o ∉ K` in place of `ech o ∈ C`. Close moves the channel from C to
K. New asks nothing beyond today and removes c from K, so that a retired
name that no thread mentions any more can be reused. A check `c ∉ K` in
new would break agreement on the nose, because today's new may pick such
a name, and the two semantics would then only agree up to the choice of
fresh names.

The class is

```
kinv (C, K, M) := C ## K ∧ echans (soup M) ⊆ C ∪ K
```

It contains every configuration `(∅, ∅, M)` with channel free threads and
every closed one (`echans (soup M) ⊆ C`, K = ∅), and every τ step of
either semantics keeps it. On it the two checks coincide. A close or
link redex mentions its end, so `ech o ∈ C ∪ K`, and `C ## K` gives
`ech o ∉ K ↔ ech o ∈ C`.

```
Theorem kstep_agree C K M ev C' K' M' : kinv (C, K, M) → ev_tau ev →
  kstep (C, K, M) ev (C', K', M') ↔ istep (C, M) ev (C', M') ∧ K' = kpost K ev.
Lemma kstep_kinv : kinv q → kstep q ev q' → ev_tau ev → kinv q'.
```

Verdict. K answers objection 1 and lets a τ close happen on a free
channel. On the agreement class the configuration already holds K, as
the mentioned names outside C. So K is the guard written as a second set.
Outside the class (an open component) K differs from the guard only on a
free channel whose two ends are both inside. P never reaches such a
state. Q-Recv makes a channel internal as soon as its second end
arrives (K of `ifc_recv`). So K costs a third component in `config` and
`proc` (1847 uses of `.1` in theories/) and changes no behaviour the
relation can see. I recommend against it. If the author prefers the
symmetric look of a guard free close, K is the right way to get it, and
ScopeAgree.v already proves its agreement.

### 4.3 Objection 2, internal against external close

The event tells them apart, not C. An internal close is an `EvSync` of
two threads of the soup. An external close is an `EvOffer` of one. With
the guard kept, the two are also told apart by C. A close on a hidden
channel is only τ, a close on a visible channel is only an offer. This
holds in every configuration, and version 2 keeps it.

### 4.4 The link guard and the direction

The link guard has a second job. A link of o1 and o2 removes the channel
of o1 and renames ō1 to o2 in every thread of the soup. If ō1 lives in
the environment, the renaming misses it. Dropping the guard makes that a
τ step. Take a link with o1 an interface end and o2 restricted. The step
removes nothing from C (ech o1 is not in it). ō2 stays hidden although
its partner o2 now belongs to whoever held ō1, so `subjs σ ## C` blocks
every later action on ō2, and the component is stuck in a state P cannot
type. The fix reads C again (remove ech o2 when ech o1 is not in C). So
the guard is the cheapest correct form of the direction choice.

## 5. The relation (stage 3)

- Q-Send at mode None. `(∀ o', o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ p.1)`
  becomes `set_map ech (dom Θe) ⊆ p.1`. The continuation is at
  `(p'.1 ∖ set_map ech (dom Θe), p'.2)`. Stage 2 adds only the
  continuation and keeps the clause.
- Q-Send at mode `Some μ`. The same continuation, `hifc` at the same
  set. `hsend_out` asks `dom Ψout = fends w` today and becomes an
  existential moved set M with `dom Ψout = M` (Fable §4.4). `hopen` and
  `hstep` at a send read `fchans w` and `fends w` and take M instead.
- V. `Varr` loses `dom Θ = fends e`, the box loses `fends e = ∅`.
  `Vm_exact`, `Vrel_exact`, `GrelM_fends`, `GrelL_fends` go.
- Over-extrusion fails at V (a stopping body cannot consume an end it
  never acts on). Under-extrusion fails at V (a body that acts on an end
  outside Θ has no obligation to discharge). A diverging closure may
  carry anything, as today (Fable §7.4).
- Q-Recv is unchanged. The Fable §6 alias is excluded by
  `set_map ech (dom Θ2) ## p.1` as today. Scope stays, as a set in the
  configuration.

The pitfalls of Fable §3 do not apply. There is no semantic extrusion
in the step relation (3.1). There is no oracle in the step relation, and
Q-Send chooses Θe existentially in the relation (3.2). Extrusion happens
at the send, in the relation, so a cross cut `p_act_msg` decomposes into
p1's offer and p2's receive as today, with Θe in place of
`fends w ∩ C1` in the set identity of ConnectCross.v (3.3).

## 6. Comparison

| | version 1 | version 2 | Fable |
|---|---|---|---|
| C in the configuration | yes | yes | no, ghost I in P |
| event | `EvOffer i σ D` | unchanged | unchanged |
| extrusion | step, `D ⊆ sentc σ ∩ C` | relation, Θe | relation, Θe |
| internalisation at a receive | relation (K) | relation (K) | relation |
| `sentc` in the semantics | bound of D | gone | gone |
| `subjs σ ## C` | stays | stays | gone, filter in P |
| close and link guards | stay | stay, proved necessary | gone |
| closed agreement | definitional | every configuration, proved | not applicable (C gone) |
| P evaluated at | successors | successors and two named variants | successors |
| exactness in V | goes | goes | goes |

Version 2 goes further than version 1 in three ways. The semantics never
reads a payload. The event type stays, so no rule and no event match
changes outside the session rule. The guards are justified by theorems
instead of kept by default. Against the Fable design it keeps C and the
literature reading of closed reduction. Its relation names two
continuations that are not successors, both at the interface.

## 7. Stage 2 plan and the minimal repair

1. Process.v, the session rule and `ps_session`. Safety.v and the users
   of `p_act_session` follow.
2. Relation.v, `q_send` and `mq_send` continue at the shrunken set.
   `istep_offer_chans` says `q'.1 = q.1`. `cpost` at an offer is `C`.
3. Repair each proof that read `C ∖ sentc σ` off an offer. For a send it
   now reads `C ∖ set_map ech (dom Θe)`, equal to `C ∖ fchans w` by the
   exactness clause (lemma `send_scope`). For the other offers `sentc` was
   ∅.
4. lang/ScopeAgree.v, the theorems of sections 3 and 4.

## 8. The relation port (stage 3, as built)

V has no exactness clause. `Varr`, `MVarr` and the box drop
`dom Θ = fends e` and `fends e = ∅`. `Vm_exact`, `Vrel_exact`,
`GrelM_fends` and `GrelL_fends` are deleted, and so is the marked
grounding clause `fends (γ 0) = ∅` of `GrelL`. Q-Send at both modes asks
`∀ o', o' ∈ dom Θe → ech o' ∈ p.1`. The exact form
`o' ∈ dom Θe ↔ o' ∈ dom Ψout ∧ ech o' ∈ p.1` is a lemma
(`send_exact_hifc`), read off the split of the interface.

The held ends at a send take a moved set M of ends in place of
`fends w`. `hopen C M` opens the channels of C with one end in M and the
other outside M. `hsnd C M i o Ξ Ξ'` is the offered send that moves M,
and `hstep` at a message is `∃ M`. `mq_send` uses `hsnd q.1 (dom Ψout)`,
so the moved set is the domain of the payload environment and no
statement reads the ends of w. `hsend_out` loses w and its domain clause.

Fusion renames the ends of the payload by h only where the payload
environment holds them. A fused payload therefore agrees with the
renamed one at the held ends and may differ at the ends it mentions
without holding. Two new lemmas close V and E under that relation
(`Vm_crel`, `Em_crel` in compat/CrelRename.v). Their relation is
`hR h Ψ o o' := o ∈ dom Ψ → o' = h o`. The proof is by induction on the
level and reads only the steps of the term, so it needs no clause about
the ends a term mentions.

The soup takes the moved ends from the choice of the step. `tchoice`
gets a field `tc_M`, and `own_next` moves `kmine K i (tc_M tc)`, the
moved ends that the actor holds (minus o at a send). A spawn and a
message choose `tc_M := dom ΨM` from the obligation of the thread, the
same way a creation chooses its tickets. The filter by the actor makes
`ev_ends` independent of the choice, so the lock-free adequacy keeps
its statement.

The positive example is `dead_branch q = λ_. case inl ∗ of inl _ ⇒ ∗ |
inr _ ⇒ close q` in examples/Forwarder.v. It mentions q and is a value
of type `∗ ⊸ ∗` at the empty environment at every mode and index
(`dead_branch_value`). Under A1 it was a value at no environment without
q.

