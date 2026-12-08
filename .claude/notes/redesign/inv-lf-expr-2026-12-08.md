# Expressiveness of the lock-free instance (2026-12-08)

Branch inv-lf-expr off main 99ad7595. Three items of the author's list.
Item 1 has a Rocq example, items 2 and 3 are reading and argument.

## 0. Verdicts

1. Link budgets per end. Resolved. Main has had them since 2026-11-21.
   The tickets m and the bound u of an end type S_x^{a,m,u} are the
   per-end budget the 2026-11-19 entry asked for, and per-thread tickets
   are gone. The server that links each new client to a new worker
   forever types in the lock-free mode and is lock free
   (examples/LFLinkServer.v, `ls_typed`, `ls_lock_free`). No design change
   is needed, and its size is zero. Checked in Rocq by a full build
   (commit ab03b1f9).
2. Ordinal credits. Resolvable. The plan of ordinal-credits.md §2 to §5
   still holds on main. Nothing merged since 2026-12-04 touches credits
   except the cut up to subtyping. One change makes the port smaller and
   removes the only clash with the uniform obligation forms. The receive
   picks its decrement before the arrival, relationally, as `mq_recv_u`
   already does. The note's option (b), a decrement chosen after the
   arrival, is not needed. Estimate 6800 changed lines, the slice for the
   example 3200. No conflict with the bound u.
3. Literature programs rejected only by the lock-free instance. None
   counts. Every program the instance rejects and the deadlock-free
   instance accepts is either not lock free or typed by no lock-freedom
   system in the store. The lock-free programs of those systems that have
   no Rocq derivation here (the alternating bit protocol, Padovani's
   forwarder system, the multiparty example of padovani2014typing, the
   node configurations and the stream) are argued typable. One of them,
   the forwarder system, needs an existential payload that no lock-free
   example exercises yet.

## 1. Item 1, a server that links forever

### 1.1 The program

```
srv  = !(f = λa. let ⟨c, a⟩ = recv a in        c at ι·0
                 let ⟨w′, w⟩ = new in           w′ at ι·0, w at (ι·0)‾   (E-New-Field)
                 let ∗ = spawn (λ_. close w′) in
                 let ∗ = link ⟨c, w⟩ in          the client now talks to w′
                 (force f) a)
gen  = !(g = λa′. let ⟨c, c̄⟩ = new in           c at ι·0, c̄ at (ι·0)‾
                  let ∗ = spawn (λ_. close c̄) in
                  let a′ = send ⟨c, a′⟩ in (force g) a′)
main = let ⟨a, a′⟩ = new in let ∗ = spawn (λ_. (force gen) a′) in (force srv) a
```

Every round the generator creates a client channel and hands the client
end c to the server. The server creates a worker channel, spawns the
worker on w′ and links c with w, so the client c̄ ends up facing the
worker w′. Then it recurses. The server runs one link per round and never
stops.

### 1.2 Why per-thread tickets rejected it

Under the design of lock-freedom-plan.md §18.3 a link spends one ticket of
the linking thread, a spawn splits the tickets, and `fsem` fixes a finite
count per thread. The server thread spends one ticket per round and gets
none back, so FuelE fails at every finite count once the index passes it.
This is the case the pending entry "Link budgets per end" (2026-11-19)
names.

### 1.3 Why tickets per end accept it

check-links-without-tickets.md replaced the per-thread count by caps on
ends, and the author adopted them on 2026-11-21 as tickets, one number per
end. co-tickets.md (2026-12-03, merged bf741a08) added the bound u per end.
On main an end type is S_x^{a,m,u}, E-New asks `tpair t1 t2`, and E-Link
asks `tlink a1 t2 ∧ tlink a2 t1`, with `tlink a1 t2 := u2 + 1 ≤ a1 + m2`.
Nothing in a thread counts links.

The annotations of the example.

| end | credit | tickets m | bound u | source |
|---|---|---|---|---|
| a, a′ | 1 at the call, 2 after an action | 2 | 4 | E-New in main, tpair 2 + 2 ≤ 4 |
| c (payload) | 1 | 2 | 2 | the payload type of the accept protocol |
| c̄ | 0 | 0 | 2 | E-New-Field in gen, tpair 2 + 0 ≤ 2 |
| w′ | 0 | 0 | 1 | E-New-Field in srv, tpair 0 + 1 ≤ 1 |
| w | 1 | 1 | 1 | the same creation |

E-Link at ⟨c, w⟩ asks 1 + 1 ≥ 1 + 1 of c against w and 1 + 2 ≥ 2 + 1 of w
against c (`ls_tlink_c`, `ls_tlink_w`). The points match, because both
channels of a round sit at the field ι·0 of the accept end, which E-New-
Field allows twice (as examples/PointReuse.v does). The generator asks
ι+k ≺ (ι+k·0)‾ for every k, a box constraint whose instance at ι⁺ is its own
tail, and main states it at ρ‾ by the laws of ρ. The laws rise in depth, so
the world is well-founded. The server asks no fact, because a link has no
readiness premise and the receive holds nothing else. Both arrows have the
upper point ⊤, so the bodies run under the empty future.

The link argument is the one on main. After the link the waiter c̄ faces
w′, whose tickets 0 lie below the credit 1 that c had (`tlink_tpair_lt`),
so the measure of the waiter drops at every link. A round links once and
creates the next pair, so the drop happens once per client and does not
accumulate.

### 1.4 Rocq

theories/examples/LFLinkServer.v.

- `ubox`, `ubox_typed`, `ubox_force`. A box of one arrow at the upper point
  ⊤ with one point parameter, its typing and its force.
- `ls_srv_typed`, `ls_gen_typed`. The two boxes in the lock-free mode.
- `ls_typedN`, `ls_typed`. main in the lock-free mode over the empty world,
  as a closed process at the interface annotations `khalf (Some 4)`.
- `ls_lock_free`. Lock freedom of main from `lf_soundness`, under
  excluded middle and functional choice like every lock-free example.

There is no rejection lemma, because the program is accepted. The item
asked for one if it were rejected.

### 1.5 Received closures that link

The same entry listed received closures that link as a second casualty of
per-thread tickets, because a value ran at zero tickets. With tickets per
end the premise of E-Link reads only the annotations of the two linked
ends, which a closure takes from its argument and capture types. So a
received closure links whenever its types meet `tlink`. This is argued
from the rule and not checked by an example.

## 2. Item 2, ordinal credits on current main

### 2.1 What changed since 2026-12-04

ordinal-credits.md was written on e7a3bc91. Thread names (f1368425) and
co-tickets (bf741a08) were already on that base, and its §3.2 and §4 treat
the bound u and the per-index Ξ with `lf_semx_uniform`. Since then main
merged the ordinal-credits note itself and readiness-skip (086e56e8).

- Readiness ignores ends at Skip (Readiness.v `below_rest`,
  `above_offered`). These read points and protocols, never credits. No
  effect on the port.
- `lf_p_connect_sub` and `cut_sub_cut` (Connect.v, LFCompose.v, +140
  lines). The cut up to subtyping compares protocols by `ssub`, and payload
  types inside protocols carry credits. With ordinals `ssub` compares them
  in the ordinal order. A mechanical part of the static port, about 40
  lines.
- ThunkWait.v (467 lines). The port turns `tw_rejected` and
  `tw_sem_rejected` into a typing and a lock-freedom theorem at payload
  cost ω. About 250 lines.

The line counts of §6 of the note are unchanged within 2 percent (types
4032, static 9914, relation 9747, compat 26586, lockfree 2268, soup 6466,
examples 16168, algorithmic 2364).

### 2.2 The receive decrement, and the uniform forms

The note's §3.1 makes every decrement in E relational and lets the
receive choose after the arrival (option (b)). It rejects option (a)
because a successor premise at every receive breaks the monotonicity of E
in the frame. A third shape works and is smaller. Call it (c). The
receive chooses a lower value relationally before the arrival.

```
mo_recv (c)   ∃ Ψ' d', mlow Ψ Ψ' ∧ flt d' d ∧ ∀ j Ψin, … → V j Ψin w → E j (… Ψ' ∪ Ψin) … d' e'
mq_recv_u     ∃ … Ξ1, … ∧ hlow i {[o]} Ξ Ξ1 ∧ ∀ j Ψin K, … → Vl j W Ψin … w → Pl j W (… Ξ1 …) T q'
```

Monotonicity in the frame holds under (c). E at frame n picks n − 1 at the
receive, and E at frame ω picks the same n − 1, which lies below ω. The
same holds for the credits of held ends. A typed receive meets only
successor credits and frames, because static aging is the natural
difference, so the choice before the arrival never has to guess a cost.
In the thunk-wait example s⁺ sits at ω + 2, the receive lowers it to
ω + 1, the close to ω, and the first step of the received thunk picks its
number at ω after the thunk is known. This is argued, not checked.

`mq_recv_u` (compat/HeldForms.v) already has shape (c). It names one
relational decrement Ξ1 by `hlow` before every arrival, where the
definition `mq_recv` fixes `Ξ1 = hlmax i {[o]} Ξ` inside `hrecv`, the exact
decrement that the note had to rewrite. So if `mq_recv_u` and `mq_send_u`
become the definitions, the ordinal port needs no change to Q-Recv, no
restatement of `mq_recv_uniform`, and no edit of `hrecv`. Under option (b)
the port would have to move ∃ Ξ1 under the arrival quantifier of
`mq_recv_u` and redo `mq_recv_uniform` and the receive compatibility
lemmas. Recommendation: take (c), and land the uniform forms first.
`mq_send_u` reads `hlow i ∅ Ξr Ξr1` and `mlow`, both relational, so the send
needs nothing beyond the ordinal order in `flt`.

`hlow` itself lowers a busy end to some a′ with `flt a′ a`. With credits
in ω^ω this is the ordinal order and needs no change of shape.

### 2.3 The bound u

No conflict. `tpair` and `tlink` read u through the natural sum, as §3.2
of the note works out (commutative, strictly monotone, cancellative, and
x < y iff x + 1 ≤ y). `tlink_tpair_lt` and `tlink_tpair` keep their proofs
with those three facts in place of `lia`.

### 2.4 Size and files

| directory | estimate | files |
|---|---|---|
| types | 450 | Ocr.v (new, 300), Costs.v (fle, fadd, fsub, tpair, tlink, tcap and their lemmas), Types.v, SessSub.v |
| static | 640 | Weakening, Sinst, Embed, Conservativity, ConnectN, FundamentalProc, Skeleton (lia over fuel) |
| relation | 1300 | Relation.v (E clauses by mlow and flt, (c) at the receive), Counters.v, MRules, MMono, MRedex, MBind, MFund, MClosure, MPClosure, MRename, MTeq |
| compat | 1800 | PTermLF, PTermLF2, PTermLF3 (hcup_tick, exact mtick), Fusion (link fusion by the natural sum), Connect.v (cut up to subtyping), RenameInd, HeldForms only if the uniform forms are not yet the definitions |
| lockfree | 200 | PAdequacy (well-founded induction on the ordinal measure) |
| soup | 340 | LFCompose (with `lf_p_connect_sub`), LFTyped, SoupCompose, or retire the soup engine (Soup.v, SoupStep.v, SoupSync.v, SyncMaps.v, OSoup*.v read mtick) |
| examples | 1700 | numerals as [n] in every LF example, ThunkWait.v turned positive |
| algorithmic | 300 | Algo, Decide, Surface (constraints over coefficient vectors) |
| map, paper | 100 | formulas |
| total | about 6800 | |

The total drops from the note's 7000 by the Q-Recv rewrite (about 400
lines of compat) and rises by the cut up to subtyping and ThunkWait (about
200). The slice that proves the thunk-wait example semantically is about
3200 lines, Ocr.v, Costs.v, Relation.v with its unfolding and
monotonicity lemmas, the receive, close and application compatibility
lemmas, and the P-Term transfer for one thread.

## 3. Item 3, literature programs and the lock-free instance

### 3.1 The rule

A program counts only if a lock-freedom type system in the store types
it and our lock-free instance does not. The lock-freedom systems in the
store are padovani2014deadlock (⊢LF), padovani2013lock,
kobayashi2002type and padovani2014typing. The deadlock-freedom systems
(PGV, APCP, Padovani 2015, Kobayashi 2006 and the rest) prove no lock
freedom, so their examples do not count here.

### 3.2 Programs that only the lock-free instance rejects

From docs/explorer/map.json and examples/, the programs with a
deadlock-free typing and a lock-free rejection, by the rule that rejects
them.

| program | rejecting rule | lock free | typed by a lock-freedom system |
|---|---|---|---|
| rx-postpone (Rejects.v) | costs, aging of the held end | no | no |
| ex-guard-pos (GuardEx.v, Rejects.v) | costs, credits after a force | no, the holder never serves | no |
| ex-spin (LFSemSpin.v) | costs, E-Case at the cost ∞ of the dead arm | yes, accepted by the relation | not a literature example |
| ThunkWait.v | costs, a received thunk of unbounded cost | yes | no, the systems of the store send no code (padovani2014deadlock p3) |
| rx-delegate (Rejects.v) | payload credit (tickets) | no | no, Padovani's ⊢LF rejects it by tickets (padovani2014deadlock p2, example (2)) |
| rx-relink (Rejects.v) | tickets, E-Link | no | no |
| rx-chain (Descent.v) | ranked worlds | no | no |
| recursive fork-join fjr (ForkJoin.v, Descent.v) | ranked worlds | no without a base case | Fibonacci and factorial are rejected by ⊢LF (padovani2014deadlock p10) and by Kobayashi 2002 (p32) |

A fork-join with a base case on data, such as Fibonacci, is lock free and
also falls to the ranked worlds, because the descent argument of Descent.v
reads points only. It does not count, because both lock-freedom systems
that discuss it reject it. Only Padovani 2015, a deadlock-freedom system,
types it.

### 3.3 Lock-free programs of the lock-freedom systems

| program | source | our status |
|---|---|---|
| growing ring III.7 | padovani2014deadlock p8 | typed and lock free in Rocq (LFGrowRing.v) |
| node configurations L1(A), L2(A,A), L2(A,B), L2(B,A) | padovani2014deadlock p4, p7 | argued. Each node in session form is a send loop and a receive loop on two channels, the shape of LFClientServer.v and LFCycle.v. L1(B) and L2(B,B) are not lock free and are rejected |
| stream (4) | padovani2014deadlock p2 | argued, a send loop |
| alternating bit protocol III.8 | padovani2014deadlock p9 | argued. Three loops over three recursive channels, one order per round m0 < z < a0 < m1 < z′ < a1, family laws as in ClientServer.v, each held end aged by at most 3 between its actions |
| forwarder system 3.20 | padovani2013lock p14 | argued, with one risk below |
| sum server with one client, Ex. 2.1, and Ex. 2.5 | kobayashi2002type p5, p11 | argued. Ex. 2.5 is a loop that holds no end beside a close, covered by GuardEx.v and LFClose.v |
| multiparty example (4) | padovani2014typing p3 | argued, three binary channels in one order per round, the shape of the alternating bit protocol |
| replicated servers with several clients, objects Ex. 3.6, 3.7, dining philosophers Ex. 3.8 | kobayashi2002type p24, p26 | outside the calculus, shared or racing channels |

The risk in the forwarder system. The forwarder receives c⁺ on a and sends
it on b. A payload sits at the fields of its carrier, so c⁺ arrives at a·0
and has to leave at b·0. Only an existential payload ∃ρ. End@ρ with a
lower bound hides the point, and resending it asks the lower bound to fall
from a·0 to b·0 (`lb_lower` in Sub-Ex), which needs a law b+k·0 ≼ a+k·0.
No example on main sends a received end on another channel, in either
mode. The credits are not the problem, c⁺ travels twice, so tickets 2
cover the two hand-overs.

### 3.4 What would count

A gap needs a lock-freedom system that types a program our instance
rejects. The four classes of rejection are costs, tickets, ranked worlds
and the payload point. For costs and ranked worlds the literature systems
reject the same programs or send no code. For tickets Padovani's ⊢LF has
the same per-channel bound. The payload point is the one place where a
literature program might fail, and only an example settles it.

## 4. What changed in the Rocq and the map

- theories/examples/LFLinkServer.v (new), theories/_CoqProject,
  theories/CheckAll.v (four `Print Assumptions`), commit ab03b1f9.
  Full remote build with 0 errors. All 362 `Print Assumptions` of
  CheckAll.v are closed under the global context, the four new ones
  included. `ls_lock_free` takes excluded middle and functional choice as
  hypotheses, like `lk_closed_lock_free`. No Admitted, no Axiom.
- No change to any definition, rule or theorem, so the map has no block
  to update. The new example has no map entry. Adding ex-link-server next
  to ex-link is left to the map branch.
