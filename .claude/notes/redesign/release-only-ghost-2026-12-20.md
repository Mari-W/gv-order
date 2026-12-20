# A release-only ghost step (2026-12-20)

Branch `worktree-agent-a3e42073c477c9d12`, off `7efda6d2`.

Stage A goes through, but not as pure deletion. With `hghost := hrel` two
lemmas become false, because the composite of a sender and a receiver
acquired the released live ends of a message in its ghost step: the
message across the cut of P-Connect (`hnext_msg_cut`) and the fused
message of `Pm_gfuse`. The repair is one change to Q-Send: a released sent
end of a restricted channel must be idle (Skip), which replaces the pairing
conjunct of X19. The fundamental theorem meets it, since the only channels
a typed thread releases are those created at Skip. With it, nothing in the
development acquires, and `hacq`, its eleven lemmas and `hghost_full` are
gone. The touched files and their direct dependents build (remote, ahumoa,
EXIT=0); the full build is left to the coordinator. Stage B was not attempted in Rocq; the analysis in §2 finds
no counterexample with release alone (G1 and G2 both need acquisition), and
names the proof obligations that a repair would have to meet.

## 1. Stage A

### What the brief missed

Every successor construction uses `hacq_refl` except `hghost_crit`
(`compat/Fusion.v`, the pointwise criterion), which is used twice and both
times with real acquisitions:

- `hnext_msg_cut` (`compat/ConnectCross.v:222`), the composite's
  synchronised send across the cut. A payload end `k` that the sender has
  released (`k ∉ dom Ys`, `ech k ∈ Cs`) arrives at the receiver, whose
  Q-Recv puts it in its held map at the entry the payload environment
  `Ψout` gives. If that entry is live, `hforget` keeps it, so the
  composite's successor holds an end that its predecessor did not. The
  composite's `hstep` at `EvSync (SSend …)` carries released ends without
  adding them, so only the ghost step could, and C13' says so in passing
  ("gets the acquisitions of the receive … from q's own ghost step").
- The fused message in `compat/Fusion.v` (the `hghost Cp Yp ΞR'` step,
  now ≈7080): q's synchronisation stands for p's offered send and p's
  receive, and the same end arrives.

In both, the statement is false for `hghost := hrel`, since the target map
is fixed by the two components.

### The repair

`mq_send` (`relation/Relation.v`, Q-Send) had two conjuncts on a released
sent end `e` (`ech e ∈ q.1`, `e ∉ dom Ξ`): its credit within finite
tickets, and, X19, that two such ends of one channel make a pair up to
idleness (`mpairi`). The second is replaced by

    ∀ e en, ech e ∈ q.1 → e ∉ dom Ξ → Ψout !! e = Some en → idle en.1.1

The credit conjunct stays, because it gives `mwf` of the receiver's
arrivals. The old pairing follows, since both ends of a released channel
are released (`hk_restr`) and two idle entries satisfy `mpairi`. In
`hnext_msg_cut` and the fused message the acquisition case becomes a
contradiction with the live entry, and `hghost_crit` loses its acquisition
disjunct.

The sender side is met by the fundamental theorem
(`compat/PTermLF3.v`, Q-Send): there Ξ = `hforget C (tag i Θ)`, so an end of
a restricted channel that is not in Ξ is one that `hforget` dropped, and
`hforget` drops only idle ones. Composites meet it the same way: an end that
the composite does not hold is released in a component or idle on a cut or
fused channel (`compat/ConnectExt.v`, `off_send`; `compat/Fusion.v`, the
self-fused send).

This is a change to the relation, not to typing. It is semantic (it reads
`Ψout`), and it strengthens what a sender proves, so P becomes smaller. A
semantic example could lose by it only if it sends a released live end;
none in the repository does.

### What changed

- `relation/Relation.v`: `hacq` deleted, `hghost K := hrel K`, the Q-Send
  conjunct above.
- `relation/MPClosure.v`: `hacq_keep`, `hacq_dom`, `hacq_refl`, `hacq_rl`
  deleted, `hghost_rl` is `hrel_rl`.
- `compat/Fusion.v`: `hacq_gren`, `hacq_hforget`, `hacq_mono`, `hifc_hacq`,
  `hshD_hacq`, `hacq_cup` deleted; `hghost_empty`, `hghost_refl`,
  `hghost_mono`, `hghost_fuse`, `hshD_hghost`, `hghost_dom`,
  `hghost_lookup_out`, `hifc_hghost`, `hghost_release`, `hghost_cup`
  shortened; `hghost_crit` release-only; the acquisition case of the fused
  message and two now unused assertions deleted.
- `compat/ConnectCross.v`: the acquisition case of `hnext_msg_cut` is one
  line, and four premises it no longer reads are gone (the credit bound,
  the dual points, the restriction of released ends, the staying duals),
  with `send_sigma_dom`.
- `compat/ConnectSteps.v`: `hacq_frame` deleted.
- `compat/HeldForms.v`: `hacq_full` and `hghost_full` deleted; `mq_send_u`
  follows Q-Send.
- `compat/PTermLF3.v`, `compat/ConnectExt.v`: the new conjunct.
- `lockfree/PAdequacy.v`: `hnext_of`, `hghost_keep`, `hghost_dom`
  shortened.
- `docs/explorer/map.json`: `create^D` removed from p-next, the Q-Send
  condition in p-obls reads `S ≐ Skip`, names and prose follow; check
  0 errors.

Line delta in `theories/`: +94 −385, net −291 over ten files (Fusion −156,
ConnectCross −47, HeldForms −40, MPClosure −21, ConnectSteps −14,
Relation −13, PAdequacy −4, the others within ±3). The map: +13 −19.

The paper still cites `hghost_full` and describes `hacq`
(`paper/4-relation.tex:331`, `paper/figures/proc-conds.tex:22, 88, 103`,
`paper/notation.tex:138`). I did not touch the paper.

Build. Remote incremental builds on ahumoa of `lockfree/PAdequacy.vo`,
`compat/ConnectCross.vo`, `HeldForms`, `PTermLF3`, `PTermLF4`,
`ConnectSteps`, `ConnectExt`, `ConnectLink`, `ConnectMsgM` and
`examples/ThunkWait.vo` with their dependencies, last run EXIT=0, no
error. `CheckAll.v` and the files outside these dependencies were not
built.

## 2. Stage B: release after every event

Not implemented. Analysis on paper, against the definitions of Stage A.

Making `cghost C ev := cpost C ev` only enlarges the choices of the prover,
because every clause that takes `hnext` is existential in Ξ' (`mq_tau`,
`mq_close`, `mq_select`, `mq_branch`, `mq_link`, `mq_discard`), and the
fundamental theorem can keep choosing `R = ∅`. It cannot break typing or
the fundamental theorem. It can break only the theorems that consume P:
adequacy and the closure lemmas.

G1 does not go through with release alone. Its round needs the ghost step
after the link to acquire `ech o2` again at fresh credit, which resets the
waiter's measure. Release removes entries; a channel that a thread waits on
cannot be released (`hk_redex`, `hk_restr` at the result), so the entry of
the waiter's partner is kept by every ghost step (`hghost_keep`) and its
credit only falls. The τ link case of `lf_fuel` (`lockfree/PAdequacy.v`)
would then need what the other τ cases already use, `hghost_keep` in place
of `hghost_empty`.

G2 does not go through either. Its p needs B's offer to acquire `c` with
`c⁺` at B. Without acquisition, the holder of `c⁺` can move from A to B only
by spawn or send, and P at p must already cover B's branch before A's
select (both offers are enabled), where B's next redex `recv c⁺` asks B to
hold `c⁺` (`hk_redex`). So every proof of p has B hold `c⁺` from the start
or never releases `c`, and q's fused step has a successor.

What a repair has to show is that two releases `R1`, `R2` after p's two
offers merge into one release `R1 ∪ R2` after q's synchronisation. They
commute with the second offer's own update except for one point: if B holds
a live end of a channel in `R1`, p's second offer need not lower it (it is
gone), but q's `hlow j` must, which needs credit at least 1. That credit is
available, because P at the predecessor also covers B's offer first, whose
`hlow` exists only if all of B's live ends have credit at least 1; the
fusion proofs would have to fetch it from that other clause. The other
sites that read the empty ghost step after an offer or link are mechanical
but many: `hghost_empty` after offers in `compat/ConnectMsgM.v` (12 sites),
`compat/ConnectLink.v` (3), `compat/ConnectExt.v` (2),
`examples/ThunkWait.v` (3), and in `compat/Fusion.v` `hnext_foclose`
(`hghost_fuse_off`), the link offers (≈4690, ≈4980), the offer cases
around 5330 to 5460, and the fused close and choice (≈6160 to 6440).

A release after an offer cannot make a pending redex lose its channel:
P-Held at the successor still asks `hk_redex`, so `redex_not_released` holds
as before, and a redex that appears right after an offer (a `send` on `c`
exposed by a receive) only forbids releasing `c` earlier, which is the
prover's choice.

Verdict for B: no counterexample, and no proof. I estimate the repair at
several hundred lines in Fusion and ConnectMsgM.

## 3. What else becomes removable

- The exception list (no ghost step after offers and links) would go only
  with B.
- `hpre` (`lockfree/PAdequacy.v:388`) stays. It renames entries of a
  channel name that is no longer in `q.1` (idle ends that `closedX`
  allows) when `new` reuses the name, which has nothing to do with
  acquisition.
- The `hforget` variants stay. They implement Connect's forgetting of cut
  channels and fusion's of fused ones, and drop idle ends; release-only
  makes `hghost_hforget` a one-liner but removes none of them.
- The credit conjunct of Q-Send on released sent ends could go if Q-Recv
  asked `mwf` only of live arrivals; not tried.
- `hopen` and the second case of `hlink` still acquire, at an offered send
  and at a link, but only interface ends that become visible to the
  environment, idle in the case of `hopen`. They are not ghost updates.

## 4. Does any program need acquisition

The fundamental theorem does not. Its P-Held map is always
`hforget C (tag i Θ)` for the typing environment Θ of the current term,
recomputed after each step from the typing of the reduct, whose ends are
those of the predecessor less the sent ones plus the created and received
ones. No step needs an entry for an existing channel that the predecessor
did not hold, and credits come back only by the reset at an action on the
end, which the type system charges for. In the code: every successor
construction in `compat/PTermLF*.v` used `hacq_refl`, and after Stage A it
builds.

A semantic program that would need it, argued on paper and not formalised:
A creates `(d, d‾)`, receives `n` on an interface end, sends `()` to B on a
restricted `f`, then acts `n` times on `c` and finally sends on `d`; B first
receives on `f` and then on `d‾`. The program is lock free. Until the send
on `f`, no thread acts on `d` or `d‾`, so the channel could be released and,
in the ghost step of the internal send on `f`, acquired again at credit
`n + 1` with `d` held by A. With release only, `d` must stay held from its
creation at a credit fixed before `n` is known, and its holder's actions
lower it: by A's `n` actions if A holds `d`, while B cannot hold `d` once it
waits on `d‾` (`waiter_not_holder`). So it is outside P after Stage A, and
outside the typable programs before and after.
