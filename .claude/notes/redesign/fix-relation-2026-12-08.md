# Redundancies and asymmetries of the semantics and the relation

2026-12-08, branch fix-relation off main 99ad7595. Items C1, C2, C3 of
round2-C-2026-12-08.md, R16 of fable-review-2026-12-08.md and A1 of
round2-A-2026-12-08.md (all on branch round2-merge).

## 0. Verdict

C1 and R16 with C2 are done and built (commits c315edd2 and b17f9317).

A1 is done. P-Act-Close drops `ech o ∈ C`, so the three rules of two
threads ask nothing of $C$. P-Act-Link keeps its premise because it
separates the internal link from the offered one. The semantics loses a
premise and `partner_need` loses a case. The proofs grow by 9 lines net
(17 files, 93 in and 84 out), because six proofs now derive the
restriction from the invariants of the relation. LFValueDep.v gains the decided check
`free_ok`.

C3 is stopped. The uniform clauses exist only at the lock-free mode, and
the definitions they would replace are shared by both modes. The change
would split `mq_recv` and `mq_send` by mode and re-prove the 201 lines that use
`hlmax`, `fpred` and `hpay`. Section 1 has the details.

## 1. Details

### C3. The uniform receive and send clauses as definitions

Stopped. The change is a restructuring of the relation and no simplification.

`mq_recv` and `mq_send` (relation/Relation.v) are generic over the mode
`cm`. The deadlock-free instance (mode None) and the lock-free instance
(mode `Some N`) share them, and every user proof is generic as well
(Fusion.v at the send and receive cases, ConnectExt.v, MPClosure.v).
`mq_recv_u` and `mq_send_u` (compat/HeldForms.v) exist only at mode
`Some N`. `mq_send_uniform` also needs `hok`, the step and a positive
level. Making the uniform forms the definitions therefore means a
definition that cases on the mode. The None case keeps the present form
and the `Some N` case takes the uniform one. Every generic user then
splits on the mode and re-proves the lock-free case against the new
shape.

The uniform forms also read more than the present ones. They need
`hlow`, `hforget`, `hopen`, `mlow`, `mrestr`, `sent_duals` and
`ifc_recvN`, which live in Fusion.v and HeldForms.v downstream of
Relation.v. These would move into Relation.v.

The helpers are used widely. `hlmax`, `fpred` and `hpay` occur 123 times
in Fusion.v, 26 times in PTermLF3.v, 12 in ConnectExt.v, 9 in
ConnectCross.v, 6 in PTermLF.v and ThunkWait.v, and a few times in
MPClosure.v, the examples and PTermLF2.v. All of them would be re-proved.

The map and the paper already show the uniform clauses with the
equivalences as recorded deviations. The equivalences are proved, so the
presentation stays correct without the change.

### C1. O-Send asks spare once

Commit c315edd2. `mo_send` asked `fspare (mpen Ψ) (mctr Ψ) (dom ΨM)` at
mode `Some N` next to `mact o`, and `mact o` already implies it. The
conjunct is gone, and `fspare_union` of MRedex.v, which only served it, went
with it. 13 files, 27 lines in and 47 out.

### R16 and C2. Readiness without RT-Value and RP-Done

Commit b17f9317. A stable reducible term or process offers an end, so
readiness no longer needs a value case for terms (RT-Value) or a
terminated case for processes (RP-Done). The readiness lemmas of
Readiness.v, Bind.v, Connect.v, Rename.v and MBind.v lose those cases,
and the map drops the two rule blocks. 14 files, 81 lines in and 159 out.

### A1. P-Act-Close without the restricted-channel premise

P-Act-Close asked `ech o ∈ C`, and P-Act-Msg and P-Act-Choice asked
nothing. The cheaper direction drops the premise from P-Act-Close (and
from `ps_close` of the multiset view). For an unrestricted channel
$C \setminus \{\mathsf{chan}\,o\}$ leaves $C$ as it is. In a typed
process both ends of a channel are held inside only when the channel is
restricted, so typed processes take the same steps as before.

P-Act-Link keeps `ech o1 ∈ C`. A link is the action of one thread, and
its premise is what separates the internal link from the offered link of
P-Act-Session, which asks `subjs σ ## C`. Dropping it would let an
interface link rename the threads inside. So the uniform rule is about
the three rules of two threads, and none of them asks anything of $C$.

`partner_need` (lang/Safety.v) loses its close case, and the close case
of the progress proof no longer decides `ech o ∈ C`. `compat_enabled`
(soup/LFLocal.v) and both `compat_enabled'` (soup/LFAdequacy.v,
lockfree/PAdequacy.v) lose the hypothesis that a close acts on a
restricted channel. With it go the proofs of that hypothesis through
`held_closed`, `s_closed` and `closed_at` in the run lemmas of the two
adequacy files.

Six proofs read the premise and now derive it. `tau_close`
(compat/Fusion.v) gets `ech b ∈ Cp` from `pfree Σ`. Both ends are held
by threads of p, so one of them is restricted or Σ holds both, and
`pfree` excludes the second case. Two close cases in
compat/ConnectSteps.v (the interface lemma and `ev_offK_of`) get it from
`hk_both`, as their message and choice cases already did. The cross
close `tau_close12` of compat/ConnectMsgM.v gets the restriction in the
composite from the two offers. If the channel were free on both sides,
the end of the left thread lies in Σ1 or ΣC and the end of the right
thread in Σ2 or ΣD. ΣC and ΣD put the channel into the cut K, and Σ1
with Σ2 contradicts `cn_12`. `tau_close21` and the caller in
ConnectLink.v drop the argument. The examples LFFlagPair.v and
LFValueDep.v stated `ech o ∈ cl s` in the close case of `q_step`, and
the clause is gone. LFFlagPair never used it. LFValueDep reads it to
pick the synchronised branch of `trans_ok`, so `trans_ok` gains the
decided conjunct `free_ok`. It says that two threads close the two ends
of a channel only when the channel is restricted, and `trans_free` reads
it back. The other files only drop the premise from their inversion
patterns and from `eapply p_act_close`. The map blocks sem-proc,
P-Act-Msg and P-Act-Close say the same.

## 2. Changes, commits and builds

- c315edd2, C1. Full remote build before this session.
- b17f9317, R16 and C2. Full remote build before this session.
- A1, the commit after b17f9317. Full remote build on ahumoa with
  tools/remote/build.sh, exit 0, 390 `Print Assumptions` blocks closed
  under the global context, no axioms. docs/explorer/check.sh reports 0
  errors.
- C3, no commit.

The wip commit abc51e3e is replaced by the A1 commit and a notes commit.
