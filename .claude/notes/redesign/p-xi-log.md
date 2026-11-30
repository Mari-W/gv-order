
# P_Ξ (branch p-xi, from p-lf-v2 at abd356fc)

Design: .claude/notes/redesign/p-xi-design.md. Earlier history (D1–D22,
the run-based P_LF and its counterexamples) is in p-lf-v2-log.md.

## Checkpoint 0 (2026-11-29)

Removed from the build and the tree (they stay in p-lf-v2's history):
lockfree/OpenRun.v, OpenPolicy.v, RunsOf.v, RunsSeq.v, CStep.v, CRen.v,
CBack.v, CSplit.v, CCut.v, CMsg.v, CMsg2.v, CJinv.v, CComp.v, CPm.v, CKc.v,
CRun.v, CSide.v, CF2.v, CBounce.v, CDesc.v; soup/OpenInv.v, OpenRuns.v,
OpenOffer.v, OpenInit.v, OpenTau.v, OpenSend.v, OpenTerm.v,
OpenRunFacts.v, OLocal.v, OCriterion.v, OTermL1.v, OTermL2.v, SoupOffer.v,
SoupOfferMsg.v, LFOpenAdequacy.v, PLFConnect.v, PLFConnectR.v.
Kept: relation/ and compat/ at the stage-2 state, soup/OSoupStep.v,
OSoupSync.v, OSoupLink.v, PSoup.v, lockfree/Criterion.v and the closed-run
files. Full build green, lf_sems still the soup judgment, no Admitted or
Axiom.

## Stage 1 (in scratch RX, not yet in the tree)

Checkpoint 1 reached in scratch: relation/Relation.v over held ends (hok as
P-Held, hnext built from hdec, hlow, hmove, hown, hlinkok; hrecv for offered
receives; hready; MAP over configurations; mixfit, mlinked, mtau_env, mheld,
ctau, mhop, mext, mrecv_env deleted), relation/MPClosure.v (Pm_mono, Pm_down,
Pm_relabel; Pm_cle and mle deleted), Pm_none_rel, Prel_iff/ind/clauses/0 with
their statements. compat/Conv.v and Connect.v ported. The tree stays at
checkpoint 0 until stage 2 builds.

Design fixes:
- (X1) Prel stays the DF fixpoint on soups; §1.7's `Prel := ∀ q Ξ, …` is
  the theorem `Prel_pm` (under `p.1 ## chans_of Σ`). Counterexample to the
  definition: Σ = {c⁺ : End}, p = ({c}, {[+ EUnit +]}), T = ∗; no (q, Ξ) has
  `mproj (hifc {c} Ξ) = Σ`, so the §1.7 Prel holds vacuously while Prel_iff's
  right side asks V at Σ for ∗, which fails.
- (X2) Sent ends are held by the sender. Without it a cross-cut message of
  p1's thread i can carry an end Ξ1 gives to p1's thread k; the composite
  keeps it with k while p2 holds it at the receiver.
- (X3) The receiver's point after a message is its own point shifted, as in
  the soup's `ksync`.
- (X4) The interface equations of the clauses are kept at every mode; at
  Some N they follow from hnext and hok.
- (X5) An offered link of two interface ends only deletes; the renaming is
  the identity there.
- (X6) A spawn chooses the ends that go: `∃ M, (∀ e ∈ M, holds Ξ i e) ∧
  Ξ' = hown M j Ξ`. Counterexample to `hown (fends v)`: p2's thread B over
  {c‾} with a passive copy of p1's interface end e, `spawn (λ_. let _ = e in
  ()); send c‾ …`. After p1 links c with e, B holds e under the renamed entry
  of c‾, and the spawn hands e to the child, so B's own redex on e breaks
  `h_redex`. P-Term chooses M = fends v.
- (X7, to apply) Q-Recv asks that the receiver can pay its decrement:
  `cnt cm (λ _, ∃ Ξ1, hlow i {[o]} Ξ Ξ1)`. Counterexample: thread j holds a
  non-idle end at credit 0 and offers a receive; no decrement exists, so
  Q-Recv holds vacuously, but fused with a matching send (or across a cut)
  the internal sync needs that decrement and Q-Tau fails. E's fspare gives it
  at P-Term.

## Stage 2a in progress (scratch RX)

X7 applied. compat/Fusion.v ported with general D at mode Some N, every case
closed except the Q-Recv case `off_recv_some`. Prel_gfuse, Prel_fuse and
Prel_rename keep their statements and are closed. New: `Pm_cup`, P at mode
Some N is closed under raising credits within tickets; a self-close or a
self-choice of the fused configuration fixes one decrement while p chooses
one per level, so q takes the largest (`hlmax`) and `Pm_cup` lifts each
level's choice to it.

- (X8) A moved idle end stays within its tickets: in `hmove` and
  `hsend_out`, `idle en.1.1 ∨ flt a' en.2.1` becomes `(idle en.1.1 ∧ fle a'
  en.2.2) ∨ flt a' en.2.1`. Counterexample: thread i sends an idle end
  e : Skip with entry (1,1) as payload of type `TSess Skip x 5 1`. V forces
  Ψout's credit ≥ 5 > 1, which the old clause allowed for an idle end, the
  receiver's Q-Recv asks `mwf Ψin` and is vacuous for every input V accepts,
  and in the fused or connected configuration the receiver holds e with
  credit ≤ 1 by hk_cap and nothing about its continuation is known.

Checkpoint 2a (scratch RX): compat/Fusion.v closed, one lemma `off_recv` for
Q-Recv at every mode (D' = D ∪ RB, p's held ends from the pullback of q's
decrement, the renaming equals q's held ends exactly). Stage 2b in
progress: ConnectCtx (composite `qconn`, `hconn` with the cut pairs under
`mpair`), ConnectSteps, ConnectMsgM, ConnectCross (the receiver takes the
sender's lowered entries, its decrement is X7's), ConnectTau (`hok_comp`,
`hready_comp`) compile; ConnectP compiles against a temporary stub for
`pc_clauses`. Open: the non-local links (ConnectLink), `tau_all`, the
composite's offers (ConnectExt, ConnectExtMsg), `pc_clauses`, then PTerm.

## Checkpoint 2 (2026-11-30, in the tree at e8c73af7)

The scratch copies were lost in a restart, but the tree at e8c73af7 holds
the whole of stage 2. A forced rebuild from relation/Relation.v (16 min,
-j10) is green through CheckAll, with no Admitted, Axiom or Parameter.
ConnectLink.v (`tau_all`), ConnectExt.v and ConnectExtMsg.v (the offers of
the composite and `pc_clauses`, no stub left), ConnectP.v (`sem_pm_connect`
on Ξ1 ∪ Ξ2 at every mode, `sem_p_connect` with its statement) and PTerm.v
(`sem_p_term` with its statement and `sem_pm_term` at mode None) compile.
Checkpoints 2a, 2b and 2c hold. `lf_sems` is still the soup judgment, and
soup/PSoup.v is out of the build (it read P at the old interface).
