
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
