# Integration of the restriction branches, 2026-12-08

Branch integrate, from main 99ad7595. Four branches merged with `git merge --no-ff` in the order of the task. fix-relation stays unmerged, because its head carries no final note commit yet (its head is b17f9317, "readiness without RT-Value and RP-Done").

## Merges

1. fix-typing (8d3dd03c), merge 6b055d99. No conflict.
2. inv-misc (391d97dc), merge 8775b082. Two conflicts and one change by hand.
   - soup/LFCompose.v, the proof of `lf_connect_adequacy`. fix-typing drops the `sworld_wf` hypotheses and inv-misc drops the hypothesis that the cut holds no dual pair. The resolution drops both.
   - examples/LFClientServerSplit.v, the call of `lf_connect_adequacy`. The resolution drops the two `W_side_wf` goals of fix-typing and the dual-pair goal of inv-misc.
   - static/FundamentalProc.v, `soundness_ifc` of inv-misc. `ptyped_wf` now gives `wok` alone and `dmodels_exists` takes no `sworld_wf`, so the proof follows `soundness` of fix-typing. The change is part of the merge commit.
3. inv-lf-expr (445b0fd9), merge 0ffc7a2b. No conflict. `lf_main_typed` and `lf_main` now take `swf W` alone, and `sw_empty_ok` proves it, so LFLinkServer.v needs no change.
4. inv-order (d147c8d5), merge a13409ad. No conflict. One follow-up commit d433eeca adapts examples/ReplyPack.v to fix-typing.
   - `d_pack` lost its lower-bound premise (B2), so both packs in ReplyPack drop the goal `lbx_below_h`. The comments now say that E-Pack asks C_p at the witness and that this gives ℓ ≼ σ‾ there.
   - `slt_sem` and `gen_new_sem_of` take no `sworld_wf` (A2), so the two rejection proofs drop `proj1 sw_empty_ok`.

## Map

Commit 79dc50f1 adds three example blocks after ex-sinst. ex-link-server cites `ls_srv_typed`, `ls_gen_typed`, `ls_typed` and `ls_lock_free`. ex-reply-field cites `rf_dftyped` and `rf_deadlock_free`. ex-reply-pack cites the two typings, the two deadlock-freedom theorems, the two rejections `rp1_not_gen_new` and `rp1_not_new_ok`, `rp_pack_no_room`, `a1r_wf_new` and `r1_new_ok`. `soundness_ifc` already has its entry in th-sound from inv-misc. No branch adds a DeadBranch example. map.json merged without conflict in every step, and `sh docs/explorer/check.sh` reports 0 errors and 0 warnings after each merge and at the head.

## Builds

No build of this branch has finished, so nothing on integrate counts as checked in Rocq yet. Each source branch passed its own full build before the task.

- A full build (`-B`) of the state after merge 1 ran for about 40 minutes on the shared build host without an error and was stopped to save time, before compat/Fusion.v finished.
- An incremental build of the head 79dc50f1 started on the remote tree of that stopped build. It reused .vo files that the stopped build had compiled after the later merges changed their sources, because rsync keeps source modification times. That build was stopped and its result is void.
- The twelve theories files that changed after merge 1 were touched, and a third build of the head runs on host ahumoa with the log in ~/gv-builds/integrate-integrate/build.log. It has to finish with EXIT=0 and no `Error` line before any merge here counts as built.

The adaptations in merge 8775b082 and commit d433eeca are mechanical. Each one follows a signature change of fix-typing that the branch already applies at the other call sites.

## Print Assumptions

Not checked. CheckAll.v on the head prints the assumptions of `soundness_ifc`, `adequacy_ifc_gen`, the four LFLinkServer theorems and the eight ReplyField and ReplyPack theorems in addition to those of main. The third build has to report them closed, with the lock-free theorems at their existing excluded_middle and functional_choice hypotheses.
