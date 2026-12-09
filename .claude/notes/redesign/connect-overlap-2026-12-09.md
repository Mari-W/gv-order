# P-Connect checks only the shared constants, 2026-12-09

Branch connect-overlap, from integrate 881bbcc9. The author decided that P-Connect asks only the overlap of the two component worlds, and that ok(W₁ ⊔ W₂) no longer appears as a second definition.

## Rocq

static/Typing.v defines `wok_overlap N W1 W2` as `wok N (swrestrict W1 (swshared W1 W2) ⊔ swrestrict W2 (swshared W1 W2))`. `p_connect` asks `wok_overlap μ W1 W2` in place of `wok μ (W1 ⊔ W2)` and still concludes at `W1 ⊔ W2`. Three small lemmas sit next to it.

- `wok_overlap_join`, from `wok N (W1 ⊔ W2)` to `wok_overlap N W1 W2`.
- `wok_join_overlap`, from `wok N W1`, `wok N W2` and `wok_overlap N W1 W2` to `wok N (W1 ⊔ W2)`. Both follow from `wok_join_iff`.
- `p_connect_join`, P-Connect with the old join premise, for proofs that rebuild a derivation and know the join.

`ptyped_wf` keeps its statement. Its P-Connect case takes `wok W1` and `wok W2` from the two induction hypotheses and applies `wok_join_overlap`.

Users adapted.

- `p_connect_half` and `p_connect_iann` ask `wok_overlap`. `np_connect` of static/Embed.v asks `wok_overlap (Some tt) W1 W2`, so `nptyped_ptyped` passes the premise through unchanged.
- static/Hiding.v (`ptyped_ren`) and static/ConnectN.v (`pcomps_fold`) rebuild with `p_connect_join`. `ptyped_ren` gets the join from `ptyped_wf` of the two subderivations. static/ChanRen.v needs no change.
- static/Inversion.v, `ptyped_two` keeps its conclusion `wok N (W1 ⊔ W2)` and derives it by `wok_join_overlap`.
- The fundamental proofs (FundamentalProc.v, soup/LFTyped.v) never read the premise and need no change.
- Examples. Copycat.v proves the overlap directly by `cut_W_f_wok` and `cut_W_p_wok`, which drops two uses of `wok_join_iff`. LFClientServerSplit, LFSemSpin, LFClose, SharedRoots, NMonoPos, LFLink, Copycat (four more sites) and CopycatTwo discharge the overlap by `wok_overlap_join` from the join proof they had. The example lemmas `fwdp_expand2_N` and its corollaries in CopycatTwo.v and CopycatTwoN.v keep their hypothesis `wok (W1 ⊔ W2)`.

No main theorem changes its statement. `p_connect_n` and `connect_n_soundness` still ask `wok` of the join of all component worlds.

## Build

Full remote build of the branch head with `tools/remote/build.sh`, EXIT=0, 407 `Closed under the global context`, the count of integrate, no `Axioms:` line, no Admitted or Axiom in theories/.

## Map on this branch

P-Connect in p-typing asks $\mathsf{ok}(W_1|_S \sqcup W_2|_S)$. The note P-Connect.wf has the new title, signature, meaning and example, and a renamed deviation that cites `wok_overlap`, `swrestrict`, `swshared`, `ptyped_wf` and `wok_join_iff`. The w-ext caption and the note w.R7 call the join equivalence a lemma. check.sh reports 0 errors and 0 warnings.

## Presentation, branch letters-apply

Commit 470b3713 on letters-apply, from dd298f16.

- Map. w-ext keeps extension, growth and join. The restriction $W|_{A_0}$ and $A_0 = A_1 \cap A_2$ move into p-typing, next to the P-Connect premise $\mathsf{ok}(W_1|_{A_0} \sqcup W_2|_{A_0})$. The lemma w.R7 appears once, in th-sound, citing `ptyped_wf`, `wok_join_iff`, `acyc_join_iff` and `wf_join_iff`. P-Connect.wf has a deviation of kind simplified, which says that the Rocq rule asks the join and that both are equivalent by `wok_join_iff` and `ptyped_wf`. It stays until the merge with this branch. check.sh reports 0 errors and 0 warnings.
- Paper. fig:worlds loses the restriction and the lemma line. fig:process-typing gets the new premise and the restriction. def:worlds loses the two sentences on the restriction and the lemma. def:proc-judgment gets one item on the restriction. Lemma lem:wok-join (`wok_join_iff`, `ptyped_wf`) follows thm:fundamental-proc. paper/gen is regenerated. `make -C paper` builds without undefined references and `make -C paper check` passes.
- PAR lines that mention the join, left unchanged. 2-language.tex:69, 3-typing.tex:183 and 184, 4-relation.tex:158, 217, 230 and 397.
