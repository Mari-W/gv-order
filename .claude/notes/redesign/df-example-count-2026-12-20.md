# DF examples a certificate checker could take over (count for R6.2, 2026-12-20)

Of the 62 deadlock-free results in `theories/examples/`, 30 concern a closed configuration with a finite reachable state space and so are checker candidates (class a), none needs the program logic (class b), 11 are typings that a decision procedure should compute (class c), and 21 are rejections, general lemmas or typings over infinite constraint families (class d); two static counterexamples are counted apart. The 30 checker candidates take 3631 code lines now and would take about 860 lines with a generic checker, which itself costs once, by the generic part of `LFFlagPair.v`, roughly 700 lines for one mode and perhaps 1000 to 1500 for both. The saving is real only for 3 of the 30, the semantic proofs of `SemBranch.v` and `TreeTopo.v` (389 lines, about 67 left). The other 27 are typing examples whose deadlock freedom is a three-line corollary of `soundness`, so a checker proves the same conclusion but not the typing, which is the point of these files; if the typing stays, it goes to class c and the checker adds lines rather than removing them. For the lock-free side the picture is the opposite: 11 checker candidates take 2843 lines, 1853 of them in the two hand-written checkers `LFFlagPair.v` and `LFValueDep.v`, and about 290 would remain. Classes c and d hold 2062 and 3153 DF lines, and 1514 and 2827 LF lines.

Lines are code lines, without comments, blank lines and imports, counted by stripping `(* … *)`. A file with several results is split at its section headers, and shared setup is charged to the row that states it first. `Tools.v` (233), `Tools2.v` (86) and `LFTools.v` (162) are not examples and are left out. All 69 files sum to 16683 code lines, which the rows below cover.

The estimate assumes a checker that enumerates the reachable states itself, computes the successor of each held-end map (deterministic under R3.4) and checks a ranked world by computation. The certificate is then the initial map, the points of each creation and a rank on points. Per example I count the program term (already written), about 8 lines for the rank, 2 lines per end (3 in the lock-free mode, for credits and tickets) and 5 lines for the theorem. If the certificate must list every state's map explicitly, as `fp_xl` does, add about 2 lines per end.

## Table

Closed means the configuration has no interface. Finite means finitely many reachable states, including the points and counters the map records; a loop whose points move on each round is infinite in this sense although its terms repeat.

### Deadlock freedom

| file:line | result | kind | closed | finite | now | class | est. | reason |
|---|---|---|---|---|---|---|---|---|
| BitProgram.v:141 | bit_deadlock_free (typing :73) | typing + soundness | yes | yes | 95 | a | 35 | three channels, no recursion |
| Cycle.v:84 | cy_deadlock_free | typing + soundness | yes | yes | 56 | a | 25 | two channels |
| ChoiceLoop.v:164 | ch_deadlock_free | typing + soundness | yes | yes | 118 | a | 26 | recursion bounded by the sender's two rounds |
| SessPoly.v:191 | po_deadlock_free | typing + soundness | yes | yes | 128 | a | 25 | one channel |
| TreeSer.v:228 | tr_deadlock_free | typing + soundness | yes | yes | 157 | a | 26 | recursion bounded by a fixed tree |
| FactoryEx.v:203 | fx_deadlock_free | typing + soundness | yes | yes | 150 | a | 32 | boxes are not recursive |
| FreshBetween.v:169 | fb_deadlock_free | typing + soundness | yes | yes | 127 | a | 34 | one box call |
| FreshMany.v:209 | fm_deadlock_free | typing + soundness | yes | yes | 160 | a | 40 | one box call |
| FreshManyFin.v:175 | fmf_deadlock_free | typing + soundness | yes | yes | 137 | a | 0 | same term as FreshMany, one checker run covers both |
| MilnerSched.v:185 | ms_deadlock_free | typing + soundness | yes | yes | 129 | a | 55 | six channels, seven threads |
| MilnerBases.v:214 | mb_deadlock_free | typing + soundness | yes | yes | 142 | a | 45 | different creations, same agents |
| PointReuse.v:128 | pr_deadlock_free | typing + soundness | yes | yes | 88 | a | 26 | two rounds |
| PolyClosure.v:148 | pc_deadlock_free | typing + soundness | yes | yes | 97 | a | 26 | two channels |
| ReplyField.v:159 | rf_deadlock_free | typing + soundness | yes | yes | 99 | a | 29 | two channels |
| ReplyPack.v:301 | rp1_deadlock_free | typing + soundness | yes | yes | 203 | a | 29 | lines 1–306 |
| ReplyPack.v:459 | rp2_deadlock_free | typing + soundness | yes | yes | 143 | a | 0 | same term as rp1 |
| GenNew.v:213 | tu_deadlock_free | typing + soundness | yes | yes | 149 | a | 33 | three channels |
| GenNew.v:352 | te_deadlock_free | typing + soundness | yes | yes | 112 | a | 37 | four channels |
| ForkJoin.v:218 | fj_deadlock_free | typing + soundness | yes | yes | 148 | a | 35 | one round, worker not recursive |
| Copycat.v:487 | fwd_config_deadlock_free | process typing + soundness | yes | yes | 68 | a | 29 | the forwarder typing is the c row below |
| Copycat.v:1037 | fwdh_config_deadlock_free | process typing + soundness | yes | yes | 189 | a | 33 | one creation inside the forwarder |
| CopycatTwo.v:428 | fwdp_expand2_example | instance of the expansion | yes | yes | 37 | a | 25 | now an instance of the general lemma |
| FlagPair.v:650 | fp_deadlock_free (typing :627) | typing + soundness | yes | yes | 316 | a | 48 | lines 276–655, four channels |
| SemBranch.v:411 | sb_deadlock_free (sb_thread_E :231) | semantic, E by hand | yes | yes | 204 | a | 32 | dead arm; the file also exports shared worlds |
| SemBranch.v:417 | sbv_deadlock_free | semantic, E by hand | yes | yes | 50 | a | 10 | variant of sb |
| TreeTopo.v:205 | tt_deadlock_free | semantic, E by hand | yes | yes | 135 | a | 25 | three threads |
| Ring.v:321 | ring_df, ring_typed | n-ary P-Connect | yes | yes | 22 | a | 30 | now reuses the components of the file |
| SharedRoots.v:322 | opposite_df | P-Connect + soundness | yes | yes | 30 | a | 38 | now reuses the components of the file |
| LFSemSpin.v:445 | sp_deadlock_free (sp_df_typed :421) | typing at N = ∞ | yes | yes | 126 | a | 24 | lines 304–451 |
| LFClose.v:78 | cl_deadlock_free | typing + soundness | yes | yes | 16 | a | 10 | one channel |
| ClientServer.v:310 | cs_deadlock_free, cs_dftyped | typing | yes | no | 239 | c | – | loop, points rise each round; one-parameter template |
| ForkJoinFin.v:228 | fjrf (wkrf) | typing | yes | no | 163 | c | – | unbounded spawning, finite constraints |
| ForkJoinFin.v:399 | fctf | typing | yes | no | 149 | c | – | as above |
| ForkJoinFin.v:609 | fibf | typing | yes | no | 186 | c | – | as above |
| BoxInsideFin.v:135 | fjrf_in_dftyped | typing | yes | no | 125 | c | – | the worker as a plain box |
| GrowRingFin.v:371 | rgf_deadlock_free | typing | yes | no | 269 | c | – | the ring grows forever |
| RxChainFin.v:270 | rcf_deadlock_free | typing | yes | no | 198 | c | – | unbounded spawning |
| Copycat.v:78, :267 | fwd_dftyped, fwd_term | typing of an open thread | no | yes | 191 | c | – | under five given facts |
| Copycat.v:797 | fwdh_term | typing of an open thread | no | yes | 140 | c | – | higher-order payload |
| SemBranch.v:643 | sbv_df_typed | typing | yes | yes | 126 | c | – | the point is that the static system types it |
| InferEx.v:238, :298 | rf_infer, mb_infer | inference run | yes | yes | 276 | c | – | already by computation |
| GenNew.v:358 | tu/te_rejected_wf_new | rejection | – | – | 23 | d | – | statement over all constraints |
| ForkJoin.v:559 | fjr_deadlock_free | typing | yes | no | 252 | d | – | infinite hypothesis family, dropped by R5.1 for ForkJoinFin |
| ForkJoin.v:835 | fct_deadlock_free | typing | yes | no | 219 | d | – | as above |
| ForkJoin.v:1137 | fib_deadlock_free | typing | yes | no | 242 | d | – | as above |
| ForkJoin.v:1140 | fj_wait_needs | general lemma | – | – | 15 | d | – | over every typing |
| BoxInside.v:195 | fjr_in_dftyped | typing | yes | no | 148 | d | – | infinite family, superseded by BoxInsideFin |
| GrowRing.v:331 | rg_deadlock_free | typing | yes | no | 247 | d | – | infinite family, superseded by GrowRingFin |
| RxChain.v:346 | rc_deadlock_free | typing | yes | no | 256 | d | – | infinite family, superseded by RxChainFin |
| Copycat.v:389 | fwd_expand | identity expansion | no | – | 104 | d | – | quantifies over the partner process |
| Copycat.v:565 | ring_rejected | rejection | – | – | 111 | d | – | no world, bound or type |
| Copycat.v:1089–1422 | fb_dftyped, fwdp_term, fwdp_expand, fwdp_sem | schema | no | – | 329 | d | – | induction over all first-order protocols |
| CopycatTwo.v:365, :380 | fwdp_expand2(_N, _df) | two-sided expansion | no | – | 292 | d | – | quantifies over P and Q |
| FlagPair.v:117 | fp_unrealizable, fp_gate, fp_case_E | rejection | – | – | 75 | d | – | no ranked world |
| FlagPair.v:135–275 | ptyped_threads | general lemma | – | – | 100 | d | – | over every derivation |
| SemBranch.v:318–356 | constraint of the dead arm | rejection | – | – | 23 | d | – | static rejection of sb |
| SemBranch.v:423–542 | what close a; close b asks | general lemma | – | – | 96 | d | – | over every typing |
| Ring.v:247, :198, :239 | ring_rejected, ring_cyclic, ring_not_df | rejection | yes | yes | 178 | d | – | includes the shared components; ring_not_df could be computed |
| Ring.v:285, :292 | cyc2_not_df, cyc2_rejected | rejection | yes | yes | 32 | d | – | as above |
| SharedRoots.v:217 | shared_compose, fact_needs_zero | composition of worlds | yes | yes | 155 | d | – | the statement is about worlds, not the run |
| SharedRoots.v:284 | opposite_clash | rejection | – | – | 43 | d | – | cyclic join |
| BranchExt.v:311 | bx_rejected, bx_not_E | rejection of a rule variant | – | – | 213 | d | – | per-branch worlds at E-Case |

Static counterexamples, mode-independent, class d: `LetVarCounter.v:151` let_var_counter (127 lines) and `SinstStuck.v:62, :81` typed_sinst_false, ss_var_guard (45 lines).

### Lock freedom

| file:line | result | kind | closed | finite | now | class | est. | reason |
|---|---|---|---|---|---|---|---|---|
| LFClose.v:83 | cl_lock_free | typing + lf_soundness | yes | yes | 47 | a | 10 | one channel |
| LFCycle.v:58 | cy_lock_free | typing + lf_soundness | yes | yes | 50 | a | 25 | two channels |
| LFFactoryEx.v:170 | fx_lock_free | typing + lf_soundness | yes | yes | 145 | a | 25 | two channels |
| LFFreshBetween.v:133 | fb_lock_free | typing + lf_soundness | yes | yes | 115 | a | 31 | three channels |
| LFFreshMany.v:169 | fm_lock_free | typing + lf_soundness | yes | yes | 149 | a | 31 | three channels |
| LFFreshManyFin.v:159 | fmf_lock_free | typing + lf_soundness | yes | yes | 144 | a | 0 | same term and counters as LFFreshMany |
| LFReplyPack.v:161 | rp1_lock_free | typing + lf_soundness | yes | yes | 136 | a | 25 | two channels |
| LFLink.v:177 | lk_closed_lock_free | typing + lf_soundness | yes | yes | 99 | a | 28 | link |
| LFSemSpin.v:166 | sp_lock_free (sp_thread_E :106) | semantic, E by hand | yes | yes | 105 | a | 20 | dead arm that spins |
| LFFlagPair.v:1005 | fp_closed_lock_free | hand-written checker in P | yes | yes | 804 | a | 45 | 29 states |
| LFValueDep.v:1261 | vd_P | hand-written checker in P | no | yes | 1049 | a | 50 | one interface end, 54 states |
| LFClientServer.v:200 | cs_lock_free | typing | yes | no | 174 | c | – | loop, points rise |
| LFClientServerSplit.v:208 | cs_split_lock_free | typing + composition | yes | no | 212 | c | – | as above |
| LFController.v:352 | ctl_lock_free | typing | yes | no | 276 | c | – | as above |
| LFDiscard.v:61 | dis_lock_free | typing | yes | no | 42 | c | – | contains the client and server loop |
| LFGrowRingFin.v:257 | rgf_lock_free | typing | yes | no | 210 | c | – | the ring grows forever |
| LFLinkServer.v:315 | ls_lock_free | typing | yes | no | 231 | c | – | a new channel each round |
| LFLink.v:40, :32 | lk_typed, lk_new, lk_ok | typing of an open thread | no | yes | 35 | c | – | at every N |
| NMonoPos.v:146, :166 | nm_compose_typed, nm_compose_sem | typing + fundamental | no | yes | 117 | c | – | at every N and bound |
| Forwarder.v:91 | fw_typed, fw_ptyped | typing of an open thread | no | yes | 87 | c | – | at every bound |
| GuardEx.v:67–95 | pn_fix, div_box, cx_box typed | typing | no | – | 49 | c | – | boxes without ends |
| ReplyPack.v:706 | r1_new_ok | constraint check | – | – | 81 | c | – | (gen-new) on finite facts |
| LFGrowRing.v:199 | rg_lock_free | typing | yes | no | 163 | d | – | infinite family, superseded by LFGrowRingFin |
| Rejects.v:134–154 | rx-relink | rejection | – | – | 103 | d | – | at every finite N |
| Rejects.v:293, :296 | rx-postpone | rejection | – | – | 105 | d | – | as above |
| Rejects.v:556, :559 | rx-delegate | rejection | – | – | 218 | d | – | as above |
| Rejects.v:663, :666 | guard-pos | rejection | – | – | 81 | d | – | as above |
| Descent.v:1–1467 | descent, prop7 and setup | general lemma | – | – | 1199 | d | – | Proposition 7 |
| Descent.v:1684, :1705 | rx_chain_rejected | rejection | – | – | 177 | d | – | from prop7 |
| Descent.v:1764, :1786 | fjr_lf_rejected | rejection | – | – | 64 | d | – | from prop7 |
| ThunkWait.v:134, :194 | tw_thread_rejected, tw_rejected | rejection | – | – | 167 | d | – | over a family of thunks |
| ThunkWait.v:394 | tw_sem_rejected | semantic rejection | – | – | 208 | d | – | at payload cost ∞ |
| LFSemSpin.v:243–292 | sp_rejected | rejection | – | – | 108 | d | – | by counting |
| CopycatTwoN.v:134, :150 | fwdp_expand2_fin, _lf | two-sided expansion | no | – | 130 | d | – | at every N ≥ 4 |
| ReplyPack.v:562 | rp1_not_new_ok | rejection | – | – | 93 | d | – | constraint fails (gen-new) |
| GuardEx.v:122 | spawn_loop_rejected | rejection | – | – | 11 | d | – | by aging |

## Cases I was unsure about

The typing examples in class a are counted there because their run is closed and finite, as R6.2 asks, but for 27 of the 30 DF rows the file exists to show that the static system accepts the program. A checker proves deadlock freedom without proving the typing, so the estimate of 860 lines holds only if those typings are dropped. If they are kept and computed by the algorithmic checker, they belong in class c, the DF corollary stays three lines, and the certificate checker has nothing to save there. Only `SemBranch.v` (two results) and `TreeTopo.v` are semantic proofs that the checker would replace outright.

Every closed program in class a except the configurations of `Copycat.v`, `Ring.v`, `SharedRoots.v` and `LFClose.v` starts with `new` in main. The existing checkers start after the creations, because P_Ξ has no lemma that renames a channel (`vd_prefix` in `LFValueDep.v`). A generic checker that starts at main needs that renaming lemma once, and the estimate assumes it.

The client and server loop (`ClientServer.v`, and `LFClientServer.v`, `LFClientServerSplit.v`, `LFController.v`, `LFDiscard.v` on the LF side) repeats its terms, but each round moves both ends to the next point, so the maps are unbounded. A checker that accepts a state up to a uniform shift of points, under a world that is closed under the shift, would take these five as well. I put them in class c, where their typing goes anyway.

`LFValueDep.v` has one interface end and is therefore not closed, which by the definition puts it in class b. Its proof is already a certificate check that handles the offered receive and close on that end, so I put it in class a, assuming the generic checker reads offered actions as `LFValueDep.v` does.

The rows with estimate 0 (`FreshManyFin.v`, the second variant of `ReplyPack.v`, `LFFreshManyFin.v`) retype a program that another row already covers, so one checker run serves both. For `Ring.v` and `SharedRoots.v` the estimate exceeds the current count, because the current proofs reuse components that the rejection rows of the same file set up.

The recursive examples with infinite hypothesis families (`ForkJoin.v` recursive workers, `BoxInside.v`, `GrowRing.v`, `RxChain.v`, `LFGrowRing.v`) are in class d because R5.1 keeps only finite facts and one-parameter templates, and each has a finite retyping in class c. If the rewrite keeps them, no decision procedure covers them and they need a hand derivation.

`ring_not_df` and `cyc2_not_df` in `Ring.v` reach a stuck state, which could be shown by computation, but the checker proves only positive results, so they stay with the rejections.

The estimates per example are rough, within a factor of two, and the cost of the checker is a guess from the generic part of `LFFlagPair.v`, about 700 of its 804 lines, which a checker for both modes and for creations would exceed.
