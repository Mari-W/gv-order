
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

## Stage 3 in progress

- (X9) P-Held reads the redexes of the holders. Two new fields of `hok`,
  both stated through step labels:
  `hk_kind`, a session step of thread s on o has the kind of the protocol
  of o's entry (`skind σ S`: a send on `!ξ(U).S`, a receive on `?ξ(U).S`,
  a close on End, a selection on ⊕, a branch on &, a link on anything);
  `hk_busy`, a thread holding a non-idle end has a step.
  Counterexample to plf_adequacy without them (mechanised by a helper,
  `plf_adequacy_counterexample`, Print Assumptions closed):
  q = ({c}, 0 ↦ recv c⁺, 1 ↦ recv c⁻, 2 ↦ Ω) with Ω a force loop holding
  nothing, Ξ = c⁺ ↦ (0, End_x^{1,1}), c⁻ ↦ (1, End_{x‾}^{1,1}), N = 2. q is
  never stable, so P-Ready asks nothing, `hready` is vacuous (each waiter
  holds only its redex end), `hok` holds, and Q-Tau of the force returns to
  q with Ξ' = Ξ. The run forcing Ω forever is weakly fair and threads 0 and
  1 never fire. A second variant replaces thread 1 by ∗ holding c⁻. With
  the fields, the holder of the dual end of a waited-on end steps
  (`hk_busy`, the end is non-idle by `hk_kind` and `hk_dual`), and a
  session step of the holder on that dual end fits the waiter's
  (`hk_kind` on both ends, `hk_dual`), which is §1.9's HLP. In the soup
  both facts came from E of each thread (`s_holder_act`, `s_compat`).
  Preservation: `hok_rl` (relabel), `hok_cup` and `hok_q` (Fusion, through
  `sess_back` and `crel_busy`), `hok_comp` (ConnectTau). P-Term gets them
  from E (the step obligations of E name the protocol, and a value at ∗
  or at a primitive type holds no end).
- (X10) At an offered receive the receiver, not the environment, fixes
  its decrement. `hrecv` asks `Ξ1 = hlmax i {[o]} Ξ`, one unit off each
  other non-idle end of the receiver (`fpred`, `hlmax`, `hpay` moved from
  compat/Fusion.v to relation/Relation.v). Counterexample to Q-Recv's
  `∀ Ξ'` over every `hlow`: one thread at N = 4 over o : (?∗.?∗.End)_x^{2,2}
  and e : End_y^{2,2}, R with x, x⁺ ≺ y‾, running `recv o; recv o; close e;
  close o`. E accepts it (e goes 2, 1, 0, then `close e` needs only o ≥ 1).
  Q-Recv of the first receive had to hold at the Ξ' with e at credit 0
  (2 → 0 is a strict decrease), where the second receive's X7 conjunct asks
  e to drop below 0. Mechanised by a helper (compat/PTermLFCex.v, out of
  the build: `hlow_stuck`, `Pm_recv_stuck`, `hrecv_drop`). No generality is
  lost: P at mode Some N is closed under raising credits within tickets
  (`Pm_cup`), so the exact unit drop is the best choice of every receiver,
  and it is E's `mtick` and the soup's `ktick`. The sites: `hrecv_rl`
  (`hlmax_rl`), `hrecv_cup_back` (`hcup_hlmax`), Fusion's `off_recv`
  (`hlmax_gren`), ConnectExt's `off_recv` (the composite's `hlmax` restricts
  to the side's), ConnectCross (the receiver's decrement is `hlmax`, X7's
  witness gives `hpay`).
- lockfree/PAdequacy.v (950 lines, helper): `plf_adequacy` and
  `plf_thread_progress` with EM and FC as section hypotheses, Print
  Assumptions closed. Criterion.v unchanged. `closed_next` keeps the
  interface empty along a closed run, `PX_step` picks (W', Ξ') for every
  level by `exist_prop`, `PX_acc` gives no free divergence from `Pm_ind`,
  `ssub_compat` is the ssub form of `sdual_compat`. No design problem
  beyond X9. Full build green with X9 and X10 (2026-11-30).

## Checkpoint 3 (2026-11-30)

- compat/PTermLF.v … PTermLF5.v (1147 lines, helper): `sem_pm_term_lf`
  (any κ, thread id and world, `Em` at level n ⟹ `Pm` at mode Some N at
  level n) and `pm_term_lf` (the premises of P-Term plus `pfree Σ` ⟹ a
  lifting and held ends in P at every level). Changed against the design:
  P-Term goes per thread, the stage-2 None proof plus the cnt clauses,
  with a spawn through `sem_pm_connect` at mode Some N, not through the
  soup (§1.11). The soup ticks idle ends while `hdec` keeps them, so P is
  proved at E's environment and raised by `Pm_cup` (`hcup_tick`).
  soup/PSoup.v deleted.
- soup/LFCompose.v: `lf_semx N η R Σ p T := ∃ q Ξ, erase q = p ∧ hifc q.1 Ξ
  = tkmenv (tenv_ofk η Σ) ∧ ∀ n, Pm live (Some (Some N)) n R Ξ T q`,
  `lf_sems` at every ranked model of W. `lf_p_connect` (statement kept)
  reads both sides at the one ranked world, shifts the second side's
  thread names (`rlb_tshift`, `Pm_relabel`), and composes with
  `sem_pm_connect` (`comp_ifc`, `comp_hcut`). `lf_p_term_gen` and
  `lf_p_term` gain `pfree Σ` (approved), `lf_sems_adequacy` and
  `lf_connect_adequacy` (statements kept) go through `plf_adequacy`.
  `lf_fundamental`, `lf_soundness` and every `*_lock_free` keep their
  statements. The soup lemmas `lf_soup_connect`, `lf_soup_term` and
  soup/LFAdequacy.v stay as closed results.
- Full build green, CheckAll 316 of 316 `Print Assumptions` closed, EM and
  FC only as explicit hypotheses of the adequacy results. No Admitted,
  Axiom or Parameter.

## Checkpoint 4 (2026-11-30)

- examples/LFFlagPair.v (974 lines, helper): closed FlagPair (A and B
  branch on a flag that a third thread S sends, both channels f1, f2 and
  a, b restricted) is in P_Ξ (`fp_closed_P`, 29 reachable states checked
  by `vm_compute`) and lock free (`fp_closed_lock_free` by
  `plf_adequacy`). N = 6, not 4 as §6 guessed: A acts three times before
  b (recv f1‾, close f1‾, close a), so b needs credit 3, and `hk_tsum`
  asks 3 + 3 ≤ N. Outside E by `fp_unrealizable`.
- Paper (helper): figures/proc-obl.tex and proc-conds.tex shade P_Ξ
  (held ends after an event, P-Held, per-thread readiness, one Q-Link,
  Q-Recv with the exact decrement); Q-Link-Mixed, hop and mixfit gone.
  4-relation.tex def:lf-rel, def:lf-judgment and the measure sentence of
  the adequacy item (formal parts only, no `% PAR:` line touched).
  notation.tex macros. Paper builds clean, PDF copied to the main
  checkout.
- Map (helper): p-rel, p-obls rewritten, blocks p-held and p-next replace
  `soup`, sj-all, th-compose, th-adeq and notes updated. check.sh 0
  errors (1 old warning). page-test 15 of 16, the failing overflow check
  fails identically on the map before the change (an LF example block at
  320 and 390 px).
- Open for the author: def:runs in §2 still says the relations do not
  read thread names, which P_Ξ now does (left, not in the LF subsection).

## Clean-up of P_Ξ (branch p-xi-clean off main 3f8b50a9, 2026-11-30)

The author listed seven complaints about the presentation of P_Ξ. The
Rocq definitions in relation/Relation.v are unchanged, because hnext,
hlow, hmove and mq_recv are destructed at 54 sites in compat/, lockfree/
and examples/. The compact form of the paper is proved equal to them in
a new leaf file, compat/HeldForms.v (CheckAll prints its 12 theorems).

- (C1) One environment. The paper's P is over Ξ alone, with Σ := Ξ ∖ C
  its interface. The deadlock-free instance reads Ξ only through Σ
  (Pm_none_rel), so there Ξ = Σ. Rocq P was already over Ξ alone (MAP cm
  W Ξ T q). The interface equations X4 stay in the Rocq clauses. They are
  the whole content of the clauses at mode None, and the compat proofs
  are generic over the mode, so they are not definitional. At mode Some
  N they hold of the update. ifc_close, ifc_choice and ifc_link prove it
  for a close, a choice and a link, recv_ifc for a receive. For a send it
  is recorded in the map and not proved (it needs the restricted entries
  through hk_restr and the sent channels through istep).
- (C2) The held ends after an event. The paper keeps the principles. A
  force lowers the live ends of its thread, a spawn hands t:Θ to the
  child, a creation adds both ends, a link and an action update Ξ as
  their obligation does, and a message is the update of the sender
  followed by that of the receiver. hnext_msg, hnext_choice and
  hnext_close_msg prove the message cases of hnext equal to the offered
  update of the sender composed with that of the receiver (hrecv_by for
  a receive, i ≠ j). hlow_minus and hlow_minus_back prove the payment on
  Ξ ∖ o equal to hlow with o exempt. The map block p-next keeps the full
  one-sided table as formulas, the paper body has the four-line form.
- (X11) Skip ends keep a credit. The attempt "Skip ends carry no credit"
  fails. Counterexample. V reads the credit at every session type
  (Vm_sess_iff, `fle a fm.1`), Skip included, so P-Stop at a value e
  with T = Skip_x^{2,3} asks a credit of at least 2 for e. An entry
  without a credit cannot state it. The same holds for a payload at a
  Skip type, and the X8 bound lets a moved Skip end take any credit up
  to its tickets, which such a payload may need. Credit ∞ for Skip ends
  was also tried. It makes the decrement uniform (fpred ∞ = ∞, flt ∞ ∞),
  but hk_cap's a ≤ m ≤ N, hready and mwf then need the same exemption,
  and P-Stop's V would accept any annotation. Closest clean form, now in
  the paper and the map. One predicate live S := ¬ idle S, used in the
  payment Ξ' ≤ Ξ −_t 1, in ready^Ξ and in P-Held's step condition. X8's
  `(idle ∧ a' ≤ m) ∨ a' < a` becomes `a' ≤ m ∧ (live S ⇒ a' < a)`, the
  moved-end relation Θ' ≤ Θ − 1, equal under hk_cap's a ≤ m
  (hsend_out_iff, hmove_iff). spare_t is gone with C4.
- (C4) Q-Recv. The receiver's update Ξ_0 = Ξ'[o ↦ t:S_{x⁺}^{m,m}] with
  Ξ' ≤ (Ξ ∖ o) −_t 1 is named once, before the arrivals, as in every
  other obligation. mq_recv_uniform proves Rocq's mq_recv at mode Some N
  (X7 conjunct, ∀ over arrivals with the exact hlmax of X10, interface
  equation, recv_ok, mrecv_ok, mwf, cap) equal to mq_recv_u (∃ one hlow,
  ∀ arrivals, one condition recv_okN on the whole of Ξ_0), under hok. X10's
  counterexample was against a ∀ over every decrement, and with the ∃
  first the receiver chooses. The two agree by Pm_cup. The arrival
  conditions are one shaded part of matches, matches_N, and pair_N is
  gone. iface is gone, P reads its interface. closed reads Ξ_0, equal by
  recv_back_whole.
- (C5) EM. Print Assumptions, lf_p_term_gen closed with no EM argument,
  lf_p_term closed with EM as an explicit argument. EM is used. lf_p_term
  calls lf_thread, which builds `wfit (Some N) R` for typed_msem, and
  wfit (static/Fundamental.v) is `wstrict W ∨ (wranked W ∧ is_Some N ∧
  excluded_middle)`. So the term fundamental theorem at a ranked world
  needs EM, thm:lf-compose (1), whose premises are those of P-Term with
  the typing derivation, needs it, and its text matches the Rocq. The
  design's "EM and FC appear in the adequacy theorems only" is wrong for
  EM. The semantic P-Term, lf_p_term_gen, needs neither.
- (C6) Definitions in fig:proc-conds. New, one line each, live, t:Θ,
  Ξ' ≤ Ξ −_t 1, Θ' ≤ Θ − 1. Gone, Ξ_t, Ξ|_M, Ξ[t:Θ], next_ℓ, spare_t,
  pair_N, iface, δ. notation.tex drops \pairok, \nextS, \hgive, \iface,
  \hdec takes one argument, \live is new.
- (C7) Odd conditions. Removed from the presentation and proved equal,
  X7 and X10 (C4), X8's disjunct (X11), the interface equations X4 for
  close, choice, link and receive (C1), Q-Link's two dualities (lfalt,
  ssub_dual_sdual). Kept with a reason. The Skip exemption (X11). The
  link exemption of ready^Ξ (E-Link has no point premise, D18). hk_kind
  and hk_busy (X9). The spawn's chosen set of ends (X6). recv_back into
  C (D13). The caps on arrivals and payloads (D16, X8). Kept and only
  recorded. The paper splits all of Ξ ∖ o at a send, the Rocq splits the
  interface and reads the restricted payload ends through Θe, and X4 at
  a send is not proved.
- Builds. Forced full build (make -B, -j10) green, 171 files, CheckAll 328 of 328 Print Assumptions closed (357 closed lines in the whole build), no Admitted, Axiom or Parameter. Map check 0 errors (1 old warning).
  page-test 15 of 16, the old overflow failure of the LF examples block
  at 320 and 390 px.

## Q-Send closed (branch send-uniform off main 318ecdc2, 2026-11-30)

- (C8) The split of Q-Send, proved. compat/HeldForms.v defines
  mq_send_u, the paper's Q-Send at mode Some N. It splits all of Ξ ∖ o
  into the moved ends Ψv of t and the rest Ξr, asks Ψv' ≤ Ψv − 1 (mlow)
  and Ξr' ≤ Ξr −_t 1 (hlow with nothing exempt), keeps dom Θe and
  opened, and reads V at Ψv' and P at Ξr'[o ↦ t:S^{m,m}].
  mq_send_uniform proves mq_send at mode Some N equal to mq_send_u under
  hok, the step and a positive level, at the instance of Pm_iff (Vl = Vm,
  VN = Vm n, Pl = Pm). The level serves one direction. The paper does not
  fix dom Ψv, and V fixes it to fends w only at a positive level
  (mat_cost_V_exact). Rule P has ix > 0, so the paper formula stands.
  From the Rocq to the paper, Ψv is hpart (fends w) Ξ and Ξr the entries
  off o and fends w. o ∉ fends w, because the Rocq Ψv sits in the
  interface without o. From the paper to the Rocq, the interface split
  is Ψv and Ξr off C, Θe is sent_restr, Σe is sent_duals (the ends that
  stay of the restricted channels of the value, at their protocols in
  Ξ), and the update comes from hlow_minus_back. send_split_sent proves
  opened for sent_restr and sent_duals from hk_restr and hk_dual.
- (C8) X4 at a send, proved. send_ifc proves the interface equation of
  mq_send from the update hlow i ({o} ∪ fends w) and an interface split
  whose moved part is fends w off C. It uses C' = C ∖ fchans w from
  istep and needs neither hk_restr nor hk_dual. Σe matters. send_split
  fixes Σe only up to sdual, so the equation does not hold for every Σe
  the other conjuncts admit. It holds for sent_duals, and
  mq_send_uniform shows that the clause asks no more. No formula change.
  The X4 note and the Ξ_v note of map block p-obls are removed, its
  source list names the new lemmas, the comment of proc-obl.tex names
  mq_send_uniform and send_ifc, and def:lf-rel cites mq_send_uniform.
  CheckAll prints mq_send_uniform, send_ifc and send_split_sent.
- Builds. Forced full build (make -B, -j10) green, 171 files, CheckAll
  331 of 331 Print Assumptions closed (360 closed lines in the whole
  build), no Admitted, Axiom or Parameter. HeldForms.v 684 to 1027
  lines. Map check 0 errors (1 old warning).

## Readiness names, P-Stop at Ξ, one name per predicate (branch p-cleanup-names off main 89cee465, 2026-12-02)

- (C9) Names. ready_W(Σ, q) (ready_p) is the interface readiness, global
  over the interface. ready^Ξ_W(q) (hready) is the thread readiness, each
  thread acts below each other live end it holds. The paper (judghead of
  RP, def:readiness, def:lf-rel, captions of fig:proc-obl and
  fig:proc-conds) and the map (notes sr.readyp, p.hready, P-Ready,
  captions of rd, p-rel, p-held) use these names. RT/RP rule names kept.
- (C9) The lemma "hok ∧ hready ∧ ¬pirred ⇒ ready_p over Σ = Ξ ∖ C" at
  mode Some N fails. Counterexample, at any world W with two points x, y
  and W ⊬ y ≺ x‾:
    q = (∅, {0 ↦ v, 1 ↦ recv c2⁺}) with v a value,
    Ξ = {c1⁺ ↦ 0 : Skip_x^{0,0},  c2⁺ ↦ 1 : (?U.End)_y^{1,1}}, N ≥ 1, T = Unit.
  hok holds: no restricted channel, the interface {c1⁺, c2⁺} is pfree,
  credits within tickets within N, the only redex (thread 1 on c2⁺) is
  on an end thread 1 holds at the right kind, and c1⁺ is idle so
  hk_busy asks nothing of thread 0. hready holds: thread 1 holds no
  other end, thread 0 has no redex. q is reducible (thread 1 offers its
  receive) and stable (no τ step, no link). ready_p asks, for the
  interface end c1⁺ that q does not offer, an offered end below x‾. The
  only offered end is c2⁺ at y, and W ⊬ y ≺ x‾. So ready_p fails.
  The gap is the idle end. hready (and hk_busy) skip idle ends, while
  above_offered ranges over all of Σ. A second gap is the world. The
  least-waiting-end argument needs ≺ well founded on W, and P quantifies
  over every W' ⊒ W, ranked or not. A cycle of threads waiting on
  restricted channels in a cyclic W, with a third thread offering an
  interface end unrelated to a live interface end of the cycle, again
  has hok and hready and not ready_p. For live interface ends and a
  well-founded W the argument of PAdequacy.v goes through (not
  mechanized). Rule P keeps both conjuncts.
- (C10) P-Stop at Ξ. hifc_stop (compat/HeldForms.v, in CheckAll):
  erase q = (∅, E) → hifc q.1 Ξ = hview Ξ. Rule P and map P-Stop write
  v ∈ V⟦Ξ ⊢ T⟧, with a notation deviation naming hifc_stop. Σ now shows
  in rule P only inside the interface readiness.
- (C11) Renames over theories/ (sed with word boundaries):
  send_split → opens, recv_ok → matches, recv_back → closed,
  recv_okN → matchesN, msg_recv_ok → msg_matches, snd_send_split →
  snd_opens, send_split_conv → opens_conv, send_split_sent → opens_sent,
  recv_ok_conv → matches_conv, recv_back_{conv,sub,env_disj,elem,elem',
  whole} → closed_*. opened clashes with the Inductive opened of
  static/Inversion.v (imported together with Relation.v in CheckAll,
  soup/LFRunFacts.v and examples), so the Rocq name is opens, and the
  map keeps one renamed deviation for it with that reason. The renamed
  deviations of matches and closed are gone. mrecv_ok kept (it is the
  mode-N part, not the paper predicate).

## Restricted entries without a protocol, step one (branch internal-noproto off main 4dfaebc1, 2026-12-02)

- (X12) Design p-xi-internal-protocols.md §6.1, implemented through compat/.
  hok has hk_dual on points and liveness, hk_wait, hk_fit (lfit), no
  hk_kind. hnext takes C, the syncs and the creation choose protocols of
  equal liveness, the τ link takes S' by hrelink (liveness of o1‾, and
  S2 ⊑ S' for an interface o2), the offered send re-protocols restricted
  ends by hreq, hsend_out chooses the protocols of restricted sent ends,
  Q-Send has the ⊑-duality of Θe and Σe. Pm_reproto (relation/MPClosure.v)
  proves that P reads a restricted protocol only through idle. ifc_kind
  (compat/Fusion.v) derives the kind of an interface end from the
  Q-clauses, skind_fit gives the fit at a cut. LFValueDep.v proves the
  §3 program accepted (vd_P) at the configuration after new and spawn
  (vd_prefix reaches it from the program). P at the program itself needs
  a channel renaming lemma for Pm, not mechanized. The rejection under
  the old design is the §3 argument, not mechanized.
- (X13) The message synchronisation also re-protocols restricted ends
  (hreq C Ξc Ξd). Reason. A message across a cut or across a fusion is
  the sender's offered send, which re-protocols p1's restricted ends and
  chooses the protocols of its restricted payload ends, followed by the
  receive. The composite's sync must reach that held map exactly,
  because the cost-0 part of mat_cost_P reads the fixpoint and not P.
  Invisible in the paper form.
- (X14) hcrel (compat/Fusion.v) at mode Some N is hreq C, not equality,
  with Pm_hcrel by Pm_reproto. Counterexample to equality. Cp = {c},
  thread 0 holds c⁺ and an interface end a, thread 1 holds c⁻, h maps a
  to d⁺ and a' to d⁻, D = {d}. q takes link(c⁺, d⁺) as PickLink d⁺ c⁺,
  p only as PickLink c⁺ a. p re-protocols c⁻ (renamed to a), q can only
  re-protocol d⁻, so the results differ in the protocol of a restricted
  end of q' of equal liveness.
- (C12, first proposal, rejected by the counterexample below) Plain release instead of the liveness bit. A
  restricted end carries no bit, the ghost removes ends from Ξ, every
  held restricted end is decremented and busy, a redex needs both ends
  held, a released end cannot be sent or come back. Counterexample, a
  closed lock-free program typed at N = 1.
    A = let (c, c‾) = new in let (a, ā) = new in spawn (λ_. B ā);
        send a (); send a (); send a (c, c‾); close a
    B ā = recv ā; recv ā; let _ = recv ā in close ā
  with c, c‾ at Skip. E exempts the idle c, c‾ from the decrement
  (fspare). Under release, keeping c, c‾ in Ξ needs a strict decrease of
  their credit at each of A's three actions, impossible within tickets
  1, and releasing them makes the third send fail, since a send needs
  its payload ends held. So P-Term fails on a typed program. The same
  holds for a link of a Skip end. A repair needs the send (and a link)
  to re-acquire a released end with a fresh point, credit and tickets,
  the deletion variant of the design §2.1, with its clauses at the
  extrusion and at links of unheld ends.
- (C12, adopted 2026-12-02) Release with re-acquisition at the boundary,
  design p-xi-internal-protocols.md §8. A restricted entry is t:x^{a,m}
  (Rocq, the constant sres in the protocol field, hk_shape). Both ends of
  a restricted channel are held or released (hk_restr), a non-link redex
  needs its end held (hk_redex), hk_wait and the liveness bit are gone,
  every held restricted end is decremented and busy. Release by hrel at
  creation and after a synchronisation, a send carries released ends
  unchecked, a receive forgets the closed channels (hforget, idle ends
  leave), the offered send acquires a released channel whose end stays
  again, idle (hopen), and Q-Send asks the tickets of each sent
  restricted end and its dual within N. The A/B program, LFController,
  FlagPair, LFValueDep and the adequacy argument are checked in §8.4.
  Pm_reproto and the liveness choices of step one are gone.
- (X15) The τ link of a released o1 with an idle interface o2 acquires o2
  again (point kept, a chosen holder, a protocol above, credit within
  tickets within N), not with its own entry. Counterexample to keeping
  the entry. In p, b and b' interface ends fused to d⁺ and d⁻ (D = {d}),
  both idle, so released in q. a2 another idle interface end at the
  point of b'. Thread 0 runs link(b, a2). q's step PickLink d⁺ (h a2)
  keeps a2's entry at h a2 with tickets m_a, but the fused successor
  holds b''s entry there with tickets m_b' ≠ m_a, and thread 1 later
  sends that end at payload type Skip^{·,m_b'}, so V fails in q.
- (X16, C12) A sent end that is not held must be released: the payload
  clause of the synchronised and the offered send is
  `holds Ξ i e ∨ (e ∉ dom Ξ ∧ ech e ∈ C)`, not `e ∈ dom Ξ → holds Ξ i e`.
  Counterexample to the weaker clause (breaks Pm_gfuse). Cp = {c},
  thread 0 sends a foreign end f, neither held nor restricted in p, and
  the fusion maps f to h u, held by thread 2 in q. The send of p passes
  the weak clause, while in q the payload end h u is held by a thread
  other than the sender.
- (X17, C12) The tickets-sum conjunct of Q-Send sums only held sent ends
  (`e ∈ dom Ξ`). Counterexample to summing released ones (breaks
  Pm_gfuse). b2 and b2' interface ends of p fused into d⁺ and d⁻, idle,
  so released in q. link(c⁺, b2) of p re-acquires b2 in q at chosen
  tickets T (hlink case 3), and a later send of b2' at tickets m' with
  T + m' > N passes in p (b2 is no restricted end there) and fails the
  conjunct in q. With the fix, the Fusion invariant hdpairs/hfz asks the
  pair condition mpair only of live fused pairs and mpairi (both ends
  idle) of idle ones.
- (X18, C12) The synchronised send may acquire released channels of its
  value again (hacq, both ends at once, restricted entries at chosen
  holders and dual points, credits within tickets within N, the tickets
  of the two ends within N), before the release hrel. Channels not taken
  stay released. Counterexample without it (breaks Pm_gfuse). c⁺, c⁻
  released and live in p, sent together over the fused b. In q the
  message is a synchronisation, which left them released, while the
  receive of p holds them at their live arrival protocols and the
  receiver acts on them, so q fails hk_redex. An idle test at release
  (option c) is rejected, it would read a protocol of a restricted end.
- (C13) One ghost step instead of release and acquisition at chosen
  events. hnext N C ev = hstep (the event's own update) followed by
  hghost N K: first acquire released channels of K that are unheld after
  the event (hacq), then release channels of K (hrel). A channel is never
  released and acquired anew in one step. Counterexample to the free
  order: t waits on c⁺, s holds c⁻ and loops on another channel, each of
  its steps lowers the credit of c⁻ and the ghost releases and acquires c
  at full credit, so P holds on a run where t never fires. With the order,
  a channel waited on from step k on stays held, is never released, so
  never acquired, and rank and measure change only by hstep.
- (C13') The ghost step runs only after internal steps other than links
  (β, force, spawn, new, and the three synchronisations), K = cghost C ev
  is ∅ for offers and τ links and the restricted set after the step
  otherwise. Two counterexamples to the ghost after every event.
  (G1) A link's own update releases a channel (hlink cases 2, 4) and the
  ghost acquired it again. The forwarder: t waits on o2‾, u holds o2 and
  runs rec f o2 = force; let (c, c') = new in spawn (f c'); link(c, o2),
  with c released at new. At each link the ghost acquires o2's channel at
  fresh credit, resetting t's measure, and t waits forever. A chain
  variant renames t's end c‾ to a released d and acquires d fresh.
  (G2) A fused synchronisation of q stands for two offers of p
  (close/close, select/branch). p's two ghost steps can release c and
  then acquire it with another holder, point and tickets, which one
  acq;rel step of q cannot express, and hcrel is equality. With C13', p's
  offers take no ghost step and q's synchronisation takes the identity
  ghost step. A synchronised send of q that stands for p's offered send
  and p's receive gets the acquisitions of the receive (live released
  ends of the value that the receiver holds after hforget) from q's own
  ghost step over its restricted channels. The variant that allows
  release then acquisition when no thread waits on the channel is
  rejected, it reads the configuration inside the ghost step.
- (X19, C12) Q-Send bounds the released sent restricted ends like Q-Recv
  bounds arrivals: credit within tickets within N, and two released ends
  of one channel sent together make a pair up to idleness (mpairi, mpair
  or both idle; it reads the protocols Θe gives them at the boundary).
  mrecv_ok pairs arrivals up to idleness too (mpairi). Counterexample
  without it (breaks Pm_gfuse). Cp = {c}, c released, thread i sends
  (c⁺, c⁻) over b at payload type !(S_x^{a,m1} ⊗ S‾_x‾^{a',m2}).End with
  m1 + m2 > N and S live, j receives on b' (b, b' fused to d) and runs
  recv on c⁺, nothing sends on c⁻. p is in P, because Q-Send carries
  released ends unchecked and j's Q-Recv is vacuous (no arrivals meet
  mrecv_ok), while q is not lock free. mpairi in mrecv_ok: the fusion
  invariant pairs idle fused ends only up to idleness (X17), so p's own
  receive of two idle fused ends with tickets above N would be vacuous
  while q must continue.
- Builds (2026-12-03). Forced full build (make -B, -j10) green, 172
  files, CheckAll 332 of 332 Print Assumptions closed (361 closed lines in
  the build), no Admitted, Axiom or Parameter. Map check 0 errors (1 old
  warning). Paper 0 errors, 0 undefined references, 29 pages (fig:proc-conds
  split, new fig:proc-next). Public statement changes, all the forget
  layer: Pm_gfuse at hforget D (gren h Ξ), sem_pm_connect at
  hforget (chans_of ΣC) (Ξ1 ∪ Ξ2), sem_pm_term_lf and P-Term's internals at
  hforget C (tag i Θ), hcut and the fusion pairs up to idleness (mpairi),
  hcrel at mode Some N equality again. Step two of §6.2 is the sentinel
  encoding (sres, hk_shape) instead of a sum type. Open: map block p-obls
  does not yet show X19 in matches_N and the send environment (the paper
  figure does).

## Dropping more from P_Ξ (branch drop-more off main d632ff82, 2026-12-03)

The goal: remove from P_Ξ what can still go, keeping every theorem. Five
candidates, in the order of the brief.

- (D1) Tickets on restricted ends: kept. The attempt. A restricted entry
  t:x^{a} (Rocq: the tickets field the constant tres := ∞ under
  hk_shape), hk_cap a ≤ N, hk_tsum gone, the creation, the acquisition
  and the reset after a synchronisation choose credits ≤ N, the τ link
  of the held o1, o2 reads the credits of the dual ends
  (a(o1‾) < a2, a(o2‾) < a1 for a restricted o2, a1 + m2 > N for an
  interface o2) and gives the renamed entry the tickets of o2, and hopen
  and hsend_out choose tickets within N for a restricted end that becomes
  visible. Adequacy goes through, its measure argument reads exactly
  these credits. Counterexample to the composites. P must be closed under
  raising credits within tickets (Pm_cup): a fused synchronisation of q
  fixes one decrement (hlmax) for its second actor, while p fixes one per
  level below a limit level (Fusion's self-close and self-choice, the
  base of Pm_gfuse), and P-Term raises E's decrement the same way
  (PTermLF2, PTermLF3). Without restricted tickets the link bound is
  anti-monotone in the credit of o1‾. Take thread u holding o1‾ at credit
  1 and thread t holding o1, o2 at credits a1, a2 = 2 with link(o1, o2)
  as its redex. The τ link exists (1 < 2). Raise the credit of o1‾ to 2,
  within its tickets ∞: case 1 of hlink needs 2 < 2, the second case
  needs a released end, so Q-Tau fails and Pm_cup is false. Merging p's
  per-level choices for the restricted ends of the second actor then
  needs a choice among the finitely many credit vectors ≤ N that recurs
  at unboundedly many levels, which is EM in Pm_gfuse. The tickets of a
  restricted end are the monotone cap that the link bound reads in place
  of the credit. Two variants fail on their own. (a) Reset to the fixed
  bound N: a link of an end of a fresh or just synchronised channel needs
  a(o1‾) = N < a2 ≤ N, so the typed forwarder step
  `let (c, c') = new in spawn (f c'); link(c, o2)` loses P-Term.
  (b) The sentinel N as tickets with the old bound a2 + m1 > N: the
  bound holds for every a2 ≥ 1, the link may hand the waiter on o2‾ a
  partner at credit N, and `rec f o2 = force; let (c, c') = new in
  spawn (f c'); link(c, o2)` with a partner waiting on o2‾ is in P while
  the partner never fires. The attempt is in no commit.

- (D2) The Skip test of hforget: kept. Three replacements, each with a
  counterexample. (a) Forget only, idle ends stay as restricted ends
  (sres, so live): B of the A/B program (C12) receives (c, c‾) at Skip
  with credit 0. B holds them as live restricted ends at credit 0, and its
  next action close ā needs a strict decrease of both, so Q-Close fails
  and P-Term rejects the typed A/B. At credit ≥ 1, B ends as a value
  holding live ends and hk_busy fails. (b) Release all of K at the
  receive: q2 = thread t over the interface end e‾ with redex recv e‾,
  q1 = thread i receiving e over a from the environment. In q1 the
  channel of e is not closed, so e stays held and live, and both sides
  are in P. In the composite of q1 and q2 the receive closes ech e, the
  release leaves e‾ unheld while t waits on it, and hk_redex fails, so
  sem_pm_connect fails. (c) A release chosen at the receive, as the
  ghost step chooses: Q-Recv quantifies over the update (∀ Ξ' with
  hrecv), so P must survive every choice, including the release of (b).
  The choice needs Q-Recv in the form ∀ Θ2 ∃ Ξ', at mode None too
  (Pm_none_rel and the deadlock-free results read the clause), and the
  composites have no event to carry a ghost step: forget only fails
  hk_busy (a value thread holding fused Skip ends b, b'), release all
  fails hk_redex (a thread waiting on a fused live end), and an
  existential release weakens the conclusion of Pm_gfuse. The test reads
  interface protocols at the boundary only.

- (D3) hlink: four cases folded into two. Case 1, both held, is
  unchanged. Case 2: o1 or o2 released, the restricted channels among
  those of o1 and o2 are released (both filtered when o2 is restricted),
  and an interface o2 is idle and acquired again. The release is the
  link's own update, so C13' stands (no ghost step after a link).
  hlink_iff4 (relation/MPClosure.v) proves the new hlink equal to the
  four cases (hlink4) under hk_restr and ech o1 ∈ C. The sites that
  destruct a link of a state in P use it; the frame and forget lemmas
  (ConnectSteps) work on the new form, and hnext_forget_link gains the
  premise o1 ∉ dom Ξ → o1‾ ∉ dom Ξ (internal). hlink_rel1, hlink_rel2,
  hlink_acq build the second case from the old ones. hopen and the
  acquisitions are not folded: hacq adds both ends of a restricted
  channel, hopen acquires one end of a channel that becomes an interface
  channel, at the protocol Σe gives it, and hlink acquires an interface
  o2 at a protocol above its own. A common predicate would only rename
  the three.

- (D4) Step two proper (a sum type or a separate map for restricted
  entries): not done, estimate above the threshold. The P_Ξ files
  (Relation's P part, MPClosure, Fusion, Connect*, PTermLF*, HeldForms,
  PAdequacy, LFFlagPair, LFValueDep, LFCompose) have 28.5k lines, 1755
  of them read entry fields, idle, sres, hk_shape or hforget. Every entry
  pattern splits in two cases, and hdec, hlow, hmove, hlmax, hpay,
  hready, hk_busy and hforget change type. Estimate 5k to 7k changed
  lines.

- (D5) Bounds that P-Held at the result implies, removed from hnext.
  The creation states no m1 + m2 ≤ N (hk_tsum at the result, unless the
  ghost step releases the channel: hnew_tsum). hacq keeps Ξ ⊆ Ξa and,
  for a new entry, its channel in K with neither end held before and both
  ends added; the restricted shape, the dual points, the credit within
  tickets within N and the tickets within N of the two ends go
  (hk_shape, hk_dual, hk_cap, hk_tsum, hk_restr at the result:
  hghost_full proves the old acquisition from P-Held at the result,
  with the acquired channels that the step releases left out). The end
  acquired again at an offered send (hopen) and at a link (hlink case 2)
  states no credit or ticket bound (hk_cap at the result, an interface
  entry: hopen_cap). No ghost step follows an offer or a link, so the
  result is the successor of the clause. The lemmas are in
  compat/HeldForms.v. Kept after a check: X7 and X10 (their
  counterexamples stand), mwf and the ticket cap on arrivals and on
  released sent ends (V does not give them, X19), the ⊑-duality of Θe
  and Σe (opens gives sdual, which forgets annotations), is_Some in
  hk_cap (N = ∞). The hlow conjunct of hrecv follows from the X7
  conjunct of the same clause (hpay_of_hlow, hlmax_hlow) and stays: it
  is the Rocq form only, the paper form mq_recv_u has one decrement.
  hacq and hghost keep N as an unused parameter, recorded on the map
  block p-next.
- Builds (2026-12-03). Forced full build (make -B, -j10) green, 172
  files, CheckAll 336 of 336 Print Assumptions closed (365 closed lines in
  the build), no Admitted, Axiom or Parameter. Public statements
  unchanged. Theories +353/-159 lines over 12 files. Map check 0 errors
  (1 old warning). Paper 0 errors, 29 pages, PDF copied to the main
  checkout. Prose for the author: the caption of fig:proc-next still
  describes the releasing link in the old three cases.

## Co-tickets (branch co-tickets off main 9cd6d958, 2026-12-03)

- (T-cap) Index-dependent ghost choices, checked before going on. The
  question: a channel created during the run gets its tickets, bound and
  credit from an existential inside P_n, so they may depend on n.
  Candidate `let (c, c̄) = new in spawn (spin holding c); recv c̄`, with
  credit n+1 for c at horizon n. Verdict: no gap, and no existential cap
  ∃N is needed.
  (1) plf_adequacy reads N in one place only, the relink arithmetic of
  lf_local_progress (lockfree/PAdequacy.v, the two lgt_tsum_lt calls in
  the link case). It does not use N for finitely many ghost choices. The
  swap from ∀n ∃Ξ' to ∃Ξ' ∀n in PX_step is exist_prop
  (relation/ExProp.v), proved for an arbitrary witness type with EM and
  FC. It works because the indices Ix are ordinals with limits olim over
  any family (relation/Ord.v), so a choice of one failing level per
  witness has an upper bound. No König argument, no finite branching.
  Fusion has no pigeonhole on credit vectors either (the D1 remark was
  about a variant that dropped restricted tickets).
  (2) The candidate fails. PX quantifies over every ordinal level,
  ω among them. In mq_tau and in mo_new the choice (∃ W' Ξ', and
  ∃ S π W' m1 m2) comes before the ∀ j of mat_cost, so at level ω one
  choice must serve every finite residual level. The spinner's forces
  need fspare (counter at least 1) and tick c, so credit k fails below
  level k+1 after k forces, and credit ∞ is excluded by the finiteness
  in hk_cap (tcap keeps it: m < ∞, a ≤ m). What soundness needs is
  finite per-end tickets plus transfinite indices, both kept by the
  co-ticket design.
- (T1) Representation. Tickets and bound are one pair t = (m, u) : tix
  (types/Costs.v), so TSess, TE and the entries keep their arity. Three
  predicates: tcap a t (a ≤ m < ∞), tpair t t' (m + m' ≤ u, m + m' ≤ u'),
  tlink a1 t2 (u2 + 1 ≤ a1 + m2). At u2 = ∞, tlink holds only when
  a1 + m2 = ∞ (not True as lgt None was).
- (T2) Creation reads the mode. E's creation (mo_new) asks
  cnt cm (λ N, tnew N m1 m2) with tnew μ t1 t2 := tpair t1 t2 ∧ tfin μ t1
  ∧ tfin μ t2 and tfin μ t := μ ≠ None → t.1 finite. Reason: typed_msem
  maps typing at mode None (deadlock-free, tickets ∞) to the relation at
  mode Some None, so an unconditional finiteness premise would break the
  deadlock-free fundamental theorem. E-New and P-Term carry the same tfin.
- (T3) P asks finite tickets unconditionally (hk_cap: is_Some a ∧
  a ≤ m ∧ m < ∞; arrivals and released sent ends likewise). An attempt
  with tfin N in hk_cap failed in the link fusion (Fusion, the τ link of a
  restricted b1 with b2) at mode Some None. Counterexample to the relink
  invariant without finite tickets: t1 = (∞, ∞), its dual t1' = (100, ∞),
  t2 = (1, 3), its dual t2' = (1, 3), credit c1 = 2 on o1. tlink 2 t2
  (2 + 1 ≥ 3 + 1) and tlink c2 t1 hold, both pairs hold, and after the
  link the dual ends have 100 + 1 > 3 = u(ō2). P is read only in the
  lock-free mode, and the one place that builds P from E (PTermLF3, the
  creation) runs at Some (Some N), where tfin gives finiteness.
- (T4) The soup engine follows P: holds carry h_cap : tix, kcap_ok reads
  tcap, ktsum_ok tpair, links tlink. The interface cap sp_sigcap becomes
  tbelow h_cap (η o).2 (fewer tickets, larger bound), the order form of
  the old fle h_cap (η o).2.
- (T5) Embedding (static/Embed.v). ntyped N is the typing at a finite N
  of main 9cd6d958, over the new syntax with junk bounds; ⌜·⌝_N sets every
  bound to N. ntyped_typed needs contractive contexts (tenv_contr,
  lenv_contr): only E-Box uses them, through typed_sinst at a generic
  instance of fresh variables, and examples/SinstStuck.v shows that
  typed_sinst needs them. nptyped_ptyped needs nothing (P-Term supplies
  contractive contexts) and concludes over ⌜Σ⌝ and ⌜T⌝, whose payload
  types carry bounds.
- (T6) Surface (algorithmic). Without N no finite enumeration of tickets
  is complete for typed at a finite mode, so styped_iff is restated over
  the derivations whose creations take candidate tickets (tk_in); the
  candidates contain every old pair at N = n with bound n (tk_cands_at).
  styped_iff_any (every mode, no restriction) is unchanged.
- (T7) The mode (stage 8). The typing mode is mode := option unit
  (types/Costs.v), None deadlock-free, Some tt lock-free; the relation
  mode is option mode. hok, hnext, hstep, hacq, hghost, hlink, hlinkok,
  hopen, mpair, mpairi, mrecv_ok and the soup's kcap_ok, ktsum_ok,
  soup_gen lose their parameter. fmode N := (λ _, tt) <$> N is the mode
  of a bound, for the lemmas that keep a number as the bound of every end
  (p_term_half, p_connect_half, khalf-based examples, Surface's
  enumeration bound). The soup's closed judgments (soup_inv, lf_sem) read
  khalf None at the empty interface, where soup_gen_ann shows the
  annotations are not read. lf_soundness: ptyped (Some tt) η W ∅ p T →
  lock_free p, with EM and FC.
- (T8) NMono's composite is accepted (examples/NMonoPos.v):
  link⟨c⁺, d⁻⟩ at η(c⁺) = η(d⁻) = (1, (1, 1)) in parallel with close e⁺ at
  (2, (2, u)) types by P-Term twice and P-Connect over the empty cut
  (nm_compose_typed) and is in lf_sems (nm_compose_sem, EM). The link
  reads only the bounds of its own ends (1 + 1 ≥ 1 + 1), close and the cap
  read no bound, and the empty cut asks no tpair.

## Thread names in the lock-free judgment (branch thread-names off main bf741a08, 2026-12-03)

- (N1) Where the names live. Option (b). lf_semx and lf_sems take a
  config q, so `∃ q` and `erase q = p` leave the judgment. The typing,
  the deadlock-free relation, deadlock_free and lock_free stay on proc.
  lf_fundamental reads the typing at the erasure of q
  (Σ ⊩^η _ W erase q : T → lf_sems η W Σ q T) and so holds at every
  naming of a typed process. lf_soundness keeps its statement
  (∅ ⊩^η _ W p : T → lock_free p) through erase_surj. lock_free p already
  quantifies over every run from every naming (erase (r 0) = p), which is
  lock freedom of every config that erases to p, so moving it to config
  would change nothing and would rewrite 15 example statements. The
  deadlock-free relation reads no names at all, so the deadlock-free side
  has no lifting to remove and keeps its form, consistent with the
  lock-free soundness statement. Option (a), process typing on config,
  touches 56 files that use ptyped, deadlock_free, Prel or the proc
  steps (397 lines mention them) against 7 Rocq files and 287
  changed lines (185 added, 102 removed) for (b), so (a) is far over 3
  times the size. The
  bridge: soup_one_inv and soup_split (soup/LFCompose.v) split a named
  configuration along P-Term and P-Connect. lf_p_connect now asks
  M1 ##ₘ M2 and composes to M1 ∪ M2 with no shift of thread names, and
  pm_term_lf and lf_p_term take the name i of the thread.
- (N2) ∀ n ∃ Ξ. lf_semx η R Σ q T is ∀ n, ∃ Ξ, hifc q.1 Ξ = Σ^⊤ ∧
  Pm n R Ξ T q. The ghost state is a witness at a level, like the other
  existentials of P. P-Term gives one Ξ for every level anyway
  (lf_semx_intro). P-Connect takes the held ends of both components at
  level n + 1, reads hok there (Pm_hok needs a level above zero) and
  goes down to n (Pm_down). Adequacy swaps to ∃ Ξ ∀ n by exist_prop
  (lf_semx_uniform), with P downward closed by Pm_down. The two forms are
  equivalent under EM and FC. New uses of EM and FC: lf_semx_uniform,
  called from lf_sems_adequacy and lf_connect_adequacy, which already
  took EM and FC. No theorem gains a hypothesis.

## Ordinal credits (branch ordinal-credits off main e7a3bc91, 2026-12-04)

Design in ordinal-credits.md.

- (O1) The negative example is open, not closed. tw_thread receives a
  thunk on t⁻, runs it and closes s⁺ (examples/ThunkWait.v). A closed
  server that runs a thunk of cost i in round i is rejected statically
  with ordinals too (recursion pays c ⊕ 1 ≤ c), and today's P accepts it
  in principle by the ghost, which releases the restricted channel
  between rounds and acquires it again at new tickets. The ghost never
  touches interface ends, so the open thread is where a fixed annotation
  fails.
- (O2) Rejection in three theorems. tw_rejected (static, payload cost ∞,
  every world and annotation), tw_thunk_cost (tw_thunk k types at no
  cost below k, so a finite payload cost c excludes tw_env (c + 1)),
  tw_sem_rejected (lf_semx at payload cost ∞ fails at every η and R, EM
  for the V of the spinning thunk through lf_thread).
- (O3) Ordinals in Cantor normal form below ω^ω, not the Brouwer trees of
  Ord.v. Annotations need a decidable order and a natural sum.
- (O4) Natural sum everywhere a sum appears, natural difference for
  aging with the pointwise order as premise. Lowering a limit by a finite
  cost goes through Sub-Sess, so the premise loses nothing.
- (O5) Decrements in E become choices of the E proof, made after the
  step and, at a receive, after the arrival (option (b) of
  ordinal-credits-check.md). Option (a) breaks the monotonicity of E in
  its frame. hrecv's exact hlmax becomes some hlow inside the arrival
  quantifier.
- (O6) Stop after stage 2. The port is about 7000 changed lines, the
  smallest slice that proves the example semantically about 3500.

## Readiness ignores ends at Skip, subtyping at the cut (branch readiness-skip off main e7a3bc91, 2026-12-04)

- (R1) The deadlock-free readiness compares only live ends, like the
  thread readiness hready. below_rest asks ¬ idle S' of each held end o'
  it compares an offered end with, and above_offered asks ¬ idle S of
  each interface end that needs an offered end below its dual point. The
  comparison with F stays. An end at Skip has no action left, so no
  partner waits on it. No proof needed the comparison with a Skip end.
  Every consumer compares an offered end o with the dual end of o, and o
  is live because it offers an action (hd_ok, skind or akind). Duality up
  to ≈ keeps Skip at Skip (idle_sdual, idle_seqv in relation/Relation.v),
  so the dual end is live too. The places: offered_free (compat/PTerm.v,
  used by PTerm and PTermLF3), chain and pc_ready (compat/Connect.v, new
  offered_live), chain and mclauses_q (compat/Fusion.v, new local
  offered_live), s_ready (soup/LFLocal.v, new akind_live) and hready_one
  (compat/PTermLF2.v, an entry of hforget is live). The producers of
  readiness (Bind, MBind, Conv, Redex) take one more premise and ignore it.
  No new EM or FC.
- (R2) Subtyping at the cut. In the deadlock-free mode there is no
  subtyping to speak of. ⊑ differs from ≈ only in credits and tickets
  (crT), and seqv compares the erasures, so ssub S S' gives seqv S S'
  (ssub_df). A cut with ssub (dual S) S' is a cut_dual (cut_sub_cut,
  compat/Connect.v), and P-Connect applies unchanged. In the lock-free
  mode the general composition sem_pm_connect already pairs the cut ends
  by mpairi, which asks ssub (dual S) S'. Only lf_p_connect fixed the
  partner to senv_dual ΣC and proved the pair by ssub_refl. The new
  lf_p_connect_sub (soup/LFCompose.v) takes any ΣD with cut_sub ΣC ΣD
  (each dual end at a supertype of the dual protocol, at the dual point),
  and lf_p_connect is its instance at cut_sub_dual. No closure lemma of P
  under subtyping of the interface was needed. The direction is the one
  of mpair, ssub (dual S) S' for S on the side of ΣC.

## Clean scope, version 2 (branch clean-scope off main 99ad7595, 2026-12-04)

Design in clean-scope.md.

- (S1) C is the set of hidden channels and the semantics reads it only
  to hide. The step relation never moves the scope boundary at an offer.
  P-Act-Session keeps C, and `sentc` leaves the semantics. Q-Send
  continues at `p'.1 ∖ set_map ech (dom Θe)`, the mirror of Q-Recv's
  `p'.1 ∪ K`. The event type stays.
- (S2) `subjs σ ## C` stays. It is the hiding rule of ν and reads no
  syntax. Moving it into P would put the same premise into every
  Q-clause and needs a no-stray clause for P-Connect.
- (S3) The close guard `ech o ∈ C` stays. Without it a channel free
  program that closes one end twice deadlocks today and terminates after,
  so no class closed under steps that contains such programs gives
  agreement. Proved in lang/ScopeAgree.v.
- (S4) The growing set K of retired names is correct and agrees with
  today's semantics on `kinv`, which holds for every closed configuration
  and is kept by every τ step. New removes the name from K instead of
  checking it, so agreement holds on the nose and not up to fresh names.
  On `kinv` the guard and the K check coincide, so K is the guard written
  as a second set. Not adopted, because it costs a third component of
  every configuration and changes nothing P can observe.
- (S5) The link guard stays. Without it a link of an interface o1 with a
  restricted o2 leaves ō2 hidden while its partner is outside, and the
  component is stuck. The fix reads C again.
- (S6) Agreement is stated for every configuration, as a lockstep
  theorem between the old relation and the new one up to the old scope
  update at an offer. The τ fragment is identical.
- (S7) Stage 3 drops exactness from V and makes the moved set of a send
  the domain of the payload environment. `hopen`, `hsnd` and `hstep` at
  a message take the moved set M as an argument, existential in `hstep`.
  No statement of the relation or of the held ends reads `fends` of a
  payload.
- (S8) Fusion needs V and E closed under renaming at the held ends only
  (`Vm_crel`, `Em_crel`). Proved by induction on the level. This is the
  one new semantic lemma of the port.
- (S9) The soup reads the moved set from the choice of the step
  (`tc_M`), filtered by the ends the actor holds. Choosing per step uses
  the same excluded middle and functional choice as the tickets of a
  creation (`lfsoup_run`), so no new classical assumption.
- (S10) Positive example `dead_branch_value` (examples/Forwarder.v).
  `dead_thunk_rejected` is gone, because its proof was `Vm_exact`.

