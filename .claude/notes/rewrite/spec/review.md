# Review of the rewrite specification (R8.1), 2026-12-20

Verdict: ready for the author after the listed fixes. The design follows the decided entries of the log on `main`, the four declared departures are genuine and three of them hold as argued, and the hard rules are kept, but four defects are high. Thread readiness as defined never sees a restricted end, the session generalisation rule changed silently and with it the argument for the static lowering, conservativity is stated in a form that is false, and the well-formedness judgment at the boundary does not reach the types that the declarative rules choose. Each has a local repair, listed with the defect. Counts are 4 high, 6 medium and 10 low. Line numbers below are those of `design.tex` after this review's edits.

## Declared departures

(a) R3.6, readiness as a clause of P. The argument holds. `lp_end` and `lf_rank` in `theories/lockfree/PAdequacy.v` (995, 1041) call `redex_rank` (186) with `PX_hready` (414) at the holder `s` of the dual of a pending end, where `s` waits on another end `o2`; in a closed configuration `o2` is restricted, so P-Act-Session gives `s` no step of its own, and a joint step exists only when the partner is ready. A condition attached to the step that performs the action is therefore never checked in exactly the state adequacy reads. A weaker reading of R3.6, which checks the actor's next pending action after each of its steps and carries it to the state by induction along the run, is not refuted by this argument, but it fails as soon as a ghost acquisition gives a thread a new entry without its acting, so it depends on R3.7 and would be no simpler. The clause is the right choice, subject to H1.

(b) R3.8 extended to the static lowering. With the current E-Gen-Sess, which has a premise at every instance (`e_gens`, `static/Typing.v`), the fundamental theorem is unaffected: the static credit stays a lower bound of the entry, the semantic lowering keeps idle ends too, and every check exempts idle ends. With the one-premise E-Gen-Sess of the specification it is affected, see H2.

(c) R3.7 as a parameter. Matches the status on `main` (reopened, release-only ghost under test). Q1 covers it.

(d) R2.5 and R5.4 followed though recommended. Declared at 98 and in the last section, and asked as Q5 and Q6. R2.5 is affected by H4.

Undeclared departures, all listed below: the form of E-Gen-Sess (H2), the statement of conservativity (H3), the mode condition on session instances (M1), the narrower `tfree` and the unit type made unlimited (M6), the renaming of `lhead` (L1) and the choice of variadic point binders (L9).

## High

H1. Thread readiness is false at every restricted end. The thread view $\Xi|_i$ is $\lfloor\Xi\rfloor$ on $\Xi(i)$ (630), and $\lfloor\Xi\rfloor$ is defined only on entries with a protocol (628), so it drops every end of a restricted channel. $\below_R(\Theta, o, F)$ first asks $\Theta(o) = S_x$ (655), so readiness (803) fails for any thread pending on a restricted end, and P is unsatisfiable for a closed configuration with a pending action. The restricted ends also never count among the other live ends. The current `hready` (`relation/Relation.v:1836`) reads every held entry, restricted ones with protocol `sres`. Repair: let the thread view keep entries without protocol (· is never idle, as 631 already says) and let $\below$ match its end with $?$.

H2. E-Gen-Sess changed form, and the lowering argument rests on the old one. The rule at 516 has one premise with $\alpha$ free, where the current `e_gens` asks a typing at every well-formed instance. The new rule lacks the side condition $\alpha \notin \Delta$, and its compatibility lemma needs `typed_sinst` (manifest, static section). That lemma is false with Lower-Idle (309): an argument of type $\alpha_x^{a}$ under E-Abs is lowered to $\alpha_x^{a-\varepsilon}$ by Lower-Credit, while the instance at $\alpha := \Skip$ is idle and Lower-Idle keeps $a$, so instantiating a derivation does not give a derivation. The old truncation commuted with instantiation because $\varepsilon \leq a$ makes $\max(a-\varepsilon, 0) = a - \varepsilon$. Repair: keep the premise at every instance, or keep Lower-Skip, or prove that typing is upward closed in context credits, which E-Case and the exact result types make doubtful. Q3 now mentions this.

H3. Conservativity is misstated. Theorem 5.4 (607) claims that at all-$\infty$ annotations the lock-free judgment holds iff the deadlock-free one does. The direction from DF to LF is false for any program that creates a channel, because E-New at LF asks finite tickets and `rankable`, and P-Term asks a ranked world and `capped`. The current `conservative` (`static/Conservativity.v:695`) and the paper's Theorem `thm:conserv` (`paper/4-relation.tex:293`) relate the judgment with costs at mode None to the judgment without costs. Repair: state that, and separately the erasure from LF to DF, which is the direction the remark after the theorem needs.

H4. Well-formedness at the boundary does not reach the declarative rules. Definition 4.3 (296 to 298) asks $\vdash T\ \mathsf{wf}$ at P-Term, at annotations and at E-Inst-Sess, and claims the invariant `typed_wf`. But E-New chooses its protocol, E-Abs its argument type, E-Inj the other summand, E-Rec its type, E-Eqv its target and E-Gen-Sess its body, none of which come from the boundary, and these are where the current rules carry `scontr` and `tcontr` (`e_new`, `e_new_at`, `e_abs`, `e_inj`, `e_box`, `e_rec`, `e_eqv`, `e_gens`). `SinstStuck.v` shows what contractivity protects. Repair: keep the one judgment, asked as a premise at these rules, and state `typed_wf` for that system; or state it only for algorithmic derivations, whose types come from annotations. Q5 now mentions this.

## Medium

M1. E-Inst-Sess (534) and V-Forall-Sess (682) ask only $\vdash s\ \mathsf{wf}$. The current `sinsts` (`static/Contexts.v:635`) also asks at mode None that the instance carries the annotations of DF (`sty_df s = s`), which conservativity uses (Conservativity.v header). The condition belongs in the record `Mode`.

M2. `forget` at DF. Semantic P-Connect (949) and Q-Recv apply $\mathsf{forget}_D$, which keeps the live ends of the cut channels as entries without protocol (911). At DF the map holds interface ends only (Definition 6.1), Q-Tau keeps the map unchanged, and once a cut channel closes its entries become interface entries without protocol, which $\mathsf{wf}_C$ forbids. At DF `forget` has to drop the entries.

M3. Theorem 9.3 (1016) and `alg_correct` claim that `alg` computes the judgments exactly and that both are decidable, and Definition 9.2 says the fuelled check is complete for the examples with a full decision procedure later. R5.3 decides a fuelled, sound, incomplete check. The theorem should state soundness of `alg` and completeness relative to the fuel only.

M4. The program logic is still a deliverable. R6.2 (count on `main`) finds that no current example needs it, but Definition 10.2 (1032), the paragraph at 1038, stage 10 (1076) and the manifest entries `wp`, `wp_bind`, `wp_frame`, `wp_op`, `E_frame` and `examples` plan it. Q7 asks the author; the review recommends leaving it out of the ten stages until an example needs it.

M5. The handoff of R8.5 and R8.6. The specification is the document the fresh session receives, which gets no reports, reviews or explanations, and whose repository leaves out the old `theories/`. It cites the decision log (98), the experiment reports (848, 926), current Rocq files and lemmas (`PAdequacy.v`, `PX_hready`, `MEsteps_ready`, `hok` and others, 805 and throughout), and every manifest entry has a `replaces` field naming current Rocq. Either the author accepts this, or the handoff copy is stripped of these references and the `replaces` fields.

M6. `tfree` (292) is built from unit, boxes, products and sums only. The current `tfree` (`types/Types.v:798`) also contains $\forall\bar\iota$, $\forall\bar\alpha$ and $\Phi \Rightarrow_\top T$. As specified, $(\Phi \Rightarrow_\top T) - \varepsilon$ is undefined, since Lower-Imp asks $l \neq \top$ (313) and Lower-Free asks `tfree`, so no context holding an unlimited implication can be lowered. In the same definition the unit type becomes unlimited, which the current `unlimited` (`types/Types.v:789`) does not say; harmless, but undeclared.

## Low

L1. The manifest renames `lhead` to `acts`, while R2.4 reads "Keep `lhead` on E-Link". Probably only the premise was meant; confirm the name.

L2. R7.2 in the log reads $\mathsf{ifc}_C(\Xi) = \Sigma$, the specification (939) follows the paper (`4-relation.tex:353`) with $\Sigma^\top$. The log should be aligned. Theorem 8.3(2) then needs `P_credit_up` to pass from the map with interface $\Sigma$ to one with $\Sigma^\top$; say so.

L3. Unused definitions and lemmas: $W \oplus_\rho \Phi$ (249, manifest `swgrow`, new) is never used; `e_contract` and `typed_subst` are new lemmas with no consumer in the specification.

L4. Definition 7.5 (817) calls the update a function of the event and the map, while creation and spawn choose. Say that it is deterministic in every credit, which is what R3.4 asks.

L5. The fact context holds instances $\Phi[\bar x]$, but E-Gen-Imp (521), E-Open-And (557), E-Inst-Imp and E-Conj write $\Gamma, \Phi$ and $\Gamma \vdash \Phi$ with a bare constraint.

L6. Name clashes in the Rocq namespace: the manifest's `own` (the map) against the record field `own`, `pt` (the lookup) against the field `pt`, and `erase` reused for annotated terms while the old `erase` becomes `unname`.

L7. Rules O-*, Q-*, Cr-*, Lower-*, Ord-*, P-Act-*, P, P-Zero and E have no manifest entry of their own; they sit inside `Step_t`, `Step_p`, `cslack`, `lower_ty`, `ord` and `istep`. Under the convention of Section 1 and R7.3 the map then cannot name them. Either the convention applies to constructors only, or the clauses get names.

L8. 398 says the routine operation rules go to the appendix, but the appendix holds the data rules and E-Select, E-Branch, E-Spawn and E-Force stay in the body. 302 says lowering asks $a \leq m$ of each end; Lower-Credit asks $\varepsilon \leq a$.

L9. R6.3 says variadic type binders become chains; the specification (152) turns only $\forall\bar\alpha$ into a chain and keeps the point binders variadic, as the trial's hybrid signature recommends. Confirm.

L10. The current `new_ok` (`static/Contexts.v:486`) asks `acyc_new`, the tree condition with the bridge condition `cons_open`; the specification (494) asks $\mathsf{acyc} \land \mathsf{conserv}$. `Contexts.v:252` calls `conserv` the declarative form of the bridge condition; the equivalence should be a lemma, or the bridge form kept.

## Hard rules, R6.2 and the questions

No clause of the relation is syntactic beyond the value case and the shape of a terminated process, which the current relation has too; `owned` reads the steps of the configuration and not its terms. No typing rule has a semantic premise, owners are never read from terms, points occur only in types, choice is primitive, E-Discard asks $\Skip$ and E-Close $\Close$. "Credit" is used throughout, "slot", "price", "priority" and "layer" for credit do not occur, and $\geq$ is never called subtyping. Numeric subscripts on protocols in the choice rules match `paper/gen/notes.tex`.

R6.2: the checker's scope at Definition 10.1 now follows the count; the program logic is M4.

Questions: Q7 (GrowRing, R5.1), Q8 (session instances, R5.2), Q10 (head of the lock-free judgment, R7.2), Q11 (credit, R7.1) and Q12 (stages and gates, R8.4) asked about decided entries and are removed. Q9 is now Q7 and states R6.2's counted scope and the program logic. SDual is Q4 and R3.7 is Q1. The remaining seven are each answered by one of at most four options, recommendation first.

## What this review changed

The edits to `design.tex` are these. Definition 10.1 states the checker scope of R6.2; "tied to the syntax" in Definition 7.4 became "tied to the configuration, through the steps"; O-Beta is indexed by the label $\mathsf{beta}$ instead of $\beta$, the index letter; two uses of "obligation" in the paragraph on `arrive` are reworded; the overfull displays (up to 199 pt, which ran off the page) are broken into rows, so that the largest remaining overflow is 36 pt. In the manifest, the duplicate name `frame` of the frame lemma became `E_frame`, and `lf_sems` is no longer replaced twice. From `open-questions.md` the decided questions are removed, Q2 lost its third option, which restated the first, Q3 and Q5 point to H2 and H4, and the rounds are regrouped. The PDF is rebuilt. No design substance was changed.

## Resolution

Each defect was resolved in the form the current Rocq proves sound where one exists. Line numbers above refer to the reviewed draft.

H1. The thread view $\Xi|_i$ is now $\Xi$ on $\Xi(i)$ with owners dropped, entries without protocol kept. $\mathsf{below}$ reads of the acted end only its point and of every other end its point and whether it is idle, so it applies to environments and to thread views alike, and an entry without protocol is never idle. Thread readiness therefore sees restricted ends, as `hready` does.

H2. E-Gen-Sess is back in the current form, a typing at every instance of the mode plus $\vdash \forall\alpha.T\ \mathsf{wf}$. Lower-Idle conflicts with the algorithm, which checks a generalisation once and needs `typed_sinst`, so the static lowering is again Lower-Skip, truncating idle ends at 0, while the two lowerings of the relation keep idle ends (R3.8 for E and P). The extension of R3.8 to the static side is withdrawn from the departures section, and Q3 now asks the choice, option 1 being today's E-Gen-Sess with Lower-Skip.

H3. Theorem 5.4 now has two items. The first is `conservative` and the paper's `thm:conserv`: at all-$\infty$ annotations the judgment at mode DF holds for some cost iff the cost-free deadlock-free judgment holds, the latter defined in the Rocq as the former at erased annotations with its rules as lemmas. The second is the erasure `typed_dftyped` from either mode to the cost-free judgment, which the remark needs. The claim about the process judgment is dropped. The manifest has `df_typed`, `ty_inf` and `typed_erase`.

H4. The boundary judgment stays, and exactly the rules that choose a type carry one premise $\vdash T\ \mathsf{wf}$: E-New and E-New-At (protocol), E-Abs (argument), E-Inj (sum), E-Rec (box type), E-Eqv (target) and E-Gen-Sess (quantified type). Each carries R2.5 in its margin tag, Definition 4.3 and `typed_wf` say so, and Q5 asks the form with this one recommended. E-Box gets no premise, since its type comes from its body and the invariant covers it; E-New-At is included because it chooses its protocol as E-New does.

M1. A new $\vdash_\mu s\ \mathsf{inst}$ (Rocq `inst_ok`, a field of `Mode`) asks a well-formed instance that at DF is its own erasure, as `sinsts` does. E-Gen-Sess, E-Inst-Sess and V-Forall-Sess use it.

M2. The first part of $\mathsf{forget}_D$ is now unshaded, so at DF it drops every entry of $D$ and at LF it keeps the live ones without protocol. $\mathsf{wf}_C$ says that at DF no entry belongs to a restricted channel, and semantic P-Term adds the creation entries of $C_0$ only at LF.

M3. Definition 9.2 calls the equivalence check fuelled, sound and incomplete (R5.3). Theorem 9.3 is now "Soundness and completeness": `alg` is sound and complete relative to the fuel, neither judgment is claimed decidable, and the elaboration is sound and complete relative to the fuel. Manifest statements of `sequiv_fuel`, `alg_correct`, `elab_correct` and stage 9 follow.

M4. Definition 10.2 is now a paragraph marked as an optional item pending the open question; stage 10 no longer lists the program logic; a semantic example that is neither typed nor finite state is proved on E by hand. `wp`, `wp_bind`, `wp_frame`, `wp_op` and `E_frame` moved into a manifest section `optional`, each with an `optional` field. Q7 now recommends this as option 1.

M5. design.tex and open-questions.md no longer cite reports, the log by file, or current Rocq files and lemma names; descriptions replace them (the two deadlock-free examples for the checker are described by what they do). Decision ids stay. Every `replaces` field moved from manifest.json into rocq-map.json (format `rewrite-rocq-map/1`, sections mirroring the manifest, name to current Rocq name or null), which stays here and is not handed over. Every `\rocq{}` name in design.tex is now a manifest name or a Rocq library name.

M6. `tfree` now contains the point and session quantifiers over end-free bodies and every implication at $\top$, as the current `tfree`, so lowering an unlimited implication is defined by Lower-Free. Unit is again not unlimited, as in the current `unlimited` and the paper.

Low. L1: `acts` is the paper's own macro name for the head condition, so the manifest name stays and R2.4 is read as keeping the premise. L3: $W \oplus_\rho \Phi$ and `swgrow` are removed. L4: Definition 7.5 now says the update is deterministic in every credit, a creation choosing only point, tickets and bounds. L5: a convention after the order judgment reads $\Gamma, \Phi$ as $\Gamma, \Phi[\bar\iota]$. L6: the map is `own_map`, the lookup `pt_of`, the annotated erasure `erase_annot`. L7: Section 1 now says the convention names constructors, definitions and lemmas, the constructors of Cr-*, Lower-* and Ord-* have manifest entries, and O-*, Q-*, E, P and P-Zero are clauses named through their definition. L8: the operation paragraph says that only the data rules go to the appendix here, and the lowering paragraph states both conditions. L2 is resolved in the specification, where Theorem 8.3 now names `P_credit_up` for the passage from $\Sigma$ to $\Sigma^\top$; aligning R7.2 in the log with $\Sigma^\top$ is left to the author. Left open: L3 for `e_contract` and `typed_subst`, which have no consumer in the specification; L9, the variadic point binders; L10, whether `conserv` is proved equivalent to the bridge form of the creation condition or the bridge form is kept.

R3.7 after the release-only experiment. The ghost move is now a release with no acquisition, still empty after offers and links. $\mathsf{matched}$ asks a released sent end of a restricted channel to be idle in place of pairing it and keeps its credit condition; $\mathsf{arrive}$ and $\mathsf{matched}$ stay. `acq` is removed from the manifest. Q1 asks whether the release may run after every event; it recommends that uniform form, pending a proof, while the specification states the form with the exception.

The PDF builds without errors at 26 pages. The largest remaining overflow is 36 pt into the margin column, and no display passes the page edge.
