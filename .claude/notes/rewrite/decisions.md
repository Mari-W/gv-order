# Decisions for the rewrite

Each entry has an id, the decision, its status, what it depends on and what it affects. A later change to an entry reopens every entry that lists it under "depends on". Sources are the reviews in `.claude/notes/redesign/rewrite-semantic-review-2026-12-20.md` (S) and `rewrite-static-review-2026-12-20.md` (T), and the state-maps proposal `state-maps-proposal-2026-12-19.md`.

## Settled earlier

| id | decision | date | depends on | affects |
|---|---|---|---|---|
| R0.1 | Discard for Skip ends, close only at End | 2026-12-19 | | R1.1 |
| R0.2 | Type equivalence E-Eqv with slack in E-Abs, E-Box, E-App, E-Send, never called subtyping | 2026-12-19 | | R2.x |
| R0.3 | E-Open split into E-Open-Ex and E-Open-And | 2026-12-19 | | R2.x |
| R0.4 | No syntactic clauses in the relation (only "v is a value"), no semantic premises in typing rules, owners never read from terms nor added to the semantics | standing | | all |

## Language

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R1.1 | Operations are `Op k v`, with `new ()` among them (send, recv, close, select, branch, link, spawn, force, discard, new). The paper shows one plain rule per operation, routine ones in the appendix | decided 2026-12-20 | R0.1 | R2.1 |
| R1.2 | Select and branch stay primitive. CFST distributes choice over sequencing (T §1), so the encoding fails | decided 2026-12-20 | | |

## Static system

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R2.1 | Fused end types `S_x^{a,m,u}`, points only in types | decided 2026-12-20 | | R3.1 |
| R2.2 | E-New and E-New-At stay two rules (no equality facts, no scope rule for fresh points) | decided 2026-12-20 | R2.1 | R5.1 |
| R2.3 | Remove the runtime end environment Θ from the term judgment. P-Term takes ends `os`, a source typed over variables, the thread e[os], and credit ≤ tickets for the interface ends. The fundamental theorem is stated over closing substitutions. Prove uniqueness of the source first, since P-Term inversion and the rejection proofs must run over the source term | decided 2026-12-20, experiment positive, Rocq compiles with no axioms (`no-theta-2026-12-20.md`) | R0.4 | R4.x, R6.x |
| R2.4 | Keep `lhead` on E-Link | decided 2026-12-20 | | |
| R2.5 | One well-formedness judgment at P-Term, at every annotation and every session instance, plus one premise ⊢ T wf on each rule that chooses a type (E-New, E-New-At, E-Abs, E-Inj, E-Rec, E-Eqv, E-Gen-Sess). `unlimited` is structural through ∃ and ∧, so E-Open-Ex and E-Open-And have no extra premise | decided 2026-12-20 (spec Q5) | | |

## Semantic state

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R3.1 | One map in the figures, defined per mode. Deadlock freedom: interface ends only, each with protocol and point. Lock freedom: also internal ends, without protocol (written ·), every entry with owner, point, credit and tickets | decided 2026-12-20 | R2.1 | R3.x, R7.x |
| R3.2 | One relation, deadlock freedom as the instance at mode None, no plain copy and no bridge | decided 2026-12-20 (S1.1) | R3.1 | R6.x |
| R3.3 | Entries as a record with named fields. At mode None the owner is an unread field, not an option | decided 2026-12-20 (S1.2, S1.4) | R3.1 | |
| R3.4 | Deterministic credit updates, justified by `Pm_cup`. The value side needs a matching lemma | decided 2026-12-20 (S2.1) | | R6.2 |
| R3.5 | P-Held split into `wf C Ξ` on the map and the clauses that read the configuration | decided 2026-12-20 (S4.2) | R3.3 | R3.7 |
| R3.6 | One "below" definition for terms and threads. Thread readiness stays a clause of P over every pending action, since lock-free adequacy reads it at a thread stuck on a restricted end that never steps | decided 2026-12-20, amended (spec Q2) | | |
| R3.7 | The ghost step is a release without acquisition, run after every event, offers and links included. Q-Send asks a released sent end of a restricted channel to be idle (replacing the pairing conjunct, credit conjunct kept). `arrive` and `matched` stay. The uniform form is analysed, not proved (G1, G2 need acquisition); its proof is a task of the rewrite (`release-only-ghost-2026-12-20.md`) | decided 2026-12-20 (spec Q1) | R3.5 | |
| R3.8 | Idle ends treated alike in E and P. The static lowering stays Lower-Skip (truncate at 0) and E-Gen-Sess keeps a premise at every instance, so typing stays closed under session instantiation | decided 2026-12-20, scoped (spec Q3) | | |

## Algorithm

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R5.1 | Constraints are finite facts plus one-parameter templates, GrowRing kept only as GrowRingFin | decided 2026-12-20 | R2.2 | R6.1 |
| R5.2 | Instances of `∀α` are annotated | decided 2026-12-20 | | |
| R5.3 | A fuelled, sound, incomplete check of CFST equivalence in the executable checker | decided 2026-12-20 | | |
| R5.4 | No SMT for entailment, LP rankings only for acyclicity and well-foundedness, certificate checked in Rocq | decided 2026-12-20: LP ranking outside Rocq, certificate checked in Rocq, only for `ranked` and `rankable` with templates (spec Q6) | R5.1 | |

## Proof infrastructure

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R6.1 | Examples by computation where possible and a generic certificate checker for closed finite-state configurations. The program logic over E is optional, outside the ten stages until an example needs it | decided 2026-12-20, logic made optional (spec Q7) | R3.2, R3.4 | |
| R6.2 | The checker takes the closed finite-state examples where it replaces hand proofs: the lock-free ones (11 results, 2843 lines now, about 290 after, 1853 of them the two hand-written checkers) and in deadlock freedom only `SemBranch.v` and `TreeTopo.v` (389 lines, about 67 after). The other 27 closed deadlock-free examples stay as typing derivations, since deadlock freedom there follows from `soundness` in three lines. The checker needs a channel-renaming lemma for P once, and with acceptance up to a uniform shift of points it would also take the client–server loops. No current example needs the program logic of R6.1 (`df-example-count-2026-12-20.md`) | decided 2026-12-20 (spec Q7) | R3.2, R6.1 | R6.1 |
| R6.3 | Autosubst 2 (OCaml generator, patched for Rocq 9.2) generates term and session variables, points stay hand-written as external data (hybrid signature). Generated files and the support library are committed, the build never runs the generator. Variadic type binders become chains of single binders. The dual session variable is one variable constructor with a polarity flag, and duality flips the flag; Autosubst cannot put a flag on its variable constructor, so the Rocq encodes the flag as the low bit of the session index (α at 2a, α‾ at 2a+1, session binders bind the pair) with about 120 lines of glue (`PolarityGlue.v`, trial §6); lemmas on duality and unfolding then carry `paired σ`. The paper keeps the flag (`autosubst-trial-2026-12-20.md`) | decided 2026-12-20, polarity flag (spec Q4, author corrected from SDual) | R2.3 | R2.x |

## Names, presentation and tooling

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R7.1 | "Credit" everywhere, Rocq `fuel` renamed. Not "obligation", "priority" or "layer" (clashes, S §5) | decided 2026-12-20 | | R7.3 |
| R7.2 | The paper's lock-free judgment is headed by Σ and defined as ∃Ξ. ifc_C(Ξ) = Σ ∧ P(Ξ, q). The Rocq keeps P(Ξ, q) | decided 2026-12-20 | R3.1 | |
| R7.3 | One set of names across Rocq, map and paper. The map is a curated manifest of chosen definitions and theorems in sections that follow the paper, checked against `.glob`, shown by one fixed viewer | decided 2026-12-20 | | |
| R7.4 | Related work on HM(X) and DML dropped | decided 2026-12-20 | | |

## Process

| id | decision | status | depends on | affects |
|---|---|---|---|---|
| R8.1 | A Fable agent drafts the specification (`design.tex` in the paper's notation, `manifest.json` of every definition and theorem under its final name, sections following the paper) after the three experiments of 2026-12-20 report. An Opus agent reviews it against this log before the author sees it | decided 2026-12-20, Fable consent for this one run | R2.3, R3.7 | R8.2 |
| R8.2 | The rewrite lives in a separate repository. Name, location and remote to be confirmed before creation | decided 2026-12-20 | | R7.3 |
| R8.3 | The author reviews the specification as a PDF with decision ids in the margin, and decides in rounds of up to four questions. Answers go into this log at once, dependents are reopened | decided 2026-12-20 | | |
| R8.4 | Implementation in ten stages by Opus agents, statements before proofs, author gates at the specification and at the statements of typing and the relation. A final Fable minimality review only with fresh consent | decided 2026-12-20 | R8.1 | |
| R8.5 | The rewrite runs in a fresh Claude session in the fresh repository. The handoff is selective so that the new session rediscovers and looks for better alternatives without being primed. It gets `CLAUDE.md` with the standing rules, a short `HANDOFF.md` with goals, constraints and what the author decided, and the full approved specification (`design.tex`, `manifest.json`), but no reports, reviews or explanations from this repository, and no access to its documents. It may message a dedicated answer session, `[gvorder] answers`, started from `answer-agent-prompt.md`, which answers short factual questions as text only and passes every decision to the author. Before handing over anything beyond that, this session asks the author Revised 2026-12-22: the new session does not get the specification. It gets the standing rules (CLAUDE.md) and a HANDOFF.md with the goal and the features and rough syntax of the earlier system, and it rediscovers the design with the author first. The specification stays here. | decided 2026-12-20, revised 2026-12-22 | R8.1, R8.2 | |
| R8.6 | The new repository starts from a copy of the working tree of `~/proglang/research/rocq/gvsharp-lr-df` on branch `key-ideas-section`, uncommitted edits included, taken at handoff time. It gets a fresh history (one initial commit) and keeps `paper/`, `artifact/`, `docs/` and `tools/`. Left out are the old `theories/`, `NOTES-v3.md` and `REVIEW-v3-2026-12-11.md` (confidential). The remote is a new private GitHub repository under Mari-W, never the old `bordaigorl` remote. Its name is `gvorder-lr-df` | decided 2026-12-20 | R8.2, R8.5 | |
| R8.7 | Agents commit and report once their targeted checks pass, never waiting for a full build. The orchestrator runs the full build in the background while new work starts, and only a red build reopens a result. Holds here and in the rewrite, so it goes into the new `CLAUDE.md` | decided 2026-12-20 | | R8.4, R8.5 |
