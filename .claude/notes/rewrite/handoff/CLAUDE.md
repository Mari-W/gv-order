# gvorder-lr-df

This repository is a from-scratch Rocq development of GV≺, a session-typed functional language with points (priorities) in its types, and of a step-indexed logical relation that proves deadlock freedom and lock freedom. The settled design is in `.claude/docs/spec/`; it is cleaned up here with the author before the Rocq states it. The current state of the work is `.claude/docs/HANDOFF.md`.

## One source of truth

The Rocq is the only source of truth. Everything else is produced from it or checked against it.

1. The proof map is a browsable page of the chosen definitions and theorems, in sections that follow the paper. Every entry is clickable and leads to its Rocq statement and its dependencies, and an entry may carry accompanying text. The map follows one principle that a reader can state in a sentence, for example that it shows exactly the entries of a curated manifest, each checked against the compiled Rocq (`.glob`), in one fixed viewer. It is never hand-written JavaScript that copies Rocq content.
2. The paper source holds the TeX of every definition, rule, theorem and example, produced from or checked against the Rocq. It holds no explanatory prose and no introduction, because the author writes those.
3. The slides show the same definitions, rules, theorems and examples as the paper, without text.

A change to a definition is done when the Rocq builds and the map, the paper TeX and the slides agree with it.

## Readable Rocq

The Rocq must read like the paper. Definitions and theorem statements in particular use the paper's names, its argument order and its notation (via Rocq notations), so that a reader can put the two side by side. Proof bookkeeping stays inside proofs and auxiliary lemmas, never in the statements that the map and the paper show. A name means the same thing in the Rocq, the map, the paper and the slides.

## Talking to the author

Never refer to anything only your own documents know: no file under `.claude/docs`, no note, no report, no decision label, and no Rocq lemma name, unless the author has seen it in this conversation. When a decision or result matters, explain it again in plain mathematical terms, with the reason, as if for the first time.

Your own documents live in `.claude/docs`. When a procedure repeats (building, regenerating the map, extracting the paper TeX, checking the manifest), ask the author whether to turn it into a skill, and write the skill together.

The author decides the design. You may decide only small technical matters that the agreed design already settles. Ask about everything else, in rounds of at most four questions with your recommendation first. A separate session named `[gvorder] answers` answers short factual questions about the earlier development; it passes decisions to the author and gives no documents.

## Design rules

- The logical relation has no syntactic clauses beyond "v is a value". Typing rules have no semantic premises; semantics enters only through the fundamental theorems.
- Points appear only in types. Use the fewest rules that keep the expressiveness, and derive or encode before adding a rule. Choice (select and branch) is primitive.
- Terminology: "credit", never "obligation", "priority" or "layer" for it. Never the words "slot", "price", "soup", "hop", "tick", "refill" or "holder". Type equivalence with credit slack is never called subtyping. Record fields are written σ.κ, and primed names are used rather than S_1.

## Work and builds

- Run every build in the background, never blocking the session. Builds run remotely with `tools/remote/build.sh` (host ahumoa by default, `-H apua` capped at 40 GB, or `-H laptop`, the author's laptop, once it has the `gv-order-deps` image), never on the machine the session runs on. The script keeps one remote tree per checkout and branch, so later builds there are incremental. A stack overflow means retrying with `ulimit -s 1000000`, not unlimited.
- Agents build the files they touch and their direct dependents, commit, and report. They never run or wait for a full build. The orchestrating session runs the full build in the background while new work starts, and only a red build reopens a result. A clean git merge can still break proofs, so every merge gets a full build.
- At most three agents run at once. A Fable agent runs only with the author's explicit yes for that run.
- Work goes into the repository and gets committed, never into `/tmp`. Add files by path, never `git commit -a`, because the author edits files in the same checkout. Never commit the author's uncommitted paper edits.
- Main stays green and is pushed. Experiments live on branches or worktrees.
