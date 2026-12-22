# Handoff

This file goes to `.claude/docs/HANDOFF.md` in the new repository.

## Goal

Rewrite the mechanisation of GV≺ from scratch, with less code, more modularity and the Rocq as the one source of truth for the proof map, the paper TeX and the slides (see `CLAUDE.md`). The result proves, for the language of the specification, the fundamental theorems of the logical relation, adequacy, and deadlock freedom and lock freedom of well-typed processes, with no axioms.

## What you have

- `.claude/docs/spec/design.tex` (and its PDF): every definition, rule and theorem of the design, approved by the author. It says what to build, not how to prove it.
- `.claude/docs/spec/manifest.json`: every definition and theorem under its final name, in sections that follow the paper. These names are the names in the Rocq, the map and the paper.
- `.claude/docs/spec/stages.md`: ten stages with the author's gates. State all definitions and theorem statements of a stage before proving them, and stop at each gate for the author.
- `paper/`, `artifact/`, `docs/` and `tools/` from an earlier version of the project. The paper text there describes an older system, so take notation and macros from it, not definitions. There is no earlier Rocq in this repository on purpose.

## What is open

- The specification states that the release step of the ghost state runs after every event. This form is believed to hold but is not proved; its proof belongs to the relation stages.
- The polarity flag of session variables is encoded as the low bit of the variable index, because Autosubst 2 gives a variable constructor only an index. This encoding has been tried in a small trial, not in a full development.
- The algorithmic section of the specification states goals, not rules. Ask the author before designing it.

You are expected to find better solutions where they exist. When you depart from the specification, ask the author first and explain why.
