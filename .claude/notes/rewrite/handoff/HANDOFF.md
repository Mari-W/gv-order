# Handoff

This file goes to `.claude/docs/HANDOFF.md` in the new repository.

## Goal

Mechanise GV≺ from scratch in Rocq, with as little code and as much modularity as the subject allows, and with the Rocq as the one source of truth for the proof map, the paper TeX and the slides (see `CLAUDE.md`). An earlier mechanisation exists but is deliberately not given to you. The design is settled and written down in `.claude/docs/spec/`, but it grew through long drafting and carries technical depth that a reader should not need. Your first job is to make it cleaner: clearer definitions, better readability and wording, and less bookkeeping in what the paper shows, with the same theorems.

## Features of the earlier system

The language is GV, a linear functional language with session-typed channels, extended so that a well-typed program is deadlock free and, in a second mode, lock free.

- Terms: variables, unit, functions and application, pairs and sums with their eliminators, recursive thunks (boxes) with `force`, and operations on channel ends: `new` (create a channel, giving both ends), `send`, `recv`, `close`, `select`, `branch`, `link` (forward one end to another), `spawn` (run a thunk as a new thread), and `discard` of an end whose protocol is finished.
- Session types are context-free: send and receive of a payload, internal and external binary choice, sequential composition, `Skip`, a closing action, recursion µα.S, session variables α and their duals, and duality.
- Points: every end type carries a point, an abstract instant in an order, and a thread may wait on an end only if that end's point is below the points of every other end it holds. Points shift with each action on an end and are dualised across a channel. Types quantify universally and existentially over points and carry order constraints (C ⇒ T and C ∧ T). Function and box types carry points that bound when they may be called.
- Lock freedom adds credits and tickets to end types and costs to function types, so that an end that is waited on is eventually acted on. Types are compared up to equivalence of session types with slack in the credits.
- Polymorphism over session types.
- A process is a set of threads with restricted channels, typed in a world of points.
- The theorems are proved by a step-indexed logical relation (semantic typing of values, terms and processes, composable across parallel composition and restriction), from which the fundamental theorems give soundness of typing, and adequacy gives deadlock freedom and lock freedom. The relation also proves programs safe that the static system rejects.
- An algorithmic, bidirectional version of typing with annotations was planned.

## What you have

- `.claude/docs/spec/design.tex` and its PDF: every definition, rule and theorem of the settled design, without prose.
- `.claude/docs/spec/manifest.json`: the definitions and theorems with a one-line statement each, in sections that follow the paper.
- `.claude/docs/spec/stages.md`: a plan for the mechanisation in stages with the author's gates, which you may revise once the cleaned design is agreed.
- `tools/remote/`, the remote build script and the image it builds in.
- An earlier version of the project, at `~/proglang/research/rocq/gvsharp-lr-df` (branch `key-ideas-section`, with uncommitted edits). Copy from it only what you need, such as the paper's notation and macros or tools like `gv2tex`, and never edit that repository. Its paper and Rocq describe an older system, so do not take definitions from them. `REVIEW-v3-2026-12-11.md` there is confidential and is never copied.

## How to start

First write a cleaned paper version of the specification as TeX definitions, rules and theorem statements, without explanatory prose: fewer and simpler definitions where possible, names and wording from the literature, bookkeeping moved out of statements into lemmas, and the same theorems. List every change in plain terms with its reason, and present the list to the author in rounds of at most four questions with your recommendation first. Some conditions that look like bookkeeping are needed for soundness. Drop a condition only if the mechanisation goes through without it, or after asking the `[gvorder] answers` session whether it was needed. Only after the author has agreed the cleaned version, start the Rocq, which states that version as it reads on paper.
