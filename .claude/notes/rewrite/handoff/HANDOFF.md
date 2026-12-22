# Handoff

This file goes to `.claude/docs/HANDOFF.md` in the new repository.

## Goal

Mechanise GV≺ from scratch in Rocq, with as little code and as much modularity as the subject allows, and with the Rocq as the one source of truth for the proof map, the paper TeX and the slides (see `CLAUDE.md`). An earlier mechanisation exists but is deliberately not given to you. You get the features below and `.claude/docs/system.md`, which states the language, the type system and the logical relation as they stand, but none of the reasons behind them, so that you judge the design afresh and find out first what could be done better.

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

`paper/`, `artifact/`, `docs/` and `tools/` from an earlier version of the project. The paper text there describes an older system; use its notation and macros, not its definitions. There is no earlier Rocq in this repository on purpose.

## How to start

First write a paper version of `system.md` as TeX definitions, rules and theorem statements, without explanatory prose. Then, before writing Rocq, work out the design yourself: what to keep, what to change or remove, and what would be more modular, understandable, principled or closer to the literature, and how to state everything so that the Rocq reads like the paper. Present your proposals to the author in plain terms, in rounds of at most four questions with your recommendation first, and write the agreed design down as definitions and theorem statements in `.claude/docs/`. The `[gvorder] answers` session can tell you short facts about the earlier system when you ask, for example whether an idea was tried and what came of it.
