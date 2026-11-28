# A lock-free example that only the relation accepts (branch lf-sem-example)

2026-11-28, from main at 97953611. Rocq in theories/examples/LFSemSpin.v,
map entry ex-spin (docs/explorer/map.json, after ex-flagpair), supplement
listing paper/gen/examples/ex-spin.tex.

## The program

```
spin       = force !(f = force f)
sp_thread  = let ∗ = case sb_not (inj₂ ∗) of inl w ⇒ w | inr w ⇒ (let ∗ = w in spin)
             in close d⁺
sp_partner = close d⁻
sp_config  = ({d}, {sp_thread, sp_partner})
```

sb_not is the negation of examples/SemBranch.v. The flag is always inj₁ ∗,
so the thread closes d⁺ after three β steps. The arm that spins is dead.
If it ran, the thread would hold d⁺ forever and the partner would wait
forever, so the dead arm is exactly what lock freedom must exclude.
Both arms read their binder: a unit is not unlimited (`unlimited` holds
of boxes only), so E-Unit under an unused unit binder does not type, and
an arm `inl _ ⇒ ∗` would be rejected for linearity, not for counting.

## Why the static system rejects it at every finite N

The rejection is counting alone. The order plays no part (one channel, no
facts).

1. Cost of spin is ∞ (`sk_spin_cost`, on the credit skeleton of
   static/Skeleton.v). E-Force costs c0 + 1 + c for a box of cost c. The
   box body is `force self`, so its cost c' satisfies c0' + 1 + c'' ≤ c'
   with c' ≤ c'' by subtyping of the self reference (box costs are
   covariant). For finite numbers that is impossible, so c'' = ∞, then
   c' = ∞ and the outer cost is ∞.
2. The dead arm `let ∗ = w in spin` costs 0 + ∞ (`sk_letu_cost`), and
   E-Case costs c0 + max(c1, c2) = ∞ (`sk_case_cost`).
3. E-LetU ages the context of the continuation by the cost of the case,
   `thage ∞ Θ2 Θ2'`, and d⁺ is in Θ2 (the case mentions no end). thage
   asks `∞ ≤ cr(d⁺) ∨ idle(S)` and `cr ≤ tk`. S is not idle because the
   continuation closes d⁺ (inv_close, inv_chan_sty, end_not_idle). So
   cr = tk = ∞ (`sp_thread_rejected`).
4. In a process derivation the tickets of d⁺ are finite: an interface end
   has (η o).2 ≤ N, an end of a restricted channel shares N with its dual
   by tsum_ok (`sp_thread_side_rejected`, through ptyped_one).
5. `sp_rejected`: ptyped_two splits the process into its two threads, one
   of which is sp_thread, and step 4 applies.

At N = ∞ the credit of d⁺ is ∞ and the derivation goes through:
`sp_df_typed : ∅ ⊢_(W_cl ⊔ W_cl) sp_config : TUnit` (spin at cost ∞ by
`spin_typed`, the flag by `flag_typed`, the case by `case_typed`), and
`sp_deadlock_free` by `soundness`. So deadlock-freedom typing accepts the
program and only the counters reject it.

A finite dead arm (k actions on another end while d⁺ is held) is not a
counterexample: N is universally quantified, and N ≥ 2k types it. Only an
unbounded dead arm, here a loop, escapes every bound. The pure spin is the
smallest such arm.

## Why it is lock free

The relation reads only the steps the thread takes.

- `sp_thread_E`: the thread is in `Em live (Some (Some 2))` at the
  tickets of d⁺ (credit and tickets 1, the half of N = 2), at every level
  and every model of the empty world. Three deterministic β steps
  (`Em_det` from `Em_beta`, through the frame `FLetU` with
  `det_beta_letu`) reach `let ∗ = ∗ in close d⁺` (the live arm `w` at
  w = ∗). β costs 0 at κ_L and
  leaves the counters and the frame alone. The continuation is typed
  statically (`live_typed`) and `lf_thread` puts it in E.
- `sp_thread_sems`: `lf_p_term_gen` makes the thread a component.
- `sp_partner_sems`: the partner by `cl_term` (examples/LFClose.v) and
  `lf_fundamental`.
- `sp_sems`: `lf_p_connect` over the cut {d}.
- `sp_lock_free : excluded_middle → functional_choice → lock_free sp_config`
  by `lf_sems_adequacy` at the join of two empty worlds.

No static derivation of the whole process or of the thread is used, only
of the live continuation and of the partner.

## Map and paper

- New verdict judgment `lfsem` ("semantically typed, lock free") in
  docs/explorer/ext/gv-page.js and gv-check.js. The existing `sem` badge
  says deadlock free.
- ex-spin carries `df: ok true`, `lf: ok false (E-Case)` and
  `lfsem: ok true`.
