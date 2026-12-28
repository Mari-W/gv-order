# Re-choosing the points of restricted ends at τ steps (core), 2026-12-28

Branch `repoint`, from main 869da58b. The composition files (compat/Fusion.v,
compat/Connect*.v) are ported separately on `repoint-compat`.

## The definition (relation/Relation.v, commit 34d37c62, lemmas added in 3a083624)

```coq
Definition hrepoint_at (W : world) (q : config) (o : cend) (he he' : hentry) : Prop :=
  he.1 = he'.1 ∧ he.2.1.1 = he'.2.1.1 ∧ he.2.2 = he'.2.2 ∧
  (ech o ∉ q.1 → he.2.1.2 = he'.2.1.2) ∧
  (∀ s, waits q s o → w_le W he'.2.1.2 he.2.1.2).

Definition hrepoint (W : world) (q : config) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧ ∀ o he he', Ξ !! o = Some he → Ξ' !! o = Some he' → hrepoint_at W q o he he'.

Definition htau (cm : option mode) (W : world) (ev : event) (q q' : config) (Ξ Ξ' : held) : Prop :=
  match cm with
  | None => mproj (hifc q'.1 Ξ') = mproj (hifc q.1 Ξ)
  | Some _ => ∃ Ξ0, hnext q.1 ev Ξ Ξ0 ∧ hrepoint W q' Ξ0 Ξ'
  end.

(* in mq_tau *)
    Definition mq_tau (ev : event) (q' : config) : Prop :=
      q'.1 ## chans_of (mproj (hifc q.1 Ξ)) → ∃ W' Ξ', W ⊑ W' ∧
        htau cm W' ev q q' Ξ Ξ' ∧ mat_cost_P n (ev_cost κ ev) Pl X W' Ξ' T q'.
```

`htau` takes the world W' of the successor as a new second argument. Only τ
steps re-choose; the offers (`mq_close`, `mq_select`, `mq_branch`, `mq_link`)
and Q-Discard keep plain `hnext`. Holder, protocol, credit and tickets of every
entry stay. A point changes only on an end of a channel restricted in the
successor q'. An end on which some thread of q' waits keeps its point or
takes one below it in W'. The dual tie of restricted points is `hk_dual` of
P-Held at q', and readiness at q' is asked by P-Ready as before. The identity
is a re-choice (`hrepoint_refl`), so every proof that builds a τ step keeps
working with `htau_some`.

Lemmas in Relation.v: `hrepoint_refl`, `htau_some` (an `hnext` is an `htau`
at mode Some), `hrepoint_id` (without restricted ends of q' the re-choice is
the identity).

## Conservativity of the world extension

No condition was added. The extension `W ⊑ W'` of the τ clause is already
conservative over the points of W when W is ranked: `wext` keeps the rank of
every point of W, and at a ranked world the order between two of its points
is the order of their ranks. This is now `wext_conservative` in
types/Worlds.v (W ⊑ W' → wranked W → rin W x → rin W y → W' ⊢ x ≺ y →
W ⊢ x ≺ y). Lock-free adequacy assumes a ranked world, so every world of a
run is ranked.

At a strict world `W ⊑ W'` only asks monotonicity, so a τ step may add facts
between old points, but that was already so for every τ step, creation
included: the relation itself places no conservativity condition on
creation. Creation is constrained only on the typing side, by what the
fundamental lemma chooses (`gen_new_sem`, `acyc_new_sem`, `new_sem` in
relation/MRedex.v, and the opening conservativity in static/PointSubst.v).
The names `wext_fresh_join` and `cc_ok` do not exist in the repository.

The worry that two components derive opposite facts and their joined world
has a cycle needs a proof that joins two independently extended worlds. None
does: the semantic composition (compat/Connect*.v, Fusion.v) keeps one world
W1 for both components, a τ step of one component extends it to W', and the
other component moves to W' by monotonicity of P. There is no `⊔` of
semantic worlds in compat/, relation/ or lockfree/. The static join
(`swjoin`, static/ConnectN.v) is taken once, at typing time. A condition would
be needed only if the composition agent finds a proof that joins worlds.

## What changed and what is proved

- lockfree/Criterion.v: `Hstab` is now
  `we (S k) t = we k t ∨ R (we (S k) t) (we k t)`. In `core` a drop of the
  rank of t while it waits is closed by the outer induction hypothesis on the
  rank at position S k (`Hkeep`); the invariant up to the first hit carries
  "or t takes part later" instead of a decidable rank drop, so R needs no
  decidability. `lf_run_criterion` keeps its statement except for `Hstab`.
- lockfree/PAdequacy.v: `hnext'` takes the world and both configurations
  and adds the re-choice, `PX_step` and `PX_step'` return the map before the
  re-choice and the re-choice, `closed_repoint` keeps `closedX`, `PX_acc`,
  `prun` and the run section follow. `lf_stab` now proves
  `we (S k) t = we k t ∨ wchain_lt wk (we (S k) t) (we k t)`: the update keeps
  the point of the awaited end (`next_keep`, the link cases as before), and the
  re-choice keeps it or lowers it in `wk (S k)` because t waits on that end in
  `r (S k)` (`waits_of`). `lf_fuel` reads holders and credits through the
  re-choice (`hrepoint_lookup`, `hrepoint_in`, `hrepoint_dom`); its statement
  is unchanged. `next_keep`, `closed_next`, `link_cases`, `link_off_keep` keep
  their statements and are applied to the map before the re-choice.
- soup/LFAdequacy.v: its `lf_stab` (equality) is passed as the left disjunct.
- relation/MPClosure.v: `hrepoint_rl` (relabelling keeps a re-choice, through
  `waits_rl`); the τ case of `Pm_relabel` relabels the re-choice. `hnext_rl`
  is unchanged.
- compat/PTermLF3.v: the τ cases use `htau_some` (identity re-choice).
  PTermLF2/4/5 needed no change.
- examples/LFValueDep.v, LFFlagPair.v: `htau_some`. examples/ThunkWait.v:
  `tw_tau_beta`, `tw_tau_force` destruct the re-choice and remove it with
  `hrepoint_id` (the configuration restricts no channel).

## Checks and their status

Built on ahumoa with `tools/remote/build.sh`.

- Compiled as .vo against the committed sources only: all of relation/
  (Adequacy, Closure, MBind, MClosure, MFund, MMono, MPClosure, MRedex,
  MRename, MRules, MSem, MSub, MTeq, Readiness), lockfree/Criterion.v,
  types/Worlds.v, soup/LFAdequacy.v.
- lockfree/PAdequacy.v, compat/PTermLF3/4/5.v, examples/LFValueDep.v,
  LFFlagPair.v, ThunkWait.v depend on compat/Fusion.v (PAdequacy through
  `Fusion.Pm_gfuse` in `PX_rename`, the others through PTerm → ConnectP →
  Connect* → Fusion). They compiled as .vo with no error on top of a local,
  uncommitted scaffold of compat/ (below). Nothing in my files is admitted.
  They are therefore checked modulo the compat port: until `repoint-compat`
  lands they do not build on `repoint` alone.
- `Print Assumptions` of the examples in that scaffolded build lists only
  scaffold admits (Fusion.tau_by, tau_beta, tau_spawn, tau_msg, tau_close,
  tau_choice, tau_link_fin, link_held, Pm_cup, ConnectTau.link_held_side,
  ConnectLink.tau_all); excluded middle and functional choice stay explicit
  hypotheses, no other axiom. `plf_adequacy` has the same shape and goes
  through `PX_rename`, hence through Fusion; its clean `Print Assumptions` needs
  the ported Fusion.

## The compat scaffold, for the composition agent

The scaffold is `.claude/notes/redesign/repoint-harness-2026-12-28.patch`
(a diff against `repoint`, never committed as Rocq source). It has two parts.

1. Statements: every `htau cm …` gets the world, `W'` where the statement
   binds `∃ W'`, `W1` otherwise. Files: ConnectCross (2), ConnectMsgM (4),
   ConnectSteps (4, two of them inside proofs), ConnectLink (9), Fusion (3:
   `TAUq`, `self_close`, `self_choice`).
2. Proofs replaced by `Admitted` (scaffold only). Those marked (*) were reached
   by the checked theorems and certainly break; the others I admitted in
   advance from reading and did not test.

| lemma | why it breaks | likely repair |
|---|---|---|
| Fusion `tau_by` (*) | eliminates a τ step of p, now with a re-choice | transport the re-choice through `gren h'`, `hforget D'` (new `hrepoint_gren`, `hrepoint_hforget`; waits of q from waits of p by `crel`) |
| Fusion `tau_beta`, `tau_spawn`, `tau_msg`, `tau_close`, `tau_choice`, `tau_link_fin`, `link_held` (*) | build or destruct `htau` as `hnext` | identity re-choice (`htau_some`) when built; pass the re-choice through `tau_by` when destructed |
| Fusion `Pm_cup` (*), τ bullet | `hnext_cup` gives an `hnext`, the hypothesis now has a re-choice | `hrepoint` commutes with `hcup` (credits only): a lemma `hrepoint_cup` |
| Fusion `self_close`, `self_choice`, `self_msg_some` | statement takes the world; the step is two offers of p fused into a τ | identity re-choice |
| ConnectTau `link_held_side` (*) | destructs a component τ link as `hnext` | as `tau_l1` |
| ConnectLink `tau_all` (*), `link_swap`, `tau_link_own1/2` | destruct a component τ step (link) | carry the component re-choice through `csub` renaming and `hforget K (· ∪ Ξ2)` |
| ConnectLink `tau_link_ext1/2` | statement; the composite builds the step | identity re-choice |
| ConnectSteps `tau_l1`, `tau_l2` | a component τ step becomes a composite one | a frame lemma: `hrepoint W q1' Ξa Ξb → hrepoint W (qconn q1' q2 K) (hforget K (Ξa ∪ Ξ2)) (hforget K (Ξb ∪ Ξ2))`, using that waits in `qconn` are waits of a component and that a component's restricted channels stay restricted |
| ConnectMsgM `tau_close12/21`, `tau_choice12/21`, ConnectCross `tau_msg12/21` | statement; cross-cut synchronisations built by the composite | identity re-choice |

A remark on direction. In every composition I saw, the restricted channels of
a hypothesis stay restricted in the conclusion (fusion and the cut only
restrict more), so a hypothesis's re-choice is always admissible in the
conclusion, and the conclusion may always choose the identity on the cut.
A proof that goes the other way (a restricted channel of the hypothesis
becomes an interface channel of the conclusion at a τ step) would break; I
found none, and offers, which do open channels, do not re-choose.

## Open

- The compat port (`repoint-compat`), after which `plf_adequacy` and the
  files above build on their own, and `Print Assumptions plf_adequacy` can be
  read clean.
- Nothing uses the new freedom yet: every proof that builds a τ step chooses
  the identity. An example that needs a re-choice (a thread whose awaited
  restricted end must move below a fresh point) would show the gain.
- The condition on waited ends uses `waits`, which also counts link redexes;
  this asks more than adequacy needs and is harmless for the identity.

## Unsoundness

I found no reason the idea is unsound for adequacy: the criterion only
needs the rank of a waiting thread to stay or drop in the order of the run,
and the drop is in `wk (S k)`, a world of the chain. The one place where the
fixed points were used was `lf_stab`.
