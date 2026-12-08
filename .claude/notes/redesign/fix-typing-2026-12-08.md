# Static-side redundancies, 2026-12-08

Branch fix-typing, from main 99ad7595. Background in round2-merge,
`.claude/notes/paper/round2-B-2026-12-08.md` (B1 to B3),
`round2-A-2026-12-08.md` (A2, A3) and `fable-review-2026-12-08.md` (R1, R6,
R10).

## 0. Verdicts

1. B2, the lower bound of E-Pack at the witnesses. Resolved (commit
   4520c2e4). E-Pack and Syn-Pack lose the premise, the new lemma
   `lbx_pack_sem` derives it for both fundamental theorems, and
   soundness and completeness of the algorithm go through unchanged.
2. B1, one premise for E-Box. Not a pure simplification. The forms are
   equivalent at contractive contexts (`box_body_all`), but the
   fundamental theorems read the body at every instance as an induction
   hypothesis, and `typed_sinst` gives no subderivation. Rocq rule
   kept. Recommendation in 1.2.
3. A2, well-formedness in the type of static worlds. Resolved (commit
   405932e3). `sworld` carries `sw_wf` as a strict proposition, and
   `sworld_wf` disappears from every statement, the main theorems
   included.
4. B3, contractivity as well-formedness. Resolvable, plan only, about
   3k lines. A guard proof in `SMu` makes every type contractive, plan
   in 1.4.
5. The law x ≺ x̄⁺. Needs the author. Only `po_of_off` in the one-sided
   forwarder expansion uses it (three theorems), checked by a build
   that makes the law vacuous. Recommendation in 1.5.
6. A3 and R1, two world types. Resolvable, plan only, about 1.5k to
   2.5k lines. Sizes and the three differences in 1.6.

## 1. Details

### 1.1 B2, the first lower-bound premise of E-Pack

`e_pack` (static/Typing.v) and `a_pack` (algorithmic/Algo.v) lose
`lbx_below_h W Γ lb (heads (ty_inst xs T)) (hbot (ty_inst xs T))`.
They keep `length xs = m`, `hold_at W Γ C xs` and `ex_wf W Γ lb m C T`.

No static lemma needed the premise. Every typing lemma rebuilds E-Pack
from E-Pack, and the algorithm passes the premises through. Only the
two fundamental theorems read it, in the E-Pack case of `typed_sem`
(static/Fundamental.v) and of `typed_msem` (relation/MFund.v), and the
example Descent.v reads it in `PV_pack`. All three now use the new
lemma `lbx_pack_sem` (static/Fundamental.v). It opens the binder at
the semantic witnesses `σ <$> xs` with `hsat_open`, reads `ex_wf`
there with `lbx_sem`, and shifts back with `pclose_shift`. It is the
semantic form of the route that B2 proposed through `hinst_close` and
`lbx_below_h_hinst`. That route needs `PointSubstTyped.v`, which
Fundamental.v does not import.

Other files. The premise left `n_pack` (Embed.v), `d_pack`
(Conservativity.v), `spo_pack` (Descent.v, it now asks `ex_wf`), the
decision procedure (Decide.v, one conjunct less) and the construction
sites in Inversion.v, LetVar.v, Hiding.v, Sinst.v, PointSubstTyped.v,
Surface.v, Complete.v, LFFactoryEx.v and FactoryEx.v. Soundness and
completeness of the algorithm needed no new argument.

### 1.2 B1, one premise for E-Box

Not a pure simplification in the Rocq. The rule keeps its premise per
instance.

The two forms accept the same derivations over contractive contexts.
`box_body_all` (algorithmic/Sound.v:17) derives every instance from the
body at the fresh instance `box_inst (box_base k U Δ) k` by
`typed_sinst`, and it needs `lenv_contr Δ` and `tcontr U`. So the
single-premise rule is admissible from the current rule at every
contractive Δ, which covers every derivation that P-Term reaches.

The obstacle is the fundamental theorem. Its E-Box case reads the
induction hypothesis at every instance, `IH (sty_df <$> ss)` in
static/Fundamental.v (E-Box case of `typed_sem`) and the same in
relation/MFund.v (`typed_msem`). With one premise the hypothesis exists
only at the fresh instance. The other instances come from
`typed_sinst`, whose output is a new derivation and no subderivation,
so structural induction cannot reach it. Three ways around it, each a
port of the relation side and not of typing.

1. Strengthen the statement of `typed_sem` and `typed_msem` to every
   contractive session instantiation σ of the derivation, so that the
   E-Box case composes σ with the fresh renaming. Every case of both
   proofs then commutes σ with its rule, which repeats `typed_sinst`
   (Sinst.v:480 to 643) inside the two fundamental theorems.
2. Induction on the height of the derivation with a height-preserving
   `typed_sinst`. `typed` has no height, so this needs an indexed copy
   of the judgment.
3. A semantic substitution lemma for session variables in V and E.
   The relation has no environment for session variables, so V at
   `TSess (SVar a)` would need one.

A second, smaller cost. A rule that fixes the instance at
`box_base k U Δ` breaks weakening, because a larger Δ moves the fresh
base and weakening (static/Weakening.v) comes before `typed_sinst`.
The rule would quantify over every base above `box_base`, which is
again a family.

Recommendation. Keep the Rocq rule. The paper and the map may show the
single premise as a derived rule, with the deviation that the Rocq
quantifies over instances and `box_body_all` gives the equivalence at
contractive contexts. The map's E-Box block still shows the family
($\forall \bar s$), so I did not change it.

### 1.3 A2, well-formedness inside the static world

Every use. A full search found `sworld_wf` on 112 lines in 31 files.
Theorems and lemmas that took it as a hypothesis: `ptyped` (P-Term),
`p_term_half`, `ptyped_wf`, `ptyped_one`, `nptyped` (np_term),
`wok_join_iff`, `swf_ok_wok`, `sw_empty_wok`, `facts_const_wf`,
`sw_lt_pinst`, `sworld_wf_ren`, `swjoin_wf`, `swrestrict_wf`,
`lt_zone`, the section of `wf_join_iff` and `acyc_join_iff`,
`wrank_models`, `wmodels_exists`, `wstrict_of_models`,
`dmodels_exists`, `let_elim`, the section `facts` and `lbx_pack_sem`,
`Vrel_tsub`, `later_conv_tsub`, `gen_new_sem_of`, `acyc_new_sem_of`,
`new_sem_of`, `typed_sem`, `typed_sem_nm`, `typed_sem_df`,
`typed_sem_live`, `fundamental`, `fundamental_typed`,
`live_fundamental`, `live_fundamental_typed`,
`live_fundamental_ranked`, `sem_p_term_sw` and the section hypothesis
of `proc_gen`, `soundness_source`, `adequacy_sw`, `live_adequacy_sw`,
`Vm_tsub`, `Em_tsub`, `typed_msem`, `lf_thread`, `join_models`,
`lf_p_term`, `lf_sems_adequacy`, `lf_connect_adequacy`,
`lf_soundness_source`, and in the examples `typed_E_df`, `side_lookup`,
`bx_rejected`, `fact_needs_zero`, `cl2_hterm`, `lf_main_typed`,
`lf_main`, `ptyped_threads`, `J_step`, `J_acyc`, `J_wok`, `box_enter`,
`rx_chain_rejected`, `fjr_lf_rejected` and five sections of
Descent.v. Its first half `facts_const` was a hypothesis of 25 more
lemmas in PointSubst.v, PointSubstTyped.v, Inversion.v and LetVar.v
(`typed_pinst`, `cons_open_iff`, `opened_cons`, `inv_cont_ex` and
others).

The design. `sworld` gets a third field,
`sw_wf : ∀ x y, sw_facts (FLt x y) → sq (croot_in sw_consts x ∧
croot_in sw_consts y)`, where `sq` squashes a proposition into `SProp`.
The strict proposition matters. A field in `Prop` makes two worlds with
the same constants and facts equal only under proof irrelevance, and
`sw_ren_join` (static/Consts.v) needs exactly that equality, because
`set_map f (A ∪ B)` and `set_map f A ∪ set_map f B` are equal only
propositionally. With `SProp`, `sworld_eq` proves it with no axiom.
Membership of a constant base is decidable (`croot_in_dec`), so
`wf_facts` recovers the proposition from the squash, again with no
axiom. `mk_sworld A F H` builds a world from a proof `H : facts_in A F`.
The record `sworld_wf` is gone. `facts_const` stays as a definition
with the lemma `facts_const_all W`, and the library lemmas no longer
take it.

What changed in the theorems. Each statement lost its hypothesis and
says the same about every world. `ptyped_wf` now gives `wok N W`.
P-Term asks `wok μ W`. The examples define each world after the proof
that its facts sit at its constants, the proof they already had as
`W_wf`. A few example lemmas keep `facts_const W` as a hypothesis of
their own (SemBranch.v, Copycat.v, FlagPair.v, ThunkWait.v,
LFSemSpin.v, GenNew.v, ForkJoin.v). Their callers pass
`facts_const_all`.

### 1.4 B3, contractivity as well-formedness

Resolvable, plan only. The port touches more than 3k lines.

Where contractivity lives now. `tcontr`, `scontr`, `lenv_contr`,
`tenv_contr` and `contractive` appear on 541 lines in 37 files, most in
types/Contractive.v (149), static/Sinst.v (101), static/Embed.v (48),
algorithmic/Complete.v (27) and static/Conservativity.v (25). The rule
premises exist for one reason. `typed_sinst` needs contractive
contexts (examples/SinstStuck.v gives the two counterexamples), and
`typed_scontr` keeps derived types contractive only because E-Abs,
E-Inj, E-Box, E-New, E-New at a field, E-Sub and P-Term check what they
introduce.

Why a grammar does not do it. With context-free session types a
variable does not guard. `ugv a (SSeq s1 s2) = ugv a s1 || (sk s1 &&
ugv a s2)`, so μβ. α ; β is contractive only when α is not skippable,
and an instance α := Skip breaks it (SinstStuck.v, `ss_var_guard`). No
syntactic restriction on the body of μ captures this without losing
types such as μα. μβ. !T. α.

The plan that works. Let the guard live in the constructor,
`SMu (b : sty) (H : ugv 0 b = false)`, and keep nested μ guarded by
their own proofs. Proofs of a boolean equation are unique without an
axiom (`Eqdep_dec`), so equality of session types stays decidable and
needs no proof irrelevance. Every session type is then contractive by
construction (`scontr s = true` by induction), and every premise
`scontr S`, `tcontr T`, `lenv_contr Δ`, `tenv_contr Θ` and the clause
of `sinsts` become lemmas and leave the rules.

1. types/Types.v and types/Contractive.v. Change `SMu`. A smart
   constructor `smu b` returns `SMu b H` when `ugv 0 b = false` and a
   fixed contractive type otherwise. `sinst`, `sren`, `dual`, `sty_df`,
   `pinst_sty`, `unfoldS` and the erasure use it. SMu occurs on 29 lines
   in 10 files.
2. Lemmas that the smart constructor never takes its second branch on
   contractive instances. They exist today as the preservation lemmas
   of Contractive.v (`scontr_sinst`, `scontr_iter_sty_up` and their
   kin), restated about `smu`.
3. Drop the premises from `e_abs`, `e_inj`, `e_box`, `e_new`,
   `e_new_fld`, `e_sub`, `p_term`, `sinsts`, `a_lam`, `a_inj`, `a_box`,
   `a_new`, `a_new_fld`, `sub_box`, and the hypotheses `tenv_contr`
   and `lenv_contr` from `typed_sinst`, `ntyped_typed`, `let_elim` and
   the algorithmic theorems.
4. Remove the bookkeeping in Sinst.v, Embed.v, Complete.v, Surface.v,
   Decide.v (the decision procedure loses the `tcontr` tests),
   Conservativity.v and the examples (`contr_tac` and its uses).

Size. Steps 1 and 2 about 600 lines, steps 3 and 4 touch about 2,500
lines, mostly deletions. The decidability of `tsub` and the equality
instance of `sty` need care, because they recurse through `SMu`.

R10 (the algorithmic blocks show contractivity premises that the
declarative blocks leave to conv:implicit) disappears with this port.

### 1.5 The law x ≺ x̄⁺

The law sits in three places. `ws_dpo` is a generator of the order of a
static world (types/Worlds.v), program order `po` has the disjunct
`b = a‾⁺`, and through `po` it is part of every world of the relation
(`w_ord_po`, `w_lt`). `tree_step` and `new_step` (static/Contexts.v)
repeat it inside openings and creations, and `ranks_po` asks a rank to
grow along it.

The experiment. On a scratch clone (branch exp5-nodpo, not in this
branch) I made the law vacuous without changing any proof structure.
`ws_dpo` became `swstep W x x⁺`, the disjunct of `po` became `b = a⁺`,
`sw_lt_dpo` and `w_lt_dpo` state `x ≺ x⁺`, and the same in `tree_step`,
`new_step` and `ranks_po`. A proof that eliminates the law keeps its
case, and only a proof that introduces x ≺ x̄⁺ for its own sake fails.
I then repaired the failures that were only bookkeeping of the removed
case (a rewrite of a dual that no longer occurs, in PointSubst.v,
CopycatTwo.v, SemBranch.v, Ring.v and Copycat.v) and built with `-k`.

Result. Everything builds, including `strict_join_iff`'s successors
`wf_join_iff` and `acyc_join_iff`, every typing and relation theorem
and every example, with one exception. `po_of_off` (examples/Copycat.v)
states that two points with the same name and a larger offset are in
program order, whatever their polarity. Without the law it is false. I
admitted it in the experiment, and `Print Assumptions` over CheckAll.v
then shows it in exactly three theorems, `fwd_expand`,
`fwd_config_deadlock_free` and `fwdp_expand`. Each reaches it through
`W_f_lt_root0` or `W_p_lt_root0`, which say that the forwarder's world
orders two points of the shared constant 0 only by program order, used
by `cut_W_f_wok` and `cut_W_p_wok` to reduce the cut condition of
P-Connect to the partner's world. CopycatTwo's two-sided expansion
(`fwdp_expand2` and its variants) stays closed.

So no typing rule, no relation lemma and no soundness theorem needs the
law. The one proof step that needs it is `po_of_off` inside the
one-sided forwarder expansion. I read the facts of `W_f` without the
law, and the only chains between two points of constant 0 stay within
one polarity, because no fact leaves a negative point of constant 1.
So `W_f_lt_root0` should still hold, with a proof by a measure that
keeps the polarity, but I did not check this, nor the generic facts
`ffacts p` of `W_p`.

Recommendation. The law can leave the world order if
`W_f_lt_root0` and `W_p_lt_root0` are re-proved without `po_of_off`.
The port is small (Worlds.v, Contexts.v and the case repairs above,
about 40 lines) plus those two lemmas. I did not port it, because the
two lemmas are unchecked and the author asked only for the check.

### 1.6 A3 and R1, two world types

Resolvable, plan only, as asked.

The two types differ in three ways, and a merge has to settle each.

1. Consistency. `world` (types/Worlds.v:520) is a strict partial order
   by construction (`w_ord_trans`, `w_ord_irrefl`). `sworld` may hold a
   cycle, and only `wok` (P-Term and P-Connect) excludes it. Joins of
   typing worlds are formed before their consistency is known
   (`wok_join_iff`). A merged type keeps consistency as a predicate,
   and the relation then quantifies over consistent extensions only.
2. Bases. `world` has roots in `gset pname`, which includes the bases
   that the semantics creates (`aw_env` in compat/Redex.v:833 and
   `wgrow`). `sworld` has constants in `gset nat`, and after item 3 its
   facts relate constant-based points by construction. A merged type
   needs roots over `pname` and moves the constant-base condition into
   typing.
3. Rank. `w_rk` is the kind of R1. Typing has no rank. A merged type
   carries an optional rank function, as A3 suggests, and extension
   keeps it.

What the relation reads. The fields `w_ord`, `w_roots`, `w_rk` and the
constructor `World` occur only in types/Worlds.v and compat/Redex.v.
The relation reads worlds through `W ⊢ x ≺ y`, `⊑`, `rin`, `w_rank`,
`wranked` and `wstrict`, so its 95 files need no change if these keep
their statements. `wmodels` (78 uses in 13 files) and `wstrict_of`,
`dmodels_exists`, `wmodels_exists` disappear and become extension of a
typing world, `W ⊑ R`.

Size. Worlds.v rewritten (about 800 lines), Redex.v world creation
(about 100), the 13 files that use `wmodels` (Fundamental.v,
FundamentalProc.v, MFund.v, MSub.v, LFCompose.v and 8 examples), and the
lemmas that use `w_ord_irrefl` or `w_lt_irrefl` (8 uses in 7 files),
which then need the consistency predicate. About 1.5k to 2.5k lines.
R1 is settled by the same port, because the kind then lives on the one
type.

## 2. Changes in the Rocq and the map

Two commits on fix-typing, each after a full remote build
(`tools/remote/build.sh -B`) with 0 errors, `Print Assumptions` closed
for every printed theorem (393 in CheckAll.v, no axiom printed) and no
Admitted.

1. 4520c2e4, B2. Typing, algorithm, examples and the map blocks of
   E-Pack and Syn-Pack. Forced edit outside typing in relation/MFund.v
   (the E-Pack case of `typed_msem` uses `lbx_pack_sem`, 4 lines).
2. 405932e3, A2. types/Worlds.v, static/, the examples and CheckAll.v
   (`wf_facts`, `sworld_eq` and `lbx_pack_sem` printed). Forced edits
   outside typing, each only the removed hypothesis and its passing,
   in relation/MFund.v (`typed_msem`, `lf_thread`), relation/MSub.v
   (`Vm_tsub`, `Em_tsub`), soup/LFCompose.v (`join_models`,
   `lf_p_term`, the adequacy theorems) and soup/LFTyped.v
   (`lf_soundness_source`). Map: the blocks of world well-formedness,
   P-Term, the consistent-world block and the fundamental theorems
   now name `sw_wf` and `wf_facts` and say that well-formedness is part
   of the type. `docs/explorer/check.sh` reports 0 errors.

No commit for B1, B3, the law x ≺ x̄⁺ and A3. The scratch experiment
for the law ran on a clone outside this branch.
