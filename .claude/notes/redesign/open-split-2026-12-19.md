# open-split, 2026-12-19

E-Open is split into one left rule per type former, and its conservativity premise `cons_open` is gone. `cons_open` stays as the second half of (acyc-new), a premise of E-New only.

## The two rules

Rocq (static/Typing.v). One constructor, whose premise `ex_open` has exactly one case per rule:

```coq
| e_open Θ Γ Δ F e i T0 m C T U c :
    Δ !! i = Some (Some T0) → ex_open T0 m C T → ¬ unlimited T →
    typed W μ (tenv_pinst (pshift m) Θ) (hc_open m C Γ)
      (<[i := Some T]> (lenv_pinst (pshift m) Δ))
      (sf_pinst (pshift m) F) e (pinst_ty (pshift m) U) c →
    typed W μ Θ Γ Δ F e U c

Inductive ex_open : ty → nat → bcs → ty → Prop :=          (* static/Contexts.v *)
  | exo_ex m T : ex_open (TExP m T) m bcs_true T
  | exo_and lb C T : ex_open (TAnd lb C T) 0 C T.

Lemma e_open_exp W μ Θ Γ Δ F e i m T U c :                  (* E-Open-Ex *)
  Δ !! i = Some (Some (TExP m T)) → ¬ unlimited T →
  typed W μ (tenv_pinst (pshift m) Θ) (hc_open m bcs_true Γ)
    (<[i := Some T]> (lenv_pinst (pshift m) Δ))
    (sf_pinst (pshift m) F) e (pinst_ty (pshift m) U) c →
  typed W μ Θ Γ Δ F e U c.

Lemma e_open_and W μ Θ Γ Δ F e i lb C T U c :               (* E-Open-And *)
  Δ !! i = Some (Some (TAnd lb C T)) → ¬ unlimited T →
  typed W μ (tenv_pinst (pshift 0) Θ) (hc_open 0 C Γ)
    (<[i := Some T]> (lenv_pinst (pshift 0) Δ))
    (sf_pinst (pshift 0) F) e (pinst_ty (pshift 0) U) c →
  typed W μ Θ Γ Δ F e U c.
```

The joint view `exo_exand` is gone. The opening of $\exists_{l}\bar\iota.\ \Phi.\ T$ is the derived rule `e_open_ex` (static/PointSubstTyped.v, with `d_open_ex`), E-Open-Ex followed by E-Open-And. Its premise keeps the form `hc_open m C Γ`, and `typed_pinst` along `hinst_gen_box` moves the body to the two-step context. `slt_gen_box_iff` proves the two contexts derive the same facts. All 66 example uses of `e_open_ex`/`d_open_ex` only lost their `cons_open` argument.

Paper form (paper/figures/typing-boxsub.tex, talk, map r-ex):

```
Δ(w) = ∃ῑ.T   ¬unl T   ῑ # Γ,Δ,F,U   Γ ; Δ[w ↦ T] ⊢^F e : U            Δ(w) = Φ ∧_l T   ¬unl T   Γ, Φ ; Δ[w ↦ T] ⊢^F e : U
--------------------------------------------------- E-Open-Ex          ----------------------------------------------- E-Open-And
Γ ; Δ ⊢^F e : U                                                         Γ ; Δ ⊢^F e : U
```

The Rocq keeps one constructor for both rules, recorded in the map as a `merged` deviation of r-ex.

`¬ unlimited T` stays. `typed_tfacts` (static/Exact.v) needs it: an opened entry must keep occurring, and a linear entry opened to an unlimited body could be dropped.

## Proofs

The fundamental theorems go through unchanged in substance. Fundamental.v and MFund.v only lost the `cons_open` name in an intro pattern, and `Vrel_ex_open`/`Vm_ex_open` (relation/Relation.v) and `PV_ex_open` (Descent.v) lost their third case. Every other static lemma (ChanRen, Hiding, Weakening, Sinst, Exact, Skeleton, LetVar, Consts, Conservativity, PointSubstTyped) lost the premise or the third view. Embed.v keeps `cons_open` in `n_open`, the E-Open of the historical system 9cd6d958, and its embedding ignores it.

Build: remote clean build (`build.sh -B`), EXIT=0, 489 closed under the global context, no `Axioms:` line. After merging main 5556ee9e (no-sub, held-map presentation): clean build EXIT=0, 490 closed, no axiom. In the merge, E-Sub became E-Eqv in the algorithmic open nodes, dftyped is ∃ c, so the process proofs of `sbv_df_typed` and `fp_df_typed` destruct the thread typing before P-Term.

## Former readers of cons_open on E-Open

| reader | verdict |
|---|---|
| static/Inversion.v `opened`, `gopened` | premise dropped |
| static/Inversion.v `opened_cons` | the fact part now needs `lenv_openfree Δ` (no entry reaches a conjunction through ∃). Then every opening is E-Open-Ex, conservative by `cons_open_true`. New: `lenv_openfree_of`, `lenv_openfree_closed` (a term whose free variables are openfree, or a closed term, has an openfree Δ, by `typed_tfacts`) |
| static/PointSubstTyped.v `cons_open_hinst` | still holds, now read only by `new_ok_hinst` |
| static/Consts.v `cons_open_ren` | still holds, read by `new_ok_ren` |
| static/Conservativity.v `d_open`, `d_open_ex` | premise dropped, `d_open_ex` moved to PointSubstTyped as a derived rule |
| static/Embed.v `n_open` | historical premise kept, embedding no longer uses it |
| SemBranch `cl2_needs` | still holds (closed term, openfree Δ) |
| SemBranch `letu_cl2_needs` | holds with the extra hypothesis that the entry of Var 0 is openfree |
| SemBranch `sbv_thread_needs`, `sbv_rejected` | false, removed. Now typable: `sbv_df_typed` |
| SemBranch `Tbad_not_cons` | removed (it spoke of the premise E-Open no longer has). `Wa_not_yx` kept |
| FlagPair `fpv_case_needs`, `fpv_thread_needs`, `fp_static_rejected` | false, removed. Now typable: `fp_df_typed`, `fp_deadlock_free` |
| GenNew `close_rejected_wf_new`, `tu_rejected_wf_new`, `te_rejected_wf_new` | still hold (via `cl2_needs`) |
| Copycat `fwd_needs`, `ring_rejected` | still hold (closed term, openfree Δ). The ring deadlocks anyway |
| ThunkWait `tw_thread_rejected`, `tw_rejected` | still hold (they read only the Θ part of `opened_cons`) |
| LFSemSpin `sp_thread_rejected`, `sp_rejected` | still hold (same, the rejection is cost counting) |
| Rejects.v | no reader, unaffected |
| ReplyPack `pk1_cons`, `pk2_cons`, LFReplyPack `pk1r_cons` | true, now unused (they discharged the premise) |
| algorithmic/Oracles.v `ConsOracle` (`o_cons`) | removed |
| algorithmic/Algo.v `aopen`, `a_open`, `c_open` | `aop_exand` removed, premise dropped. `AOpen false` is E-Open-Ex, `AOpen true` is E-Open-And |
| algorithmic/Decide.v | `aopen_f` lost its third case, the check is `decide (¬ unlimited T)` |
| algorithmic/Infer.v `pass`, `i_open` | an open of ∃ emits `pass m Q` as before (complete via `cons_open_true`). An open of ∧ emits nothing and checks all of Q as a post-check under `hc_open 0 C Γ`. `newopen` is now `AOpen false 1 U (AOpenC true 1 t)`, the body context is `hc_new C Γ` (two-step), `holds_hc_new` transfers. `letnew_holds`, `letnew_principal` get `cons_open W Γ 1 C'` from `new_ok` |

Limitation of the inference: facts that the body of a let-bound creation asks inside an open of a conjunction do not reach the inferred constraint. They are post-checks. Soundness, completeness (of the emissions), determinism and principality still hold as stated.

## What the static system gains

E-Open-And assumes Φ without Γ deriving it. A value of Φ ∧ T exists only in a world where Φ holds (V-Conj), so the fundamental theorem needs no premise. Two uses follow.

1. Dead branches. A sum whose unused side is a conjunction Φ ∧ T can be built by the other injection without any value of Φ ∧ T. The branch on that side then runs under Φ, including facts between old points that no world of the process holds.
2. Facts as messages. A receiver of Φ ∧ T gets Φ from the payload. The sender proves Φ by E-Conj in its own context. Before, the receiver's Γ had to derive every fact of Φ between old points itself.

A binder whose arm does not read it cannot carry a conjunction: its type must be unlimited (`typed_tfacts`), and conjunctions are never unlimited. So the binder-free flag `sb_thread` and the binder-free flag pair of LFFlagPair stay outside the static system.

## Examples that no longer witness a semantic-over-static gap

- examples/SemBranch.v, the self-computed flag variant `sbv_config` (map ex-flag, paper sec:flag, prop:flag-rejected): `sbv_df_typed`, at Wa ⊔ Wb, flag type ∗ + ((y ≺ x̄) ∧ ∗) (`flagv_typed`). This is the paper's running example.
- examples/FlagPair.v, `fp_config` (map ex-flagpair): `fp_df_typed` at (W_fp ⊔ W_fp) ⊔ W_fp, payloads ∗ + ((y ≺ x̄) ∧ ∗) and ∗ + ((ȳ ≺ x) ∧ ∗), and `fp_deadlock_free` by soundness. `fp_unrealizable` (per-thread E at payload ∗ ⊕ ∗) still holds.

Still witnesses: LFSemSpin (cost of a spinning dead arm), ThunkWait, and the binder-free programs above.

## Other artefacts

- docs/explorer/map.json: r-ex (two rules, caption, sources, merged deviation), r-new (tree and conserv moved here, symbol `E-Open.cons` renamed `new.cons`), v-rel, alg-annot, alg-struct (Syn-Open, Chk-Open without conserv, two marks), alg-oracles (row and ConsOracle gone), alg-infer, notes, symbol `E-Open.view` removed, ex-flag and ex-flagpair now df ok. check.sh: 0 errors, 0 warnings.
- paper/figures/typing-boxsub.tex, typing-orders.tex, the oracle table of paper/6-algorithmic.tex, paper/gen (map2tex.py), main.pdf and supplement.pdf rebuilt.
- talk/main.tex: both frames (DF and LF) show E-Open-Ex and E-Open-And. Built with latexmk.
- Stale prose: .claude/notes/paper/prose-stale-open-split.md. prop:flag-rejected cites the removed `sbv_rejected`, so `rocqrefs.py check` fails until the author rewrites sec:flag.
