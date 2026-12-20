# Autosubst 2 trial (R6.3), 2026-12-20

Verdict: adopt with caveats. For term variables Autosubst 2 (the OCaml generator) replaces about 180 hand-written lines of `lang/Syntax.v` by 910 generated ones, and `asimpl` closes every substitution equation the current proofs fight with, once in combination with `substify`. For session variables it replaces the σ-calculus of `Types.v` and `Contractive.v` (about 190 lines) if the dual variable α‾ becomes a constructor `SDual`. For point variables we recommend against it. Points are normal forms of an algebra (x‾‾ = x, x‾·κ = x·κ), not free syntax, so a generated point sort would force every comparison of points and of types through a normal form. The recommended shape for the rewrite is the hybrid signature `types_h.sig`, with terms and session variables generated and points kept hand-written as external data, which is how `Points.v` already treats them. The generator has to be built from source for Rocq 9.2 and its static library needs two small fixes, both recorded below.

Trial code: `theories/trial/autosubst/` (not in `_CoqProject`; `sh trial/autosubst/build.sh` from `theories/` builds all eleven files in about 12 s, after `make lang/Syntax.vo types/Points.vo`).

## 1. Which variant works

opam has `rocq-autosubst-ocaml 1.1+9.0` (coq-released), but it requires `ocaml < 4.15` and `rocq-core < 9.1`, while the default switch has OCaml 5.4.0 and rocq-core 9.2.0, so it does not install. The Haskell generator (autosubst2) was not tried, since the OCaml one worked within the hour.

We built the `rocq-9.0` branch of https://github.com/uds-psl/autosubst-ocaml (commit d289f1d) against the installed rocq-runtime 9.2 with dune, after installing `ocamlgraph 2.2.0` into the user switch (the only package added). Two one-line patches were needed, both API drift in Rocq 9.2 and saved as `theories/trial/autosubst/autosubst-rocq92.patch`: `Ppconstr.pr_lconstr_expr` now takes `~flags`, and `Gramext.g_assoc` gained a constructor `BothA`. The generator links Rocq as a library, so each Rocq release can bring such drift. The source and binary sit in the session scratchpad; `gen.sh` documents how to rebuild them and regenerates all four outputs byte for byte (checked with md5sum).

The generated code needs its own small library, copied into the project: `core.v` (159 lines), `unscoped.v` (213) and, for well-scoped syntax, `fintype.v` (419). It does not need the generator at build time. The copies required these fixes:

- Rocq 9 import paths (`From Stdlib Require Import Setoid …`, `From GV.trial.autosubst Require Import core`), in `core.v:132`, `unscoped.v:10-11`, `fintype.v:6-7`.
- A bug in the eta case of `fsimpl`, `unscoped.v:206`, which applies `@scons_eta' _ _ f` to a lemma with two arguments. The case always failed, so `asimpl` could not reduce `e[0 .: ↑ >> var]` to `e`, and `thunk_app` did not close. With `@scons_eta' _ f` it does. `fintype.v` has the right arity.
- A prelude given with `-p` replaces the generated `Require` lines, so each prelude carries its own (`expr_prelude.v`, `types_*_prelude.v`).
- The option `-allfv` (generated free-variable predicates, which would replace `allfv` in `Syntax.v:335-382`) produces `allfvRenL_expr` with a match whose return type Rocq 9.2 no longer infers, so it does not compile. We left it out.
- The variable constructor cannot be called `Var`, because `unscoped.v:97` defines a class `Var`. The trial uses `EVar` (`expr.sig:4`).

## 2. Signatures and what they generate

`expr.sig` is the term syntax of `Syntax.v:90-105` unchanged: `Op : prim -> expr -> expr` and `ENew`, with `prim`, `cend` and `bool` external. LetP is a binder of two (`bind expr, expr in expr`), and Case, Lam and EBox bind one. Output `expr_gen.v`, 910 lines.

The sorts of the current development are, from `Syntax.v` and `Types.v:36-62`, as follows. Terms bind term variables, and terms mention neither types nor points. Types and session types are one mutual family that binds session variables (µα, and ∀αs over k variables at once, `TAllS k`) and point variables (∃ιs and ∀ιs over n at once, and payloads ?(∃ιs.T) over m). Points (`Points.v:22-26`) carry a de Bruijn variable `NVar a` inside a name with polarity and offset. All three use indices; the development has no de Bruijn levels (`sflip k`, `pup n`, `pt_bnd n` all count from the binder).

We wrote three type signatures, all of which generate and compile.

- `types_u.sig`, unscoped, every sort generated, 2945 lines. Points are a free syntax `PVar | PConst | PShift | PDual | PField`, bounds and the environment of a constraint are generated sorts (`ub`, `lb`, `"list" (pt)`), and the facts of a constraint are external, since `Points.v:290-300` never substitutes them. Unscoped mode rejects variadic binders (`sigParser.ml`: "unscoped syntax + variadic binders are not supported"), so ∃ιs, ∀ιs and ∀αs become chains of one-variable binders and a payload is a `ty` whose leading ∃s bind its points.
- `types_s.sig`, well scoped (`fin n`), with the variadic binders of today (`TExP (n : nat) : (bind <n, pt> in ty) -> ty` and so on), 3878 lines. Every sort is then indexed by the number of point and session variables in scope, `ty n_pt n_sty`.
- `types_h.sig`, the hybrid, 1322 lines. Points, bounds and constraints are external, point binders keep their arity and are invisible to Autosubst, ∀α is a chain of one-variable binders and µα binds one.

In all three the dual variable α‾ (`SVarD`, `Types.v:50`) has to go, because a sort has one variable constructor. It becomes `SDual : sty -> sty` applied to `SVar α`. Where `sinst` computes `dual (σ a)` (`Types.v:422`), the generated substitution leaves `SDual (σ a)`, so `dual` moves from substitution time to unfolding (`PointsGlue.v:83` shows `unroll (SDual (SVar 0)) = SDual (SMu (SDual (SVar 0)))`).

Against the hand-written files, the generated code provides renaming, substitution, their compositions and identity laws, extensionality, `up` lemmas for every pair of sorts, setoid morphisms and the tactics `asimpl`, `substify` and `renamify`. Concretely: `ren_expr`/`subst_expr`/`up_expr_expr` are `rename`/`subst`/`up` of `Syntax.v:179-236`; `rinstId'`, `renRen`, `renSubst`, `substRen`, `substSubst`, `ext_expr` are `subst_ids`, `rename_rename`, `rename_subst`, `subst_rename`, `subst_subst`, `subst_ext` of `Syntax.v:262-334`; `subst_ty`/`subst_sty` with the generated composition lemmas are `pinst_ty` and `pinst_ty_comp/_pvar/_ext` (`Types.v:65-161`) and `sren`, `sinst`, `sty_up` with `Contractive.v:24-156`. Nothing is generated for functions that are not substitutions: `fends`, `emap`, `fends_subst*` (`Syntax.v:383-522`), `heads`, `pscoped`, `sflip`/`dual`, `bcs_bind`, `outer_pt`, `cinst`, and the abstraction `chabs` of the no-Θ experiment.

## 3. The ported slice

`ExprGlue.v` restates over the generated terms the lemmas that `relation/`, `compat/` and `static/Weakening.v` use, each proved by `asimpl`:

- `subst1_subst` and `subst2_subst` (`ExprGlue.v:40-45`, one line each; 4 and 6 lines in `Syntax.v:310-326`), used in `relation/MSem.v` and `compat/LiveRules.v` 18 times;
- `thunk_app` (`ExprGlue.v:48`; `Relation.v:77-81`), which closes only after the eta fix above;
- `box_unroll` (`ExprGlue.v:54-64`), the goal handed to `Vm_box_eq` in `MSem.v:1224` and `LiveRules.v:379`. Here `asimpl` alone stops with `γ >> subst_expr (↑ >> var)` on one side and `γ >> ren_expr ↑` on the other, because it does not identify a renaming with the substitution it induces. `asimpl; substify; asimpl` closes it. This is the one place in the slice where the tactic needed help, and the same mix of renaming and substitution will recur wherever `rename S` meets a substitution.
- a typing slice (`ExprGlue.v:108-184`): simple types, contexts `nat -> ty0`, and rules for every binder, including E-Rec in the form of `Typing.v:241-244` (premise at `EBox (e⟨↑⟩)`). `typed_rename` is the analogue of `Weakening.v:466-548`. Its E-Rec case, six lines of `rename_rename` and `rename_ext` there (`Weakening.v:540-546`), is `revert IH; asimpl` here. The context bookkeeping under binders (`intros [|x]`) stays as before, since it concerns contexts, not terms. `typed_subst`, which the current development never states, takes 17 lines, with its E-Rec case again closed by `asimpl`.

For the closing instances of R2.3, `ends_subst os` (`ExprGlue.v:77-81`) is a chain of `scons`, so e[os] is an ordinary parallel substitution and `ends_subst_cons` (`ExprGlue.v:90-92`: closing by o :: os is closing by os under one binder, then instantiating with o) is one `asimpl`. Autosubst helps with this direction only. The inverse `chabs`, the uniqueness of the source, and `fends (e[os]) = os` are statements about a function that is not a substitution, so they stay hand-written inductions, like `fends_ren` (`ExprGlue.v:105-106`).

For types, `PointsGlue.v` (on `types_u`) and `HybridGlue.v` (on `types_h`) close by `now asimpl`: `pinst_ty_comp`, `pinst_ty_pvar`, the commutation of point and session substitution, instantiation of a one-variable point binder after a substitution, and in the hybrid the whole block `sinst_sinst`, `sinst_sren`, `sren_sinst`, `sinst_ids`, `sinst_unroll` of `Contractive.v:24-156`. `ScopedGlue.v` checks the variadic case on `types_s`: `ty_inst_subst`, the n-ary analogue of `subst1_subst` with `scons_p` and `up_list_pt_pt`, also closes by `asimpl`.

The link between free points and the points of today is `nf : pt -> Points.point` with `nf_subst : nf (subst_pt σ x) = pt_inst (nf ∘ σ) (nf x)` (`PointsGlue.v:20-38`), an induction of five cases over the existing laws `pt_inst_shift`, `pt_inst_dual`, `pt_inst_field`. The lemma is easy, but `free_syntax_gap` (`PointsGlue.v:44-53`) shows the consequence: `PDual (PDual (PVar 0)) ≠ PVar 0` although both normalize to the same point, and likewise for a field of a dual. Every place that compares points (worlds, heads, `≺`, the `gset point`s of `heads`) and every place that compares types (`teq`, `crT`, typing rules that match types) would have to compare after `nf`, or keep types normalized and renormalize after each substitution. That cost spreads over the whole development, while the gain is the 142 lines of `Points.v:118-259`, about half of which (the normal-form algebra) stays anyway because `nf_subst` uses it.

## 4. Line counts

Hand-written binder code today, by what Autosubst would do to it:

| file:lines | content | lines | with Autosubst |
|---|---|---|---|
| `lang/Syntax.v:179-237` | rename, subst, up, upren, β, ELet | 59 | generated |
| `lang/Syntax.v:262-334` | ext, ids, composition, β lemmas | 73 | generated |
| `lang/Syntax.v:335-382` | allfv, freevar | 48 | generated with `-allfv` once fixed |
| `types/Types.v:65-161` | pinst_ty and its lemmas | 97 | generated in `types_u`, stays in the hybrid |
| `types/Types.v:328-358, 402-431` | sren, sty_up, sinst | 61 | generated |
| `types/Contractive.v:24-156` | session σ-calculus | 133 | generated |
| `types/Types.v:359-401`, `types/Duality.v:1-228` | sflip, dual and their commutation with sren/sinst | 271 | partly replaced: with `SDual`, sflip is a substitution, but `dual` must be shown to agree up to pushing `SDual` inward |
| `types/Points.v:118-259` | point instantiation, pup, plist, pshift | 142 | stays (hybrid) or about half stays (`types_u`) |
| `types/Points.v:290-452` | constraints, bcs_inst, bcs_bind | 163 | bcs_inst becomes a list map, the rest stays |
| `static/PointSubst.v`, `static/PointSubstTyped.v` | point substitution through derivations | 1430 | mostly typing-specific, not measured |

That is about 470 lines replaced outright (Syntax 180, Types 158, Contractive 133), plus up to 270 in Duality whose fate depends on `SDual`, against generated code of 910 lines for terms and 1322 (hybrid), 2945 (unscoped) or 3878 (well scoped) for types, and the library of 372 lines (unscoped) or 791 (with `fintype.v`). Glue and tests written in the trial: `ExprGlue.v` 184 (of which about 75 are the typing slice), `PointsGlue.v` 94, `ScopedGlue.v` 31, `HybridGlue.v` 33, the four signatures 20 + 57 + 50 + 39, `gen.sh` and `build.sh` 33.

Measured in lines, the gain is modest. The trial argues for adoption because the hand-written σ-calculus is the part that grows with every new binder or sort (each needs its own `_ext`, `_comp`, `up` and `iter_` lemmas, as `Contractive.v:27-148` shows for sessions), and because the goals in the compat and relation proofs become `asimpl` instead of chains of `subst_ext`, `up_ext` and `intros [|[|x]]`.

## 5. Pain points

- Mutual sorts are no problem. `ty`/`sty` with two substitution vectors generate and compile, and `asimpl` handles the mixed lemmas (`PointsGlue.v:71-74`).
- The point sort inside types is the problem, for the reason in §3. The hybrid keeps it hand-written, so the rewrite keeps `pinst_ty` and its lemmas (about 100 lines) and gets Autosubst for the rest.
- Variadic binders force a choice. Unscoped syntax, which the development uses throughout, allows only one-variable binders, so ∀αs over k variables becomes a chain and instantiation goes one variable at a time; this matters for the rule that instantiates ∀αs (R5.2 annotates the instances). Well-scoped syntax keeps the arity but indexes every type by two scope sizes, which reaches every context, world and lemma statement. For the hybrid only ∀αs is affected, since point binders stay hand-written; we recommend the chain.
- The dual session variable must become a constructor `SDual`. Equivalence and unfolding then treat `SDual` as a head to push inward, and `Duality.v` changes rather than disappears. This is a design change and needs the author's agreement before the specification fixes it.
- `asimpl` is not a decision procedure. It missed eta for unscoped syntax until the library fix, and it needs `substify` when a renaming meets a substitution (`box_unroll`). Its failures surface as an unhelpful "setoid rewrite failed", and `now asimpl` reports that error even when `asimpl` succeeded and only the closing step failed.
- Tooling: the generator must be rebuilt for each Rocq release (two patches for 9.2), its library carries local fixes, and `-allfv` is broken on 9.2. The generated files should be committed, so the build never depends on the generator.
- Closing instances (R2.3) fit well for e[os], which is a plain substitution, but give nothing for the abstraction `chabs` and the uniqueness of the source, which the no-Θ report names as the main proof cost.

No paper was read for this trial; the generator's README and source were the only references.

## 6. Polarity flag

Verdict: works with about 85 lines of glue, not as generated, because the flag has to be encoded as the low bit of the index, so that α is `SVar (2a)`, α‾ is `SVar (2a+1)`, and every session binder binds the pair α, α‾. The code is `types_p.sig` (the hybrid with `SMu` and `TAllS` binding `sty, sty` and without `SDual`), its output `types_p_gen.v` (1334 lines, regenerated byte for byte by `gen.sh`) and `PolarityGlue.v`, all compiled by `build.sh`.

We tried the three routes of the brief in order. A variable constructor with a non-binding argument cannot be declared, since the signature names the variable constructor only (`sigParser.ml:97-98`), the generator gives it the type `nat -> sort`, and the instantiation of `SVar x` is fixed to `σ x` with no hook for post-composing `flip p`. Two sorts for the positive and the dual occurrences fail for a related reason. Autosubst puts a substitute in place of a variable verbatim, so a dual occurrence of sort `dsty` can only sit in a session type behind an injection `dsty -> sty`, which is `SDual` again, and the two substitutions are not kept coherent by `up`, since index 0 of the dual one becomes `DVar 0` and not the dual of `SVar 0`. What works is the two-sorted idea folded into one sort, which keeps one variable constructor and needs no injection. `SVarP p a` is a definition (`PolarityGlue.v:22-23`), and `dual (SVarP p a) = SVarP (negb p) a` holds by computation.

A substitution σ on indices is `paired` when σ(2a+1) is `dual (σ (2a))` (`PolarityGlue.v:57`). Every substitution the development needs is paired, and the glue proves that paired substitutions contain the identity, the instances `inst1 S = S .: dual S .: SVar` of µ and of one step of ∀α, and the lift of a polarity-free σ, and are closed under the generated `up` and under composition. For the lift, `lift_var` states the decision literally, with `SVarP p a` replaced by `σ a` or `dual (σ a)`. `dual` itself is a hand-written fixpoint that swaps constructors and flips the index of a variable at a session position, while below µ it applies the generated substitution `swap01`, which swaps the bound pair back. Hence `sflip` disappears, because it is now a substitution, and a bound variable keeps its polarity at session positions and flips inside payloads, as `Types.v:393` does with `sflip 0` (`dual_flag` checks µα.!1.α).

The lemmas of `Contractive.v:24-156` close as in the hybrid. `sinst_sinst`, `sinst_sren`, `sren_sinst` and `sinst_ids` are `now asimpl` for arbitrary substitutions. `sinst_unroll` and the ∀α analogue `tinst_subst` need σ paired and one `rewrite <- dual_subst` before `asimpl`, because `asimpl` does not know `dual`. Duality commutes with every paired substitution (`dual_subst`), and `dual_dual` and `dual_ren` hold; these three are inductions on `sty` of 6 to 8 lines whose µ case is closed by the generated composition lemmas and `ext_sty` over three cases of the index.

Counted without comments and blank lines, `PolarityGlue.v` has 120 lines, of which 11 define the flag, 48 define `dual` and prove its commutation and involution, 25 concern paired substitutions and the lift, 25 restate the `Contractive.v` lemmas and 8 are examples. `HybridGlue.v`, the `SDual` variant, has 19, but it contains no `dual` at all, which with `SDual` still has to push `SDual` inward and be shown to agree with substitution, so most of `Duality.v` (237 non-blank lines) and `sflip`/`dual` in `Types.v` (41) stay there. With the flag that part shrinks to the 48 lines above.

The encoding has three costs. Session indices are doubled, so a context or a world that counts session variables counts pairs, and ∀αs over k variables binds 2k indices. Lemmas about `dual` or unfolding carry the side condition `paired σ`. And a raw substitution that is not paired is still a substitution of the generated syntax, so a statement over all substitutions may hold only for the paired ones. If these are not acceptable, the fallback is the hand-written σ-calculus for session types of today, with `SVar p a` as a real constructor and Autosubst only for terms.
