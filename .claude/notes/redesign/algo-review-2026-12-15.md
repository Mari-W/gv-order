# Review of the algorithmic typing (2026-12-15, main ad5bac72)

Read against theories/algorithmic (Annot.v, Algo.v, Sound.v, Complete.v,
Decide.v, Oracles.v, Surface.v, Infer.v), the declarative rules of
static/Typing.v, the map section `algorithmic` of docs/explorer/map.json,
paper/6-algorithmic.tex with paper/figures/algorithmic.tex, and the notes
algorithmic-decisions-2026-12-15.md, constraint-theory-2026-12-15.md and
algorithmic-plan.md. The comparison with bidirectional practice uses
Dunfield and Krishnaswami, Bidirectional Typing (dunfield2019bidirectional
in ~/.papers, facts recorded with page locators). No code was changed.

## 1. Assessment

### 1.1 State (question 1)

Four layers, each a relation plus theorems, all in CheckAll.v with
`Print Assumptions`, no axiom.

| layer | judgment | file | theorems |
|---|---|---|---|
| annotated terms | `syn`, `chk` over `aexpr`, mutually inductive | Algo.v:113–283, Annot.v:49–79 | `algo_sound` (Sound.v:65), `algo_complete` (Complete.v:72, for every weakening Δ' of Δ by unlimited entries), `algo_complete_at`, `algo_iff` (Complete.v:271), `algo_iff_df` (Complete.v:281) |
| decision | `alg : aexpr → SynF * ChkF` | Decide.v:285 | `alg_sound` (712), `alg_complete` (749), `syn_det`, `chk_det` (761, 767), `syn_dec`, `chk_dec` (773, 781), `typed_annot_dec` (792) |
| surface terms | `ssyn`, `schk` = some `t ∈ elabs N u` synthesizes | Surface.v:46–76, 170–226 | `ssyn_sound`, `schk_sound` (227, 233), `ssyn_dec`, `schk_dec` (289, 297), `ssyn_all` (307), `elabs_strip` (425), `styped_iff` (527), `styped_iff_any` (539), `syn_df` (667), `styped_iff_df` (866) |
| constraint inference for let-bound `new` | `isyn`, `ichk` with emissions Q and post-checks P | Infer.v:435–635 | `infer_sound` (695), `infer_complete` (892), `letnew_principal` (1043), `infer_det` (1128), `infer_typed` (1146), `infer_acyc_principal`, `infC_new_ok_df` |

Relative to what. Soundness and completeness hold for every `W`, `N`, and
completeness only over contractive contexts (`tenv_contr Θ`, `lenv_contr Δ`,
Complete.v:73–74). Completeness is annotatability in the sense of Dunfield
and Krishnaswami §3.2 and §4.5.3. Every derivation of `typed e` gives an
annotated `t` with `erase t = e`, and the annotation is inserted wherever a
checked form stands in synthesis position. Decidability is relative to the
seven oracle classes of Oracles.v:33–39 (`slt`, `hold_at`, `cons_open`,
`new_ok`, equality of `bcs`, `sequiv`, `ssub`). Determinism holds for `syn`
and `chk` on annotated terms (one type and one cost per term) and fails for
the surface layer by design, because `elabs` lists up to (n+1)² ticket pairs
per `new` and `ssyn` is an existential over them (Surface.v:221). The only
principality result is `letnew_principal` for the inferred constraint of a
let-bound creation. There is no principal-type theorem for `syn` across
annotations, and none is expected before D3.

The paper (6-algorithmic.tex:62–69) and the map (`alg-thms`) state
soundness, completeness, decidability and the surface theorem. The
constraint inference of Infer.v is in neither.

### 1.2 Is it principled? (question 2)

Mostly yes, with two deviations and one baked-in ascription.

Against the recipe of Dunfield and Krishnaswami §4.1 (pdf p7), every
introduction form is checked except the pair, and every elimination form
synthesizes its principal premise. The change of direction is one rule,
`c_sub` (Algo.v:277), guarded by `by_sub` (Algo.v:51), which is exactly the
discipline of §4.4 (pdf p11). Forms are classified as checked or
synthesizing, and Sub is used only when checking a synthesizing form. The
annotation rule is `a_asc` (Algo.v:206), a type plus a cost, and
`AAsc` erases to the paper's ascription `(e : T)` (Annot.v:103). Every rule
is mode-correct in the sense of §3.1 (pdf p4). The split by occurrence
(`tpart`, `lpart`) makes the future of the first premise an input.

Deviations.

1. The pair synthesizes (`a_pair`, Algo.v:131) and has no checking rule. A
   pair is an introduction form. Checking `⟨λx.e, λy.e'⟩` against
   `T1 ⊗ T2` goes through `c_sub` and so needs an ascription on each λ.
   Under the recipe no annotation is needed there (pdf p12–13, an annotation
   is needed only where an introduction meets an elimination). The lock-free
   instance is the obstacle. Chk-Pair would check `t1 ⇐ T1 + c2` with `c2`
   the cost of `t2`, unknown before `t2` runs (algorithmic-plan.md §2). A
   deadlock-free Chk-Pair has no such problem.
2. `case` is checked only (`c_case`, Algo.v:230). This matches the recipe,
   which checks variable-binding eliminations and propagates the type into
   the arms (pdf p12). No defect.
3. `AOpen b i U t` (Algo.v:209) always checks the body against an annotated
   `U` and synthesizes `U`. This is an unpack with an ascription glued on.
   In checking position the annotation `U` is redundant, because the
   expected type is known. The dual elimination `AInstP` synthesizes with no
   result annotation. See defect 3.

### 1.3 Duality of the operators (question 3)

| former | intro | mode | elim | mode | verdict |
|---|---|---|---|---|---|
| ∀ι | `c_genp` Algo.v:242 | ⇐ | `a_instp` Algo.v:154 | ⇒, instance annotated | expected |
| ∃ι | `c_pack` Algo.v:257 | ⇐, witness annotated | `a_open b=false` Algo.v:209 | ⇒ from annotated `U`, body ⇐ | elim should run in the conclusion's mode |
| Φ ⇒ T | `c_genc` Algo.v:251 | ⇐ | `a_instc` Algo.v:160 | ⇒ | expected |
| Φ ∧ T | `c_conj` Algo.v:261 | ⇐ | `a_open b=true` | as ∃ | as ∃; shares the node with ∃ via the flag |
| Иι | `a_new` Algo.v:197 (leaf) | ⇒ | `a_at`, `a_fresh` Algo.v:200, 203 | ⇒, point or Φ annotated | expected; Φ inferred for let-bound `new` by Infer.v |
| □ | `c_box` Algo.v:237 | ⇐ | `a_force` Algo.v:150 | ⇒ | expected |
| □, E-Rec | `a_rec` Algo.v:215 | ⇒ from `T` | | | annotation at recursion, as D3 |
| ⊸ | `c_lam` Algo.v:221 | ⇐ | `a_app` Algo.v:123 | ⇒ | expected |
| × | `a_pair` Algo.v:131 | ⇒ | `a_letp`, `c_letp` | ⇒ scrutinee, body in the conclusion's mode | intro should be ⇐ |
| + | `c_inj` Algo.v:226 | ⇐ | `c_case` | ⇐ | expected |
| unit | `a_unit` | ⇒ leaf | `a_letu`, `c_letu` | ⇒ / both | expected |
| sessions | `a_chan` leaf | ⇒ | `a_send` … `a_spawn` Algo.v:163–196 | ⇒ | expected |

Dual pairs get dual modes, with the two exceptions in the table. ∀ι and ∃ι
differ in that the ∀ elimination synthesizes and the ∃ elimination needs a
result annotation. Φ ⇒ T and Φ ∧ T mirror ∀ and ∃ exactly, including the
same flaw.

### 1.4 Cleanliness (question 4)

Statements are clean and all closed. The quirks are listed in section 2.
In short, `elabs` is a placeholder for the D3 solver and should be stated
as such, `plain` premises are those of the declarative rules and fine,
`recable` is a term-shape test that the map renders imprecisely, the view
flag on `AOpen` is a genuine choice only for `∃ιs. (Φ ∧ T)`, explicit Gen
nodes contradict D4, the `option (list _)` instances of `IInstP`, `IInstS`
and `IPack` are a special case of inference that D3 subsumes, and
Surface.v and Infer.v each define an inductive named `sexpr`. The rules as
written match the declarative rules premise for premise. The paper text of
Definition 6.1 is stale by two rounds of changes, and the map grammar of
annotated terms lacks `rec`.

## 2. Defects and quirks

Severity. error = a wrong statement or a missing rule that blocks a stated
goal. quirk = correct but not the standard shape. presentation = map or
paper only.

1. **Pair has no checking rule** (quirk, bidirectional shape). Algo.v:131
   `a_pair` only, `by_sub (APair _ _) = true`. Fix in two steps. Tonight,
   add `c_pair` for the deadlock-free shape that is mode-correct in both
   instances, with the first component synthesized and the second checked.
   Premises `syn t1 ⇒ T1 ▷ c1`, `chk t2 ⇐ V2 ▷ c2`, `tage c2 T1 T1'`,
   conclusion `chk ⟨t1, t2⟩ ⇐ T1' ⊗ V2 ▷ c1 + c2` with `T1'` matched
   against the expected first component by `ty_eq_dec`. Later, under D3,
   both components checked with `c2` an unknown. `syn_det` and `chk_det`
   stay because the new rule is the only checking rule for a pair once
   `by_sub (APair _ _)` becomes false. Completeness is unaffected, the
   existing derivations still go through `AAsc`. Package P2.
2. **Explicit Gen nodes** (quirk, contradicts D4). Annot.v:72–74,
   Algo.v:242–256, Surface.v `IGenP/S/C`, Infer.v `SGenP/S/C`. The three
   rules already ask `is_abs (erase t)`, so for `t = ALam _` or `ABox _` the
   node carries no information. Fix. Add rules `c_lam_allp`, `c_lam_alls`,
   `c_lam_imp`, `c_box_allp`, `c_box_alls`, `c_box_imp` with the same
   premises as `c_genp`, `c_gens`, `c_genc` and conclusion on the bare
   `ALam t` or `ABox t` checked against `∀ῑ. T`, `∀ᾱ. T`, `Φ ⇒ T`. No
   overlap with `c_lam` (needs `TLolli`), `c_box` (needs `TBox`) or `c_sub`
   (`by_sub` false for both), so `alg` stays a function and `chk_det` holds.
   Keep `AGenP/S/C` for the nested case `AGenP (AAsc …)` and
   `AGenP (AOpen …)` that `algo_complete` produces (Complete.v, the E-Gen
   cases), and let `strip` fold `AGenP (ALam t)` to `ILam`. Full removal of
   the nodes needs a lemma that moves E-Sub above E-Gen through `sub_allp`,
   `sub_alls`, `sub_imp` (Contexts.v:676–680), which is the `tsub_trans`
   gap of algorithmic-plan.md 6.13. Package P1.
3. **Open always synthesizes from an annotated result type** (quirk,
   duality). Algo.v:209 `a_open`, `by_sub (AOpen …) = true`, Decide.v:627.
   Fix. Add a checking rule `c_open` for a new node without `U`, say
   `AOpenC b i t`, with the expected type as input and `by_sub` false. The
   existing `AOpen b i U t` stays as the synthesis form. Erasure, `elabs`,
   `strip`, `alg`, `algo_sound` gain one case each. Infer.v's `newopen`
   can use `AOpenC` in `i_letnew_c` and drop the `U` annotation of
   `SLetNew` in checking position later. Package P3.
4. **`elabs` finite ticket search** (quirk, stated as a theorem but a
   placeholder). Surface.v:115–226. Exponential in the number of creations,
   surface synthesis not deterministic, and D3 replaces it by cost
   constraints. No code change tonight. State it in the map (`alg-thms`
   deviation) and in algorithmic-plan.md as the interim decision procedure.
   Package P5.
5. **`recable` and `derec`** (quirk and presentation). Annot.v:87–99,
   Algo.v:215. The rule asks that `erase t` is a box whose own binder is
   unused, and `derec` rewrites the erasure. The map's Syn-Rec writes
   `|t| = !e`, which drops the condition on the binder (`alg-struct`).
   Correct the map caption and the formula to `|t| = !e` with `f ∉ e`, or
   whatever the paper's convention for the unused binder is. No Rocq
   change. Package P5.
6. **View flag `b` on `AOpen`** (quirk). Algo.v:64–71. The flag is a real
   choice only for `∃ιs. (Φ ∧ T)`, where `false` opens ∃ alone and `true`
   opens both. Acceptable as an annotation. The map writes `open^o` with
   `o ∈ {∃, ∧}` and should say that `∧` on an entry `∃ιs. (Φ ∧ T)` opens
   both (`alg-struct` caption, `alg-annot` deviation). Package P5.
7. **`IInstP None`, `IInstS None`, `IPack None`** (quirk). Surface.v:66–72,
   185–200. `None` stands for the empty list and is inferable only when
   the binder count is 0. D3 subsumes this. Leave the code, note it in the
   map deviation as the interim rule. Package P5.
8. **Two inductives named `sexpr`** (quirk). Surface.v:46 (constructors
   `I…`) and Infer.v:302 (constructors `S…`). CheckAll.v:28 imports both.
   Rename Infer.v's to `iexpr` or merge the two surface layers. Renaming is
   mechanical. Package P4.
9. **`SLetNew` elaborates through a pair with unit** (quirk, artefact of
   E-Open on variables). Infer.v:331 `newopen C S m1 m2 U t = let ⟨x, ∗⟩ =
   ⟨fresh[C] new[S], ∗⟩ in open x in t`, surface erasure
   `LetP (Pair ENew EUnit) …` (Infer.v:388). ForkJoinFin.v:17 uses the
   sugar `ELet` of Syntax.v:242 for the same reason. The clean fix is an
   open on the first premise of `let ⟨a, b⟩ = e1 in e2`, which is a new
   declarative rule and not derivable. With `e1 = new`, the only derivation
   of `LetP ENew e2` places the point by E-At (constraint-theory-2026-12-15
   "Retyped in Rocq"), so the rule is not admissible either. Needs the
   author. Package P6.
10. **Paper Definition 6.1 is stale** (presentation). 6-algorithmic.tex:28
    says `new` synthesizes "at the base or field, constraint … its
    annotation names" (now `at[x]` and `fresh[Φ]` nodes, Annot.v:11–16),
    "the rules only check a λ, an injection, a case and a box" (now also
    gen, pack, conj), and "Chk-Box checks the body once at fresh session
    variables" (now Chk-Gen-Sess, `c_gens`, Algo.v:209). Def. oracles
    (6-algorithmic.tex:45) says "creation, for E-New" (now E-Fresh) and
    "for E-Force, E-Pack and Sub-Ex" (now E-Inst-Imp, E-Conj, Sub-Ex).
    Package P5.
11. **Map grammar lacks `rec`** (presentation). `alg-annot` formula lists
    `open` last and has no `rec_T t`, while `alg-struct` has Syn-Rec.
    Package P5.
12. **Constraint inference absent from map and paper** (presentation).
    Infer.v's `isyn`/`ichk`, `infer_sound`, `infer_complete`,
    `letnew_principal` appear in neither. Under D3 this is the first
    instance of emit-and-solve and belongs in `alg-thms` or a new block
    `alg-infer`. Package P5, text only, formulas optional.
13. **algorithmic-map.py is stale** (presentation). Header says so since
    2026-12-03. Either port the in-place edits back or delete the script
    and record that the section is edited by hand. Package P5.
14. **`algo_complete` quantifies over weakenings** (quirk, statement
    shape). Complete.v:72–75. The map records it as a deviation. Fine.
15. **Modes split by `by_sub` on the term, with lets in both modes**
    (quirk, acceptable). Algo.v:48. Matches Dunfield and Krishnaswami
    §4.4. No change.

No error in the sense above was found. Every statement checked matches
its proof obligations, and the rules match the declarative premises one
to one.

## 3. Fix plan, independent work packages

Common acceptance criteria for every package. `make` and the remote build
green, `make check` with every `Print Assumptions` closed and no axiom,
`docs/explorer/check.sh` 0 errors 0 warnings when the map changes,
`paper/gen` regenerated and the paper rebuilt when a block changes, the
PDF copied to paper/main.pdf in the main checkout. Statements are kept
unless the package lists a change. No syntactic clause in the logical
relation. No semantic premise in a typing rule. No declarative rule
changes except P6, which waits for the author.

### P1. Automatic Gen on λ and box (D4, safe tonight)

Goal. Checking `ALam t` or `ABox t` against `∀ῑ. T`, `∀ᾱ. T` or
`Φ ⇒ T` introduces the quantifier without a Gen node. Explicit Gen stays
for the nested case.

Files. theories/algorithmic/Algo.v (six rules, or three rules over a
predicate `is_abs_a t` that holds for `ALam _` and `ABox _`), Sound.v
(six cases, each `e_genp`/`e_gens`/`e_genc` plus the existing proof),
Decide.v (the `ALam` and `ABox` branches of `alg` dispatch on the expected
type; `alg_sound`, `alg_complete` cases), Surface.v (`strip` folds
`AGenP (ALam t)` to `ILam (strip t)` and the same for `ABox` and the other
two; `elabs_strip` and `ssyn_strip` cases), Infer.v (`i_genp` etc. gain
the bare forms, or Infer keeps the explicit forms and is untouched, which
is the safer choice tonight), docs/explorer/map.json `alg-intro`
(Chk-Gen-Pt, Chk-Gen-Sess, Chk-Gen-Imp rendered on `λw. t` and `!t` with
the caption saying explicit `gen` remains for other subjects), paper
figures through `paper/gen`.

Acceptance. All theorems kept. New lemma `chk_gen_bare` or the six rules
listed in CheckAll. A test in examples (one existing `IGenP (ILam …)`
rewritten without `IGenP`) type checks.

Risk. Low to medium. Determinism needs `by_sub (ALam _) = false` and
`by_sub (ABox _) = false`, which already hold, and no overlap on the
expected type's head former. The `alg` branches for `ALam` and `ABox`
change from one match to a match on the type's head.

Conflicts. Touches Algo.v, Sound.v, Decide.v, Surface.v. Conflicts with P2
and P3 in the same files. Run P1 first or in one worktree with P2 and P3
by one agent.

### P2. Chk-Pair (safe tonight)

Goal. A pair is checked against `T1' ⊗ V2`. First component synthesized,
second checked, aging of the first by the cost of the second, first
component matched against the expected type.

Files. Algo.v (`c_pair`, `by_sub (APair _ _) = false`), Sound.v (one
case via `e_pair`), Decide.v (`APair` branch of the checking function,
`alg_sound`, `alg_complete`), Surface.v (`by_sub_df` and `syn_df` cases),
Infer.v (`i_pair_c` and the `sel_by_sub` proof, because `i_sub` reads
`by_sub`), map `alg-intro` (add Chk-Pair) and caption of `alg-elim`,
paper figures.

Acceptance. All theorems kept. `chk_det` still proved through
`alg_complete`. A test checks `⟨λx. x, ∗⟩ ⇐ (∗ ⊸ ∗) ⊗ ∗` with no
ascription.

Risk. Medium. The completeness proof is untouched, but the `by_sub`
change ripples into Infer.v's `i_sub` cases for pairs. The agent must
add `i_pair_c` there. If Infer.v resists, keep `by_sub (APair _ _) = true`
and add `c_pair` as an extra rule, which then breaks `chk_det` only if
both rules can apply to one pair at one type; they can, so the `by_sub`
change is required.

Conflicts. Same files as P1 and P3.

### P3. Checking form of open (safe tonight)

Goal. `AOpenC b i t`, checked against the expected type, so that an
opened existential in checking position needs no result annotation.
`AOpen b i U t` stays for synthesis.

Files. Annot.v (constructor, `erase`, `occb`-style traversals, `anews`),
Algo.v (`c_open`, `by_sub (AOpenC …) = false`), Sound.v (one case via
`e_open`), Decide.v (branch, both proofs), Surface.v (`IOpenC`, `elabs`,
`strip`, `tk_ok`, `tk_in`, `t_df`, `df_annot`, `syn_df`), Infer.v (`sel`,
`surf_erase`, `anews`, `isyn`/`ichk` cases, `infer_det`, or leave Infer.v
on `AOpen` by giving its match an explicit `AOpenC` fall-through), map
`alg-struct` (Chk-Open) and `alg-annot` grammar, paper figures.

Acceptance. All theorems kept. `algo_complete` unchanged, it keeps using
`AOpen`. A test opens an existential in checking position with `IOpenC`.

Risk. Medium. A new constructor touches every exhaustive match in the
eight files. Mechanical but wide.

Conflicts. Same files as P1 and P2.

### P4. Rename Infer.v's surface type (safe tonight, trivial)

Goal. `sexpr` of Infer.v becomes `iexpr`, constructors unchanged, so the
two surface layers have distinct names.

Files. Infer.v, examples/InferEx.v, CheckAll.v if it names the type, map
deviations that mention `sexpr` of Infer.v (none found, verify).

Acceptance. Build green. No statement changes.

Risk. Low. Conflicts with P1–P3 only in Infer.v if they touch it; a plain
rename merges cleanly.

### P5. Map and paper faithfulness (safe tonight, text only)

Goal. Items 4–7 and 10–13 of section 2.

Files. docs/explorer/map.json (section `algorithmic` only), paper/6-algorithmic.tex
(Definition 6.1 text, Definition oracles table), paper/gen via
map2tex.py, .claude/notes/redesign/algorithmic-map.py (delete or mark
retired), algorithmic-plan.md (one paragraph on `elabs` as the interim
procedure and on Infer.v as the first emit-and-solve instance).

Acceptance. check.sh 0 errors 0 warnings, paper builds, `rec_T t` in the
`alg-annot` grammar, Syn-Rec side condition rendered with the unused
binder, Definition 6.1 names at/fresh, gen/pack/conj as checked forms,
Chk-Gen-Sess as the single-instance check, oracles table names E-Fresh and
E-Inst-Imp/E-Conj. If P1–P3 land, P5's agent merges their map edits last.

Risk. Low. Conflicts with P1–P3 in map.json's algorithmic section and in
paper/gen. Assign P5 to run after the others or have it own map.json and
accept patches.

### P6. Open on the first premise of a let-pair (needs the author)

Goal. Remove the `let_new` workaround of ForkJoinFin.v and the
pair-with-unit encoding of Infer.v's `newopen`. A rule E-LetP-Open, or
E-Open over the scrutinee of `let ⟨a, b⟩ = e1 in e2`, would open
`e1 : ∃ῑ. Φ ∧ (T1 × T2)` at the binder, bind `a : T1`, `b : T2` under the
opened points, and type `e2` at a `U` free of them.

Why it needs the author. It is a new declarative rule, not derivable and
not admissible (section 2, item 9). It changes `typed`, so Inversion,
Weakening, Exact, the fundamental theorem and the map's typing section
all gain a case. The alternative that stays derived, an elaboration
`LetP e1 e2 ↦ ELet e1 (LetP (Var 0) (shift e2))` at the surface layer, is
a term change and exactly what `let_new` already does.

Risk. High for tonight, low once decided.

### Ordering and parallelism

Value order P1, P2, P3, P5, P4, P6. P1, P2, P3 overlap in Algo.v, Sound.v,
Decide.v, Surface.v. Two options. One agent does P1 then P2 then P3 in one
worktree, around 60, 40 and 60 minutes. Or three agents on three
worktrees with a merge by a fourth, which costs merge time in Decide.v's
`alg` and `alg_complete`. The one-agent option is safer. P4 and P5 run in
parallel with it. P5 integrates last.

## 4. Dunfield and Krishnaswami facts used

Recorded in ~/.papers under dunfield2019bidirectional. §3.1 mode-correctness
(p4). §3.2 completeness as annotatability (p5). §4.1 recipe steps 1–3 (p7).
§4.4 one change-of-direction rule, used when checking a synthesizing form
(p10–11). §4.5.2 one rule per declarative rule plus Sub and the annotation
rule (p11). §4.5.3 annotatability theorem (p12). §4.5.4 an annotation is
needed iff an introduction meets an elimination (p12–13).

## Done 2026-12-15

Branch algo-p123, one commit per package, remote build green before each
commit.

### P1, Gen on λ and box (D4)

Six rules `c_genp_lam`, `c_gens_lam`, `c_genc_lam`, `c_genp_box`,
`c_gens_box`, `c_genc_box` (Algo.v) check a bare `ALam t` or `ABox t`
against ∀ιs, ∀αs or a constraint, with the premises of `c_genp`,
`c_gens`, `c_genc` and the premise again on the same λ or box. Six
rules, not three over a predicate, so that every inversion on a term
other than a λ or a box sees none of them. `AGenP/S/C` stay for the
other subjects. `alg` dispatches through `gen_chk`, which peels at most
`qdepth T` quantifiers (`qdepth_sinst` keeps the depth at a session
instance), then runs `lam_chk` or `box_chk`. Soundness of the λ and box
branches is `lam_box_sound`, completeness goes through `gen_chkf_allp`,
`gen_chkf_alls`, `gen_chkf_imp`. `alg` stays a function, `syn_det`,
`chk_det` unchanged.

Infer.v had to change, against the brief. `infer_complete` inverts
`chk (ALam t)`, which now has the three new rules, so the inference
gains `i_genp_lam` … `i_genc_box` (same shape as `i_genp` etc. on
`SLam`/`SBox`) and the SLam and SBox cases of `infer_complete` go by
induction on the check. `infer_det` and `infer_sound` keep their
statements.

Not done. `strip` still maps `AGenP (ALam t)` to `IGenP (ILam …)`.
Folding it breaks `elabs_strip` (`t ∈ elabs N (strip N t)`), because
`elabs (ILam u)` never contains `AGenP (ALam …)`. Folding needs a
normalization lemma (a check of t gives one of t with every Gen over a
λ or box removed) and a restated `elabs_strip`/`ssyn_strip` up to that
normalization. No example used `IGenP (ILam …)`, so no example was
rewritten.

### P2, Chk-Pair

`c_pair` (Algo.v) checks `⟨t1, t2⟩` against `T1' ⊗ T2`. The first
component synthesizes `T1`, the second checks against `T2`, and
`tage c2 T1 T1'` must give the expected first component. `by_sub
(APair _ _)` is false, so `c_pair` is the only checking rule of a pair
and `alg`, `syn_det`, `chk_det` stay as they are. `alg` compares the
aged type with the expected one by `ty_eq_dec`. Infer.v gains
`i_pair_c`, its SPair case of `infer_complete` inverts the check
directly, and `infer_det` inverts a synthesized pair under `i_sub`.
InferEx's `inf_chk` sends a checked pair to `i_pair_c`.

Changed statement. `syn_chk_sub` of Complete.v (internal, not in
CheckAll) now gives `∃ t', erase t' = erase t ∧ chk … t' T' c`. A pair
no longer checks against a strict supertype of its synthesized type, so
E-Sub on a pair goes through an inner ascription `AAsc T c t`.
`syn_chk` (the reflexive case) keeps its statement and is proved by its
own induction. `algo_complete` is unchanged.

Test. `chk_pair_unannotated` (examples/InferEx.v) checks `⟨∗, λw. w⟩`
against `∗ ⊗ (∗ ⊸ ∗)` with no ascription. The brief asked for
`⟨λx. x, ∗⟩`. That pair does not check under this rule, because the
first component synthesizes and a λ does not. It needs the later Chk-Pair
with both components checked.

### P3, checking form of open

`AOpenC b i t` (Annot.v) erases like `AOpen`. `c_open` (Algo.v) checks
it against the expected type `U`, with the premises of `a_open` and no
result annotation. `by_sub (AOpenC …)` is false. `AOpen b i U t` stays
as the synthesis form, and `algo_complete` still produces it. Surface.v
gains `IOpenC` with its cases in `elabs`, `strip`, `tk_ok`, `tk_free`,
`tk_in`, `t_df`, `df_annot` and `syn_df`. Infer.v needs no rule,
because `sel` never produces `AOpenC`. Only `anews` gains a case.

Not done. No example opens in checking position with `IOpenC`. A
closed test needs an entry of non-unlimited type whose body consumes it,
and writing one did not fit the time. `newopen` of Infer.v still uses
`AOpen` with its `U` annotation.

### Common

No declarative file changed. All algorithmic theorem statements
(`algo_sound`, `algo_complete`, `algo_iff`, `alg_sound`,
`alg_complete`, `syn_dec`, `chk_dec`, `syn_det`, `chk_det`,
`styped_iff*`, `infer_*`) are unchanged. The new lemmas (`qdepth_sinst`,
`gen_chk_sound`, `gen_chkf_*`, `lam_box_sound`) are helpers and are not
in CheckAll.v. map.json gained Chk-Gen with an optional node, Chk-Pair
and Chk-Open, check.sh 0 errors 0 warnings, paper/gen regenerated (it
also picks up the five `*-fin` example listings that main had not
regenerated). The paper was not rebuilt.
