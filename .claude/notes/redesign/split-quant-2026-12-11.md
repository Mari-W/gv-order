# Three type formers for ∀ and an ascription, 2026-12-11

Branch split-quant, from main 616d760d. The bundled `TAll lb n k C T a` of split-forall becomes three type formers, and a term ascription (e : T) is added. No theorem changes its statement.

## Types

    T ::= … | □^h[ε] U | ∀ῑ. T | ∀ᾱ. T | (Φ ⇒_l T)^a

    | TAllP (n : nat) (T : ty)                          ∀ῑ. T, n point variables
    | TAllS (k : nat) (T : ty)                          ∀ᾱ. T, k session variables
    | TImp (lb : lbound) (C : bcs) (T : ty) (ac : fuel)  (Φ ⇒_l T)^a

The lower bound l and the credit a sit on the constraint type only. A constraint type is the old bundle at n = k = 0, so it takes over the lower bound, the credit, aging and the value clause. The two quantifiers carry no annotation. Placing l and a anywhere else would need a second copy of the closure-like bookkeeping.

The box is the derived notation

    tbox n k C h ε U := ∀ῑ. (bcs_bind n C ⇒_none ∀ᾱ. □^h[ε] U)^∞
                     = TAllP n (TImp LNone (bcs_bind n C) (TAllS k (TBox ub c U)) None)

`bcs_bind n C` puts the n bound variables in front of the environment of C, so that the constraint of `TImp` names the variables of the enclosing `TAllP`. `bcs_unbind` is its inverse (`bcs_unbind_bind`), and `bcs_inst_bind`, `bcs_at_bind` and `wholds_bind` read it at an instance.

Heads. `heads (∀ῑ. T) = heads_down n (heads T)`, the heads of T that do not mention ῑ, lowered past the binder by `pdown`. A head at a bound variable sets the ⊥ flag (`hbot (∀ῑ. T) = hbot T || hbnd n (heads T)`), because no point in scope lies below a point that each use chooses. `heads (∀ᾱ. T) = heads T` and `heads (Φ ⇒_l T) = lb_heads l`.

Kinds. `unlimited` is a fixpoint: a box under any nesting of ∀ῑ, ∀ᾱ and constraint types at l = none. `tfree` has `tfree_allp`, `tfree_alls` (recursive) and `tfree_imp` (at l = none).

## Rules

    E-Inst-Pt   e : ∀ῑ. T                    ⟹  e : T[x̄]                (e_instp)
    E-Inst-Sess e : ∀ᾱ. T, s̄ contractive     ⟹  e : T[s̄]                (e_insts)
    E-Inst-Imp  Γ ⊢ Φ, e : (Φ ⇒_l T)^a       ⟹  e : T                   (e_instc)

    E-Gen-Pt    v λ or box, Γ,ῑ ; Δ ⊢ v : T                 ⟹ v : ∀ῑ. T      (e_genp)
    E-Gen-Sess  v λ or box, T contractive, ∀s̄. Γ ; Δ ⊢ v : T[s̄]  ⟹ v : ∀ᾱ. T  (e_gens)
    E-Gen-Imp   v λ or box, l ≼ heads(Θ, Δ), Θ − a, Δ − a,
                Γ, Φ ; Δ − a ⊢ v : T                        ⟹ v : (Φ ⇒_l T)^a (e_genc)

E-Gen-Pt opens Γ with the constraint `bcs_true` that states nothing (`hc_open m bcs_true Γ`) and shifts Θ, Δ and F past the m new variables. E-Gen-Imp opens with C at no variable (`hc_open 0 C Γ`). The old E-Inst and E-Gen are derived (`e_inst_all`, `e_force_at`, `hold_at_bind`, `d_inst`, `d_force_at`).

    Sub-Forall-Pt    Γ,ῑ ⊢ T ≤ T'                         (sub_allp)
    Sub-Forall-Sess  T ≤ T', allsub_ok k T T'             (sub_alls)
    Sub-Imp          Γ, Φ ⊢ T ≤ T', a' ≤ a                (sub_imp)

    Lower-Forall-Pt  (∀ῑ. T) − c = ∀ῑ. (T − c)                         (age_allp)
    Lower-Forall-Sess (∀ᾱ. T) − c = ∀ᾱ. (T − c)  when k = 0 or T − c = T  (age_alls)
    Lower-Imp        l ≠ none, c ≤ a: (Φ ⇒_l T)^a − c = (Φ ⇒_l T)^{a−c}  (age_imp)

Lower-Forall-Sess first asked `allsub_ok k T T'`. That premise is not decidable without the ≈ oracle, so algorithmic/Decide.v could not compute aging. The premise `k = 0 ∨ T' = T` keeps aging a subtype step, and `tfix` decides it without comparing types (`tfix_tage`, `tage_tfix`). No example ages a ∀ᾱ with variables over a body that changes.

## Relation clauses

    V⟦∀ῑ. T⟧(v)    = ∀ x̄ of length n. V⟦T[x̄]⟧(v)                               same world, same Ψ
    V⟦∀ᾱ. T⟧(v)    = ∀ s̄ of length k, contractive, scoped, sinsts in the counting modes. V⟦T[s̄]⟧(v)
    V⟦(Φ ⇒_l T)^a⟧(v) = v a value ∧ l ≼ heads(Ψ) ∧ cabove a (counting modes)
                       ∧ ∀ W' ⊒ W, Ψ0. W' ⊢ Φ ∧ mproj Ψ0 = mproj Ψ ∧ ccall a Ψ Ψ0 ⇒ V_{W'}⟦T⟧(Ψ0, v)

The value clause `is_val v` appears at the constraint type only, which is the clause the author agreed to for split-forall. The quantifiers get no clause of their own. Their values come from the body at an instance (`repeat (pvar 0) n`, `repeat SEnd k`), and every body that a value can have reaches a constraint type, an arrow or a box. So the STOP condition of the brief (the value clause on more than one former) did not arise, and no other syntactic clause was added. `Vm_allp_iff`, `Vm_alls_iff`, `Vm_imp_iff` and `Vrel_*_iff` state the clauses, and `Vm_tbox_iff` reproves the old box reading.

## Algorithmic layer

Annotation nodes `AInstP xs t`, `AInstS ss t`, `AInstC t`, `AGenP t`, `AGenS t`, `AGenC t`. Rules `a_instp`, `a_insts`, `a_instc` synthesize and `c_genp`, `c_gens`, `c_genc` check. `c_gens` checks once at the fresh session variables above `gen_base` and asks Θ and Δ contractive. Decide.v decides `ABox` by matching the tbox shape and deciding `Cb = bcs_bind m (bcs_unbind m Cb)`. Surface.v has `IInstP`, `IInstS` (optional lists), `IInstC`, `IGenP`, `IGenS`, `IGenC`. Infer.v has `SInstP` … `SGenC`. `i_instc` emits `bcs_at C []` as a fact to hold, `i_genp` emits nothing and checks the facts of its body under `hc_open m bcs_true Γ`, and `i_genc` is the old `i_gen` at m = 0. Soundness, completeness, decidability and principality keep their statements.

## Ascription

    EAsc e T := e                         (static/Conservativity.v)
    E-Asc   e : T', T' ≈ T, T' contractive ⇒ T contractive  ⟹  (e : T) : T   (e_asc)

The equivalence is `teq`, the ≈ on types that Sub-Box and Sub-Forall-Sess use (`eqT sequiv`). `teq_tsub_both` shows that ≈ is a subtype step both ways, and E-Asc is E-Sub at that step with cost unchanged. The contractivity premise is the one of E-Sub. Without it the rule would ask that ≈ keeps contractivity, which `sequiv` does not obviously do. The ascription erases to e and has no step. `erase (AAsc T c t) = EAsc (erase t) T` holds by computation (`erase_asc`), and `algo_sound_asc` types the erasure of an algorithmic ascription by E-Asc at T itself.

## Examples

- PolyClosure.v. `pc_all := TAllP 1 (TImp LBot (bcs_bind 1 pc_C) pc_fun None)`, typed by E-Gen-Pt then E-Gen-Imp and used by E-Inst-Pt then E-Inst-Imp.
- LetVarCounter.v. The box-or-existential invariant of variable 0 has five shapes, the tbox, its point instance, its constraint instance, the box under ∀ᾱ and the box.
- ThunkWait.v and Rejects.v. The skeleton has `skl_insts` and `skl_instc`. The skeleton of `TAllP` is that of its body, so a point instance is no skeleton step.
- Descent.v. A box value is `PBox σ T`, its type read at σ. `reach R σ T E` says that some point instance at which the constraints of T hold in R gives a box whose result erases to E. V-like reading is a Kripke ∀ over point instances, transparent at ∀ᾱ, and the lower bound with a Kripke implication from Φ at a constraint type. `PV_box_gen` gives the value of every unlimited type. The derivation stack `spo` has six constructors for the six rules. rx_chain_rejected, fjr_lf_rejected and prop7 keep their statements.

## Results

- Full remote build with -B of commit 0668c1ae on ahumoa. EXIT=0, 445 of 445 results of `Print Assumptions` closed under the global context, no axiom. Main had 442. The three new ones are `teq_tsub`, `e_asc` and `algo_sound_asc`.
- No statement changed. This covers both fundamental theorems, adequacy, deadlock and lock freedom, Rejects.v, LFSemSpin, ThunkWait, every example, the principality and completeness of Infer.v, and the soundness and completeness of the algorithmic judgment.
- `make test` fails at test/Lexer.v, which prints the soup notation `a ∈ S^{N,W} _ n⟦Σ ⊢ T⟧` differently. The branch changes no file of soup/ or of the notations, so the failure predates it.
- Tactic changes in examples/Tools.v. `heads_simpl` and `bot_false` rewrite the heads and the ⊥ flag of unlimited types to ∅ and false (`unlimited_heads`, `unlimited_hbot`), because `heads` of ∀ῑ no longer reduces by `cbn`.
- The map (docs/explorer/check.sh clean, 0 errors, 0 warnings), paper/figures and paper/gen are updated. Stale prose is listed in .claude/notes/paper/prose-stale-split-quant.md.
