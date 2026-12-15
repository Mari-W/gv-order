# Talk conventions (agreed with the author, 2026-12-10)

The talk (talk/main.tex) presents GV≺ to colleagues who know GV♯ (paper 1).
These deviations from the paper are intended. A review must accept them and
report only inconsistencies with the Rocq, the map or the paper beyond them.

## Structure and text
- Frame titles "Section: topic": Language, Example, Typing, Semantic typing,
  Lock freedom.
- No visible prose on slides. The author writes the text, marked by
  `% TEXT:` comments. Definitions are formulas, not words.
- Each frame has a `% Source:` comment.

## Colours
- Base: the paper's syntax colours, overridden in the talk to CD colours:
  terms and keywords braun, types blau, processes black (preamble-talk.tex).
- New in GV≺ against GV♯: pale green box (\gvnew), only inside rules and
  judgments, never on definitions. A wholly new rule gets only its name boxed.
- Lock-free additions against the deadlock-free slides: the paper's pink box
  (\lf, rosa40), with the same discipline.
- Metavariable subscripts take the surrounding colour (\idx overridden).

## Notation
- The relation world is written W, like the static world (paper and Rocq: R).
  "Ranked world" only in the lock-free part.
- Every typing judgment carries W (\tyj overridden), as in the Rocq (`typed W`).
- Payload types use self: {!}T.S with T[x/self] (paper: binders !(ξ̄. T)).
- Existential lower bound as subscript ∃_l. Since split-quant (2026-12-11)
  the box □^h[ε] U binds nothing; ∀ῑ.T, ∀ᾱ.T and (Φ ⇒_l T)^a are three
  formers. Since split-box (2026-12-13) E-Box types !e at □^h U with no self,
  and E-Rec (name boxed) binds f at any type of the box, as in the paper.
  Since split-ex (2026-12-13) ∃ῑ.T and Φ ∧_l T are two formers, and
  ∃_l ῑ. Φ. T abbreviates ∃ῑ.(Φ ∧_l T). E-Conj, Sub-Conj and V-Conj have
  boxed names.
- force does not instantiate; instances come from E-Inst-Pt/Sess/Imp
  (frame "Typing: quantifiers"). Ascription (e : T) in the syntax, E-Asc on
  the subsumption frame.
- Γ is a set of facts, extended by ∪ (Rocq: list of (constraint, instance)).
- Δ shows only variables w : T (ends o : S_x appear with processes).
- ▵h = {y | h ≺ y}, with x ≺ ▵h :⟺ x ≼ h (Rocq rest_below).
- κ ∈ ℕ for field labels; branch fields are 0 and 1 (bfield).
- "consistent" spelled out.

## Rules and relation
- Since split-fresh (2026-12-14) one creation rule E-New at Иι. S_ι ⊗ S̄_ῑ
  and the two placements E-At (at a point that exists, the former field
  case) and E-Fresh (fresh base under Φ), as in the Rocq (e_new, e_at,
  e_fresh); E-At and E-Fresh have boxed names, E-New keeps its box as a
  rule GV♯ lacks. acyc and conserv written as formulas from the prose of
  def:creation. Since lf-presentation (2026-12-15) the relation frames
  "Semantic typing: creation" and "Lock freedom: creation in the relation"
  show V-Fresh and E-Place with the placements ρ, T⟨ρ⟩ and W ⊨ ρ.
- Lock-free order (2026-12-15): the property, then one frame per way to
  wait forever (postponement, delegation, link refresh, growing chain),
  each defining the counter or bound it introduces, then the summary
  frame "Lock freedom: types", then the link server, then the rules.
- P-Term without pfree (interfaces hold one end per channel by definition),
  internal channels as a context comprehension instead of pairs(Θ_B, C₀).
- E-Case and V-Ex shown although not instructive (author asked for all rules).
- Term relation: two rules E-Stop (value case at W, V is monotone) and E-Step
  (∀W' ⊒ W). Readiness of terms folded into the session step conditions
  (branch fold-ready, proved equivalent). Process readiness kept (does not fold).
- Process relation: P-Zero, P-Stop, P-Step; Q-Tau without the freshness premise.
- Step conditions with the index reading inlined. Deadlock-free costs: every
  step costs 1 (branch uniform-cost; main's κ_DF still charges link, send,
  select, close 0). Lock-free costs: κ_L.
- Step conditions carry their parameters explicitly: Step^W_ℓ[β, Θ, T, F].
- Theorems frame defines ⊨ inline; Semantic P-Connect with tfree T.
- Quantifier frames (typing and relation, deadlock-free and lock-free) added
  2026-12-13 after split-quant; only the rule names are boxed.

## Examples
- Milner's scheduler drawn with six bases (branch milner-bases, merged), facts
  as generators x⁺ ≺ y, agents coloured.
- Request and reply: the client writes `let ⟨r, r′⟩ = new` (Rocq uses ⟨a, new⟩
  only for the helper d_new_at).
- Connecting client and server: the P-Connect instance is by hand, not a Rocq
  statement.
