# Open questions for the rewrite specification

Each question below is answered by picking one of its options, and the first option is the one the specification recommends and already uses. The questions are grouped into rounds of at most four, so that the answers of one round go into the decision log before the next round is read, and each question names the decision ids it affects (R8.3). Q1 is the one exception to the first-option rule, as it says. The first round holds the questions that reopen or qualify a decided entry, and the second round the recommendations and proposals the log has not yet marked decided. Entries the log marks decided (R5.1, R5.2, R7.1, R7.2, R8.4) are not asked again.

## Round 1: entries of the log that the design reopens or qualifies

### Q1. Where the release-only ghost step runs (R3.7; affects R3.4, R3.5, R6.1)

The ghost step is a release without acquisition, and `Q-Send` asks a released sent end of a restricted channel to be idle in place of pairing it, keeping the condition on its credit; `arrive` and `matched` stay. The open point is the set of channels the release touches after an event, which is one definition. Both counterexamples against a ghost step after offers and links need acquisition, so the uniform form is expected to hold, but it is analysed and not proved, and about thirty proof sites need a repair. The specification therefore states option 2 until a proof of option 1 exists, and recommends option 1.

1. Release after every event, offers and links included. Recommended, pending a proof.
2. Release, but none after offers and links, as specified.

### Q2. Where thread readiness lives (R3.6; affects R3.5, R6.1)

The design keeps thread readiness as a clause of P over every pending action of every thread, with the one `below` definition shared with the term relation, because the lock-free adequacy proof reads it at a thread that is stuck on a restricted end and never steps. The decided entry asks to attach the condition to the update of the acting step.

1. Keep it as a clause of P over the pending actions, as specified, and record R3.6 as realised for the definition and amended for the position.
2. Attach it to the update of the acting process step and reprove lock-free adequacy with a new argument for threads stuck on restricted ends. The specification does not see how that argument goes.

### Q3. E-Gen-Sess and the static lowering of idle ends (R3.8; affects R3.4, R5.2, R7.1)

`E-Gen-Sess` asks a typing at every instance of the mode, and the algorithm checks a generalisation once at a fresh variable and obtains the instances from the closure of typing under session instantiation. That closure fails if the static lowering keeps the credit of idle ends: an end at a variable lowered from a to a − ε under `E-Abs` keeps a in the instance at `Skip`. The fundamental theorem is unaffected in every option, since the static credit is a lower bound and idle ends are exempt from every check.

1. `E-Gen-Sess` with a premise at every instance, the static `Lower-Skip` truncating idle ends at zero, and the two lowerings of the relation keeping idle ends (R3.8 for E and P only), as specified.
2. One lowering everywhere, idle ends keeping their credit statically too, with `E-Gen-Sess` at every instance; the declarative system stays sound, but the algorithm then needs another argument for checking a generalisation once, and none is known.
3. A one-premise `E-Gen-Sess` with the variable free and the side condition α ∉ Δ, with `Lower-Skip`; closure under instantiation then becomes a lemma the rule depends on.
4. Lower idle ends by the cost everywhere, truncated at zero, which makes P lower idle ends too and reverses R3.8.

### Q4. The dual session variable as a constructor (R6.3; affects R2.5, R0.2)

The Autosubst trial generates session variables only if the dual variable becomes a constructor `SDual` applied to a session type, so that substitution leaves `SDual S` where it would otherwise compute `dual S`, and duality moves from substitution time to unfolding.

1. Adopt `SDual` as a constructor, push it inward in `unfold`, and treat it as a head in equivalence and contractivity, as specified.
2. Keep the dual variable as a second variable constructor and write the session substitution by hand, giving up Autosubst for session variables and keeping it for terms only.
3. Represent a dual variable as a variable with a polarity flag inside the variable constructor, so that the generator sees one variable sort and duality flips the flag, which the trial did not test.

## Round 2: recommendations and proposals not yet marked decided

### Q5. Well-formedness at the boundary and at the rules that choose a type (R2.5; affects R0.3, R5.2, R3.2)

The boundary alone does not cover the types that a rule chooses inside a derivation, the protocol of E-New and E-New-At, the argument type of E-Abs, the sum of E-Inj, the type of E-Rec, the target of E-Eqv and the quantified type of E-Gen-Sess, so the invariant `typed_wf` needs the judgment at these rules as well.

1. One well-formedness judgment, asked at P-Term, at every annotation and at every session instance, and as one premise ⊢ T wf at each of the seven rules that choose a type, with `unlimited` structural through the existential and the conjunction so that E-Open-Ex and E-Open-And have no extra premise, as specified.
2. The same judgment and premises, but keep the premise ¬ unlimited T on the opening rules and leave `unlimited` as it is, which changes the fewest lemmas.
3. Separate contractivity premises on the rules that choose or unfold a type, and the premise on the opening rules, without one judgment.
4. The judgment at the boundary only, and state `typed_wf` for algorithmic derivations, whose types all come from annotations.

### Q6. Rankings for templates (R5.4; affects R5.1, R2.2)

1. A ranking into the naturals or small ordinals found by a linear program outside Rocq and checked by a Rocq certificate checker, used only for `ranked` and `rankable` with templates, as specified.
2. Decide `ranked` and `rankable` with templates by a bounded search inside Rocq, with no external tool, accepting that the search is incomplete in a way that is harder to characterise.
3. Restrict templates so that `ranked` and `rankable` are decided by the finite-fact algorithm on one unrolling, and check whether the three template examples survive the restriction.

### Q7. Scope of the certificate checker and of the program logic (R6.2, R6.1; affects R6.1)

A count of the examples found that the checker replaces hand proofs only for the eleven lock-free results and, in deadlock freedom, for the two closed examples proved in the relation and not typed (a thread that branches on a flag it computes itself, and a tree of three threads around it), and that no example needs the program logic of R6.1.

1. The checker for the lock-free examples and the two deadlock-free examples, the other closed deadlock-free examples stay typing derivations, and the program logic stays out of the ten stages until an example needs it, as an optional item with the names `wp`, `wp_bind`, `wp_frame`, `wp_op` and `E_frame`, as specified.
2. The same scope for the checker, and the program logic in stage 10.
3. The checker for the lock-free examples only, with the two deadlock-free examples kept as hand proofs on E, and no program logic.
