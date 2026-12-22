# Answer log

Every exchange between the rewrite session and the answer session, question and answer verbatim, with its date.

## 2026-12-22

### Question

Factual questions from the [gvorder] rewrite session about whether nine conditions of the settled design were needed. A yes, no or "not known" with one sentence of reason each is enough; no documents. Please leave design decisions to the author.
1. Bounds: is an end type S_x^{a,m,u} with "m + m' <= min(u,u')" and link conditions "a1 + m2 > u2, a2 + m1 > u1" used anywhere in a way that would break if u were replaced by n = u - m, an upper bound on the tickets of the dual end (creation: m <= n', m' <= n; link: a1 > n2, a2 > n1)?
2. Is there an example or proof that needs infinite tickets or infinite credit on an END type in the lock-free mode (not on arrows, costs or bounds)?
3. Quantifiers: does any example need a constraint implication or a point quantifier over something other than a function or box type, or need to be partially instantiated without eta-expansion? Does any need the inner lower point of a closure under "forall points. C => ..." to mention the quantified points?
4. Does any example need two different existential forms, i.e. an existential over points without a constraint whose active points matter, or a conjunction C /\ T without an existential?
5. Boxes: does any example use a box in a way that a recursive unlimited function "rec f x. e" (applied to unit, with one unit of cost per call) would not cover?
6. Slack: why is credit slack allowed only at application arguments and sent payloads and not in the general type-equivalence rule? Did a proof or a counterexample force that, or was it a choice?
7. Unlimited types: why are unit, and products and sums of unlimited types, not unlimited? Does anything break if a type is unlimited exactly when all its active points are top?
8. Finished ends: does anything break if an end whose protocol is Skip is unlimited (droppable without a discard operation), with termination allowing unused restricted channels to remain?
9. Processes: is the semantic process relation closed under plain disjoint parallel composition, and under restricting two interface ends of ONE process that sit at dual types and dual points (as one-process fusion)? Does this hold in the lock-free mode too? And is it sound to use one world for a whole process derivation, checking its consistency only in the soundness theorem?

### Answer

Answers to your nine questions about the old development; "read" means I read definitions and proofs and nobody checked the changed version.
1. No (read). For finite m <= u your conditions are equivalent to the old ones, and only annotations with m > u are lost, which no actual end carries. The link condition has to be read as n2 + 1 <= a1, because in the deadlock-free mode both sides are infinite.
2. No (read). The lock-free mode requires finite tickets at every created, interface, restricted and received end, with credit at most tickets, and all end types in the lock-free examples are finite.
3. No to all three (read). In every example the quantifiers and implications end in a function or box type, in two of them with a session quantifier in between, all points are instantiated at once, and the inner lower point is top or bottom.
4. No example needs the first. Two deadlock-free examples use the second, C /\ unit as one arm of a received or computed sum, with no bound point; an existential over an empty list of points would express it (read).
5. No (read), provided f has its generalised type inside e, because recursive examples call themselves at other points. No example uses the upper point of a box.
6. It was a choice. An earlier version allowed slack in a general rule and was proved sound in both modes, and no example was lost when the rule was restricted. Slack also remains in the latent costs of functions and boxes.
7. I found no recorded reason and no counterexample. It is proved that values of unit, and of products and sums of unlimited types, hold no end. Your definition was never tried in Rocq; the one known condition is that an existential or conjunction and its opened body must be unlimited together, which a proof about variable occurrences uses.
8. Not known, since it was never built. Termination was the recorded obstacle to dropping. For copying, the value relation gives each end exactly one owner and lets a box hold no end, so those clauses would have to change.
9. Yes to all, in both modes. Parallel composition is proved for disjoint channels when one component has result type unit and the other's result type holds no end. Fusion is proved for ends of two different channels when the result type holds no end and the interface never contains both ends of one channel; the lock-free mode also asks the ticket bounds of the pair, unless both ends are at Skip. One world is sound (read), because the fundamental theorems for processes never use the consistency premises and only the soundness theorems do.
