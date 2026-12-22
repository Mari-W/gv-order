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

### Question

Four definitions the specification only refers to, and three proof facts, for the [gvorder] rewrite session.
The author asked me to get the definitions from you, because the rewrite repository has no paper/ folder. Please state each in plain mathematics (or, if the author allows it, tell me where the current paper source is).
D1. The link substitution on ends for `link <o1,o2>`: which end is replaced by which, and what happens when one or both channels are restricted, or when o1 and o2 are the two ends of one channel.
D2. The rank condition of creation in the lock-free mode: what exactly "the new points fit under the old ones" says for a fresh point variable, a constraint and the known facts.
D3. For a message that crosses the interface: the exact conditions on the sent private ends and the duals that stay (send), and on the arriving ends and the channels that become restricted (receive).
D4. The condition that pairs the sent ends with their duals in the lock-free mode, for held ends.
Proof facts, one or two sentences each, marked proved or read:
P1. Was the rule that connects two processes proved from the closure under disjoint parallel composition followed by closure under fusion, one channel at a time, or directly? If not directly, was anything lost for a cut of several channels?
P2. Did any proof need the lock-free update of the ownership map to be a function of the event, i.e. would the proofs of fusion, parallel composition and lock-freedom adequacy work if the relation only asked for SOME next map in which the acting thread's other ends lose at least one credit, the acted end returns to its tickets at the next point, and only the ends in a message change owner? Which freedom in choosing the next map is known to break closure under fusion?
P3. Term typing takes order facts from the world and from the fact context. Does any typing rule or proof treat the two differently, or could the world simply be the initial fact context, with program order (x below x+ and below the dual of x+) built into the order judgment?

### Answer

Answers to your four definitions and three proof facts; I cannot tell you where the paper source is, only the author can, so the definitions are stated here. "Proved" means proved in Rocq, "read" means I read definitions and proofs. I ran no build.

D1 (read). The substitution sends the dual of o1 to o2 and o1 to the dual of o2, leaves every other end unchanged, and is applied to all threads, the acting one included. The channel of o1 must be restricted and is removed. The pair is unordered, so if both channels are restricted either one may be the removed one, and if only one is, it is that one. If neither is restricted, the link is an offer to the environment and nothing is renamed. If o2 is the dual of o1, the substitution is the identity and only the channel is removed.

D2 (read). "Below" means derivable from the world and the known facts, a new point is one whose base is the fresh variable, and a step s' -> s is a fact of the constraint between new points or program order. The condition asks that steps are well founded, that every fact of the constraint between two old points is derivable, and that there is a relation R between new points and nonempty finite sets of old points with three properties. (i) For each fact u < y with u new and y old, some T with R(u,T) has all its points below y. (ii) If R(s,T) and s' -> s, then some T' with R(s',T') has each of its points below some point of T. (iii) If R(s,T) and z < s is a fact with z old, then z is below some point of T.

D3 (read). Send: the ends in Theta_e belong to restricted channels, neither they nor their duals are in the interface, and Sigma_e holds exactly the duals of ends of Theta_e that are not themselves in Theta_e. For each o : S_y in Theta_e, the dual of o is in Sigma_e or Theta_e at the dual point of y, with a protocol equivalent to dual(S) up to credit and ticket annotations. Receive: the arriving channels are disjoint from the restricted ones, no arriving end is already in the interface, and an arriving end whose dual is in the interface or arrives too sits at the dual point with a dual protocol, again up to annotations. D is exactly the set of channels of such arriving ends. The new interface is the old one, with the received-on end advanced, together with the arriving ends, minus both ends of every channel in D.

D4 (read). For every sent restricted end at S whose dual is in Sigma_e or Theta_e at S', dual(S) is below S' in the credit-slack order on protocols, not just equivalent up to annotations. If the sent end is held in the ownership map with tickets m and bound u, and its dual has m' and u' in the next map or among the sent ends, then m + m' <= min(u,u'). If the sent end is not held, it is at Skip with a <= m < infinity.

P1 (proved). Directly, for a whole cut of several channels at once and in both modes, by simultaneous induction on the steps of the two processes. Closure under fusion, stated for a set of channels, is a lemma inside that proof. The derivation through disjoint composition was not carried out, so I know of no loss.

P2 (proved for the old definition, the counterexample is on paper). No proof needed a function, because internal steps and all offers except receive ask only for some next map with a strict decrease, and the proofs of fusion, composition and adequacy go through; spawn and link also change owners there. At an offered receive the decrease is exactly one credit, and what matters is that the receiver chooses it, since quantifying over all decreases breaks the fundamental theorem. The freedom known to break fusion is to take a restricted channel that was released from the map back into it, with new owners and credits, after an offer.

P3 (read). No term rule distinguishes them, since each reads both only through one derivability judgment, and program order is already built into that judgment through the world. The proofs treat them differently in that world facts mention only constants, so instantiating point variables leaves them unchanged, and the semantic world has to model them, while hypotheses have to hold at the chosen instance. The process rules read the world alone, for the consistency check and for the join when two processes are connected. Using the world as the initial fact context was not tried, and I found nothing in the term rules that prevents it.

### Question

One question for the [gvorder] rewrite session, on whether tickets and bounds of an end type serve anything other than linking in the lock-free mode.
Please mark answers proved or read.
Q1. Apart from the two conditions on linking (a1 + m2 > u2, a2 + m1 > u1), does any proof (fusion, composition, fundamental theorem, adequacy) or example need that the credit after an action returns to a number fixed in the type, or that credit <= tickets, or the bound on the ticket sum? In other words, would a system without link be sound if an action could leave its end with any finite credit?
Q2. I consider separating the two uses: the credit a may be reset to any natural number, and each end type carries two constants (i, j), its own link number and that of its dual end, swapped by duality, with link allowed when i1 > j2 and i2 > j1. The adequacy measure would be the pair (link number, credit) of the dual end, ordered lexicographically. Do you know a counterexample, or an example or proof of the old development that this would break?

### Answer

Answers on what tickets and bounds serve besides linking. "Proved" means proved in Rocq, "read" means I read definitions and proofs, "paper" means an argument I made while answering. I ran no build, and neither changed system was ever built.

Q1 (read, except where marked). No, I found no proof or example that needs any of the three for a purpose other than linking. In the adequacy proof the ticket sum and credit <= tickets are used only in the case of a link, and the other cases need only that every credit is finite and drops at each action of the holder on another end. The proofs of fusion and composition also carry the two bounds, but to re-establish the same conditions afterwards, and the lemma that raises credits has the cap in its statement. A system without link where an action leaves its end with any finite credit should therefore be sound, because while a thread waits on an end nobody can act on the dual end without serving it (paper, not proved).

Q2 (read, except where marked). I know of no counterexample to lock freedom, and the lexicographic measure does drop at a link, because the waiting thread's partner goes from link number i1 to j2 < i1, or from i2 to j1 < i2 (paper). What does break is the exact swap: after the link the two remaining ends carry (j1,i1) and (j2,i2) and are each other's duals, although j2 < i1 and j1 < i2. Only the inequality survives, that the second number of an end is at least the link number of its dual end, and the old development also asked only an inequality, at creation, at a cut and for arriving ends. The two lock-free examples with a link meet your condition with i = m and j = u - m, and so does every link the old rule accepts, provided credit is at most tickets (paper). The looping program that links its parameter to a new channel stays rejected when the new channel has swapped numbers (paper), but its Rocq proof argues through credit <= tickets and would not carry over.

### Question

Seven factual questions about the earlier development: worlds, ordinals of points, the rule for `new`, and lock freedom.

I am about to outline changes to the paper draft and want to check my assumptions against what the earlier Rocq proof actually did. Please say for each answer whether it is proved in Rocq, only written down, or your inference. "Not known" is a fine answer. Please point out any assumption that is wrong, also if I did not ask about it.

1. Ordinals of points. Does the lock freedom proof use the ordinal of a point for anything beyond well-founded induction, such as arithmetic on it, comparing two points that the order leaves unrelated, or combining it with credits or the step index? Would a well-founded strict order on points do?
2. Growth of worlds. When a world grew, could the order between two OLD points change (in the deadlock-free version and in the lock-free one)? Could a NEW point end up below an old one, and did any proof rely on that?
3. Coming back to a smaller world. Is there a lemma, or a failed attempt or counterexample, that takes membership at a larger world to membership at a smaller one when the type, the future and the owned ends mention only points of the smaller world?
4. The clause for the existential over points in the value relation. Did its witness have to be a point of the current world, or could it lie in a larger one? Where else could the world grow besides at `new`?
5. A separate rule that only introduces a new point with its facts (creating no channel, at any term, also a value), with `new` typed only at a known point. Was that considered, and if it was rejected, why?
6. Facts at `new`. Does any example or typed program use a constraint with a fact "new point below old point"? Which ones, and what is it needed for?
7. Lock freedom. Which statement was proved: every fair run eventually serves every waiting thread, or "from every reachable process, some continuation serves the waiting thread"? Is there a proof that steps of different threads commute (a diamond property), in particular with `link`?

### Answer

Answers to the seven questions on worlds, ordinals, new and lock freedom.

"Rocq" means that I read the definition or the proved statement today, without rebuilding. "Written" means an argument in prose only, and "inference" is mine. I correct assumptions that your questions contain, but I do not comment on assumptions you did not ask about.

1. Ordinals. Only the lock-free worlds carry ordinals, and the adequacy proof uses them only for well-founded induction, nested outside a separate induction on credit and never combined with the credit or the step index (Rocq). Building the world at `new` uses more, namely successors, suprema and, under excluded middle, the largest of finitely many ordinals, whose points the facts may leave unrelated (Rocq). A well-founded strict order in each single world is not enough, because a run may add ever lower points, so that every world is well-founded and their union is not (inference). The proof needs the union of the orders along the run to be well-founded, and it gets this from the fact that an ordinal never changes once chosen (Rocq). Whether that can be had without ordinals is not known.

2. Growth. In the deadlock-free version the definition of a larger world allows new order between old points, although the world actually built at `new` adds none (Rocq). In the lock-free version the order between points of the old world cannot change, because it is the comparison of their fixed ordinals (Rocq). A new point can lie below an old one in both versions, and the soundness proof of `new` and several typed examples rely on it (Rocq).

3. Smaller world. I found no such lemma for the value, expression or process relation. The statement as you phrase it is false for values. Take the value ∗ at type ∃ι. (x₁ ≺ ι ∧ ι ≺ x₂) ∧ 1, in a world where x₁ ≺ x₂ holds with no point between them, and extend it by a point between the two (inference, a variant of a written example).

4. Existential. The value relation does not grow the world at the existential, and the constraint must hold of the witness in the current world (Rocq). The witness itself is not required to belong to the world, so with an empty constraint any point will do (Rocq). The relation lets the proof choose a larger world in two places, at a `new` step of an expression and at any silent step of a process (Rocq). The other clauses that mention larger worlds, such as those for steps, functions, boxes and constrained types, quantify over all of them (Rocq).

5. Separate rule for points. Yes, it was considered and not adopted, while `new` at a known point was adopted next to `new` at a fresh one. The rule cannot be proved sound against the old relation at a value, because a value is read in the current world, which need not contain a point satisfying the new facts (written). It would have needed a relation that may move to a larger world at every clause, for which monotonicity in the world and the clauses for the quantifiers would have had to change (written). No closed program that deadlocks under the rule is known.

6. New below old. Yes. Examples are two small programs that create a second channel and close it while still holding the first, a request that sends its reply end along (also typed as lock free), a recursive chain of channels, and recursive fork-join workers (Rocq). The fact is needed when a thread acts on the new channel while it holds an end at the old point. For the two small programs it is proved that, with a constraint at a fresh point whose facts all end at new points, the thread that closes the new channel before the old one has no typing (Rocq). For the others I know of no such proof.

7. Lock freedom. The first form was proved. In every weakly fair maximal run, every thread whose next step is a session action or a link eventually takes part in a step (Rocq, with excluded middle and functional choice as hypotheses). I found no theorem stated in the second form. I also found no proof that steps of different threads commute, with or without `link`.

### Question

Follow-up on your answer 6: do the programs that need a new point below an old one also type with `new` at a KNOWN point?

Background: the draft now forbids facts "new point below old point" when a fresh point is introduced. The inner channel is meant to sit at an unused field of the old point instead. For example, a function that receives an end `a` at x and closes its own channel `c` before `a` puts `c` at x·7 and asks its caller for the fact x·7 ≺ dual(x), which is introduced together with x.

1. For each of the five programs you named (the two small ones, the request that sends its reply end along, the recursive chain of channels, the recursive fork-join workers), please give the program text and the types and facts it was typed with, short form is fine. Mark which were typed for lock freedom too.
2. Is any of them proved or written to be typable with `new` at a known point? Is any known NOT to be?
3. Your statement that the thread "has no typing" when all facts end at new points: does it assume that the old end sits at a fixed point with no facts about its fields, or does it also cover facts such as x·7 ≺ dual(x) given in the context?
4. Do you know a program where the inner channel cannot go to a field of a known point, for instance because the old end arrives at a hidden point (∃) or in a message, or because one function is used by callers that cannot supply the facts?

Please mark each answer as Rocq, written, or inference, as before.

### Answer

Three of the four follow-up questions on `new` at a known point are answered, and the program listings are pending with the author.

As before, "Rocq" means that I read the definition or the proved statement today without rebuilding, "written" is an argument in prose only, and "inference" is mine.

1. Program texts, types and facts. This is more than I may send without the author's consent, so I am asking the author and the answer is pending. What I can say now is which were typed for lock freedom. Only the request that sends its reply end was, and the others were typed for deadlock freedom only (Rocq). The recursive chain and the basic recursive fork-join worker have no lock-free typing at all, wherever their channels are placed (Rocq, under excluded middle).

2. Known points. The recursive fork-join workers are typed with every inner channel at a field of the parameter's point, and so is the request, with the reply end at the payload's own field, both for deadlock freedom (Rocq). The fork-join workers then assume infinitely many facts about nested fields, because each child runs the same function at a field of its parent. No finite set of facts is closed under such a call (written). For the chain, one of its two inner channels was typed at a field and the other only at a fresh point below old ones (Rocq). I expect that the other one and both small programs also type at an unused field (inference), and I know of no proof that any of the five cannot be typed for deadlock freedom with `new` at known points.

3. Scope of "has no typing". The lemma holds for every context, so facts such as x·7 ≺ dual(x) may be present and the old end may sit at any point in scope (Rocq). It does assume that the new channel sits at the fresh point itself. It therefore says nothing about a channel placed at x·7.

4. Programs beyond fields. I know of no program that is proved or written to be untypable for this reason. For a hidden point or a message, the facts about its fields would have to be part of the existential's constraint or of the facts stated where the carrier is created, because opening an existential may not add order between old points (the last part is Rocq, the rest inference). A caller that received its end without these facts cannot add them later, so it could not call such a function (inference).

### Question

Question 1 of the previous exchange, which was pending. The author agreed on 2026-12-22 to send the program texts, types and facts.

### Answer

The author has agreed that you get the five programs from your question 1, so here are their texts, types and facts.

All typings below are in Rocq. I read them today, without rebuilding. Each is for deadlock freedom, and program 3 has one typing for lock freedom as well.

Notation: x̄ is the dual point, x⁺ the next point, x·k a field. A field is the same from both ends, x̄·k = x·k. (x·k)‾ is its dual point. The order contains x ≺ x⁺ and x ≺ x̄⁺. "f: new at x" means `new` at the known point x, and "fresh π {…}" means `new` at a fresh point π with these facts. Close is the protocol that only closes, !∗ and ?∗ send and receive a unit. close(send(∗, d)) closes the end that the send returns.

1. TWO UPPER BOUNDS
main = let (a, a') = new in let (b, b') = new in
       spawn (close a'; close b');
       let (d, d') = new in spawn (close d');
       close d; close a; close b
Types: a, b, d : Close, at ρ, ρ·0 and π. a', b', d' at the duals.
a: fresh ρ {ρ ≺ (ρ·0)‾, ρ·1 ≺ ρ̄, ρ̄ ≺ ρ·0}
b: new at ρ·0
d: fresh π {π ≺ ρ̄, π ≺ (ρ·0)‾}
No channel sits at ρ·1.

2. TWO ENTRIES
main = let (a, a') = new in let (e1, e1') = new in let (e2, e2') = new in
       spawn (close e2'); spawn (close e1'); spawn (close a');
       let (d, d') = new in
       spawn (close e1; close e2; close d');
       close d; close a
Types: all Close, a at ρ, e1 at ρ·0, e2 at ρ·1, d at π.
a: fresh ρ {ρ·0 ≺ (ρ·1)‾, ρ·0 ≺ ρ·2, ρ·2 ≺ ρ̄, ρ·1 ≺ ρ·3, ρ·3 ≺ ρ̄}
e1, e2: new at ρ·0 and ρ·1
d: fresh π {ρ·0 ≺ π, ρ·1 ≺ π, π ≺ ρ̄}
No channel sits at ρ·2 or ρ·3.

3. REQUEST WITH ITS REPLY END
main   = let (a, a') = new in spawn (server a'); client a
client = let (r, r') = new in let a = send(r, a) in
         let (u, r') = recv r' in u; close r'; close a
server = let (r, a') = recv a' in let r = send(∗, r) in close r; close a'
r : !∗.Close. The payload point of a send at x is x·0, written ι₀ inside the protocol.

(3a) r at a fresh point σ, sent as a package.
a : !(∃σ'. C_p ∧ (!∗.Close)@σ').Close, where the ∃ also records a lower bound ℓ of the ends in the package.
  ℓ = ι₀, C_p = {ι₀ ≺ σ'‾, σ'⁺ ≺ ι₀⁺}
  a: fresh ρ {ρ ≺ ρ·0, ρ·0 ≺ ρ̄⁺, (ρ·0)⁺ ≺ ρ⁺}
  r: fresh σ {ρ ≺ σ, ρ·0 ≺ σ̄, σ⁺ ≺ (ρ·0)⁺, σ̄⁺ ≺ ρ̄⁺}
(3b) As (3a), with other facts.
  ℓ = ῑ₀, C_p = {ῑ₀ ≺ σ'‾, σ'⁺ ≺ ι₀}
  a: fresh ρ {ρ ≺ (ρ·0)‾, (ρ·0)‾ ≺ ρ·0, (ρ·0)‾ ≺ ρ̄⁺, ρ·0 ≺ ρ⁺}
  r: fresh σ {ρ ≺ σ, (ρ·0)‾ ≺ σ̄, σ⁺ ≺ ρ·0, σ̄⁺ ≺ ρ̄⁺}
(3c) Lock freedom. As (3a), but the facts at ρ also contain, for δ = (ρ·0)·1, the three facts ρ·0 ≺ δ, δ⁺ ≺ (ρ·0)⁺ and δ⁺ ≺ ρ̄⁺. No channel sits at δ. a and a' have 2 tickets and bound 4, r and r' have 1 ticket and bound 2, and the packed end travels at credit 0. The theorem takes excluded middle and functional choice as hypotheses.
(3d) r at the payload field, no package. The client's `new` is bound in the same step as a.
  a : !((!∗.Close)@ι₀).Close
  a: fresh ρ {ρ ≺ ρ·0, ρ ≺ (ρ·0)‾, (ρ·0)⁺ ≺ ρ⁺, (ρ·0)‾⁺ ≺ ρ̄⁺}
  r: new at ρ·0

4. RECURSIVE CHAIN
grow = rec f. λw. let (c, c') = new in let (d, d') = new in
       spawn (let (u, d') = recv d' in u; close d');
       close(send(∗, d)); spawn (f c'); close c; close w
main = let (w, w') = new in spawn (close w'); grow w
Types: w, c : Close, d : !∗.Close, grow : ∀ι. H(ι) ⇒ □(Close@ι ⊸ ∗), and grow is called at ρ.
(4a) F(x) = {x·0 ≺ x̄}. H(ι) is F(ι) together with F((ι·k₁·…·kₙ)‾) for every nonempty sequence of fields.
  w: fresh ρ H(ρ)
  c: new at ι·0
  d: fresh π {π ≺ y, π⁺ ≺ y | y ∈ {ῑ, ι·0, (ι·0)‾}}
(4b) The same text. H is empty, and w is created at a fresh ρ without facts.
  c: fresh π_c {π_c ≺ ῑ}
  d: fresh π_d {π_d ≺ y, π_d⁺ ≺ y | y ∈ {ῑ, π_c, π̄_c}}

5. RECURSIVE FORK-JOIN WORKERS (three programs)
H is built from F as in (4a). Each worker has type ∀ι. H(ι) ⇒ □(S@ι ⊸ ∗) and is called at ρ̄.

(5.1) wk = rec f. λw. let (c1, c1') = new in let (c2, c2') = new in
           spawn (f c1'); spawn (f c2'); close c1; close c2; close w
main = let (w, w') = new in spawn (wk w'); close w          S = Close
  Fields: c1 at ι·0, c2 at ι·1, F(x) = {x·0 ≺ (x·1)‾, x·0 ≺ x̄, x·1 ≺ x̄}
  Fresh:  c1 at π₁ {π₁ ≺ ῑ}, c2 at π₂ {π₁ ≺ π̄₂, π₂ ≺ ῑ}

(5.2) fact = rec f. λy. let (a, a') = new in spawn (f a');
           let (z, a) = recv a in z; close a; close(send(∗, y))
main = let (y, y') = new in spawn (fact y'); let (r, y) = recv y in r; close y
S = !∗.Close, a : ?∗.Close
  Fields: a at ι·0, F(x) = {(x·0)⁺ ≺ x̄}
  Fresh:  a at π {π⁺ ≺ ῑ}

(5.3) fib = rec f. λy. let (a, a') = new in let (b, b') = new in
           spawn (f a'); spawn (f b');
           let (z2, b) = recv b in z2; close b;
           let (z1, a) = recv a in z1; close a; close(send(∗, y))
main as in (5.2), S = !∗.Close, a, b : ?∗.Close
  Fields: a at ι·0, b at ι·1, F(x) = {(x·1)⁺ ≺ (x·0)‾, (x·1)⁺ ≺ x̄, (x·0)⁺ ≺ x̄}
  Fresh:  a at π_a {π_a⁺ ≺ ῑ}, b at π_b {π_b⁺ ≺ π̄_a, π_b⁺ ≺ ῑ}

In the field typings of 5 the outermost channel is created at a fresh ρ with the facts H(ρ̄). In the fresh typings H is empty and ρ has no facts. The fresh typings of 5 use a slightly different text, in which each pair is first bound to a variable and then split.
