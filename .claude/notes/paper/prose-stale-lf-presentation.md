# Prose made stale by lf-presentation, 2026-12-15

Branch lf-presentation changes the figures of the lock-free part and the
notation macros, not the rules. fig:lf-failures has four rows, one per way
a thread waits forever (postponement, delegation, relinking, a growing chain
of waits), with the counter or rank that excludes each and the premise that
reads it. notation.tex has `\ct` for the run-time counter $\mathsf{ct}(o)$
and `\lfann{a}{m}{u}` for the shaded superscript of an end type, and the
figures use both. The map block t-lf-counters tells the same story in the
same order. The note .claude/notes/lf-presentation-2026-12-15.md has the
table and the proposals. The prose is not changed.

Every entry of prose-stale-split-fresh.md still applies.

## Paragraphs

- paper/4-relation.tex:235 (heading "Three Ways to Wait Forever"). The
  figure now shows four. True now: a thread waits forever in four ways, and
  the fourth, a chain of waits that grows forever, is excluded by ranks
  rather than by a counter.
- paper/4-relation.tex:239 (PAR). "a thread waits forever in three ways,
  each excluded by one rule on counters (fig:lf-failures) | example:
  rx-postpone, rx-delegate, rx-relink". Four ways, and rx-chain is the
  fourth example. The fourth is excluded by $\rankable$ at E-Fresh and
  $\ranked\,W$ at P-Term and P-Connect, not by a counter.
- paper/4-relation.tex:241 (def:lf-ann). The definition writes
  $\mathsf{ct}(o)$ inline. The macro is `\ct`. Its first item says "Every
  action or force of a thread lowers the counters of the other ends it owns
  by one". True now and unchanged, but the figure also states the floor, an
  action needs $\ct \geq 1$ on every other live end, which the prose does not
  say. The third sentence of the second item reads $a \leq \mathsf{ct}(o)
  \leq m$. True now.
- paper/4-relation.tex:252 (prose after def:lf-ann, "Unlike the fuel of
  Lawyer and Lantana"). Unchanged in content. The figure now also names the
  reset to $m$ at an action on the end, which this sentence says in words.
- paper/4-relation.tex:267 (PAR before the figure input). "endless links,
  each link hands the waiting end a new dual end, the new dual end has a
  lower counter, so a wait meets at most N links". The bound is $\bnd$ of
  the end, not $N$, since co-tickets (2026-12-03). The figure row reads
  "at most $\ct(\dual{o})$ links".
- paper/4-relation.tex:270 (PAR). "counters alone do not exclude cyclic
  waits, orders and counters in one judgment". Now also the place to say
  that counters alone do not exclude a growing chain of waits, which the
  fourth row of fig:lf-failures states and sec:lf-ranked explains.
- paper/4-relation.tex:302 (subsubsection "Ranked Worlds"). With the chain
  as the fourth row of fig:lf-failures this subsection becomes the
  explanation of that row. Its first sentence may point at the figure. The
  PAR at 309 ("a waiting chain that grows forever | rx-chain") is now the
  example of the fourth row, not a separate motivation.
- paper/4-relation.tex:360 (thm:lf-fundamental, the sentence after item 3,
  "The proof of the third item measures a thread waiting on an end $o$ by
  the fuel of $\dual{o}$ in $\Psi$ and by the rank of the point of $o$").
  The caption of fig:lf-failures now states this measure as the pair
  $(\varrho(x), \ct(\dual{o}))$. One of the two may cite the other.
- paper/3-typing.tex:26 (conv:lf). Lists the shaded annotations in the
  order fuel, tickets, bound, closure fuel, latent cost, cost. The story
  of fig:lf-failures introduces them in the order fuel and cost
  (postponement), payload loss (delegation), tickets and bound (relinking).
  The convention may follow that order. Content unchanged.
- paper/3-typing.tex:56 (def:judgment, row $\varepsilon$). "cost, an upper
  bound on the number of session actions and forces $e$ performs before it
  returns". True now. The figure row for postponement names the same two
  kinds of step.
- paper/4-relation.tex:245, lf-example caption, fig:types table. These
  write $\mathsf{ct}$ and $^{a,m,\bnd}$ by hand where the figures now use
  `\ct` and `\lfann`. Cosmetic.

## Figure captions and headings (left for the author)

- fig:lf-failures caption is new text and reads "Four ways ... and the
  counter or rank that excludes each. Lock-free adequacy measures the wait
  by the pair $(\varrho(x), \ct(\dual{o}))$." The author may want to move
  the second sentence into sec:lf-theorem.
- The talk frames "Lock freedom: fuel against postponement", "payload fuel
  against delegation", "bounds against link refresh" and "ranks against a
  growing chain" now define their symbols on the frame and come before the
  summary frame "Lock freedom: types". Their `% TEXT:` lines are drafts for
  the author.
