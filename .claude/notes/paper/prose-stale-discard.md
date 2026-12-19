# Prose made stale by discard, 2026-12-19

The Rocq at 74a0dcaf adds `discard e` (E-Discard, `e_discard`). It drops an end whose protocol unfolds to Skip, needs no partner and asks no order fact, and its cost is that of a link. Close acts only at Close in both instances, so close at Skip is gone. E-Link asks `lhead S`, written $\acts\,\sty$ in the figures. O-Link and Q-Link ask $\sty \not\doteq \Skip$ (`ldual`). O-Discard, Q-Discard (`dis_env`) and P-Act-Discard are new. The order condition and readiness compare with the ends not at Skip only. The figures, paper/gen, the map and the talk are updated. The prose is not.

## Paragraphs

- paper/2-language.tex:20. The paragraph on the steps of fig:reduction names P-Act-Choice, the link and P-Act-Session and leaves out P-Act-Discard. True now: a discard is a step of one thread that removes $\ech\,\eo{}$ from $C$. On a restricted channel the other end becomes an interface end, and a discard of an interface end leaves $C$ unchanged.
- paper/3-typing.tex:85 (PAR). "E-Send, E-Recv, E-Close ... the agents of the scheduler send and close". No PAR covers E-Discard. E-Close now asks $\unfold(\sty) = \Close$ in both instances.
- paper/3-typing.tex:89 (PAR). "E-Link, dual types at dual points". E-Link also asks $\acts\,\sty$, an action at the head of the protocol, so two ends at Skip are discarded and never linked. The definition of $\acts$ sits under the rules of fig:typing-core and has no prose.
- paper/4-relation.tex:96 (PAR). "obligations per label" lists O-New, O-Send and O-Recv. O-Discard is new, and O-Link asks the linked end not at Skip.
- paper/4-relation.tex:119 (def:proc-rel). "$\tau$ is an internal step ... and the other step conditions belong to the actions on interface ends." True now: Q-Tau covers the internal steps other than a discard. Q-Discard covers every discard, of an end of a restricted channel or of an interface end at Skip.
- paper/4-relation.tex:344 (def:lf-rel, item on $\hnext{\tau}$). The cases of the update name a creation, a message and a link. The discard case of fig:proc-next is missing. A discard removes its end from both maps. On a restricted channel it also removes the other end from $\Psi$, and that end enters $\senv$ at $\Skip$ when a thread holds it.

## Talk

- talk/main.tex:1532, frame "Lock freedom: choice, link and discard". The TEXT line speaks of choice and link only. The frame now also shows E-Discard, which costs nothing and asks no order fact.
- talk/main.tex:1867, frame "Lock freedom: close, link and discard". The TEXT line speaks of close and link only. The frame now also shows O-Discard.
- talk/main.tex:769, 790 and 879. The frames "Semantic typing: close, link and discard" and "Semantic typing: process choice and discard" got new TEXT lines from me, and the split-off frame "Semantic typing: choice" got one too. The author may want to rewrite them.

## Figure captions and tables edited here

- paper/4-relation.tex:77 (table of def:readiness). $\dual{\cTheta \setminus O}$ is the set of dual points of the ends that are not offered and not at $\Skip$.
- paper/figures/typing-core.tex: the Description names E-Discard and the action head.

## New material without prose

- E-Discard, O-Discard, Q-Discard and P-Act-Discard.
- The example ex-discard (examples/LFDiscard.v) in paper/gen/examples.
- ex-tree-ser now discards its two ends at Skip. Any prose that cites it as a close at Skip is stale. No such sentence was found in paper/*.tex.
