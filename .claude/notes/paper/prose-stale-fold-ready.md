# Stale prose on branch fold-ready (2026-12-10)

The displays in paper/ follow the Rocq of fold-ready. E has two cases, a
value at R and the step conditions in every R' ⊒ R (`Ebody`, `MEbody`).
O-Close, O-Send, O-Recv, O-Select and O-Branch ask the order premise
x ≺_R dual(Θ ∖ o) ∪ F (`below_end`). O-Link and the steps on no end ask
none. Readiness of a term is a lemma (`ready_of_steps`, `Esteps_ready`,
`MEsteps_ready`, equivalence `Erel_iff_ready`, `Em_iff_ready`). P has two
cases, P-Stop at R and, for a reducible process, P-Ready and P-Step in
every R' ⊒ R (`Pbody`, `MPbody`). RT-Below and RP-Above now range over all
ends that are not offered, ends at Skip included, as `below_rest` and
`above_offered` do since skip-cfst. The table row under def:readiness
says so. The prose below still describes the old rules. Lines are those of
the commit that adds this note.

- 4-relation.tex:53, "A stuck term waits on the ends it offers. It is ready
  when those ends come first in $R$ ..." The definition holds, but no
  sentence says that E no longer asks readiness. A reducible term in E is
  ready in each larger world as a consequence of the order premises of the
  session steps (`Esteps_ready`), and E with a readiness clause is the same
  relation (`Erel_iff_ready`). The paper has no lemma for this yet.
- 4-relation.tex:81, "RT-Below asks every offered point below the dual
  point of each live end of $\cTheta$ that $\tm$ does not offer ... RP-Above
  asks each live end of the interface that $\proc$ does not offer ..." Ends
  at Skip count in both rules (`below_rest`, `above_offered`). The same
  sentence still names RP-Done, listed in prose-stale-2026-12-10.md.
- 4-relation.tex:84, `% PAR:` line "term relation, stop, ready, step". E
  has no ready clause. The plan line could read "stop at R, step in each
  extension of the world, readiness derived".
- 4-relation.tex:87-89, def:term-rel. No sentence explains the order
  premise $x \ordW[R] \dual{\cTheta \setminus \eo{}} \cup F$ of the five
  session rules in fig:term-obl, nor that the value case reads $R$ alone
  because $\mathcal{V}$ is monotone (`Vrel_mono`, `Vm_mono`). The plan
  line at 4-relation.tex:91 names no order premise either.
- 4-relation.tex:119, def:proc-rel. The paragraph does not say that P-Stop
  reads $\mathcal{V}$ at $R$ and that the world quantifier covers only the
  reducible case. Nothing there is false.
