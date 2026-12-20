# Ghost step and arrive, two experiments (2026-12-20)

Branch `worktree-agent-a468fad12e1c5cf2b`, off `80f8a85e`. Both stages are
negative. Stage 2 leaves one lemma in the code.

## Stage 1. A uniform ghost step

**Result.** It does not go through, and it cannot be repaired by proof work,
because two theorems become false: lock freedom of closed configurations
(`plf_adequacy`) after links, and closure under fusion (`Pm_gfuse`) after
offers.

**Why the exception exists.** It is documented, in
`.claude/notes/redesign/p-xi-log.md`, entry C13' (2026-12-02), with the
counterexamples G1 and G2. D3 of the same log confirms that C13' stands after
`hlink` was folded into two cases. Both counterexamples were rechecked against
the present definitions.

- G1, links, against adequacy. Thread t waits on o2‾ and thread u runs
  `rec f o2 = force; let (c, c') = new in spawn (f c'); link(c, o2)`, where
  the ghost step after `new` releases c. The τ link takes the second case of
  `hlink` (o1 = c is not held), and since `ech o2 ∈ C` it releases the
  channel of o2. Today no ghost step follows, so t, which waits on o2‾ and
  holds nothing, breaks `hk_redex`, and P has to use the first case, whose
  `tlink` bounds make credits decrease. With `cghost = cpost`, the ghost step
  over `C ∖ {c}` acquires `ech o2` again at chosen entries, the child holding
  o2 and t holding o2‾ at fresh credit within `hk_cap` and `hk_tsum`. Each
  round resets the partner's credit, so P holds along a run in which t never
  fires, and `plf_adequacy` fails.
- G2, offers, against fusion. A synchronisation of q on a fused pair b, b'
  stands for two offers of p, and with the uniform step these offers take two
  ghost steps over the same Cp, one after the other, whereas q takes one
  acq;rel step. The first ghost step can release a channel c and the second
  can acquire it again under other holders, and `hstep` followed by `hacq`
  cannot move a held end. A configuration that separates the two:
  A = `select b; ()` holds c⁺ (hready asks pt(b) ≺ pt(c⁺)‾), C holds c⁻ and
  waits on an interface end e, and B = `(branch b', recv c⁺)` in a pair
  context, so that its next redex after the branch is `recv c⁺`. In p, A's
  offer releases c (nobody waits on c) and B's offer acquires it with c⁺ at
  B, so p is in P. In q, after the fused synchronisation A is a value that
  holds the live c⁺, which breaks `hk_busy`, and releasing c breaks
  `hk_redex` for B. Hence q has no successor Ξ', and `Pm_gfuse` fails.
  (Branch returns `Inj i (Chan o)`, so B needs the pair context. Close/close
  gives the same counterexample.)

**The suspicion about P-Connect.** P-Connect itself is not the obstruction. In
a synchronisation across the cut, each component offers, and their ghost steps
act on the disjoint sets C1 and C2, so they merge into one acq;rel step of the
composite over C1 ∪ C2 ∪ K. The obstruction is self-fusion (G2), which
P-Connect reaches through `Pm_gfuse_lvl` when a link renames cut ends, and the
τ link (G1).

**Build.** With `cghost C ev := cpost C ev` (Relation.v, −4 lines) the forced
remote build with `-k` gave EXIT=2, closed=0. Every file above Fusion builds,
including MPClosure (`cghost_rl` still holds). The first error is in
`compat/Fusion.v`, `hnext_foclose`: the offer renaming lemmas assume the empty
ghost step (`hghost_fuse_off`). That lemma would only need `hghost_fuse` in
place of `hghost_fuse_off`. The cases that would fail for good, because their
statements are false, are the fused offer pairs (G2, Fusion's self-close and
self-choice) and the link cases of `lf_fuel` in PAdequacy (G1). These were not
reached, since everything downstream of Fusion was not built. The change was
reverted and is in no commit.

**Line delta.** 0 committed. The experiment itself was −4 lines in Relation.v.

## Stage 2. arrive and matched as well-formedness

**Result.** Neither can be removed. The review's argument mixes up a premise
with an obligation, and the protocol conjunct is consumed in more places than
`hk_fit`.

**The direction of arrive.** `mrecv_ok` (arrive) is a premise of Q-Recv:
`∀ j Ψin Ξ' K, … → cnt cm (… ∧ mrecv_ok … ∧ hrecv …) → V → P`. The
successor's P-Held, in contrast, is a conclusion that the receiver has to
prove. Removing arrive therefore strengthens Q-Recv, because the receiver
has to reach P for arrivals it may now not pair, and "P already asks P-Held
of the successor" works against the removal.

**Counterexample (tickets).** Take q = s ‖ r with s = `recv c⁻; …`, where c⁻
is in the interface at `?1.End` with tickets m', and with
r = `send (recv a) …`, where a : `?(!1.End^{m}).End`. Both threads are typed
on their own, and typing does not relate m to m'. Choose m and m' with
m.1 + m'.1 > m.2. V at TSess fixes the tickets of the arrival
(`fm.2 = mt`), `ifc_matches` holds (the protocols are dual up to annotations,
the points dual), and `mwf` and `is_Some` hold. Then K = {c}, both ends are
live, `hforget` keeps them as `sres` entries, and `hk_tsum` of the successor
asks `tpair m m'`, which is false. Without arrive, Q-Recv of the typed q asks
for P at a held map that fails P-Held, so the fundamental theorem fails.
With arrive, the premise excludes this Ψin.

**hk_fit of the successor.** This part of the review is right: the fit of the
pending actions follows from what Q-Recv keeps. `ifc_matches` gives
`sdual S S'` (dual up to annotations), and the heads alone decide `lfit`. The
lemma `skind_fit_sdual` (compat/Fusion.v, next to `skind_fit`) proves
`skind σ S → skind σ' S' → sdual S S' → lfit σ σ'`.

**Where the ⊑-duality goes.** The ⊑-duality of `mpair` is consumed later, by
the fused message (Fusion.v, the `crT U U'` step before
`Vm_payload_crT_cm`), not by the successor's `hk_fit`. The sender's payload
is in V at its type U, and the receiver's Q-Recv is instantiated at U', which
needs `crT U U'`. `sdual` drops the credit and ticket annotations of the
payloads, so it does not give `crT`. A program that separates the two,
argued on paper and not formalised: the payload annotations of b and b' differ
only in the credit of the carried end d, r receives d at the larger credit,
spends it on forces before acting on d, and a thread waiting on d‾ forbids the
release of d's channel. So the conjunct can be weakened to `sdual` only if
`hdpairs` gets the annotations from elsewhere.

**matched.** It is an obligation of the sender, and P-Connect and fusion use
it to discharge the receiver's arrive for released sent ends (X19 in
p-xi-log.md, whose counterexample breaks `Pm_gfuse`). While arrive stays,
matched stays. Removing both falls to the tickets counterexample above.

**What could change.** arrive could be restated as the premise "the successor
satisfies hk_tsum on K", which is equivalent here and no simpler. Dropping
the ⊑ conjunct in favour of `ifc_matches` would need `crT` for fused
messages from another source.

**Build.** A forced remote build (ahumoa, `-B`) was still running when this
note was committed. The coordinator verifies it, and until then the lemma is
unchecked. Expect EXIT=0 and no "Axioms:" line, since the change only adds a
lemma that nothing uses. **Line delta.** +13 lines in
compat/Fusion.v (the lemma and its comment). The relation is unchanged.
