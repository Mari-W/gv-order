# Restricted ends without a protocol

2026-12-02, main at 89cee465, names checked against 46da2421 (opens,
matches, closed, opens_sent, matchesN). Author decision of the same day, the entries
of restricted ends drop the protocol. This note is the design. Analysis on
paper over theories/relation/Relation.v (hok, hnext, hready, mq_*),
relation/MPClosure.v (hok_rl, Pm_relabel), compat/HeldForms.v (mq_send_u,
hnext_msg, sent_restr, sent_duals), compat/ConnectCtx.v (hcut, hconn),
compat/ConnectTau.v (hok_comp), compat/ConnectCross.v (mpair_msg),
compat/Fusion.v (hok_cup, hok_q, the hk_dual sites), compat/PTermLF2.v
(hok_one), lockfree/PAdequacy.v (hok_facts), soup/LFLocal.v (compat,
akind), lang/Process.v (istep), types/Types.v (ssub, idle),
examples/LFFlagPair.v, examples/LFController.v, and the notes
p-xi-design.md, p-xi-log.md, lf-ranking-clause.md. No paper was read.

## 0. Verdict

Possible, and nothing proved today is lost. The entry of a restricted end
keeps the owner, the point, the credit and the tickets and one bit, its
liveness. Every read of a restricted protocol today is replaced as follows.

| read today | by |
|---|---|
| hk_dual, `ssub (dual S) S'` on the two ends | points dual, liveness equal (`hk_dual`), and `hk_fit`, the pending actions on the two ends fit |
| hk_kind on a restricted end (X9) | `hk_fit` and `hk_wait`, a thread acts on live ends only |
| the idle exemption in hdec, hready, hk_busy | the liveness bit |
| Q-Send, `hsend_out` gives the sent restricted end its stored type | the type is chosen at the send, dual up to ⊑ to the type the staying end takes, as the DF relation chooses Θe and Σe |
| Q-Link, the renamed end inherits c‾'s protocol (D3, D11) | the renamed end takes any protocol ⊒ the one the interface had (today's entry is one instance) |
| Q-Recv, received ends keep their protocol when they become restricted | the protocol is forgotten at the arrival, after `matches_N` has checked duality |
| P-Term, E's environment is the held ends | E's restricted protocols are forgotten, their liveness kept |
| P-Connect, the cut pairs under `hcut` | `hcut` stays an invariant of the two sides' interfaces, not a field of the composite's P-Held |
| adequacy, `redex_compat`, `partner_busy`, `redex_rank` | `hk_fit`, `hk_wait` with `hk_dual`, `hk_dual` |

Three pieces of information cannot go, and none of them is a session type.
Section 2 gives the counterexamples. The liveness bit (the controller of
examples/LFController.v). The points, credits and tickets
(lf-ranking-clause.md §2, accepted). The fit of the two pending actions on
a restricted channel (X9).

Generality. The current design rejects a lock-free program that the DF
relation and the new design accept. Section 3 gives it. Its restricted
channel follows no session type of the language because the shape of the
protocol depends on a value received from the environment.

Two ways to implement it in Rocq, section 6. The first changes the
relation and keeps the entry type `nat * mentry`, with the theorem
`Pm_reproto` certifying that P reads the protocol of a restricted end only
through `idle`. About 3.5k to 4k lines. The second also changes the entry
type to a sum, interface ends with a protocol and restricted ends with a
bit, and costs 5k to 6k lines more, all mechanical. The clause-level work
is the same in both, so the first is a prefix of the second.

## 1. The design

### 1.1 Entries

```
Ξ(o) = t:S_x^{a,m}      ech o ∉ C      an interface end, its protocol S
Ξ(o) = t:ℓ_x^{a,m}      ech o ∈ C      a restricted end, its liveness ℓ ∈ {live, idle}
```

`live` of an entry is `¬ idle S` for an interface end and ℓ for a
restricted one. Nothing else of a restricted entry exists. The interface
Σ = Ξ ∖ C is unchanged, and the DF instance reads Ξ through Σ alone as
today (`Pm_none_rel`).

Paper notation to decide. Either ℓ ∈ {•, Skip} with live(•), so that
`live` is uniform (S ≠ Skip), or a separate letter. The figure below uses
•.

### 1.2 P-Held

```
held_N(p, Ξ)  ⟺  pfree Σ                                                        (hk_ifc)
  ∧ ∀ o. ech o ∈ C ⇒ o, o‾ ∈ dom Ξ                                               (hk_restr)
  ∧ ∀ o. Ξ(o) = t:_ ⇒ t ∈ dom E                                                  (hk_thread)
  ∧ ∀ o. Ξ(o) = t:_^{a,m} ⇒ a ≤ m ≤ N                                            (hk_cap)
  ∧ ∀ o. ech o ∈ C ∧ Ξ(o) = t:ℓ_x^{a,m} ∧ Ξ(o‾) = s:ℓ'_y^{a',m'}
         ⇒ y = x‾ ∧ ℓ = ℓ' ∧ m + m' ≤ N                                          (hk_dual, hk_tsum)
  ∧ ∀ o. Ξ(o) = t:_ live ⇒ ∃ ℓ. E(t) →ℓ                                          (hk_busy)
  ∧ ∀ t ℓ o. E(t) →ℓ ∧ o ∈ ends ℓ ⇒ Ξ(o) = t:_                                   (hk_redex)
  ∧ ∀ t ℓ o. E(t) →ℓ ∧ o ∈ ends ℓ ∧ ℓ not a link ⇒ Ξ(o) live                     (hk_wait, new)
  ∧ ∀ t s ℓ ℓ' o. E(t) →ℓ ∧ E(s) →ℓ' ∧ o ∈ ends ℓ ∧ o‾ ∈ ends ℓ' ∧ ech o ∈ C ⇒ ℓ ⋈ ℓ'   (hk_fit, new)

ℓ ⋈ ℓ'  ⟺  one is a send and the other a receive, both are closes,
            one is a selection and the other a branch, or one is a link
```

hk_kind is gone. On a restricted end it is replaced by hk_fit and hk_wait.
On an interface end it is derivable, because an offered step on an
interface end exists (`p_act_session`, `subjs σ ## C`) and its Q-clause
names the protocol's head (`unfoldS S0 = SSeq (SSnd m U) S` in mq_send and
likewise in the others). P-Connect needs it at the cut and reads it off the
sides' Q-clauses, lemma `ifc_kind` of section 6.

P-Held reads no protocol anywhere. It reads `live`, which on an interface
end is `¬ idle S`.

The Rocq form, on the entry type of today (section 6.1):

```
Definition live (en : mentry) : Prop := ¬ idle en.1.1.

Definition lfit (σ σ' : slabel) : Prop :=
  match σ, σ' with
  | SSend o _, SRecv o' _ | SRecv o _, SSend o' _ | SClose o, SClose o'
  | SSel o _, SBra o' _ | SBra o _, SSel o' _ => o' = edual o
  | SLink _, _ | _, SLink _ => True
  | _, _ => False
  end.

hk_dual : ∀ o i i' en en', ech o ∈ q.1 → Ξ !! o = Some (i, en) → Ξ !! edual o = Some (i', en') →
          en'.1.2 = (en.1.2)‾ ∧ (live en ↔ live en')
hk_wait : ∀ s o en, waits q s o → ¬ link_at q s → Ξ !! o = Some (s, en) → live en
hk_fit  : ∀ s s' e e' f f' σ σ' o, q.2 !! s = Some e → tstep e (LSess σ) e' → o ∈ sends σ →
          q.2 !! s' = Some f → tstep f (LSess σ') f' → edual o ∈ sends σ' → ech o ∈ q.1 → lfit σ σ'
hk_busy : as today with live
```

Every field is stated through step labels, `waits`, the owners and the
restricted set, as the constraint demands. `hk_fit` reads the labels of two
threads, as `hk_redex` reads one.

### 1.3 The held ends after an event

```
Ξ ⟶_{t:β} Ξ            Ξ ⟶_{t:force} Ξ' ⟺ Ξ' ≤ Ξ −_t 1            Ξ ⊎ t:Θ ⟶_{t:spawn s} Ξ ⊎ s:Θ
m₁ + m₂ ≤ N  ⇒  Ξ ⟶_{t:new c} Ξ ⊎ t:{c⁺ : ℓ_π^{m₁,m₁}, c⁻ : ℓ_{π‾}^{m₂,m₂}}                (ℓ chosen)
sync of t on o with s on o‾, moved ends Θ:
    Ξ' ≤ (Ξ ∖ o, o‾, Θ) −_t 1 −_s 1,  Θ' ≤ Θ − 1 held by s,
    Ξ'' = Ξ' ⊎ s:Θ' ⊎ {o ↦ t:ℓ'_{x⁺}^{m,m}, o‾ ↦ s:ℓ'_{x‾⁺}^{m',m'}}                      (ℓ' chosen)
    a close removes both ends, a choice uses sel_pt x b and bra_pt x‾ b
link of o₁ (restricted) with o₂ by t, Ξ(o₁) = t:ℓ₁_x^{a₁,m₁}, Ξ(o₂) = t:S₂_{x‾}^{a₂,m₂} or t:ℓ₂_{x‾}^{a₂,m₂}:
    live o₁ = live o₂,  a₁ + m₂ > N,  a₂ + m₁ > N,
    Ξ' = (Ξ ∖ o₁, o₂)[o₁‾ renamed to o₂], and if o₂ is an interface end the renamed entry
    takes a protocol S' with S₂ ⊑ S' and live S' = ℓ₁‾                                  (S' chosen)
offered send of t on o : (!ξ(U).S)_x^{a,m} with the value v:
    Ξ_v, the ends of v, each restricted one t:ℓ_y^{a,m} takes a protocol S_e with live S_e = ℓ,
    Ξ_v' ≤ Ξ_v − 1, the payload is read at Ξ_v',
    each staying dual e‾ of a restricted sent end takes a protocol S'' with S'' ⊒ dual S_e,     (chosen)
    Ξ' ≤ Ξ_r −_t 1 with those protocols, o ↦ t:S_{x⁺}^{m,m}
offered receive on o, arrivals Θ₂:  as today; the arriving ends whose dual the receiver holds
    become restricted and their entries forget the protocol, keeping its liveness
offered link, close, selection, branch:  as today
```

What changed against p-xi-design.md §1.3. A sync reads no protocol and
chooses the liveness of the two ends after it. A creation chooses a
liveness instead of a protocol. A restricted link compares liveness, not
protocols. The renamed end of a mixed link takes a protocol above the
interface's, where today it takes c‾'s stored one (which is above the
interface's by `hlinkok`, `hk_dual` and `ssub_dual`, so today's choice is
one instance). The offered send chooses the types of the extruded ends and
of their staying duals, as the DF relation does with Θe and Σe, and the
two are dual up to ⊑ with annotations. The offered receive forgets.

The liveness choices are not free in effect. A thread that later acts on
an end it marked idle fails `hk_wait`. A thread that marks an end live and
never acts on it pays for it at every action (`hdec`) and must keep a step
(`hk_busy`). Both ends of a channel carry the same bit (`hk_dual`), and a
sync equalises them again.

### 1.4 P-Ready, Q-Tau, Q-Send, Q-Recv, Q-Link

P-Ready reads `live` and the points, unchanged. Q-Tau is `∃ W' Ξ'` with
the update above. Q-Send in the paper's form (mq_send_u) splits Ξ ∖ o into
the moved ends Ψv and the rest Ξr as today, and gains the two choices,
the types of the restricted moved ends and of their staying duals, with
the ⊑-duality between them. Q-Recv is unchanged in the paper, and
`matches_N` is where the arriving protocols are checked against the
receiver's interface, as today. Q-Link of two interface ends is unchanged
(S ⊑ S'‾, the two `lgt`).

Why the ⊑-duality at the send is needed and is not stored protocol
information. It is the pair invariant of a cut channel (`hcut`, `mpair`)
re-established when a message of p1 hands a restricted end of p1 to p2.
ConnectCross (`mpair_msg`) takes it today from `hk_dual`, so it must come
from the send itself. It compares two protocols that both exist after the
step, one in the payload and one in the interface. The DF relation already
compares them up to annotations (`opens`'s `sdual`, the Rocq name of the
paper's opened since 46da2421).

### 1.5 The judgment, P-Term, P-Connect, adequacy

The judgment keeps its statement (`lf_semx`, `lf_sems`). The restricted
entries are chosen with q and Ξ as today.

P-Term (`sem_pm_term_lf`, `pm_term_lf`). E's environment gives both ends
of every restricted channel with dual protocols (`pth`, the pairs of ΘB).
P takes their liveness and forgets the rest. `hok_one` gains `hk_wait`
from E's step obligation (the protocol of the end has a kind, so it is not
Skip), `hk_dual`'s liveness from the pairs (`idle_ssub`, `idle_dual_self`),
and `hk_fit` trivially (one thread has one redex, and a link label fits
everything). Every `hnext` case chooses E's own next protocol or its
liveness. The `Pm_cup` lifting is untouched.

P-Connect (`sem_pm_connect`, `lf_p_connect`). The composite's held ends
stay Ξ1 ∪ Ξ2 in the first implementation (section 6.1) and become
`forget K (Ξ1 ∪ Ξ2)` in the second. `hcut` (the sides' cut entries make a
`mpair`) stays as the invariant of the induction, because ConnectCross
needs it to feed p1's payload to p2's Q-Recv. `hok_comp` gains `hk_fit`
on a cut channel from the two sides' kinds at their interface ends
(`ifc_kind` from their Q-clauses) and `hcut`'s ⊑-duality (`skind_fit`,
the label form of `ssub_compat`), and `hk_wait` from the sides. A sync
across the cut chooses the liveness of the sides' next protocols, equal
by `hcut` and `idle_ssub`. A mixed link of p1's restricted c with its cut
end e chooses S' := p1's choice, and a link of two cut ends chooses S' :=
S_{c‾} of p2, with S_e ⊑ dual S_c ⊑ S_{c‾} as today. The composite's
offered send of a cut end takes Θe from the side holding it and Σe from
the other side, dual by `hcut`.

Adequacy (`plf_adequacy`, statement kept). In `hok_facts`,
`redex_compat` comes from `hk_fit` through `lfit_compat` (the two labels
of `aend_step` fit, so the two actions are `compat`), `partner_busy` from
`hk_wait` and `hk_dual`'s liveness, and `redex_rank` from `hk_dual`'s
points. `redex_kind`, `dual_busy`, `skind_akind`, `akind_busy`,
`ssub_compat` go. The measure lemmas (`Hfuel`, `Hstab`) read credits,
tickets and points only and change with the shape of `hnext`'s sync and
link cases.

### 1.6 Reading of today's fields

| today | new | reason |
|---|---|---|
| hk_dual `ssub (dual S) S'` | points dual, `live ↔ live` | protocols gone, the liveness pair invariant is what hdec and hready need |
| hk_kind | gone | on restricted ends replaced by hk_fit and hk_wait, on interface ends derivable from the Q-clauses |
| hk_busy `¬ idle S` | `live` | same content |
| hlinkok `ssub S1 (dual S2)` for a τ link | `live ↔ live` and, for an interface o2, S2 ⊑ S' on the renamed entry | the ⊑ fact that survives today's chain |
| hnext sync `unfoldS S0 = SSeq (SSnd ξ U) S` | gone | the fit of the two redexes is hk_fit |
| hsend_out's `en.1` | the point of the entry, a chosen protocol of its liveness | the type exists from the extrusion on |
| opens_sent (Θe = stored) | the ⊑-duality of Θe and Σe as a conjunct of Q-Send | the pair invariant at the moment it is created |
| D3, D11 (mixed link adopts c‾'s protocol) | any S' ⊒ S_o | today's is an instance |

## 2. What cannot go, with counterexamples

### 2.1 The liveness bit

Without it every restricted end is live and pays at every action of its
holder. The controller of examples/LFController.v (`ctl_lock_free`,
typed at N = 6) creates c with `new_2` in `main`, hands c and c' to the
client and server loops, and neither loop acts on them. Both loops act on
a and b unboundedly. The entries of c and c' have credit 0 and tickets 3
(`TSess SSkip (pvar 3) (Some 0) (Some 3)`). With c live, `hdec` asks a
strict decrease of credit 0 at the first action of the client, which is
impossible, so P-Term fails for a typed lock-free program. E has the
exemption in `fspare` (relation/Counters.v, `¬ idle_at Π o`), so P needs
it. The same was found for interface ends in X11, where the credit of a
Skip end is read by V and cannot go either.

Deletion instead of a bit was considered. Remove both ends of a restricted
channel from Ξ when they turn idle. Then `hk_restr` becomes "both or
neither", X2 (sent ends are held by the sender) must admit unheld
restricted ends, and an extrusion of an unheld end chooses a point and
tickets for both ends at once. The bit keeps `hk_restr`, X2 and the
extrusion as they are. Deletion is the only alternative without a bit, and
it is not cheaper.

### 2.2 Points, credits, tickets, owner

lf-ranking-clause.md §2 (the delayed server, the budget before the wait,
the helpful thread is the owner of the dual end, frozen views across a
cut). Accepted by the author. Nothing here changes it.

### 2.3 The fit of the two pending actions

X9. q = ({c}, 0 ↦ recv c⁺, 1 ↦ recv c⁻, 2 ↦ Ω) at N = 2 with both ends
live at (1, 1). `hok` without `hk_fit` holds, `hready` is vacuous, the run
forcing Ω forever is weakly fair and threads 0 and 1 never fire. `hk_fit`
rejects it, two receives do not fit. The second variant, 1 ↦ ∗ holding
c⁻, is rejected by `hk_wait` (c⁺ is live), `hk_dual` (so is c⁻) and
`hk_busy` (its holder has no step). So the weakest replacement for the
stored dual protocols is exactly the condition the author named, a
compatibility of pending actions, and it is enough for `HLP` of the
adequacy proof (section 1.5).

Is `hk_fit` weaker than today? Yes. Today a send on o at protocol
`!U.S` meets any receive on o‾, but the stored protocols also force every
*future* action to follow S. `hk_fit` asks only that the two actions
pending now fit. Section 3 is a program that passes `hk_fit` at every
state and has no S.

## 3. Generality, the program the current design rejects

Bool is ∗ + ∗. The interface is d : (?Bool.End)_u, an end on which the
environment sends a boolean. The channel c is created by A and is
restricted throughout.

```
A  =  let (c, c‾) = new in
      spawn (λu. let () = u in B c‾);
      let b = recv d in close d;
      send c b;
      case b of inl _ ⇒ send c (); close c
              | inr _ ⇒ close c

B c‾ = let b = recv c‾ in
       case b of inl _ ⇒ let _ = recv c‾ in close c‾
               | inr _ ⇒ close c‾
```

Lock free. After the environment delivers b, A and B sync on c once, then
once more and close (b = inl) or close at once (b = inr). Every pending
action fires. The DF relation accepts it. The only stable states have A
offering on d (or closing d) while B waits on c‾, `ready_p` asks a link or
an offered end below the other held interface ends, and d is the only
interface end. Internal syncs are Q-Tau with the interface unchanged. The
new P_Ξ accepts it. Take N = 2, c ↦ (A, •, π, 2, 2), c‾ ↦ (B, •, π‾, 0, 0),
d at its interface entry, a ranked R with u ≺ π‾. The receive and the
close on d lower c to 1 and 0, every later action of A is on c, B acts on
c‾ only, `hk_fit` holds in every reachable state (send meets receive,
close meets close, and B's `case` is a β redex), `hk_wait` and `hk_busy`
hold, and the last sync removes both ends.

The current P_Ξ rejects it. `hnext` at `new c` fixes one protocol S for c,
before the receive on d. Q-Recv on d quantifies over both values of b
with the held ends fixed by `hrecv`, so both continuations are reached
with the same entry for c. After the sync `send c b` the entry of c is
the continuation S₁ of S (`unfoldS S = SSeq (SSnd ξ U) S₁`). In the
continuation with inl, A's redex is `send c ()`, and `hk_kind` asks
`unfoldS S₁ = SSeq (SSnd _ _) _`. In the continuation with inr, A's redex
is `close c`, and `hk_kind` asks `unfoldS S₁ = SEnd`. No S₁ satisfies
both, and `ssub` keeps heads (`sub_step`), so no choice of S at the
creation and no later entry helps. The typed program would select
(`sel c b` then branch), and this one does not. It is in neither E nor
the current P_Ξ.

The same family covers every protocol whose shape depends on a value, for
instance "receive n, then n unit messages, then close" over a channel
created before n arrives. The boolean version is the smallest.

So the precise statement. The current design rejects a program that is
lock free, outside E, accepted by the DF relation and accepted by the
protocol-free design. The loss comes from fixing a protocol at the
creation of a restricted channel and from `hk_kind` on restricted ends.
Neither exists in the new design.

## 4. Nothing is lost

Every theorem keeps its statement. `lf_p_term_gen`, `lf_p_term`,
`lf_p_connect`, `lf_fundamental`, `lf_soundness`, `lf_sems_adequacy`,
`lf_connect_adequacy`, `plf_adequacy`, every `*_lock_free`, and every DF
theorem (mode None reads none of this). The semantic examples go through.
`LFSemSpin`, `LFClientServerSplit` through `lf_p_term_gen` (E keeps its
protocols, P forgets them). `LFFlagPair` closed, with the stored entries
reduced to their liveness. The controller and Milner's scheduler through
P-Term. The counterexample table of p-xi-design.md §6 is unchanged in
outcome, two rows change in mechanism. D3 and D11 become "the renamed end
takes any S' ⊒ S_o, today's S_{c‾} is one". rx-relink `refresh` is
unchanged, it reads tickets only.

`Pm_cup`, `Pm_relabel`, `Pm_mono`, `Pm_down`, `Pm_gfuse` keep their
statements. A new closure lemma, `Pm_reproto`, states the design property
itself (section 6.1).

## 5. Paper form

fig:proc-obl keeps P and Q-* as they are, with these shaded changes.

```
Ξ(o) = t:S_x^{a,m}  for ech o ∉ C        Ξ(o) = t:ℓ_x^{a,m},  ℓ ∈ {•, Skip}  for ech o ∈ C
live S ⟺ S ≠ Skip   (so live • and ¬ live Skip)

held_N(p, Ξ)  as in section 1.2, with  ℓ ⋈ ℓ'  defined there

Q-Send   Ξ(o) = t:(!ξ(U).S)_x^{a,m}    Ξ ∖ o = Ξ_v ⊎ Ξ_r, Ξ_v the ends of v held by t
         \lf{Θ_e types the restricted ends of Ξ_v at their points and liveness,
             Σ_e types their staying duals, Σ_e(e‾) ⊒ dual Θ_e(e)}
         \lf{Ξ_v' ≤ Ξ_v[Θ_e] − 1}   v ∈ V⟦Ξ_v' ⊢ U^{ξ↦x}⟧
         \lf{Ξ_r' ≤ Ξ_r[Σ_e] −_t 1}  p' at Ξ_r'[o ↦ t:S_{x⁺}^{m,m}]

Q-Link   (two interface ends) unchanged

Q-Recv   unchanged; closed(Σ', Θ₂) become restricted and \lf{their entries forget the protocol}

Ξ ⟶_ev Ξ'   as in section 1.3
```

fig:proc-conds. `held_N` as in 1.2, `kind` is gone, `fit` (⋈) is new, and
the sentence of the caption "An end is live when its protocol is not
Skip" becomes "An interface end is live when its protocol is not Skip, a
restricted end carries only its liveness".

def:lf-rel. The bullet on entries becomes two, one per kind of end. The
bullet "Ξ holds the ends of the restricted channels too, so in Q-Send Ξ_v
holds the ends of Θ_e and Ξ_r those of Σ_e" becomes "Ξ holds the ends of
the restricted channels at their liveness, so Q-Send types the extruded
ends and their staying duals at the send, as the deadlock-free instance
does". The adequacy item's measure sentence is unchanged.

The DF reading erases the shading, the holders and the liveness, and is
today's P.

## 6. Implementation

Two steps. The first changes what the relation reads and proves that it
reads nothing else. The second changes the data type. Both start from
main at 89cee465 on a new branch `no-internal-proto`.

### 6.1 Step one, the relation reads no restricted protocol

The entry type stays `hentry := nat * mentry`. P reads the `sty` of a
restricted entry only through `idle`. The theorem `Pm_reproto` certifies
it.

```
Definition hreq (C : gset chan) (Ξ Ξ' : held) : Prop :=
  dom Ξ' = dom Ξ ∧
  ∀ o he he', Ξ !! o = Some he → Ξ' !! o = Some he' →
    he.1 = he'.1 ∧ he.2.1.2 = he'.2.1.2 ∧ he.2.2 = he'.2.2 ∧
    (ech o ∈ C → (idle he.2.1.1 ↔ idle he'.2.1.1)) ∧ (ech o ∉ C → he.2.1.1 = he'.2.1.1).

Theorem Pm_reproto κ cm n W Ξ Ξ' T q : hreq q.1 Ξ Ξ' → Pm κ cm n W Ξ T q → Pm κ cm n W Ξ' T q.
```

Proof by the Pm induction of `Pm_relabel` (MPClosure.v, sections
relabel_facts, relabel_clauses, relabel, 620 lines), with
`hnext_reproto : hnext N C ev Ξ1 Ξ1' → hreq C Ξ1 Ξ2 → ∃ Ξ2', hnext N C ev Ξ2 Ξ2' ∧ hreq C' Ξ1' Ξ2'`
as the step lemma. `hreq` is a map-wise relation, so `hlow`, `hmove`,
`hown`, `kmapr`, insert and delete commute with it.

Stage 1, relation/. Relation.v: `live`, `lfit`, `hok` with the fields of
1.2 (hk_kind deleted, hk_dual, hk_wait, hk_fit), `hnext N C ev Ξ Ξ'`
(the restricted set as a parameter, the τ-link case with `∃ S'`, the
offered-send case with `hvis D Ξ1 Ξ2` for the staying duals, the sync and
creation cases with `∃ S1 S2, idle S1 ↔ idle S2` and no `unfoldS`),
`hlinkok_tau` (liveness) beside `hlinkok` (⊑, offered link),
`hsend_out C i w Ξ Ψout` (point from Ξ, protocol chosen with the entry's
liveness and equal to the stored one off C), `hdec`, `hlow`, `hmove`,
`hlmax`, `hpay`, `hready` with `live` in place of `¬ idle en.1.1`,
`mq_send` with the conjunct
`∀ e S y S' y', Θe !! e = Some (S, y) → (Σe ∪ Θe) !! edual e = Some (S', y') → ssub (dual S) S'`
inside `cnt`, `hreq`, `hnext_reproto`. MPClosure.v: `hok_rl` (two fields
more, one less), `Pm_relabel` through the new `hnext`, `Pm_reproto` as a
new section. HeldForms.v: `hnext_msg`, `hnext_choice`, `hnext_close_msg`
restated (the offered update of a restricted end sets its liveness, the
sync equals the composition with equal choices), `mq_send_u` with the two
chosen environments, `mq_send_uniform`, `send_ifc` (the equation pins Σe
into Ξ' on the staying duals, a constraint and no longer a consequence),
`opens_sent` becomes `opens_chosen` (Θe and Σe satisfy
`opens` from the ⊑-duality, `ssub_dual_sdual`), `mq_recv_u` and
`mq_recv_uniform` unchanged. Checkpoint 1, DF build green through
relation/, `Prel_*` with their statements, `Pm_reproto` closed. About 250
lines changed in Relation.v, 80 in MPClosure.v, 450 in HeldForms.v, 450
new for `Pm_reproto` and `hnext_reproto`. 1.2k.

Stage 2, compat/. Fusion.v: `hok_cup`, `hok_q` (hk_fit from p's two
Q-clauses on the fused pair and the fused pair's `mpair`, hk_wait and the
liveness half of hk_dual from the pair), the ten `hk_dual`/`hk_kind` sites
(1301 takes `opens`'s `sdual` from the new Q-Send conjunct instead of
`hk_dual`), `off_recv` unchanged in statement, every `hnext` destructuring
on the sync and link cases (the `unfoldS` conjuncts go, the liveness
choices are p's next protocols). ConnectTau.v: `hok_comp` with
`ifc_kind` (from `MPsteps` at a positive level) and `skind_fit`,
`hready_comp` unchanged. ConnectSteps.v, ConnectMsgM.v, ConnectCross.v
(the composite's sync chooses the sides' next protocols, `mpair_msg` from
the Q-Send conjunct). ConnectLink.v (the mixed link's S' is p1's, the
two-cut-ends link's S' is p2's S_{c‾}). ConnectExt.v, ConnectExtMsg.v
(the composite's offered send takes Θe and Σe from the side or from
`hcut`). ConnectP.v, PTerm.v unchanged in statement. PTermLF2.v
`hok_one` as in 1.5, PTermLF3.v to PTermLF5.v supply E's next protocols at
every `hnext` case. Checkpoint 2, `sem_pm_connect`, `sem_p_connect`,
`sem_pm_term_lf`, `pm_term_lf` green with their statements. About 500
lines in Fusion.v, 600 across Connect*.v, 200 in PTermLF*.v. 1.3k.

Stage 3, lockfree/, soup/, examples/. PAdequacy.v: `hok_facts` as in 1.5
(`lfit_compat` new, five lemmas deleted), `closed_next` and the measure
lemmas through the new `hnext`. LFCompose.v: statements kept, the
`hnext` uses in `comp_hcut` adjusted. LFFlagPair.v: `hok_b` decides
`lfit` and `live ↔ live` instead of `skind` and `ssub`, `hok_sound`. New
examples/LFValueDep.v, the program of section 3. Its acceptance by the
new P_Ξ over the two values of b by the state enumeration of LFFlagPair
(`vm_compute`, under 40 reachable states, the receive on d as the one
Q-Recv with Ψin = ∅ and V at Bool), and its rejection by the current P_Ξ
as a helper lemma in the style of `Pm_recv_stuck` (X10), kept out of the
build as compat/PTermLFCex.v is. Checkpoint 3, every `*_lock_free`,
`lf_soundness`, `lf_sems_adequacy`, `lf_connect_adequacy`,
`lf_fundamental`, `lf_p_connect`, `lf_p_term` green, CheckAll closed, EM
and FC on the adequacy-derived theorems and `lf_p_term` only, no
Admitted, Axiom or Parameter. About 200 lines in PAdequacy.v, 30 in
LFCompose.v, 150 in LFFlagPair.v, 500 new for the example. 0.9k.

Stage 4, paper, map, explorer, log. figures/proc-obl.tex and
proc-conds.tex as in section 5, 4-relation.tex def:lf-rel (formal parts
only), notation.tex (`\live` kept, a macro for •, `\kind` gone, `\fit`
new), map blocks p-rel, p-obls, p-held, p-next, sj-all, th-adeq, the
explorer by gen/, check.sh, p-xi-log.md entry (X12, restricted entries
drop the protocol, with the section 3 program as the generality example
and the controller as the counterexample to dropping the bit). About 300
lines of TeX and JSON.

Total for step one, 3.5k to 4k lines. Risk is in Fusion.v and
ConnectCross.v, where the pair invariant is threaded, and it is the same
move at every site, take the ⊑-duality from the Q-Send conjunct instead
of from `hk_dual`. Stop rule as in p-xi-design.md §5, a proof needing an
idea beyond "choose E's or the side's next protocol" is a report.

Recorded deviation after step one. The Rocq entry of a restricted end
carries an `sty` that P reads only through `idle` (`Pm_reproto`). The
paper shows ℓ. The map records it on p-held.

### 6.2 Step two, the entry type

Optional, the author's call after checkpoint 3. It removes the deviation.

```
Inductive hty := HSess (S : sty) | HLive (ℓ : bool).
Definition hentry := (nat * ((hty * point) * (fuel * fuel)))%type.
Definition live_h (h : hty) : Prop := match h with HSess S => ¬ idle S | HLive ℓ => ℓ = true end.
hk_shape : ∀ o he, Ξ !! o = Some he → (ech o ∈ q.1 ↔ ∃ ℓ, he.2.1.1 = HLive ℓ)      (new field)
Definition forget (C : gset chan) : held → held      (* HSess S ↦ HLive (¬ idle S) on C *)
```

`hview` becomes partial (`omap` on `HSess`), so `hifc`, `lookup_hview`
and their users change. The composite of P-Connect is
`forget K (Ξ1 ∪ Ξ2)` with K the cut channels, every lookup lemma of
Connect*.v gets a `forget` layer, and `hnext` of the composite is derived
through `forget` commuting with `hlow`, `hmove`, `hown`, `kmapr`, insert
and delete (a lemma library of about 300 lines). P-Term proves P at
`forget C (tag i Θ)`. Fusion's renaming `gren` composes with `forget`.
Q-Recv's `hrecv` applies `forget` to the arrivals of `closed` and to
their held duals. LFFlagPair's states change shape. The clauses of step
one are unchanged in content, `Pm_reproto` becomes trivial and can be
dropped, and `hk_shape` is one more field of `hok` established by
`forget` everywhere. Estimate 5k to 6k lines, mechanical, the bulk in
Connect*.v (about 2k) and Fusion.v (about 2k). Checkpoint 5, the same
list as checkpoint 3.

### 6.3 Why not step two directly

The composite `Ξ1 ∪ Ξ2` and E's environment `tag i Θ` are the two places
where entries of restricted ends arrive with a protocol. Step one keeps
both proofs as they are and forgets nothing, because the relation does
not read what is there. Step two forgets at both places, which is the
whole of its cost. The design content, what the relation demands, is
identical, and `Pm_reproto` is its certificate in step one. Doing step
one first also gives the generality example and the paper form at
checkpoint 3, so the author can judge the deviation with the result in
hand.

## 7. Constraints

No syntactic clause. `hk_fit` and `hk_wait` are stated through `tstep`
labels and `waits`, as `hk_redex` and `hk_kind` are today. No clause reads
the free ends of a thread. No semantic premise in a typing rule, P-Term
reads `lf_thread` as today. Generality, section 3, strictly more than
today, and nothing accepted today is rejected (section 4). EM and FC as
today, `lf_p_term` through `wfit` and the adequacy theorems. No Admitted,
Axiom or Parameter at the end.

## 8. C12, restricted entries without protocol and without liveness (adopted 2026-12-02)

The author rejected any protocol-derived data on a restricted end,
including the liveness bit of §1.1 and §2.1. Plain release fails (log
C12, the program A/B). The adopted design is release with re-acquisition
at the boundary. It replaces §1.1 to §1.3 where they differ. Step one's
bit (`idle` on a restricted entry, `Pm_reproto`) is gone.

### 8.1 Entries

```
Ξ(o) = t:S_x^{a,m}    ech o ∉ C     an interface end
Ξ(o) = t:x^{a,m}      ech o ∈ C     a restricted end, no protocol
```

A restricted channel is held with both ends or released with both. A
released end is absent from Ξ. Every held restricted end is live, so
every action of its holder lowers its credit and its holder must have a
step. An interface end is live when its protocol is not Skip, as before.

Rocq. The entry type stays `nat * mentry`. A restricted entry carries the
constant `sres := SEnd` in the protocol field (`hk_shape`), never idle,
so `hdec`, `hlow`, `hmove`, `hlmax`, `hpay`, `hready`, `hk_busy` need no
change and treat every restricted end as live. This is the step-two
encoding with a sentinel instead of a sum type; no protocol information
is stored. Recorded deviation on map block p-held.

### 8.2 P-Held

```
hk_restr : ech o ∈ C → o ∈ dom Ξ → o‾ ∈ dom Ξ
hk_shape : ech o ∈ C → Ξ(o) = t:S_x^{a,m} → S = sres
hk_dual  : ech o ∈ C, both held → points dual
hk_redex : waits q s o → (o ∈ dom Ξ ∨ ¬ link_at q s) → holds Ξ s o
hk_fit, hk_cap, hk_tsum, hk_busy, hk_ifc, hk_thread as before
```

hk_wait is gone: a non-link redex needs its end held (hk_redex), the
partner end is held (hk_restr) and live, hence busy (hk_busy). On an
interface end the kind is derivable (`ifc_kind`).

### 8.3 The held ends after an event

```
new c:      m1 + m2 ≤ N, both ends at t:π^{m1,m1}, t:π‾^{m2,m2}, or both released
sync send:  as before with the payload ends that are held moving to s,
            released payload ends carried unchecked, o and o‾ at x⁺ and x'⁺,
            then the ghost may release channels (hrel)
sync sel:   likewise, then hrel
sync close: as before
τ link of the restricted o1 with o2 (hlink):
  both held: both by t at dual points, the two lgt, the renamed entry of o1‾ at o2,
             with a protocol S' ⊒ S2 if o2 is an interface end
  o1 released, o2 restricted: the channel of o2 is released
  o1 released, o2 an interface end: o2 is idle and keeps its entry under a chosen holder
  o1 held, o2 released: the channel of o1 is released
offered send of w (hopen): the held ends that stay of the restricted channels of w
  take a protocol (Σe), a released channel whose end stays is acquired again with
  that end idle at a chosen holder, point, credit ≤ tickets ≤ N; the Q-Send conjunct
  asks the ⊑-duality of Θe and Σe and the tickets sum of each sent restricted end
  with its dual within N
offered receive (hrecv K): the channels K = closed(...) become restricted by hforget,
  an idle end leaves Ξ (both ends are idle together by matches), any other entry
  forgets its protocol
```

### 8.4 Checks

- A/B (log C12). c, c‾ are released at creation, the third send carries
  them unchecked, B receives nothing held. Accepted.
- LFController. The credit-0 ends c, c' are released at creation, the
  spawns hand only held ends. Accepted through P-Term, which releases
  exactly the restricted channels at Skip in E.
- FlagPair, LFValueDep. Every restricted channel is live until its close.
- Adequacy. A waiting thread on a restricted o holds o (hk_redex), o‾ is
  held (hk_restr) and live, its holder busy (hk_busy), the labels fit
  (hk_fit), the rank is the point of o, the measure the credit of o‾,
  lowered at every other action of its holder. A link touching a released
  end releases the affected channel, so the forwarding chain argument of
  the held-held link (lgt) is the only one left. The infinite forwarder
  `rec f o2 = let (c, c') = new in spawn (f c'); link(c, o2)` with c
  released is rejected: the link releases o2's channel and the partner
  waiting on o2‾ fails hk_redex.
- Composites. A channel becoming restricted by composition (P-Connect's
  cut, Fusion's D, P-Term's E) is forgotten the same way: the composite's
  held ends are `hforget K (Ξ1 ∪ Ξ2)`, the fused `hforget D (gren h Ξ)`,
  P-Term's `hforget C (tag i Θ)`.
- Re-acquisition only at Q-Send, with the end idle. A released end that
  became visible at a live protocol would have to be acted on by its
  holder, whom P does not know without reading the term.
