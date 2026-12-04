# Design check, removing the syntactic ownership conditions (quirk A1)

2026-12-04, main at e7a3bc91, branch fable-ownership. Write-up only, no
change to the Rocq, the map or the paper. I read lang/Semantics.v
(`sentc`, the labels), lang/Process.v (`istep`, `pspec`, `erase`),
lang/Safety.v (`terminated`, `safe`, `deadlock_free`), relation/Relation.v
(`Varr`, `MVbody` at a box, `q_tau`, `q_send`, `q_recv`, `send_split`,
`recv_ok`, `recv_back`, `recv_env`, `Pclauses`, `hok`, `hnext`, `hopen`,
`hacq`, `hghost`, `hsend_out`, `hready`, `waits`), relation/Readiness.v
(`offered_p`, `ready_t`, `ready_p`), relation/Adequacy.v, relation/MClosure.v
(`Vm_exact`), compat/Connect.v (`conn`, `cut_dual`, `pconn`),
compat/ConnectP.v, compat/ConnectCross.v and compat/ConnectExt.v (headers),
compat/PTerm.v (`sth`, `rin`, `rout`, the Q-Send case at line 1059),
static/Exact.v (header), and every use of `Vrel_exact`, `Vm_exact`,
`GrelM_fends` and `sentc` in theories/. Every argument below is on paper.
Section 10 lists what was checked and what was not.

## 1. Verdict

A1 is removable. The relation can read no syntax of any value, and the
soundness theorems and P-Connect survive. The price is that scope moves
from the operational semantics into the relation. The configuration loses
its set C of restricted channels, and the process relation gains a set I
of channel names, a ghost that the relation updates at every step and that
carries no protocol data. Extrusion becomes the sender's existential choice
in Q-Send, checked by V on the payload. This is the lift the quirk note
names and it holds up under the constraints. One thing cannot go. Some
record of which channels are internal has to live somewhere, in the
semantics as today or in the relation as a ghost, because without it Q-Recv
cannot exclude an arriving end that aliases an internal one, and P-Term
fails on a well-typed program (section 6). So the honest statement is that
the syntactic conditions go completely, and scope stays as a set of names.

The three earlier attempts fail for three distinct reasons, reconstructed
in section 3. The second and the third have the same repair, and that
repair is the design of section 4. The first has no repair.

## 2. Where A1 sits today

- `Varr` (Relation.v:269) asks `dom Θ = fends e` of a closure, and
  `MVbody` at a box asks `fends e = ∅` (Relation.v:1014). `Vm_exact`
  (MClosure.v:31) lifts this to every value.
- `q_send` (Relation.v:389) fixes the moved restricted ends as
  `o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ p.1`, and `hsend_out`
  (Relation.v:1369) asks `dom Ψout = fends w`. `hnext` at a send moves
  `fends w`, and `hopen` (Relation.v:1240) reads `fchans w` and `fends w`
  to decide which restricted channels an offered send opens.
- The cause is `p_act_session` (Process.v:200). The successor is
  `(C ∖ sentc σ, …)` with `sentc (SSend _ v) = fchans v`. The relation
  must agree with what the step relation extrudes, so it reads the same
  set.
- P-Term uses exactness exactly once for this agreement (PTerm.v:1059,
  `HM : dom ΘM = fends w`, to show that the relational split of the single
  thread's environment matches `C ∖ fchans w`). The other uses
  (compat/Rename.v:443, relation/MRename.v:451, compat/Fusion.v, the
  `crel` lemmas of compat/Occ.v) use exactness to know which occurrences of
  a value a link's renaming `emap (csub o1 o2)` touches.

The remaining scope premises of the step relation are `ech o ∈ C` in
`p_act_close` and `p_act_link`, `subjs σ ## C` in `p_act_session`, the
freshness `c ∉ C` in `p_act_new`, and `C = ∅` in `terminated`
(Safety.v). `p_act_msg` and `p_act_choice` already synchronize on a free
channel. That is the asymmetry of the open reminder on Process.v.

## 3. Why the three earlier attempts fail here

### 3.1 Semantic extrusion in the step relation

The step relation would extrude the channels the payload "really owns or
will use". Ownership in this development is not a property of the value.
It is the split `ΘM ∪ Θr` that `o_send` chooses, and V checks the body of
a closure at `ΘM ∪ Θ'` for every argument environment Θ'. Two consequences
make the set undefinable at the send.

- A diverging closure `λ_. loop ()` is in V at every Θ, because every
  level of E is satisfied by a body that only takes steps. It owns whatever
  the sender gives it and uses nothing. A closure `λx. case x of inl _ ⇒ ()
  | inr _ ⇒ close c` uses c for some arguments and not for others. "Will
  use" is a property of the future of the closure under every argument and
  every context, not of the configuration, and the relation at `ΘM = {c}`
  rejects the second closure anyway (the `inl` branch stops at `{c}`).
- Even granting a definable set, P-Term breaks. The fundamental theorem
  has `V W ΘM w` for the split that E chose, and it needs
  `chans_of ΘM ∩ C = sentc_sem w ∩ C`. The two sides differ on the
  diverging closure (the relation may give it c, the semantics finds no
  use) and on dead code. A step relation with a semantic side condition is
  also no longer an inductive relation on configurations, so `pspec_lift`,
  `istep_pspec` and the determinism of `erase` go with it.

No repair. The information the extrusion needs is relative to the type and
the relation, and the step relation has neither.

### 3.2 An oracle in the step relation

The step relation extrudes a set D chosen at the send, carried on the label
or on a pick. P is quantified over every step (`Psteps`), and adequacy is
quantified over every run (`deadlock_free`). Those two quantifiers pull
apart.

- If P must hold for every D, then P-Term fails. For a D that omits an
  end the closure uses, `V W (Σv ∪ Θe) w` is false. For a D that adds an
  end the closure never consumes, V of a stopping body fails at the stop
  clause (`Vrel_unit_iff` asks `Θ = ∅`). So the single thread is in E and
  not in P.
- If P may pick D existentially per step, adequacy fails, because the
  runs with a wrong D are runs. After a wrong extrusion of c with both ends
  still inside, `close c ∥ close c̄` has no τ step (`p_act_close` asks
  `ech o ∈ C`) and is not terminated, and `terminated` asks `C = ∅`.
  Deadlock freedom quantifies over this run.

Repair. Take the choice out of the step relation and put it into the
relation, where it is existential, and remove C from the step relation so
that nothing in the semantics can disagree with the choice. That is
section 4.

### 3.3 Lazy extrusion

The send extrudes nothing. The channel leaves C when the other side acts
on it. Two things break.

- P-Connect. A τ step of the composite across the cut is `p_act_msg`,
  and the proof decomposes it into an offer of each side (ConnectCross.v,
  "A component sends on a cut end o, the other receives on ō"). After the
  payload carried c into p2, the holder of c̄ in p1 wants to act. In the
  composite that is a `p_act_msg` with a thread of p2. In p1 alone it is
  not a step at all, because `p_act_session` asks `subjs σ ## C1` and
  c ∈ C1. The composite's step has no decomposition, and the case analysis
  of `pc_clauses` has no case for it. A new rule "offer on a restricted end
  whose dual is absent from the soup" restores the decomposition and reads
  `fends` of every thread, which is the syntax the design wants gone.
- The agreement between Σ and C. Q-Send has to type the payload at the
  send, so the relation must decide at the send that c̄ joins Σ (`Σe` in
  `send_split`). If the step relation keeps c in C until the pull, then
  between the two events `p.1 ## chans_of Σ` is false and `q_tau` is
  vacuous. The relation then says nothing about the τ steps in between. If
  instead the relation also waits for the pull, Q-Send must type a closure
  that uses c at a Θe without c, and V fails.

Repair. Once the relation decides at the send and the step relation is
not allowed to disagree, C in the step relation is dead weight. Dropping it
is again section 4.

## 4. The design, scope as a ghost of the relation

### 4.1 The semantics

- `config := gmap nat expr` and `proc := gmultiset expr`. No C anywhere.
- `p_act_new`. Freshness is `c ∉ echans (soup M)` alone. This is the one
  syntactic premise, and it belongs to the step relation.
- `p_act_msg`, `p_act_close`, `p_act_choice`. Synchronize on any channel.
  The premise `ech o ∈ C` of close goes.
- `p_act_link`. No premise. The rule renames `ō1 ↦ o2` in every thread for
  either direction of the unordered label, as today for both-restricted
  links.
- `p_act_session`. `tstep e (LSess σ) e'` and nothing else. No `subjs σ ##
  C`, no `C ∖ sentc σ`. `sentc` is deleted.
- `terminated p := ∃ v E, p = {[+ v +]} ⊎ E ∧ is_val v ∧ ∀ e ∈ E, e = EUnit`.
  `safe`, `deadlock_free` and `pred_star` are unchanged in shape.

Every thread with a session redex now offers it, whether the channel is
internal or not. The step relation does not know the difference. The
relation does.

### 4.2 The relation

P reads `W Σ I T p` with `I : gset chan`, the internal channels. I is a set
of names, no protocol, no point, no credit.

- Invariant (as the premise of `q_tau` today). `I ## chans_of Σ`.
- P-Stop. `stable_p p → (∀ o, ¬ offered_p Σ p o) → I = ∅ ∧ ∃ v E, p =
  {[+ v +]} ⊎ E ∧ V W1 Σ T v ∧ ∀ e ∈ E, e = EUnit`. `pirred` is replaced by
  "no τ step and no offer on an interface end", because offers on internal
  ends are now steps. `offered_p` already filters by `o ∈ dom Σ`
  (Readiness.v:85), so P-Ready keeps its shape with the terminated
  conjunct moved into P-Stop. `I = ∅` stays provable in P-Term because the
  result type is `tfree` and V at a unit, a box, a product or a sum of
  those forces `Θ = ∅`, so a stopping main thread owns nothing and every
  spawned thread stops at `()` (section 4.4).
- Q-clauses. Each `Σ !! o = Some …` moves from the body to the premise,
  so an offer on `o ∉ dom Σ` asks nothing. The composite needs nothing from
  the environment about internal offers, and the component never sees the
  environment's.
- Q-Tau. `I ## chans_of Σ → ∃ W', W ⊑ W' ∧ P W' Σ (cpost' I ev) T p'`
  with `cpost' I (LNew c) = I ∪ {c}`, `cpost' I (SClose o) = I ∖ {ech o}`
  for a sync, `cpost' I (PickLink o1 _) = I ∖ {ech o1}` when `ech o1 ∈ I`,
  and I otherwise. This is `cpost` (Relation.v) on the ghost.
- Q-Send on `o ∈ dom Σ`.
  ```
  ∃ S0 x m U S Σv Σr Θe Σe,
    Σ !! o = Some (S0, x) ∧ unfoldS S0 = SSeq (SSnd m U) S ∧
    Σv ##ₘ Σr ∧ delete o Σ = Σv ∪ Σr ∧
    (∀ o', o' ∈ dom Θe → ech o' ∈ I) ∧ send_split Σ Σe Θe ∧
    V W (Σv ∪ Θe) (payload_at m U x) w ∧
    P W (<[o := (S, x⁺)]> (Σr ∪ Σe)) (I ∖ chans_of Θe) T p'
  ```
  The clause `o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ p.1` is gone. Θe is
  the sender's choice. Over-extrusion fails at V, because a stopping body
  cannot consume an end it never acts on. Under-extrusion fails at V,
  because a body that acts on `c ∉ Θ` has no obligation to discharge
  (`o_close` asks `Θ !! o = Some …`). The one legitimate freedom is a
  diverging closure, which may carry anything (section 7).
- Q-Recv. `set_map ech (dom Θ2) ## p.1` becomes `## I`. The continuation
  is at `I ∪ recv_back …`. Nothing else changes.
- Q-Link. Three readings of the one step `PickLink o1 o2`. `ech o1 ∈ I`
  reads as Q-Tau. `o1, o2 ∈ dom Σ` reads as today's Q-Link. `o1 ∈ dom Σ`
  with `ech o2 ∈ I` reads as Q-Link-Mixed, which main already has at mode
  `Some μ` (p-lf-design-v2.md §3.2). The relation adds ō2 to Σ at the
  entry dual to o1's partner and removes `ech o2` from I. Today the premise
  `ech o1 ∈ C` of `p_act_link` picks the direction so that the restricted
  channel is the one removed. Without C both directions are steps and the
  mixed reading is forced at mode None too.
- V. `Varr` loses `dom Θ = fends e`. The box loses `fends e = ∅` and keeps
  `Θ = ∅`. `Chan o` keeps `Θ = {[o := …]}`. That conjunct reads the shape
  of the value, as `Pair` and `Inj` do, not a body, and a channel value has
  no behaviour by which ownership of a second end could be validated.
  `Vm_exact` and `Vrel_exact` disappear. static/Exact.v (`typed_tfacts`,
  `fends_ground`) and `GrelM_fends`, `GrelL_fends` are no longer needed by
  the compatibility lemmas E-Abs and E-Box.

### 4.3 Compositionality

`conn Σ1 ΣC I1 Σ2 ΣD I2` is today's `conn` with Ii for `pi.1`. The
composite is `(p1.2 ⊎ p2.2)` at `Σ1 ∪ Σ2` and `I1 ∪ I2 ∪ chans_of ΣC`. The
case analysis of `pc_clauses` is unchanged in structure.

- A τ step inside one side. That side's Q-Tau, I of the other side fixed.
- A sync across the cut on `o ∈ dom ΣC` with payload w. The composite's
  step is `p_act_msg`. p1's send on o and p2's receive on ō are both
  offers in the C-less semantics, with no premise to discharge. p1's
  Q-Send gives Θe, Σv, Σe with `V W (Σv ∪ Θe) w`. p2's Q-Recv is
  instantiated at `Θ2 := Σv ∪ Θe`. Its premises hold by `conn`. `dom Θ2 ##
  dom (Σ2 ∪ ΣD)` by `cn_12`, `cn_2C` and `cut_dual`, and `set_map ech (dom
  Θ2) ## I2` by `cn_CC` and `cn_C2` on I. The composite's ghost after the
  step is `(I1 ∖ chans_of Θe) ∪ (I2 ∪ recv_back …) ∪ chans_of ΣC'` and the
  set identity with `I1 ∪ I2 ∪ chans_of ΣC` is the one ConnectCross.v
  proves today for C, with Θe existential in place of `fends w ∩ C1`.
  Migration (a payload end whose dual p2 holds) goes through `recv_back`
  as today. The existential at the sender and the universal at the
  receiver compose without any syntactic agreement, which is the whole
  point.
- An offer of one side on `Σ1` or `Σ2`. Unchanged (ConnectExt.v).
- A link of one side touching cut ends. The composite's step renames the
  other side's threads. Today `Pm_ind_fuse` closes the induction under
  renaming and fusion of held ends. The same closure is needed and its
  proof changes (section 7.1).
- Readiness of the composite. `hready` and `above_offered` read labels
  and Σ, not C. Unchanged.

### 4.4 Adequacy

Deadlock freedom at `Σ = ∅`. A reachable state with no τ step is
`stable_p`. `offered_p ∅ p o` is false for every o, so P-Ready's first
conjunct, now in P-Stop, gives `terminated p`. `link_p p` is false because
a link is always `EvSolo` in the C-less semantics. The offers that exist on
internal ends are neither τ steps nor interface offers, so they enter
neither `safe` nor the clauses. `Prel_safe` loses its contradiction
argument on `Σ !! o = Some` and gains this one-line argument. `Prel_tau`
and `Prel_steps` are unchanged. `adequacy_gen` holds for every I, with I =
∅ at the start of a closed program.

Lock freedom. `hok`, `hready`, `waits` and `hnext` read labels, Ξ and the
restricted set. At mode `Some μ` the restricted set is derivable from Ξ.
A channel is internal exactly when both ends are in `dom Ξ`, by `hk_restr`
in one direction and `hk_ifc` (`pfree` of the interface) in the other. So
mode `Some μ` needs no separate I. `hnext` at a send takes the moved set M
as an existential, as the spawn case already does (`∃ M, (∀ e ∈ M → holds
Ξ i e) ∧ Ξ' = hown M j Ξ`), and `hsend_out` asks `dom Ψout = M`. `hopen`
loses `fchans w` and `fends w` and becomes "the sender chooses which
restricted channels with a stale dual open". The bridge `Pm κ None j W Ξ T
q ↔ Prel κ j W (mproj (hifc q.1 Ξ)) T (erase q)` reads
`{c | c⁺ ∈ dom Ξ ∧ c⁻ ∈ dom Ξ}` for I. The soup (soup/SoupSync.v:75,
soup/LFEvents.v:62) uses `Vm_exact` only to get `dom ΨM = fends w`, which
becomes the definition of M.

P-Term. `sth Θ Σ ΘB C` becomes `sth Θ Σ ΘB I` with the same five fields.
The Q-Send case picks `Θe := rin I ΘM` and `Σv := rout I ΘM` from E's
split and needs no `HM`. The stop case has `V W Θ T v` with `tfree T` and
`Θ = Σ ∪ ΘB`, which forces `Θ = ∅`, hence `Σ = ∅`, `ΘB = ∅` and `I = ∅`.
A spawned thread at `TUnit` stops at `()` with `Θ = ∅` for the same reason.

### 4.5 What disappears and what appears

Disappears.
- `sentc`, the C component of `config` and `proc`, `erase`'s first
  component, `pconn`'s K and `qconn`'s K, `terminated`'s `C = ∅`.
- `subjs σ ## C`, `C ∖ sentc σ`, `ech o ∈ C` in close and link, `c ∉ C`
  in new.
- `dom Θ = fends e` in `Varr`, `fends e = ∅` at the box, `Vm_exact`,
  `Vrel_exact`, static/Exact.v as a dependency of the compatibility
  lemmas, `GrelM_fends`, `GrelL_fends`.
- `o' ∈ dom Θe ↔ o' ∈ fends w ∧ ech o' ∈ p.1` in `q_send`,
  `set_map ech (dom Θ2) ## p.1` in `q_recv`, `dom Ψout = fends w` in
  `hsend_out`, `∀ e ∈ fends w → holds Ξ i e ∨ …` in `hnext`, `fchans w`
  and `fends w` in `hopen`, `p'.1 ## chans_of Σ` as a premise of `q_tau`.
- `pirred` in P-Stop.

Appears.
- `I : gset chan` as an argument of `Prel`, with `I ## chans_of Σ` as the
  premise of Q-Tau, `cpost'` on I, `I ∖ chans_of Θe` at Q-Send, `I ∪
  recv_back …` at Q-Recv, `I = ∅` at P-Stop.
- `∃ Θe` with `chans_of Θe ⊆ I` in Q-Send, and `∃ M` in `hnext` at a
  send.
- Q-Link-Mixed at mode None (three readings of one link step).
- `stable_p ∧ no interface offer` in P-Stop.
- `conn` over I1, I2 in place of `p1.1`, `p2.1`.
- The renaming closure of E, V and P without exactness (section 7.1).

Nothing is added to the static system. The typing rules read no semantic
premise. The process typing judgments P-Term and P-Connect carry I in
place of reading C off the process.

## 5. Why P still rejects what it must

- Dumping. `send (λ_. (), e)` with `Θe = {c}`. The body stops at `{c}`
  and `Vrel_unit_iff` asks `Θ = ∅`. Rejected. The sender keeps c and must
  close it.
- Stealing. `send (λ_. close c, e); …; close c`. V of the closure needs
  `c ∈ Θe`, so `c ∉ Θr`, and the later `close c` is a step on an end
  outside Θ with no obligation to discharge. Rejected.
- Leaking at the end. `let (c, c̄) = new in λ_. loop ()` is in E at `∅`
  for the result type `1 ⊸ 1`. P-Term asks `tfree T`, so this term is not
  a main thread, and `let (c, c̄) = new in ()` or `… in box …` fails at
  the stop clause (`Θ = ∅`). `I = ∅` at P-Stop is therefore provable.
- Aliasing arrivals are excluded by `## I` exactly as `## p.1` excludes
  them today. Section 6 shows this exclusion is not optional.

## 6. What cannot go, the scope set

Suppose P reads `W Σ T p` alone and Q-Recv quantifies over every Θ2 with
`dom Θ2 ## dom Σ`. The following program is well typed in GV with
`e : ?(!(1 ⊸ 1).end @ y). S`.

```
let (c, d) = new (!1.end) in
spawn (λ_. let () = recv d in close d);
let (x, e') = recv e in
send ((), c); close c;
send ((λ_. ()), x); close x; …
```

P-Term must put it in P. Q-Recv is instantiated by the environment at
`Θ2 = {c : !(1 ⊸ 1).end @ y}`, an alias of the internal c. The main thread
now holds two copies of `Chan c`. The step relation does not know which is
which, so `send ((λ_. ()), x)` synchronizes with the spawned `recv d`, the
spawned thread continues with `LetU (Lam …) e` which has no head step and
is not a value, and the main thread's `send ((), c)` becomes an offer on
`c ∈ Σ'` at the arrival's type. The configuration reaches a stable state
that is not terminated and has no interface offer. P is false for the
component, and P-Term is false. Every well-formed composite avoids this
alias by freshness of `new` over the whole soup, but the component alone
cannot know which names the environment may not use without a record of
its internal channels. The record is I. A syntactic record (`echans p.2`)
would also do and is exactly what the design removes. So the scope set is
necessary and the syntactic ownership conditions are not. This is the
whole content of the impossibility half of the verdict.

## 7. Costs and risks

### 7.1 Renaming without exactness

Today `Vrel W Θ T w → Vrel W (kren h Θ) T (emap h w)` (Rename.v:443) and the
fusion lemmas (Fusion.v) know which occurrences `emap h` touches because
`fends w = dom Θ`. Without exactness a value may mention an end it does
not own. Such a stale name is inert, because a step on it is a step on an
end outside Θ, and E has no obligation to discharge for it, so E is false
on any term that takes one. The lemmas to prove are

- E and V are invariant under every renaming g with `g o = o` for `o ∈
  dom Θ` (stale names are inert), and
- E, V and P are closed under renamings h injective on the held ends
  (`dom Θ`, or `dom Σ ∪ ends of I` at the process level) with `dcomm h`.

The step correspondence `tstep (emap g e) α' e'' ↔ ∃ α e', tstep e α e' ∧
α' = lmap g α ∧ e'' = emap g e'` is structural and holds for every g. The
receive case is the delicate one. The renamed term receives any value w',
and w' may mention a name with no preimage under h (`csub o1 o2` has no
preimage for ō1). The first lemma is what closes this case. One rewrites
w' to a value in the image by renaming its stale names, and E at the
receiver does not see the difference. The `crel` machinery of
compat/Occ.v, Rename.v, MRename.v and the link cases of Fusion.v are the
proofs to redo. This is the main cost. It is proof engineering, not a
design problem.

### 7.2 Q-Link-Mixed at mode None

Both directions of a mixed link are steps of the C-less semantics, so the
mode None relation needs the mixed clause that mode `Some μ` has. The
clause states the continuation with ō2 in Σ at the entry dual to the
environment's ō1, and P-Connect reconciles the two names by the renaming
closure of the passive side, as it does today for a both-restricted link
taken in the direction that renames the other component.

### 7.3 The statement of deadlock freedom

`terminated` loses `C = ∅` because C no longer exists. The relation keeps
`I = ∅` at P-Stop, so every program in P at `Σ = ∅` releases every channel
in the ghost sense, and for a `tfree` result the main value owns no end.
The public theorem reads "every reachable stable state has a value in the
main thread and `()` in every other thread". The released-channels clause
of the old `terminated` was a syntactic over-approximation of this, and it
is where the old statement rejected a dead-code mention (section 8).

### 7.4 Divergent carriers

A diverging closure may own any ends in the deadlock-freedom relation.
`send (λ_. loop (), e)` with `Θe = {c}` is accepted, and the holder of c̄
inside waits forever while the environment can only make the closure take
β and force steps. `deadlock_free` is a safety property and holds. At mode
`Some μ` the same closure is charged a credit on c at every force (`hlow`
at `LForce`), and finite credits reject it. Today the same closure with c
mentioned in its body owns c and is accepted in the same way, so this is
not new behaviour, only a new way to reach it.

## 8. Programs

Rejected today only by A1, accepted after. `e : !(1 ⊸ 1).end` is an
interface end.

```
let (c, d) = new end in
spawn (λ_. close d);
close c;
send ((λ_. case inl () of inl _ ⇒ () | inr _ ⇒ close c), e); close e
```

The closure mentions c in a branch that never runs. Today `o_send` asks
`V W ΘM f` with `ΘM ⊆ Θ = {e}` and `Varr` asks `dom ΘM = fends f = {c}`.
Rejected, with `sentc` doing nothing because c is already gone from C. In
the new relation `ΘM = ∅`, the body takes a β step to `()` at `∅`, and the
send goes through.

The same closure sent before the closes shows the cause in the semantics.

```
let (c, d) = new end in
send ((λ_. case inl () of inl _ ⇒ () | inr _ ⇒ close c), e);
spawn (λ_. close d); close c; close e
```

Today `p_act_session` removes c from C at the send. Then `close c ∥ close
d` has no `p_act_close` step (`ech o ∈ C` fails) and the two closes become
offers on ends outside Σ. The relation rejects and the semantics itself
leaves the pair unmatched. In the new design the sender chooses `Θe = ∅`,
c stays in I, and the closes synchronize.

Must stay rejected, and does.

```
let (c, d) = new end in
send ((λ_. close c), e); spawn (λ_. close d); close c; close e
```

`V W Θe (λ_. close c)` needs `c ∈ Θe`, the continuation runs at `Θr` without
c, and `close c` is a step with no obligation. Rejected, section 5.

## 9. Precedent

- D'Osualdo, van den Heuvel, Thiemann, Weidner (dosualdo2026logical)
  state the trade-off for this exact design. Remark 2.1 (p. 6) says
  computing the sent channels syntactically "is not a neutral choice",
  that sending `λa. Ω c` "does not actually share c", and that "to
  precisely capture these pathological cases one would need to
  semantically determine the sent channels". Remark 3.2 (p. 13) names the
  side condition of V-Abs as "the only syntactic restriction used in the
  value/term logical relation" and attributes it to the LTS. Their Q-Send
  (p. 15) splits the continuation into one process per extruded channel,
  which this development does not need because the world orders the cut.
- Hinrichsen, Louwrink, Krebbers, Bengtson (hinrichsen2021machinechecked,
  printed pp. 180-181) interpret `A ⊸ B` as the values w that "when
  applied to an argument v consume the resources A v, and in return,
  produce the resources B for the result of w v", with `wp (w v) {B}`. The
  closure owns whatever the proof frames in. No syntactic condition on the
  body. Ownership of a channel is the assertion `c ↣ −`.
- Jacobs, Hinrichsen, Krebbers (jacobs2024deadlockfree). Configurations
  are `([e1 … en], h)` with a heap h of channels and no restriction set
  (Theorem 1.2, p. 3). Ownership is the linear assertion `c ↦ p` and the
  topology invariant is a connectivity graph over those assertions
  (p. 17). Scope is a logical notion there, and deadlock freedom is global
  progress, a safety property, as `deadlock_free` is here.
- The lock-free side of main already made internal ownership a ghost.
  `hghost`, `hacq` and `hforget` (Relation.v:1246-1340) let Ξ release and
  re-acquire restricted channels at chosen entries, and `hnext` at a spawn
  moves an existential set M. Section 4 extends the same move to scope at
  mode None and to the send.

## 10. What was checked and what was not

Checked, by reading the definitions. The exact sites of A1 and of
`sentc`, every use of `Vm_exact` and `Vrel_exact` in theories/, the shape
of `conn`, `pconn`, `qconn` and `pc_clauses`, the shape of `ready_p` and
`offered_p` (already filtered by Σ), the structure of `Prel_safe`, the
`tfree` argument for `I = ∅` at P-Stop, the existential M in `hnext` at a
spawn, `hopen` and `hacq`, and the three programs of section 8 against
`Varr`, `o_send`, `o_close`, `p_act_session` and `p_act_close`.

Not checked. No Rocq was written. The renaming closure of section 7.1 is
argued, not proved, and it is the one place where I expect the proof to
fight back. The set identity for the composite's ghost after a cross-cut
message (section 4.3) is today's identity with Θe existential and I did
not re-derive it. The mode None reading of Q-Link-Mixed is sketched from
the mode `Some μ` clause and not written out. I did not estimate line
counts. The paper's calculus changes in §2 (no ν, no restriction set,
processes as thread multisets) and in the process judgments (I in P-Term
and P-Connect), and I did not draft that prose.
