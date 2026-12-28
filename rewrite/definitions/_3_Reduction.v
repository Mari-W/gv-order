From GV.definitions Require Export _2_Subst.

(* not in the paper *)
Global Instance cpol_eq_dec : EqDecision cpol.
Proof. solve_decision. Defined.
Global Instance cpol_countable : Countable cpol.
Proof.
  apply (inj_countable' (λ c, match c with Pos a => inl a | Neg a => inr a end)
                        (λ s, match s with inl a => Pos a | inr a => Neg a end)).
  by intros [].
Qed.

(* ===== Labels ===== *)

(* σ ::= c!v | c?v | c ◁ b | c ▷ b | ↔{c₁, c₂} *)
Inductive slabel :=
  | SSend (c : cpol) (v : val)
  | SRecv (c : cpol) (v : val)
  | SSelect (c : cpol) (b : bool)
  | SBranch (c : cpol) (b : bool)
  | SLink (cs : gset cpol).

(* ℓ ::= β | new a | spawn v | discard c | σ *)
Inductive tlabel :=
  | LBeta
  | LNew (a : chan)
  | LSpawn (v : val)
  | LDiscard (c : cpol)
  | LSess (σ : slabel).

(* ===== Head steps ===== *)

(* e -ℓ-> e' *)
Inductive head_step : expr 0 → tlabel → expr 0 → Prop :=
  | HeadApp e (v : val) :                               (* (λx. e) v -β-> e[v/x] *)
      head_step (App (Lam e) v) LBeta (subst1 e v)
  | HeadLetU e :                                     (* let () = () in e -β-> e *)
      head_step (LetUnit Unit e) LBeta e
  | HeadLetP (v1 v2 : val) e :                       (* let ⟨x, y⟩ = ⟨v₁, v₂⟩ in e -β-> e[v₁/x, v₂/y] *)
      head_step (LetPair (Pair v1 v2) e) LBeta (subst e (scons v2 (scons v1 Var)))
  | HeadCase b (v : val) e1 e2 :                         (* case (inj_b v) {…} -β-> e_b[v/x] *)
      head_step (Case (Inj b v) e1 e2) LBeta (subst1 (if b then e2 else e1) v)
  | HeadForce e :                                        (* force !(f = e) -β-> e[!(f = e)/f] *)
      head_step (Force (Box e)) LBeta (subst1 e (Box e))
  | HeadFresh e :                                        (* fresh; e -β-> e *)
      head_step (Fresh e) LBeta e
  | HeadNew a :                                          (* new -new a-> ⟨a⁺, a⁻⟩ *)
      head_step New (LNew a) (Pair (Chan (Pos a)) (Chan (Neg a)))
  | HeadSpawn (v : val) :                                (* spawn v -spawn v-> () *)
      head_step (Spawn v) (LSpawn v) Unit
  | HeadDiscard c :                                      (* discard c -discard c-> () *)
      head_step (Discard (Chan c)) (LDiscard c) Unit
  | HeadSend (v : val) c :                               (* send ⟨v, c⟩ -c!v-> c *)
      head_step (Send (Pair v (Chan c))) (LSess (SSend c v)) (Chan c)
  | HeadRecv (v : val) c :                               (* recv c -c?v-> ⟨v, c⟩ *)
      head_step (Recv (Chan c)) (LSess (SRecv c v)) (Pair v (Chan c))
  | HeadSelect b c :                                     (* select_b c -c◁b-> c *)
      head_step (Select b (Chan c)) (LSess (SSelect c b)) (Chan c)
  | HeadBranch b c :                                     (* branch c -c▷b-> inj_b c *)
      head_step (Branch (Chan c)) (LSess (SBranch c b)) (Inj b (Chan c))
  | HeadLink c1 c2 :                                     (* link ⟨c₁, c₂⟩ -↔{c₁, c₂}-> () *)
      head_step (Link (Pair (Chan c1) (Chan c2))) (LSess (SLink {[c1; c2]})) Unit.

(* ===== Evaluation contexts ===== *)

(* K ::= [ ] e | v [ ] | ⟨[ ], e⟩ | ⟨v, [ ]⟩ | let () = [ ] in e | let ⟨x, y⟩ = [ ] in e
       | inj_b [ ] | case [ ] {…} | send [ ] | recv [ ] | select_b [ ] | branch [ ]
       | link [ ] | spawn [ ] | force [ ] | discard [ ] *)
Inductive frame :=
  | FAppL (e : expr 0)
  | FAppR (v : val)
  | FPairL (e : expr 0)
  | FPairR (v : val)
  | FLetUnit (e : expr 0)
  | FLetPair (e : expr 2)
  | FInj (b : bool)
  | FCase (e1 e2 : expr 1)
  | FSend
  | FRecv
  | FSelect (b : bool)
  | FBranch
  | FLink
  | FSpawn
  | FForce
  | FDiscard.

(* K[e] *)
Definition fill_frame (K : frame) (e : expr 0) : expr 0 :=
  match K with
  | FAppL e2 => App e e2
  | FAppR v => App v e
  | FPairL e2 => Pair e e2
  | FPairR v => Pair v e
  | FLetUnit e2 => LetUnit e e2
  | FLetPair e2 => LetPair e e2
  | FInj b => Inj b e
  | FCase e1 e2 => Case e e1 e2
  | FSend => Send e
  | FRecv => Recv e
  | FSelect b => Select b e
  | FBranch => Branch e
  | FLink => Link e
  | FSpawn => Spawn e
  | FForce => Force e
  | FDiscard => Discard e
  end.

(* a context is a list of frames, innermost first *)
Definition fill_ctx (Ks : list frame) (e : expr 0) : expr 0 := foldl (λ e K, fill_frame K e) e Ks.

(* ===== Term steps ===== *)

(* K[e] -ℓ-> K[e'] if e -ℓ-> e' *)
Inductive tstep : expr 0 → tlabel → expr 0 → Prop :=
  | TStepCtx Ks e ℓ e' :                                            (* T-Act-Ctx *)
      head_step e ℓ e' → tstep (fill_ctx Ks e) ℓ (fill_ctx Ks e').

(* ===== Channels of terms ===== *)

(* fchans(e), the channel names occurring in e *)
Fixpoint fchans {n} (e : expr n) : gset chan :=
  match e with
  | Var _ | Unit | New => ∅
  | Chan c => {[chan_of c]}
  | Lam e | Box e | Inj _ e | Send e | Recv e | Select _ e | Branch e | Link e
  | Spawn e | Force e | Discard e | Fresh e => fchans e
  | App e1 e2 | Pair e1 e2 | LetUnit e1 e2 => fchans e1 ∪ fchans e2
  | LetPair e1 e2 => fchans e1 ∪ fchans e2
  | Case e e1 e2 => fchans e ∪ fchans e1 ∪ fchans e2
  end.

(* the channel names of all threads *)
Definition fchans_pool (E : gmap thread (expr 0)) : gset chan :=
  map_fold (λ _ e X, fchans e ∪ X) ∅ E.

(* fc(σ), the channels σ acts on, together with the channels a received value brings in *)
Definition subjs (σ : slabel) : gset chan :=
  match σ with
  | SSend c _ | SSelect c _ | SBranch c _ => {[chan_of c]}
  | SRecv c v => {[chan_of c]} ∪ fchans (of_val v)
  | SLink cs => set_map chan_of cs
  end.

(* sent(σ), the channels σ sends away *)
Definition sentc (σ : slabel) : gset chan :=
  match σ with SSend _ v => fchans (of_val v) | _ => ∅ end.

(* the link substitution: c̄₁ becomes c₂ and c₁ becomes c̄₂ *)
Definition link_cpol (c1 c2 c : cpol) : cpol :=
  if decide (c = dual c1) then c2 else if decide (c = c1) then dual c2 else c.

(* ===== Process steps ===== *)

(* π ::= τ | σ *)
Inductive plabel :=
  | PTau
  | PSess (σ : slabel).

(* P -π->_I P', where I is the set of threads that take part *)
Inductive proc_step : proc → plabel → gset thread → proc → Prop :=
  | PStepBeta C E i e e' :                                           (* P-Act-Beta *)
      E !! i = Some e → tstep e LBeta e' →
      proc_step (C, E) PTau {[i]} (C, <[i := e']> E)
  | PStepNew C E i e e' a :                                          (* P-Act-New *)
      E !! i = Some e → tstep e (LNew a) e' →
      a ∉ C → a ∉ fchans_pool E →
      proc_step (C, E) PTau {[i]} ({[a]} ∪ C, <[i := e']> E)
  | PStepSpawn C E i j e e' v :                                      (* P-Act-Spawn *)
      E !! i = Some e → tstep e (LSpawn v) e' → E !! j = None →
      proc_step (C, E) PTau {[i]} (C, <[j := App v Unit]> (<[i := e']> E))
  | PStepDiscard C E i e e' c :                                      (* P-Act-Discard *)
      E !! i = Some e → tstep e (LDiscard c) e' →
      proc_step (C, E) PTau {[i]} (C ∖ {[chan_of c]}, <[i := e']> E)
  | PStepMsg C E i j e e' f f' c v :                                 (* P-Act-Msg *)
      i ≠ j → E !! i = Some e → E !! j = Some f →
      tstep e (LSess (SSend c v)) e' → tstep f (LSess (SRecv (dual c) v)) f' →
      proc_step (C, E) PTau {[i; j]} (C, <[j := f']> (<[i := e']> E))
  | PStepChoice C E i j e e' f f' c b :                              (* P-Act-Choice *)
      i ≠ j → E !! i = Some e → E !! j = Some f →
      tstep e (LSess (SSelect c b)) e' → tstep f (LSess (SBranch (dual c) b)) f' →
      proc_step (C, E) PTau {[i; j]} (C, <[j := f']> (<[i := e']> E))
  | PStepLink C E i e e' c1 c2 :                                     (* P-Act-Link *)
      E !! i = Some e → tstep e (LSess (SLink {[c1; c2]})) e' → chan_of c1 ∈ C →
      proc_step (C, E) PTau {[i]}
        (C ∖ {[chan_of c1]}, chan_subst (link_cpol c1 c2) <$> <[i := e']> E)
  | PStepSession C E i e e' σ :                                      (* P-Act-Session *)
      E !! i = Some e → tstep e (LSess σ) e' → subjs σ ## C →
      proc_step (C, E) (PSess σ) {[i]} (C ∖ sentc σ, <[i := e']> E).
