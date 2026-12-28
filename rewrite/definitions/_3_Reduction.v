From GV.definitions Require Export _2_Subst.

(* ===== Labels ===== *)

(* σ ::= c!v | c?v | c ◁ b | c ▷ b | link c₁ c₂ *)
Inductive slabel :=
  | SSend (c : cpol) (v : expr 0)
  | SRecv (c : cpol) (v : expr 0)
  | SSelect (c : cpol) (b : bool)
  | SBranch (c : cpol) (b : bool)
  | SLink (c1 c2 : cpol).

(* ℓ ::= β | new a | spawn v | discard c | σ *)
Inductive label :=
  | LBeta
  | LNew (a : chan)
  | LSpawn (v : expr 0)
  | LDiscard (c : cpol)
  | LSession (σ : slabel).

(* ===== Head steps ===== *)

(* e -ℓ-> e' *)
Inductive head_step : expr 0 → label → expr 0 → Prop :=
  | hs_beta e v :                                       (* (λx. e) v -β-> e[v/x] *)
      value v → head_step (App (Lam e) v) LBeta (subst1 e v)
  | hs_let_unit e :                                     (* let () = () in e -β-> e *)
      head_step (LetUnit Unit e) LBeta e
  | hs_let_pair v1 v2 e :                               (* let ⟨x, y⟩ = ⟨v₁, v₂⟩ in e -β-> e[v₁/x, v₂/y] *)
      value v1 → value v2 →
      head_step (LetPair (Pair v1 v2) e) LBeta (subst e (scons v2 (scons v1 Var)))
  | hs_case b v e1 e2 :                                 (* case (inj_b v) {…} -β-> e_b[v/x] *)
      value v → head_step (Case (Inj b v) e1 e2) LBeta (subst1 (if b then e2 else e1) v)
  | hs_force e :                                        (* force !(f = e) -β-> e[!(f = e)/f] *)
      head_step (Force (Box e)) LBeta (subst1 e (Box e))
  | hs_fresh e :                                        (* fresh; e -β-> e *)
      head_step (Fresh e) LBeta e
  | hs_new a :                                          (* new -new a-> ⟨a⁺, a⁻⟩ *)
      head_step New (LNew a) (Pair (Chan (Pos a)) (Chan (Neg a)))
  | hs_spawn v :                                        (* spawn v -spawn v-> () *)
      value v → head_step (Spawn v) (LSpawn v) Unit
  | hs_discard c :                                      (* discard c -discard c-> () *)
      head_step (Discard (Chan c)) (LDiscard c) Unit
  | hs_send v c :                                       (* send ⟨v, c⟩ -c!v-> c *)
      value v → head_step (Send (Pair v (Chan c))) (LSession (SSend c v)) (Chan c)
  | hs_recv v c :                                       (* recv c -c?v-> ⟨v, c⟩ *)
      value v → head_step (Recv (Chan c)) (LSession (SRecv c v)) (Pair v (Chan c))
  | hs_select b c :                                     (* select_b c -c◁b-> c *)
      head_step (Select b (Chan c)) (LSession (SSelect c b)) (Chan c)
  | hs_branch b c :                                     (* branch c -c▷b-> inj_b c *)
      head_step (Branch (Chan c)) (LSession (SBranch c b)) (Inj b (Chan c))
  | hs_link c1 c2 :                                     (* link ⟨c₁, c₂⟩ -link c₁ c₂-> () *)
      head_step (Link (Pair (Chan c1) (Chan c2))) (LSession (SLink c1 c2)) Unit
  | hs_link_swap c1 c2 :                                (* link ⟨c₁, c₂⟩ -link c₂ c₁-> () *)
      head_step (Link (Pair (Chan c1) (Chan c2))) (LSession (SLink c2 c1)) Unit.

(* ===== Evaluation contexts ===== *)

(* K ::= [ ] e | v [ ] | ⟨[ ], e⟩ | ⟨v, [ ]⟩ | let () = [ ] in e | let ⟨x, y⟩ = [ ] in e
       | inj_b [ ] | case [ ] {…} | send [ ] | recv [ ] | select_b [ ] | branch [ ]
       | link [ ] | spawn [ ] | force [ ] | discard [ ] *)
Inductive frame :=
  | FAppL (e : expr 0)
  | FAppR (v : expr 0)
  | FPairL (e : expr 0)
  | FPairR (v : expr 0)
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

(* the frames whose left part is a value *)
Definition frame_ok (K : frame) : Prop :=
  match K with FAppR v | FPairR v => value v | _ => True end.

(* K[e] *)
Definition fill (K : frame) (e : expr 0) : expr 0 :=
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
Definition fill_ctx (Ks : list frame) (e : expr 0) : expr 0 := foldl (λ e K, fill K e) e Ks.

(* ===== Term steps ===== *)

(* K[e] -ℓ-> K[e'] if e -ℓ-> e' *)
Inductive step : expr 0 → label → expr 0 → Prop :=
  | step_ctx Ks e ℓ e' :
      Forall frame_ok Ks → head_step e ℓ e' → step (fill_ctx Ks e) ℓ (fill_ctx Ks e').

(* ===== Channels of terms ===== *)

(* the channel names occurring in e *)
Fixpoint chans {n} (e : expr n) : gset chan :=
  match e with
  | Var _ | Unit | New => ∅
  | Chan c => {[chan_of c]}
  | Lam e | Box e | Inj _ e | Send e | Recv e | Select _ e | Branch e | Link e
  | Spawn e | Force e | Discard e | Fresh e => chans e
  | App e1 e2 | Pair e1 e2 | LetUnit e1 e2 => chans e1 ∪ chans e2
  | LetPair e1 e2 => chans e1 ∪ chans e2
  | Case e e1 e2 => chans e ∪ chans e1 ∪ chans e2
  end.

(* the channel names of all threads *)
Definition chans_threads (E : gmap thread (expr 0)) : gset chan :=
  map_fold (λ _ e X, chans e ∪ X) ∅ E.

(* the channels σ acts on, together with the channels a received value brings in *)
Definition subj (σ : slabel) : gset chan :=
  match σ with
  | SSend c _ | SSelect c _ | SBranch c _ => {[chan_of c]}
  | SRecv c v => {[chan_of c]} ∪ chans v
  | SLink c1 c2 => {[chan_of c1; chan_of c2]}
  end.

(* the channels σ sends away *)
Definition sent (σ : slabel) : gset chan :=
  match σ with SSend _ v => chans v | _ => ∅ end.

(* not in the paper *)
Global Instance cpol_eq_dec : EqDecision cpol.
Proof. solve_decision. Defined.

(* the link substitution: c̄₁ becomes c₂ and c₁ becomes c̄₂ *)
Definition link_cpol (c1 c2 c : cpol) : cpol :=
  if decide (c = dual c1) then c2 else if decide (c = c1) then dual c2 else c.

(* the link substitution on terms *)
Fixpoint link_subst {n} (c1 c2 : cpol) (e : expr n) : expr n :=
  match e with
  | Var x => Var x
  | Unit => Unit
  | Chan c => Chan (link_cpol c1 c2 c)
  | Lam e => Lam (link_subst c1 c2 e)
  | App e1 e2 => App (link_subst c1 c2 e1) (link_subst c1 c2 e2)
  | Pair e1 e2 => Pair (link_subst c1 c2 e1) (link_subst c1 c2 e2)
  | LetUnit e1 e2 => LetUnit (link_subst c1 c2 e1) (link_subst c1 c2 e2)
  | LetPair e1 e2 => LetPair (link_subst c1 c2 e1) (link_subst c1 c2 e2)
  | Inj b e => Inj b (link_subst c1 c2 e)
  | Case e e1 e2 => Case (link_subst c1 c2 e) (link_subst c1 c2 e1) (link_subst c1 c2 e2)
  | Box e => Box (link_subst c1 c2 e)
  | Send e => Send (link_subst c1 c2 e)
  | Recv e => Recv (link_subst c1 c2 e)
  | Select b e => Select b (link_subst c1 c2 e)
  | Branch e => Branch (link_subst c1 c2 e)
  | Link e => Link (link_subst c1 c2 e)
  | Spawn e => Spawn (link_subst c1 c2 e)
  | Force e => Force (link_subst c1 c2 e)
  | Discard e => Discard (link_subst c1 c2 e)
  | New => New
  | Fresh e => Fresh (link_subst c1 c2 e)
  end.

(* ===== Process steps ===== *)

(* π ::= τ | σ; an event also names the threads that take part *)
Inductive event :=
  | ETau (i : thread)                    (* τ by one thread *)
  | ESync (i j : thread)                 (* τ by two threads *)
  | ESession (i : thread) (σ : slabel).  (* σ *)

(* P -ev-> P' *)
Inductive pstep : process → event → process → Prop :=
  | p_act_beta C E i e e' :                                          (* P-Act-Beta *)
      E !! i = Some e → step e LBeta e' →
      pstep (C, E) (ETau i) (C, <[i := e']> E)
  | p_act_new C E i e e' a :                                         (* P-Act-New *)
      E !! i = Some e → step e (LNew a) e' →
      a ∉ C → a ∉ chans_threads E →
      pstep (C, E) (ETau i) ({[a]} ∪ C, <[i := e']> E)
  | p_act_spawn C E i j e e' v :                                     (* P-Act-Spawn *)
      E !! i = Some e → step e (LSpawn v) e' → E !! j = None →
      pstep (C, E) (ETau i) (C, <[j := App v Unit]> (<[i := e']> E))
  | p_act_discard C E i e e' c :                                     (* P-Act-Discard *)
      E !! i = Some e → step e (LDiscard c) e' →
      pstep (C, E) (ETau i) (C ∖ {[chan_of c]}, <[i := e']> E)
  | p_act_msg C E i j e e' f f' c v :                                (* P-Act-Msg *)
      i ≠ j → E !! i = Some e → E !! j = Some f →
      step e (LSession (SSend c v)) e' → step f (LSession (SRecv (dual c) v)) f' →
      pstep (C, E) (ESync i j) (C, <[j := f']> (<[i := e']> E))
  | p_act_choice C E i j e e' f f' c b :                             (* P-Act-Choice *)
      i ≠ j → E !! i = Some e → E !! j = Some f →
      step e (LSession (SSelect c b)) e' → step f (LSession (SBranch (dual c) b)) f' →
      pstep (C, E) (ESync i j) (C, <[j := f']> (<[i := e']> E))
  | p_act_link C E i e e' c1 c2 :                                    (* P-Act-Link *)
      E !! i = Some e → step e (LSession (SLink c1 c2)) e' → chan_of c1 ∈ C →
      pstep (C, E) (ETau i) (C ∖ {[chan_of c1]}, link_subst c1 c2 <$> <[i := e']> E)
  | p_act_session C E i e e' σ :                                     (* P-Act-Session *)
      E !! i = Some e → step e (LSession σ) e' → subj σ ## C →
      pstep (C, E) (ESession i σ) (C ∖ sent σ, <[i := e']> E).

(* P → P', an internal step *)
Definition internal (ev : event) : Prop :=
  match ev with ESession _ _ => False | _ => True end.
