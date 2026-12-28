From GV.definitions Require Export _1_Syntax.

(* ===== Renaming ===== *)

(* not in the paper: ξ lifted under one binder *)
Definition up_ren {n m} (ξ : fin n → fin m) : fin (S n) → fin (S m) :=
  λ i, Fin.caseS' i (λ _, fin (S m)) Fin.F1 (λ j, FS (ξ j)).

(* not in the paper: renaming along ξ : fin n → fin m *)
Fixpoint rename {n} (e : expr n) : ∀ {m}, (fin n → fin m) → expr m :=
  match e with
  | Var x => λ m ξ, Var (ξ x)
  | Unit => λ m ξ, Unit
  | Chan c => λ m ξ, Chan c
  | Lam e => λ m ξ, Lam (rename e (up_ren ξ))
  | App e1 e2 => λ m ξ, App (rename e1 ξ) (rename e2 ξ)
  | Pair e1 e2 => λ m ξ, Pair (rename e1 ξ) (rename e2 ξ)
  | LetUnit e1 e2 => λ m ξ, LetUnit (rename e1 ξ) (rename e2 ξ)
  | LetPair e1 e2 => λ m ξ, LetPair (rename e1 ξ) (rename e2 (up_ren (up_ren ξ)))
  | Inj b e => λ m ξ, Inj b (rename e ξ)
  | Case e e1 e2 => λ m ξ, Case (rename e ξ) (rename e1 (up_ren ξ)) (rename e2 (up_ren ξ))
  | Box e => λ m ξ, Box (rename e (up_ren ξ))
  | Send e => λ m ξ, Send (rename e ξ)
  | Recv e => λ m ξ, Recv (rename e ξ)
  | Select b e => λ m ξ, Select b (rename e ξ)
  | Branch e => λ m ξ, Branch (rename e ξ)
  | Link e => λ m ξ, Link (rename e ξ)
  | Spawn e => λ m ξ, Spawn (rename e ξ)
  | Force e => λ m ξ, Force (rename e ξ)
  | Discard e => λ m ξ, Discard (rename e ξ)
  | New => λ m ξ, New
  | Fresh e => λ m ξ, Fresh (rename e ξ)
  end.

(* ===== Substitution ===== *)

(* not in the paper: σ lifted under one binder *)
Definition up {n m} (σ : fin n → expr m) : fin (S n) → expr (S m) :=
  λ i, Fin.caseS' i (λ _, expr (S m)) (Var Fin.F1) (λ j, rename (σ j) FS).

(* e[σ] for σ : fin n → expr m *)
Fixpoint subst {n} (e : expr n) : ∀ {m}, (fin n → expr m) → expr m :=
  match e with
  | Var x => λ m σ, σ x
  | Unit => λ m σ, Unit
  | Chan c => λ m σ, Chan c
  | Lam e => λ m σ, Lam (subst e (up σ))
  | App e1 e2 => λ m σ, App (subst e1 σ) (subst e2 σ)
  | Pair e1 e2 => λ m σ, Pair (subst e1 σ) (subst e2 σ)
  | LetUnit e1 e2 => λ m σ, LetUnit (subst e1 σ) (subst e2 σ)
  | LetPair e1 e2 => λ m σ, LetPair (subst e1 σ) (subst e2 (up (up σ)))
  | Inj b e => λ m σ, Inj b (subst e σ)
  | Case e e1 e2 => λ m σ, Case (subst e σ) (subst e1 (up σ)) (subst e2 (up σ))
  | Box e => λ m σ, Box (subst e (up σ))
  | Send e => λ m σ, Send (subst e σ)
  | Recv e => λ m σ, Recv (subst e σ)
  | Select b e => λ m σ, Select b (subst e σ)
  | Branch e => λ m σ, Branch (subst e σ)
  | Link e => λ m σ, Link (subst e σ)
  | Spawn e => λ m σ, Spawn (subst e σ)
  | Force e => λ m σ, Force (subst e σ)
  | Discard e => λ m σ, Discard (subst e σ)
  | New => λ m σ, New
  | Fresh e => λ m σ, Fresh (subst e σ)
  end.

(* v · σ, which sends 0 to v and i + 1 to σ i *)
Definition scons {n m} (v : expr m) (σ : fin n → expr m) : fin (S n) → expr m :=
  λ i, Fin.caseS' i (λ _, expr m) v σ.

(* e[v/x], substituting v for the variable 0 *)
Definition subst1 {n} (e : expr (S n)) (v : expr n) : expr n := subst e (scons v Var).

(* ===== Channel substitution ===== *)

(* e[f], f applied to every channel of e *)
Fixpoint chan_subst {n} (f : cpol → cpol) (e : expr n) : expr n :=
  match e with
  | Var x => Var x
  | Unit => Unit
  | Chan c => Chan (f c)
  | Lam e => Lam (chan_subst f e)
  | App e1 e2 => App (chan_subst f e1) (chan_subst f e2)
  | Pair e1 e2 => Pair (chan_subst f e1) (chan_subst f e2)
  | LetUnit e1 e2 => LetUnit (chan_subst f e1) (chan_subst f e2)
  | LetPair e1 e2 => LetPair (chan_subst f e1) (chan_subst f e2)
  | Inj b e => Inj b (chan_subst f e)
  | Case e e1 e2 => Case (chan_subst f e) (chan_subst f e1) (chan_subst f e2)
  | Box e => Box (chan_subst f e)
  | Send e => Send (chan_subst f e)
  | Recv e => Recv (chan_subst f e)
  | Select b e => Select b (chan_subst f e)
  | Branch e => Branch (chan_subst f e)
  | Link e => Link (chan_subst f e)
  | Spawn e => Spawn (chan_subst f e)
  | Force e => Force (chan_subst f e)
  | Discard e => Discard (chan_subst f e)
  | New => New
  | Fresh e => Fresh (chan_subst f e)
  end.

(* ===== Abbreviations ===== *)

(* let x = e₁ in e₂  ≜  let ⟨x, y⟩ = ⟨e₁, ()⟩ in let () = y in e₂ *)
Definition Let {n} (e1 : expr n) (e2 : expr (S n)) : expr n :=
  LetPair (Pair e1 Unit) (LetUnit (Var Fin.F1) (rename e2 FS)).

(* e₁; e₂  ≜  let () = e₁ in e₂ *)
Definition Seq {n} (e1 e2 : expr n) : expr n := LetUnit e1 e2.

(* λ(). e  ≜  λx. (x; e) *)
Definition LamUnit {n} (e : expr n) : expr n := Lam (LetUnit (Var Fin.F1) (rename e FS)).

(* !e  ≜  !(f = e), f not free in e *)
Definition BoxPlain {n} (e : expr n) : expr n := Box (rename e FS).

(* close e  ≜  discard (send ⟨(), e⟩) *)
Definition Close {n} (e : expr n) : expr n := Discard (Send (Pair Unit e)).

(* wait e  ≜  let ⟨x, y⟩ = recv e in let () = x in discard y *)
Definition Wait {n} (e : expr n) : expr n :=
  LetPair (Recv e) (LetUnit (Var (FS Fin.F1)) (Discard (Var Fin.F1))).
