From stdpp Require Export base strings gmap.

(* ===== Channels ===== *)

(* Def. 1  a, b : channel names *)
Definition chan := string.

(* Def. 2  c ::= a⁺ | a⁻ *)
Inductive cpol := Pos (a : chan) | Neg (a : chan).

(* Def. 3  c̄, with a⁺‾ = a⁻ and a⁻‾ = a⁺ *)
Definition dual (c : cpol) : cpol :=
  match c with Pos a => Neg a | Neg a => Pos a end.

(* Def. 4  the channel name of c *)
Definition chan_of (c : cpol) : chan := match c with Pos a | Neg a => a end.

(* ===== Terms ===== *)

(* Def. 5  terms; variables are de Bruijn indices *)
Inductive expr :=
  | Var (n : nat)                 (* x *)
  | Unit                          (* () *)
  | Chan (c : cpol)               (* c *)
  | Lam (e : expr)                (* λx. e *)
  | App (e1 e2 : expr)            (* e₁ e₂ *)
  | Pair (e1 e2 : expr)           (* ⟨e₁, e₂⟩ *)
  | LetUnit (e1 e2 : expr)        (* let () = e₁ in e₂ *)
  | LetPair (e1 e2 : expr)        (* let ⟨x, y⟩ = e₁ in e₂, x is 1 and y is 0 *)
  | Inj (b : bool) (e : expr)     (* inj_b e *)
  | Case (e e1 e2 : expr)         (* case e {inj₁ x ↦ e₁; inj₂ x ↦ e₂} *)
  | Box (e : expr)                (* !(f = e) *)
  | Send (e : expr)               (* send e *)
  | Recv (e : expr)               (* recv e *)
  | Select (b : bool) (e : expr)  (* select_b e *)
  | Branch (e : expr)             (* branch e *)
  | Link (e : expr)               (* link e *)
  | Spawn (e : expr)              (* spawn e *)
  | Force (e : expr)              (* force e *)
  | Discard (e : expr)            (* discard e *)
  | New                           (* new *)
  | Fresh (e : expr).             (* fresh; e *)

(* ===== Values ===== *)

(* Def. 6  v ::= () | c | λx. e | !(f = e) | ⟨v₁, v₂⟩ | inj_b v *)
Inductive value : expr → Prop :=
  | value_unit : value Unit
  | value_chan c : value (Chan c)
  | value_lam e : value (Lam e)
  | value_box e : value (Box e)
  | value_pair v1 v2 : value v1 → value v2 → value (Pair v1 v2)
  | value_inj b v : value v → value (Inj b v).

(* ===== Processes ===== *)

(* Def. 7  i, j : thread names *)
Definition thread := nat.

(* Def. 8  P ::= (C, E), C a finite set of restricted channels, E a finite map from thread names to terms *)
Definition process := (gset chan * gmap thread expr)%type.
