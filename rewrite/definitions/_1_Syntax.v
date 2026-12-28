From stdpp Require Export base strings gmap fin.

(* ===== Channels ===== *)

(* a, b : channel names *)
Definition chan := string.

(* c ::= a⁺ | a⁻ *)
Inductive cpol := Pos (a : chan) | Neg (a : chan).

(* c̄, with a⁺‾ = a⁻ and a⁻‾ = a⁺ *)
Definition dual (c : cpol) : cpol :=
  match c with Pos a => Neg a | Neg a => Pos a end.

(* the channel name of c *)
Definition chan_of (c : cpol) : chan := match c with Pos a | Neg a => a end.

(* ===== Terms ===== *)

(* terms over n variables; variables are de Bruijn indices in fin n *)
Inductive expr : nat → Type :=
  | Var {n} (x : fin n) : expr n                           (* x *)
  | Unit {n} : expr n                                      (* () *)
  | Chan {n} (c : cpol) : expr n                           (* c *)
  | Lam {n} (e : expr (S n)) : expr n                      (* λx. e *)
  | App {n} (e1 e2 : expr n) : expr n                      (* e₁ e₂ *)
  | Pair {n} (e1 e2 : expr n) : expr n                     (* ⟨e₁, e₂⟩ *)
  | LetUnit {n} (e1 e2 : expr n) : expr n                  (* let () = e₁ in e₂ *)
  | LetPair {n} (e1 : expr n) (e2 : expr (S (S n))) : expr n
                                         (* let ⟨x, y⟩ = e₁ in e₂, x is 1 and y is 0 *)
  | Inj {n} (b : bool) (e : expr n) : expr n               (* inj_b e *)
  | Case {n} (e : expr n) (e1 e2 : expr (S n)) : expr n    (* case e {inj₁ x ↦ e₁; inj₂ x ↦ e₂} *)
  | Box {n} (e : expr (S n)) : expr n                      (* !(f = e) *)
  | Send {n} (e : expr n) : expr n                         (* send e *)
  | Recv {n} (e : expr n) : expr n                         (* recv e *)
  | Select {n} (b : bool) (e : expr n) : expr n            (* select_b e *)
  | Branch {n} (e : expr n) : expr n                       (* branch e *)
  | Link {n} (e : expr n) : expr n                         (* link e *)
  | Spawn {n} (e : expr n) : expr n                        (* spawn e *)
  | Force {n} (e : expr n) : expr n                        (* force e *)
  | Discard {n} (e : expr n) : expr n                      (* discard e *)
  | New {n} : expr n                                       (* new *)
  | Fresh {n} (e : expr n) : expr n.                       (* fresh; e *)

(* ===== Values ===== *)

(* v ::= () | c | λx. e | !(f = e) | ⟨v₁, v₂⟩ | inj_b v *)
Inductive value {n} : expr n → Prop :=
  | value_unit : value Unit
  | value_chan c : value (Chan c)
  | value_lam e : value (Lam e)
  | value_box e : value (Box e)
  | value_pair v1 v2 : value v1 → value v2 → value (Pair v1 v2)
  | value_inj b v : value v → value (Inj b v).

(* ===== Processes ===== *)

(* i, j : thread names *)
Definition thread := nat.

(* P ::= (C, E), C a finite set of restricted channels, E a finite map from thread names to terms *)
Definition process := (gset chan * gmap thread (expr 0))%type.
