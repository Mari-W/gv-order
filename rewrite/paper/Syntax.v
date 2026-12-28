From stdpp Require Export base strings gmap.

Definition name := string.

Inductive chan := Pos (a : name) | Neg (a : name).

Definition name_of (c : chan) : name := match c with Pos a | Neg a => a end.

Definition dual (c : chan) : chan :=
  match c with Pos a => Neg a | Neg a => Pos a end.

Inductive expr :=
  | Var (n : nat)
  | Unit
  | Chan (c : chan)
  | Lam (e : expr)
  | App (e1 e2 : expr)
  | Pair (e1 e2 : expr)
  | LetUnit (e1 e2 : expr)
  | LetPair (e1 e2 : expr)
  | Inj (b : bool) (e : expr)
  | Case (e e1 e2 : expr)
  | Box (e : expr)
  | Send (e : expr)
  | Recv (e : expr)
  | Close (e : expr)
  | Select (b : bool) (e : expr)
  | Branch (e : expr)
  | Link (e : expr)
  | Spawn (e : expr)
  | Force (e : expr)
  | Discard (e : expr)
  | New
  | Fresh (e : expr).

Inductive value : expr → Prop :=
  | value_unit : value Unit
  | value_chan c : value (Chan c)
  | value_lam e : value (Lam e)
  | value_box e : value (Box e)
  | value_pair v1 v2 : value v1 → value v2 → value (Pair v1 v2)
  | value_inj b v : value v → value (Inj b v).

Fixpoint lift (k : nat) (e : expr) : expr :=
  match e with
  | Var n => if decide (k ≤ n) then Var (S n) else Var n
  | Unit => Unit
  | Chan c => Chan c
  | Lam e => Lam (lift (S k) e)
  | App e1 e2 => App (lift k e1) (lift k e2)
  | Pair e1 e2 => Pair (lift k e1) (lift k e2)
  | LetUnit e1 e2 => LetUnit (lift k e1) (lift k e2)
  | LetPair e1 e2 => LetPair (lift k e1) (lift (S (S k)) e2)
  | Inj b e => Inj b (lift k e)
  | Case e e1 e2 => Case (lift k e) (lift (S k) e1) (lift (S k) e2)
  | Box e => Box (lift (S k) e)
  | Send e => Send (lift k e)
  | Recv e => Recv (lift k e)
  | Close e => Close (lift k e)
  | Select b e => Select b (lift k e)
  | Branch e => Branch (lift k e)
  | Link e => Link (lift k e)
  | Spawn e => Spawn (lift k e)
  | Force e => Force (lift k e)
  | Discard e => Discard (lift k e)
  | New => New
  | Fresh e => Fresh (lift k e)
  end.

Fixpoint subst (n : nat) (v : expr) (e : expr) : expr :=
  match e with
  | Var m => if decide (m = n) then v else Var m
  | Unit => Unit
  | Chan c => Chan c
  | Lam e => Lam (subst (S n) v e)
  | App e1 e2 => App (subst n v e1) (subst n v e2)
  | Pair e1 e2 => Pair (subst n v e1) (subst n v e2)
  | LetUnit e1 e2 => LetUnit (subst n v e1) (subst n v e2)
  | LetPair e1 e2 => LetPair (subst n v e1) (subst (S (S n)) v e2)
  | Inj b e => Inj b (subst n v e)
  | Case e e1 e2 => Case (subst n v e) (subst (S n) v e1) (subst (S n) v e2)
  | Box e => Box (subst (S n) v e)
  | Send e => Send (subst n v e)
  | Recv e => Recv (subst n v e)
  | Close e => Close (subst n v e)
  | Select b e => Select b (subst n v e)
  | Branch e => Branch (subst n v e)
  | Link e => Link (subst n v e)
  | Spawn e => Spawn (subst n v e)
  | Force e => Force (subst n v e)
  | Discard e => Discard (subst n v e)
  | New => New
  | Fresh e => Fresh (subst n v e)
  end.

Definition Let (e1 e2 : expr) : expr :=
  LetPair (Pair e1 Unit) (LetUnit (Var 0) (lift 0 e2)).

Definition Seq (e1 e2 : expr) : expr := LetUnit e1 e2.

Definition LamUnit (e : expr) : expr := Lam (LetUnit (Var 0) (lift 0 e)).

Definition BoxPlain (e : expr) : expr := Box (lift 0 e).

Definition thread := nat.

Definition process := (gset name * gmap thread expr)%type.
