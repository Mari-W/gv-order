From Paper Require Export Syntax.

(* ===== Lifting ===== *)

(* lift k e adds one to every variable of e at or above k *)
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

(* ===== Substitution ===== *)

(* e[v/n], meant for closed v, so no variable is shifted *)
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

(* ===== Closed terms ===== *)

(* closed n e: every free variable of e is below n *)
Fixpoint closed (n : nat) (e : expr) : Prop :=
  match e with
  | Var m => m < n
  | Unit | Chan _ | New => True
  | Lam e | Box e => closed (S n) e
  | App e1 e2 | Pair e1 e2 | LetUnit e1 e2 => closed n e1 ∧ closed n e2
  | LetPair e1 e2 => closed n e1 ∧ closed (S (S n)) e2
  | Case e e1 e2 => closed n e ∧ closed (S n) e1 ∧ closed (S n) e2
  | Inj _ e | Send e | Recv e | Close e | Select _ e | Branch e | Link e
  | Spawn e | Force e | Discard e | Fresh e => closed n e
  end.

(* ===== Theorems ===== *)

Lemma subst_closed n m v e : closed n e → n ≤ m → subst m v e = e.
Proof.
  induction e in n, m |- *; simpl; intros; try case_decide;
    naive_solver eauto with f_equal lia.
Qed.

Lemma lift_closed n k e : closed n e → n ≤ k → lift k e = e.
Proof.
  induction e in n, k |- *; simpl; intros; try case_decide;
    naive_solver eauto with f_equal lia.
Qed.

Lemma subst_lift k v e : subst k v (lift k e) = lift k e.
Proof.
  induction e in k |- *; simpl; f_equal; auto.
  destruct (decide (k ≤ n)); simpl; case_decide; done || (exfalso; lia).
Qed.

(* ===== Abbreviations ===== *)

(* let x = e₁ in e₂  ≜  let ⟨x, y⟩ = ⟨e₁, ()⟩ in let () = y in e₂ *)
Definition Let (e1 e2 : expr) : expr :=
  LetPair (Pair e1 Unit) (LetUnit (Var 0) (lift 0 e2)).

(* e₁; e₂  ≜  let () = e₁ in e₂ *)
Definition Seq (e1 e2 : expr) : expr := LetUnit e1 e2.

(* λ(). e  ≜  λx. (x; e) *)
Definition LamUnit (e : expr) : expr := Lam (LetUnit (Var 0) (lift 0 e)).

(* !e  ≜  !(f = e), f not free in e *)
Definition BoxPlain (e : expr) : expr := Box (lift 0 e).

