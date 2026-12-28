From GV.definitions Require Import S2_Subst.
From GV.theorems Require S2_Subst.

Module Subst <: GV.theorems.S2_Subst.Subst.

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

End Subst.
