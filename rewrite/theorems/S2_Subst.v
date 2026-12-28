From GV.definitions Require Import S2_Subst.

Module Type Subst.

(* ===== Substitution and lifting on closed terms ===== *)

Parameter subst_closed : ∀ n m v e, closed n e → n ≤ m → subst m v e = e.

Parameter lift_closed : ∀ n k e, closed n e → n ≤ k → lift k e = e.

Parameter subst_lift : ∀ k v e, subst k v (lift k e) = lift k e.

End Subst.
