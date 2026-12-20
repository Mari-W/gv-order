(** * Autosubst trial: well-scoped types with variadic binders

    The development binds n points at once (∃ιs, ∀ιs, payloads) and k
    session variables at once (∀αs). Autosubst-ocaml supports such
    binders only for well-scoped syntax, where every sort is indexed by
    the number of variables of each sort in scope. This file checks
    whether [asimpl] handles the variadic instantiation. *)

From GV.trial.autosubst Require Import core fintype types_s_gen.
Import ScopedNotations.
Local Open Scope subst_scope.

(** Types.v [pinst_ty_comp], well scoped. *)
Lemma pinst_ty_comp {k l m s} (T : ty k s) (σ : fin k -> pt l) (τ : fin l -> pt m) :
  subst_ty τ (@SVar m s) (subst_ty σ (@SVar l s) T) =
  subst_ty (funcomp (subst_pt τ) σ) (@SVar m s) T.
Proof. now asimpl. Qed.

(** Instantiating the n bound points of ∃ιs.T (or ∀ιs.T) with xs, the
    variadic counterpart of Types.v [ty_inst]. *)
Definition ty_inst {n k s} (xs : fin n -> pt k) (T : ty (n + k) s) : ty k s :=
  subst_ty (scons_p n xs (@PVar k)) (@SVar k s) T.

(** Instantiation after a substitution under the binder: the variadic
    analogue of [subst1_subst]. Types.v proves the like with [pup],
    [plist] and [pup_comp]. *)
Lemma ty_inst_subst {n k l s} (xs : fin n -> pt l) (σ : fin k -> pt l)
  (T : ty (n + k) s) :
  ty_inst xs (subst_ty (up_list_pt_pt n σ) (@SVar (n + l) s) T) =
  subst_ty (scons_p n xs σ) (@SVar l s) T.
Proof. unfold ty_inst. now asimpl. Qed.
