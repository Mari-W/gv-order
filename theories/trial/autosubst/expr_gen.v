From GV.trial.autosubst Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require lang.Syntax.
Notation cend := GV.lang.Syntax.cend.
Notation prim := GV.lang.Syntax.prim.

Module Core.

Inductive expr : Type :=
  | EVar : nat -> expr
  | EUnit : expr
  | Chan : cend -> expr
  | Lam : expr -> expr
  | App : expr -> expr -> expr
  | Pair : expr -> expr -> expr
  | LetU : expr -> expr -> expr
  | LetP : expr -> expr -> expr
  | Inj : bool -> expr -> expr
  | Case : expr -> expr -> expr -> expr
  | EBox : expr -> expr
  | ENew : expr
  | Op : prim -> expr -> expr.

Lemma congr_EUnit : EUnit = EUnit.
Proof.
exact (eq_refl).
Qed.

Lemma congr_Chan {s0 : cend} {t0 : cend} (H0 : s0 = t0) : Chan s0 = Chan t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Chan x) H0)).
Qed.

Lemma congr_Lam {s0 : expr} {t0 : expr} (H0 : s0 = t0) : Lam s0 = Lam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Lam x) H0)).
Qed.

Lemma congr_App {s0 : expr} {s1 : expr} {t0 : expr} {t1 : expr}
  (H0 : s0 = t0) (H1 : s1 = t1) : App s0 s1 = App t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => App x s1) H0))
         (ap (fun x => App t0 x) H1)).
Qed.

Lemma congr_Pair {s0 : expr} {s1 : expr} {t0 : expr} {t1 : expr}
  (H0 : s0 = t0) (H1 : s1 = t1) : Pair s0 s1 = Pair t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Pair x s1) H0))
         (ap (fun x => Pair t0 x) H1)).
Qed.

Lemma congr_LetU {s0 : expr} {s1 : expr} {t0 : expr} {t1 : expr}
  (H0 : s0 = t0) (H1 : s1 = t1) : LetU s0 s1 = LetU t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LetU x s1) H0))
         (ap (fun x => LetU t0 x) H1)).
Qed.

Lemma congr_LetP {s0 : expr} {s1 : expr} {t0 : expr} {t1 : expr}
  (H0 : s0 = t0) (H1 : s1 = t1) : LetP s0 s1 = LetP t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LetP x s1) H0))
         (ap (fun x => LetP t0 x) H1)).
Qed.

Lemma congr_Inj {s0 : bool} {s1 : expr} {t0 : bool} {t1 : expr}
  (H0 : s0 = t0) (H1 : s1 = t1) : Inj s0 s1 = Inj t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Inj x s1) H0))
         (ap (fun x => Inj t0 x) H1)).
Qed.

Lemma congr_Case {s0 : expr} {s1 : expr} {s2 : expr} {t0 : expr} {t1 : expr}
  {t2 : expr} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  Case s0 s1 s2 = Case t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => Case x s1 s2) H0))
            (ap (fun x => Case t0 x s2) H1))
         (ap (fun x => Case t0 t1 x) H2)).
Qed.

Lemma congr_EBox {s0 : expr} {t0 : expr} (H0 : s0 = t0) : EBox s0 = EBox t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => EBox x) H0)).
Qed.

Lemma congr_ENew : ENew = ENew.
Proof.
exact (eq_refl).
Qed.

Lemma congr_Op {s0 : prim} {s1 : expr} {t0 : prim} {t1 : expr} (H0 : s0 = t0)
  (H1 : s1 = t1) : Op s0 s1 = Op t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Op x s1) H0))
         (ap (fun x => Op t0 x) H1)).
Qed.

Lemma upRen_expr_expr (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_expr (xi_expr : nat -> nat) (s : expr) {struct s} : expr :=
  match s with
  | EVar s0 => EVar (xi_expr s0)
  | EUnit => EUnit
  | Chan s0 => Chan s0
  | Lam s0 => Lam (ren_expr (upRen_expr_expr xi_expr) s0)
  | App s0 s1 => App (ren_expr xi_expr s0) (ren_expr xi_expr s1)
  | Pair s0 s1 => Pair (ren_expr xi_expr s0) (ren_expr xi_expr s1)
  | LetU s0 s1 => LetU (ren_expr xi_expr s0) (ren_expr xi_expr s1)
  | LetP s0 s1 =>
      LetP (ren_expr xi_expr s0)
        (ren_expr (upRen_expr_expr (upRen_expr_expr xi_expr)) s1)
  | Inj s0 s1 => Inj s0 (ren_expr xi_expr s1)
  | Case s0 s1 s2 =>
      Case (ren_expr xi_expr s0) (ren_expr (upRen_expr_expr xi_expr) s1)
        (ren_expr (upRen_expr_expr xi_expr) s2)
  | EBox s0 => EBox (ren_expr (upRen_expr_expr xi_expr) s0)
  | ENew => ENew
  | Op s0 s1 => Op s0 (ren_expr xi_expr s1)
  end.

Lemma up_expr_expr (sigma : nat -> expr) : nat -> expr.
Proof.
exact (scons (EVar var_zero) (funcomp (ren_expr shift) sigma)).
Defined.

Fixpoint subst_expr (sigma_expr : nat -> expr) (s : expr) {struct s} : 
expr :=
  match s with
  | EVar s0 => sigma_expr s0
  | EUnit => EUnit
  | Chan s0 => Chan s0
  | Lam s0 => Lam (subst_expr (up_expr_expr sigma_expr) s0)
  | App s0 s1 => App (subst_expr sigma_expr s0) (subst_expr sigma_expr s1)
  | Pair s0 s1 => Pair (subst_expr sigma_expr s0) (subst_expr sigma_expr s1)
  | LetU s0 s1 => LetU (subst_expr sigma_expr s0) (subst_expr sigma_expr s1)
  | LetP s0 s1 =>
      LetP (subst_expr sigma_expr s0)
        (subst_expr (up_expr_expr (up_expr_expr sigma_expr)) s1)
  | Inj s0 s1 => Inj s0 (subst_expr sigma_expr s1)
  | Case s0 s1 s2 =>
      Case (subst_expr sigma_expr s0)
        (subst_expr (up_expr_expr sigma_expr) s1)
        (subst_expr (up_expr_expr sigma_expr) s2)
  | EBox s0 => EBox (subst_expr (up_expr_expr sigma_expr) s0)
  | ENew => ENew
  | Op s0 s1 => Op s0 (subst_expr sigma_expr s1)
  end.

Lemma upId_expr_expr (sigma : nat -> expr) (Eq : forall x, sigma x = EVar x)
  : forall x, up_expr_expr sigma x = EVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_expr shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_expr (sigma_expr : nat -> expr)
(Eq_expr : forall x, sigma_expr x = EVar x) (s : expr) {struct s} :
subst_expr sigma_expr s = s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (idSubst_expr (up_expr_expr sigma_expr) (upId_expr_expr _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App (idSubst_expr sigma_expr Eq_expr s0)
        (idSubst_expr sigma_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (idSubst_expr sigma_expr Eq_expr s0)
        (idSubst_expr sigma_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (idSubst_expr sigma_expr Eq_expr s0)
        (idSubst_expr sigma_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (idSubst_expr sigma_expr Eq_expr s0)
        (idSubst_expr (up_expr_expr (up_expr_expr sigma_expr))
           (upId_expr_expr _ (upId_expr_expr _ Eq_expr)) s1)
  | Inj s0 s1 => congr_Inj (eq_refl s0) (idSubst_expr sigma_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (idSubst_expr sigma_expr Eq_expr s0)
        (idSubst_expr (up_expr_expr sigma_expr) (upId_expr_expr _ Eq_expr) s1)
        (idSubst_expr (up_expr_expr sigma_expr) (upId_expr_expr _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (idSubst_expr (up_expr_expr sigma_expr) (upId_expr_expr _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 => congr_Op (eq_refl s0) (idSubst_expr sigma_expr Eq_expr s1)
  end.

Lemma upExtRen_expr_expr (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_expr_expr xi x = upRen_expr_expr zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_expr (xi_expr : nat -> nat) (zeta_expr : nat -> nat)
(Eq_expr : forall x, xi_expr x = zeta_expr x) (s : expr) {struct s} :
ren_expr xi_expr s = ren_expr zeta_expr s :=
  match s with
  | EVar s0 => ap (EVar) (Eq_expr s0)
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (extRen_expr (upRen_expr_expr xi_expr) (upRen_expr_expr zeta_expr)
           (upExtRen_expr_expr _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App (extRen_expr xi_expr zeta_expr Eq_expr s0)
        (extRen_expr xi_expr zeta_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (extRen_expr xi_expr zeta_expr Eq_expr s0)
        (extRen_expr xi_expr zeta_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (extRen_expr xi_expr zeta_expr Eq_expr s0)
        (extRen_expr xi_expr zeta_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (extRen_expr xi_expr zeta_expr Eq_expr s0)
        (extRen_expr (upRen_expr_expr (upRen_expr_expr xi_expr))
           (upRen_expr_expr (upRen_expr_expr zeta_expr))
           (upExtRen_expr_expr _ _ (upExtRen_expr_expr _ _ Eq_expr)) s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0) (extRen_expr xi_expr zeta_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (extRen_expr xi_expr zeta_expr Eq_expr s0)
        (extRen_expr (upRen_expr_expr xi_expr) (upRen_expr_expr zeta_expr)
           (upExtRen_expr_expr _ _ Eq_expr) s1)
        (extRen_expr (upRen_expr_expr xi_expr) (upRen_expr_expr zeta_expr)
           (upExtRen_expr_expr _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (extRen_expr (upRen_expr_expr xi_expr) (upRen_expr_expr zeta_expr)
           (upExtRen_expr_expr _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0) (extRen_expr xi_expr zeta_expr Eq_expr s1)
  end.

Lemma upExt_expr_expr (sigma : nat -> expr) (tau : nat -> expr)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_expr_expr sigma x = up_expr_expr tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_expr shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_expr (sigma_expr : nat -> expr) (tau_expr : nat -> expr)
(Eq_expr : forall x, sigma_expr x = tau_expr x) (s : expr) {struct s} :
subst_expr sigma_expr s = subst_expr tau_expr s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (ext_expr (up_expr_expr sigma_expr) (up_expr_expr tau_expr)
           (upExt_expr_expr _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App (ext_expr sigma_expr tau_expr Eq_expr s0)
        (ext_expr sigma_expr tau_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (ext_expr sigma_expr tau_expr Eq_expr s0)
        (ext_expr sigma_expr tau_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (ext_expr sigma_expr tau_expr Eq_expr s0)
        (ext_expr sigma_expr tau_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (ext_expr sigma_expr tau_expr Eq_expr s0)
        (ext_expr (up_expr_expr (up_expr_expr sigma_expr))
           (up_expr_expr (up_expr_expr tau_expr))
           (upExt_expr_expr _ _ (upExt_expr_expr _ _ Eq_expr)) s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0) (ext_expr sigma_expr tau_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (ext_expr sigma_expr tau_expr Eq_expr s0)
        (ext_expr (up_expr_expr sigma_expr) (up_expr_expr tau_expr)
           (upExt_expr_expr _ _ Eq_expr) s1)
        (ext_expr (up_expr_expr sigma_expr) (up_expr_expr tau_expr)
           (upExt_expr_expr _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (ext_expr (up_expr_expr sigma_expr) (up_expr_expr tau_expr)
           (upExt_expr_expr _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0) (ext_expr sigma_expr tau_expr Eq_expr s1)
  end.

Lemma up_ren_ren_expr_expr (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_expr_expr zeta) (upRen_expr_expr xi) x =
  upRen_expr_expr rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_expr (xi_expr : nat -> nat) (zeta_expr : nat -> nat)
(rho_expr : nat -> nat)
(Eq_expr : forall x, funcomp zeta_expr xi_expr x = rho_expr x) (s : expr)
{struct s} : ren_expr zeta_expr (ren_expr xi_expr s) = ren_expr rho_expr s :=
  match s with
  | EVar s0 => ap (EVar) (Eq_expr s0)
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (compRenRen_expr (upRen_expr_expr xi_expr)
           (upRen_expr_expr zeta_expr) (upRen_expr_expr rho_expr)
           (up_ren_ren _ _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s0)
        (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s0)
        (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s0)
        (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s0)
        (compRenRen_expr (upRen_expr_expr (upRen_expr_expr xi_expr))
           (upRen_expr_expr (upRen_expr_expr zeta_expr))
           (upRen_expr_expr (upRen_expr_expr rho_expr))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_expr)) s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0)
        (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s0)
        (compRenRen_expr (upRen_expr_expr xi_expr)
           (upRen_expr_expr zeta_expr) (upRen_expr_expr rho_expr)
           (up_ren_ren _ _ _ Eq_expr) s1)
        (compRenRen_expr (upRen_expr_expr xi_expr)
           (upRen_expr_expr zeta_expr) (upRen_expr_expr rho_expr)
           (up_ren_ren _ _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (compRenRen_expr (upRen_expr_expr xi_expr)
           (upRen_expr_expr zeta_expr) (upRen_expr_expr rho_expr)
           (up_ren_ren _ _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0)
        (compRenRen_expr xi_expr zeta_expr rho_expr Eq_expr s1)
  end.

Lemma up_ren_subst_expr_expr (xi : nat -> nat) (tau : nat -> expr)
  (theta : nat -> expr) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_expr_expr tau) (upRen_expr_expr xi) x = up_expr_expr theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_expr shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_expr (xi_expr : nat -> nat) (tau_expr : nat -> expr)
(theta_expr : nat -> expr)
(Eq_expr : forall x, funcomp tau_expr xi_expr x = theta_expr x) (s : expr)
{struct s} :
subst_expr tau_expr (ren_expr xi_expr s) = subst_expr theta_expr s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (compRenSubst_expr (upRen_expr_expr xi_expr) (up_expr_expr tau_expr)
           (up_expr_expr theta_expr) (up_ren_subst_expr_expr _ _ _ Eq_expr)
           s0)
  | App s0 s1 =>
      congr_App (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s0)
        (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s0)
        (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s0)
        (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s0)
        (compRenSubst_expr (upRen_expr_expr (upRen_expr_expr xi_expr))
           (up_expr_expr (up_expr_expr tau_expr))
           (up_expr_expr (up_expr_expr theta_expr))
           (up_ren_subst_expr_expr _ _ _
              (up_ren_subst_expr_expr _ _ _ Eq_expr))
           s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0)
        (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s0)
        (compRenSubst_expr (upRen_expr_expr xi_expr) (up_expr_expr tau_expr)
           (up_expr_expr theta_expr) (up_ren_subst_expr_expr _ _ _ Eq_expr)
           s1)
        (compRenSubst_expr (upRen_expr_expr xi_expr) (up_expr_expr tau_expr)
           (up_expr_expr theta_expr) (up_ren_subst_expr_expr _ _ _ Eq_expr)
           s2)
  | EBox s0 =>
      congr_EBox
        (compRenSubst_expr (upRen_expr_expr xi_expr) (up_expr_expr tau_expr)
           (up_expr_expr theta_expr) (up_ren_subst_expr_expr _ _ _ Eq_expr)
           s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0)
        (compRenSubst_expr xi_expr tau_expr theta_expr Eq_expr s1)
  end.

Lemma up_subst_ren_expr_expr (sigma : nat -> expr) (zeta_expr : nat -> nat)
  (theta : nat -> expr)
  (Eq : forall x, funcomp (ren_expr zeta_expr) sigma x = theta x) :
  forall x,
  funcomp (ren_expr (upRen_expr_expr zeta_expr)) (up_expr_expr sigma) x =
  up_expr_expr theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_expr shift (upRen_expr_expr zeta_expr)
                (funcomp shift zeta_expr) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_expr zeta_expr shift (funcomp shift zeta_expr)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_expr shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_expr (sigma_expr : nat -> expr)
(zeta_expr : nat -> nat) (theta_expr : nat -> expr)
(Eq_expr : forall x, funcomp (ren_expr zeta_expr) sigma_expr x = theta_expr x)
(s : expr) {struct s} :
ren_expr zeta_expr (subst_expr sigma_expr s) = subst_expr theta_expr s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (compSubstRen_expr (up_expr_expr sigma_expr)
           (upRen_expr_expr zeta_expr) (up_expr_expr theta_expr)
           (up_subst_ren_expr_expr _ _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s0)
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s0)
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s0)
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s0)
        (compSubstRen_expr (up_expr_expr (up_expr_expr sigma_expr))
           (upRen_expr_expr (upRen_expr_expr zeta_expr))
           (up_expr_expr (up_expr_expr theta_expr))
           (up_subst_ren_expr_expr _ _ _
              (up_subst_ren_expr_expr _ _ _ Eq_expr))
           s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0)
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s0)
        (compSubstRen_expr (up_expr_expr sigma_expr)
           (upRen_expr_expr zeta_expr) (up_expr_expr theta_expr)
           (up_subst_ren_expr_expr _ _ _ Eq_expr) s1)
        (compSubstRen_expr (up_expr_expr sigma_expr)
           (upRen_expr_expr zeta_expr) (up_expr_expr theta_expr)
           (up_subst_ren_expr_expr _ _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (compSubstRen_expr (up_expr_expr sigma_expr)
           (upRen_expr_expr zeta_expr) (up_expr_expr theta_expr)
           (up_subst_ren_expr_expr _ _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0)
        (compSubstRen_expr sigma_expr zeta_expr theta_expr Eq_expr s1)
  end.

Lemma up_subst_subst_expr_expr (sigma : nat -> expr) (tau_expr : nat -> expr)
  (theta : nat -> expr)
  (Eq : forall x, funcomp (subst_expr tau_expr) sigma x = theta x) :
  forall x,
  funcomp (subst_expr (up_expr_expr tau_expr)) (up_expr_expr sigma) x =
  up_expr_expr theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_expr shift (up_expr_expr tau_expr)
                (funcomp (up_expr_expr tau_expr) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_expr tau_expr shift
                      (funcomp (ren_expr shift) tau_expr) (fun x => eq_refl)
                      (sigma n')))
                (ap (ren_expr shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_expr (sigma_expr : nat -> expr)
(tau_expr : nat -> expr) (theta_expr : nat -> expr)
(Eq_expr : forall x,
           funcomp (subst_expr tau_expr) sigma_expr x = theta_expr x)
(s : expr) {struct s} :
subst_expr tau_expr (subst_expr sigma_expr s) = subst_expr theta_expr s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (compSubstSubst_expr (up_expr_expr sigma_expr)
           (up_expr_expr tau_expr) (up_expr_expr theta_expr)
           (up_subst_subst_expr_expr _ _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s0)
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s0)
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s0)
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s0)
        (compSubstSubst_expr (up_expr_expr (up_expr_expr sigma_expr))
           (up_expr_expr (up_expr_expr tau_expr))
           (up_expr_expr (up_expr_expr theta_expr))
           (up_subst_subst_expr_expr _ _ _
              (up_subst_subst_expr_expr _ _ _ Eq_expr))
           s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0)
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s0)
        (compSubstSubst_expr (up_expr_expr sigma_expr)
           (up_expr_expr tau_expr) (up_expr_expr theta_expr)
           (up_subst_subst_expr_expr _ _ _ Eq_expr) s1)
        (compSubstSubst_expr (up_expr_expr sigma_expr)
           (up_expr_expr tau_expr) (up_expr_expr theta_expr)
           (up_subst_subst_expr_expr _ _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (compSubstSubst_expr (up_expr_expr sigma_expr)
           (up_expr_expr tau_expr) (up_expr_expr theta_expr)
           (up_subst_subst_expr_expr _ _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0)
        (compSubstSubst_expr sigma_expr tau_expr theta_expr Eq_expr s1)
  end.

Lemma renRen_expr (xi_expr : nat -> nat) (zeta_expr : nat -> nat) (s : expr)
  :
  ren_expr zeta_expr (ren_expr xi_expr s) =
  ren_expr (funcomp zeta_expr xi_expr) s.
Proof.
exact (compRenRen_expr xi_expr zeta_expr _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_expr_pointwise (xi_expr : nat -> nat) (zeta_expr : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_expr zeta_expr) (ren_expr xi_expr))
    (ren_expr (funcomp zeta_expr xi_expr)).
Proof.
exact (fun s => compRenRen_expr xi_expr zeta_expr _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_expr (xi_expr : nat -> nat) (tau_expr : nat -> expr)
  (s : expr) :
  subst_expr tau_expr (ren_expr xi_expr s) =
  subst_expr (funcomp tau_expr xi_expr) s.
Proof.
exact (compRenSubst_expr xi_expr tau_expr _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_expr_pointwise (xi_expr : nat -> nat) (tau_expr : nat -> expr)
  :
  pointwise_relation _ eq (funcomp (subst_expr tau_expr) (ren_expr xi_expr))
    (subst_expr (funcomp tau_expr xi_expr)).
Proof.
exact (fun s => compRenSubst_expr xi_expr tau_expr _ (fun n => eq_refl) s).
Qed.

Lemma substRen_expr (sigma_expr : nat -> expr) (zeta_expr : nat -> nat)
  (s : expr) :
  ren_expr zeta_expr (subst_expr sigma_expr s) =
  subst_expr (funcomp (ren_expr zeta_expr) sigma_expr) s.
Proof.
exact (compSubstRen_expr sigma_expr zeta_expr _ (fun n => eq_refl) s).
Qed.

Lemma substRen_expr_pointwise (sigma_expr : nat -> expr)
  (zeta_expr : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_expr zeta_expr) (subst_expr sigma_expr))
    (subst_expr (funcomp (ren_expr zeta_expr) sigma_expr)).
Proof.
exact (fun s => compSubstRen_expr sigma_expr zeta_expr _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_expr (sigma_expr : nat -> expr) (tau_expr : nat -> expr)
  (s : expr) :
  subst_expr tau_expr (subst_expr sigma_expr s) =
  subst_expr (funcomp (subst_expr tau_expr) sigma_expr) s.
Proof.
exact (compSubstSubst_expr sigma_expr tau_expr _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_expr_pointwise (sigma_expr : nat -> expr)
  (tau_expr : nat -> expr) :
  pointwise_relation _ eq
    (funcomp (subst_expr tau_expr) (subst_expr sigma_expr))
    (subst_expr (funcomp (subst_expr tau_expr) sigma_expr)).
Proof.
exact (fun s =>
       compSubstSubst_expr sigma_expr tau_expr _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_expr_expr (xi : nat -> nat) (sigma : nat -> expr)
  (Eq : forall x, funcomp (EVar) xi x = sigma x) :
  forall x, funcomp (EVar) (upRen_expr_expr xi) x = up_expr_expr sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_expr shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_expr (xi_expr : nat -> nat) (sigma_expr : nat -> expr)
(Eq_expr : forall x, funcomp (EVar) xi_expr x = sigma_expr x) (s : expr)
{struct s} : ren_expr xi_expr s = subst_expr sigma_expr s :=
  match s with
  | EVar s0 => Eq_expr s0
  | EUnit => congr_EUnit
  | Chan s0 => congr_Chan (eq_refl s0)
  | Lam s0 =>
      congr_Lam
        (rinst_inst_expr (upRen_expr_expr xi_expr) (up_expr_expr sigma_expr)
           (rinstInst_up_expr_expr _ _ Eq_expr) s0)
  | App s0 s1 =>
      congr_App (rinst_inst_expr xi_expr sigma_expr Eq_expr s0)
        (rinst_inst_expr xi_expr sigma_expr Eq_expr s1)
  | Pair s0 s1 =>
      congr_Pair (rinst_inst_expr xi_expr sigma_expr Eq_expr s0)
        (rinst_inst_expr xi_expr sigma_expr Eq_expr s1)
  | LetU s0 s1 =>
      congr_LetU (rinst_inst_expr xi_expr sigma_expr Eq_expr s0)
        (rinst_inst_expr xi_expr sigma_expr Eq_expr s1)
  | LetP s0 s1 =>
      congr_LetP (rinst_inst_expr xi_expr sigma_expr Eq_expr s0)
        (rinst_inst_expr (upRen_expr_expr (upRen_expr_expr xi_expr))
           (up_expr_expr (up_expr_expr sigma_expr))
           (rinstInst_up_expr_expr _ _ (rinstInst_up_expr_expr _ _ Eq_expr))
           s1)
  | Inj s0 s1 =>
      congr_Inj (eq_refl s0) (rinst_inst_expr xi_expr sigma_expr Eq_expr s1)
  | Case s0 s1 s2 =>
      congr_Case (rinst_inst_expr xi_expr sigma_expr Eq_expr s0)
        (rinst_inst_expr (upRen_expr_expr xi_expr) (up_expr_expr sigma_expr)
           (rinstInst_up_expr_expr _ _ Eq_expr) s1)
        (rinst_inst_expr (upRen_expr_expr xi_expr) (up_expr_expr sigma_expr)
           (rinstInst_up_expr_expr _ _ Eq_expr) s2)
  | EBox s0 =>
      congr_EBox
        (rinst_inst_expr (upRen_expr_expr xi_expr) (up_expr_expr sigma_expr)
           (rinstInst_up_expr_expr _ _ Eq_expr) s0)
  | ENew => congr_ENew
  | Op s0 s1 =>
      congr_Op (eq_refl s0) (rinst_inst_expr xi_expr sigma_expr Eq_expr s1)
  end.

Lemma rinstInst'_expr (xi_expr : nat -> nat) (s : expr) :
  ren_expr xi_expr s = subst_expr (funcomp (EVar) xi_expr) s.
Proof.
exact (rinst_inst_expr xi_expr _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_expr_pointwise (xi_expr : nat -> nat) :
  pointwise_relation _ eq (ren_expr xi_expr)
    (subst_expr (funcomp (EVar) xi_expr)).
Proof.
exact (fun s => rinst_inst_expr xi_expr _ (fun n => eq_refl) s).
Qed.

Lemma instId'_expr (s : expr) : subst_expr (EVar) s = s.
Proof.
exact (idSubst_expr (EVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_expr_pointwise : pointwise_relation _ eq (subst_expr (EVar)) id.
Proof.
exact (fun s => idSubst_expr (EVar) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_expr (s : expr) : ren_expr id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_expr s) (rinstInst'_expr id s)).
Qed.

Lemma rinstId'_expr_pointwise : pointwise_relation _ eq (@ren_expr id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_expr s) (rinstInst'_expr id s)).
Qed.

Lemma varL'_expr (sigma_expr : nat -> expr) (x : nat) :
  subst_expr sigma_expr (EVar x) = sigma_expr x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_expr_pointwise (sigma_expr : nat -> expr) :
  pointwise_relation _ eq (funcomp (subst_expr sigma_expr) (EVar)) sigma_expr.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_expr (xi_expr : nat -> nat) (x : nat) :
  ren_expr xi_expr (EVar x) = EVar (xi_expr x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_expr_pointwise (xi_expr : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_expr xi_expr) (EVar))
    (funcomp (EVar) xi_expr).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_expr X Y :=
    up_expr : X -> Y.

#[global] Instance Subst_expr : (Subst1 _ _ _) := @subst_expr.

#[global] Instance Up_expr_expr : (Up_expr _ _) := @up_expr_expr.

#[global] Instance Ren_expr : (Ren1 _ _ _) := @ren_expr.

#[global]
Instance VarInstance_expr : (Var _ _) := @EVar.

Notation "s [ sigma_expr ]" := (subst_expr sigma_expr s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__expr" := up_expr (only printing)  : subst_scope.

Notation "↑__expr" := up_expr_expr (only printing)  : subst_scope.

Notation "s ⟨ xi_expr ⟩" := (ren_expr xi_expr s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := EVar ( at level 1, only printing)  : subst_scope.

Notation "x '__expr'" := (@ids _ _ VarInstance_expr x)
( at level 5, format "x __expr", only printing)  : subst_scope.

Notation "x '__expr'" := (EVar x) ( at level 5, format "x __expr")  :
subst_scope.

#[global]
Instance subst_expr_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_expr)).
Proof.
exact (fun f_expr g_expr Eq_expr s t Eq_st =>
       eq_ind s (fun t' => subst_expr f_expr s = subst_expr g_expr t')
         (ext_expr f_expr g_expr Eq_expr s) t Eq_st).
Qed.

#[global]
Instance subst_expr_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_expr)).
Proof.
exact (fun f_expr g_expr Eq_expr s => ext_expr f_expr g_expr Eq_expr s).
Qed.

#[global]
Instance ren_expr_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_expr)).
Proof.
exact (fun f_expr g_expr Eq_expr s t Eq_st =>
       eq_ind s (fun t' => ren_expr f_expr s = ren_expr g_expr t')
         (extRen_expr f_expr g_expr Eq_expr s) t Eq_st).
Qed.

#[global]
Instance ren_expr_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_expr)).
Proof.
exact (fun f_expr g_expr Eq_expr s => extRen_expr f_expr g_expr Eq_expr s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_expr, Var, ids, Ren_expr, Ren1, ren1,
                      Up_expr_expr, Up_expr, up_expr, Subst_expr, Subst1,
                      subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_expr, Var, ids,
                                            Ren_expr, Ren1, ren1,
                                            Up_expr_expr, Up_expr, up_expr,
                                            Subst_expr, Subst1, subst1 
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_expr_pointwise
                 | progress setoid_rewrite substSubst_expr
                 | progress setoid_rewrite substRen_expr_pointwise
                 | progress setoid_rewrite substRen_expr
                 | progress setoid_rewrite renSubst_expr_pointwise
                 | progress setoid_rewrite renSubst_expr
                 | progress setoid_rewrite renRen'_expr_pointwise
                 | progress setoid_rewrite renRen_expr
                 | progress setoid_rewrite varLRen'_expr_pointwise
                 | progress setoid_rewrite varLRen'_expr
                 | progress setoid_rewrite varL'_expr_pointwise
                 | progress setoid_rewrite varL'_expr
                 | progress setoid_rewrite rinstId'_expr_pointwise
                 | progress setoid_rewrite rinstId'_expr
                 | progress setoid_rewrite instId'_expr_pointwise
                 | progress setoid_rewrite instId'_expr
                 | progress unfold up_expr_expr, upRen_expr_expr, up_ren
                 | progress cbn[subst_expr ren_expr]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_expr, Var, ids, Ren_expr, Ren1, ren1,
                  Up_expr_expr, Up_expr, up_expr, Subst_expr, Subst1, subst1
                  in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_expr_pointwise;
                  try setoid_rewrite rinstInst'_expr.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_expr_pointwise;
                  try setoid_rewrite_left rinstInst'_expr.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_expr: rewrite.

#[global] Hint Opaque ren_expr: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

