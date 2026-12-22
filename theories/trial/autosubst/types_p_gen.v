From GV.trial.autosubst Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require types.Points.
Definition fuel : Type := option nat.
Definition tix : Type := (fuel * fuel)%type.
Definition point : Type := GV.types.Points.point.
Definition ubound : Type := GV.types.Points.ubound.
Definition lbound : Type := GV.types.Points.lbound.
Definition bcs : Type := GV.types.Points.bcs.

Module Core.

Inductive ty : Type :=
  | TUnit : ty
  | TLolli : ubound -> lbound -> fuel -> ty -> ty -> fuel -> ty
  | TProd : ty -> ty -> ty
  | TSum : ty -> ty -> ty
  | TBox : option (point) -> fuel -> ty -> ty
  | TSess : sty -> point -> fuel -> tix -> ty
  | TExP : nat -> ty -> ty
  | TAllP : nat -> ty -> ty
  | TAllS : ty -> ty
  | TImp : lbound -> bcs -> ty -> fuel -> ty
  | TAnd : lbound -> bcs -> ty -> ty
with sty : Type :=
  | SVar : nat -> sty
  | SRcv : nat -> ty -> sty
  | SSnd : nat -> ty -> sty
  | SEnd : sty
  | SMu : sty -> sty
  | SSkip : sty
  | SSeq : sty -> sty -> sty
  | SPlus : sty -> sty -> sty
  | SWith : sty -> sty -> sty.

Lemma congr_TUnit : TUnit = TUnit.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TLolli {s0 : ubound} {s1 : lbound} {s2 : fuel} {s3 : ty}
  {s4 : ty} {s5 : fuel} {t0 : ubound} {t1 : lbound} {t2 : fuel} {t3 : ty}
  {t4 : ty} {t5 : fuel} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2)
  (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  TLolli s0 s1 s2 s3 s4 s5 = TLolli t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans
                     (eq_trans eq_refl
                        (ap (fun x => TLolli x s1 s2 s3 s4 s5) H0))
                     (ap (fun x => TLolli t0 x s2 s3 s4 s5) H1))
                  (ap (fun x => TLolli t0 t1 x s3 s4 s5) H2))
               (ap (fun x => TLolli t0 t1 t2 x s4 s5) H3))
            (ap (fun x => TLolli t0 t1 t2 t3 x s5) H4))
         (ap (fun x => TLolli t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_TProd {s0 : ty} {s1 : ty} {t0 : ty} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TProd s0 s1 = TProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TProd x s1) H0))
         (ap (fun x => TProd t0 x) H1)).
Qed.

Lemma congr_TSum {s0 : ty} {s1 : ty} {t0 : ty} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TSum s0 s1 = TSum t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TSum x s1) H0))
         (ap (fun x => TSum t0 x) H1)).
Qed.

Lemma congr_TBox {s0 : option (point)} {s1 : fuel} {s2 : ty}
  {t0 : option (point)} {t1 : fuel} {t2 : ty} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) : TBox s0 s1 s2 = TBox t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => TBox x s1 s2) H0))
            (ap (fun x => TBox t0 x s2) H1))
         (ap (fun x => TBox t0 t1 x) H2)).
Qed.

Lemma congr_TSess {s0 : sty} {s1 : point} {s2 : fuel} {s3 : tix} {t0 : sty}
  {t1 : point} {t2 : fuel} {t3 : tix} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : TSess s0 s1 s2 s3 = TSess t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => TSess x s1 s2 s3) H0))
               (ap (fun x => TSess t0 x s2 s3) H1))
            (ap (fun x => TSess t0 t1 x s3) H2))
         (ap (fun x => TSess t0 t1 t2 x) H3)).
Qed.

Lemma congr_TExP {s0 : nat} {s1 : ty} {t0 : nat} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TExP s0 s1 = TExP t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TExP x s1) H0))
         (ap (fun x => TExP t0 x) H1)).
Qed.

Lemma congr_TAllP {s0 : nat} {s1 : ty} {t0 : nat} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TAllP s0 s1 = TAllP t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TAllP x s1) H0))
         (ap (fun x => TAllP t0 x) H1)).
Qed.

Lemma congr_TAllS {s0 : ty} {t0 : ty} (H0 : s0 = t0) : TAllS s0 = TAllS t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllS x) H0)).
Qed.

Lemma congr_TImp {s0 : lbound} {s1 : bcs} {s2 : ty} {s3 : fuel} {t0 : lbound}
  {t1 : bcs} {t2 : ty} {t3 : fuel} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : TImp s0 s1 s2 s3 = TImp t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => TImp x s1 s2 s3) H0))
               (ap (fun x => TImp t0 x s2 s3) H1))
            (ap (fun x => TImp t0 t1 x s3) H2))
         (ap (fun x => TImp t0 t1 t2 x) H3)).
Qed.

Lemma congr_TAnd {s0 : lbound} {s1 : bcs} {s2 : ty} {t0 : lbound} {t1 : bcs}
  {t2 : ty} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  TAnd s0 s1 s2 = TAnd t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => TAnd x s1 s2) H0))
            (ap (fun x => TAnd t0 x s2) H1))
         (ap (fun x => TAnd t0 t1 x) H2)).
Qed.

Lemma congr_SRcv {s0 : nat} {s1 : ty} {t0 : nat} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : SRcv s0 s1 = SRcv t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SRcv x s1) H0))
         (ap (fun x => SRcv t0 x) H1)).
Qed.

Lemma congr_SSnd {s0 : nat} {s1 : ty} {t0 : nat} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : SSnd s0 s1 = SSnd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SSnd x s1) H0))
         (ap (fun x => SSnd t0 x) H1)).
Qed.

Lemma congr_SEnd : SEnd = SEnd.
Proof.
exact (eq_refl).
Qed.

Lemma congr_SMu {s0 : sty} {t0 : sty} (H0 : s0 = t0) : SMu s0 = SMu t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SMu x) H0)).
Qed.

Lemma congr_SSkip : SSkip = SSkip.
Proof.
exact (eq_refl).
Qed.

Lemma congr_SSeq {s0 : sty} {s1 : sty} {t0 : sty} {t1 : sty} (H0 : s0 = t0)
  (H1 : s1 = t1) : SSeq s0 s1 = SSeq t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SSeq x s1) H0))
         (ap (fun x => SSeq t0 x) H1)).
Qed.

Lemma congr_SPlus {s0 : sty} {s1 : sty} {t0 : sty} {t1 : sty} (H0 : s0 = t0)
  (H1 : s1 = t1) : SPlus s0 s1 = SPlus t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SPlus x s1) H0))
         (ap (fun x => SPlus t0 x) H1)).
Qed.

Lemma congr_SWith {s0 : sty} {s1 : sty} {t0 : sty} {t1 : sty} (H0 : s0 = t0)
  (H1 : s1 = t1) : SWith s0 s1 = SWith t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SWith x s1) H0))
         (ap (fun x => SWith t0 x) H1)).
Qed.

Lemma upRen_sty_sty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_ty (xi_sty : nat -> nat) (s : ty) {struct s} : ty :=
  match s with
  | TUnit => TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      TLolli s0 s1 s2 (ren_ty xi_sty s3) (ren_ty xi_sty s4) s5
  | TProd s0 s1 => TProd (ren_ty xi_sty s0) (ren_ty xi_sty s1)
  | TSum s0 s1 => TSum (ren_ty xi_sty s0) (ren_ty xi_sty s1)
  | TBox s0 s1 s2 => TBox (option_map (fun x => x) s0) s1 (ren_ty xi_sty s2)
  | TSess s0 s1 s2 s3 => TSess (ren_sty xi_sty s0) s1 s2 s3
  | TExP s0 s1 => TExP s0 (ren_ty xi_sty s1)
  | TAllP s0 s1 => TAllP s0 (ren_ty xi_sty s1)
  | TAllS s0 => TAllS (ren_ty (upRen_sty_sty (upRen_sty_sty xi_sty)) s0)
  | TImp s0 s1 s2 s3 => TImp s0 s1 (ren_ty xi_sty s2) s3
  | TAnd s0 s1 s2 => TAnd s0 s1 (ren_ty xi_sty s2)
  end
with ren_sty (xi_sty : nat -> nat) (s : sty) {struct s} : sty :=
  match s with
  | SVar s0 => SVar (xi_sty s0)
  | SRcv s0 s1 => SRcv s0 (ren_ty xi_sty s1)
  | SSnd s0 s1 => SSnd s0 (ren_ty xi_sty s1)
  | SEnd => SEnd
  | SMu s0 => SMu (ren_sty (upRen_sty_sty (upRen_sty_sty xi_sty)) s0)
  | SSkip => SSkip
  | SSeq s0 s1 => SSeq (ren_sty xi_sty s0) (ren_sty xi_sty s1)
  | SPlus s0 s1 => SPlus (ren_sty xi_sty s0) (ren_sty xi_sty s1)
  | SWith s0 s1 => SWith (ren_sty xi_sty s0) (ren_sty xi_sty s1)
  end.

Lemma up_sty_sty (sigma : nat -> sty) : nat -> sty.
Proof.
exact (scons (SVar var_zero) (funcomp (ren_sty shift) sigma)).
Defined.

Fixpoint subst_ty (sigma_sty : nat -> sty) (s : ty) {struct s} : ty :=
  match s with
  | TUnit => TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      TLolli s0 s1 s2 (subst_ty sigma_sty s3) (subst_ty sigma_sty s4) s5
  | TProd s0 s1 => TProd (subst_ty sigma_sty s0) (subst_ty sigma_sty s1)
  | TSum s0 s1 => TSum (subst_ty sigma_sty s0) (subst_ty sigma_sty s1)
  | TBox s0 s1 s2 =>
      TBox (option_map (fun x => x) s0) s1 (subst_ty sigma_sty s2)
  | TSess s0 s1 s2 s3 => TSess (subst_sty sigma_sty s0) s1 s2 s3
  | TExP s0 s1 => TExP s0 (subst_ty sigma_sty s1)
  | TAllP s0 s1 => TAllP s0 (subst_ty sigma_sty s1)
  | TAllS s0 => TAllS (subst_ty (up_sty_sty (up_sty_sty sigma_sty)) s0)
  | TImp s0 s1 s2 s3 => TImp s0 s1 (subst_ty sigma_sty s2) s3
  | TAnd s0 s1 s2 => TAnd s0 s1 (subst_ty sigma_sty s2)
  end
with subst_sty (sigma_sty : nat -> sty) (s : sty) {struct s} : sty :=
  match s with
  | SVar s0 => sigma_sty s0
  | SRcv s0 s1 => SRcv s0 (subst_ty sigma_sty s1)
  | SSnd s0 s1 => SSnd s0 (subst_ty sigma_sty s1)
  | SEnd => SEnd
  | SMu s0 => SMu (subst_sty (up_sty_sty (up_sty_sty sigma_sty)) s0)
  | SSkip => SSkip
  | SSeq s0 s1 => SSeq (subst_sty sigma_sty s0) (subst_sty sigma_sty s1)
  | SPlus s0 s1 => SPlus (subst_sty sigma_sty s0) (subst_sty sigma_sty s1)
  | SWith s0 s1 => SWith (subst_sty sigma_sty s0) (subst_sty sigma_sty s1)
  end.

Lemma upId_sty_sty (sigma : nat -> sty) (Eq : forall x, sigma x = SVar x) :
  forall x, up_sty_sty sigma x = SVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_ty (sigma_sty : nat -> sty)
(Eq_sty : forall x, sigma_sty x = SVar x) (s : ty) {struct s} :
subst_ty sigma_sty s = s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (idSubst_ty sigma_sty Eq_sty s3) (idSubst_ty sigma_sty Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (idSubst_ty sigma_sty Eq_sty s0)
        (idSubst_ty sigma_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (idSubst_ty sigma_sty Eq_sty s0)
        (idSubst_ty sigma_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_id (fun x => eq_refl x) s0) (eq_refl s1)
        (idSubst_ty sigma_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (idSubst_sty sigma_sty Eq_sty s0) (eq_refl s1) (eq_refl s2)
        (eq_refl s3)
  | TExP s0 s1 => congr_TExP (eq_refl s0) (idSubst_ty sigma_sty Eq_sty s1)
  | TAllP s0 s1 => congr_TAllP (eq_refl s0) (idSubst_ty sigma_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (idSubst_ty (up_sty_sty (up_sty_sty sigma_sty))
           (upId_sty_sty _ (upId_sty_sty _ Eq_sty)) s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1) (idSubst_ty sigma_sty Eq_sty s2)
        (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1) (idSubst_ty sigma_sty Eq_sty s2)
  end
with idSubst_sty (sigma_sty : nat -> sty)
(Eq_sty : forall x, sigma_sty x = SVar x) (s : sty) {struct s} :
subst_sty sigma_sty s = s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 => congr_SRcv (eq_refl s0) (idSubst_ty sigma_sty Eq_sty s1)
  | SSnd s0 s1 => congr_SSnd (eq_refl s0) (idSubst_ty sigma_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (idSubst_sty (up_sty_sty (up_sty_sty sigma_sty))
           (upId_sty_sty _ (upId_sty_sty _ Eq_sty)) s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (idSubst_sty sigma_sty Eq_sty s0)
        (idSubst_sty sigma_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (idSubst_sty sigma_sty Eq_sty s0)
        (idSubst_sty sigma_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (idSubst_sty sigma_sty Eq_sty s0)
        (idSubst_sty sigma_sty Eq_sty s1)
  end.

Lemma upExtRen_sty_sty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_sty_sty xi x = upRen_sty_sty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_ty (xi_sty : nat -> nat) (zeta_sty : nat -> nat)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : ty) {struct s} :
ren_ty xi_sty s = ren_ty zeta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (extRen_ty xi_sty zeta_sty Eq_sty s3)
        (extRen_ty xi_sty zeta_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (extRen_ty xi_sty zeta_sty Eq_sty s0)
        (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (extRen_ty xi_sty zeta_sty Eq_sty s0)
        (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (fun x => eq_refl x) s0) (eq_refl s1)
        (extRen_ty xi_sty zeta_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (extRen_sty xi_sty zeta_sty Eq_sty s0) (eq_refl s1)
        (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0) (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0) (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (extRen_ty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (upExtRen_sty_sty _ _ (upExtRen_sty_sty _ _ Eq_sty)) s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (extRen_ty xi_sty zeta_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (extRen_ty xi_sty zeta_sty Eq_sty s2)
  end
with extRen_sty (xi_sty : nat -> nat) (zeta_sty : nat -> nat)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : sty) {struct s} :
ren_sty xi_sty s = ren_sty zeta_sty s :=
  match s with
  | SVar s0 => ap (SVar) (Eq_sty s0)
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0) (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0) (extRen_ty xi_sty zeta_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (extRen_sty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (upExtRen_sty_sty _ _ (upExtRen_sty_sty _ _ Eq_sty)) s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (extRen_sty xi_sty zeta_sty Eq_sty s0)
        (extRen_sty xi_sty zeta_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (extRen_sty xi_sty zeta_sty Eq_sty s0)
        (extRen_sty xi_sty zeta_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (extRen_sty xi_sty zeta_sty Eq_sty s0)
        (extRen_sty xi_sty zeta_sty Eq_sty s1)
  end.

Lemma upExt_sty_sty (sigma : nat -> sty) (tau : nat -> sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_sty_sty sigma x = up_sty_sty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_ty (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : ty) {struct s} :
subst_ty sigma_sty s = subst_ty tau_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (ext_ty sigma_sty tau_sty Eq_sty s3)
        (ext_ty sigma_sty tau_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (ext_ty sigma_sty tau_sty Eq_sty s0)
        (ext_ty sigma_sty tau_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (ext_ty sigma_sty tau_sty Eq_sty s0)
        (ext_ty sigma_sty tau_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (fun x => eq_refl x) s0) (eq_refl s1)
        (ext_ty sigma_sty tau_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (ext_sty sigma_sty tau_sty Eq_sty s0) (eq_refl s1)
        (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0) (ext_ty sigma_sty tau_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0) (ext_ty sigma_sty tau_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (ext_ty (up_sty_sty (up_sty_sty sigma_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (upExt_sty_sty _ _ (upExt_sty_sty _ _ Eq_sty)) s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (ext_ty sigma_sty tau_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (ext_ty sigma_sty tau_sty Eq_sty s2)
  end
with ext_sty (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : sty) {struct s} :
subst_sty sigma_sty s = subst_sty tau_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0) (ext_ty sigma_sty tau_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0) (ext_ty sigma_sty tau_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (ext_sty (up_sty_sty (up_sty_sty sigma_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (upExt_sty_sty _ _ (upExt_sty_sty _ _ Eq_sty)) s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (ext_sty sigma_sty tau_sty Eq_sty s0)
        (ext_sty sigma_sty tau_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (ext_sty sigma_sty tau_sty Eq_sty s0)
        (ext_sty sigma_sty tau_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (ext_sty sigma_sty tau_sty Eq_sty s0)
        (ext_sty sigma_sty tau_sty Eq_sty s1)
  end.

Lemma up_ren_ren_sty_sty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_sty_sty zeta) (upRen_sty_sty xi) x = upRen_sty_sty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_ty (xi_sty : nat -> nat) (zeta_sty : nat -> nat)
(rho_sty : nat -> nat)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x) (s : ty) {struct
 s} :
ren_ty zeta_sty (ren_ty xi_sty s) = ren_ty rho_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s3)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_comp (fun x => eq_refl x) s0) (eq_refl s1)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s0)
        (eq_refl s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (compRenRen_ty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (upRen_sty_sty (upRen_sty_sty rho_sty))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_sty)) s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s2)
  end
with compRenRen_sty (xi_sty : nat -> nat) (zeta_sty : nat -> nat)
(rho_sty : nat -> nat)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x) (s : sty) {struct
 s} :
ren_sty zeta_sty (ren_sty xi_sty s) = ren_sty rho_sty s :=
  match s with
  | SVar s0 => ap (SVar) (Eq_sty s0)
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0)
        (compRenRen_ty xi_sty zeta_sty rho_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compRenRen_sty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (upRen_sty_sty (upRen_sty_sty rho_sty))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_sty)) s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s0)
        (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s0)
        (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s0)
        (compRenRen_sty xi_sty zeta_sty rho_sty Eq_sty s1)
  end.

Lemma up_ren_subst_sty_sty (xi : nat -> nat) (tau : nat -> sty)
  (theta : nat -> sty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_sty_sty tau) (upRen_sty_sty xi) x = up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_ty (xi_sty : nat -> nat) (tau_sty : nat -> sty)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x) (s : ty) {struct
 s} :
subst_ty tau_sty (ren_ty xi_sty s) = subst_ty theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s3)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_comp (fun x => eq_refl x) s0) (eq_refl s1)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s0)
        (eq_refl s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (compRenSubst_ty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_ren_subst_sty_sty _ _ _ (up_ren_subst_sty_sty _ _ _ Eq_sty))
           s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s2)
  end
with compRenSubst_sty (xi_sty : nat -> nat) (tau_sty : nat -> sty)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x) (s : sty) {struct
 s} :
subst_sty tau_sty (ren_sty xi_sty s) = subst_sty theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0)
        (compRenSubst_ty xi_sty tau_sty theta_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compRenSubst_sty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_ren_subst_sty_sty _ _ _ (up_ren_subst_sty_sty _ _ _ Eq_sty))
           s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s0)
        (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s0)
        (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s0)
        (compRenSubst_sty xi_sty tau_sty theta_sty Eq_sty s1)
  end.

Lemma up_subst_ren_sty_sty (sigma : nat -> sty) (zeta_sty : nat -> nat)
  (theta : nat -> sty)
  (Eq : forall x, funcomp (ren_sty zeta_sty) sigma x = theta x) :
  forall x,
  funcomp (ren_sty (upRen_sty_sty zeta_sty)) (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_sty shift (upRen_sty_sty zeta_sty)
                (funcomp shift zeta_sty) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_sty zeta_sty shift (funcomp shift zeta_sty)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_sty shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_ty (sigma_sty : nat -> sty) (zeta_sty : nat -> nat)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp (ren_sty zeta_sty) sigma_sty x = theta_sty x)
(s : ty) {struct s} :
ren_ty zeta_sty (subst_ty sigma_sty s) = subst_ty theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s3)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_comp (fun x => eq_refl x) s0) (eq_refl s1)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (eq_refl s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (compSubstRen_ty (up_sty_sty (up_sty_sty sigma_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_subst_ren_sty_sty _ _ _ (up_subst_ren_sty_sty _ _ _ Eq_sty))
           s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s2)
  end
with compSubstRen_sty (sigma_sty : nat -> sty) (zeta_sty : nat -> nat)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp (ren_sty zeta_sty) sigma_sty x = theta_sty x)
(s : sty) {struct s} :
ren_sty zeta_sty (subst_sty sigma_sty s) = subst_sty theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0)
        (compSubstRen_ty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compSubstRen_sty (up_sty_sty (up_sty_sty sigma_sty))
           (upRen_sty_sty (upRen_sty_sty zeta_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_subst_ren_sty_sty _ _ _ (up_subst_ren_sty_sty _ _ _ Eq_sty))
           s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s0)
        (compSubstRen_sty sigma_sty zeta_sty theta_sty Eq_sty s1)
  end.

Lemma up_subst_subst_sty_sty (sigma : nat -> sty) (tau_sty : nat -> sty)
  (theta : nat -> sty)
  (Eq : forall x, funcomp (subst_sty tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_sty_sty tau_sty)) (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_sty shift (up_sty_sty tau_sty)
                (funcomp (up_sty_sty tau_sty) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_sty tau_sty shift
                      (funcomp (ren_sty shift) tau_sty) (fun x => eq_refl)
                      (sigma n')))
                (ap (ren_sty shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_ty (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp (subst_sty tau_sty) sigma_sty x = theta_sty x)
(s : ty) {struct s} :
subst_ty tau_sty (subst_ty sigma_sty s) = subst_ty theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s3)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_comp (fun x => eq_refl x) s0) (eq_refl s1)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s0)
        (eq_refl s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (compSubstSubst_ty (up_sty_sty (up_sty_sty sigma_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_subst_subst_sty_sty _ _ _
              (up_subst_subst_sty_sty _ _ _ Eq_sty))
           s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s2)
        (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s2)
  end
with compSubstSubst_sty (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
(theta_sty : nat -> sty)
(Eq_sty : forall x, funcomp (subst_sty tau_sty) sigma_sty x = theta_sty x)
(s : sty) {struct s} :
subst_sty tau_sty (subst_sty sigma_sty s) = subst_sty theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0)
        (compSubstSubst_ty sigma_sty tau_sty theta_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compSubstSubst_sty (up_sty_sty (up_sty_sty sigma_sty))
           (up_sty_sty (up_sty_sty tau_sty))
           (up_sty_sty (up_sty_sty theta_sty))
           (up_subst_subst_sty_sty _ _ _
              (up_subst_subst_sty_sty _ _ _ Eq_sty))
           s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s0)
        (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s0)
        (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s0)
        (compSubstSubst_sty sigma_sty tau_sty theta_sty Eq_sty s1)
  end.

Lemma renRen_ty (xi_sty : nat -> nat) (zeta_sty : nat -> nat) (s : ty) :
  ren_ty zeta_sty (ren_ty xi_sty s) = ren_ty (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_ty xi_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_ty_pointwise (xi_sty : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ty zeta_sty) (ren_ty xi_sty))
    (ren_ty (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s => compRenRen_ty xi_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma renRen_sty (xi_sty : nat -> nat) (zeta_sty : nat -> nat) (s : sty) :
  ren_sty zeta_sty (ren_sty xi_sty s) = ren_sty (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_sty xi_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_sty_pointwise (xi_sty : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_sty zeta_sty) (ren_sty xi_sty))
    (ren_sty (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s => compRenRen_sty xi_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty (xi_sty : nat -> nat) (tau_sty : nat -> sty) (s : ty) :
  subst_ty tau_sty (ren_ty xi_sty s) = subst_ty (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_ty xi_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty_pointwise (xi_sty : nat -> nat) (tau_sty : nat -> sty) :
  pointwise_relation _ eq (funcomp (subst_ty tau_sty) (ren_ty xi_sty))
    (subst_ty (funcomp tau_sty xi_sty)).
Proof.
exact (fun s => compRenSubst_ty xi_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty (xi_sty : nat -> nat) (tau_sty : nat -> sty) (s : sty) :
  subst_sty tau_sty (ren_sty xi_sty s) = subst_sty (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_sty xi_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty_pointwise (xi_sty : nat -> nat) (tau_sty : nat -> sty) :
  pointwise_relation _ eq (funcomp (subst_sty tau_sty) (ren_sty xi_sty))
    (subst_sty (funcomp tau_sty xi_sty)).
Proof.
exact (fun s => compRenSubst_sty xi_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ty (sigma_sty : nat -> sty) (zeta_sty : nat -> nat) (s : ty) :
  ren_ty zeta_sty (subst_ty sigma_sty s) =
  subst_ty (funcomp (ren_sty zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_ty sigma_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ty_pointwise (sigma_sty : nat -> sty) (zeta_sty : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_ty zeta_sty) (subst_ty sigma_sty))
    (subst_ty (funcomp (ren_sty zeta_sty) sigma_sty)).
Proof.
exact (fun s => compSubstRen_ty sigma_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_sty (sigma_sty : nat -> sty) (zeta_sty : nat -> nat) (s : sty)
  :
  ren_sty zeta_sty (subst_sty sigma_sty s) =
  subst_sty (funcomp (ren_sty zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_sty sigma_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_sty_pointwise (sigma_sty : nat -> sty) (zeta_sty : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_sty zeta_sty) (subst_sty sigma_sty))
    (subst_sty (funcomp (ren_sty zeta_sty) sigma_sty)).
Proof.
exact (fun s => compSubstRen_sty sigma_sty zeta_sty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty (sigma_sty : nat -> sty) (tau_sty : nat -> sty) (s : ty)
  :
  subst_ty tau_sty (subst_ty sigma_sty s) =
  subst_ty (funcomp (subst_sty tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_ty sigma_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty_pointwise (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
  :
  pointwise_relation _ eq (funcomp (subst_ty tau_sty) (subst_ty sigma_sty))
    (subst_ty (funcomp (subst_sty tau_sty) sigma_sty)).
Proof.
exact (fun s => compSubstSubst_ty sigma_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty (sigma_sty : nat -> sty) (tau_sty : nat -> sty)
  (s : sty) :
  subst_sty tau_sty (subst_sty sigma_sty s) =
  subst_sty (funcomp (subst_sty tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_sty sigma_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty_pointwise (sigma_sty : nat -> sty)
  (tau_sty : nat -> sty) :
  pointwise_relation _ eq (funcomp (subst_sty tau_sty) (subst_sty sigma_sty))
    (subst_sty (funcomp (subst_sty tau_sty) sigma_sty)).
Proof.
exact (fun s => compSubstSubst_sty sigma_sty tau_sty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_sty_sty (xi : nat -> nat) (sigma : nat -> sty)
  (Eq : forall x, funcomp (SVar) xi x = sigma x) :
  forall x, funcomp (SVar) (upRen_sty_sty xi) x = up_sty_sty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_ty (xi_sty : nat -> nat) (sigma_sty : nat -> sty)
(Eq_sty : forall x, funcomp (SVar) xi_sty x = sigma_sty x) (s : ty) {struct
 s} :
ren_ty xi_sty s = subst_ty sigma_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (eq_refl s0) (eq_refl s1) (eq_refl s2)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s3)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (rinst_inst_ty xi_sty sigma_sty Eq_sty s0)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (rinst_inst_ty xi_sty sigma_sty Eq_sty s0)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (fun x => eq_refl x) s0) (eq_refl s1)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (rinst_inst_sty xi_sty sigma_sty Eq_sty s0) (eq_refl s1)
        (eq_refl s2) (eq_refl s3)
  | TExP s0 s1 =>
      congr_TExP (eq_refl s0) (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | TAllP s0 s1 =>
      congr_TAllP (eq_refl s0) (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | TAllS s0 =>
      congr_TAllS
        (rinst_inst_ty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (up_sty_sty (up_sty_sty sigma_sty))
           (rinstInst_up_sty_sty _ _ (rinstInst_up_sty_sty _ _ Eq_sty)) s0)
  | TImp s0 s1 s2 s3 =>
      congr_TImp (eq_refl s0) (eq_refl s1)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s2) (eq_refl s3)
  | TAnd s0 s1 s2 =>
      congr_TAnd (eq_refl s0) (eq_refl s1)
        (rinst_inst_ty xi_sty sigma_sty Eq_sty s2)
  end
with rinst_inst_sty (xi_sty : nat -> nat) (sigma_sty : nat -> sty)
(Eq_sty : forall x, funcomp (SVar) xi_sty x = sigma_sty x) (s : sty) {struct
 s} :
ren_sty xi_sty s = subst_sty sigma_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 s1 =>
      congr_SRcv (eq_refl s0) (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | SSnd s0 s1 =>
      congr_SSnd (eq_refl s0) (rinst_inst_ty xi_sty sigma_sty Eq_sty s1)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (rinst_inst_sty (upRen_sty_sty (upRen_sty_sty xi_sty))
           (up_sty_sty (up_sty_sty sigma_sty))
           (rinstInst_up_sty_sty _ _ (rinstInst_up_sty_sty _ _ Eq_sty)) s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (rinst_inst_sty xi_sty sigma_sty Eq_sty s0)
        (rinst_inst_sty xi_sty sigma_sty Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (rinst_inst_sty xi_sty sigma_sty Eq_sty s0)
        (rinst_inst_sty xi_sty sigma_sty Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (rinst_inst_sty xi_sty sigma_sty Eq_sty s0)
        (rinst_inst_sty xi_sty sigma_sty Eq_sty s1)
  end.

Lemma rinstInst'_ty (xi_sty : nat -> nat) (s : ty) :
  ren_ty xi_sty s = subst_ty (funcomp (SVar) xi_sty) s.
Proof.
exact (rinst_inst_ty xi_sty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ty_pointwise (xi_sty : nat -> nat) :
  pointwise_relation _ eq (ren_ty xi_sty) (subst_ty (funcomp (SVar) xi_sty)).
Proof.
exact (fun s => rinst_inst_ty xi_sty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_sty (xi_sty : nat -> nat) (s : sty) :
  ren_sty xi_sty s = subst_sty (funcomp (SVar) xi_sty) s.
Proof.
exact (rinst_inst_sty xi_sty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_sty_pointwise (xi_sty : nat -> nat) :
  pointwise_relation _ eq (ren_sty xi_sty)
    (subst_sty (funcomp (SVar) xi_sty)).
Proof.
exact (fun s => rinst_inst_sty xi_sty _ (fun n => eq_refl) s).
Qed.

Lemma instId'_ty (s : ty) : subst_ty (SVar) s = s.
Proof.
exact (idSubst_ty (SVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_ty_pointwise : pointwise_relation _ eq (subst_ty (SVar)) id.
Proof.
exact (fun s => idSubst_ty (SVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_sty (s : sty) : subst_sty (SVar) s = s.
Proof.
exact (idSubst_sty (SVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_sty_pointwise : pointwise_relation _ eq (subst_sty (SVar)) id.
Proof.
exact (fun s => idSubst_sty (SVar) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ty (s : ty) : ren_ty id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id s)).
Qed.

Lemma rinstId'_ty_pointwise : pointwise_relation _ eq (@ren_ty id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id s)).
Qed.

Lemma rinstId'_sty (s : sty) : ren_sty id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id s)).
Qed.

Lemma rinstId'_sty_pointwise : pointwise_relation _ eq (@ren_sty id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id s)).
Qed.

Lemma varL'_sty (sigma_sty : nat -> sty) (x : nat) :
  subst_sty sigma_sty (SVar x) = sigma_sty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_sty_pointwise (sigma_sty : nat -> sty) :
  pointwise_relation _ eq (funcomp (subst_sty sigma_sty) (SVar)) sigma_sty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_sty (xi_sty : nat -> nat) (x : nat) :
  ren_sty xi_sty (SVar x) = SVar (xi_sty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_sty_pointwise (xi_sty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_sty xi_sty) (SVar))
    (funcomp (SVar) xi_sty).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_sty X Y :=
    up_sty : X -> Y.

Class Up_ty X Y :=
    up_ty : X -> Y.

#[global] Instance Subst_sty : (Subst1 _ _ _) := @subst_sty.

#[global] Instance Subst_ty : (Subst1 _ _ _) := @subst_ty.

#[global] Instance Up_sty_sty : (Up_sty _ _) := @up_sty_sty.

#[global] Instance Ren_sty : (Ren1 _ _ _) := @ren_sty.

#[global] Instance Ren_ty : (Ren1 _ _ _) := @ren_ty.

#[global]
Instance VarInstance_sty : (Var _ _) := @SVar.

Notation "s [ sigma_sty ]" := (subst_sty sigma_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__sty" := up_sty (only printing)  : subst_scope.

Notation "s [ sigma_sty ]" := (subst_ty sigma_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ty" := up_ty (only printing)  : subst_scope.

Notation "↑__sty" := up_sty_sty (only printing)  : subst_scope.

Notation "s ⟨ xi_sty ⟩" := (ren_sty xi_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_sty ⟩" := (ren_ty xi_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := SVar ( at level 1, only printing)  : subst_scope.

Notation "x '__sty'" := (@ids _ _ VarInstance_sty x)
( at level 5, format "x __sty", only printing)  : subst_scope.

Notation "x '__sty'" := (SVar x) ( at level 5, format "x __sty")  :
subst_scope.

#[global]
Instance subst_sty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_sty)).
Proof.
exact (fun f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_sty f_sty s = subst_sty g_sty t')
         (ext_sty f_sty g_sty Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_sty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_sty)).
Proof.
exact (fun f_sty g_sty Eq_sty s => ext_sty f_sty g_sty Eq_sty s).
Qed.

#[global]
Instance subst_ty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_ty)).
Proof.
exact (fun f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_ty f_sty s = subst_ty g_sty t')
         (ext_ty f_sty g_sty Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_ty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_ty)).
Proof.
exact (fun f_sty g_sty Eq_sty s => ext_ty f_sty g_sty Eq_sty s).
Qed.

#[global]
Instance ren_sty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_sty)).
Proof.
exact (fun f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_sty f_sty s = ren_sty g_sty t')
         (extRen_sty f_sty g_sty Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_sty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_sty)).
Proof.
exact (fun f_sty g_sty Eq_sty s => extRen_sty f_sty g_sty Eq_sty s).
Qed.

#[global]
Instance ren_ty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_ty)).
Proof.
exact (fun f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_ty f_sty s = ren_ty g_sty t')
         (extRen_ty f_sty g_sty Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_ty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_ty)).
Proof.
exact (fun f_sty g_sty Eq_sty s => extRen_ty f_sty g_sty Eq_sty s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_sty, Var, ids, Ren_ty, Ren1, ren1,
                      Ren_sty, Ren1, ren1, Up_sty_sty, Up_sty, up_sty,
                      Subst_ty, Subst1, subst1, Subst_sty, Subst1, subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_sty, Var, ids,
                                            Ren_ty, Ren1, ren1, Ren_sty,
                                            Ren1, ren1, Up_sty_sty, Up_sty,
                                            up_sty, Subst_ty, Subst1, subst1,
                                            Subst_sty, Subst1, subst1 
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_sty_pointwise
                 | progress setoid_rewrite substSubst_sty
                 | progress setoid_rewrite substSubst_ty_pointwise
                 | progress setoid_rewrite substSubst_ty
                 | progress setoid_rewrite substRen_sty_pointwise
                 | progress setoid_rewrite substRen_sty
                 | progress setoid_rewrite substRen_ty_pointwise
                 | progress setoid_rewrite substRen_ty
                 | progress setoid_rewrite renSubst_sty_pointwise
                 | progress setoid_rewrite renSubst_sty
                 | progress setoid_rewrite renSubst_ty_pointwise
                 | progress setoid_rewrite renSubst_ty
                 | progress setoid_rewrite renRen'_sty_pointwise
                 | progress setoid_rewrite renRen_sty
                 | progress setoid_rewrite renRen'_ty_pointwise
                 | progress setoid_rewrite renRen_ty
                 | progress setoid_rewrite varLRen'_sty_pointwise
                 | progress setoid_rewrite varLRen'_sty
                 | progress setoid_rewrite varL'_sty_pointwise
                 | progress setoid_rewrite varL'_sty
                 | progress setoid_rewrite rinstId'_sty_pointwise
                 | progress setoid_rewrite rinstId'_sty
                 | progress setoid_rewrite rinstId'_ty_pointwise
                 | progress setoid_rewrite rinstId'_ty
                 | progress setoid_rewrite instId'_sty_pointwise
                 | progress setoid_rewrite instId'_sty
                 | progress setoid_rewrite instId'_ty_pointwise
                 | progress setoid_rewrite instId'_ty
                 | progress unfold up_sty_sty, upRen_sty_sty, up_ren
                 | progress cbn[subst_sty subst_ty ren_sty ren_ty]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_sty, Var, ids, Ren_ty, Ren1, ren1,
                  Ren_sty, Ren1, ren1, Up_sty_sty, Up_sty, up_sty, Subst_ty,
                  Subst1, subst1, Subst_sty, Subst1, subst1 in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_sty_pointwise;
                  try setoid_rewrite rinstInst'_sty;
                  try setoid_rewrite rinstInst'_ty_pointwise;
                  try setoid_rewrite rinstInst'_ty.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_sty_pointwise;
                  try setoid_rewrite_left rinstInst'_sty;
                  try setoid_rewrite_left rinstInst'_ty_pointwise;
                  try setoid_rewrite_left rinstInst'_ty.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_sty: rewrite.

#[global] Hint Opaque subst_ty: rewrite.

#[global] Hint Opaque ren_sty: rewrite.

#[global] Hint Opaque ren_ty: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

