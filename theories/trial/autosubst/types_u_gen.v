From GV.trial.autosubst Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require types.Points.
Definition fuel : Type := option nat.
Definition tix : Type := (fuel * fuel)%type.
(** The facts of a constraint speak of the points of its environment
    by index and are never substituted (types/Points.v, [bcs]). *)
Definition facts : Type := GV.types.Points.fact -> Prop.

Module Core.

Inductive pt : Type :=
  | PVar : nat -> pt
  | PConst : nat -> pt
  | PShift : pt -> pt
  | PDual : pt -> pt
  | PField : pt -> nat -> pt.

Lemma congr_PConst {s0 : nat} {t0 : nat} (H0 : s0 = t0) :
  PConst s0 = PConst t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PConst x) H0)).
Qed.

Lemma congr_PShift {s0 : pt} {t0 : pt} (H0 : s0 = t0) : PShift s0 = PShift t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PShift x) H0)).
Qed.

Lemma congr_PDual {s0 : pt} {t0 : pt} (H0 : s0 = t0) : PDual s0 = PDual t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PDual x) H0)).
Qed.

Lemma congr_PField {s0 : pt} {s1 : nat} {t0 : pt} {t1 : nat} (H0 : s0 = t0)
  (H1 : s1 = t1) : PField s0 s1 = PField t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PField x s1) H0))
         (ap (fun x => PField t0 x) H1)).
Qed.

Lemma upRen_pt_pt (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_pt (xi_pt : nat -> nat) (s : pt) {struct s} : pt :=
  match s with
  | PVar s0 => PVar (xi_pt s0)
  | PConst s0 => PConst s0
  | PShift s0 => PShift (ren_pt xi_pt s0)
  | PDual s0 => PDual (ren_pt xi_pt s0)
  | PField s0 s1 => PField (ren_pt xi_pt s0) s1
  end.

Lemma up_pt_pt (sigma : nat -> pt) : nat -> pt.
Proof.
exact (scons (PVar var_zero) (funcomp (ren_pt shift) sigma)).
Defined.

Fixpoint subst_pt (sigma_pt : nat -> pt) (s : pt) {struct s} : pt :=
  match s with
  | PVar s0 => sigma_pt s0
  | PConst s0 => PConst s0
  | PShift s0 => PShift (subst_pt sigma_pt s0)
  | PDual s0 => PDual (subst_pt sigma_pt s0)
  | PField s0 s1 => PField (subst_pt sigma_pt s0) s1
  end.

Lemma upId_pt_pt (sigma : nat -> pt) (Eq : forall x, sigma x = PVar x) :
  forall x, up_pt_pt sigma x = PVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_pt shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_pt (sigma_pt : nat -> pt)
(Eq_pt : forall x, sigma_pt x = PVar x) (s : pt) {struct s} :
subst_pt sigma_pt s = s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 => congr_PShift (idSubst_pt sigma_pt Eq_pt s0)
  | PDual s0 => congr_PDual (idSubst_pt sigma_pt Eq_pt s0)
  | PField s0 s1 => congr_PField (idSubst_pt sigma_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma upExtRen_pt_pt (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_pt_pt xi x = upRen_pt_pt zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_pt (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
(Eq_pt : forall x, xi_pt x = zeta_pt x) (s : pt) {struct s} :
ren_pt xi_pt s = ren_pt zeta_pt s :=
  match s with
  | PVar s0 => ap (PVar) (Eq_pt s0)
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 => congr_PShift (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | PDual s0 => congr_PDual (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (extRen_pt xi_pt zeta_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma upExt_pt_pt (sigma : nat -> pt) (tau : nat -> pt)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_pt_pt sigma x = up_pt_pt tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_pt shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_pt (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
(Eq_pt : forall x, sigma_pt x = tau_pt x) (s : pt) {struct s} :
subst_pt sigma_pt s = subst_pt tau_pt s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 => congr_PShift (ext_pt sigma_pt tau_pt Eq_pt s0)
  | PDual s0 => congr_PDual (ext_pt sigma_pt tau_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (ext_pt sigma_pt tau_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma up_ren_ren_pt_pt (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_pt_pt zeta) (upRen_pt_pt xi) x = upRen_pt_pt rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_pt (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
(rho_pt : nat -> nat) (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x)
(s : pt) {struct s} : ren_pt zeta_pt (ren_pt xi_pt s) = ren_pt rho_pt s :=
  match s with
  | PVar s0 => ap (PVar) (Eq_pt s0)
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 => congr_PShift (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | PDual s0 => congr_PDual (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma up_ren_subst_pt_pt (xi : nat -> nat) (tau : nat -> pt)
  (theta : nat -> pt) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_pt_pt tau) (upRen_pt_pt xi) x = up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_pt shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_pt (xi_pt : nat -> nat) (tau_pt : nat -> pt)
(theta_pt : nat -> pt)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : pt) {struct s} :
subst_pt tau_pt (ren_pt xi_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 =>
      congr_PShift (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | PDual s0 => congr_PDual (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma up_subst_ren_pt_pt (sigma : nat -> pt) (zeta_pt : nat -> nat)
  (theta : nat -> pt)
  (Eq : forall x, funcomp (ren_pt zeta_pt) sigma x = theta x) :
  forall x,
  funcomp (ren_pt (upRen_pt_pt zeta_pt)) (up_pt_pt sigma) x =
  up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_pt shift (upRen_pt_pt zeta_pt)
                (funcomp shift zeta_pt) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_pt zeta_pt shift (funcomp shift zeta_pt)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_pt shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_pt (sigma_pt : nat -> pt) (zeta_pt : nat -> nat)
(theta_pt : nat -> pt)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x) 
(s : pt) {struct s} :
ren_pt zeta_pt (subst_pt sigma_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 =>
      congr_PShift (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | PDual s0 =>
      congr_PDual (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma up_subst_subst_pt_pt (sigma : nat -> pt) (tau_pt : nat -> pt)
  (theta : nat -> pt)
  (Eq : forall x, funcomp (subst_pt tau_pt) sigma x = theta x) :
  forall x,
  funcomp (subst_pt (up_pt_pt tau_pt)) (up_pt_pt sigma) x = up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_pt shift (up_pt_pt tau_pt)
                (funcomp (up_pt_pt tau_pt) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_pt tau_pt shift
                      (funcomp (ren_pt shift) tau_pt) (fun x => eq_refl)
                      (sigma n')))
                (ap (ren_pt shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_pt (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
(theta_pt : nat -> pt)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(s : pt) {struct s} :
subst_pt tau_pt (subst_pt sigma_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 =>
      congr_PShift (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | PDual s0 =>
      congr_PDual (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma renRen_pt (xi_pt : nat -> nat) (zeta_pt : nat -> nat) (s : pt) :
  ren_pt zeta_pt (ren_pt xi_pt s) = ren_pt (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_pt xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_pt_pointwise (xi_pt : nat -> nat) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_pt zeta_pt) (ren_pt xi_pt))
    (ren_pt (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_pt xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_pt (xi_pt : nat -> nat) (tau_pt : nat -> pt) (s : pt) :
  subst_pt tau_pt (ren_pt xi_pt s) = subst_pt (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_pt xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_pt_pointwise (xi_pt : nat -> nat) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_pt tau_pt) (ren_pt xi_pt))
    (subst_pt (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_pt xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_pt (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) (s : pt) :
  ren_pt zeta_pt (subst_pt sigma_pt s) =
  subst_pt (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_pt sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_pt_pointwise (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_pt zeta_pt) (subst_pt sigma_pt))
    (subst_pt (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_pt sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_pt (sigma_pt : nat -> pt) (tau_pt : nat -> pt) (s : pt) :
  subst_pt tau_pt (subst_pt sigma_pt s) =
  subst_pt (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_pt sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_pt_pointwise (sigma_pt : nat -> pt) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_pt tau_pt) (subst_pt sigma_pt))
    (subst_pt (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_pt sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_pt_pt (xi : nat -> nat) (sigma : nat -> pt)
  (Eq : forall x, funcomp (PVar) xi x = sigma x) :
  forall x, funcomp (PVar) (upRen_pt_pt xi) x = up_pt_pt sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_pt shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_pt (xi_pt : nat -> nat) (sigma_pt : nat -> pt)
(Eq_pt : forall x, funcomp (PVar) xi_pt x = sigma_pt x) (s : pt) {struct s} :
ren_pt xi_pt s = subst_pt sigma_pt s :=
  match s with
  | PVar s0 => Eq_pt s0
  | PConst s0 => congr_PConst (eq_refl s0)
  | PShift s0 => congr_PShift (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | PDual s0 => congr_PDual (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | PField s0 s1 =>
      congr_PField (rinst_inst_pt xi_pt sigma_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma rinstInst'_pt (xi_pt : nat -> nat) (s : pt) :
  ren_pt xi_pt s = subst_pt (funcomp (PVar) xi_pt) s.
Proof.
exact (rinst_inst_pt xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_pt_pointwise (xi_pt : nat -> nat) :
  pointwise_relation _ eq (ren_pt xi_pt) (subst_pt (funcomp (PVar) xi_pt)).
Proof.
exact (fun s => rinst_inst_pt xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_pt (s : pt) : subst_pt (PVar) s = s.
Proof.
exact (idSubst_pt (PVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_pt_pointwise : pointwise_relation _ eq (subst_pt (PVar)) id.
Proof.
exact (fun s => idSubst_pt (PVar) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_pt (s : pt) : ren_pt id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_pt s) (rinstInst'_pt id s)).
Qed.

Lemma rinstId'_pt_pointwise : pointwise_relation _ eq (@ren_pt id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_pt s) (rinstInst'_pt id s)).
Qed.

Lemma varL'_pt (sigma_pt : nat -> pt) (x : nat) :
  subst_pt sigma_pt (PVar x) = sigma_pt x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_pt_pointwise (sigma_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_pt sigma_pt) (PVar)) sigma_pt.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_pt (xi_pt : nat -> nat) (x : nat) :
  ren_pt xi_pt (PVar x) = PVar (xi_pt x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_pt_pointwise (xi_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_pt xi_pt) (PVar))
    (funcomp (PVar) xi_pt).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive lb : Type :=
  | LNone : lb
  | LBot : lb
  | LPt : pt -> lb.

Lemma congr_LNone : LNone = LNone.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LBot : LBot = LBot.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LPt {s0 : pt} {t0 : pt} (H0 : s0 = t0) : LPt s0 = LPt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => LPt x) H0)).
Qed.

Definition ren_lb (xi_pt : nat -> nat) (s : lb) : lb :=
  match s with
  | LNone => LNone
  | LBot => LBot
  | LPt s0 => LPt (ren_pt xi_pt s0)
  end.

Definition subst_lb (sigma_pt : nat -> pt) (s : lb) : lb :=
  match s with
  | LNone => LNone
  | LBot => LBot
  | LPt s0 => LPt (subst_pt sigma_pt s0)
  end.

Definition idSubst_lb (sigma_pt : nat -> pt)
  (Eq_pt : forall x, sigma_pt x = PVar x) (s : lb) :
  subst_lb sigma_pt s = s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (idSubst_pt sigma_pt Eq_pt s0)
  end.

Definition extRen_lb (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
  (Eq_pt : forall x, xi_pt x = zeta_pt x) (s : lb) :
  ren_lb xi_pt s = ren_lb zeta_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (extRen_pt xi_pt zeta_pt Eq_pt s0)
  end.

Definition ext_lb (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
  (Eq_pt : forall x, sigma_pt x = tau_pt x) (s : lb) :
  subst_lb sigma_pt s = subst_lb tau_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (ext_pt sigma_pt tau_pt Eq_pt s0)
  end.

Definition compRenRen_lb (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
  (rho_pt : nat -> nat)
  (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x) (s : lb) :
  ren_lb zeta_pt (ren_lb xi_pt s) = ren_lb rho_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  end.

Definition compRenSubst_lb (xi_pt : nat -> nat) (tau_pt : nat -> pt)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : lb) :
  subst_lb tau_pt (ren_lb xi_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  end.

Definition compSubstRen_lb (sigma_pt : nat -> pt) (zeta_pt : nat -> nat)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
  (s : lb) : ren_lb zeta_pt (subst_lb sigma_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  end.

Definition compSubstSubst_lb (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
  (s : lb) : subst_lb tau_pt (subst_lb sigma_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  end.

Lemma renRen_lb (xi_pt : nat -> nat) (zeta_pt : nat -> nat) (s : lb) :
  ren_lb zeta_pt (ren_lb xi_pt s) = ren_lb (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_lb xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_lb_pointwise (xi_pt : nat -> nat) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_lb zeta_pt) (ren_lb xi_pt))
    (ren_lb (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_lb xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lb (xi_pt : nat -> nat) (tau_pt : nat -> pt) (s : lb) :
  subst_lb tau_pt (ren_lb xi_pt s) = subst_lb (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_lb xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lb_pointwise (xi_pt : nat -> nat) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_lb tau_pt) (ren_lb xi_pt))
    (subst_lb (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_lb xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lb (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) (s : lb) :
  ren_lb zeta_pt (subst_lb sigma_pt s) =
  subst_lb (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_lb sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lb_pointwise (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_lb zeta_pt) (subst_lb sigma_pt))
    (subst_lb (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_lb sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lb (sigma_pt : nat -> pt) (tau_pt : nat -> pt) (s : lb) :
  subst_lb tau_pt (subst_lb sigma_pt s) =
  subst_lb (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_lb sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lb_pointwise (sigma_pt : nat -> pt) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_lb tau_pt) (subst_lb sigma_pt))
    (subst_lb (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_lb sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Definition rinst_inst_lb (xi_pt : nat -> nat) (sigma_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (PVar) xi_pt x = sigma_pt x) (s : lb) :
  ren_lb xi_pt s = subst_lb sigma_pt s :=
  match s with
  | LNone => congr_LNone
  | LBot => congr_LBot
  | LPt s0 => congr_LPt (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  end.

Lemma rinstInst'_lb (xi_pt : nat -> nat) (s : lb) :
  ren_lb xi_pt s = subst_lb (funcomp (PVar) xi_pt) s.
Proof.
exact (rinst_inst_lb xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_lb_pointwise (xi_pt : nat -> nat) :
  pointwise_relation _ eq (ren_lb xi_pt) (subst_lb (funcomp (PVar) xi_pt)).
Proof.
exact (fun s => rinst_inst_lb xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_lb (s : lb) : subst_lb (PVar) s = s.
Proof.
exact (idSubst_lb (PVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_lb_pointwise : pointwise_relation _ eq (subst_lb (PVar)) id.
Proof.
exact (fun s => idSubst_lb (PVar) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_lb (s : lb) : ren_lb id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_lb s) (rinstInst'_lb id s)).
Qed.

Lemma rinstId'_lb_pointwise : pointwise_relation _ eq (@ren_lb id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_lb s) (rinstInst'_lb id s)).
Qed.

Inductive ub : Type :=
  | UNone : ub
  | UPt : pt -> ub
  | UTop : ub.

Lemma congr_UNone : UNone = UNone.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UPt {s0 : pt} {t0 : pt} (H0 : s0 = t0) : UPt s0 = UPt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UPt x) H0)).
Qed.

Lemma congr_UTop : UTop = UTop.
Proof.
exact (eq_refl).
Qed.

Definition ren_ub (xi_pt : nat -> nat) (s : ub) : ub :=
  match s with
  | UNone => UNone
  | UPt s0 => UPt (ren_pt xi_pt s0)
  | UTop => UTop
  end.

Definition subst_ub (sigma_pt : nat -> pt) (s : ub) : ub :=
  match s with
  | UNone => UNone
  | UPt s0 => UPt (subst_pt sigma_pt s0)
  | UTop => UTop
  end.

Definition idSubst_ub (sigma_pt : nat -> pt)
  (Eq_pt : forall x, sigma_pt x = PVar x) (s : ub) :
  subst_ub sigma_pt s = s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (idSubst_pt sigma_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition extRen_ub (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
  (Eq_pt : forall x, xi_pt x = zeta_pt x) (s : ub) :
  ren_ub xi_pt s = ren_ub zeta_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition ext_ub (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
  (Eq_pt : forall x, sigma_pt x = tau_pt x) (s : ub) :
  subst_ub sigma_pt s = subst_ub tau_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (ext_pt sigma_pt tau_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition compRenRen_ub (xi_pt : nat -> nat) (zeta_pt : nat -> nat)
  (rho_pt : nat -> nat)
  (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x) (s : ub) :
  ren_ub zeta_pt (ren_ub xi_pt s) = ren_ub rho_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition compRenSubst_ub (xi_pt : nat -> nat) (tau_pt : nat -> pt)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : ub) :
  subst_ub tau_pt (ren_ub xi_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition compSubstRen_ub (sigma_pt : nat -> pt) (zeta_pt : nat -> nat)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
  (s : ub) : ren_ub zeta_pt (subst_ub sigma_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Definition compSubstSubst_ub (sigma_pt : nat -> pt) (tau_pt : nat -> pt)
  (theta_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
  (s : ub) : subst_ub tau_pt (subst_ub sigma_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Lemma renRen_ub (xi_pt : nat -> nat) (zeta_pt : nat -> nat) (s : ub) :
  ren_ub zeta_pt (ren_ub xi_pt s) = ren_ub (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_ub xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_ub_pointwise (xi_pt : nat -> nat) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ub zeta_pt) (ren_ub xi_pt))
    (ren_ub (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_ub xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ub (xi_pt : nat -> nat) (tau_pt : nat -> pt) (s : ub) :
  subst_ub tau_pt (ren_ub xi_pt s) = subst_ub (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_ub xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ub_pointwise (xi_pt : nat -> nat) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_ub tau_pt) (ren_ub xi_pt))
    (subst_ub (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_ub xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ub (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) (s : ub) :
  ren_ub zeta_pt (subst_ub sigma_pt s) =
  subst_ub (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_ub sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ub_pointwise (sigma_pt : nat -> pt) (zeta_pt : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ub zeta_pt) (subst_ub sigma_pt))
    (subst_ub (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_ub sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ub (sigma_pt : nat -> pt) (tau_pt : nat -> pt) (s : ub) :
  subst_ub tau_pt (subst_ub sigma_pt s) =
  subst_ub (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_ub sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ub_pointwise (sigma_pt : nat -> pt) (tau_pt : nat -> pt) :
  pointwise_relation _ eq (funcomp (subst_ub tau_pt) (subst_ub sigma_pt))
    (subst_ub (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_ub sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Definition rinst_inst_ub (xi_pt : nat -> nat) (sigma_pt : nat -> pt)
  (Eq_pt : forall x, funcomp (PVar) xi_pt x = sigma_pt x) (s : ub) :
  ren_ub xi_pt s = subst_ub sigma_pt s :=
  match s with
  | UNone => congr_UNone
  | UPt s0 => congr_UPt (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | UTop => congr_UTop
  end.

Lemma rinstInst'_ub (xi_pt : nat -> nat) (s : ub) :
  ren_ub xi_pt s = subst_ub (funcomp (PVar) xi_pt) s.
Proof.
exact (rinst_inst_ub xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ub_pointwise (xi_pt : nat -> nat) :
  pointwise_relation _ eq (ren_ub xi_pt) (subst_ub (funcomp (PVar) xi_pt)).
Proof.
exact (fun s => rinst_inst_ub xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_ub (s : ub) : subst_ub (PVar) s = s.
Proof.
exact (idSubst_ub (PVar) (fun n => eq_refl) s).
Qed.

Lemma instId'_ub_pointwise : pointwise_relation _ eq (subst_ub (PVar)) id.
Proof.
exact (fun s => idSubst_ub (PVar) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ub (s : ub) : ren_ub id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ub s) (rinstInst'_ub id s)).
Qed.

Lemma rinstId'_ub_pointwise : pointwise_relation _ eq (@ren_ub id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_ub s) (rinstInst'_ub id s)).
Qed.

Inductive ty : Type :=
  | TUnit : ty
  | TLolli : ub -> lb -> fuel -> ty -> ty -> fuel -> ty
  | TProd : ty -> ty -> ty
  | TSum : ty -> ty -> ty
  | TBox : option (pt) -> fuel -> ty -> ty
  | TSess : sty -> pt -> fuel -> tix -> ty
  | TExP : ty -> ty
  | TAllP : ty -> ty
  | TAllS : ty -> ty
  | TImp : lb -> list (pt) -> facts -> ty -> fuel -> ty
  | TAnd : lb -> list (pt) -> facts -> ty -> ty
with sty : Type :=
  | SVar : nat -> sty
  | SRcv : ty -> sty
  | SSnd : ty -> sty
  | SEnd : sty
  | SMu : sty -> sty
  | SDual : sty -> sty
  | SSkip : sty
  | SSeq : sty -> sty -> sty
  | SPlus : sty -> sty -> sty
  | SWith : sty -> sty -> sty.

Lemma congr_TUnit : TUnit = TUnit.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TLolli {s0 : ub} {s1 : lb} {s2 : fuel} {s3 : ty} {s4 : ty}
  {s5 : fuel} {t0 : ub} {t1 : lb} {t2 : fuel} {t3 : ty} {t4 : ty} {t5 : fuel}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4)
  (H5 : s5 = t5) : TLolli s0 s1 s2 s3 s4 s5 = TLolli t0 t1 t2 t3 t4 t5.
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

Lemma congr_TBox {s0 : option (pt)} {s1 : fuel} {s2 : ty} {t0 : option (pt)}
  {t1 : fuel} {t2 : ty} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  TBox s0 s1 s2 = TBox t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => TBox x s1 s2) H0))
            (ap (fun x => TBox t0 x s2) H1))
         (ap (fun x => TBox t0 t1 x) H2)).
Qed.

Lemma congr_TSess {s0 : sty} {s1 : pt} {s2 : fuel} {s3 : tix} {t0 : sty}
  {t1 : pt} {t2 : fuel} {t3 : tix} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : TSess s0 s1 s2 s3 = TSess t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => TSess x s1 s2 s3) H0))
               (ap (fun x => TSess t0 x s2 s3) H1))
            (ap (fun x => TSess t0 t1 x s3) H2))
         (ap (fun x => TSess t0 t1 t2 x) H3)).
Qed.

Lemma congr_TExP {s0 : ty} {t0 : ty} (H0 : s0 = t0) : TExP s0 = TExP t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TExP x) H0)).
Qed.

Lemma congr_TAllP {s0 : ty} {t0 : ty} (H0 : s0 = t0) : TAllP s0 = TAllP t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllP x) H0)).
Qed.

Lemma congr_TAllS {s0 : ty} {t0 : ty} (H0 : s0 = t0) : TAllS s0 = TAllS t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllS x) H0)).
Qed.

Lemma congr_TImp {s0 : lb} {s1 : list (pt)} {s2 : facts} {s3 : ty}
  {s4 : fuel} {t0 : lb} {t1 : list (pt)} {t2 : facts} {t3 : ty} {t4 : fuel}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4)
  : TImp s0 s1 s2 s3 s4 = TImp t0 t1 t2 t3 t4.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans eq_refl (ap (fun x => TImp x s1 s2 s3 s4) H0))
                  (ap (fun x => TImp t0 x s2 s3 s4) H1))
               (ap (fun x => TImp t0 t1 x s3 s4) H2))
            (ap (fun x => TImp t0 t1 t2 x s4) H3))
         (ap (fun x => TImp t0 t1 t2 t3 x) H4)).
Qed.

Lemma congr_TAnd {s0 : lb} {s1 : list (pt)} {s2 : facts} {s3 : ty} {t0 : lb}
  {t1 : list (pt)} {t2 : facts} {t3 : ty} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : TAnd s0 s1 s2 s3 = TAnd t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => TAnd x s1 s2 s3) H0))
               (ap (fun x => TAnd t0 x s2 s3) H1))
            (ap (fun x => TAnd t0 t1 x s3) H2))
         (ap (fun x => TAnd t0 t1 t2 x) H3)).
Qed.

Lemma congr_SRcv {s0 : ty} {t0 : ty} (H0 : s0 = t0) : SRcv s0 = SRcv t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SRcv x) H0)).
Qed.

Lemma congr_SSnd {s0 : ty} {t0 : ty} (H0 : s0 = t0) : SSnd s0 = SSnd t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SSnd x) H0)).
Qed.

Lemma congr_SEnd : SEnd = SEnd.
Proof.
exact (eq_refl).
Qed.

Lemma congr_SMu {s0 : sty} {t0 : sty} (H0 : s0 = t0) : SMu s0 = SMu t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SMu x) H0)).
Qed.

Lemma congr_SDual {s0 : sty} {t0 : sty} (H0 : s0 = t0) : SDual s0 = SDual t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SDual x) H0)).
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

Lemma upRen_pt_sty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_sty_pt (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_sty_sty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat) (s : ty) {struct
 s} :
ty :=
  match s with
  | TUnit => TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      TLolli (ren_ub xi_pt s0) (ren_lb xi_pt s1) s2 (ren_ty xi_pt xi_sty s3)
        (ren_ty xi_pt xi_sty s4) s5
  | TProd s0 s1 => TProd (ren_ty xi_pt xi_sty s0) (ren_ty xi_pt xi_sty s1)
  | TSum s0 s1 => TSum (ren_ty xi_pt xi_sty s0) (ren_ty xi_pt xi_sty s1)
  | TBox s0 s1 s2 =>
      TBox (option_map (ren_pt xi_pt) s0) s1 (ren_ty xi_pt xi_sty s2)
  | TSess s0 s1 s2 s3 =>
      TSess (ren_sty xi_pt xi_sty s0) (ren_pt xi_pt s1) s2 s3
  | TExP s0 => TExP (ren_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty) s0)
  | TAllP s0 => TAllP (ren_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty) s0)
  | TAllS s0 => TAllS (ren_ty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      TImp (ren_lb xi_pt s0) (list_map (ren_pt xi_pt) s1) s2
        (ren_ty xi_pt xi_sty s3) s4
  | TAnd s0 s1 s2 s3 =>
      TAnd (ren_lb xi_pt s0) (list_map (ren_pt xi_pt) s1) s2
        (ren_ty xi_pt xi_sty s3)
  end
with ren_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat) (s : sty) {struct s}
   :
sty :=
  match s with
  | SVar s0 => SVar (xi_sty s0)
  | SRcv s0 => SRcv (ren_ty xi_pt xi_sty s0)
  | SSnd s0 => SSnd (ren_ty xi_pt xi_sty s0)
  | SEnd => SEnd
  | SMu s0 => SMu (ren_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty) s0)
  | SDual s0 => SDual (ren_sty xi_pt xi_sty s0)
  | SSkip => SSkip
  | SSeq s0 s1 => SSeq (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  | SPlus s0 s1 => SPlus (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  | SWith s0 s1 => SWith (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  end.

Lemma up_pt_sty (sigma : nat -> sty) : nat -> sty.
Proof.
exact (funcomp (ren_sty shift id) sigma).
Defined.

Lemma up_sty_pt (sigma : nat -> pt) : nat -> pt.
Proof.
exact (funcomp (ren_pt id) sigma).
Defined.

Lemma up_sty_sty (sigma : nat -> sty) : nat -> sty.
Proof.
exact (scons (SVar var_zero) (funcomp (ren_sty id shift) sigma)).
Defined.

Fixpoint subst_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty) (s : ty)
{struct s} : ty :=
  match s with
  | TUnit => TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      TLolli (subst_ub sigma_pt s0) (subst_lb sigma_pt s1) s2
        (subst_ty sigma_pt sigma_sty s3) (subst_ty sigma_pt sigma_sty s4) s5
  | TProd s0 s1 =>
      TProd (subst_ty sigma_pt sigma_sty s0) (subst_ty sigma_pt sigma_sty s1)
  | TSum s0 s1 =>
      TSum (subst_ty sigma_pt sigma_sty s0) (subst_ty sigma_pt sigma_sty s1)
  | TBox s0 s1 s2 =>
      TBox (option_map (subst_pt sigma_pt) s0) s1
        (subst_ty sigma_pt sigma_sty s2)
  | TSess s0 s1 s2 s3 =>
      TSess (subst_sty sigma_pt sigma_sty s0) (subst_pt sigma_pt s1) s2 s3
  | TExP s0 => TExP (subst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty) s0)
  | TAllP s0 => TAllP (subst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty) s0)
  | TAllS s0 =>
      TAllS (subst_ty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      TImp (subst_lb sigma_pt s0) (list_map (subst_pt sigma_pt) s1) s2
        (subst_ty sigma_pt sigma_sty s3) s4
  | TAnd s0 s1 s2 s3 =>
      TAnd (subst_lb sigma_pt s0) (list_map (subst_pt sigma_pt) s1) s2
        (subst_ty sigma_pt sigma_sty s3)
  end
with subst_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty) (s : sty)
{struct s} : sty :=
  match s with
  | SVar s0 => sigma_sty s0
  | SRcv s0 => SRcv (subst_ty sigma_pt sigma_sty s0)
  | SSnd s0 => SSnd (subst_ty sigma_pt sigma_sty s0)
  | SEnd => SEnd
  | SMu s0 => SMu (subst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty) s0)
  | SDual s0 => SDual (subst_sty sigma_pt sigma_sty s0)
  | SSkip => SSkip
  | SSeq s0 s1 =>
      SSeq (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  | SPlus s0 s1 =>
      SPlus (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  | SWith s0 s1 =>
      SWith (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  end.

Lemma upId_pt_sty (sigma : nat -> sty) (Eq : forall x, sigma x = SVar x) :
  forall x, up_pt_sty sigma x = SVar x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma upId_sty_pt (sigma : nat -> pt) (Eq : forall x, sigma x = PVar x) :
  forall x, up_sty_pt sigma x = PVar x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upId_sty_sty (sigma : nat -> sty) (Eq : forall x, sigma x = SVar x) :
  forall x, up_sty_sty sigma x = SVar x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(Eq_pt : forall x, sigma_pt x = PVar x)
(Eq_sty : forall x, sigma_sty x = SVar x) (s : ty) {struct s} :
subst_ty sigma_pt sigma_sty s = s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (idSubst_ub sigma_pt Eq_pt s0)
        (idSubst_lb sigma_pt Eq_pt s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s4) (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_id (idSubst_pt sigma_pt Eq_pt) s0) (eq_refl s1)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_pt sigma_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (idSubst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (upId_pt_pt _ Eq_pt) (upId_pt_sty _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (idSubst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (upId_pt_pt _ Eq_pt) (upId_pt_sty _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (idSubst_ty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upId_sty_pt _ Eq_pt) (upId_sty_sty _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (idSubst_lb sigma_pt Eq_pt s0)
        (list_id (idSubst_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3) (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (idSubst_lb sigma_pt Eq_pt s0)
        (list_id (idSubst_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3)
  end
with idSubst_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(Eq_pt : forall x, sigma_pt x = PVar x)
(Eq_sty : forall x, sigma_sty x = SVar x) (s : sty) {struct s} :
subst_sty sigma_pt sigma_sty s = s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 => congr_SRcv (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSnd s0 => congr_SSnd (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (idSubst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upId_sty_pt _ Eq_pt) (upId_sty_sty _ Eq_sty) s0)
  | SDual s0 => congr_SDual (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  end.

Lemma upExtRen_pt_sty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_pt_sty xi x = upRen_pt_sty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_sty_pt (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_sty_pt xi x = upRen_sty_pt zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_sty_sty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_sty_sty xi x = upRen_sty_sty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat)
(Eq_pt : forall x, xi_pt x = zeta_pt x)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : ty) {struct s} :
ren_ty xi_pt xi_sty s = ren_ty zeta_pt zeta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (extRen_ub xi_pt zeta_pt Eq_pt s0)
        (extRen_lb xi_pt zeta_pt Eq_pt s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (extRen_pt xi_pt zeta_pt Eq_pt) s0) (eq_refl s1)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_pt xi_pt zeta_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (extRen_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty)
           (upExtRen_pt_pt _ _ Eq_pt) (upExtRen_pt_sty _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (extRen_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty)
           (upExtRen_pt_pt _ _ Eq_pt) (upExtRen_pt_sty _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (extRen_ty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upExtRen_sty_pt _ _ Eq_pt) (upExtRen_sty_sty _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (extRen_lb xi_pt zeta_pt Eq_pt s0)
        (list_ext (extRen_pt xi_pt zeta_pt Eq_pt) s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (extRen_lb xi_pt zeta_pt Eq_pt s0)
        (list_ext (extRen_pt xi_pt zeta_pt Eq_pt) s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
  end
with extRen_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat)
(Eq_pt : forall x, xi_pt x = zeta_pt x)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : sty) {struct s} :
ren_sty xi_pt xi_sty s = ren_sty zeta_pt zeta_sty s :=
  match s with
  | SVar s0 => ap (SVar) (Eq_sty s0)
  | SRcv s0 =>
      congr_SRcv (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (extRen_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upExtRen_sty_pt _ _ Eq_pt) (upExtRen_sty_sty _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  end.

Lemma upExt_pt_sty (sigma : nat -> sty) (tau : nat -> sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_pt_sty sigma x = up_pt_sty tau x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma upExt_sty_pt (sigma : nat -> pt) (tau : nat -> pt)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_sty_pt sigma x = up_sty_pt tau x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upExt_sty_sty (sigma : nat -> sty) (tau : nat -> sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_sty_sty sigma x = up_sty_sty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(tau_pt : nat -> pt) (tau_sty : nat -> sty)
(Eq_pt : forall x, sigma_pt x = tau_pt x)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : ty) {struct s} :
subst_ty sigma_pt sigma_sty s = subst_ty tau_pt tau_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (ext_ub sigma_pt tau_pt Eq_pt s0)
        (ext_lb sigma_pt tau_pt Eq_pt s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (ext_pt sigma_pt tau_pt Eq_pt) s0) (eq_refl s1)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_pt sigma_pt tau_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (ext_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty) (up_pt_pt tau_pt)
           (up_pt_sty tau_sty) (upExt_pt_pt _ _ Eq_pt)
           (upExt_pt_sty _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (ext_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty) (up_pt_pt tau_pt)
           (up_pt_sty tau_sty) (upExt_pt_pt _ _ Eq_pt)
           (upExt_pt_sty _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (ext_ty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (upExt_sty_pt _ _ Eq_pt)
           (upExt_sty_sty _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (ext_lb sigma_pt tau_pt Eq_pt s0)
        (list_ext (ext_pt sigma_pt tau_pt Eq_pt) s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (ext_lb sigma_pt tau_pt Eq_pt s0)
        (list_ext (ext_pt sigma_pt tau_pt Eq_pt) s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
  end
with ext_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(tau_pt : nat -> pt) (tau_sty : nat -> sty)
(Eq_pt : forall x, sigma_pt x = tau_pt x)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : sty) {struct s} :
subst_sty sigma_pt sigma_sty s = subst_sty tau_pt tau_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 =>
      congr_SRcv (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (ext_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (upExt_sty_pt _ _ Eq_pt)
           (upExt_sty_sty _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  end.

Lemma up_ren_ren_pt_sty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_pt_sty zeta) (upRen_pt_sty xi) x = upRen_pt_sty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_sty_pt (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_sty_pt zeta) (upRen_sty_pt xi) x = upRen_sty_pt rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_sty_sty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_sty_sty zeta) (upRen_sty_sty xi) x = upRen_sty_sty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (rho_pt : nat -> nat)
(rho_sty : nat -> nat) (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x) (s : ty) {struct
 s} :
ren_ty zeta_pt zeta_sty (ren_ty xi_pt xi_sty s) = ren_ty rho_pt rho_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compRenRen_ub xi_pt zeta_pt rho_pt Eq_pt s0)
        (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s1) (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s0)
        (eq_refl s1)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (compRenRen_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty) (upRen_pt_pt rho_pt)
           (upRen_pt_sty rho_sty) (up_ren_ren _ _ _ Eq_pt) Eq_sty s0)
  | TAllP s0 =>
      congr_TAllP
        (compRenRen_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty) (upRen_pt_pt rho_pt)
           (upRen_pt_sty rho_sty) (up_ren_ren _ _ _ Eq_pt) Eq_sty s0)
  | TAllS s0 =>
      congr_TAllS
        (compRenRen_ty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upRen_sty_pt rho_pt) (upRen_sty_sty rho_sty) Eq_pt
           (up_ren_ren _ _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s0)
        (list_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s0)
        (list_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
  end
with compRenRen_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (rho_pt : nat -> nat)
(rho_sty : nat -> nat) (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x) (s : sty) {struct
 s} :
ren_sty zeta_pt zeta_sty (ren_sty xi_pt xi_sty s) = ren_sty rho_pt rho_sty s
:=
  match s with
  | SVar s0 => ap (SVar) (Eq_sty s0)
  | SRcv s0 =>
      congr_SRcv
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compRenRen_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upRen_sty_pt rho_pt) (upRen_sty_sty rho_sty) Eq_pt
           (up_ren_ren _ _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  end.

Lemma up_ren_subst_pt_sty (xi : nat -> nat) (tau : nat -> sty)
  (theta : nat -> sty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_pt_sty tau) (upRen_pt_sty xi) x = up_pt_sty theta x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma up_ren_subst_sty_pt (xi : nat -> nat) (tau : nat -> pt)
  (theta : nat -> pt) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_sty_pt tau) (upRen_sty_pt xi) x = up_sty_pt theta x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma up_ren_subst_sty_sty (xi : nat -> nat) (tau : nat -> sty)
  (theta : nat -> sty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_sty_sty tau) (upRen_sty_sty xi) x = up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(tau_pt : nat -> pt) (tau_sty : nat -> sty) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x) (s : ty) {struct
 s} :
subst_ty tau_pt tau_sty (ren_ty xi_pt xi_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compRenSubst_ub xi_pt tau_pt theta_pt Eq_pt s0)
        (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox
        (option_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (compRenSubst_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (up_pt_pt tau_pt) (up_pt_sty tau_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_ren_subst_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_pt_sty _ _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (compRenSubst_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (up_pt_pt tau_pt) (up_pt_sty tau_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_ren_subst_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_pt_sty _ _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (compRenSubst_ty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_ren_subst_sty_pt _ _ _ Eq_pt)
           (up_ren_subst_sty_sty _ _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
  end
with compRenSubst_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(tau_pt : nat -> pt) (tau_sty : nat -> sty) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x) (s : sty) {struct
 s} :
subst_sty tau_pt tau_sty (ren_sty xi_pt xi_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 =>
      congr_SRcv
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compRenSubst_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_ren_subst_sty_pt _ _ _ Eq_pt)
           (up_ren_subst_sty_sty _ _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  end.

Lemma up_subst_ren_pt_sty (sigma : nat -> sty) (zeta_pt : nat -> nat)
  (zeta_sty : nat -> nat) (theta : nat -> sty)
  (Eq : forall x, funcomp (ren_sty zeta_pt zeta_sty) sigma x = theta x) :
  forall x,
  funcomp (ren_sty (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty))
    (up_pt_sty sigma) x =
  up_pt_sty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_sty shift id (upRen_pt_pt zeta_pt)
            (upRen_pt_sty zeta_sty) (funcomp shift zeta_pt)
            (funcomp id zeta_sty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_sty zeta_pt zeta_sty shift id
                  (funcomp shift zeta_pt) (funcomp id zeta_sty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_sty shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_sty_pt (sigma : nat -> pt) (zeta_pt : nat -> nat)
  (theta : nat -> pt)
  (Eq : forall x, funcomp (ren_pt zeta_pt) sigma x = theta x) :
  forall x,
  funcomp (ren_pt (upRen_sty_pt zeta_pt)) (up_sty_pt sigma) x =
  up_sty_pt theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_pt id (upRen_sty_pt zeta_pt) (funcomp id zeta_pt)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_pt zeta_pt id (funcomp id zeta_pt)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_pt id) (Eq n)))).
Qed.

Lemma up_subst_ren_sty_sty (sigma : nat -> sty) (zeta_pt : nat -> nat)
  (zeta_sty : nat -> nat) (theta : nat -> sty)
  (Eq : forall x, funcomp (ren_sty zeta_pt zeta_sty) sigma x = theta x) :
  forall x,
  funcomp (ren_sty (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty))
    (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_sty id shift (upRen_sty_pt zeta_pt)
                (upRen_sty_sty zeta_sty) (funcomp id zeta_pt)
                (funcomp shift zeta_sty) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_sty zeta_pt zeta_sty id shift
                      (funcomp id zeta_pt) (funcomp shift zeta_sty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_sty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (ren_sty zeta_pt zeta_sty) sigma_sty x = theta_sty x)
(s : ty) {struct s} :
ren_ty zeta_pt zeta_sty (subst_ty sigma_pt sigma_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compSubstRen_ub sigma_pt zeta_pt theta_pt Eq_pt s0)
        (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox
        (option_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (compSubstRen_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_subst_ren_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (compSubstRen_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (upRen_pt_pt zeta_pt) (upRen_pt_sty zeta_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_subst_ren_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (compSubstRen_ty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (up_sty_pt theta_pt) (up_sty_sty theta_sty)
           (up_subst_ren_sty_pt _ _ _ Eq_pt)
           (up_subst_ren_sty_sty _ _ _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s0)
        (list_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s0)
        (list_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
  end
with compSubstRen_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (ren_sty zeta_pt zeta_sty) sigma_sty x = theta_sty x)
(s : sty) {struct s} :
ren_sty zeta_pt zeta_sty (subst_sty sigma_pt sigma_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 =>
      congr_SRcv
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compSubstRen_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (up_sty_pt theta_pt) (up_sty_sty theta_sty)
           (up_subst_ren_sty_pt _ _ _ Eq_pt)
           (up_subst_ren_sty_sty _ _ _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  end.

Lemma up_subst_subst_pt_sty (sigma : nat -> sty) (tau_pt : nat -> pt)
  (tau_sty : nat -> sty) (theta : nat -> sty)
  (Eq : forall x, funcomp (subst_sty tau_pt tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_pt_pt tau_pt) (up_pt_sty tau_sty)) (up_pt_sty sigma)
    x =
  up_pt_sty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_sty shift id (up_pt_pt tau_pt) (up_pt_sty tau_sty)
            (funcomp (up_pt_pt tau_pt) shift)
            (funcomp (up_pt_sty tau_sty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_sty tau_pt tau_sty shift id
                  (funcomp (ren_pt shift) tau_pt)
                  (funcomp (ren_sty shift id) tau_sty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_sty shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_sty_pt (sigma : nat -> pt) (tau_pt : nat -> pt)
  (theta : nat -> pt)
  (Eq : forall x, funcomp (subst_pt tau_pt) sigma x = theta x) :
  forall x,
  funcomp (subst_pt (up_sty_pt tau_pt)) (up_sty_pt sigma) x =
  up_sty_pt theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_pt id (up_sty_pt tau_pt)
            (funcomp (up_sty_pt tau_pt) id) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_pt tau_pt id (funcomp (ren_pt id) tau_pt)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_pt id) (Eq n)))).
Qed.

Lemma up_subst_subst_sty_sty (sigma : nat -> sty) (tau_pt : nat -> pt)
  (tau_sty : nat -> sty) (theta : nat -> sty)
  (Eq : forall x, funcomp (subst_sty tau_pt tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_sty_pt tau_pt) (up_sty_sty tau_sty))
    (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_sty id shift (up_sty_pt tau_pt)
                (up_sty_sty tau_sty) (funcomp (up_sty_pt tau_pt) id)
                (funcomp (up_sty_sty tau_sty) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_sty tau_pt tau_sty id shift
                      (funcomp (ren_pt id) tau_pt)
                      (funcomp (ren_sty id shift) tau_sty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_sty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(tau_pt : nat -> pt) (tau_sty : nat -> sty) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (subst_sty tau_pt tau_sty) sigma_sty x = theta_sty x)
(s : ty) {struct s} :
subst_ty tau_pt tau_sty (subst_ty sigma_pt sigma_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compSubstSubst_ub sigma_pt tau_pt theta_pt Eq_pt s0)
        (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox
        (option_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (compSubstSubst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (up_pt_pt tau_pt) (up_pt_sty tau_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_subst_subst_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (compSubstSubst_ty (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (up_pt_pt tau_pt) (up_pt_sty tau_sty) (up_pt_pt theta_pt)
           (up_pt_sty theta_sty) (up_subst_subst_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (compSubstSubst_ty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_subst_subst_sty_pt _ _ _ Eq_pt)
           (up_subst_subst_sty_sty _ _ _ _ Eq_sty) s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
  end
with compSubstSubst_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(tau_pt : nat -> pt) (tau_sty : nat -> sty) (theta_pt : nat -> pt)
(theta_sty : nat -> sty)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (subst_sty tau_pt tau_sty) sigma_sty x = theta_sty x)
(s : sty) {struct s} :
subst_sty tau_pt tau_sty (subst_sty sigma_pt sigma_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 =>
      congr_SRcv
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (compSubstSubst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_subst_subst_sty_pt _ _ _ Eq_pt)
           (up_subst_subst_sty_sty _ _ _ _ Eq_sty) s0)
  | SDual s0 =>
      congr_SDual
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  end.

Lemma renRen_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (s : ty) :
  ren_ty zeta_pt zeta_sty (ren_ty xi_pt xi_sty s) =
  ren_ty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_ty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ty zeta_pt zeta_sty) (ren_ty xi_pt xi_sty))
    (ren_ty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s =>
       compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (s : sty) :
  ren_sty zeta_pt zeta_sty (ren_sty xi_pt xi_sty s) =
  ren_sty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_sty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_sty zeta_pt zeta_sty) (ren_sty xi_pt xi_sty))
    (ren_sty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s =>
       compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) (s : ty) :
  subst_ty tau_pt tau_sty (ren_ty xi_pt xi_sty s) =
  subst_ty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) :
  pointwise_relation _ eq
    (funcomp (subst_ty tau_pt tau_sty) (ren_ty xi_pt xi_sty))
    (subst_ty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty)).
Proof.
exact (fun s =>
       compRenSubst_ty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) (s : sty) :
  subst_sty tau_pt tau_sty (ren_sty xi_pt xi_sty s) =
  subst_sty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) :
  pointwise_relation _ eq
    (funcomp (subst_sty tau_pt tau_sty) (ren_sty xi_pt xi_sty))
    (subst_sty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty)).
Proof.
exact (fun s =>
       compRenSubst_sty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (s : ty) :
  ren_ty zeta_pt zeta_sty (subst_ty sigma_pt sigma_sty s) =
  subst_ty (funcomp (ren_pt zeta_pt) sigma_pt)
    (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ty_pointwise (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ty zeta_pt zeta_sty) (subst_ty sigma_pt sigma_sty))
    (subst_ty (funcomp (ren_pt zeta_pt) sigma_pt)
       (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) (s : sty) :
  ren_sty zeta_pt zeta_sty (subst_sty sigma_pt sigma_sty s) =
  subst_sty (funcomp (ren_pt zeta_pt) sigma_pt)
    (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_sty_pointwise (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (zeta_pt : nat -> nat) (zeta_sty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_sty zeta_pt zeta_sty) (subst_sty sigma_pt sigma_sty))
    (subst_sty (funcomp (ren_pt zeta_pt) sigma_pt)
       (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) (s : ty) :
  subst_ty tau_pt tau_sty (subst_ty sigma_pt sigma_sty s) =
  subst_ty (funcomp (subst_pt tau_pt) sigma_pt)
    (funcomp (subst_sty tau_pt tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty_pointwise (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) :
  pointwise_relation _ eq
    (funcomp (subst_ty tau_pt tau_sty) (subst_ty sigma_pt sigma_sty))
    (subst_ty (funcomp (subst_pt tau_pt) sigma_pt)
       (funcomp (subst_sty tau_pt tau_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
  (tau_pt : nat -> pt) (tau_sty : nat -> sty) (s : sty) :
  subst_sty tau_pt tau_sty (subst_sty sigma_pt sigma_sty s) =
  subst_sty (funcomp (subst_pt tau_pt) sigma_pt)
    (funcomp (subst_sty tau_pt tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty_pointwise (sigma_pt : nat -> pt)
  (sigma_sty : nat -> sty) (tau_pt : nat -> pt) (tau_sty : nat -> sty) :
  pointwise_relation _ eq
    (funcomp (subst_sty tau_pt tau_sty) (subst_sty sigma_pt sigma_sty))
    (subst_sty (funcomp (subst_pt tau_pt) sigma_pt)
       (funcomp (subst_sty tau_pt tau_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_pt_sty (xi : nat -> nat) (sigma : nat -> sty)
  (Eq : forall x, funcomp (SVar) xi x = sigma x) :
  forall x, funcomp (SVar) (upRen_pt_sty xi) x = up_pt_sty sigma x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma rinstInst_up_sty_pt (xi : nat -> nat) (sigma : nat -> pt)
  (Eq : forall x, funcomp (PVar) xi x = sigma x) :
  forall x, funcomp (PVar) (upRen_sty_pt xi) x = up_sty_pt sigma x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma rinstInst_up_sty_sty (xi : nat -> nat) (sigma : nat -> sty)
  (Eq : forall x, funcomp (SVar) xi x = sigma x) :
  forall x, funcomp (SVar) (upRen_sty_sty xi) x = up_sty_sty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_sty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(Eq_pt : forall x, funcomp (PVar) xi_pt x = sigma_pt x)
(Eq_sty : forall x, funcomp (SVar) xi_sty x = sigma_sty x) (s : ty) {struct
 s} :
ren_ty xi_pt xi_sty s = subst_ty sigma_pt sigma_sty s :=
  match s with
  | TUnit => congr_TUnit
  | TLolli s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (rinst_inst_ub xi_pt sigma_pt Eq_pt s0)
        (rinst_inst_lb xi_pt sigma_pt Eq_pt s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd s0 s1 =>
      congr_TProd
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TSum s0 s1 =>
      congr_TSum
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TBox s0 s1 s2 =>
      congr_TBox (option_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s0)
        (eq_refl s1)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s2)
  | TSess s0 s1 s2 s3 =>
      congr_TSess
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_pt xi_pt sigma_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP s0 =>
      congr_TExP
        (rinst_inst_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (rinstInst_up_pt_pt _ _ Eq_pt) (rinstInst_up_pt_sty _ _ Eq_sty) s0)
  | TAllP s0 =>
      congr_TAllP
        (rinst_inst_ty (upRen_pt_pt xi_pt) (upRen_pt_sty xi_sty)
           (up_pt_pt sigma_pt) (up_pt_sty sigma_sty)
           (rinstInst_up_pt_pt _ _ Eq_pt) (rinstInst_up_pt_sty _ _ Eq_sty) s0)
  | TAllS s0 =>
      congr_TAllS
        (rinst_inst_ty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (rinstInst_up_sty_pt _ _ Eq_pt) (rinstInst_up_sty_sty _ _ Eq_sty)
           s0)
  | TImp s0 s1 s2 s3 s4 =>
      congr_TImp (rinst_inst_lb xi_pt sigma_pt Eq_pt s0)
        (list_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd s0 s1 s2 s3 =>
      congr_TAnd (rinst_inst_lb xi_pt sigma_pt Eq_pt s0)
        (list_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
  end
with rinst_inst_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat)
(sigma_pt : nat -> pt) (sigma_sty : nat -> sty)
(Eq_pt : forall x, funcomp (PVar) xi_pt x = sigma_pt x)
(Eq_sty : forall x, funcomp (SVar) xi_sty x = sigma_sty x) (s : sty) {struct
 s} :
ren_sty xi_pt xi_sty s = subst_sty sigma_pt sigma_sty s :=
  match s with
  | SVar s0 => Eq_sty s0
  | SRcv s0 =>
      congr_SRcv
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSnd s0 =>
      congr_SSnd
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SEnd => congr_SEnd
  | SMu s0 =>
      congr_SMu
        (rinst_inst_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (rinstInst_up_sty_pt _ _ Eq_pt) (rinstInst_up_sty_sty _ _ Eq_sty)
           s0)
  | SDual s0 =>
      congr_SDual
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSkip => congr_SSkip
  | SSeq s0 s1 =>
      congr_SSeq
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SPlus s0 s1 =>
      congr_SPlus
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SWith s0 s1 =>
      congr_SWith
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  end.

Lemma rinstInst'_ty (xi_pt : nat -> nat) (xi_sty : nat -> nat) (s : ty) :
  ren_ty xi_pt xi_sty s =
  subst_ty (funcomp (PVar) xi_pt) (funcomp (SVar) xi_sty) s.
Proof.
exact (rinst_inst_ty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat) :
  pointwise_relation _ eq (ren_ty xi_pt xi_sty)
    (subst_ty (funcomp (PVar) xi_pt) (funcomp (SVar) xi_sty)).
Proof.
exact (fun s =>
       rinst_inst_ty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat) (s : sty) :
  ren_sty xi_pt xi_sty s =
  subst_sty (funcomp (PVar) xi_pt) (funcomp (SVar) xi_sty) s.
Proof.
exact (rinst_inst_sty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_sty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat) :
  pointwise_relation _ eq (ren_sty xi_pt xi_sty)
    (subst_sty (funcomp (PVar) xi_pt) (funcomp (SVar) xi_sty)).
Proof.
exact (fun s =>
       rinst_inst_sty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_ty (s : ty) : subst_ty (PVar) (SVar) s = s.
Proof.
exact (idSubst_ty (PVar) (SVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_ty_pointwise :
  pointwise_relation _ eq (subst_ty (PVar) (SVar)) id.
Proof.
exact (fun s =>
       idSubst_ty (PVar) (SVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_sty (s : sty) : subst_sty (PVar) (SVar) s = s.
Proof.
exact (idSubst_sty (PVar) (SVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_sty_pointwise :
  pointwise_relation _ eq (subst_sty (PVar) (SVar)) id.
Proof.
exact (fun s =>
       idSubst_sty (PVar) (SVar) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ty (s : ty) : ren_ty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id id s)).
Qed.

Lemma rinstId'_ty_pointwise : pointwise_relation _ eq (@ren_ty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id id s)).
Qed.

Lemma rinstId'_sty (s : sty) : ren_sty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id id s)).
Qed.

Lemma rinstId'_sty_pointwise : pointwise_relation _ eq (@ren_sty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id id s)).
Qed.

Lemma varL'_sty (sigma_pt : nat -> pt) (sigma_sty : nat -> sty) (x : nat) :
  subst_sty sigma_pt sigma_sty (SVar x) = sigma_sty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_sty_pointwise (sigma_pt : nat -> pt) (sigma_sty : nat -> sty) :
  pointwise_relation _ eq (funcomp (subst_sty sigma_pt sigma_sty) (SVar))
    sigma_sty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_sty (xi_pt : nat -> nat) (xi_sty : nat -> nat) (x : nat) :
  ren_sty xi_pt xi_sty (SVar x) = SVar (xi_sty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_sty_pointwise (xi_pt : nat -> nat) (xi_sty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_sty xi_pt xi_sty) (SVar))
    (funcomp (SVar) xi_sty).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_sty X Y :=
    up_sty : X -> Y.

Class Up_ty X Y :=
    up_ty : X -> Y.

Class Up_ub X Y :=
    up_ub : X -> Y.

Class Up_lb X Y :=
    up_lb : X -> Y.

Class Up_pt X Y :=
    up_pt : X -> Y.

#[global] Instance Subst_sty : (Subst2 _ _ _ _) := @subst_sty.

#[global] Instance Subst_ty : (Subst2 _ _ _ _) := @subst_ty.

#[global] Instance Up_sty_sty : (Up_sty _ _) := @up_sty_sty.

#[global] Instance Up_sty_pt : (Up_pt _ _) := @up_sty_pt.

#[global] Instance Up_pt_sty : (Up_sty _ _) := @up_pt_sty.

#[global] Instance Ren_sty : (Ren2 _ _ _ _) := @ren_sty.

#[global] Instance Ren_ty : (Ren2 _ _ _ _) := @ren_ty.

#[global] Instance VarInstance_sty : (Var _ _) := @SVar.

#[global] Instance Subst_ub : (Subst1 _ _ _) := @subst_ub.

#[global] Instance Ren_ub : (Ren1 _ _ _) := @ren_ub.

#[global] Instance Subst_lb : (Subst1 _ _ _) := @subst_lb.

#[global] Instance Ren_lb : (Ren1 _ _ _) := @ren_lb.

#[global] Instance Subst_pt : (Subst1 _ _ _) := @subst_pt.

#[global] Instance Up_pt_pt : (Up_pt _ _) := @up_pt_pt.

#[global] Instance Ren_pt : (Ren1 _ _ _) := @ren_pt.

#[global]
Instance VarInstance_pt : (Var _ _) := @PVar.

Notation "s [ sigma_pt ; sigma_sty ]" := (subst_sty sigma_pt sigma_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__sty" := up_sty (only printing)  : subst_scope.

Notation "s [ sigma_pt ; sigma_sty ]" := (subst_ty sigma_pt sigma_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ty" := up_ty (only printing)  : subst_scope.

Notation "↑__sty" := up_sty_sty (only printing)  : subst_scope.

Notation "↑__pt" := up_sty_pt (only printing)  : subst_scope.

Notation "↑__sty" := up_pt_sty (only printing)  : subst_scope.

Notation "s ⟨ xi_pt ; xi_sty ⟩" := (ren_sty xi_pt xi_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_pt ; xi_sty ⟩" := (ren_ty xi_pt xi_sty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := SVar ( at level 1, only printing)  : subst_scope.

Notation "x '__sty'" := (@ids _ _ VarInstance_sty x)
( at level 5, format "x __sty", only printing)  : subst_scope.

Notation "x '__sty'" := (SVar x) ( at level 5, format "x __sty")  :
subst_scope.

Notation "s [ sigma_pt ]" := (subst_ub sigma_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ub" := up_ub (only printing)  : subst_scope.

Notation "s ⟨ xi_pt ⟩" := (ren_ub xi_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s [ sigma_pt ]" := (subst_lb sigma_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__lb" := up_lb (only printing)  : subst_scope.

Notation "s ⟨ xi_pt ⟩" := (ren_lb xi_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s [ sigma_pt ]" := (subst_pt sigma_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__pt" := up_pt (only printing)  : subst_scope.

Notation "↑__pt" := up_pt_pt (only printing)  : subst_scope.

Notation "s ⟨ xi_pt ⟩" := (ren_pt xi_pt s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := PVar ( at level 1, only printing)  : subst_scope.

Notation "x '__pt'" := (@ids _ _ VarInstance_pt x)
( at level 5, format "x __pt", only printing)  : subst_scope.

Notation "x '__pt'" := (PVar x) ( at level 5, format "x __pt")  : subst_scope.

#[global]
Instance subst_sty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_sty f_pt f_sty s = subst_sty g_pt g_sty t')
         (ext_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_sty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       ext_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance subst_ty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_ty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_ty f_pt f_sty s = subst_ty g_pt g_sty t')
         (ext_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_ty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_ty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       ext_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance ren_sty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_sty f_pt f_sty s = ren_sty g_pt g_sty t')
         (extRen_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_sty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       extRen_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance ren_ty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_ty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_ty f_pt f_sty s = ren_ty g_pt g_sty t')
         (extRen_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_ty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_ty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       extRen_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance subst_ub_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_ub)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_ub f_pt s = subst_ub g_pt t')
         (ext_ub f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_ub_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_ub)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_ub f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_ub_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_ub)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_ub f_pt s = ren_ub g_pt t')
         (extRen_ub f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_ub_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_ub)).
Proof.
exact (fun f_pt g_pt Eq_pt s => extRen_ub f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance subst_lb_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_lb)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_lb f_pt s = subst_lb g_pt t')
         (ext_lb f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_lb_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_lb)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_lb f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_lb_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_lb)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_lb f_pt s = ren_lb g_pt t')
         (extRen_lb f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_lb_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_lb)).
Proof.
exact (fun f_pt g_pt Eq_pt s => extRen_lb f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance subst_pt_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_pt f_pt s = subst_pt g_pt t')
         (ext_pt f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_pt_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_pt f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_pt_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_pt f_pt s = ren_pt g_pt t')
         (extRen_pt f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_pt_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => extRen_pt f_pt g_pt Eq_pt s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_pt, Var, ids, Ren_pt, Ren1, ren1,
                      Up_pt_pt, Up_pt, up_pt, Subst_pt, Subst1, subst1,
                      Ren_lb, Ren1, ren1, Subst_lb, Subst1, subst1, Ren_ub,
                      Ren1, ren1, Subst_ub, Subst1, subst1, VarInstance_sty,
                      Var, ids, Ren_ty, Ren2, ren2, Ren_sty, Ren2, ren2,
                      Up_pt_sty, Up_sty, up_sty, Up_sty_pt, Up_pt, up_pt,
                      Up_sty_sty, Up_sty, up_sty, Subst_ty, Subst2, subst2,
                      Subst_sty, Subst2, subst2.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_pt, Var, ids,
                                            Ren_pt, Ren1, ren1, Up_pt_pt,
                                            Up_pt, up_pt, Subst_pt, Subst1,
                                            subst1, Ren_lb, Ren1, ren1,
                                            Subst_lb, Subst1, subst1, Ren_ub,
                                            Ren1, ren1, Subst_ub, Subst1,
                                            subst1, VarInstance_sty, Var,
                                            ids, Ren_ty, Ren2, ren2, Ren_sty,
                                            Ren2, ren2, Up_pt_sty, Up_sty,
                                            up_sty, Up_sty_pt, Up_pt, up_pt,
                                            Up_sty_sty, Up_sty, up_sty,
                                            Subst_ty, Subst2, subst2,
                                            Subst_sty, Subst2, subst2 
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
                 | progress setoid_rewrite substSubst_ub_pointwise
                 | progress setoid_rewrite substSubst_ub
                 | progress setoid_rewrite substRen_ub_pointwise
                 | progress setoid_rewrite substRen_ub
                 | progress setoid_rewrite renSubst_ub_pointwise
                 | progress setoid_rewrite renSubst_ub
                 | progress setoid_rewrite renRen'_ub_pointwise
                 | progress setoid_rewrite renRen_ub
                 | progress setoid_rewrite substSubst_lb_pointwise
                 | progress setoid_rewrite substSubst_lb
                 | progress setoid_rewrite substRen_lb_pointwise
                 | progress setoid_rewrite substRen_lb
                 | progress setoid_rewrite renSubst_lb_pointwise
                 | progress setoid_rewrite renSubst_lb
                 | progress setoid_rewrite renRen'_lb_pointwise
                 | progress setoid_rewrite renRen_lb
                 | progress setoid_rewrite substSubst_pt_pointwise
                 | progress setoid_rewrite substSubst_pt
                 | progress setoid_rewrite substRen_pt_pointwise
                 | progress setoid_rewrite substRen_pt
                 | progress setoid_rewrite renSubst_pt_pointwise
                 | progress setoid_rewrite renSubst_pt
                 | progress setoid_rewrite renRen'_pt_pointwise
                 | progress setoid_rewrite renRen_pt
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
                 | progress setoid_rewrite rinstId'_ub_pointwise
                 | progress setoid_rewrite rinstId'_ub
                 | progress setoid_rewrite instId'_ub_pointwise
                 | progress setoid_rewrite instId'_ub
                 | progress setoid_rewrite rinstId'_lb_pointwise
                 | progress setoid_rewrite rinstId'_lb
                 | progress setoid_rewrite instId'_lb_pointwise
                 | progress setoid_rewrite instId'_lb
                 | progress setoid_rewrite varLRen'_pt_pointwise
                 | progress setoid_rewrite varLRen'_pt
                 | progress setoid_rewrite varL'_pt_pointwise
                 | progress setoid_rewrite varL'_pt
                 | progress setoid_rewrite rinstId'_pt_pointwise
                 | progress setoid_rewrite rinstId'_pt
                 | progress setoid_rewrite instId'_pt_pointwise
                 | progress setoid_rewrite instId'_pt
                 | progress
                    unfold up_sty_sty, up_sty_pt, up_pt_sty, upRen_sty_sty,
                     upRen_sty_pt, upRen_pt_sty, up_pt_pt, upRen_pt_pt,
                     up_ren
                 | progress
                    cbn[subst_sty subst_ty ren_sty ren_ty subst_ub ren_ub
                       subst_lb ren_lb subst_pt ren_pt]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_pt, Var, ids, Ren_pt, Ren1, ren1,
                  Up_pt_pt, Up_pt, up_pt, Subst_pt, Subst1, subst1, Ren_lb,
                  Ren1, ren1, Subst_lb, Subst1, subst1, Ren_ub, Ren1, ren1,
                  Subst_ub, Subst1, subst1, VarInstance_sty, Var, ids,
                  Ren_ty, Ren2, ren2, Ren_sty, Ren2, ren2, Up_pt_sty, Up_sty,
                  up_sty, Up_sty_pt, Up_pt, up_pt, Up_sty_sty, Up_sty,
                  up_sty, Subst_ty, Subst2, subst2, Subst_sty, Subst2, subst2
                  in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_sty_pointwise;
                  try setoid_rewrite rinstInst'_sty;
                  try setoid_rewrite rinstInst'_ty_pointwise;
                  try setoid_rewrite rinstInst'_ty;
                  try setoid_rewrite rinstInst'_ub_pointwise;
                  try setoid_rewrite rinstInst'_ub;
                  try setoid_rewrite rinstInst'_lb_pointwise;
                  try setoid_rewrite rinstInst'_lb;
                  try setoid_rewrite rinstInst'_pt_pointwise;
                  try setoid_rewrite rinstInst'_pt.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_sty_pointwise;
                  try setoid_rewrite_left rinstInst'_sty;
                  try setoid_rewrite_left rinstInst'_ty_pointwise;
                  try setoid_rewrite_left rinstInst'_ty;
                  try setoid_rewrite_left rinstInst'_ub_pointwise;
                  try setoid_rewrite_left rinstInst'_ub;
                  try setoid_rewrite_left rinstInst'_lb_pointwise;
                  try setoid_rewrite_left rinstInst'_lb;
                  try setoid_rewrite_left rinstInst'_pt_pointwise;
                  try setoid_rewrite_left rinstInst'_pt.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_sty: rewrite.

#[global] Hint Opaque subst_ty: rewrite.

#[global] Hint Opaque ren_sty: rewrite.

#[global] Hint Opaque ren_ty: rewrite.

#[global] Hint Opaque subst_ub: rewrite.

#[global] Hint Opaque ren_ub: rewrite.

#[global] Hint Opaque subst_lb: rewrite.

#[global] Hint Opaque ren_lb: rewrite.

#[global] Hint Opaque subst_pt: rewrite.

#[global] Hint Opaque ren_pt: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

