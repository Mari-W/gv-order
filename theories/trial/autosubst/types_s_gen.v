From GV.trial.autosubst Require Import core fintype.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require types.Points.
Definition fuel : Type := option nat.
Definition tix : Type := (fuel * fuel)%type.
(** The facts of a constraint speak of the points of its environment
    by index and are never substituted (types/Points.v, [bcs]). *)
Definition facts : Type := GV.types.Points.fact -> Prop.

Module Core.

Inductive pt (n_pt : nat) : Type :=
  | PVar : fin n_pt -> pt n_pt
  | PConst : nat -> pt n_pt
  | PShift : pt n_pt -> pt n_pt
  | PDual : pt n_pt -> pt n_pt
  | PField : pt n_pt -> nat -> pt n_pt.

Lemma congr_PConst {m_pt : nat} {s0 : nat} {t0 : nat} (H0 : s0 = t0) :
  PConst m_pt s0 = PConst m_pt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PConst m_pt x) H0)).
Qed.

Lemma congr_PShift {m_pt : nat} {s0 : pt m_pt} {t0 : pt m_pt} (H0 : s0 = t0)
  : PShift m_pt s0 = PShift m_pt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PShift m_pt x) H0)).
Qed.

Lemma congr_PDual {m_pt : nat} {s0 : pt m_pt} {t0 : pt m_pt} (H0 : s0 = t0) :
  PDual m_pt s0 = PDual m_pt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PDual m_pt x) H0)).
Qed.

Lemma congr_PField {m_pt : nat} {s0 : pt m_pt} {s1 : nat} {t0 : pt m_pt}
  {t1 : nat} (H0 : s0 = t0) (H1 : s1 = t1) :
  PField m_pt s0 s1 = PField m_pt t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PField m_pt x s1) H0))
         (ap (fun x => PField m_pt t0 x) H1)).
Qed.

Lemma upRen_pt_pt {m : nat} {n : nat} (xi : fin m -> fin n) :
  fin (S m) -> fin (S n).
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_list_pt_pt (p : nat) {m : nat} {n : nat} (xi : fin m -> fin n) :
  fin (plus p m) -> fin (plus p n).
Proof.
exact (upRen_p p xi).
Defined.

Fixpoint ren_pt {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
(s : pt m_pt) {struct s} : pt n_pt :=
  match s with
  | PVar _ s0 => PVar n_pt (xi_pt s0)
  | PConst _ s0 => PConst n_pt s0
  | PShift _ s0 => PShift n_pt (ren_pt xi_pt s0)
  | PDual _ s0 => PDual n_pt (ren_pt xi_pt s0)
  | PField _ s0 s1 => PField n_pt (ren_pt xi_pt s0) s1
  end.

Lemma up_pt_pt {m : nat} {n_pt : nat} (sigma : fin m -> pt n_pt) :
  fin (S m) -> pt (S n_pt).
Proof.
exact (scons (PVar (S n_pt) var_zero) (funcomp (ren_pt shift) sigma)).
Defined.

Lemma up_list_pt_pt (p : nat) {m : nat} {n_pt : nat}
  (sigma : fin m -> pt n_pt) : fin (plus p m) -> pt (plus p n_pt).
Proof.
exact (scons_p p (funcomp (PVar (plus p n_pt)) (zero_p p))
         (funcomp (ren_pt (shift_p p)) sigma)).
Defined.

Fixpoint subst_pt {m_pt : nat} {n_pt : nat} (sigma_pt : fin m_pt -> pt n_pt)
(s : pt m_pt) {struct s} : pt n_pt :=
  match s with
  | PVar _ s0 => sigma_pt s0
  | PConst _ s0 => PConst n_pt s0
  | PShift _ s0 => PShift n_pt (subst_pt sigma_pt s0)
  | PDual _ s0 => PDual n_pt (subst_pt sigma_pt s0)
  | PField _ s0 s1 => PField n_pt (subst_pt sigma_pt s0) s1
  end.

Lemma upId_pt_pt {m_pt : nat} (sigma : fin m_pt -> pt m_pt)
  (Eq : forall x, sigma x = PVar m_pt x) :
  forall x, up_pt_pt sigma x = PVar (S m_pt) x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_pt shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upId_list_pt_pt {p : nat} {m_pt : nat} (sigma : fin m_pt -> pt m_pt)
  (Eq : forall x, sigma x = PVar m_pt x) :
  forall x, up_list_pt_pt p sigma x = PVar (plus p m_pt) x.
Proof.
exact (fun n =>
       scons_p_eta (PVar (plus p m_pt))
         (fun n => ap (ren_pt (shift_p p)) (Eq n)) (fun n => eq_refl)).
Qed.

Fixpoint idSubst_pt {m_pt : nat} (sigma_pt : fin m_pt -> pt m_pt)
(Eq_pt : forall x, sigma_pt x = PVar m_pt x) (s : pt m_pt) {struct s} :
subst_pt sigma_pt s = s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 => congr_PShift (idSubst_pt sigma_pt Eq_pt s0)
  | PDual _ s0 => congr_PDual (idSubst_pt sigma_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (idSubst_pt sigma_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma upExtRen_pt_pt {m : nat} {n : nat} (xi : fin m -> fin n)
  (zeta : fin m -> fin n) (Eq : forall x, xi x = zeta x) :
  forall x, upRen_pt_pt xi x = upRen_pt_pt zeta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap shift (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upExtRen_list_pt_pt {p : nat} {m : nat} {n : nat} (xi : fin m -> fin n)
  (zeta : fin m -> fin n) (Eq : forall x, xi x = zeta x) :
  forall x, upRen_list_pt_pt p xi x = upRen_list_pt_pt p zeta x.
Proof.
exact (fun n =>
       scons_p_congr (fun n => eq_refl) (fun n => ap (shift_p p) (Eq n))).
Qed.

Fixpoint extRen_pt {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
(zeta_pt : fin m_pt -> fin n_pt) (Eq_pt : forall x, xi_pt x = zeta_pt x)
(s : pt m_pt) {struct s} : ren_pt xi_pt s = ren_pt zeta_pt s :=
  match s with
  | PVar _ s0 => ap (PVar n_pt) (Eq_pt s0)
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 => congr_PShift (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | PDual _ s0 => congr_PDual (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (extRen_pt xi_pt zeta_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma upExt_pt_pt {m : nat} {n_pt : nat} (sigma : fin m -> pt n_pt)
  (tau : fin m -> pt n_pt) (Eq : forall x, sigma x = tau x) :
  forall x, up_pt_pt sigma x = up_pt_pt tau x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_pt shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upExt_list_pt_pt {p : nat} {m : nat} {n_pt : nat}
  (sigma : fin m -> pt n_pt) (tau : fin m -> pt n_pt)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_list_pt_pt p sigma x = up_list_pt_pt p tau x.
Proof.
exact (fun n =>
       scons_p_congr (fun n => eq_refl)
         (fun n => ap (ren_pt (shift_p p)) (Eq n))).
Qed.

Fixpoint ext_pt {m_pt : nat} {n_pt : nat} (sigma_pt : fin m_pt -> pt n_pt)
(tau_pt : fin m_pt -> pt n_pt) (Eq_pt : forall x, sigma_pt x = tau_pt x)
(s : pt m_pt) {struct s} : subst_pt sigma_pt s = subst_pt tau_pt s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 => congr_PShift (ext_pt sigma_pt tau_pt Eq_pt s0)
  | PDual _ s0 => congr_PDual (ext_pt sigma_pt tau_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (ext_pt sigma_pt tau_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma up_ren_ren_pt_pt {k : nat} {l : nat} {m : nat} (xi : fin k -> fin l)
  (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_pt_pt zeta) (upRen_pt_pt xi) x = upRen_pt_pt rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_list_pt_pt {p : nat} {k : nat} {l : nat} {m : nat}
  (xi : fin k -> fin l) (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_list_pt_pt p zeta) (upRen_list_pt_pt p xi) x =
  upRen_list_pt_pt p rho x.
Proof.
exact (up_ren_ren_p Eq).
Qed.

Fixpoint compRenRen_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
(xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
(rho_pt : fin m_pt -> fin l_pt)
(Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x) (s : pt m_pt) {struct
 s} :
ren_pt zeta_pt (ren_pt xi_pt s) = ren_pt rho_pt s :=
  match s with
  | PVar _ s0 => ap (PVar l_pt) (Eq_pt s0)
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 => congr_PShift (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | PDual _ s0 => congr_PDual (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma up_ren_subst_pt_pt {k : nat} {l : nat} {m_pt : nat}
  (xi : fin k -> fin l) (tau : fin l -> pt m_pt) (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_pt_pt tau) (upRen_pt_pt xi) x = up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_pt shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma up_ren_subst_list_pt_pt {p : nat} {k : nat} {l : nat} {m_pt : nat}
  (xi : fin k -> fin l) (tau : fin l -> pt m_pt) (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_list_pt_pt p tau) (upRen_list_pt_pt p xi) x =
  up_list_pt_pt p theta x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ _ n)
         (scons_p_congr (fun z => scons_p_head' _ _ z)
            (fun z =>
             eq_trans (scons_p_tail' _ _ (xi z))
               (ap (ren_pt (shift_p p)) (Eq z))))).
Qed.

Fixpoint compRenSubst_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
(xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt)
(theta_pt : fin m_pt -> pt l_pt)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : pt m_pt) {struct
 s} :
subst_pt tau_pt (ren_pt xi_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 =>
      congr_PShift (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | PDual _ s0 =>
      congr_PDual (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma up_subst_ren_pt_pt {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (zeta_pt : fin l_pt -> fin m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (ren_pt zeta_pt) sigma x = theta x) :
  forall x,
  funcomp (ren_pt (upRen_pt_pt zeta_pt)) (up_pt_pt sigma) x =
  up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n =>
           eq_trans
             (compRenRen_pt shift (upRen_pt_pt zeta_pt)
                (funcomp shift zeta_pt) (fun x => eq_refl) (sigma fin_n))
             (eq_trans
                (eq_sym
                   (compRenRen_pt zeta_pt shift (funcomp shift zeta_pt)
                      (fun x => eq_refl) (sigma fin_n)))
                (ap (ren_pt shift) (Eq fin_n)))
       | None => eq_refl
       end).
Qed.

Lemma up_subst_ren_list_pt_pt {p : nat} {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (zeta_pt : fin l_pt -> fin m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (ren_pt zeta_pt) sigma x = theta x) :
  forall x,
  funcomp (ren_pt (upRen_list_pt_pt p zeta_pt)) (up_list_pt_pt p sigma) x =
  up_list_pt_pt p theta x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ _ n)
         (scons_p_congr
            (fun x => ap (PVar (plus p m_pt)) (scons_p_head' _ _ x))
            (fun n =>
             eq_trans
               (compRenRen_pt (shift_p p) (upRen_list_pt_pt p zeta_pt)
                  (funcomp (shift_p p) zeta_pt)
                  (fun x => scons_p_tail' _ _ x) (sigma n))
               (eq_trans
                  (eq_sym
                     (compRenRen_pt zeta_pt (shift_p p)
                        (funcomp (shift_p p) zeta_pt) (fun x => eq_refl)
                        (sigma n)))
                  (ap (ren_pt (shift_p p)) (Eq n)))))).
Qed.

Fixpoint compSubstRen_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
(sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
(theta_pt : fin m_pt -> pt l_pt)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
(s : pt m_pt) {struct s} :
ren_pt zeta_pt (subst_pt sigma_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 =>
      congr_PShift (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | PDual _ s0 =>
      congr_PDual (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma up_subst_subst_pt_pt {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (tau_pt : fin l_pt -> pt m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (subst_pt tau_pt) sigma x = theta x) :
  forall x,
  funcomp (subst_pt (up_pt_pt tau_pt)) (up_pt_pt sigma) x = up_pt_pt theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n =>
           eq_trans
             (compRenSubst_pt shift (up_pt_pt tau_pt)
                (funcomp (up_pt_pt tau_pt) shift) (fun x => eq_refl)
                (sigma fin_n))
             (eq_trans
                (eq_sym
                   (compSubstRen_pt tau_pt shift
                      (funcomp (ren_pt shift) tau_pt) (fun x => eq_refl)
                      (sigma fin_n)))
                (ap (ren_pt shift) (Eq fin_n)))
       | None => eq_refl
       end).
Qed.

Lemma up_subst_subst_list_pt_pt {p : nat} {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (tau_pt : fin l_pt -> pt m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (subst_pt tau_pt) sigma x = theta x) :
  forall x,
  funcomp (subst_pt (up_list_pt_pt p tau_pt)) (up_list_pt_pt p sigma) x =
  up_list_pt_pt p theta x.
Proof.
exact (fun n =>
       eq_trans
         (scons_p_comp' (funcomp (PVar (plus p l_pt)) (zero_p p)) _ _ n)
         (scons_p_congr
            (fun x => scons_p_head' _ (fun z => ren_pt (shift_p p) _) x)
            (fun n =>
             eq_trans
               (compRenSubst_pt (shift_p p) (up_list_pt_pt p tau_pt)
                  (funcomp (up_list_pt_pt p tau_pt) (shift_p p))
                  (fun x => eq_refl) (sigma n))
               (eq_trans
                  (eq_sym
                     (compSubstRen_pt tau_pt (shift_p p) _
                        (fun x => eq_sym (scons_p_tail' _ _ x)) (sigma n)))
                  (ap (ren_pt (shift_p p)) (Eq n)))))).
Qed.

Fixpoint compSubstSubst_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
(sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
(theta_pt : fin m_pt -> pt l_pt)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(s : pt m_pt) {struct s} :
subst_pt tau_pt (subst_pt sigma_pt s) = subst_pt theta_pt s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 =>
      congr_PShift (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | PDual _ s0 =>
      congr_PDual (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
        (eq_refl s1)
  end.

Lemma renRen_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : pt m_pt) :
  ren_pt zeta_pt (ren_pt xi_pt s) = ren_pt (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_pt xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_pt_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_pt zeta_pt) (ren_pt xi_pt))
    (ren_pt (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_pt xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) (s : pt m_pt)
  : subst_pt tau_pt (ren_pt xi_pt s) = subst_pt (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_pt xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_pt_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_pt tau_pt) (ren_pt xi_pt))
    (subst_pt (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_pt xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : pt m_pt) :
  ren_pt zeta_pt (subst_pt sigma_pt s) =
  subst_pt (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_pt sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_pt_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_pt zeta_pt) (subst_pt sigma_pt))
    (subst_pt (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_pt sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_pt {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (s : pt m_pt) :
  subst_pt tau_pt (subst_pt sigma_pt s) =
  subst_pt (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_pt sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_pt_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_pt tau_pt) (subst_pt sigma_pt))
    (subst_pt (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_pt sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_pt_pt {m : nat} {n_pt : nat} (xi : fin m -> fin n_pt)
  (sigma : fin m -> pt n_pt)
  (Eq : forall x, funcomp (PVar n_pt) xi x = sigma x) :
  forall x, funcomp (PVar (S n_pt)) (upRen_pt_pt xi) x = up_pt_pt sigma x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_pt shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma rinstInst_up_list_pt_pt {p : nat} {m : nat} {n_pt : nat}
  (xi : fin m -> fin n_pt) (sigma : fin m -> pt n_pt)
  (Eq : forall x, funcomp (PVar n_pt) xi x = sigma x) :
  forall x,
  funcomp (PVar (plus p n_pt)) (upRen_list_pt_pt p xi) x =
  up_list_pt_pt p sigma x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ (PVar (plus p n_pt)) n)
         (scons_p_congr (fun z => eq_refl)
            (fun n => ap (ren_pt (shift_p p)) (Eq n)))).
Qed.

Fixpoint rinst_inst_pt {m_pt : nat} {n_pt : nat}
(xi_pt : fin m_pt -> fin n_pt) (sigma_pt : fin m_pt -> pt n_pt)
(Eq_pt : forall x, funcomp (PVar n_pt) xi_pt x = sigma_pt x) (s : pt m_pt)
{struct s} : ren_pt xi_pt s = subst_pt sigma_pt s :=
  match s with
  | PVar _ s0 => Eq_pt s0
  | PConst _ s0 => congr_PConst (eq_refl s0)
  | PShift _ s0 => congr_PShift (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | PDual _ s0 => congr_PDual (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | PField _ s0 s1 =>
      congr_PField (rinst_inst_pt xi_pt sigma_pt Eq_pt s0) (eq_refl s1)
  end.

Lemma rinstInst'_pt {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (s : pt m_pt) : ren_pt xi_pt s = subst_pt (funcomp (PVar n_pt) xi_pt) s.
Proof.
exact (rinst_inst_pt xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_pt_pointwise {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) :
  pointwise_relation _ eq (ren_pt xi_pt)
    (subst_pt (funcomp (PVar n_pt) xi_pt)).
Proof.
exact (fun s => rinst_inst_pt xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_pt {m_pt : nat} (s : pt m_pt) : subst_pt (PVar m_pt) s = s.
Proof.
exact (idSubst_pt (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma instId'_pt_pointwise {m_pt : nat} :
  pointwise_relation _ eq (subst_pt (PVar m_pt)) id.
Proof.
exact (fun s => idSubst_pt (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_pt {m_pt : nat} (s : pt m_pt) : ren_pt id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_pt s) (rinstInst'_pt id s)).
Qed.

Lemma rinstId'_pt_pointwise {m_pt : nat} :
  pointwise_relation _ eq (@ren_pt m_pt m_pt id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_pt s) (rinstInst'_pt id s)).
Qed.

Lemma varL'_pt {m_pt : nat} {n_pt : nat} (sigma_pt : fin m_pt -> pt n_pt)
  (x : fin m_pt) : subst_pt sigma_pt (PVar m_pt x) = sigma_pt x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_pt_pointwise {m_pt : nat} {n_pt : nat}
  (sigma_pt : fin m_pt -> pt n_pt) :
  pointwise_relation _ eq (funcomp (subst_pt sigma_pt) (PVar m_pt)) sigma_pt.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_pt {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (x : fin m_pt) : ren_pt xi_pt (PVar m_pt x) = PVar n_pt (xi_pt x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_pt_pointwise {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) :
  pointwise_relation _ eq (funcomp (ren_pt xi_pt) (PVar m_pt))
    (funcomp (PVar n_pt) xi_pt).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive lb (n_pt : nat) : Type :=
  | LNone : lb n_pt
  | LBot : lb n_pt
  | LPt : pt n_pt -> lb n_pt.

Lemma congr_LNone {m_pt : nat} : LNone m_pt = LNone m_pt.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LBot {m_pt : nat} : LBot m_pt = LBot m_pt.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LPt {m_pt : nat} {s0 : pt m_pt} {t0 : pt m_pt} (H0 : s0 = t0) :
  LPt m_pt s0 = LPt m_pt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => LPt m_pt x) H0)).
Qed.

Definition ren_lb {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (s : lb m_pt) : lb n_pt :=
  match s with
  | LNone _ => LNone n_pt
  | LBot _ => LBot n_pt
  | LPt _ s0 => LPt n_pt (ren_pt xi_pt s0)
  end.

Definition subst_lb {m_pt : nat} {n_pt : nat}
  (sigma_pt : fin m_pt -> pt n_pt) (s : lb m_pt) : lb n_pt :=
  match s with
  | LNone _ => LNone n_pt
  | LBot _ => LBot n_pt
  | LPt _ s0 => LPt n_pt (subst_pt sigma_pt s0)
  end.

Definition idSubst_lb {m_pt : nat} (sigma_pt : fin m_pt -> pt m_pt)
  (Eq_pt : forall x, sigma_pt x = PVar m_pt x) (s : lb m_pt) :
  subst_lb sigma_pt s = s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (idSubst_pt sigma_pt Eq_pt s0)
  end.

Definition extRen_lb {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (zeta_pt : fin m_pt -> fin n_pt) (Eq_pt : forall x, xi_pt x = zeta_pt x)
  (s : lb m_pt) : ren_lb xi_pt s = ren_lb zeta_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (extRen_pt xi_pt zeta_pt Eq_pt s0)
  end.

Definition ext_lb {m_pt : nat} {n_pt : nat} (sigma_pt : fin m_pt -> pt n_pt)
  (tau_pt : fin m_pt -> pt n_pt) (Eq_pt : forall x, sigma_pt x = tau_pt x)
  (s : lb m_pt) : subst_lb sigma_pt s = subst_lb tau_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (ext_pt sigma_pt tau_pt Eq_pt s0)
  end.

Definition compRenRen_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (rho_pt : fin m_pt -> fin l_pt)
  (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x) (s : lb m_pt) :
  ren_lb zeta_pt (ren_lb xi_pt s) = ren_lb rho_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  end.

Definition compRenSubst_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : lb m_pt) :
  subst_lb tau_pt (ren_lb xi_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  end.

Definition compSubstRen_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
  (s : lb m_pt) :
  ren_lb zeta_pt (subst_lb sigma_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 =>
      congr_LPt (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  end.

Definition compSubstSubst_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
  (s : lb m_pt) :
  subst_lb tau_pt (subst_lb sigma_pt s) = subst_lb theta_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 =>
      congr_LPt (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  end.

Lemma renRen_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : lb m_pt) :
  ren_lb zeta_pt (ren_lb xi_pt s) = ren_lb (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_lb xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_lb_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_lb zeta_pt) (ren_lb xi_pt))
    (ren_lb (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_lb xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) (s : lb m_pt)
  : subst_lb tau_pt (ren_lb xi_pt s) = subst_lb (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_lb xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lb_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_lb tau_pt) (ren_lb xi_pt))
    (subst_lb (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_lb xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : lb m_pt) :
  ren_lb zeta_pt (subst_lb sigma_pt s) =
  subst_lb (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_lb sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lb_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_lb zeta_pt) (subst_lb sigma_pt))
    (subst_lb (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_lb sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lb {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (s : lb m_pt) :
  subst_lb tau_pt (subst_lb sigma_pt s) =
  subst_lb (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_lb sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lb_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_lb tau_pt) (subst_lb sigma_pt))
    (subst_lb (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_lb sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Definition rinst_inst_lb {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) (sigma_pt : fin m_pt -> pt n_pt)
  (Eq_pt : forall x, funcomp (PVar n_pt) xi_pt x = sigma_pt x) (s : lb m_pt)
  : ren_lb xi_pt s = subst_lb sigma_pt s :=
  match s with
  | LNone _ => congr_LNone
  | LBot _ => congr_LBot
  | LPt _ s0 => congr_LPt (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  end.

Lemma rinstInst'_lb {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (s : lb m_pt) : ren_lb xi_pt s = subst_lb (funcomp (PVar n_pt) xi_pt) s.
Proof.
exact (rinst_inst_lb xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_lb_pointwise {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) :
  pointwise_relation _ eq (ren_lb xi_pt)
    (subst_lb (funcomp (PVar n_pt) xi_pt)).
Proof.
exact (fun s => rinst_inst_lb xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_lb {m_pt : nat} (s : lb m_pt) : subst_lb (PVar m_pt) s = s.
Proof.
exact (idSubst_lb (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma instId'_lb_pointwise {m_pt : nat} :
  pointwise_relation _ eq (subst_lb (PVar m_pt)) id.
Proof.
exact (fun s => idSubst_lb (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_lb {m_pt : nat} (s : lb m_pt) : ren_lb id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_lb s) (rinstInst'_lb id s)).
Qed.

Lemma rinstId'_lb_pointwise {m_pt : nat} :
  pointwise_relation _ eq (@ren_lb m_pt m_pt id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_lb s) (rinstInst'_lb id s)).
Qed.

Inductive ub (n_pt : nat) : Type :=
  | UNone : ub n_pt
  | UPt : pt n_pt -> ub n_pt
  | UTop : ub n_pt.

Lemma congr_UNone {m_pt : nat} : UNone m_pt = UNone m_pt.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UPt {m_pt : nat} {s0 : pt m_pt} {t0 : pt m_pt} (H0 : s0 = t0) :
  UPt m_pt s0 = UPt m_pt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UPt m_pt x) H0)).
Qed.

Lemma congr_UTop {m_pt : nat} : UTop m_pt = UTop m_pt.
Proof.
exact (eq_refl).
Qed.

Definition ren_ub {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (s : ub m_pt) : ub n_pt :=
  match s with
  | UNone _ => UNone n_pt
  | UPt _ s0 => UPt n_pt (ren_pt xi_pt s0)
  | UTop _ => UTop n_pt
  end.

Definition subst_ub {m_pt : nat} {n_pt : nat}
  (sigma_pt : fin m_pt -> pt n_pt) (s : ub m_pt) : ub n_pt :=
  match s with
  | UNone _ => UNone n_pt
  | UPt _ s0 => UPt n_pt (subst_pt sigma_pt s0)
  | UTop _ => UTop n_pt
  end.

Definition idSubst_ub {m_pt : nat} (sigma_pt : fin m_pt -> pt m_pt)
  (Eq_pt : forall x, sigma_pt x = PVar m_pt x) (s : ub m_pt) :
  subst_ub sigma_pt s = s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (idSubst_pt sigma_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition extRen_ub {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (zeta_pt : fin m_pt -> fin n_pt) (Eq_pt : forall x, xi_pt x = zeta_pt x)
  (s : ub m_pt) : ren_ub xi_pt s = ren_ub zeta_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (extRen_pt xi_pt zeta_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition ext_ub {m_pt : nat} {n_pt : nat} (sigma_pt : fin m_pt -> pt n_pt)
  (tau_pt : fin m_pt -> pt n_pt) (Eq_pt : forall x, sigma_pt x = tau_pt x)
  (s : ub m_pt) : subst_ub sigma_pt s = subst_ub tau_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (ext_pt sigma_pt tau_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition compRenRen_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (rho_pt : fin m_pt -> fin l_pt)
  (Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x) (s : ub m_pt) :
  ren_ub zeta_pt (ren_ub xi_pt s) = ren_ub rho_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition compRenSubst_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x) (s : ub m_pt) :
  subst_ub tau_pt (ren_ub xi_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition compSubstRen_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
  (s : ub m_pt) :
  ren_ub zeta_pt (subst_ub sigma_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 =>
      congr_UPt (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Definition compSubstSubst_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (theta_pt : fin m_pt -> pt l_pt)
  (Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
  (s : ub m_pt) :
  subst_ub tau_pt (subst_ub sigma_pt s) = subst_ub theta_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 =>
      congr_UPt (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Lemma renRen_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : ub m_pt) :
  ren_ub zeta_pt (ren_ub xi_pt s) = ren_ub (funcomp zeta_pt xi_pt) s.
Proof.
exact (compRenRen_ub xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_ub_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_ub zeta_pt) (ren_ub xi_pt))
    (ren_ub (funcomp zeta_pt xi_pt)).
Proof.
exact (fun s => compRenRen_ub xi_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) (s : ub m_pt)
  : subst_ub tau_pt (ren_ub xi_pt s) = subst_ub (funcomp tau_pt xi_pt) s.
Proof.
exact (compRenSubst_ub xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ub_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (xi_pt : fin m_pt -> fin k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_ub tau_pt) (ren_ub xi_pt))
    (subst_ub (funcomp tau_pt xi_pt)).
Proof.
exact (fun s => compRenSubst_ub xi_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt)
  (s : ub m_pt) :
  ren_ub zeta_pt (subst_ub sigma_pt s) =
  subst_ub (funcomp (ren_pt zeta_pt) sigma_pt) s.
Proof.
exact (compSubstRen_ub sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ub_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (zeta_pt : fin k_pt -> fin l_pt) :
  pointwise_relation _ eq (funcomp (ren_ub zeta_pt) (subst_ub sigma_pt))
    (subst_ub (funcomp (ren_pt zeta_pt) sigma_pt)).
Proof.
exact (fun s => compSubstRen_ub sigma_pt zeta_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ub {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt)
  (s : ub m_pt) :
  subst_ub tau_pt (subst_ub sigma_pt s) =
  subst_ub (funcomp (subst_pt tau_pt) sigma_pt) s.
Proof.
exact (compSubstSubst_ub sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ub_pointwise {k_pt : nat} {l_pt : nat} {m_pt : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (tau_pt : fin k_pt -> pt l_pt) :
  pointwise_relation _ eq (funcomp (subst_ub tau_pt) (subst_ub sigma_pt))
    (subst_ub (funcomp (subst_pt tau_pt) sigma_pt)).
Proof.
exact (fun s => compSubstSubst_ub sigma_pt tau_pt _ (fun n => eq_refl) s).
Qed.

Definition rinst_inst_ub {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) (sigma_pt : fin m_pt -> pt n_pt)
  (Eq_pt : forall x, funcomp (PVar n_pt) xi_pt x = sigma_pt x) (s : ub m_pt)
  : ren_ub xi_pt s = subst_ub sigma_pt s :=
  match s with
  | UNone _ => congr_UNone
  | UPt _ s0 => congr_UPt (rinst_inst_pt xi_pt sigma_pt Eq_pt s0)
  | UTop _ => congr_UTop
  end.

Lemma rinstInst'_ub {m_pt : nat} {n_pt : nat} (xi_pt : fin m_pt -> fin n_pt)
  (s : ub m_pt) : ren_ub xi_pt s = subst_ub (funcomp (PVar n_pt) xi_pt) s.
Proof.
exact (rinst_inst_ub xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ub_pointwise {m_pt : nat} {n_pt : nat}
  (xi_pt : fin m_pt -> fin n_pt) :
  pointwise_relation _ eq (ren_ub xi_pt)
    (subst_ub (funcomp (PVar n_pt) xi_pt)).
Proof.
exact (fun s => rinst_inst_ub xi_pt _ (fun n => eq_refl) s).
Qed.

Lemma instId'_ub {m_pt : nat} (s : ub m_pt) : subst_ub (PVar m_pt) s = s.
Proof.
exact (idSubst_ub (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma instId'_ub_pointwise {m_pt : nat} :
  pointwise_relation _ eq (subst_ub (PVar m_pt)) id.
Proof.
exact (fun s => idSubst_ub (PVar m_pt) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ub {m_pt : nat} (s : ub m_pt) : ren_ub id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ub s) (rinstInst'_ub id s)).
Qed.

Lemma rinstId'_ub_pointwise {m_pt : nat} :
  pointwise_relation _ eq (@ren_ub m_pt m_pt id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_ub s) (rinstInst'_ub id s)).
Qed.

Inductive ty (n_pt n_sty : nat) : Type :=
  | TUnit : ty n_pt n_sty
  | TLolli :
      ub n_pt ->
      lb n_pt ->
      fuel -> ty n_pt n_sty -> ty n_pt n_sty -> fuel -> ty n_pt n_sty
  | TProd : ty n_pt n_sty -> ty n_pt n_sty -> ty n_pt n_sty
  | TSum : ty n_pt n_sty -> ty n_pt n_sty -> ty n_pt n_sty
  | TBox : option (pt n_pt) -> fuel -> ty n_pt n_sty -> ty n_pt n_sty
  | TSess : sty n_pt n_sty -> pt n_pt -> fuel -> tix -> ty n_pt n_sty
  | TExP : forall n : nat, ty (plus n n_pt) n_sty -> ty n_pt n_sty
  | TAllP : forall n : nat, ty (plus n n_pt) n_sty -> ty n_pt n_sty
  | TAllS : forall k : nat, ty n_pt (plus k n_sty) -> ty n_pt n_sty
  | TImp :
      lb n_pt ->
      list (pt n_pt) -> facts -> ty n_pt n_sty -> fuel -> ty n_pt n_sty
  | TAnd :
      lb n_pt -> list (pt n_pt) -> facts -> ty n_pt n_sty -> ty n_pt n_sty
with sty (n_pt n_sty : nat) : Type :=
  | SVar : fin n_sty -> sty n_pt n_sty
  | SRcv : forall m : nat, ty (plus m n_pt) n_sty -> sty n_pt n_sty
  | SSnd : forall m : nat, ty (plus m n_pt) n_sty -> sty n_pt n_sty
  | SEnd : sty n_pt n_sty
  | SMu : sty n_pt (S n_sty) -> sty n_pt n_sty
  | SDual : sty n_pt n_sty -> sty n_pt n_sty
  | SSkip : sty n_pt n_sty
  | SSeq : sty n_pt n_sty -> sty n_pt n_sty -> sty n_pt n_sty
  | SPlus : sty n_pt n_sty -> sty n_pt n_sty -> sty n_pt n_sty
  | SWith : sty n_pt n_sty -> sty n_pt n_sty -> sty n_pt n_sty.

Lemma congr_TUnit {m_pt m_sty : nat} : TUnit m_pt m_sty = TUnit m_pt m_sty.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TLolli {m_pt m_sty : nat} {s0 : ub m_pt} {s1 : lb m_pt}
  {s2 : fuel} {s3 : ty m_pt m_sty} {s4 : ty m_pt m_sty} {s5 : fuel}
  {t0 : ub m_pt} {t1 : lb m_pt} {t2 : fuel} {t3 : ty m_pt m_sty}
  {t4 : ty m_pt m_sty} {t5 : fuel} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  TLolli m_pt m_sty s0 s1 s2 s3 s4 s5 = TLolli m_pt m_sty t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans
                     (eq_trans eq_refl
                        (ap (fun x => TLolli m_pt m_sty x s1 s2 s3 s4 s5) H0))
                     (ap (fun x => TLolli m_pt m_sty t0 x s2 s3 s4 s5) H1))
                  (ap (fun x => TLolli m_pt m_sty t0 t1 x s3 s4 s5) H2))
               (ap (fun x => TLolli m_pt m_sty t0 t1 t2 x s4 s5) H3))
            (ap (fun x => TLolli m_pt m_sty t0 t1 t2 t3 x s5) H4))
         (ap (fun x => TLolli m_pt m_sty t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_TProd {m_pt m_sty : nat} {s0 : ty m_pt m_sty}
  {s1 : ty m_pt m_sty} {t0 : ty m_pt m_sty} {t1 : ty m_pt m_sty}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  TProd m_pt m_sty s0 s1 = TProd m_pt m_sty t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TProd m_pt m_sty x s1) H0))
         (ap (fun x => TProd m_pt m_sty t0 x) H1)).
Qed.

Lemma congr_TSum {m_pt m_sty : nat} {s0 : ty m_pt m_sty} {s1 : ty m_pt m_sty}
  {t0 : ty m_pt m_sty} {t1 : ty m_pt m_sty} (H0 : s0 = t0) (H1 : s1 = t1) :
  TSum m_pt m_sty s0 s1 = TSum m_pt m_sty t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TSum m_pt m_sty x s1) H0))
         (ap (fun x => TSum m_pt m_sty t0 x) H1)).
Qed.

Lemma congr_TBox {m_pt m_sty : nat} {s0 : option (pt m_pt)} {s1 : fuel}
  {s2 : ty m_pt m_sty} {t0 : option (pt m_pt)} {t1 : fuel}
  {t2 : ty m_pt m_sty} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  TBox m_pt m_sty s0 s1 s2 = TBox m_pt m_sty t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans eq_refl (ap (fun x => TBox m_pt m_sty x s1 s2) H0))
            (ap (fun x => TBox m_pt m_sty t0 x s2) H1))
         (ap (fun x => TBox m_pt m_sty t0 t1 x) H2)).
Qed.

Lemma congr_TSess {m_pt m_sty : nat} {s0 : sty m_pt m_sty} {s1 : pt m_pt}
  {s2 : fuel} {s3 : tix} {t0 : sty m_pt m_sty} {t1 : pt m_pt} {t2 : fuel}
  {t3 : tix} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  TSess m_pt m_sty s0 s1 s2 s3 = TSess m_pt m_sty t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl
                  (ap (fun x => TSess m_pt m_sty x s1 s2 s3) H0))
               (ap (fun x => TSess m_pt m_sty t0 x s2 s3) H1))
            (ap (fun x => TSess m_pt m_sty t0 t1 x s3) H2))
         (ap (fun x => TSess m_pt m_sty t0 t1 t2 x) H3)).
Qed.

Lemma congr_TExP {n : nat} {m_pt m_sty : nat} {s0 : ty (plus n m_pt) m_sty}
  {t0 : ty (plus n m_pt) m_sty} (H0 : s0 = t0) :
  TExP m_pt m_sty n s0 = TExP m_pt m_sty n t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TExP m_pt m_sty n x) H0)).
Qed.

Lemma congr_TAllP {n : nat} {m_pt m_sty : nat} {s0 : ty (plus n m_pt) m_sty}
  {t0 : ty (plus n m_pt) m_sty} (H0 : s0 = t0) :
  TAllP m_pt m_sty n s0 = TAllP m_pt m_sty n t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllP m_pt m_sty n x) H0)).
Qed.

Lemma congr_TAllS {k : nat} {m_pt m_sty : nat} {s0 : ty m_pt (plus k m_sty)}
  {t0 : ty m_pt (plus k m_sty)} (H0 : s0 = t0) :
  TAllS m_pt m_sty k s0 = TAllS m_pt m_sty k t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllS m_pt m_sty k x) H0)).
Qed.

Lemma congr_TImp {m_pt m_sty : nat} {s0 : lb m_pt} {s1 : list (pt m_pt)}
  {s2 : facts} {s3 : ty m_pt m_sty} {s4 : fuel} {t0 : lb m_pt}
  {t1 : list (pt m_pt)} {t2 : facts} {t3 : ty m_pt m_sty} {t4 : fuel}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4)
  : TImp m_pt m_sty s0 s1 s2 s3 s4 = TImp m_pt m_sty t0 t1 t2 t3 t4.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans eq_refl
                     (ap (fun x => TImp m_pt m_sty x s1 s2 s3 s4) H0))
                  (ap (fun x => TImp m_pt m_sty t0 x s2 s3 s4) H1))
               (ap (fun x => TImp m_pt m_sty t0 t1 x s3 s4) H2))
            (ap (fun x => TImp m_pt m_sty t0 t1 t2 x s4) H3))
         (ap (fun x => TImp m_pt m_sty t0 t1 t2 t3 x) H4)).
Qed.

Lemma congr_TAnd {m_pt m_sty : nat} {s0 : lb m_pt} {s1 : list (pt m_pt)}
  {s2 : facts} {s3 : ty m_pt m_sty} {t0 : lb m_pt} {t1 : list (pt m_pt)}
  {t2 : facts} {t3 : ty m_pt m_sty} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) :
  TAnd m_pt m_sty s0 s1 s2 s3 = TAnd m_pt m_sty t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl
                  (ap (fun x => TAnd m_pt m_sty x s1 s2 s3) H0))
               (ap (fun x => TAnd m_pt m_sty t0 x s2 s3) H1))
            (ap (fun x => TAnd m_pt m_sty t0 t1 x s3) H2))
         (ap (fun x => TAnd m_pt m_sty t0 t1 t2 x) H3)).
Qed.

Lemma congr_SRcv {m : nat} {m_pt m_sty : nat} {s0 : ty (plus m m_pt) m_sty}
  {t0 : ty (plus m m_pt) m_sty} (H0 : s0 = t0) :
  SRcv m_pt m_sty m s0 = SRcv m_pt m_sty m t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SRcv m_pt m_sty m x) H0)).
Qed.

Lemma congr_SSnd {m : nat} {m_pt m_sty : nat} {s0 : ty (plus m m_pt) m_sty}
  {t0 : ty (plus m m_pt) m_sty} (H0 : s0 = t0) :
  SSnd m_pt m_sty m s0 = SSnd m_pt m_sty m t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SSnd m_pt m_sty m x) H0)).
Qed.

Lemma congr_SEnd {m_pt m_sty : nat} : SEnd m_pt m_sty = SEnd m_pt m_sty.
Proof.
exact (eq_refl).
Qed.

Lemma congr_SMu {m_pt m_sty : nat} {s0 : sty m_pt (S m_sty)}
  {t0 : sty m_pt (S m_sty)} (H0 : s0 = t0) :
  SMu m_pt m_sty s0 = SMu m_pt m_sty t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SMu m_pt m_sty x) H0)).
Qed.

Lemma congr_SDual {m_pt m_sty : nat} {s0 : sty m_pt m_sty}
  {t0 : sty m_pt m_sty} (H0 : s0 = t0) :
  SDual m_pt m_sty s0 = SDual m_pt m_sty t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => SDual m_pt m_sty x) H0)).
Qed.

Lemma congr_SSkip {m_pt m_sty : nat} : SSkip m_pt m_sty = SSkip m_pt m_sty.
Proof.
exact (eq_refl).
Qed.

Lemma congr_SSeq {m_pt m_sty : nat} {s0 : sty m_pt m_sty}
  {s1 : sty m_pt m_sty} {t0 : sty m_pt m_sty} {t1 : sty m_pt m_sty}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  SSeq m_pt m_sty s0 s1 = SSeq m_pt m_sty t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SSeq m_pt m_sty x s1) H0))
         (ap (fun x => SSeq m_pt m_sty t0 x) H1)).
Qed.

Lemma congr_SPlus {m_pt m_sty : nat} {s0 : sty m_pt m_sty}
  {s1 : sty m_pt m_sty} {t0 : sty m_pt m_sty} {t1 : sty m_pt m_sty}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  SPlus m_pt m_sty s0 s1 = SPlus m_pt m_sty t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SPlus m_pt m_sty x s1) H0))
         (ap (fun x => SPlus m_pt m_sty t0 x) H1)).
Qed.

Lemma congr_SWith {m_pt m_sty : nat} {s0 : sty m_pt m_sty}
  {s1 : sty m_pt m_sty} {t0 : sty m_pt m_sty} {t1 : sty m_pt m_sty}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  SWith m_pt m_sty s0 s1 = SWith m_pt m_sty t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => SWith m_pt m_sty x s1) H0))
         (ap (fun x => SWith m_pt m_sty t0 x) H1)).
Qed.

Lemma upRen_pt_sty {m : nat} {n : nat} (xi : fin m -> fin n) : fin m -> fin n.
Proof.
exact (xi).
Defined.

Lemma upRen_sty_pt {m : nat} {n : nat} (xi : fin m -> fin n) : fin m -> fin n.
Proof.
exact (xi).
Defined.

Lemma upRen_sty_sty {m : nat} {n : nat} (xi : fin m -> fin n) :
  fin (S m) -> fin (S n).
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_list_pt_sty (p : nat) {m : nat} {n : nat} (xi : fin m -> fin n) :
  fin m -> fin n.
Proof.
exact (xi).
Defined.

Lemma upRen_list_sty_pt (p : nat) {m : nat} {n : nat} (xi : fin m -> fin n) :
  fin m -> fin n.
Proof.
exact (xi).
Defined.

Lemma upRen_list_sty_sty (p : nat) {m : nat} {n : nat} (xi : fin m -> fin n)
  : fin (plus p m) -> fin (plus p n).
Proof.
exact (upRen_p p xi).
Defined.

Fixpoint ren_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(s : ty m_pt m_sty) {struct s} : ty n_pt n_sty :=
  match s with
  | TUnit _ _ => TUnit n_pt n_sty
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      TLolli n_pt n_sty (ren_ub xi_pt s0) (ren_lb xi_pt s1) s2
        (ren_ty xi_pt xi_sty s3) (ren_ty xi_pt xi_sty s4) s5
  | TProd _ _ s0 s1 =>
      TProd n_pt n_sty (ren_ty xi_pt xi_sty s0) (ren_ty xi_pt xi_sty s1)
  | TSum _ _ s0 s1 =>
      TSum n_pt n_sty (ren_ty xi_pt xi_sty s0) (ren_ty xi_pt xi_sty s1)
  | TBox _ _ s0 s1 s2 =>
      TBox n_pt n_sty (option_map (ren_pt xi_pt) s0) s1
        (ren_ty xi_pt xi_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      TSess n_pt n_sty (ren_sty xi_pt xi_sty s0) (ren_pt xi_pt s1) s2 s3
  | TExP _ _ n s0 =>
      TExP n_pt n_sty n
        (ren_ty (upRen_list_pt_pt n xi_pt) (upRen_list_pt_sty n xi_sty) s0)
  | TAllP _ _ n s0 =>
      TAllP n_pt n_sty n
        (ren_ty (upRen_list_pt_pt n xi_pt) (upRen_list_pt_sty n xi_sty) s0)
  | TAllS _ _ k s0 =>
      TAllS n_pt n_sty k
        (ren_ty (upRen_list_sty_pt k xi_pt) (upRen_list_sty_sty k xi_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      TImp n_pt n_sty (ren_lb xi_pt s0) (list_map (ren_pt xi_pt) s1) s2
        (ren_ty xi_pt xi_sty s3) s4
  | TAnd _ _ s0 s1 s2 s3 =>
      TAnd n_pt n_sty (ren_lb xi_pt s0) (list_map (ren_pt xi_pt) s1) s2
        (ren_ty xi_pt xi_sty s3)
  end
with ren_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(s : sty m_pt m_sty) {struct s} : sty n_pt n_sty :=
  match s with
  | SVar _ _ s0 => SVar n_pt n_sty (xi_sty s0)
  | SRcv _ _ m s0 =>
      SRcv n_pt n_sty m
        (ren_ty (upRen_list_pt_pt m xi_pt) (upRen_list_pt_sty m xi_sty) s0)
  | SSnd _ _ m s0 =>
      SSnd n_pt n_sty m
        (ren_ty (upRen_list_pt_pt m xi_pt) (upRen_list_pt_sty m xi_sty) s0)
  | SEnd _ _ => SEnd n_pt n_sty
  | SMu _ _ s0 =>
      SMu n_pt n_sty (ren_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty) s0)
  | SDual _ _ s0 => SDual n_pt n_sty (ren_sty xi_pt xi_sty s0)
  | SSkip _ _ => SSkip n_pt n_sty
  | SSeq _ _ s0 s1 =>
      SSeq n_pt n_sty (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  | SPlus _ _ s0 s1 =>
      SPlus n_pt n_sty (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  | SWith _ _ s0 s1 =>
      SWith n_pt n_sty (ren_sty xi_pt xi_sty s0) (ren_sty xi_pt xi_sty s1)
  end.

Lemma up_pt_sty {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) : fin m -> sty (S n_pt) n_sty.
Proof.
exact (funcomp (ren_sty shift id) sigma).
Defined.

Lemma up_sty_pt {m : nat} {n_pt : nat} (sigma : fin m -> pt n_pt) :
  fin m -> pt n_pt.
Proof.
exact (funcomp (ren_pt id) sigma).
Defined.

Lemma up_sty_sty {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) : fin (S m) -> sty n_pt (S n_sty).
Proof.
exact (scons (SVar n_pt (S n_sty) var_zero)
         (funcomp (ren_sty id shift) sigma)).
Defined.

Lemma up_list_pt_sty (p : nat) {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) : fin m -> sty (plus p n_pt) n_sty.
Proof.
exact (funcomp (ren_sty (shift_p p) id) sigma).
Defined.

Lemma up_list_sty_pt (p : nat) {m : nat} {n_pt : nat}
  (sigma : fin m -> pt n_pt) : fin m -> pt n_pt.
Proof.
exact (funcomp (ren_pt id) sigma).
Defined.

Lemma up_list_sty_sty (p : nat) {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) :
  fin (plus p m) -> sty n_pt (plus p n_sty).
Proof.
exact (scons_p p (funcomp (SVar n_pt (plus p n_sty)) (zero_p p))
         (funcomp (ren_sty id (shift_p p)) sigma)).
Defined.

Fixpoint subst_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(s : ty m_pt m_sty) {struct s} : ty n_pt n_sty :=
  match s with
  | TUnit _ _ => TUnit n_pt n_sty
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      TLolli n_pt n_sty (subst_ub sigma_pt s0) (subst_lb sigma_pt s1) s2
        (subst_ty sigma_pt sigma_sty s3) (subst_ty sigma_pt sigma_sty s4) s5
  | TProd _ _ s0 s1 =>
      TProd n_pt n_sty (subst_ty sigma_pt sigma_sty s0)
        (subst_ty sigma_pt sigma_sty s1)
  | TSum _ _ s0 s1 =>
      TSum n_pt n_sty (subst_ty sigma_pt sigma_sty s0)
        (subst_ty sigma_pt sigma_sty s1)
  | TBox _ _ s0 s1 s2 =>
      TBox n_pt n_sty (option_map (subst_pt sigma_pt) s0) s1
        (subst_ty sigma_pt sigma_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      TSess n_pt n_sty (subst_sty sigma_pt sigma_sty s0)
        (subst_pt sigma_pt s1) s2 s3
  | TExP _ _ n s0 =>
      TExP n_pt n_sty n
        (subst_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty) s0)
  | TAllP _ _ n s0 =>
      TAllP n_pt n_sty n
        (subst_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty) s0)
  | TAllS _ _ k s0 =>
      TAllS n_pt n_sty k
        (subst_ty (up_list_sty_pt k sigma_pt) (up_list_sty_sty k sigma_sty)
           s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      TImp n_pt n_sty (subst_lb sigma_pt s0)
        (list_map (subst_pt sigma_pt) s1) s2 (subst_ty sigma_pt sigma_sty s3)
        s4
  | TAnd _ _ s0 s1 s2 s3 =>
      TAnd n_pt n_sty (subst_lb sigma_pt s0)
        (list_map (subst_pt sigma_pt) s1) s2 (subst_ty sigma_pt sigma_sty s3)
  end
with subst_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(s : sty m_pt m_sty) {struct s} : sty n_pt n_sty :=
  match s with
  | SVar _ _ s0 => sigma_sty s0
  | SRcv _ _ m s0 =>
      SRcv n_pt n_sty m
        (subst_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty) s0)
  | SSnd _ _ m s0 =>
      SSnd n_pt n_sty m
        (subst_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty) s0)
  | SEnd _ _ => SEnd n_pt n_sty
  | SMu _ _ s0 =>
      SMu n_pt n_sty
        (subst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty) s0)
  | SDual _ _ s0 => SDual n_pt n_sty (subst_sty sigma_pt sigma_sty s0)
  | SSkip _ _ => SSkip n_pt n_sty
  | SSeq _ _ s0 s1 =>
      SSeq n_pt n_sty (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  | SPlus _ _ s0 s1 =>
      SPlus n_pt n_sty (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  | SWith _ _ s0 s1 =>
      SWith n_pt n_sty (subst_sty sigma_pt sigma_sty s0)
        (subst_sty sigma_pt sigma_sty s1)
  end.

Lemma upId_pt_sty {m_pt m_sty : nat} (sigma : fin m_sty -> sty m_pt m_sty)
  (Eq : forall x, sigma x = SVar m_pt m_sty x) :
  forall x, up_pt_sty sigma x = SVar (S m_pt) m_sty x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma upId_sty_pt {m_pt : nat} (sigma : fin m_pt -> pt m_pt)
  (Eq : forall x, sigma x = PVar m_pt x) :
  forall x, up_sty_pt sigma x = PVar m_pt x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upId_sty_sty {m_pt m_sty : nat} (sigma : fin m_sty -> sty m_pt m_sty)
  (Eq : forall x, sigma x = SVar m_pt m_sty x) :
  forall x, up_sty_sty sigma x = SVar m_pt (S m_sty) x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_sty id shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upId_list_pt_sty {p : nat} {m_pt m_sty : nat}
  (sigma : fin m_sty -> sty m_pt m_sty)
  (Eq : forall x, sigma x = SVar m_pt m_sty x) :
  forall x, up_list_pt_sty p sigma x = SVar (plus p m_pt) m_sty x.
Proof.
exact (fun n => ap (ren_sty (shift_p p) id) (Eq n)).
Qed.

Lemma upId_list_sty_pt {p : nat} {m_pt : nat} (sigma : fin m_pt -> pt m_pt)
  (Eq : forall x, sigma x = PVar m_pt x) :
  forall x, up_list_sty_pt p sigma x = PVar m_pt x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upId_list_sty_sty {p : nat} {m_pt m_sty : nat}
  (sigma : fin m_sty -> sty m_pt m_sty)
  (Eq : forall x, sigma x = SVar m_pt m_sty x) :
  forall x, up_list_sty_sty p sigma x = SVar m_pt (plus p m_sty) x.
Proof.
exact (fun n =>
       scons_p_eta (SVar m_pt (plus p m_sty))
         (fun n => ap (ren_sty id (shift_p p)) (Eq n)) (fun n => eq_refl)).
Qed.

Fixpoint idSubst_ty {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt m_pt)
(sigma_sty : fin m_sty -> sty m_pt m_sty)
(Eq_pt : forall x, sigma_pt x = PVar m_pt x)
(Eq_sty : forall x, sigma_sty x = SVar m_pt m_sty x) (s : ty m_pt m_sty)
{struct s} : subst_ty sigma_pt sigma_sty s = s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (idSubst_ub sigma_pt Eq_pt s0)
        (idSubst_lb sigma_pt Eq_pt s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s4) (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox (option_id (idSubst_pt sigma_pt Eq_pt) s0) (eq_refl s1)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_pt sigma_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (idSubst_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty)
           (upId_list_pt_pt _ Eq_pt) (upId_list_pt_sty _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (idSubst_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty)
           (upId_list_pt_pt _ Eq_pt) (upId_list_pt_sty _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (idSubst_ty (up_list_sty_pt k sigma_pt) (up_list_sty_sty k sigma_sty)
           (upId_list_sty_pt _ Eq_pt) (upId_list_sty_sty _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (idSubst_lb sigma_pt Eq_pt s0)
        (list_id (idSubst_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3) (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (idSubst_lb sigma_pt Eq_pt s0)
        (list_id (idSubst_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (idSubst_ty sigma_pt sigma_sty Eq_pt Eq_sty s3)
  end
with idSubst_sty {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt m_pt)
(sigma_sty : fin m_sty -> sty m_pt m_sty)
(Eq_pt : forall x, sigma_pt x = PVar m_pt x)
(Eq_sty : forall x, sigma_sty x = SVar m_pt m_sty x) (s : sty m_pt m_sty)
{struct s} : subst_sty sigma_pt sigma_sty s = s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (idSubst_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty)
           (upId_list_pt_pt _ Eq_pt) (upId_list_pt_sty _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (idSubst_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty)
           (upId_list_pt_pt _ Eq_pt) (upId_list_pt_sty _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (idSubst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upId_sty_pt _ Eq_pt) (upId_sty_sty _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (idSubst_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  end.

Lemma upExtRen_pt_sty {m : nat} {n : nat} (xi : fin m -> fin n)
  (zeta : fin m -> fin n) (Eq : forall x, xi x = zeta x) :
  forall x, upRen_pt_sty xi x = upRen_pt_sty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_sty_pt {m : nat} {n : nat} (xi : fin m -> fin n)
  (zeta : fin m -> fin n) (Eq : forall x, xi x = zeta x) :
  forall x, upRen_sty_pt xi x = upRen_sty_pt zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_sty_sty {m : nat} {n : nat} (xi : fin m -> fin n)
  (zeta : fin m -> fin n) (Eq : forall x, xi x = zeta x) :
  forall x, upRen_sty_sty xi x = upRen_sty_sty zeta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap shift (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upExtRen_list_pt_sty {p : nat} {m : nat} {n : nat}
  (xi : fin m -> fin n) (zeta : fin m -> fin n)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_list_pt_sty p xi x = upRen_list_pt_sty p zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_list_sty_pt {p : nat} {m : nat} {n : nat}
  (xi : fin m -> fin n) (zeta : fin m -> fin n)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_list_sty_pt p xi x = upRen_list_sty_pt p zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_list_sty_sty {p : nat} {m : nat} {n : nat}
  (xi : fin m -> fin n) (zeta : fin m -> fin n)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_list_sty_sty p xi x = upRen_list_sty_sty p zeta x.
Proof.
exact (fun n =>
       scons_p_congr (fun n => eq_refl) (fun n => ap (shift_p p) (Eq n))).
Qed.

Fixpoint extRen_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(zeta_pt : fin m_pt -> fin n_pt) (zeta_sty : fin m_sty -> fin n_sty)
(Eq_pt : forall x, xi_pt x = zeta_pt x)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : ty m_pt m_sty) {struct s} :
ren_ty xi_pt xi_sty s = ren_ty zeta_pt zeta_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (extRen_ub xi_pt zeta_pt Eq_pt s0)
        (extRen_lb xi_pt zeta_pt Eq_pt s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox (option_ext (extRen_pt xi_pt zeta_pt Eq_pt) s0) (eq_refl s1)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_pt xi_pt zeta_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (extRen_ty (upRen_list_pt_pt n xi_pt) (upRen_list_pt_sty n xi_sty)
           (upRen_list_pt_pt n zeta_pt) (upRen_list_pt_sty n zeta_sty)
           (upExtRen_list_pt_pt _ _ Eq_pt) (upExtRen_list_pt_sty _ _ Eq_sty)
           s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (extRen_ty (upRen_list_pt_pt n xi_pt) (upRen_list_pt_sty n xi_sty)
           (upRen_list_pt_pt n zeta_pt) (upRen_list_pt_sty n zeta_sty)
           (upExtRen_list_pt_pt _ _ Eq_pt) (upExtRen_list_pt_sty _ _ Eq_sty)
           s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (extRen_ty (upRen_list_sty_pt k xi_pt) (upRen_list_sty_sty k xi_sty)
           (upRen_list_sty_pt k zeta_pt) (upRen_list_sty_sty k zeta_sty)
           (upExtRen_list_sty_pt _ _ Eq_pt)
           (upExtRen_list_sty_sty _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (extRen_lb xi_pt zeta_pt Eq_pt s0)
        (list_ext (extRen_pt xi_pt zeta_pt Eq_pt) s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (extRen_lb xi_pt zeta_pt Eq_pt s0)
        (list_ext (extRen_pt xi_pt zeta_pt Eq_pt) s1) (eq_refl s2)
        (extRen_ty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s3)
  end
with extRen_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(zeta_pt : fin m_pt -> fin n_pt) (zeta_sty : fin m_sty -> fin n_sty)
(Eq_pt : forall x, xi_pt x = zeta_pt x)
(Eq_sty : forall x, xi_sty x = zeta_sty x) (s : sty m_pt m_sty) {struct s} :
ren_sty xi_pt xi_sty s = ren_sty zeta_pt zeta_sty s :=
  match s with
  | SVar _ _ s0 => ap (SVar n_pt n_sty) (Eq_sty s0)
  | SRcv _ _ m s0 =>
      congr_SRcv
        (extRen_ty (upRen_list_pt_pt m xi_pt) (upRen_list_pt_sty m xi_sty)
           (upRen_list_pt_pt m zeta_pt) (upRen_list_pt_sty m zeta_sty)
           (upExtRen_list_pt_pt _ _ Eq_pt) (upExtRen_list_pt_sty _ _ Eq_sty)
           s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (extRen_ty (upRen_list_pt_pt m xi_pt) (upRen_list_pt_sty m xi_sty)
           (upRen_list_pt_pt m zeta_pt) (upRen_list_pt_sty m zeta_sty)
           (upExtRen_list_pt_pt _ _ Eq_pt) (upExtRen_list_pt_sty _ _ Eq_sty)
           s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (extRen_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upExtRen_sty_pt _ _ Eq_pt) (upExtRen_sty_sty _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s0)
        (extRen_sty xi_pt xi_sty zeta_pt zeta_sty Eq_pt Eq_sty s1)
  end.

Lemma upExt_pt_sty {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) (tau : fin m -> sty n_pt n_sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_pt_sty sigma x = up_pt_sty tau x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma upExt_sty_pt {m : nat} {n_pt : nat} (sigma : fin m -> pt n_pt)
  (tau : fin m -> pt n_pt) (Eq : forall x, sigma x = tau x) :
  forall x, up_sty_pt sigma x = up_sty_pt tau x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upExt_sty_sty {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) (tau : fin m -> sty n_pt n_sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_sty_sty sigma x = up_sty_sty tau x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_sty id shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma upExt_list_pt_sty {p : nat} {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) (tau : fin m -> sty n_pt n_sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_list_pt_sty p sigma x = up_list_pt_sty p tau x.
Proof.
exact (fun n => ap (ren_sty (shift_p p) id) (Eq n)).
Qed.

Lemma upExt_list_sty_pt {p : nat} {m : nat} {n_pt : nat}
  (sigma : fin m -> pt n_pt) (tau : fin m -> pt n_pt)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_list_sty_pt p sigma x = up_list_sty_pt p tau x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma upExt_list_sty_sty {p : nat} {m : nat} {n_pt n_sty : nat}
  (sigma : fin m -> sty n_pt n_sty) (tau : fin m -> sty n_pt n_sty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_list_sty_sty p sigma x = up_list_sty_sty p tau x.
Proof.
exact (fun n =>
       scons_p_congr (fun n => eq_refl)
         (fun n => ap (ren_sty id (shift_p p)) (Eq n))).
Qed.

Fixpoint ext_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(tau_pt : fin m_pt -> pt n_pt) (tau_sty : fin m_sty -> sty n_pt n_sty)
(Eq_pt : forall x, sigma_pt x = tau_pt x)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : ty m_pt m_sty) {struct s} :
subst_ty sigma_pt sigma_sty s = subst_ty tau_pt tau_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (ext_ub sigma_pt tau_pt Eq_pt s0)
        (ext_lb sigma_pt tau_pt Eq_pt s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox (option_ext (ext_pt sigma_pt tau_pt Eq_pt) s0) (eq_refl s1)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_pt sigma_pt tau_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (ext_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty)
           (up_list_pt_pt n tau_pt) (up_list_pt_sty n tau_sty)
           (upExt_list_pt_pt _ _ Eq_pt) (upExt_list_pt_sty _ _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (ext_ty (up_list_pt_pt n sigma_pt) (up_list_pt_sty n sigma_sty)
           (up_list_pt_pt n tau_pt) (up_list_pt_sty n tau_sty)
           (upExt_list_pt_pt _ _ Eq_pt) (upExt_list_pt_sty _ _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (ext_ty (up_list_sty_pt k sigma_pt) (up_list_sty_sty k sigma_sty)
           (up_list_sty_pt k tau_pt) (up_list_sty_sty k tau_sty)
           (upExt_list_sty_pt _ _ Eq_pt) (upExt_list_sty_sty _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (ext_lb sigma_pt tau_pt Eq_pt s0)
        (list_ext (ext_pt sigma_pt tau_pt Eq_pt) s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (ext_lb sigma_pt tau_pt Eq_pt s0)
        (list_ext (ext_pt sigma_pt tau_pt Eq_pt) s1) (eq_refl s2)
        (ext_ty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s3)
  end
with ext_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(tau_pt : fin m_pt -> pt n_pt) (tau_sty : fin m_sty -> sty n_pt n_sty)
(Eq_pt : forall x, sigma_pt x = tau_pt x)
(Eq_sty : forall x, sigma_sty x = tau_sty x) (s : sty m_pt m_sty) {struct s}
   :
subst_sty sigma_pt sigma_sty s = subst_sty tau_pt tau_sty s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (ext_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty)
           (up_list_pt_pt m tau_pt) (up_list_pt_sty m tau_sty)
           (upExt_list_pt_pt _ _ Eq_pt) (upExt_list_pt_sty _ _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (ext_ty (up_list_pt_pt m sigma_pt) (up_list_pt_sty m sigma_sty)
           (up_list_pt_pt m tau_pt) (up_list_pt_sty m tau_sty)
           (upExt_list_pt_pt _ _ Eq_pt) (upExt_list_pt_sty _ _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (ext_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (upExt_sty_pt _ _ Eq_pt)
           (upExt_sty_sty _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s0)
        (ext_sty sigma_pt sigma_sty tau_pt tau_sty Eq_pt Eq_sty s1)
  end.

Lemma up_ren_ren_pt_sty {k : nat} {l : nat} {m : nat} (xi : fin k -> fin l)
  (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_pt_sty zeta) (upRen_pt_sty xi) x = upRen_pt_sty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_sty_pt {k : nat} {l : nat} {m : nat} (xi : fin k -> fin l)
  (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_sty_pt zeta) (upRen_sty_pt xi) x = upRen_sty_pt rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_sty_sty {k : nat} {l : nat} {m : nat} (xi : fin k -> fin l)
  (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_sty_sty zeta) (upRen_sty_sty xi) x = upRen_sty_sty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_list_pt_sty {p : nat} {k : nat} {l : nat} {m : nat}
  (xi : fin k -> fin l) (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_list_pt_sty p zeta) (upRen_list_pt_sty p xi) x =
  upRen_list_pt_sty p rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_list_sty_pt {p : nat} {k : nat} {l : nat} {m : nat}
  (xi : fin k -> fin l) (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_list_sty_pt p zeta) (upRen_list_sty_pt p xi) x =
  upRen_list_sty_pt p rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_list_sty_sty {p : nat} {k : nat} {l : nat} {m : nat}
  (xi : fin k -> fin l) (zeta : fin l -> fin m) (rho : fin k -> fin m)
  (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_list_sty_sty p zeta) (upRen_list_sty_sty p xi) x =
  upRen_list_sty_sty p rho x.
Proof.
exact (up_ren_ren_p Eq).
Qed.

Fixpoint compRenRen_ty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
(xi_sty : fin m_sty -> fin k_sty) (zeta_pt : fin k_pt -> fin l_pt)
(zeta_sty : fin k_sty -> fin l_sty) (rho_pt : fin m_pt -> fin l_pt)
(rho_sty : fin m_sty -> fin l_sty)
(Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x)
(s : ty m_pt m_sty) {struct s} :
ren_ty zeta_pt zeta_sty (ren_ty xi_pt xi_sty s) = ren_ty rho_pt rho_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compRenRen_ub xi_pt zeta_pt rho_pt Eq_pt s0)
        (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s1) (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox (option_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s0)
        (eq_refl s1)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (compRenRen_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (upRen_list_pt_pt n zeta_pt)
           (upRen_list_pt_sty n zeta_sty) (upRen_list_pt_pt n rho_pt)
           (upRen_list_pt_sty n rho_sty) (up_ren_ren_p Eq_pt) Eq_sty s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (compRenRen_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (upRen_list_pt_pt n zeta_pt)
           (upRen_list_pt_sty n zeta_sty) (upRen_list_pt_pt n rho_pt)
           (upRen_list_pt_sty n rho_sty) (up_ren_ren_p Eq_pt) Eq_sty s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (compRenRen_ty (upRen_list_sty_pt k xi_pt)
           (upRen_list_sty_sty k xi_sty) (upRen_list_sty_pt k zeta_pt)
           (upRen_list_sty_sty k zeta_sty) (upRen_list_sty_pt k rho_pt)
           (upRen_list_sty_sty k rho_sty) Eq_pt (up_ren_ren_p Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s0)
        (list_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (compRenRen_lb xi_pt zeta_pt rho_pt Eq_pt s0)
        (list_comp (compRenRen_pt xi_pt zeta_pt rho_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s3)
  end
with compRenRen_sty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
(xi_pt : fin m_pt -> fin k_pt) (xi_sty : fin m_sty -> fin k_sty)
(zeta_pt : fin k_pt -> fin l_pt) (zeta_sty : fin k_sty -> fin l_sty)
(rho_pt : fin m_pt -> fin l_pt) (rho_sty : fin m_sty -> fin l_sty)
(Eq_pt : forall x, funcomp zeta_pt xi_pt x = rho_pt x)
(Eq_sty : forall x, funcomp zeta_sty xi_sty x = rho_sty x)
(s : sty m_pt m_sty) {struct s} :
ren_sty zeta_pt zeta_sty (ren_sty xi_pt xi_sty s) = ren_sty rho_pt rho_sty s
:=
  match s with
  | SVar _ _ s0 => ap (SVar l_pt l_sty) (Eq_sty s0)
  | SRcv _ _ m s0 =>
      congr_SRcv
        (compRenRen_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (upRen_list_pt_pt m zeta_pt)
           (upRen_list_pt_sty m zeta_sty) (upRen_list_pt_pt m rho_pt)
           (upRen_list_pt_sty m rho_sty) (up_ren_ren_p Eq_pt) Eq_sty s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (compRenRen_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (upRen_list_pt_pt m zeta_pt)
           (upRen_list_pt_sty m zeta_sty) (upRen_list_pt_pt m rho_pt)
           (upRen_list_pt_sty m rho_sty) (up_ren_ren_p Eq_pt) Eq_sty s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (compRenRen_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (upRen_sty_pt rho_pt) (upRen_sty_sty rho_sty) Eq_pt
           (up_ren_ren _ _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s0)
        (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty rho_pt rho_sty Eq_pt
           Eq_sty s1)
  end.

Lemma up_ren_subst_pt_sty {k : nat} {l : nat} {m_pt m_sty : nat}
  (xi : fin k -> fin l) (tau : fin l -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_pt_sty tau) (upRen_pt_sty xi) x = up_pt_sty theta x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma up_ren_subst_sty_pt {k : nat} {l : nat} {m_pt : nat}
  (xi : fin k -> fin l) (tau : fin l -> pt m_pt) (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_sty_pt tau) (upRen_sty_pt xi) x = up_sty_pt theta x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma up_ren_subst_sty_sty {k : nat} {l : nat} {m_pt m_sty : nat}
  (xi : fin k -> fin l) (tau : fin l -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_sty_sty tau) (upRen_sty_sty xi) x = up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_sty id shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma up_ren_subst_list_pt_sty {p : nat} {k : nat} {l : nat}
  {m_pt m_sty : nat} (xi : fin k -> fin l) (tau : fin l -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_list_pt_sty p tau) (upRen_list_pt_sty p xi) x =
  up_list_pt_sty p theta x.
Proof.
exact (fun n => ap (ren_sty (shift_p p) id) (Eq n)).
Qed.

Lemma up_ren_subst_list_sty_pt {p : nat} {k : nat} {l : nat} {m_pt : nat}
  (xi : fin k -> fin l) (tau : fin l -> pt m_pt) (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_list_sty_pt p tau) (upRen_list_sty_pt p xi) x =
  up_list_sty_pt p theta x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma up_ren_subst_list_sty_sty {p : nat} {k : nat} {l : nat}
  {m_pt m_sty : nat} (xi : fin k -> fin l) (tau : fin l -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_list_sty_sty p tau) (upRen_list_sty_sty p xi) x =
  up_list_sty_sty p theta x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ _ n)
         (scons_p_congr (fun z => scons_p_head' _ _ z)
            (fun z =>
             eq_trans (scons_p_tail' _ _ (xi z))
               (ap (ren_sty id (shift_p p)) (Eq z))))).
Qed.

Fixpoint compRenSubst_ty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
(xi_sty : fin m_sty -> fin k_sty) (tau_pt : fin k_pt -> pt l_pt)
(tau_sty : fin k_sty -> sty l_pt l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x)
(s : ty m_pt m_sty) {struct s} :
subst_ty tau_pt tau_sty (ren_ty xi_pt xi_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compRenSubst_ub xi_pt tau_pt theta_pt Eq_pt s0)
        (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s0)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox
        (option_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (compRenSubst_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (up_list_pt_pt n tau_pt)
           (up_list_pt_sty n tau_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty) (up_ren_subst_list_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_list_pt_sty _ _ _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (compRenSubst_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (up_list_pt_pt n tau_pt)
           (up_list_pt_sty n tau_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty) (up_ren_subst_list_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_list_pt_sty _ _ _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (compRenSubst_ty (upRen_list_sty_pt k xi_pt)
           (upRen_list_sty_sty k xi_sty) (up_list_sty_pt k tau_pt)
           (up_list_sty_sty k tau_sty) (up_list_sty_pt k theta_pt)
           (up_list_sty_sty k theta_sty)
           (up_ren_subst_list_sty_pt _ _ _ Eq_pt)
           (up_ren_subst_list_sty_sty _ _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (compRenSubst_lb xi_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compRenSubst_pt xi_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty Eq_pt
           Eq_sty s3)
  end
with compRenSubst_sty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
(xi_sty : fin m_sty -> fin k_sty) (tau_pt : fin k_pt -> pt l_pt)
(tau_sty : fin k_sty -> sty l_pt l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp tau_pt xi_pt x = theta_pt x)
(Eq_sty : forall x, funcomp tau_sty xi_sty x = theta_sty x)
(s : sty m_pt m_sty) {struct s} :
subst_sty tau_pt tau_sty (ren_sty xi_pt xi_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (compRenSubst_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (up_list_pt_pt m tau_pt)
           (up_list_pt_sty m tau_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty) (up_ren_subst_list_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_list_pt_sty _ _ _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (compRenSubst_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (up_list_pt_pt m tau_pt)
           (up_list_pt_sty m tau_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty) (up_ren_subst_list_pt_pt _ _ _ Eq_pt)
           (up_ren_subst_list_pt_sty _ _ _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (compRenSubst_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_ren_subst_sty_pt _ _ _ Eq_pt)
           (up_ren_subst_sty_sty _ _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s0)
        (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty theta_pt theta_sty
           Eq_pt Eq_sty s1)
  end.

Lemma up_subst_ren_pt_sty {k : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma : fin k -> sty l_pt l_sty) (zeta_pt : fin l_pt -> fin m_pt)
  (zeta_sty : fin l_sty -> fin m_sty) (theta : fin k -> sty m_pt m_sty)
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

Lemma up_subst_ren_sty_pt {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (zeta_pt : fin l_pt -> fin m_pt)
  (theta : fin k -> pt m_pt)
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

Lemma up_subst_ren_sty_sty {k : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma : fin k -> sty l_pt l_sty) (zeta_pt : fin l_pt -> fin m_pt)
  (zeta_sty : fin l_sty -> fin m_sty) (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (ren_sty zeta_pt zeta_sty) sigma x = theta x) :
  forall x,
  funcomp (ren_sty (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty))
    (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n =>
           eq_trans
             (compRenRen_sty id shift (upRen_sty_pt zeta_pt)
                (upRen_sty_sty zeta_sty) (funcomp id zeta_pt)
                (funcomp shift zeta_sty) (fun x => eq_refl)
                (fun x => eq_refl) (sigma fin_n))
             (eq_trans
                (eq_sym
                   (compRenRen_sty zeta_pt zeta_sty id shift
                      (funcomp id zeta_pt) (funcomp shift zeta_sty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma fin_n)))
                (ap (ren_sty id shift) (Eq fin_n)))
       | None => eq_refl
       end).
Qed.

Lemma up_subst_ren_list_pt_sty {p : nat} {k : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma : fin k -> sty l_pt l_sty)
  (zeta_pt : fin l_pt -> fin m_pt) (zeta_sty : fin l_sty -> fin m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (ren_sty zeta_pt zeta_sty) sigma x = theta x) :
  forall x,
  funcomp
    (ren_sty (upRen_list_pt_pt p zeta_pt) (upRen_list_pt_sty p zeta_sty))
    (up_list_pt_sty p sigma) x =
  up_list_pt_sty p theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_sty (shift_p p) id (upRen_list_pt_pt p zeta_pt)
            (upRen_list_pt_sty p zeta_sty) (funcomp (shift_p p) zeta_pt)
            (funcomp id zeta_sty) (fun x => scons_p_tail' _ _ x)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_sty zeta_pt zeta_sty (shift_p p) id
                  (funcomp (shift_p p) zeta_pt) (funcomp id zeta_sty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_sty (shift_p p) id) (Eq n)))).
Qed.

Lemma up_subst_ren_list_sty_pt {p : nat} {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (zeta_pt : fin l_pt -> fin m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (ren_pt zeta_pt) sigma x = theta x) :
  forall x,
  funcomp (ren_pt (upRen_list_sty_pt p zeta_pt)) (up_list_sty_pt p sigma) x =
  up_list_sty_pt p theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_pt id (upRen_list_sty_pt p zeta_pt) (funcomp id zeta_pt)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_pt zeta_pt id (funcomp id zeta_pt)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_pt id) (Eq n)))).
Qed.

Lemma up_subst_ren_list_sty_sty {p : nat} {k : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma : fin k -> sty l_pt l_sty)
  (zeta_pt : fin l_pt -> fin m_pt) (zeta_sty : fin l_sty -> fin m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (ren_sty zeta_pt zeta_sty) sigma x = theta x) :
  forall x,
  funcomp
    (ren_sty (upRen_list_sty_pt p zeta_pt) (upRen_list_sty_sty p zeta_sty))
    (up_list_sty_sty p sigma) x =
  up_list_sty_sty p theta x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ _ n)
         (scons_p_congr
            (fun x => ap (SVar m_pt (plus p m_sty)) (scons_p_head' _ _ x))
            (fun n =>
             eq_trans
               (compRenRen_sty id (shift_p p) (upRen_list_sty_pt p zeta_pt)
                  (upRen_list_sty_sty p zeta_sty) (funcomp id zeta_pt)
                  (funcomp (shift_p p) zeta_sty) (fun x => eq_refl)
                  (fun x => scons_p_tail' _ _ x) (sigma n))
               (eq_trans
                  (eq_sym
                     (compRenRen_sty zeta_pt zeta_sty id (shift_p p)
                        (funcomp id zeta_pt) (funcomp (shift_p p) zeta_sty)
                        (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
                  (ap (ren_sty id (shift_p p)) (Eq n)))))).
Qed.

Fixpoint compSubstRen_ty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
(sigma_sty : fin m_sty -> sty k_pt k_sty) (zeta_pt : fin k_pt -> fin l_pt)
(zeta_sty : fin k_sty -> fin l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (ren_sty zeta_pt zeta_sty) sigma_sty x = theta_sty x)
(s : ty m_pt m_sty) {struct s} :
ren_ty zeta_pt zeta_sty (subst_ty sigma_pt sigma_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compSubstRen_ub sigma_pt zeta_pt theta_pt Eq_pt s0)
        (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox
        (option_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (compSubstRen_ty (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (upRen_list_pt_pt n zeta_pt)
           (upRen_list_pt_sty n zeta_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty) (up_subst_ren_list_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_list_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (compSubstRen_ty (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (upRen_list_pt_pt n zeta_pt)
           (upRen_list_pt_sty n zeta_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty) (up_subst_ren_list_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_list_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (compSubstRen_ty (up_list_sty_pt k sigma_pt)
           (up_list_sty_sty k sigma_sty) (upRen_list_sty_pt k zeta_pt)
           (upRen_list_sty_sty k zeta_sty) (up_list_sty_pt k theta_pt)
           (up_list_sty_sty k theta_sty)
           (up_subst_ren_list_sty_pt _ _ _ Eq_pt)
           (up_subst_ren_list_sty_sty _ _ _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s0)
        (list_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (compSubstRen_lb sigma_pt zeta_pt theta_pt Eq_pt s0)
        (list_comp (compSubstRen_pt sigma_pt zeta_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
  end
with compSubstRen_sty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
(sigma_sty : fin m_sty -> sty k_pt k_sty) (zeta_pt : fin k_pt -> fin l_pt)
(zeta_sty : fin k_sty -> fin l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp (ren_pt zeta_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (ren_sty zeta_pt zeta_sty) sigma_sty x = theta_sty x)
(s : sty m_pt m_sty) {struct s} :
ren_sty zeta_pt zeta_sty (subst_sty sigma_pt sigma_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (compSubstRen_ty (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (upRen_list_pt_pt m zeta_pt)
           (upRen_list_pt_sty m zeta_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty) (up_subst_ren_list_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_list_pt_sty _ _ _ _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (compSubstRen_ty (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (upRen_list_pt_pt m zeta_pt)
           (upRen_list_pt_sty m zeta_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty) (up_subst_ren_list_pt_pt _ _ _ Eq_pt)
           (up_subst_ren_list_pt_sty _ _ _ _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (compSubstRen_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (upRen_sty_pt zeta_pt) (upRen_sty_sty zeta_sty)
           (up_sty_pt theta_pt) (up_sty_sty theta_sty)
           (up_subst_ren_sty_pt _ _ _ Eq_pt)
           (up_subst_ren_sty_sty _ _ _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  end.

Lemma up_subst_subst_pt_sty {k : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma : fin k -> sty l_pt l_sty) (tau_pt : fin l_pt -> pt m_pt)
  (tau_sty : fin l_sty -> sty m_pt m_sty) (theta : fin k -> sty m_pt m_sty)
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

Lemma up_subst_subst_sty_pt {k : nat} {l_pt : nat} {m_pt : nat}
  (sigma : fin k -> pt l_pt) (tau_pt : fin l_pt -> pt m_pt)
  (theta : fin k -> pt m_pt)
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

Lemma up_subst_subst_sty_sty {k : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma : fin k -> sty l_pt l_sty) (tau_pt : fin l_pt -> pt m_pt)
  (tau_sty : fin l_sty -> sty m_pt m_sty) (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (subst_sty tau_pt tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_sty_pt tau_pt) (up_sty_sty tau_sty))
    (up_sty_sty sigma) x =
  up_sty_sty theta x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n =>
           eq_trans
             (compRenSubst_sty id shift (up_sty_pt tau_pt)
                (up_sty_sty tau_sty) (funcomp (up_sty_pt tau_pt) id)
                (funcomp (up_sty_sty tau_sty) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma fin_n))
             (eq_trans
                (eq_sym
                   (compSubstRen_sty tau_pt tau_sty id shift
                      (funcomp (ren_pt id) tau_pt)
                      (funcomp (ren_sty id shift) tau_sty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma fin_n)))
                (ap (ren_sty id shift) (Eq fin_n)))
       | None => eq_refl
       end).
Qed.

Lemma up_subst_subst_list_pt_sty {p : nat} {k : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma : fin k -> sty l_pt l_sty)
  (tau_pt : fin l_pt -> pt m_pt) (tau_sty : fin l_sty -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (subst_sty tau_pt tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_list_pt_pt p tau_pt) (up_list_pt_sty p tau_sty))
    (up_list_pt_sty p sigma) x =
  up_list_pt_sty p theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_sty (shift_p p) id (up_list_pt_pt p tau_pt)
            (up_list_pt_sty p tau_sty)
            (funcomp (up_list_pt_pt p tau_pt) (shift_p p))
            (funcomp (up_list_pt_sty p tau_sty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_sty tau_pt tau_sty (shift_p p) id _ _
                  (fun x => eq_sym (scons_p_tail' _ _ x))
                  (fun x => eq_sym eq_refl) (sigma n)))
            (ap (ren_sty (shift_p p) id) (Eq n)))).
Qed.

Lemma up_subst_subst_list_sty_pt {p : nat} {k : nat} {l_pt : nat}
  {m_pt : nat} (sigma : fin k -> pt l_pt) (tau_pt : fin l_pt -> pt m_pt)
  (theta : fin k -> pt m_pt)
  (Eq : forall x, funcomp (subst_pt tau_pt) sigma x = theta x) :
  forall x,
  funcomp (subst_pt (up_list_sty_pt p tau_pt)) (up_list_sty_pt p sigma) x =
  up_list_sty_pt p theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_pt id (up_list_sty_pt p tau_pt)
            (funcomp (up_list_sty_pt p tau_pt) id) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_pt tau_pt id _ (fun x => eq_sym eq_refl)
                  (sigma n)))
            (ap (ren_pt id) (Eq n)))).
Qed.

Lemma up_subst_subst_list_sty_sty {p : nat} {k : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma : fin k -> sty l_pt l_sty)
  (tau_pt : fin l_pt -> pt m_pt) (tau_sty : fin l_sty -> sty m_pt m_sty)
  (theta : fin k -> sty m_pt m_sty)
  (Eq : forall x, funcomp (subst_sty tau_pt tau_sty) sigma x = theta x) :
  forall x,
  funcomp (subst_sty (up_list_sty_pt p tau_pt) (up_list_sty_sty p tau_sty))
    (up_list_sty_sty p sigma) x =
  up_list_sty_sty p theta x.
Proof.
exact (fun n =>
       eq_trans
         (scons_p_comp' (funcomp (SVar l_pt (plus p l_sty)) (zero_p p)) _ _ n)
         (scons_p_congr
            (fun x => scons_p_head' _ (fun z => ren_sty id (shift_p p) _) x)
            (fun n =>
             eq_trans
               (compRenSubst_sty id (shift_p p) (up_list_sty_pt p tau_pt)
                  (up_list_sty_sty p tau_sty)
                  (funcomp (up_list_sty_pt p tau_pt) id)
                  (funcomp (up_list_sty_sty p tau_sty) (shift_p p))
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n))
               (eq_trans
                  (eq_sym
                     (compSubstRen_sty tau_pt tau_sty id (shift_p p) _ _
                        (fun x => eq_sym eq_refl)
                        (fun x => eq_sym (scons_p_tail' _ _ x)) (sigma n)))
                  (ap (ren_sty id (shift_p p)) (Eq n)))))).
Qed.

Fixpoint compSubstSubst_ty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
(sigma_sty : fin m_sty -> sty k_pt k_sty) (tau_pt : fin k_pt -> pt l_pt)
(tau_sty : fin k_sty -> sty l_pt l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (subst_sty tau_pt tau_sty) sigma_sty x = theta_sty x)
(s : ty m_pt m_sty) {struct s} :
subst_ty tau_pt tau_sty (subst_ty sigma_pt sigma_sty s) =
subst_ty theta_pt theta_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (compSubstSubst_ub sigma_pt tau_pt theta_pt Eq_pt s0)
        (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox
        (option_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s0)
        (eq_refl s1)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt s1) (eq_refl s2)
        (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (compSubstSubst_ty (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (up_list_pt_pt n tau_pt)
           (up_list_pt_sty n tau_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty)
           (up_subst_subst_list_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_list_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (compSubstSubst_ty (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (up_list_pt_pt n tau_pt)
           (up_list_pt_sty n tau_sty) (up_list_pt_pt n theta_pt)
           (up_list_pt_sty n theta_sty)
           (up_subst_subst_list_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_list_pt_sty _ _ _ _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (compSubstSubst_ty (up_list_sty_pt k sigma_pt)
           (up_list_sty_sty k sigma_sty) (up_list_sty_pt k tau_pt)
           (up_list_sty_sty k tau_sty) (up_list_sty_pt k theta_pt)
           (up_list_sty_sty k theta_sty)
           (up_subst_subst_list_sty_pt _ _ _ Eq_pt)
           (up_subst_subst_list_sty_sty _ _ _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (compSubstSubst_lb sigma_pt tau_pt theta_pt Eq_pt s0)
        (list_comp (compSubstSubst_pt sigma_pt tau_pt theta_pt Eq_pt) s1)
        (eq_refl s2)
        (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s3)
  end
with compSubstSubst_sty {k_pt k_sty : nat} {l_pt l_sty : nat}
{m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
(sigma_sty : fin m_sty -> sty k_pt k_sty) (tau_pt : fin k_pt -> pt l_pt)
(tau_sty : fin k_sty -> sty l_pt l_sty) (theta_pt : fin m_pt -> pt l_pt)
(theta_sty : fin m_sty -> sty l_pt l_sty)
(Eq_pt : forall x, funcomp (subst_pt tau_pt) sigma_pt x = theta_pt x)
(Eq_sty : forall x,
          funcomp (subst_sty tau_pt tau_sty) sigma_sty x = theta_sty x)
(s : sty m_pt m_sty) {struct s} :
subst_sty tau_pt tau_sty (subst_sty sigma_pt sigma_sty s) =
subst_sty theta_pt theta_sty s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (compSubstSubst_ty (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (up_list_pt_pt m tau_pt)
           (up_list_pt_sty m tau_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty)
           (up_subst_subst_list_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_list_pt_sty _ _ _ _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (compSubstSubst_ty (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (up_list_pt_pt m tau_pt)
           (up_list_pt_sty m tau_sty) (up_list_pt_pt m theta_pt)
           (up_list_pt_sty m theta_sty)
           (up_subst_subst_list_pt_pt _ _ _ Eq_pt)
           (up_subst_subst_list_pt_sty _ _ _ _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (compSubstSubst_sty (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (up_sty_pt tau_pt) (up_sty_sty tau_sty) (up_sty_pt theta_pt)
           (up_sty_sty theta_sty) (up_subst_subst_sty_pt _ _ _ Eq_pt)
           (up_subst_subst_sty_sty _ _ _ _ Eq_sty) s0)
  | SDual _ _ s0 =>
      congr_SDual
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s0)
        (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty theta_pt
           theta_sty Eq_pt Eq_sty s1)
  end.

Lemma renRen_ty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (xi_pt : fin m_pt -> fin k_pt) (xi_sty : fin m_sty -> fin k_sty)
  (zeta_pt : fin k_pt -> fin l_pt) (zeta_sty : fin k_sty -> fin l_sty)
  (s : ty m_pt m_sty) :
  ren_ty zeta_pt zeta_sty (ren_ty xi_pt xi_sty s) =
  ren_ty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_ty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
  (xi_sty : fin m_sty -> fin k_sty) (zeta_pt : fin k_pt -> fin l_pt)
  (zeta_sty : fin k_sty -> fin l_sty) :
  pointwise_relation _ eq
    (funcomp (ren_ty zeta_pt zeta_sty) (ren_ty xi_pt xi_sty))
    (ren_ty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s =>
       compRenRen_ty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_sty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (xi_pt : fin m_pt -> fin k_pt) (xi_sty : fin m_sty -> fin k_sty)
  (zeta_pt : fin k_pt -> fin l_pt) (zeta_sty : fin k_sty -> fin l_sty)
  (s : sty m_pt m_sty) :
  ren_sty zeta_pt zeta_sty (ren_sty xi_pt xi_sty s) =
  ren_sty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty) s.
Proof.
exact (compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_sty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
  (xi_sty : fin m_sty -> fin k_sty) (zeta_pt : fin k_pt -> fin l_pt)
  (zeta_sty : fin k_sty -> fin l_sty) :
  pointwise_relation _ eq
    (funcomp (ren_sty zeta_pt zeta_sty) (ren_sty xi_pt xi_sty))
    (ren_sty (funcomp zeta_pt xi_pt) (funcomp zeta_sty xi_sty)).
Proof.
exact (fun s =>
       compRenRen_sty xi_pt xi_sty zeta_pt zeta_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (xi_pt : fin m_pt -> fin k_pt) (xi_sty : fin m_sty -> fin k_sty)
  (tau_pt : fin k_pt -> pt l_pt) (tau_sty : fin k_sty -> sty l_pt l_sty)
  (s : ty m_pt m_sty) :
  subst_ty tau_pt tau_sty (ren_ty xi_pt xi_sty s) =
  subst_ty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_ty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
  (xi_sty : fin m_sty -> fin k_sty) (tau_pt : fin k_pt -> pt l_pt)
  (tau_sty : fin k_sty -> sty l_pt l_sty) :
  pointwise_relation _ eq
    (funcomp (subst_ty tau_pt tau_sty) (ren_ty xi_pt xi_sty))
    (subst_ty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty)).
Proof.
exact (fun s =>
       compRenSubst_ty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (xi_pt : fin m_pt -> fin k_pt) (xi_sty : fin m_sty -> fin k_sty)
  (tau_pt : fin k_pt -> pt l_pt) (tau_sty : fin k_sty -> sty l_pt l_sty)
  (s : sty m_pt m_sty) :
  subst_sty tau_pt tau_sty (ren_sty xi_pt xi_sty s) =
  subst_sty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty) s.
Proof.
exact (compRenSubst_sty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_sty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (xi_pt : fin m_pt -> fin k_pt)
  (xi_sty : fin m_sty -> fin k_sty) (tau_pt : fin k_pt -> pt l_pt)
  (tau_sty : fin k_sty -> sty l_pt l_sty) :
  pointwise_relation _ eq
    (funcomp (subst_sty tau_pt tau_sty) (ren_sty xi_pt xi_sty))
    (subst_sty (funcomp tau_pt xi_pt) (funcomp tau_sty xi_sty)).
Proof.
exact (fun s =>
       compRenSubst_sty xi_pt xi_sty tau_pt tau_sty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_ty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (sigma_sty : fin m_sty -> sty k_pt k_sty)
  (zeta_pt : fin k_pt -> fin l_pt) (zeta_sty : fin k_sty -> fin l_sty)
  (s : ty m_pt m_sty) :
  ren_ty zeta_pt zeta_sty (subst_ty sigma_pt sigma_sty s) =
  subst_ty (funcomp (ren_pt zeta_pt) sigma_pt)
    (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
  (sigma_sty : fin m_sty -> sty k_pt k_sty) (zeta_pt : fin k_pt -> fin l_pt)
  (zeta_sty : fin k_sty -> fin l_sty) :
  pointwise_relation _ eq
    (funcomp (ren_ty zeta_pt zeta_sty) (subst_ty sigma_pt sigma_sty))
    (subst_ty (funcomp (ren_pt zeta_pt) sigma_pt)
       (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstRen_ty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_sty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (sigma_sty : fin m_sty -> sty k_pt k_sty)
  (zeta_pt : fin k_pt -> fin l_pt) (zeta_sty : fin k_sty -> fin l_sty)
  (s : sty m_pt m_sty) :
  ren_sty zeta_pt zeta_sty (subst_sty sigma_pt sigma_sty s) =
  subst_sty (funcomp (ren_pt zeta_pt) sigma_pt)
    (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty) s.
Proof.
exact (compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_sty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
  (sigma_sty : fin m_sty -> sty k_pt k_sty) (zeta_pt : fin k_pt -> fin l_pt)
  (zeta_sty : fin k_sty -> fin l_sty) :
  pointwise_relation _ eq
    (funcomp (ren_sty zeta_pt zeta_sty) (subst_sty sigma_pt sigma_sty))
    (subst_sty (funcomp (ren_pt zeta_pt) sigma_pt)
       (funcomp (ren_sty zeta_pt zeta_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstRen_sty sigma_pt sigma_sty zeta_pt zeta_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (sigma_sty : fin m_sty -> sty k_pt k_sty)
  (tau_pt : fin k_pt -> pt l_pt) (tau_sty : fin k_sty -> sty l_pt l_sty)
  (s : ty m_pt m_sty) :
  subst_ty tau_pt tau_sty (subst_ty sigma_pt sigma_sty s) =
  subst_ty (funcomp (subst_pt tau_pt) sigma_pt)
    (funcomp (subst_sty tau_pt tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
  (sigma_sty : fin m_sty -> sty k_pt k_sty) (tau_pt : fin k_pt -> pt l_pt)
  (tau_sty : fin k_sty -> sty l_pt l_sty) :
  pointwise_relation _ eq
    (funcomp (subst_ty tau_pt tau_sty) (subst_ty sigma_pt sigma_sty))
    (subst_ty (funcomp (subst_pt tau_pt) sigma_pt)
       (funcomp (subst_sty tau_pt tau_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstSubst_ty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty {k_pt k_sty : nat} {l_pt l_sty : nat} {m_pt m_sty : nat}
  (sigma_pt : fin m_pt -> pt k_pt) (sigma_sty : fin m_sty -> sty k_pt k_sty)
  (tau_pt : fin k_pt -> pt l_pt) (tau_sty : fin k_sty -> sty l_pt l_sty)
  (s : sty m_pt m_sty) :
  subst_sty tau_pt tau_sty (subst_sty sigma_pt sigma_sty s) =
  subst_sty (funcomp (subst_pt tau_pt) sigma_pt)
    (funcomp (subst_sty tau_pt tau_sty) sigma_sty) s.
Proof.
exact (compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_sty_pointwise {k_pt k_sty : nat} {l_pt l_sty : nat}
  {m_pt m_sty : nat} (sigma_pt : fin m_pt -> pt k_pt)
  (sigma_sty : fin m_sty -> sty k_pt k_sty) (tau_pt : fin k_pt -> pt l_pt)
  (tau_sty : fin k_sty -> sty l_pt l_sty) :
  pointwise_relation _ eq
    (funcomp (subst_sty tau_pt tau_sty) (subst_sty sigma_pt sigma_sty))
    (subst_sty (funcomp (subst_pt tau_pt) sigma_pt)
       (funcomp (subst_sty tau_pt tau_sty) sigma_sty)).
Proof.
exact (fun s =>
       compSubstSubst_sty sigma_pt sigma_sty tau_pt tau_sty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_pt_sty {m : nat} {n_pt n_sty : nat}
  (xi : fin m -> fin n_sty) (sigma : fin m -> sty n_pt n_sty)
  (Eq : forall x, funcomp (SVar n_pt n_sty) xi x = sigma x) :
  forall x,
  funcomp (SVar (S n_pt) n_sty) (upRen_pt_sty xi) x = up_pt_sty sigma x.
Proof.
exact (fun n => ap (ren_sty shift id) (Eq n)).
Qed.

Lemma rinstInst_up_sty_pt {m : nat} {n_pt : nat} (xi : fin m -> fin n_pt)
  (sigma : fin m -> pt n_pt)
  (Eq : forall x, funcomp (PVar n_pt) xi x = sigma x) :
  forall x, funcomp (PVar n_pt) (upRen_sty_pt xi) x = up_sty_pt sigma x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma rinstInst_up_sty_sty {m : nat} {n_pt n_sty : nat}
  (xi : fin m -> fin n_sty) (sigma : fin m -> sty n_pt n_sty)
  (Eq : forall x, funcomp (SVar n_pt n_sty) xi x = sigma x) :
  forall x,
  funcomp (SVar n_pt (S n_sty)) (upRen_sty_sty xi) x = up_sty_sty sigma x.
Proof.
exact (fun n =>
       match n with
       | Some fin_n => ap (ren_sty id shift) (Eq fin_n)
       | None => eq_refl
       end).
Qed.

Lemma rinstInst_up_list_pt_sty {p : nat} {m : nat} {n_pt n_sty : nat}
  (xi : fin m -> fin n_sty) (sigma : fin m -> sty n_pt n_sty)
  (Eq : forall x, funcomp (SVar n_pt n_sty) xi x = sigma x) :
  forall x,
  funcomp (SVar (plus p n_pt) n_sty) (upRen_list_pt_sty p xi) x =
  up_list_pt_sty p sigma x.
Proof.
exact (fun n => ap (ren_sty (shift_p p) id) (Eq n)).
Qed.

Lemma rinstInst_up_list_sty_pt {p : nat} {m : nat} {n_pt : nat}
  (xi : fin m -> fin n_pt) (sigma : fin m -> pt n_pt)
  (Eq : forall x, funcomp (PVar n_pt) xi x = sigma x) :
  forall x,
  funcomp (PVar n_pt) (upRen_list_sty_pt p xi) x = up_list_sty_pt p sigma x.
Proof.
exact (fun n => ap (ren_pt id) (Eq n)).
Qed.

Lemma rinstInst_up_list_sty_sty {p : nat} {m : nat} {n_pt n_sty : nat}
  (xi : fin m -> fin n_sty) (sigma : fin m -> sty n_pt n_sty)
  (Eq : forall x, funcomp (SVar n_pt n_sty) xi x = sigma x) :
  forall x,
  funcomp (SVar n_pt (plus p n_sty)) (upRen_list_sty_sty p xi) x =
  up_list_sty_sty p sigma x.
Proof.
exact (fun n =>
       eq_trans (scons_p_comp' _ _ (SVar n_pt (plus p n_sty)) n)
         (scons_p_congr (fun z => eq_refl)
            (fun n => ap (ren_sty id (shift_p p)) (Eq n)))).
Qed.

Fixpoint rinst_inst_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(Eq_pt : forall x, funcomp (PVar n_pt) xi_pt x = sigma_pt x)
(Eq_sty : forall x, funcomp (SVar n_pt n_sty) xi_sty x = sigma_sty x)
(s : ty m_pt m_sty) {struct s} :
ren_ty xi_pt xi_sty s = subst_ty sigma_pt sigma_sty s :=
  match s with
  | TUnit _ _ => congr_TUnit
  | TLolli _ _ s0 s1 s2 s3 s4 s5 =>
      congr_TLolli (rinst_inst_ub xi_pt sigma_pt Eq_pt s0)
        (rinst_inst_lb xi_pt sigma_pt Eq_pt s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s4)
        (eq_refl s5)
  | TProd _ _ s0 s1 =>
      congr_TProd
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TSum _ _ s0 s1 =>
      congr_TSum
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | TBox _ _ s0 s1 s2 =>
      congr_TBox (option_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s0)
        (eq_refl s1)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s2)
  | TSess _ _ s0 s1 s2 s3 =>
      congr_TSess
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_pt xi_pt sigma_pt Eq_pt s1) (eq_refl s2) (eq_refl s3)
  | TExP _ _ n s0 =>
      congr_TExP
        (rinst_inst_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (rinstInst_up_list_pt_pt _ _ Eq_pt)
           (rinstInst_up_list_pt_sty _ _ Eq_sty) s0)
  | TAllP _ _ n s0 =>
      congr_TAllP
        (rinst_inst_ty (upRen_list_pt_pt n xi_pt)
           (upRen_list_pt_sty n xi_sty) (up_list_pt_pt n sigma_pt)
           (up_list_pt_sty n sigma_sty) (rinstInst_up_list_pt_pt _ _ Eq_pt)
           (rinstInst_up_list_pt_sty _ _ Eq_sty) s0)
  | TAllS _ _ k s0 =>
      congr_TAllS
        (rinst_inst_ty (upRen_list_sty_pt k xi_pt)
           (upRen_list_sty_sty k xi_sty) (up_list_sty_pt k sigma_pt)
           (up_list_sty_sty k sigma_sty) (rinstInst_up_list_sty_pt _ _ Eq_pt)
           (rinstInst_up_list_sty_sty _ _ Eq_sty) s0)
  | TImp _ _ s0 s1 s2 s3 s4 =>
      congr_TImp (rinst_inst_lb xi_pt sigma_pt Eq_pt s0)
        (list_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
        (eq_refl s4)
  | TAnd _ _ s0 s1 s2 s3 =>
      congr_TAnd (rinst_inst_lb xi_pt sigma_pt Eq_pt s0)
        (list_ext (rinst_inst_pt xi_pt sigma_pt Eq_pt) s1) (eq_refl s2)
        (rinst_inst_ty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s3)
  end
with rinst_inst_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
(xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
(sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
(Eq_pt : forall x, funcomp (PVar n_pt) xi_pt x = sigma_pt x)
(Eq_sty : forall x, funcomp (SVar n_pt n_sty) xi_sty x = sigma_sty x)
(s : sty m_pt m_sty) {struct s} :
ren_sty xi_pt xi_sty s = subst_sty sigma_pt sigma_sty s :=
  match s with
  | SVar _ _ s0 => Eq_sty s0
  | SRcv _ _ m s0 =>
      congr_SRcv
        (rinst_inst_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (rinstInst_up_list_pt_pt _ _ Eq_pt)
           (rinstInst_up_list_pt_sty _ _ Eq_sty) s0)
  | SSnd _ _ m s0 =>
      congr_SSnd
        (rinst_inst_ty (upRen_list_pt_pt m xi_pt)
           (upRen_list_pt_sty m xi_sty) (up_list_pt_pt m sigma_pt)
           (up_list_pt_sty m sigma_sty) (rinstInst_up_list_pt_pt _ _ Eq_pt)
           (rinstInst_up_list_pt_sty _ _ Eq_sty) s0)
  | SEnd _ _ => congr_SEnd
  | SMu _ _ s0 =>
      congr_SMu
        (rinst_inst_sty (upRen_sty_pt xi_pt) (upRen_sty_sty xi_sty)
           (up_sty_pt sigma_pt) (up_sty_sty sigma_sty)
           (rinstInst_up_sty_pt _ _ Eq_pt) (rinstInst_up_sty_sty _ _ Eq_sty)
           s0)
  | SDual _ _ s0 =>
      congr_SDual
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
  | SSkip _ _ => congr_SSkip
  | SSeq _ _ s0 s1 =>
      congr_SSeq
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SPlus _ _ s0 s1 =>
      congr_SPlus
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  | SWith _ _ s0 s1 =>
      congr_SWith
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s0)
        (rinst_inst_sty xi_pt xi_sty sigma_pt sigma_sty Eq_pt Eq_sty s1)
  end.

Lemma rinstInst'_ty {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
  (s : ty m_pt m_sty) :
  ren_ty xi_pt xi_sty s =
  subst_ty (funcomp (PVar n_pt) xi_pt) (funcomp (SVar n_pt n_sty) xi_sty) s.
Proof.
exact (rinst_inst_ty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ty_pointwise {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty) :
  pointwise_relation _ eq (ren_ty xi_pt xi_sty)
    (subst_ty (funcomp (PVar n_pt) xi_pt) (funcomp (SVar n_pt n_sty) xi_sty)).
Proof.
exact (fun s =>
       rinst_inst_ty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
  (s : sty m_pt m_sty) :
  ren_sty xi_pt xi_sty s =
  subst_sty (funcomp (PVar n_pt) xi_pt) (funcomp (SVar n_pt n_sty) xi_sty) s.
Proof.
exact (rinst_inst_sty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_sty_pointwise {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty) :
  pointwise_relation _ eq (ren_sty xi_pt xi_sty)
    (subst_sty (funcomp (PVar n_pt) xi_pt) (funcomp (SVar n_pt n_sty) xi_sty)).
Proof.
exact (fun s =>
       rinst_inst_sty xi_pt xi_sty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_ty {m_pt m_sty : nat} (s : ty m_pt m_sty) :
  subst_ty (PVar m_pt) (SVar m_pt m_sty) s = s.
Proof.
exact (idSubst_ty (PVar m_pt) (SVar m_pt m_sty) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma instId'_ty_pointwise {m_pt m_sty : nat} :
  pointwise_relation _ eq (subst_ty (PVar m_pt) (SVar m_pt m_sty)) id.
Proof.
exact (fun s =>
       idSubst_ty (PVar m_pt) (SVar m_pt m_sty) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma instId'_sty {m_pt m_sty : nat} (s : sty m_pt m_sty) :
  subst_sty (PVar m_pt) (SVar m_pt m_sty) s = s.
Proof.
exact (idSubst_sty (PVar m_pt) (SVar m_pt m_sty) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma instId'_sty_pointwise {m_pt m_sty : nat} :
  pointwise_relation _ eq (subst_sty (PVar m_pt) (SVar m_pt m_sty)) id.
Proof.
exact (fun s =>
       idSubst_sty (PVar m_pt) (SVar m_pt m_sty) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ty {m_pt m_sty : nat} (s : ty m_pt m_sty) : ren_ty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id id s)).
Qed.

Lemma rinstId'_ty_pointwise {m_pt m_sty : nat} :
  pointwise_relation _ eq (@ren_ty m_pt m_sty m_pt m_sty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id id s)).
Qed.

Lemma rinstId'_sty {m_pt m_sty : nat} (s : sty m_pt m_sty) :
  ren_sty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id id s)).
Qed.

Lemma rinstId'_sty_pointwise {m_pt m_sty : nat} :
  pointwise_relation _ eq (@ren_sty m_pt m_sty m_pt m_sty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_sty s) (rinstInst'_sty id id s)).
Qed.

Lemma varL'_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
  (sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
  (x : fin m_sty) :
  subst_sty sigma_pt sigma_sty (SVar m_pt m_sty x) = sigma_sty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_sty_pointwise {m_pt m_sty : nat} {n_pt n_sty : nat}
  (sigma_pt : fin m_pt -> pt n_pt) (sigma_sty : fin m_sty -> sty n_pt n_sty)
  :
  pointwise_relation _ eq
    (funcomp (subst_sty sigma_pt sigma_sty) (SVar m_pt m_sty)) sigma_sty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_sty {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty)
  (x : fin m_sty) :
  ren_sty xi_pt xi_sty (SVar m_pt m_sty x) = SVar n_pt n_sty (xi_sty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_sty_pointwise {m_pt m_sty : nat} {n_pt n_sty : nat}
  (xi_pt : fin m_pt -> fin n_pt) (xi_sty : fin m_sty -> fin n_sty) :
  pointwise_relation _ eq (funcomp (ren_sty xi_pt xi_sty) (SVar m_pt m_sty))
    (funcomp (SVar n_pt n_sty) xi_sty).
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

#[global]
Instance Subst_sty  {m_pt m_sty n_pt n_sty : nat}: (Subst2 _ _ _ _) :=
 (@subst_sty m_pt m_sty n_pt n_sty).

#[global]
Instance Subst_ty  {m_pt m_sty n_pt n_sty : nat}: (Subst2 _ _ _ _) :=
 (@subst_ty m_pt m_sty n_pt n_sty).

#[global]
Instance Up_sty_sty  {m n_pt n_sty : nat}: (Up_sty _ _) :=
 (@up_sty_sty m n_pt n_sty).

#[global]
Instance Up_sty_pt  {m n_pt : nat}: (Up_pt _ _) := (@up_sty_pt m n_pt).

#[global]
Instance Up_pt_sty  {m n_pt n_sty : nat}: (Up_sty _ _) :=
 (@up_pt_sty m n_pt n_sty).

#[global]
Instance Ren_sty  {m_pt m_sty n_pt n_sty : nat}: (Ren2 _ _ _ _) :=
 (@ren_sty m_pt m_sty n_pt n_sty).

#[global]
Instance Ren_ty  {m_pt m_sty n_pt n_sty : nat}: (Ren2 _ _ _ _) :=
 (@ren_ty m_pt m_sty n_pt n_sty).

#[global]
Instance VarInstance_sty  {n_pt n_sty : nat}: (Var _ _) := (@SVar n_pt n_sty).

#[global]
Instance Subst_ub  {m_pt n_pt : nat}: (Subst1 _ _ _) := (@subst_ub m_pt n_pt).

#[global]
Instance Ren_ub  {m_pt n_pt : nat}: (Ren1 _ _ _) := (@ren_ub m_pt n_pt).

#[global]
Instance Subst_lb  {m_pt n_pt : nat}: (Subst1 _ _ _) := (@subst_lb m_pt n_pt).

#[global]
Instance Ren_lb  {m_pt n_pt : nat}: (Ren1 _ _ _) := (@ren_lb m_pt n_pt).

#[global]
Instance Subst_pt  {m_pt n_pt : nat}: (Subst1 _ _ _) := (@subst_pt m_pt n_pt).

#[global]
Instance Up_pt_pt  {m n_pt : nat}: (Up_pt _ _) := (@up_pt_pt m n_pt).

#[global]
Instance Ren_pt  {m_pt n_pt : nat}: (Ren1 _ _ _) := (@ren_pt m_pt n_pt).

#[global]
Instance VarInstance_pt  {n_pt : nat}: (Var _ _) := (@PVar n_pt).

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
Instance subst_sty_morphism  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_sty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_sty f_pt f_sty s = subst_sty g_pt g_sty t')
         (ext_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_sty_morphism2  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_sty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       ext_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance subst_ty_morphism  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_ty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => subst_ty f_pt f_sty s = subst_ty g_pt g_sty t')
         (ext_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance subst_ty_morphism2  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_ty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       ext_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance ren_sty_morphism  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_sty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_sty f_pt f_sty s = ren_sty g_pt g_sty t')
         (extRen_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_sty_morphism2  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_sty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       extRen_sty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance ren_ty_morphism  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@ren_ty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s t Eq_st =>
       eq_ind s (fun t' => ren_ty f_pt f_sty s = ren_ty g_pt g_sty t')
         (extRen_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s) t Eq_st).
Qed.

#[global]
Instance ren_ty_morphism2  {m_pt m_sty : nat} {n_pt n_sty : nat}:
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_ty m_pt m_sty n_pt n_sty)).
Proof.
exact (fun f_pt g_pt Eq_pt f_sty g_sty Eq_sty s =>
       extRen_ty f_pt f_sty g_pt g_sty Eq_pt Eq_sty s).
Qed.

#[global]
Instance subst_ub_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_ub m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_ub f_pt s = subst_ub g_pt t')
         (ext_ub f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_ub_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_ub m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_ub f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_ub_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_ub m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_ub f_pt s = ren_ub g_pt t')
         (extRen_ub f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_ub_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_ub m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => extRen_ub f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance subst_lb_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_lb m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_lb f_pt s = subst_lb g_pt t')
         (ext_lb f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_lb_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_lb m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_lb f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_lb_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_lb m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_lb f_pt s = ren_lb g_pt t')
         (extRen_lb f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_lb_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_lb m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => extRen_lb f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance subst_pt_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_pt m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => subst_pt f_pt s = subst_pt g_pt t')
         (ext_pt f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance subst_pt_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_pt m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s => ext_pt f_pt g_pt Eq_pt s).
Qed.

#[global]
Instance ren_pt_morphism  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_pt m_pt n_pt)).
Proof.
exact (fun f_pt g_pt Eq_pt s t Eq_st =>
       eq_ind s (fun t' => ren_pt f_pt s = ren_pt g_pt t')
         (extRen_pt f_pt g_pt Eq_pt s) t Eq_st).
Qed.

#[global]
Instance ren_pt_morphism2  {m_pt : nat} {n_pt : nat}:
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_pt m_pt n_pt)).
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
                    unfold up_list_sty_sty, up_list_sty_pt, up_list_pt_sty,
                     up_sty_sty, up_sty_pt, up_pt_sty, upRen_list_sty_sty,
                     upRen_list_sty_pt, upRen_list_pt_sty, upRen_sty_sty,
                     upRen_sty_pt, upRen_pt_sty, up_list_pt_pt, up_pt_pt,
                     upRen_list_pt_pt, upRen_pt_pt, up_ren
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

Import
Core.

Arguments SVar {n_pt n_sty}.

Arguments SWith {n_pt n_sty}.

Arguments SPlus {n_pt n_sty}.

Arguments SSeq {n_pt n_sty}.

Arguments SSkip {n_pt n_sty}.

Arguments SDual {n_pt n_sty}.

Arguments SMu {n_pt n_sty}.

Arguments SEnd {n_pt n_sty}.

Arguments SSnd {n_pt n_sty}.

Arguments SRcv {n_pt n_sty}.

Arguments TAnd {n_pt n_sty}.

Arguments TImp {n_pt n_sty}.

Arguments TAllS {n_pt n_sty}.

Arguments TAllP {n_pt n_sty}.

Arguments TExP {n_pt n_sty}.

Arguments TSess {n_pt n_sty}.

Arguments TBox {n_pt n_sty}.

Arguments TSum {n_pt n_sty}.

Arguments TProd {n_pt n_sty}.

Arguments TLolli {n_pt n_sty}.

Arguments TUnit {n_pt n_sty}.

Arguments UTop {n_pt}.

Arguments UPt {n_pt}.

Arguments UNone {n_pt}.

Arguments LPt {n_pt}.

Arguments LBot {n_pt}.

Arguments LNone {n_pt}.

Arguments PVar {n_pt}.

Arguments PField {n_pt}.

Arguments PDual {n_pt}.

Arguments PShift {n_pt}.

Arguments PConst {n_pt}.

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

