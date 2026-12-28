(** * A protocol that depends on a value, accepted by P_Ξ

      vd_P         : ∀ n, Pm live (Some (Some tt)) n vd_R vd_Ξ0 TUnit vd_q0
      vd_prefix    : vd_q0 is reached from the program A by new, β and
                     spawn ([vd_prefix])

    The program of .claude/notes/redesign/p-xi-internal-protocols.md §3.
    Bool is ∗ + ∗, the interface is d : (?Bool.End)_u, an end on which the
    environment sends a boolean, and c is created by A and restricted
    throughout.

      A    = let (c, c‾) = new in spawn (λu. let () = u in B c‾);
             let b = recv d in close d; send c b;
             case b of inl _ ⇒ send c (); close c | inr _ ⇒ close c
      B c‾ = let b = recv c‾ in case b of inl _ ⇒ let _ = recv c‾ in close c‾
                                         | inr _ ⇒ close c‾

    No single protocol describes c. After the first message A sends a unit
    on c if b = inl and closes c if b = inr. The entry of a restricted end
    carries no protocol, the field holds the constant [sres] = SEnd
    ([hk_shape]), and P_Ξ reads only the fit of the two pending actions
    on c ([hk_fit]). No step releases c.

    The configuration [vd_q0] is the one after A has created c (named "c")
    and spawned B (thread 1). Its held ends are those of the design, c at
    credit 2 and tickets 2 held by A, c‾ at 0 and 0 held by B, d at its
    interface entry. The new channel and the child are arbitrary in the
    semantics, and P_Ξ has no lemma that renames a channel, so the three
    steps before [vd_q0] are only shown to reach it ([vd_prefix]).

    The proof follows examples/LFFlagPair.v. A boolean checker reads one
    state, P-Held, [hready], the interface, every τ step with its update
    of Ξ, the offered receive and close on d with their updates, and a
    smaller measure. The 54 reachable states (both values of b) are
    checked by [vm_compute]. The receive on d is the one Q-Recv clause, V
    at Bool forces the payload to be inl ∗ or inr ∗ with no arriving ends,
    and the continuation is the state with that b. *)

From stdpp Require Import relations.
From GV Require Export lockfree.PAdequacy.
#[local] Set Default Proof Using "All".

(** ** The program *)

Definition cc : chan := "c".
Definition cd : chan := "d".
Definition oc : cend := EPos cc.
Definition oc' : cend := ENeg cc.
Definition od : cend := EPos cd.

Definition bv (b : bool) : expr := Inj b EUnit.

(** B on the end x. *)
Definition Bsrc (x : expr) : expr :=
  LetP (ERecv x) (Case (Var 1) (LetP (ERecv (Var 1)) (EClose (Var 0))) (EClose (Var 1))).

(** A after the creation, by de Bruijn indices: c⁺ at 1, c⁻ at 0. *)
Definition Acase : expr :=
  Case (Var 2) (App (Lam (EClose (Var 0))) (ESend (Pair EUnit (Var 1)))) (EClose (Var 1)).
Definition Arest (xc : expr) : expr :=
  LetP (ERecv (Chan od)) (LetU (EClose (Var 0)) (App (Lam Acase) (ESend (Pair (Var 1) xc)))).

Definition vd_A : expr :=
  LetP ENew (LetU (ESpawn (Lam (LetU (Var 0) (Bsrc (Var 1))))) (Arest (Var 3))).

(** ** The positions of A and B *)

Definition e1c : expr := App (Lam (EClose (Var 0))) (ESend (Pair EUnit (Var 1))).
Definition Kc (b : expr) : expr := App (Lam (Case b e1c (EClose (Var 1)))) (ESend (Pair b (Chan oc))).

Definition tA (b : bool) (p : nat) : expr :=
  match p with
  | 0 => LetU EUnit (Arest (Chan oc))
  | 1 => Arest (Chan oc)
  | 2 => LetP (Pair (bv b) (Chan od)) (LetU (EClose (Var 0)) (App (Lam Acase) (ESend (Pair (Var 1) (Chan oc)))))
  | 3 => LetU (EClose (Chan od)) (Kc (bv b))
  | 4 => LetU EUnit (Kc (bv b))
  | 5 => Kc (bv b)
  | 6 => App (Lam (Case (bv b) e1c (EClose (Var 1)))) (Chan oc)
  | 7 => Case (bv b) (App (Lam (EClose (Var 0))) (ESend (Pair EUnit (Chan oc)))) (EClose (Chan oc))
  | 8 => if b then EClose (Chan oc) else App (Lam (EClose (Var 0))) (ESend (Pair EUnit (Chan oc)))
  | 9 => if b then EUnit else App (Lam (EClose (Var 0))) (Chan oc)
  | 10 => if b then EUnit else EClose (Chan oc)
  | _ => EUnit
  end.

Definition lA (b : bool) (p : nat) : option tlabel :=
  match p with
  | 0 | 2 | 4 | 6 | 7 => Some LBeta
  | 1 => Some (LSess (SRecv od (bv b)))
  | 3 => Some (LSess (SClose od))
  | 5 => Some (LSess (SSend oc (bv b)))
  | 8 => Some (if b then LSess (SClose oc) else LSess (SSend oc EUnit))
  | 9 => if b then None else Some LBeta
  | 10 => if b then None else Some (LSess (SClose oc))
  | _ => None
  end.

Definition Bt : expr := Bsrc (Chan oc').

Definition tB (b : bool) (p : nat) : expr :=
  match p with
  | 0 => App (Lam (LetU (Var 0) Bt)) EUnit
  | 1 => LetU EUnit Bt
  | 2 => Bt
  | 3 => LetP (Pair (bv b) (Chan oc')) (Case (Var 1) (LetP (ERecv (Var 1)) (EClose (Var 0))) (EClose (Var 1)))
  | 4 => Case (bv b) (LetP (ERecv (Chan oc')) (EClose (Var 0))) (EClose (Chan oc'))
  | 5 => if b then EClose (Chan oc') else LetP (ERecv (Chan oc')) (EClose (Var 0))
  | 6 => if b then EUnit else LetP (Pair EUnit (Chan oc')) (EClose (Var 0))
  | 7 => if b then EUnit else EClose (Chan oc')
  | _ => EUnit
  end.

Definition lB (b : bool) (p : nat) : option tlabel :=
  match p with
  | 0 | 1 | 3 | 4 => Some LBeta
  | 2 => Some (LSess (SRecv oc' (bv b)))
  | 5 => Some (if b then LSess (SClose oc') else LSess (SRecv oc' EUnit))
  | 6 => if b then None else Some LBeta
  | 7 => if b then None else Some (LSess (SClose oc'))
  | _ => None
  end.

(** ** Thread steps *)

Ltac tinv H :=
  let Hh := fresh "Hh" in let f := fresh "f" in let Hs := fresh "Hs" in let Heq := fresh "Heq" in
  apply tstep_inv in H as [Hh|(f & ? & ? & ? & Heq & -> & Hs)];
  [inversion Hh; subst; clear Hh
  |destruct f; simpl in Heq |- *; try discriminate Heq; injection Heq; clear Heq; intros; subst;
   try discriminate;
   first [exfalso; apply (val_no_tstep _ _ _ Hs); done | tinv Hs]].

Ltac tfin :=
  eexists; split; [reflexivity|];
  first
  [ left; split; reflexivity
  | match goal with |- (LSess (SRecv _ ?v) = LSess (SRecv _ ?w) ∧ _) ∨ _ =>
      destruct (decide (v = w)) as [->|?];
      [left; split; reflexivity|right; eauto 10] end ].

Definition Tok (l : option tlabel) (next : expr) (α : tlabel) (e' : expr) : Prop :=
  ∃ α0, l = Some α0 ∧ ((α = α0 ∧ e' = next) ∨
    (∃ o v v0, α0 = LSess (SRecv o v0) ∧ α = LSess (SRecv o v) ∧ v ≠ v0)).

Lemma tA_step b p α e' : tstep (tA b p) α e' → Tok (lA b p) (tA b (S p)) α e'.
Proof.
  unfold Tok. intros H.
  destruct p as [|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]; try destruct b; simpl in H; tinv H; try tfin.
  all: exfalso; match goal with Hv : context [is_val _] |- _ => simpl in Hv; done end.
Qed.

Lemma tB_step b p α e' : tstep (tB b p) α e' → Tok (lB b p) (tB b (S p)) α e'.
Proof.
  unfold Tok. intros H.
  destruct p as [|[|[|[|[|[|[|[|p]]]]]]]]; try destruct b; simpl in H; tinv H; try tfin.
  all: exfalso; match goal with Hv : context [is_val _] |- _ => simpl in Hv; done end.
Qed.

(** The receive on d with any value. *)
Definition Krecv (w : expr) : expr :=
  LetP (Pair w (Chan od)) (LetU (EClose (Var 0)) (App (Lam Acase) (ESend (Pair (Var 1) (Chan oc))))).

Lemma tA1_step b α e' : tstep (tA b 1) α e' → ∃ w, α = LSess (SRecv od w) ∧ e' = Krecv w.
Proof. intros H. simpl in H. tinv H; eauto. Qed.

Lemma close_can o : tstep (EClose (Chan o)) (LSess (SClose o)) EUnit.
Proof. apply tstep_head, t_act_close. Qed.

Lemma tA_can b p α0 : lA b p = Some α0 → tstep (tA b p) α0 (tA b (S p)).
Proof.
  destruct p as [|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]; try destruct b; simpl; intros [= <-]; try done.
  all: first
    [ apply tstep_head; first [apply t_act_let_unit|by apply t_act_let_pair|by apply t_act_app
        |by apply t_act_case_inl|by apply t_act_case_inr|apply t_act_close]
    | apply (tstep_fill (FLetP _)); [done|]; apply tstep_head, t_act_recv; done
    | apply (tstep_fill (FLetU _)); [done|]; apply close_can
    | apply (tstep_fill (FAppR _)); [done|]; apply tstep_head; by apply t_act_send ].
Qed.

Lemma tB_can b p α0 : lB b p = Some α0 → tstep (tB b p) α0 (tB b (S p)).
Proof.
  destruct p as [|[|[|[|[|[|[|[|p]]]]]]]]; try destruct b; simpl; intros [= <-]; try done.
  all: first
    [ apply tstep_head; first [apply t_act_let_unit|by apply t_act_let_pair|by apply t_act_app
        |by apply t_act_case_inl|by apply t_act_case_inr|apply t_act_close]
    | apply (tstep_fill (FLetP _)); [done|]; apply tstep_head, t_act_recv; done ].
Qed.

(** ** States: the positions of A and B, and the boolean *)

Definition stt : Type := (nat * nat * bool)%type.

Definition tm (s : stt) (i : nat) : expr :=
  let '(pA, pB, b) := s in match i with 0 => tA b pA | 1 => tB b pB | _ => EUnit end.

Definition lab (s : stt) (i : nat) : option tlabel :=
  let '(pA, pB, b) := s in match i with 0 => lA b pA | 1 => lB b pB | _ => None end.

Definition bump (i : nat) (s : stt) : stt :=
  let '(pA, pB, b) := s in match i with 0 => (S pA, pB, b) | _ => (pA, S pB, b) end.

Definition Mof (s : stt) : gmap nat expr := <[0 := tm s 0]> {[1 := tm s 1]}.

(** c is open until A closes it. *)
Definition copen (s : stt) : bool := let '(pA, pB, b) := s in pA <? (if b then 9 else 11).
Definition cl (s : stt) : list chan := if copen s then cc :: [] else [].

Definition qof (s : stt) : config := (list_to_set (cl s), Mof s).

Definition meas (s : stt) : nat := let '(pA, pB, b) := s in (12 - pA) + (9 - pB).

Lemma T_step s i α e' : i ≤ 1 → tstep (tm s i) α e' → Tok (lab s i) (tm (bump i s) i) α e'.
Proof.
  destruct s as [[pA pB] b]. intros Hi H. destruct i as [|[|i]]; [| |lia]; simpl in *.
  - exact (tA_step _ _ _ _ H).
  - exact (tB_step _ _ _ _ H).
Qed.

Lemma T_can s i α0 : i ≤ 1 → lab s i = Some α0 → tstep (tm s i) α0 (tm (bump i s) i).
Proof.
  destruct s as [[pA pB] b]. intros Hi H. destruct i as [|[|i]]; [| |lia]; simpl in *.
  - by apply tA_can.
  - by apply tB_can.
Qed.

Lemma lab_shape s i α0 : lab s i = Some α0 →
  α0 = LBeta ∨ (∃ o v, α0 = LSess (SSend o v)) ∨ (∃ o v, α0 = LSess (SRecv o v)) ∨ (∃ o, α0 = LSess (SClose o)).
Proof.
  destruct s as [[pA pB] b]. destruct i as [|[|i]]; simpl; [| |done].
  - destruct pA as [|[|[|[|[|[|[|[|[|[|[|pA]]]]]]]]]]]; destruct b; simpl; intros H; inversion H; subst; eauto 10.
  - destruct pB as [|[|[|[|[|[|[|[|pB]]]]]]]]; destruct b; simpl; intros H; inversion H; subst; eauto 10.
Qed.

Lemma tm_bump_ne s i j : i ≤ 1 → i ≠ j → tm (bump i s) j = tm s j.
Proof. destruct s as [[pA pB] b]. intros Hi H. destruct i as [|[|i]], j as [|[|j]]; simpl; done || lia. Qed.

Lemma Mof_lookup s i e : Mof s !! i = Some e → i ≤ 1 ∧ e = tm s i.
Proof.
  unfold Mof. intros H. destruct (decide (i = 0)) as [->|H0]; [rewrite lookup_insert_eq in H; injection H as <-; split; [lia|done]|].
  rewrite lookup_insert_ne in H by done. apply lookup_singleton_Some in H as [<- <-]. split; [lia|done].
Qed.

Lemma Mof_tm s i : i ≤ 1 → Mof s !! i = Some (tm s i).
Proof.
  intros Hi. unfold Mof. destruct i as [|[|i]]; [| |lia].
  - by rewrite lookup_insert_eq.
  - by rewrite lookup_insert_ne, lookup_singleton_eq.
Qed.

Lemma Mof_bump s i : i ≤ 1 → <[i := tm (bump i s) i]> (Mof s) = Mof (bump i s).
Proof.
  intros Hi. unfold Mof. destruct s as [[pA pB] b].
  destruct i as [|[|i]]; [| |lia]; simpl.
  - by rewrite insert_insert_eq.
  - rewrite insert_insert_ne by done. by rewrite insert_singleton_eq.
Qed.

Lemma bump_comm i j s : i ≤ 1 → j ≤ 1 → i ≠ j → bump i (bump j s) = bump j (bump i s).
Proof. destruct s as [[pA pB] b]. intros. destruct i as [|[|i]], j as [|[|j]]; simpl; done || lia. Qed.

Lemma T_step_exact s i α e' α0 : i ≤ 1 → tstep (tm s i) α e' → lab s i = Some α0 →
  (∀ o v, α = LSess (SRecv o v) → α0 = LSess (SRecv o v)) → α = α0 ∧ e' = tm (bump i s) i.
Proof.
  intros Hi H Hl Hv. destruct (T_step s i α e' Hi H) as (α1 & Hl1 & [[-> ->]|(o & v & v0 & -> & -> & Hne)]).
  - rewrite Hl in Hl1. by injection Hl1 as ->.
  - exfalso. rewrite Hl in Hl1. injection Hl1 as Hl1. apply Hne. specialize (Hv o v eq_refl). congruence.
Qed.

Lemma step_lab s i α e' : i ≤ 1 → tstep (tm s i) α e' →
  ∃ α0, lab s i = Some α0 ∧ (α = α0 ∨ ∃ o v v0, α0 = LSess (SRecv o v0) ∧ α = LSess (SRecv o v)).
Proof.
  intros Hi H. destruct (T_step s i α e' Hi H) as (α0 & Hl & [[-> _]|(o & v & v0 & -> & -> & _)]); eauto 10.
Qed.

(** The steps of a configuration of a state. A synchronization meets
    the sender's label, the receiver at the same value. *)
Lemma q_step s ev q' : istep (qof s) ev q' →
  (∃ i, i ≤ 1 ∧ ev = EvSolo i LBeta PickNone ∧ lab s i = Some LBeta ∧ q' = (list_to_set (cl s), Mof (bump i s)))
  ∨ (∃ i j o v f', i ≤ 1 ∧ j ≤ 1 ∧ i ≠ j ∧ ev = EvSync i j (SSend o v) ∧ lab s i = Some (LSess (SSend o v)) ∧
       tstep (tm s j) (LSess (SRecv (edual o) v)) f' ∧
       q' = (list_to_set (cl s), <[j := f']> (Mof (bump i s))))
  ∨ (∃ i j o, i ≤ 1 ∧ j ≤ 1 ∧ i ≠ j ∧ ev = EvSync i j (SClose o) ∧ lab s i = Some (LSess (SClose o)) ∧
       lab s j = Some (LSess (SClose (edual o))) ∧
       q' = (list_to_set (cl s) ∖ {[ech o]}, Mof (bump j (bump i s))))
  ∨ (∃ i σ e', i ≤ 1 ∧ ev = EvOffer i σ ∧ tstep (tm s i) (LSess σ) e' ∧
       subjs σ ## (list_to_set (cl s) : gset chan) ∧ q' = (list_to_set (cl s) ∖ sentc σ, <[i := e']> (Mof s))).
Proof.
  unfold qof. intros Hst.
  inversion Hst as [C0 M0 i α e e' Hi Hs' Hα|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC|C0 M0 i e odx e' Hi Hs']; subst.
  - apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i α e' Hi Hs') as (α0 & Hl & [->|(o & v & v0 & -> & ->)]); [|by destruct Hα].
    destruct (lab_shape s i α0 Hl) as [->|[(o & v & ->)|[(o & v & ->)|(o & ->)]]];
      [|by destruct Hα as [?|?]|by destruct Hα as [?|?]|by destruct Hα as [?|?]].
    left. exists i. split_and!; [done|done|done|].
    destruct (T_step_exact s i LBeta e' LBeta Hi Hs' Hl ltac:(done)) as [_ ->]. by rewrite Mof_bump.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o & v & v0 & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o & v & ?)|[(o & v & ?)|(o & ?)]]]; done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o & v' & v0 & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o & v' & ?)|[(o & v' & ?)|(o & ?)]]]; done.
  - apply Mof_lookup in Hi as [Hi ->]. apply Mof_lookup in Hj as [Hj ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & v0 & _ & ?)]); [|done].
    destruct (T_step_exact s i _ e' _ Hi He Hl ltac:(done)) as [_ ->].
    right; left. exists i, j, o, v, f'. split_and!; try done.
    rewrite Mof_bump by done. done.
  - apply Mof_lookup in Hi as [Hi ->]. apply Mof_lookup in Hj as [Hj ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & v0 & _ & ?)]); [|done].
    destruct (step_lab s j _ f' Hj Hf) as (α1 & Hl1 & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
    destruct (T_step_exact s j _ f' _ Hj Hf Hl1 ltac:(done)) as [_ ->].
    destruct (T_step_exact s i _ e' _ Hi He Hl ltac:(done)) as [_ ->].
    right; right; left. exists i, j, o. split_and!; try done.
    f_equal. rewrite Mof_bump by done. rewrite <-(tm_bump_ne (bump j s) i j) by done.
    rewrite (bump_comm i j) by done. by rewrite Mof_bump.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & v0 & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o' & v' & v0 & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
  - apply Mof_lookup in Hi as [Hi ->]. right; right; right. exists i, σ, e'. done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o' & v' & v0 & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
Qed.

(** ** Held ends as association lists *)

(** The protocols that occur, by a code. *)
Inductive pk := KSnd | KRcv | KEnd.
Global Instance pk_eq_dec : EqDecision pk.
Proof. solve_decision. Defined.

Definition U0 : ty := TSum TUnit TUnit.
Definition pty (k : pk) : sty :=
  match k with KSnd => SSeq (SSnd 0 U0) SEnd | KRcv => SSeq (SRcv 0 U0) SEnd | KEnd => SEnd end.

Lemma pty_nidle k : ¬ idle (pty k).
Proof. unfold idle. intros H. destruct k; vm_compute in H; discriminate. Qed.

Abbreviation centry := (nat * ((pk * point) * (fuel * tix)))%type.
Definition decE (c : centry) : hentry := (c.1, ((pty c.2.1.1, c.2.1.2), c.2.2)).
Definition Ξl (L : list (cend * centry)) : held := list_to_map ((λ p : cend * centry, (p.1, decE p.2)) <$> L).

Fixpoint alookup (k : cend) (L : list (cend * centry)) : option centry :=
  match L with [] => None | p :: L' => if decide (k = p.1) then Some p.2 else alookup k L' end.

Lemma Ξl_lookup L k : Ξl L !! k = decE <$> alookup k L.
Proof.
  induction L as [|[k' c] L IH]; [done|]. unfold Ξl in *. simpl.
  case_decide as Hk; [subst; by rewrite lookup_insert_eq|]. rewrite lookup_insert_ne by done. exact IH.
Qed.

Lemma alookup_in k L c : alookup k L = Some c → (k, c) ∈ L.
Proof.
  induction L as [|[k' c'] L IH]; [done|]. simpl. case_decide as Hk; [intros [= <-]; subst; left|].
  intros Hl. right. by apply IH.
Qed.

Lemma alookup_None k L : alookup k L = None ↔ k ∉ L.*1.
Proof.
  induction L as [|[k' c'] L IH]; simpl; [set_solver|]. case_decide; [subst; set_solver|].
  rewrite IH. set_solver.
Qed.

Lemma dom_Ξl k L : k ∈ dom (Ξl L) ↔ k ∈ L.*1.
Proof.
  rewrite elem_of_dom, Ξl_lookup. destruct (alookup k L) eqn:E; simpl.
  - split; [|by eexists]. intros _. destruct (decide (k ∈ L.*1)) as [?|Hn]; [done|].
    apply alookup_None in Hn. congruence.
  - apply alookup_None in E. split; [by intros []|done].
Qed.

(** The decrement of the actor i outside X. *)
Definition vpred (a : fuel) : fuel := match a with Some (S c) => Some c | _ => a end.

Definition hupd (i : nat) (X : list cend) (p : cend * centry) : centry :=
  if (p.2.1 =? i) && negb (bool_decide (p.1 ∈ X)) then (p.2.1, (p.2.2.1, (vpred p.2.2.2.1, p.2.2.2.2))) else p.2.

Definition hdl (i : nat) (X : list cend) (L : list (cend * centry)) : list (cend * centry) :=
  (λ p, (p.1, hupd i X p)) <$> L.

Definition credok (i : nat) (X : list cend) (L : list (cend * centry)) : bool :=
  forallb (λ p, if (p.2.1 =? i) && negb (bool_decide (p.1 ∈ X))
                then match p.2.2.2.1 with Some (S _) => true | _ => false end else true) L.

Lemma alookup_hdl i X L k : alookup k (hdl i X L) = (λ c, hupd i X (k, c)) <$> alookup k L.
Proof. induction L as [|[k' c'] L IH]; [done|]. simpl. case_decide; [by subst|exact IH]. Qed.

Lemma hlow_hdl i X Xs L : (∀ o, o ∈ Xs ↔ o ∈ X) → credok i X L = true →
  hlow i Xs (Ξl L) (Ξl (hdl i X L)).
Proof.
  intros HX Hc. split_and!.
  - apply set_eq. intros k. rewrite !elem_of_dom, !Ξl_lookup, alookup_hdl.
    destruct (alookup k L); simpl; split; intros [? ?]; by eexists.
  - intros o he. rewrite !Ξl_lookup, alookup_hdl. intros (c & Ho & ->)%fmap_Some Hne.
    rewrite Ho. simpl. f_equal. destruct c as [h [[k x] [a m]]]. unfold hupd, decE in *. simpl in *.
    destruct Hne as [Hne|HoX].
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). done.
    + rewrite bool_decide_true by (by apply HX). by rewrite andb_false_r.
  - intros o en. rewrite !Ξl_lookup, alookup_hdl. intros (c & Ho & Hc')%fmap_Some HoX _.
    destruct c as [h [[k x] [a m]]]. unfold decE in Hc'. simpl in Hc'. injection Hc' as -> Hen. subst en. simpl.
    split; [intros Hi; by destruct (pty_nidle k)|]. intros _.
    pose proof (alookup_in _ _ _ Ho) as Hin. unfold credok in Hc. rewrite forallb_forall in Hc.
    specialize (Hc _ (proj1 (list_elem_of_In _ _) Hin)). simpl in Hc.
    rewrite Nat.eqb_refl, bool_decide_false in Hc by (by rewrite <-HX). simpl in Hc.
    destruct a as [[|c]|]; try done. exists (Some c). rewrite Ho. simpl. unfold hupd. simpl.
    rewrite Nat.eqb_refl, bool_decide_false by (by rewrite <-HX). simpl. split; [done|].
    unfold flt. simpl. lia.
Qed.

Lemma hmove_id i j Ξ : hmove i j ∅ Ξ Ξ.
Proof. split_and!; [done|by intros|]. intros o en Ho. set_solver. Qed.

(** Two lists with the same lookups give one map. *)
Definition aeqb (L1 L2 : list (cend * centry)) : bool :=
  forallb (λ k, bool_decide (alookup k L1 = alookup k L2)) (L1.*1 ++ L2.*1).

Lemma Ξl_eq L1 L2 : aeqb L1 L2 = true → Ξl L1 = Ξl L2.
Proof.
  intros H. apply map_eq. intros k. rewrite !Ξl_lookup. f_equal.
  unfold aeqb in H. rewrite forallb_forall in H.
  destruct (decide (k ∈ L1.*1 ++ L2.*1)) as [Hk|Hk].
  - specialize (H k (proj1 (list_elem_of_In _ _) Hk)). by apply bool_decide_eq_true in H.
  - rewrite elem_of_app in Hk. rewrite (proj2 (alookup_None k L1)), (proj2 (alookup_None k L2)); [done| |]; tauto.
Qed.

Lemma alookup_filter k o L : alookup k (filter (λ p : cend * centry, p.1 ≠ o) L) = if decide (k = o) then None else alookup k L.
Proof.
  induction L as [|[k' c'] L IH]; simpl; [by destruct (decide (k = o))|].
  rewrite filter_cons. simpl. destruct (decide (k' ≠ o)) as [H1|H1]; simpl.
  - repeat case_decide; subst; congruence.
  - apply dec_stable in H1. subst. rewrite IH. repeat case_decide; congruence.
Qed.

Lemma Ξl_delete o L : delete o (Ξl L) = Ξl (filter (λ p : cend * centry, p.1 ≠ o) L).
Proof.
  apply map_eq. intros k. rewrite Ξl_lookup, alookup_filter.
  destruct (decide (k = o)) as [->|Hk]; [by rewrite lookup_delete_eq|].
  rewrite lookup_delete_ne by done. by rewrite Ξl_lookup.
Qed.

Lemma Ξl_alookup L o c : alookup o L = Some c → Ξl L !! o = Some (decE c).
Proof. intros H. by rewrite Ξl_lookup, H. Qed.

Lemma Ξl_Some L o i en : Ξl L !! o = Some (i, en) →
  ∃ c, alookup o L = Some c ∧ c.1 = i ∧ en = (pty c.2.1.1, c.2.1.2, c.2.2) ∧ (o, c) ∈ L.
Proof.
  rewrite Ξl_lookup. intros (c & Hc & He)%fmap_Some. unfold decE in He. injection He as -> ->.
  exists c. split_and!; [done|done|done|]. by apply alookup_in.
Qed.

Lemma hview_Ξl L o en : hview (Ξl L) !! o = Some en → ∃ i, Ξl L !! o = Some (i, en).
Proof. unfold hview. rewrite lookup_fmap. intros ([i en'] & H & ->)%fmap_Some. by exists i. Qed.

Lemma forallb_at {A} (f : A → bool) l x : forallb f l = true → x ∈ l → f x = true.
Proof. rewrite forallb_forall. intros H Hx. by apply H, list_elem_of_In. Qed.

Lemma Ξl_cons k c L : Ξl ((k, c) :: L) = <[k := decE c]> (Ξl L).
Proof. done. Qed.

(** The largest decrement of the receiver is the list decrement: every
    protocol of the table is live. *)
Lemma hlmax_hdl i X L : hlmax i (list_to_set X) (Ξl L) = Ξl (hdl i X L).
Proof.
  apply map_eq. intros o. unfold hlmax. rewrite map_lookup_imap, !Ξl_lookup, alookup_hdl.
  destruct (alookup o L) as [[h [[k x] [a m]]]|]; simpl; [|done]. f_equal. unfold hupd, decE. simpl.
  destruct (decide (h = i)) as [->|Hh].
  - rewrite Nat.eqb_refl. simpl. destruct (decide (o ∈ X)) as [HX|HX].
    + rewrite bool_decide_true by done. rewrite decide_False; [done|]. rewrite elem_of_list_to_set. tauto.
    + rewrite bool_decide_false by done. rewrite decide_True; [|rewrite elem_of_list_to_set; split_and!; [done|done|apply pty_nidle]].
      simpl. f_equal. f_equal. f_equal. destruct a as [[|c]|]; simpl; [done|by rewrite Nat.sub_0_r|done].
  - rewrite (proj2 (Nat.eqb_neq _ _) Hh). simpl. rewrite decide_False; [done|]. simpl. tauto.
Qed.

(** The interface of a table: the entries off the restricted channels. *)
Lemma hifc_Ξl C L k : hifc C (Ξl L) !! k = if decide (ech k ∈ C) then None else (λ c, (decE c).2) <$> alookup k L.
Proof.
  unfold hifc. rewrite map_lookup_filter. unfold hview. rewrite lookup_fmap, Ξl_lookup.
  destruct (alookup k L) as [c|]; simpl; [|by case_decide].
  case_decide as Hk; simpl.
  - rewrite option_guard_False; [done|]. tauto.
  - rewrite option_guard_True; done.
Qed.

(** ** The held ends of a state *)

Definition pu : point := MkPt (NConst 0) true 0.
Definition pp : point := MkPt (NConst 1) true 0.

(** The point of c at A's position, of c‾ at B's, and the credit of c:
    one unit less at each action of A on d, the tickets at a message. *)
Definition cpt (p : nat) : point := if p <=? 5 then pp else if p <=? 8 then pt_shift 1 pp else pt_shift 1 (pt_shift 1 pp).
Definition cpt' (p : nat) : point :=
  if p <=? 2 then pt_dual pp else if p <=? 5 then pt_shift 1 (pt_dual pp) else pt_shift 1 (pt_shift 1 (pt_dual pp)).
Definition ccr (p : nat) : nat := if p <=? 1 then 2 else if p <=? 3 then 1 else if p <=? 5 then 0 else 2.

Definition vd_xl (s : stt) : list (cend * centry) :=
  let '(pA, pB, b) := s in
  (if pA <=? 1 then (od, (0, ((KRcv, pu), (Some 0, (Some 0, Some 2))))) :: []
   else if pA <=? 3 then (od, (0, ((KEnd, pt_shift 1 pu), (Some 0, (Some 0, Some 2))))) :: [] else []) ++
  (if copen s then (oc, (0, ((KEnd, cpt pA), (Some (ccr pA), (Some 2, Some 2))))) ::
                   (oc', (1, ((KEnd, cpt' pB), (Some 0, (Some 0, Some 2))))) :: [] else []).

Definition vd_Ξ (s : stt) : held := Ξl (vd_xl s).

(** ** The updates of Ξ *)

Definition send_target (i j : nat) (o : cend) (L : list (cend * centry)) : option (list (cend * centry)) :=
  match alookup o L, alookup (edual o) L with
  | Some (i1, ((_, x), (a, m))), Some (j1, ((_, x'), (a', m'))) =>
      if (i1 =? i) && (j1 =? j) && credok i (o :: []) L && credok j (edual o :: []) (hdl i (o :: []) L)
      then Some ((o, (i, ((KEnd, pt_shift 1 x), (m.1, m)))) :: (edual o, (j, ((KEnd, pt_shift 1 x'), (m'.1, m')))) ::
                 hdl j (edual o :: []) (hdl i (o :: []) L))
      else None
  | _, _ => None
  end.

Definition close_target (i j : nat) (o : cend) (L : list (cend * centry)) : option (list (cend * centry)) :=
  match alookup o L, alookup (edual o) L with
  | Some (i1, _), Some (j1, _) =>
      if (i1 =? i) && (j1 =? j) && credok i (o :: []) L && credok j (edual o :: []) (hdl i (o :: []) L)
      then Some (filter (λ p : cend * centry, p.1 ≠ o)
                   (filter (λ p : cend * centry, p.1 ≠ edual o) (hdl j (edual o :: []) (hdl i (o :: []) L))))
      else None
  | _, _ => None
  end.

Definition close_off (i : nat) (o : cend) (L : list (cend * centry)) : option (list (cend * centry)) :=
  match alookup o L with
  | Some (i1, _) => if (i1 =? i) && credok i (o :: []) L
                    then Some (filter (λ p : cend * centry, p.1 ≠ o) (hdl i (o :: []) L)) else None
  | None => None
  end.

Definition recv_off (i : nat) (o : cend) (L : list (cend * centry)) : option (list (cend * centry)) :=
  match alookup o L with
  | Some (i1, ((KRcv, x), (a, m))) =>
      if (i1 =? i) && credok i (o :: []) L then Some ((o, (i, ((KEnd, pt_shift 1 x), (m.1, m)))) :: hdl i (o :: []) L)
      else None
  | _ => None
  end.

Lemma fends_bv b : fends (bv b) = ∅.
Proof. by destruct b. Qed.

Lemma hnext_send C i j o v L L' : fends v = ∅ → send_target i j o L = Some L' →
  hnext C (EvSync i j (SSend o v)) (Ξl L) (Ξl L').
Proof.
  intros Hv. unfold send_target. destruct (alookup o L) as [[i1 [[k x] [a m]]]|] eqn:E1; try done.
  destruct (alookup (edual o) L) as [[j1 [[k' x'] [a' m']]]|] eqn:E2; try done.
  destruct ((i1 =? i) && (j1 =? j) && credok i (o :: []) L && credok j (edual o :: []) (hdl i (o :: []) L))
    eqn:Hb; [|done].
  intros [= <-]. apply andb_true_iff in Hb as [Hb Hc2]. apply andb_true_iff in Hb as [Hb Hc1].
  apply andb_true_iff in Hb as [Hi Hj]. apply Nat.eqb_eq in Hi as ->. apply Nat.eqb_eq in Hj as ->.
  apply hnext_of. cbn [hstep].
  exists (fends v), (pty k), x, a, m, (pty k'), x', a', m',
    (Ξl (hdl i (o :: []) L)), (Ξl (hdl j (edual o :: []) (hdl i (o :: []) L))),
    (Ξl (hdl j (edual o :: []) (hdl i (o :: []) L))).
  split_and!.
  - exact (Ξl_alookup _ _ _ E1).
  - exact (Ξl_alookup _ _ _ E2).
  - rewrite Hv. set_solver.
  - apply hlow_hdl; [|done]. intros o0. rewrite Hv. set_solver.
  - apply hlow_hdl; [|done]. intros o0. set_solver.
  - rewrite Hv. apply hmove_id.
  - exists ∅. split; [apply hacqs_empty|]. rewrite (right_id_L ∅ (∪)). by rewrite !Ξl_cons.
Qed.

Lemma hnext_close C i j o L L' : close_target i j o L = Some L' →
  hnext C (EvSync i j (SClose o)) (Ξl L) (Ξl L').
Proof.
  unfold close_target. destruct (alookup o L) as [[i1 c1]|] eqn:E1; try done.
  destruct (alookup (edual o) L) as [[j1 c2]|] eqn:E2; try done.
  destruct ((i1 =? i) && (j1 =? j) && credok i (o :: []) L && credok j (edual o :: []) (hdl i (o :: []) L))
    eqn:Hb; [|done].
  intros [= <-]. apply andb_true_iff in Hb as [Hb Hc2]. apply andb_true_iff in Hb as [Hb Hc1].
  apply andb_true_iff in Hb as [Hi Hj]. apply Nat.eqb_eq in Hi as ->. apply Nat.eqb_eq in Hj as ->.
  apply hnext_of. cbn [hstep]. exists (Ξl (hdl i (o :: []) L)), (Ξl (hdl j (edual o :: []) (hdl i (o :: []) L))).
  split_and!.
  - eexists. exact (Ξl_alookup _ _ _ E1).
  - eexists. exact (Ξl_alookup _ _ _ E2).
  - apply hlow_hdl; [|done]. intros o0. set_solver.
  - apply hlow_hdl; [|done]. intros o0. set_solver.
  - by rewrite !Ξl_delete.
Qed.

Lemma hnext_close_off C i o L L' : close_off i o L = Some L' →
  hnext C (EvOffer i (SClose o)) (Ξl L) (Ξl L').
Proof.
  unfold close_off. destruct (alookup o L) as [[i1 c1]|] eqn:E1; try done.
  destruct ((i1 =? i) && credok i (o :: []) L) eqn:Hb; [|done].
  intros [= <-]. apply andb_true_iff in Hb as [Hi Hc]. apply Nat.eqb_eq in Hi as ->.
  apply hnext_of. cbn [hstep]. exists (Ξl (hdl i (o :: []) L)). split_and!.
  - eexists. exact (Ξl_alookup _ _ _ E1).
  - apply hlow_hdl; [|done]. intros o0. set_solver.
  - by rewrite Ξl_delete.
Qed.

Lemma unfoldS_rcv : unfoldS (pty KRcv) = SSeq (SRcv 0 U0) SEnd.
Proof. done. Qed.

Lemma unfoldS_end : unfoldS (pty KEnd) = SEnd.
Proof. done. Qed.

(** The offered receive: the receiver's decrement exists, and hrecv
    with no arriving ends, hence no channel closed, is the table update. *)
Lemma recv_off_spec i o L L' : recv_off i o L = Some L' →
  ∃ x a m, Ξl L !! o = Some (i, ((pty KRcv, x), (a, m))) ∧ (∃ Ξ1, hlow i {[o]} (Ξl L) Ξ1) ∧
    ∀ K Ξ', K = ∅ → hrecv K i o ∅ (Ξl L) Ξ' → Ξ' = Ξl L'.
Proof.
  unfold recv_off. destruct (alookup o L) as [[i1 [[[| |] x] [a m]]]|] eqn:E1; try done.
  destruct ((i1 =? i) && credok i (o :: []) L) eqn:Hb; [|done].
  intros [= <-]. apply andb_true_iff in Hb as [Hi Hc]. apply Nat.eqb_eq in Hi as ->.
  exists x, a, m. split_and!.
  - exact (Ξl_alookup _ _ _ E1).
  - exists (Ξl (hdl i (o :: []) L)). apply hlow_hdl; [|done]. intros o0. set_solver.
  - intros K Ξ' -> (S0 & x0 & a0 & m0 & ξ & U & S & Ξ1 & Ho & Hu & _ & -> & ->). rewrite hforget_empty.
    rewrite (Ξl_alookup _ _ _ E1) in Ho. injection Ho as <- <- <- <-.
    assert (SSeq (SRcv 0 U0) SEnd = SSeq (SRcv ξ U) S) as Hu2 by (rewrite <-Hu; reflexivity). injection Hu2 as <- <- <-.
    rewrite fmap_empty, map_union_empty.
    assert ({[o]} = (list_to_set (o :: []) : gset cend)) as -> by set_solver.
    rewrite hlmax_hdl, Ξl_cons. done.
Qed.

(** ** The reachable states and the check of their steps *)

Definition prod3 (la lb : list nat) (lc : list bool) : list stt :=
  flat_map (λ a, flat_map (λ b, map (λ c, (a, b, c)) lc) lb) la.

Definition vd_reach : list stt :=
  prod3 (0 :: 1 :: []) (0 :: 1 :: 2 :: []) (false :: []) ++
  prod3 (2 :: 3 :: 4 :: 5 :: []) (0 :: 1 :: 2 :: []) (false :: true :: []) ++
  prod3 (6 :: 7 :: 8 :: []) (3 :: 4 :: 5 :: []) (false :: true :: []) ++
  prod3 (9 :: 10 :: []) (6 :: 7 :: []) (false :: []) ++ (11, 8, false) :: (9, 6, true) :: [].

Definition idx : list nat := 0 :: 1 :: [].

Lemma idx_in i : i ≤ 1 → In i idx.
Proof. intros. destruct i as [|[|i]]; simpl; tauto || lia. Qed.

Lemma idx_le i : i ∈ idx → i ≤ 1.
Proof. intros H. repeat (apply elem_of_cons in H as [->|H]; [lia|]). by apply elem_of_nil in H. Qed.

Definition okb (s : stt) (i : nat) : bool :=
  let s' := bump i s in
  bool_decide (s' ∈ vd_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  aeqb (vd_xl s') (vd_xl s).

Definition oks (s : stt) (i j : nat) (o : cend) : bool :=
  let s' := bump j (bump i s) in
  bool_decide (s' ∈ vd_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  match send_target i j o (vd_xl s) with Some L' => aeqb (vd_xl s') L' | None => false end.

(** The channels after a close: those before, but c. *)
Definition cldiff (C : list chan) (c : chan) (C' : list chan) : bool :=
  forallb (λ d, Bool.eqb (bool_decide (d ∈ C')) (bool_decide (d ∈ C) && negb (bool_decide (d = c)))) (C ++ C').

Lemma cldiff_eq C c C' : cldiff C c C' = true →
  (list_to_set C ∖ {[c]} : gset chan) = list_to_set C'.
Proof.
  intros H. apply set_eq. intros d. rewrite elem_of_difference, !elem_of_list_to_set, elem_of_singleton.
  unfold cldiff in H. rewrite forallb_forall in H.
  destruct (decide (d ∈ C ++ C')) as [Hd|Hd].
  - specialize (H d (proj1 (list_elem_of_In _ _) Hd)). apply Bool.eqb_prop in H.
    revert H. repeat case_bool_decide; simpl; intros Hb; try done; tauto.
  - rewrite elem_of_app in Hd. tauto.
Qed.

Definition okc (s : stt) (i j : nat) (o : cend) : bool :=
  let s' := bump j (bump i s) in
  bool_decide (s' ∈ vd_reach) && (meas s' <? meas s) && cldiff (cl s) (ech o) (cl s') &&
  match close_target i j o (vd_xl s) with Some L' => aeqb (vd_xl s') L' | None => false end.

(** The offered close on d. *)
Definition okco (s : stt) (i : nat) (o : cend) : bool :=
  let s' := bump i s in
  bool_decide (o = od) && bool_decide (s' ∈ vd_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  bool_decide (alookup od (vd_xl s') = None) && bool_decide ((λ c : centry, c.2.1.1) <$> alookup od (vd_xl s) = Some KEnd) &&
  match close_off i o (vd_xl s) with Some L' => aeqb (vd_xl s') L' | None => false end.

(** The offered receive on d, for both values. *)
Definition okr1 (s : stt) (b' : bool) : bool :=
  let '(pA, pB, b) := s in
  let s' := (2, pB, b') in
  bool_decide (s' ∈ vd_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  match recv_off 0 od (vd_xl s) with Some L' => aeqb (vd_xl s') L' | None => false end.

Definition okr (s : stt) (i : nat) (o : cend) : bool :=
  let '(pA, pB, b) := s in
  (i =? 0) && bool_decide (o = od) && (pA =? 1) && (pB <=? 2) && okr1 s false && okr1 s true.

(** Two threads close the two ends of a channel only when it is restricted. *)
Definition free_ok (s : stt) : bool :=
  forallb (λ i, forallb (λ j, if i =? j then true else
    match lab s i, lab s j with
    | Some (LSess (SClose o)), Some (LSess (SClose o')) => negb (bool_decide (o' = edual o)) || bool_decide (ech o ∈ cl s)
    | _, _ => true
    end) idx) idx.

Definition trans_ok (s : stt) : bool :=
  forallb (λ i,
    match lab s i with
    | Some LBeta => okb s i
    | Some (LSess (SSend o v)) => bool_decide (ech o ∈ cl s) &&
        forallb (λ j, if i =? j then true else
          match lab s j with
          | Some (LSess (SRecv o' v')) => if bool_decide (o' = edual o) then bool_decide (v' = v) && oks s i j o else true
          | _ => true end) idx
    | Some (LSess (SClose o)) => if bool_decide (ech o ∈ cl s) then
        forallb (λ j, if i =? j then true else
          match lab s j with
          | Some (LSess (SClose o')) => if bool_decide (o' = edual o) then okc s i j o else true
          | _ => true end) idx
        else okco s i o
    | Some (LSess (SRecv o _)) => if bool_decide (ech o ∈ cl s) then true else okr s i o
    | _ => true
    end) idx && free_ok s.

Lemma trans_at s i : trans_ok s = true → i ≤ 1 →
  match lab s i with
  | Some LBeta => okb s i
  | Some (LSess (SSend o v)) => bool_decide (ech o ∈ cl s) &&
      forallb (λ j, if i =? j then true else
        match lab s j with
        | Some (LSess (SRecv o' v')) => if bool_decide (o' = edual o) then bool_decide (v' = v) && oks s i j o else true
        | _ => true end) idx
  | Some (LSess (SClose o)) => if bool_decide (ech o ∈ cl s) then
      forallb (λ j, if i =? j then true else
        match lab s j with
        | Some (LSess (SClose o')) => if bool_decide (o' = edual o) then okc s i j o else true
        | _ => true end) idx
      else okco s i o
  | Some (LSess (SRecv o _)) => if bool_decide (ech o ∈ cl s) then true else okr s i o
  | _ => true
  end = true.
Proof. intros H Hi. unfold trans_ok in H. apply andb_true_iff in H as [H _]. rewrite forallb_forall in H. by apply H, idx_in. Qed.

Lemma trans_free s i j o : trans_ok s = true → i ≤ 1 → j ≤ 1 → i ≠ j →
  lab s i = Some (LSess (SClose o)) → lab s j = Some (LSess (SClose (edual o))) → ech o ∈ cl s.
Proof.
  intros H Hi Hj Hij Hl Hl'. unfold trans_ok in H. apply andb_true_iff in H as [_ H]. unfold free_ok in H.
  rewrite forallb_forall in H. specialize (H i (idx_in i Hi)). rewrite forallb_forall in H.
  specialize (H j (idx_in j Hj)). rewrite (proj2 (Nat.eqb_neq i j) Hij), Hl, Hl' in H.
  apply orb_true_iff in H as [H|H]; [by rewrite bool_decide_true in H|by apply bool_decide_eq_true in H].
Qed.

Lemma lab_send_fends s i o v : lab s i = Some (LSess (SSend o v)) → fends v = ∅.
Proof.
  destruct s as [[pA pB] b]. destruct i as [|[|i]]; simpl; [| |done].
  - destruct pA as [|[|[|[|[|[|[|[|[|[|[|pA]]]]]]]]]]]; destruct b; simpl; intros H; inversion H; subst; done.
  - destruct pB as [|[|[|[|[|[|[|[|pB]]]]]]]]; destruct b; simpl; intros H; inversion H; subst; done.
Qed.

Section steps.

  (** The τ steps of a state. *)
  Lemma step_next s ev q' : trans_ok s = true → istep (qof s) ev q' → ev_tau ev →
    ∃ s', q' = qof s' ∧ s' ∈ vd_reach ∧ meas s' < meas s ∧ hnext (qof s).1 ev (vd_Ξ s) (vd_Ξ s').
  Proof.
    intros Ht Hst Hτ.
    destruct (q_step s ev q' Hst) as [(i & Hi & -> & Hl & ->)|[(i & j & o & v & f' & Hi & Hj & Hij & -> & Hl & Hf & ->)
      |[(i & j & o & Hi & Hj & Hij & -> & Hl & Hl' & ->)|(i & σ & e' & Hi & -> & _)]]].
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H. unfold okb in H.
      apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm].
      exists (bump i s). apply bool_decide_eq_true in Hr, Hcl. apply Nat.ltb_lt in Hm.
      split_and!; [unfold qof; by rewrite Hcl|done|done|].
      apply hnext_of. cbn [hstep]. unfold vd_Ξ. by apply Ξl_eq.
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H. apply andb_true_iff in H as [_ H].
      rewrite forallb_forall in H. specialize (H j (idx_in j Hj)). simpl in H.
      rewrite (proj2 (Nat.eqb_neq i j) Hij) in H.
      destruct (step_lab s j _ f' Hj Hf) as (α1 & Hl1 & Hα1).
      assert (∃ v', lab s j = Some (LSess (SRecv (edual o) v'))) as [v' Hl'].
      { destruct Hα1 as [<-|(o1 & v1 & v0 & -> & Hv1)]; [by eexists|]. injection Hv1 as <- _. by eexists. }
      rewrite Hl', bool_decide_true in H by done. apply andb_true_iff in H as [Hvv H].
      apply bool_decide_eq_true in Hvv. subst v'.
      destruct (T_step_exact s j _ f' _ Hj Hf Hl' ltac:(intros ? ? [= <- <-]; done)) as [_ ->].
      unfold oks in H. apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm]. apply bool_decide_eq_true in Hr, Hcl. apply Nat.ltb_lt in Hm.
      destruct (send_target i j o (vd_xl s)) as [L'|] eqn:ET; [|done].
      exists (bump j (bump i s)). split_and!; [|done|done|].
      + unfold qof. rewrite Hcl. f_equal. rewrite <-(tm_bump_ne (bump j s) i j) by done.
        rewrite (bump_comm i j) by done. by rewrite Mof_bump.
      + unfold vd_Ξ. rewrite (Ξl_eq _ _ Heq). exact (hnext_send _ _ _ _ _ _ _ (lab_send_fends _ _ _ _ Hl) ET).
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H.
      rewrite bool_decide_true in H by exact (trans_free s i j o Ht Hi Hj Hij Hl Hl').
      rewrite forallb_forall in H. specialize (H j (idx_in j Hj)). simpl in H.
      rewrite (proj2 (Nat.eqb_neq i j) Hij), Hl', bool_decide_true in H by done.
      unfold okc in H. apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm]. apply bool_decide_eq_true in Hr. apply Nat.ltb_lt in Hm.
      destruct (close_target i j o (vd_xl s)) as [L'|] eqn:ET; [|done].
      exists (bump j (bump i s)). split_and!; [unfold qof; by rewrite (cldiff_eq _ _ _ Hcl)|done|done|].
      unfold vd_Ξ. rewrite (Ξl_eq _ _ Heq). exact (hnext_close _ _ _ _ _ _ ET).
    - done.
  Qed.
End steps.

(** ** P-Held of a state *)

(** The fit of two pending labels. *)
Definition lfitb (σ σ' : slabel) : bool :=
  match σ, σ' with
  | SSend _ _, SRecv _ _ | SRecv _ _, SSend _ _ | SClose _, SClose _
  | SSel _ _, SBra _ _ | SBra _ _, SSel _ _ => true
  | SLink _, _ | _, SLink _ => true
  | _, _ => false
  end.

Lemma lfitb_sound σ σ' : lfitb σ σ' = true → lfit σ σ'.
Proof. destruct σ, σ'; simpl; done. Qed.

(** The interface: d alone, on no restricted channel. *)
Definition ifcb (s : stt) : bool :=
  forallb (λ p, bool_decide (p.1 = od) || bool_decide (ech p.1 ∈ cl s)) (vd_xl s) && negb (bool_decide (cd ∈ cl s)).

Definition ifc_of (s : stt) : menv :=
  match alookup od (vd_xl s) with Some c => {[od := (decE c).2]} | None => ∅ end.

Lemma ifc_eq s : ifcb s = true → hifc (qof s).1 (vd_Ξ s) = ifc_of s.
Proof.
  unfold ifcb. intros H. apply andb_true_iff in H as [Hk Hd]. apply negb_true_iff, bool_decide_eq_false in Hd.
  apply map_eq. intros k. unfold vd_Ξ. rewrite hifc_Ξl. unfold ifc_of. simpl.
  destruct (decide (k = od)) as [->|Hne].
  - rewrite decide_False by (rewrite elem_of_list_to_set; exact Hd).
    destruct (alookup od (vd_xl s)); simpl; [by rewrite lookup_singleton_eq|by rewrite lookup_empty].
  - assert (match alookup od (vd_xl s) with Some c => {[od := (decE c).2]} | None => ∅ end !! k = (None : option mentry))
      as -> by (destruct (alookup od (vd_xl s)); [by rewrite lookup_singleton_ne|by rewrite lookup_empty]).
    case_decide as Hc; [done|]. destruct (alookup k (vd_xl s)) as [c|] eqn:Ec; [|done]. exfalso.
    pose proof (forallb_at _ _ _ Hk (alookup_in _ _ _ Ec)) as Hx. simpl in Hx.
    apply orb_true_iff in Hx as [Hx|Hx]; apply bool_decide_eq_true in Hx; [done|].
    apply Hc. by apply elem_of_list_to_set.
Qed.

Lemma ifc_of_pfree s : pfree (mproj (ifc_of s)).
Proof.
  unfold ifc_of. destruct (alookup od (vd_xl s)).
  - unfold mproj. rewrite map_fmap_singleton. apply pfree_singleton.
  - rewrite mproj_empty. intros o. rewrite dom_empty_L. set_solver.
Qed.

Definition hok_b (s : stt) : bool :=
  let L := vd_xl s in
  forallb (λ p, (p.2.1 <=? 1) && bool_decide (is_Some (lab s p.2.1))) L &&
  forallb (λ c, bool_decide (EPos c ∈ L.*1) && bool_decide (ENeg c ∈ L.*1)) (cl s) &&
  forallb (λ p, if bool_decide (ech p.1 ∈ cl s) then
                  bool_decide (p.2.2.1.1 = KEnd) &&
                  match alookup (edual p.1) L with
                  | Some c' => bool_decide (c'.2.1.2 = pt_dual p.2.2.1.2)
                  | None => true end else true) L &&
  ifcb s &&
  forallb (λ p, match p.2.2.2 with (Some a, (Some m, _)) => a <=? m | _ => false end) L &&
  forallb (λ p, if bool_decide (ech p.1 ∈ cl s) then
                  match alookup (edual p.1) L with
                  | Some c' => match p.2.2.2.2, c'.2.2.2 with
                               | (Some m1, Some u1), (Some m2, Some u2) => (m1 + m2 <=? u1) && (m1 + m2 <=? u2)
                               | _, _ => false end
                  | None => true end else true) L &&
  forallb (λ i, match lab s i with
                | Some (LSess σ0) => match act_end σ0 with
                    | Some o => match alookup o L with Some c => c.1 =? i | None => false end
                    | None => true end
                | _ => true end) idx &&
  forallb (λ i, forallb (λ j, match lab s i, lab s j with
                | Some (LSess σ0), Some (LSess σ1) => match act_end σ0, act_end σ1 with
                    | Some o, Some o' => if bool_decide (o' = edual o) then lfitb σ0 σ1 else true
                    | _, _ => true end
                | _, _ => true end) idx) idx.

Lemma lab_end s i σ0 : lab s i = Some (LSess σ0) → ∃ o, act_end σ0 = Some o ∧ sends σ0 = {[o]}.
Proof. intros H. destruct (lab_shape s i _ H) as [?|[(o & v & ?)|[(o & v & ?)|(o & ?)]]]; simplify_eq; eauto. Qed.

Lemma sess_lab s i e σ e' : Mof s !! i = Some e → tstep e (LSess σ) e' →
  i ≤ 1 ∧ ∃ σ0, lab s i = Some (LSess σ0) ∧ sends σ = sends σ0 ∧
    (∀ σ', lfit σ0 σ' → lfit σ σ') ∧ (∀ σ', lfit σ' σ0 → lfit σ' σ).
Proof.
  intros He Hs. apply Mof_lookup in He as [Hi ->]. split; [done|].
  destruct (step_lab s i _ e' Hi Hs) as (α0 & Hl & [<-|(o & v & v0 & -> & Hv)]).
  - exists σ. done.
  - injection Hv as ->. exists (SRecv o v0). split_and!; [done|done| |]; intros σ'; by destruct σ'.
Qed.

Lemma waits_lab s i o : waits (qof s) i o → i ≤ 1 ∧ ∃ σ0, lab s i = Some (LSess σ0) ∧ act_end σ0 = Some o.
Proof.
  intros (e & σ & e' & He & Hs & Ho). destruct (sess_lab s i e σ e' He Hs) as (Hi & σ0 & Hl & Hσ & _).
  split; [done|]. exists σ0. split; [done|]. destruct (lab_end s i σ0 Hl) as (o0 & H1 & H2).
  rewrite Hσ, H2 in Ho. apply elem_of_singleton in Ho as ->. done.
Qed.

Lemma hok_sound s : hok_b s = true → hok TUnit (qof s) (vd_Ξ s).
Proof.
  intros Hall. unfold hok_b in Hall.
  apply andb_true_iff in Hall as [H Hfit]. apply andb_true_iff in H as [H Hred]. apply andb_true_iff in H as [H Hts].
  apply andb_true_iff in H as [H Hcap]. apply andb_true_iff in H as [H Hifc].
  apply andb_true_iff in H as [H Hdu]. apply andb_true_iff in H as [Hth Hre].
  constructor.
  - constructor.
  - intros o i en Ho. destruct (Ξl_Some _ _ _ _ Ho) as (c & _ & <- & _ & Hin).
    pose proof (forallb_at _ _ _ Hth Hin) as Hx. apply andb_true_iff in Hx as [Hx _].
    apply Nat.leb_le in Hx. eexists. by apply Mof_tm.
  - intros o Ho _. simpl in Ho. apply elem_of_list_to_set in Ho.
    pose proof (forallb_at _ _ _ Hre Ho) as Hx. apply andb_true_iff in Hx as [H1 H2].
    apply bool_decide_eq_true in H1, H2. unfold vd_Ξ. rewrite !dom_Ξl. destruct o; simpl; done.
  - intros o i S x fm Hoc H1. simpl in Hoc. apply elem_of_list_to_set in Hoc.
    destruct (Ξl_Some _ _ _ _ H1) as (c & Hc & _ & Hen & Hin).
    pose proof (forallb_at _ _ _ Hdu Hin) as Hx. simpl in Hx. rewrite bool_decide_true in Hx by done.
    apply andb_true_iff in Hx as [Hk _]. apply bool_decide_eq_true in Hk.
    injection Hen as -> _ _. by rewrite Hk.
  - intros o i i' S x S' x' fm fm' Hoc H1 H2. simpl in Hoc. apply elem_of_list_to_set in Hoc.
    destruct (Ξl_Some _ _ _ _ H1) as (c & Hc & _ & Hen & Hin). destruct (Ξl_Some _ _ _ _ H2) as (c' & Hc' & _ & Hen' & _).
    pose proof (forallb_at _ _ _ Hdu Hin) as Hx. simpl in Hx. rewrite bool_decide_true in Hx by done. rewrite Hc' in Hx.
    apply andb_true_iff in Hx as [_ Hx]. apply bool_decide_eq_true in Hx.
    injection Hen as -> -> _. injection Hen' as -> -> _. done.
  - rewrite (ifc_eq s Hifc). apply ifc_of_pfree.
  - intros o en Ho. destruct (hview_Ξl _ _ _ Ho) as [i Hi].
    destruct (Ξl_Some _ _ _ _ Hi) as (c & _ & _ & -> & Hin).
    pose proof (forallb_at _ _ _ Hcap Hin) as Hx. simpl in Hx.
    destruct c as [h [[k y] [[a|] [[m|] u]]]]; simpl in *; try done.
    apply Nat.leb_le in Hx. split_and!; [by eexists|done|by eexists].
  - intros o en en' Hoc H1 H2. simpl in Hoc. apply elem_of_list_to_set in Hoc.
    destruct (hview_Ξl _ _ _ H1) as [i Hi]. destruct (hview_Ξl _ _ _ H2) as [i' Hi'].
    destruct (Ξl_Some _ _ _ _ Hi) as (c & _ & _ & -> & Hin). destruct (Ξl_Some _ _ _ _ Hi') as (c' & Hc' & _ & -> & _).
    pose proof (forallb_at _ _ _ Hts Hin) as Hx. simpl in Hx. rewrite bool_decide_true in Hx by done. rewrite Hc' in Hx.
    destruct c as [h [[k y] [a [[m1|] [u1|]]]]], c' as [h' [[k' y'] [a' [[m2|] [u2|]]]]]; simpl in *; try done.
    apply andb_true_iff in Hx as [Hx1 Hx2]. apply Nat.leb_le in Hx1, Hx2. unfold tpair. simpl. lia.
  - intros s0 o Hw _. destruct (waits_lab s s0 o Hw) as (Hi & σ0 & Hl & Ho).
    pose proof (forallb_at _ _ _ Hred (proj2 (list_elem_of_In _ _) (idx_in s0 Hi))) as Hx. cbv beta in Hx.
    rewrite Hl, Ho in Hx. destruct (alookup o (vd_xl s)) as [c|] eqn:Hc; [|done].
    apply Nat.eqb_eq in Hx.
    exists (decE c).2. unfold vd_Ξ. rewrite (Ξl_alookup _ _ _ Hc). destruct c; simpl in *; by subst.
  - intros s0 s1 e e' f f' σ σ' o _ He Hs Ho Hf Hs' Ho'.
    destruct (sess_lab s s0 e σ e' He Hs) as (Hi & σ0 & Hl & Hσ & Hk & _).
    destruct (sess_lab s s1 f σ' f' Hf Hs') as (Hj & σ1 & Hl' & Hσ' & _ & Hk').
    destruct (lab_end s s0 σ0 Hl) as (o0 & Hae & Hse). rewrite Hσ, Hse in Ho. apply elem_of_singleton in Ho as ->.
    destruct (lab_end s s1 σ1 Hl') as (o1 & Hae' & Hse'). rewrite Hσ', Hse' in Ho'. apply elem_of_singleton in Ho' as <-.
    pose proof (forallb_at _ _ _ Hfit (proj2 (list_elem_of_In _ _) (idx_in s0 Hi))) as Hx. cbv beta in Hx.
    pose proof (forallb_at _ _ _ Hx (proj2 (list_elem_of_In _ _) (idx_in s1 Hj))) as Hy. cbv beta in Hy.
    rewrite Hl, Hl', Hae, Hae', bool_decide_true in Hy by done.
    apply Hk, Hk', lfitb_sound, Hy.
  - intros o i en Ho _. destruct (Ξl_Some _ _ _ _ Ho) as (c & _ & <- & _ & Hin).
    pose proof (forallb_at _ _ _ Hth Hin) as Hx. apply andb_true_iff in Hx as [Hx Hl].
    apply Nat.leb_le in Hx. apply bool_decide_eq_true in Hl. destruct Hl as [α0 Hl'].
    exists (tm s c.1), α0, (tm (bump c.1 s) c.1). split; [by apply Mof_tm|]. by apply T_can.
Qed.

Lemma hok_ifcb s : hok_b s = true → ifcb s = true.
Proof. unfold hok_b. intros H. by repeat (apply andb_true_iff in H as [H ?]). Qed.

(** ** The ranked world, with u ≺ π‾ and u⁺ ≺ π‾ *)

Definition rkn (x : point) : nat :=
  match pt_root x with NConst k => 3 * k | _ => 0 end + pt_off x.
Definition vd_ρ (x : point) : rank_ord := onat (rkn x).
Definition vd_B : gset pname := list_to_set (NConst 0 :: NConst 1 :: []).

Lemma onat_lt a b : a < b → olt (onat a : rank_ord) (onat b : rank_ord).
Proof. intros H. unfold onat. apply (oadd_le_lt _ _ b); [done|apply ole_refl]. Qed.

Lemma vd_ranks : ranks_po vd_B vd_ρ.
Proof. intros x _. unfold vd_ρ. split; apply onat_lt; unfold rkn, pt_root, pt_shift, pt_dual; simpl; lia. Qed.

Definition vd_R : world := wranked_of vd_B vd_ρ vd_ranks.

Definition rootb (x : point) : bool := match pt_root x with NConst k => k <=? 1 | _ => false end.
Definition rltb (u v : point) : bool := rootb u && rootb v && (rkn u <? rkn v).

Lemma rootb_rin x : rootb x = true → rin vd_R x.
Proof.
  unfold rootb, rin. simpl. destruct (pt_root x) as [k| |]; try done. intros H. apply Nat.leb_le in H.
  unfold vd_B. destruct k as [|[|k]]; try lia; set_solver.
Qed.

Lemma rltb_sound u v : rltb u v = true → vd_R ⊢ u ≺ v.
Proof.
  unfold rltb. intros H. apply andb_true_iff in H as [H Hlt]. apply andb_true_iff in H as [Hu Hv].
  right. split_and!; [by apply rootb_rin|by apply rootb_rin|]. simpl. apply onat_lt. by apply Nat.ltb_lt.
Qed.

(** ** P-Ready of a state *)

Definition hready_b (s : stt) : bool :=
  forallb (λ i, match lab s i with
    | Some (LSess σ0) => match act_end σ0 with
        | Some o =>
            let xo := default (pvar 0) ((λ c : centry, c.2.1.2) <$> alookup o (vd_xl s)) in
            forallb (λ p, if (p.2.1 =? i) && negb (bool_decide (p.1 = o)) then rltb xo (pt_dual p.2.2.1.2) else true)
              (vd_xl s)
        | None => true end
    | _ => true end) idx.

Lemma hready_sound s W : hready_b s = true → wext vd_R W → hready W (qof s) (vd_Ξ s).
Proof.
  intros H HW i o Hw _ e en He Hne _. destruct (waits_lab s i o Hw) as (Hi & σ0 & Hl & Ho).
  pose proof (forallb_at _ _ _ H (proj2 (list_elem_of_In _ _) (idx_in i Hi))) as Hx. cbv beta in Hx.
  rewrite Hl, Ho in Hx. destruct (Ξl_Some _ _ _ _ He) as (c & _ & Hc1 & -> & Hin).
  pose proof (forallb_at _ _ _ Hx Hin) as Hy. simpl in Hy.
  rewrite Hc1, Nat.eqb_refl, bool_decide_false in Hy by done. simpl in Hy.
  apply (w_lt_mono vd_R W); [done|]. unfold hpt, vd_Ξ. rewrite Ξl_lookup.
  destruct (alookup o (vd_xl s)); simpl in *; exact (rltb_sound _ _ Hy).
Qed.

(** ** A state that is not the last one steps, or offers on d *)

Definition tau_b (s : stt) : bool :=
  existsb (λ i, match lab s i with
    | Some LBeta => true
    | Some (LSess (SSend o v)) =>
        existsb (λ j, negb (i =? j) && bool_decide (lab s j = Some (LSess (SRecv (edual o) v)))) idx
    | Some (LSess (SClose o)) => bool_decide (ech o ∈ cl s) &&
        existsb (λ j, negb (i =? j) && bool_decide (lab s j = Some (LSess (SClose (edual o))))) idx
    | _ => false end) idx.

Lemma tau_sound s : tau_b s = true → ∃ ev q', itstep (qof s) ev q'.
Proof.
  unfold tau_b. intros (i & Hi & H)%existsb_exists. apply list_elem_of_In, idx_le in Hi.
  destruct (lab s i) as [[| | | |[o v|o v|o|o b|o b|os]|odx]|] eqn:Hl; try done.
  - eexists _, _. split; [eapply p_act_beta; [by apply Mof_tm|apply (T_can s i _ Hi Hl)|by left]|done].
  - apply existsb_exists in H as (j & Hj & H). apply list_elem_of_In, idx_le in Hj.
    apply andb_true_iff in H as [Hij H]. apply negb_true_iff, Nat.eqb_neq in Hij. apply bool_decide_eq_true in H.
    eexists _, _. split; [eapply p_act_msg; [done|by apply Mof_tm|by apply Mof_tm
      |apply (T_can s i _ Hi Hl)|apply (T_can s j _ Hj H)]|done].
  - apply andb_true_iff in H as [Hc H]. apply bool_decide_eq_true in Hc.
    apply existsb_exists in H as (j & Hj & H). apply list_elem_of_In, idx_le in Hj.
    apply andb_true_iff in H as [Hij H]. apply negb_true_iff, Nat.eqb_neq in Hij. apply bool_decide_eq_true in H.
    eexists _, _. split; [eapply p_act_close; [done|by apply Mof_tm|by apply Mof_tm
      |apply (T_can s i _ Hi Hl)|apply (T_can s j _ Hj H)]|done].
Qed.

Definition offd_b (s : stt) : bool :=
  match lab s 0 with
  | Some (LSess (SRecv o _)) | Some (LSess (SClose o)) =>
      bool_decide (o = od) && bool_decide (cd ∉ cl s) && bool_decide (is_Some (alookup od (vd_xl s)))
  | _ => false
  end.

Lemma offd_sound s : offd_b s = true →
  od ∈ dom (ifc_of s) ∧ ∃ σ p', pstep (erase (qof s)) (PSess σ) p' ∧ od ∈ sends σ.
Proof.
  unfold offd_b. intros H.
  assert (∃ σ, lab s 0 = Some (LSess σ) ∧ act_end σ = Some od ∧ (ech od ∉ cl s) ∧ is_Some (alookup od (vd_xl s)))
    as (σ & Hl & Hae & Hd & [c Hc]).
  { destruct (lab s 0) as [[| | | |[o v|o v|o|o b|o b|os]|odx]|] eqn:Hl; try done;
      apply andb_true_iff in H as [H H3]; apply andb_true_iff in H as [H1 H2];
      apply bool_decide_eq_true in H1, H2, H3; subst; eexists; split_and!; done. }
  split; [unfold ifc_of; rewrite Hc; by rewrite dom_singleton_L, elem_of_singleton|].
  destruct (lab_end s 0 σ Hl) as (o0 & Hae' & Hse). rewrite Hae in Hae'. injection Hae' as <-.
  exists σ, (erase (list_to_set (cl s) ∖ sentc σ, <[0 := tm (bump 0 s) 0]> (Mof s))). split; [|rewrite Hse; set_solver].
  exists (qof s), (EvOffer 0 σ), (list_to_set (cl s) ∖ sentc σ, <[0 := tm (bump 0 s) 0]> (Mof s)).
  split_and!; [done| |done|done].
  unfold qof. eapply p_act_session; [apply Mof_tm; lia|apply (T_can s 0 _ ltac:(lia) Hl)|].
  destruct (lab_shape s 0 _ Hl) as [?|[(o & v & Ho)|[(o & v & Ho)|(o & Ho)]]]; [done| | |]; injection Ho as ->;
    simpl in Hae; injection Hae as ->; simpl; intros x Hx Hx'; apply elem_of_singleton in Hx as ->;
    apply Hd; by apply elem_of_list_to_set in Hx'.
Qed.

Definition prog_b (s : stt) : bool := tau_b s || offd_b s.

(** ** The last states *)

Definition is_end (s : stt) : bool := bool_decide (s = (11, 8, false)) || bool_decide (s = (9, 6, true)).

Lemma end_facts s : is_end s = true →
  soup (Mof s) = {[+ EUnit +]} ⊎ {[+ EUnit +]} ∧ cl s = [] ∧ vd_xl s = [].
Proof.
  unfold is_end. intros H. apply orb_true_iff in H as [H|H]; apply bool_decide_eq_true in H as ->;
    (split; [|done]); unfold Mof; simpl; rewrite soup_insert by (by rewrite lookup_singleton_ne);
    rewrite <-insert_empty, soup_insert by done; rewrite soup_empty; multiset_solver.
Qed.

Lemma end_pirred s : is_end s = true → pirred (erase (qof s)).
Proof.
  intros He π p' (q0 & ev & q0' & E0 & Hst & _ & _).
  destruct (end_facts s He) as (Hsoup & _ & _).
  destruct (istep_parts_nonempty _ _ _ Hst) as [t Ht].
  destruct (istep_parts_some _ _ _ _ Hst Ht) as [e Hee].
  destruct (istep_actor _ _ _ t e Hst Ht Hee) as (α & e' & Hs & _).
  assert (e = EUnit) as ->.
  { assert (e ∈ soup q0.2) as Hin by (apply elem_of_soup; eauto).
    unfold erase in E0. injection E0 as _ E0. rewrite E0 in Hin. simpl in Hin. rewrite Hsoup in Hin. multiset_solver. }
  by apply (val_no_tstep _ _ _ Hs).
Qed.

(** ** The check of every reachable state *)

Definition vd_ok (s : stt) : bool :=
  hok_b s && hready_b s && trans_ok s && (is_end s || prog_b s).

Lemma vd_all_ok : forallb vd_ok vd_reach = true.
Proof. vm_compute. reflexivity. Qed.

Lemma vd_ok_at s : s ∈ vd_reach → vd_ok s = true.
Proof. intros Hs. exact (forallb_at _ _ _ vd_all_ok Hs). Qed.

Lemma reach_ifcb s : s ∈ vd_reach → ifcb s = true.
Proof.
  intros Hs. pose proof (vd_ok_at s Hs) as H. unfold vd_ok in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  exact (hok_ifcb _ H).
Qed.

Lemma ifcb_d s : ifcb s = true → ech od ∉ (qof s).1.
Proof.
  unfold ifcb. intros H. apply andb_true_iff in H as [_ Hd]. apply negb_true_iff, bool_decide_eq_false in Hd.
  simpl. by rewrite elem_of_list_to_set.
Qed.

Lemma ifc_closed_empty Σ : ifc_closed Σ (mproj ∅) = ∅.
Proof. unfold ifc_closed. rewrite mproj_empty, dom_empty_L. set_solver. Qed.

(** ** P at every level *)

Lemma vd_P_all : ∀ s, s ∈ vd_reach → ∀ n W, wext vd_R W →
  Pm live (Some (Some tt)) n W (vd_Ξ s) TUnit (qof s).
Proof.
  intros s. induction s as [s IH] using (well_founded_ind (Wf_nat.well_founded_ltof _ meas)).
  intros Hs n W HW. pose proof (vd_ok_at s Hs) as Hok. unfold vd_ok in Hok.
  apply andb_true_iff in Hok as [Hok Hpr]. apply andb_true_iff in Hok as [Hok Htr].
  apply andb_true_iff in Hok as [Hhok Hrd].
  pose proof (hok_ifcb _ Hhok) as Hifc.
  apply Pm_iff. intros _. apply MPbody_intro. intros W1 HW1. assert (wext vd_R W1) as HR1 by (by eapply wext_trans).
  split_and!.
  - (* P-Stop *) intros Hirr. destruct (is_end s) eqn:He.
    + destruct (end_facts s He) as (Hsoup & Hcl & Hxl).
      exists EUnit, {[+ EUnit +]}. split_and!.
      * unfold erase, qof. simpl. by rewrite Hsoup, Hcl.
      * apply Vm_unit_iff. split; [|done]. rewrite (ifc_eq s Hifc). unfold ifc_of. by rewrite Hxl.
      * intros e He'. multiset_solver.
    + exfalso. simpl in Hpr. unfold prog_b in Hpr. apply orb_true_iff in Hpr as [Hpr|Hpr].
      * destruct (tau_sound s Hpr) as (ev & q' & Hst). exact (Hirr _ _ (itstep_erase _ _ _ Hst)).
      * destruct (offd_sound s Hpr) as (_ & σ & p' & Hp & _). exact (Hirr _ _ Hp).
  - (* P-Ready *) intros Hnirr. split.
    + intros Hstab. destruct (is_end s) eqn:He; [exfalso; exact (Hnirr (end_pirred s He))|].
      simpl in Hpr. unfold prog_b in Hpr. apply orb_true_iff in Hpr as [Hpr|Hpr].
      * exfalso. destruct (tau_sound s Hpr) as (ev & q' & Hst). exact (Hstab _ (itstep_erase _ _ _ Hst)).
      * right. destruct (offd_sound s Hpr) as (Hd & σ & p' & Hp & Hσ).
        assert (Hoff : offered_p (mproj (hifc (qof s).1 (vd_Ξ s))) (erase (qof s)) od).
        { split; [by rewrite dom_mproj, (ifc_eq s Hifc)|]. eauto. }
        split; [by exists od|].
        intros o S x Ho Hno. exfalso. apply Hno.
        assert (o = od) as ->; [|done].
        rewrite (ifc_eq s Hifc) in Ho. unfold ifc_of in Ho. destruct (alookup od (vd_xl s)).
        -- unfold mproj in Ho. rewrite map_fmap_singleton in Ho. by apply lookup_singleton_Some in Ho as [-> _].
        -- by rewrite mproj_empty, lookup_empty in Ho.
    + simpl. by apply hready_sound.
  - (* P-Held *) exact (hok_sound s Hhok).
  - split_and!.
    + (* Q-Tau *) intros ev q' Hst Hτ _. destruct (step_next s ev q' Htr Hst Hτ) as (s' & -> & Hs' & Hm & Hn).
      exists W1, (vd_Ξ s'). split_and!; [apply wext_refl|apply htau_some; exact Hn|].
      split; [intros _; exact (IH s' Hm Hs' n W1 HR1)|intros _ j _; exact (IH s' Hm Hs' j W1 HR1)].
    + (* Q-Send: no offered send *) intros i o w q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & Hd & _)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
      pose proof (trans_at s i Htr Hi) as H. rewrite Hl in H. apply andb_true_iff in H as [H _].
      apply bool_decide_eq_true in H. apply (Hd (ech o)); [simpl; set_solver|by apply elem_of_list_to_set].
    + (* Q-Recv: the receive on d *) intros i o w q' Hst.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & Hd & ->)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & Hα).
      assert (∃ v0, lab s i = Some (LSess (SRecv o v0))) as [v0 Hl'].
      { destruct Hα as [<-|(o1 & v1 & v0 & -> & Hv)]; [by eexists|]. injection Hv as <- _. by eexists. }
      pose proof (trans_at s i Htr Hi) as H. rewrite Hl' in H.
      destruct (bool_decide (ech o ∈ cl s)) eqn:Ho.
      { exfalso. apply bool_decide_eq_true in Ho. apply (Hd (ech o)); [simpl; set_solver|by apply elem_of_list_to_set]. }
      destruct s as [[pA pB] b]. unfold okr in H.
      apply andb_true_iff in H as [H Hr2]. apply andb_true_iff in H as [H Hr1].
      apply andb_true_iff in H as [H HpB]. apply andb_true_iff in H as [H HpA].
      apply andb_true_iff in H as [Hi0 Hod].
      apply Nat.eqb_eq in Hi0, HpA. apply Nat.leb_le in HpB. apply bool_decide_eq_true in Hod. subst i o pA.
      simpl in Hs'. destruct (tA1_step b _ _ Hs') as (w' & Hw' & ->). injection Hw' as <-.
      destruct (recv_off 0 od (vd_xl (1, pB, b))) as [L'|] eqn:ER.
      2: { unfold okr1 in Hr1. rewrite ER in Hr1. by rewrite andb_false_r in Hr1. }
      destruct (recv_off_spec _ _ _ _ ER) as (x & a & m & Hen & Hlow & Hdet).
      assert (Hgo : ∀ b', okr1 (1, pB, b) b' = true → ∀ j W', wext vd_R W' →
        Pm live (Some (Some tt)) j W' (Ξl L') TUnit (qof (2, pB, b'))).
      { intros b' Hb j' W' HW'. unfold okr1 in Hb. rewrite ER in Hb.
        apply andb_true_iff in Hb as [Hb Heq]. apply andb_true_iff in Hb as [Hb Hcl]. apply andb_true_iff in Hb as [Hr Hm].
        apply bool_decide_eq_true in Hr. apply Nat.ltb_lt in Hm. rewrite <-(Ξl_eq _ _ Heq). exact (IH _ Hm Hr j' W' HW'). }
      assert (Hq : ∀ b' Σ, okr1 (1, pB, b) b' = true →
        ((list_to_set (cl (1, pB, b)) ∖ sentc (SRecv od (Inj b' EUnit))) ∪ ifc_closed Σ (mproj ∅),
         <[0 := Krecv (Inj b' EUnit)]> (Mof (1, pB, b))) = qof (2, pB, b')).
      { intros b' Σ Hb. unfold okr1 in Hb.
        apply andb_true_iff in Hb as [Hb _]. apply andb_true_iff in Hb as [_ Hcl]. apply bool_decide_eq_true in Hcl.
        unfold qof. f_equal.
        - rewrite ifc_closed_empty, <-Hcl. simpl. set_solver.
        - unfold Mof. simpl. rewrite insert_insert_eq. f_equal. f_equal.
          destruct pB as [|[|[|pB]]]; [done|done|done|lia]. }
      assert (hifc (qof (1, pB, b)).1 (vd_Ξ (1, pB, b)) !! od = Some ((pty KRcv, x), (a, m))) as Hifd.
      { unfold vd_Ξ. rewrite hifc_Ξl. rewrite decide_False by exact (ifcb_d _ Hifc).
        apply Ξl_Some in Hen as (c & Hc & _ & Hc' & _). rewrite Hc. simpl. f_equal. symmetry. exact Hc'. }
      exists (pty KRcv), x, (a, m), 0, U0, SEnd. split_and!; [exact Hifd|done|exact Hlow|].
      intros j Ψin Ξ' K Hj _ [-> _] _ Hc HV.
      assert (payload_at 0 U0 x = U0) as Hpl by done. rewrite Hpl in HV.
      destruct Hc as (_ & _ & _ & Hrv).
      apply Vm_sum_iff in HV as [(v' & -> & Hv)|(v' & -> & Hv)]; apply Vm_unit_iff in Hv as [-> ->];
        rewrite (Hdet _ Ξ' (ifc_closed_empty _) Hrv); cbn [fst snd].
      * rewrite (Hq false _ Hr1). exact (Hgo false Hr1 j W1 HR1).
      * rewrite (Hq true _ Hr2). exact (Hgo true Hr2 j W1 HR1).
    + (* Q-Close: the close of d *) intros i o q' Hst.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & Hd & ->)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
      destruct (T_step_exact s i _ e' _ Hi Hs' Hl ltac:(done)) as [_ ->].
      pose proof (trans_at s i Htr Hi) as H. rewrite Hl in H.
      destruct (bool_decide (ech o ∈ cl s)) eqn:Ho.
      { exfalso. apply bool_decide_eq_true in Ho. apply (Hd (ech o)); [simpl; set_solver|by apply elem_of_list_to_set]. }
      unfold okco in H. apply andb_true_iff in H as [H Hc]. apply andb_true_iff in H as [H Hk].
      apply andb_true_iff in H as [H Hn]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [Hod Hr].
      apply bool_decide_eq_true in Hod, Hr, Hcl, Hn, Hk. apply Nat.ltb_lt in Hm. subst o.
      destruct (close_off i od (vd_xl s)) as [L'|] eqn:EC; [|done].
      destruct (alookup od (vd_xl s)) as [c|] eqn:Ec; [|done]. simpl in Hk. injection Hk as Hk.
      assert ((list_to_set (cl s) ∖ sentc (SClose od) : gset chan) = (qof (bump i s)).1) as Ecl.
      { simpl. rewrite Hcl. set_solver. }
      exists (pty KEnd), c.2.1.2, c.2.2, (vd_Ξ (bump i s)). split_and!.
      * rewrite (ifc_eq s Hifc). unfold ifc_of. rewrite Ec, lookup_singleton_eq. unfold decE. simpl. by rewrite Hk.
      * done.
      * cbn [fst]. rewrite Ecl, (ifc_eq _ (reach_ifcb _ Hr)). unfold ifc_of. rewrite Hn.
        rewrite (ifc_eq s Hifc). unfold ifc_of. rewrite Ec. unfold mproj.
        by rewrite fmap_empty, map_fmap_singleton, delete_singleton.
      * unfold cnt, vd_Ξ. rewrite (Ξl_eq _ _ Hc). exact (hnext_close_off _ _ _ _ _ EC).
      * assert ((list_to_set (cl s) ∖ sentc (SClose od), <[i := tm (bump i s) i]> (Mof s)) = qof (bump i s)) as ->.
        { unfold qof. rewrite Mof_bump by done. f_equal. exact Ecl. }
        split; [intros _; exact (IH _ Hm Hr n W1 HR1)|intros _ j _; exact (IH _ Hm Hr j W1 HR1)].
    + (* Q-Select *) intros i o b q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & _ & _)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
      destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
    + (* Q-Branch *) intros i o b q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & _ & _)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
      destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
    + (* Q-Link *) intros i os q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & _ & _)]]]; try discriminate.
      injection Heq as <- <-.
      destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o1 & v1 & v0 & _ & ?)]); [|done].
      destruct (lab_shape s i _ Hl) as [?|[(o' & v' & ?)|[(o' & v' & ?)|(o' & ?)]]]; done.
    + (* Q-Discard: no thread discards *) intros i o q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & ? & _)|[(? & ? & ? & ? & ? & ? & ? & ? & ? & _)
        |[(? & ? & ? & ? & ? & ? & ? & _)|(i' & σ & e' & Hi & Heq & Hs' & _ & _)]]]; discriminate.
Qed.

(** ** The theorem *)

Definition vd_q0 : config := qof (0, 0, false).
Definition vd_Ξ0 : held := vd_Ξ (0, 0, false).

Theorem vd_P : ∀ n, Pm live (Some (Some tt)) n vd_R vd_Ξ0 TUnit vd_q0.
Proof. intros n. apply (vd_P_all (0, 0, false)); [by left|apply wext_refl]. Qed.

(** ** The program reaches [vd_q0]

    A creates c (named "c" here), takes the β step of the pair and
    spawns B as thread 1. *)

Lemma vd_prefix : itsteps (∅, {[0 := vd_A]}) vd_q0.
Proof.
  set (body := LetU (ESpawn (Lam (LetU (Var 0) (Bsrc (Var 1))))) (Arest (Var 3))).
  set (vB := Lam (LetU (Var 0) Bt)).
  eapply rtc_l.
  { exists (EvSolo 0 (LNew cc) PickNone). split; [|done].
    apply (p_act_new _ _ 0 vd_A cc (fill_frame (FLetP body) (Pair (Chan oc) (Chan oc')))); [by rewrite lookup_singleton_eq| |set_solver|].
    - apply (tstep_fill (FLetP body)); [done|]. apply tstep_head, t_act_new.
    - rewrite <-insert_empty, soup_insert, soup_empty by done.
      intros (e & He & Hx)%elem_of_echans. apply gmultiset_elem_of_disj_union in He as [He|He]; [multiset_solver|].
      apply gmultiset_elem_of_singleton in He as ->. unfold fchans in Hx. simpl in Hx. set_solver. }
  eapply rtc_l.
  { exists (EvSolo 0 LBeta PickNone). split; [|done].
    apply (p_act_beta _ _ 0 LBeta (fill_frame (FLetP body) (Pair (Chan oc) (Chan oc')))
      (LetU (ESpawn vB) (Arest (Chan oc)))); [by rewrite lookup_insert_eq| |by left].
    apply tstep_head. by apply t_act_let_pair. }
  eapply rtc_l.
  { exists (EvSolo 0 (LSpawn vB) (PickChild 1)). split; [|done].
    apply (p_act_spawn _ _ 0 1 (LetU (ESpawn vB) (Arest (Chan oc))) vB (LetU EUnit (Arest (Chan oc))));
      [by rewrite lookup_insert_eq| |by rewrite !lookup_insert_ne, lookup_singleton_ne].
    apply (tstep_fill (FLetU _)); [done|]. apply tstep_head. by apply t_act_spawn. }
  unfold vd_q0, qof, Mof. simpl. by f_equal.
Qed.
