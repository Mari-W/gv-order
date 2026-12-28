(** * Closed FlagPair is lock free in P_Ξ and outside E

      fp_closed_P         : ∀ n, Pm live (Some (Some tt)) n fp_R fp_Ξ0 ∗ fp_q0,
                            with hifc fp_q0.1 fp_Ξ0 = ∅
      fp_closed_lock_free : lock_free (erase fp_q0)

    Three threads over four restricted channels f1, f2, a, b.

      A = let ⟨z, g⟩ = recv f1‾ in close g; fp_case a b z
      B = let ⟨z, g⟩ = recv f2‾ in close g; fp_case ā b̄ z
      S = close (send (inl ∗, f1)); close (send (inl ∗, f2))

    S sends the same flag inl ∗ to A and to B, so both close a before b.

    The program is outside E at the payload type ∗ ⊕ ∗. A thread in E
    receives its flag from the environment, so A and B must each be in E
    for both flags, and [fp_unrealizable] (examples/FlagPair.v) shows
    that no ranked world holds A and B in E for both flags at once.
    P-Term and P-Connect build every judgment from E, so neither reaches
    this process at that payload type. A payload ∗ ⊕ (C ∧ ∗) whose second
    side no world of the process satisfies admits only the flag inl, and
    [fp_df_typed] types the variant of the program whose arms read their
    binder that way (2026-12-19, open-split).

    The program is inside P_Ξ. P reads the closed configuration, where
    only the flag inl ∗ is ever sent. Its 29 reachable states each carry
    one map of held ends ([fp_xl]), with credits lowered by every channel
    action of the holder and tickets 2 or 3 at N = 6. Every channel is
    restricted, so every entry carries the constant protocol [sres]
    ([hk_shape]), and no synchronisation releases a channel. [hready] asks four
    kinds of constraint: S's f1 below the dual of f2, A's f1‾ below x‾ and
    y‾, x below y‾ (A on a with b held), and the same shape for B with
    x‾ below y. The ranked world [fp_R] holds all of them.

    The proof is by reflection. A boolean checker [fp_ok] reads one
    state: P-Held, [hready], the empty interface, and every step with its
    successor state, its update of Ξ and a smaller measure. Soundness
    lemmas turn a true check into the clauses of P. The 29 checks run by
    [vm_compute] ([fp_all_ok]). An induction on the measure, which every
    step lowers, gives P at every level ([fp_P_all]). *)

From stdpp Require Import relations.
From GV Require Export examples.FlagPair lockfree.PAdequacy.
#[local] Set Default Proof Using "All".

(** ** The program *)

Definition cf1 : chan := "f1".
Definition cf2 : chan := "f2".
Definition cha : chan := "a".
Definition chb : chan := "b".
Definition ef1 : cend := EPos cf1.
Definition ef2 : cend := EPos cf2.
Definition ea : cend := EPos cha.
Definition eb : cend := EPos chb.

(** The flag. *)
Definition fl : expr := Inj false EUnit.

(** A waiting thread on the flag end f and the ends a, b, by position. *)
Definition wbody (a b : cend) : expr := LetU (EClose (Var 0)) (fp_case a b (Var 1)).

Definition tW (f a b : cend) (p : nat) : expr :=
  match p with
  | 0 => LetP (ERecv (Chan f)) (wbody a b)
  | 1 => LetP (Pair fl (Chan f)) (wbody a b)
  | 2 => LetU (EClose (Chan f)) (fp_case a b fl)
  | 3 => LetU EUnit (fp_case a b fl)
  | 4 => fp_case a b fl
  | 5 => cl2 a b
  | 6 => LetU EUnit (EClose (Chan b))
  | 7 => EClose (Chan b)
  | _ => EUnit
  end.

Definition lW (f a b : cend) (p : nat) : option tlabel :=
  match p with
  | 0 => Some (LSess (SRecv f fl))
  | 1 => Some LBeta
  | 2 => Some (LSess (SClose f))
  | 3 | 4 => Some LBeta
  | 5 => Some (LSess (SClose a))
  | 6 => Some LBeta
  | 7 => Some (LSess (SClose b))
  | _ => None
  end.

(** The sender. *)
Definition sS3 : expr := EClose (ESend (Pair fl (Chan ef2))).

Definition tS (p : nat) : expr :=
  match p with
  | 0 => LetU (EClose (ESend (Pair fl (Chan ef1)))) sS3
  | 1 => LetU (EClose (Chan ef1)) sS3
  | 2 => LetU EUnit sS3
  | 3 => sS3
  | 4 => EClose (Chan ef2)
  | _ => EUnit
  end.

Definition lS (p : nat) : option tlabel :=
  match p with
  | 0 => Some (LSess (SSend ef1 fl))
  | 1 => Some (LSess (SClose ef1))
  | 2 => Some LBeta
  | 3 => Some (LSess (SSend ef2 fl))
  | 4 => Some (LSess (SClose ef2))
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
  first
  [ eexists; split; [reflexivity|]; left; split; reflexivity
  | match goal with |- context [LSess (SRecv _ ?v)] =>
      destruct (decide (v = fl)) as [->|?];
      [eexists; split; [reflexivity|]; left; split; reflexivity
      |eexists; split; [reflexivity|]; right; eauto 10] end ].

Lemma tW_step f a b p α e' : tstep (tW f a b p) α e' →
  ∃ α0, lW f a b p = Some α0 ∧ ((α = α0 ∧ e' = tW f a b (S p)) ∨
    (∃ o v, α0 = LSess (SRecv o fl) ∧ α = LSess (SRecv o v) ∧ v ≠ fl)).
Proof.
  intros H. destruct p as [|[|[|[|[|[|[|[|p]]]]]]]]; simpl in H; tinv H; try tfin.
  all: exfalso; apply (val_no_tstep _ _ _ H); done.
Qed.

Lemma tS_step p α e' : tstep (tS p) α e' →
  ∃ α0, lS p = Some α0 ∧ ((α = α0 ∧ e' = tS (S p)) ∨
    (∃ o v, α0 = LSess (SRecv o fl) ∧ α = LSess (SRecv o v) ∧ v ≠ fl)).
Proof.
  intros H. destruct p as [|[|[|[|[|p]]]]]; simpl in H; tinv H; try tfin.
  all: exfalso; apply (val_no_tstep _ _ _ H); done.
Qed.

Lemma close_can o : tstep (EClose (Chan o)) (LSess (SClose o)) EUnit.
Proof. apply tstep_head, t_act_close. Qed.

Lemma tW_can f a b p α0 : lW f a b p = Some α0 → tstep (tW f a b p) α0 (tW f a b (S p)).
Proof.
  destruct p as [|[|[|[|[|[|[|[|p]]]]]]]]; simpl; intros [= <-]; try done.
  - apply (tstep_fill (FLetP (wbody a b))); [done|]. apply tstep_head, t_act_recv. done.
  - apply tstep_head. by apply t_act_let_pair.
  - apply (tstep_fill (FLetU _)); [done|]. apply close_can.
  - apply tstep_head, t_act_let_unit.
  - apply tstep_head. by apply t_act_case_inl.
  - apply fp_cl2_close.
  - apply tstep_head, t_act_let_unit.
  - apply close_can.
Qed.

Lemma tS_can p α0 : lS p = Some α0 → tstep (tS p) α0 (tS (S p)).
Proof.
  destruct p as [|[|[|[|[|p]]]]]; simpl; intros [= <-]; try done.
  - apply (tstep_fill (FLetU _)); [done|]. apply (tstep_fill (FOp PClose)); [done|].
    apply tstep_head. by apply t_act_send.
  - apply (tstep_fill (FLetU _)); [done|]. apply close_can.
  - apply tstep_head, t_act_let_unit.
  - apply (tstep_fill (FOp PClose)); [done|]. apply tstep_head. by apply t_act_send.
  - apply close_can.
Qed.

(** ** States: the positions of A, B and S *)

Definition stt : Type := (nat * nat * nat)%type.

Definition fa' : cend := edual ef1.
Definition fb' : cend := edual ef2.

Definition tm (s : stt) (i : nat) : expr :=
  let '(pA, pB, pS) := s in
  match i with 0 => tW fa' ea eb pA | 1 => tW fb' (edual ea) (edual eb) pB | 2 => tS pS | _ => EUnit end.

Definition lab (s : stt) (i : nat) : option tlabel :=
  let '(pA, pB, pS) := s in
  match i with 0 => lW fa' ea eb pA | 1 => lW fb' (edual ea) (edual eb) pB | 2 => lS pS | _ => None end.

Definition bump (i : nat) (s : stt) : stt :=
  let '(pA, pB, pS) := s in
  match i with 0 => (S pA, pB, pS) | 1 => (pA, S pB, pS) | _ => (pA, pB, S pS) end.

Definition Mof (s : stt) : gmap nat expr := <[0 := tm s 0]> (<[1 := tm s 1]> {[2 := tm s 2]}).

Definition cl (s : stt) : list chan :=
  let '(pA, pB, pS) := s in
  (if pS <=? 1 then cf1 :: [] else []) ++ (if pS <=? 4 then cf2 :: [] else []) ++
  (if pA <=? 5 then cha :: [] else []) ++ (if pA <=? 7 then chb :: [] else []).

Definition qof (s : stt) : config := (list_to_set (cl s), Mof s).

Definition meas (s : stt) : nat := let '(pA, pB, pS) := s in (9 - pA) + (9 - pB) + (6 - pS).

Lemma T_step s i α e' : i ≤ 2 → tstep (tm s i) α e' →
  ∃ α0, lab s i = Some α0 ∧ ((α = α0 ∧ e' = tm (bump i s) i) ∨
    (∃ o v, α0 = LSess (SRecv o fl) ∧ α = LSess (SRecv o v) ∧ v ≠ fl)).
Proof.
  destruct s as [[pA pB] pS]. intros Hi H. destruct i as [|[|[|i]]]; [| | |lia]; simpl in *.
  - exact (tW_step _ _ _ _ _ _ H).
  - exact (tW_step _ _ _ _ _ _ H).
  - exact (tS_step _ _ _ H).
Qed.

Lemma T_can s i α0 : i ≤ 2 → lab s i = Some α0 → tstep (tm s i) α0 (tm (bump i s) i).
Proof.
  destruct s as [[pA pB] pS]. intros Hi H. destruct i as [|[|[|i]]]; [| | |lia]; simpl in *.
  - by apply tW_can.
  - by apply tW_can.
  - by apply tS_can.
Qed.

Lemma lab_shape s i α0 : lab s i = Some α0 →
  α0 = LBeta ∨ (∃ o, α0 = LSess (SSend o fl)) ∨ (∃ o, α0 = LSess (SRecv o fl)) ∨ (∃ o, α0 = LSess (SClose o)).
Proof.
  destruct s as [[pA pB] pS]. destruct i as [|[|[|i]]]; simpl; [| | |done].
  - destruct pA as [|[|[|[|[|[|[|[|pA]]]]]]]]; simpl; intros H; inversion H; subst; eauto 10.
  - destruct pB as [|[|[|[|[|[|[|[|pB]]]]]]]]; simpl; intros H; inversion H; subst; eauto 10.
  - destruct pS as [|[|[|[|[|pS]]]]]; simpl; intros H; inversion H; subst; eauto 10.
Qed.

Lemma lab_some s i α0 : lab s i = Some α0 → i ≤ 2.
Proof. destruct s as [[pA pB] pS]. destruct i as [|[|[|i]]]; simpl; first [lia|done]. Qed.

Lemma tm_bump_ne s i j : i ≤ 2 → i ≠ j → tm (bump i s) j = tm s j.
Proof. destruct s as [[pA pB] pS]. intros Hi H. destruct i as [|[|[|i]]], j as [|[|[|j]]]; simpl; done || lia. Qed.

Lemma Mof_lookup s i e : Mof s !! i = Some e → i ≤ 2 ∧ e = tm s i.
Proof.
  unfold Mof. intros H. destruct (decide (i = 0)) as [->|H0]; [rewrite lookup_insert_eq in H; injection H as <-; split; [lia|done]|].
  rewrite lookup_insert_ne in H by done.
  destruct (decide (i = 1)) as [->|H1]; [rewrite lookup_insert_eq in H; injection H as <-; split; [lia|done]|].
  rewrite lookup_insert_ne in H by done. apply lookup_singleton_Some in H as [<- <-]. split; [lia|done].
Qed.

Lemma Mof_tm s i : i ≤ 2 → Mof s !! i = Some (tm s i).
Proof.
  intros Hi. unfold Mof. destruct i as [|[|[|i]]]; [| | |lia].
  - by rewrite lookup_insert_eq.
  - by rewrite lookup_insert_ne, lookup_insert_eq.
  - by rewrite !lookup_insert_ne, lookup_singleton_eq.
Qed.

Lemma Mof_bump s i : i ≤ 2 → <[i := tm (bump i s) i]> (Mof s) = Mof (bump i s).
Proof.
  intros Hi. unfold Mof. destruct s as [[pA pB] pS].
  destruct i as [|[|[|i]]]; [| | |lia]; simpl.
  - by rewrite insert_insert_eq.
  - rewrite insert_insert_ne by done. by rewrite insert_insert_eq.
  - rewrite (insert_insert_ne _ 2 0) by done. rewrite (insert_insert_ne _ 2 1) by done.
    by rewrite insert_singleton_eq.
Qed.

(** ** The steps of a state *)

Lemma bump_comm i j s : i ≤ 2 → j ≤ 2 → i ≠ j → bump i (bump j s) = bump j (bump i s).
Proof. destruct s as [[pA pB] pS]. intros. destruct i as [|[|[|i]]], j as [|[|[|j]]]; simpl; done || lia. Qed.

Lemma T_step_exact s i α e' α0 : i ≤ 2 → tstep (tm s i) α e' → lab s i = Some α0 →
  (∀ o v, α = LSess (SRecv o v) → v = fl) → α = α0 ∧ e' = tm (bump i s) i.
Proof.
  intros Hi H Hl Hv. destruct (T_step s i α e' Hi H) as (α1 & Hl1 & [[-> ->]|(o & v & -> & -> & Hne)]).
  - rewrite Hl in Hl1. by injection Hl1 as ->.
  - exfalso. by apply Hne, (Hv o v).
Qed.

Lemma step_lab s i α e' : i ≤ 2 → tstep (tm s i) α e' →
  ∃ α0, lab s i = Some α0 ∧ (α = α0 ∨ ∃ o v, α0 = LSess (SRecv o fl) ∧ α = LSess (SRecv o v)).
Proof.
  intros Hi H. destruct (T_step s i α e' Hi H) as (α0 & Hl & [[-> _]|(o & v & -> & -> & _)]); eauto 10.
Qed.

Lemma q_step s ev q' : istep (qof s) ev q' →
  (∃ i, i ≤ 2 ∧ ev = EvSolo i LBeta PickNone ∧ lab s i = Some LBeta ∧ q' = (list_to_set (cl s), Mof (bump i s)))
  ∨ (∃ i j o, i ≤ 2 ∧ j ≤ 2 ∧ i ≠ j ∧ ev = EvSync i j (SSend o fl) ∧ lab s i = Some (LSess (SSend o fl)) ∧
       lab s j = Some (LSess (SRecv (edual o) fl)) ∧ q' = (list_to_set (cl s), Mof (bump j (bump i s))))
  ∨ (∃ i j o, i ≤ 2 ∧ j ≤ 2 ∧ i ≠ j ∧ ev = EvSync i j (SClose o) ∧ lab s i = Some (LSess (SClose o)) ∧
       lab s j = Some (LSess (SClose (edual o))) ∧
       q' = (list_to_set (cl s) ∖ {[ech o]}, Mof (bump j (bump i s))))
  ∨ (∃ i σ σ0, i ≤ 2 ∧ ev = EvOffer i σ ∧ lab s i = Some (LSess σ0) ∧ subjs σ = subjs σ0 ∧
       subjs σ ## (list_to_set (cl s) : gset chan)).
Proof.
  unfold qof. intros Hst.
  inversion Hst as [C0 M0 i α e e' Hi Hs' Hα|C0 M0 i e c e' Hi Hs' HC Hcf
    |C0 M0 i j e v e' Hi Hs' Hj
    |C0 M0 i j o v e e' f f' Hij Hi Hj He Hf|C0 M0 i j o e e' f f' Hij Hi Hj He Hf
    |C0 M0 i j o b e e' f f' Hij Hi Hj He Hf|C0 M0 i e o1 o2 e' Hi Hs' HC
    |C0 M0 i e σ e' Hi Hs' HC|C0 M0 i e odx e' Hi Hs']; subst.
  - apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i α e' Hi Hs') as (α0 & Hl & [->|(o & v & -> & ->)]); [|by destruct Hα].
    destruct (lab_shape s i α0 Hl) as [->|[(o & ->)|[(o & ->)|(o & ->)]]];
      [|by destruct Hα as [?|?]|by destruct Hα as [?|?]|by destruct Hα as [?|?]].
    left. exists i. split_and!; [done|done|done|].
    destruct (T_step_exact s i LBeta e' LBeta Hi Hs' Hl ltac:(done)) as [_ ->]. by rewrite Mof_bump.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o & v & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o & ?)|[(o & ?)|(o & ?)]]]; done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o & v' & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o & ?)|[(o & ?)|(o & ?)]]]; done.
  - apply Mof_lookup in Hi as [Hi ->]. apply Mof_lookup in Hj as [Hj ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & Ho')|[(o' & ?)|(o' & ?)]]]; try done.
    injection Ho' as <- ->.
    destruct (step_lab s j _ f' Hj Hf) as (α1 & Hl1 & [<-|(o1 & v1 & -> & Hv1)]).
    + destruct (T_step_exact s j _ f' _ Hj Hf Hl1 ltac:(intros ? ? [= _ ->]; done)) as [_ ->].
      destruct (T_step_exact s i _ e' _ Hi He Hl ltac:(done)) as [_ ->].
      right; left. exists i, j, o. split_and!; try done.
      f_equal. rewrite Mof_bump by done. rewrite <-(tm_bump_ne (bump j s) i j) by done.
      rewrite (bump_comm i j) by done. by rewrite Mof_bump.
    + injection Hv1 as <- <-.
      destruct (T_step_exact s j _ f' _ Hj Hf Hl1 ltac:(intros ? ? [= _ ->]; done)) as [_ ->].
      destruct (T_step_exact s i _ e' _ Hi He Hl ltac:(done)) as [_ ->].
      right; left. exists i, j, o. split_and!; try done.
      f_equal. rewrite Mof_bump by done. rewrite <-(tm_bump_ne (bump j s) i j) by done.
      rewrite (bump_comm i j) by done. by rewrite Mof_bump.
  - apply Mof_lookup in Hi as [Hi ->]. apply Mof_lookup in Hj as [Hj ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & _ & ?)]); [|done].
    destruct (step_lab s j _ f' Hj Hf) as (α1 & Hl1 & [<-|(o1 & v1 & _ & ?)]); [|done].
    destruct (T_step_exact s j _ f' _ Hj Hf Hl1 ltac:(done)) as [_ ->].
    destruct (T_step_exact s i _ e' _ Hi He Hl ltac:(done)) as [_ ->].
    right; right; left. exists i, j, o. split_and!; try done.
    f_equal. rewrite Mof_bump by done. rewrite <-(tm_bump_ne (bump j s) i j) by done.
      rewrite (bump_comm i j) by done. by rewrite Mof_bump.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi He) as (α0 & Hl & [<-|(o' & v' & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & ?)|[(o' & ?)|(o' & ?)]]]; done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o' & v' & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & ?)|[(o' & ?)|(o' & ?)]]]; done.
  - apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o' & v' & -> & Hσ)]).
    + right; right; right. exists i, σ, σ. done.
    + injection Hσ as ->. right; right; right. exists i, (SRecv o' v'), (SRecv o' fl). done.
  - exfalso. apply Mof_lookup in Hi as [Hi ->].
    destruct (step_lab s i _ e' Hi Hs') as (α0 & Hl & [<-|(o' & v' & _ & ?)]); [|done].
    destruct (lab_shape s i _ Hl) as [?|[(o' & ?)|[(o' & ?)|(o' & ?)]]]; done.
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
Definition fpred (a : fuel) : fuel := match a with Some (S c) => Some c | _ => a end.

Definition hupd (i : nat) (X : list cend) (p : cend * centry) : centry :=
  if (p.2.1 =? i) && negb (bool_decide (p.1 ∈ X)) then (p.2.1, (p.2.2.1, (fpred p.2.2.2.1, p.2.2.2.2))) else p.2.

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

(** ** The held ends of a state *)

Definition pp1 : point := MkPt (NConst 0) true 0.
Definition pp2 : point := MkPt (NConst 1) true 0.
Definition px : point := MkPt (NConst 2) true 0.
Definition py : point := MkPt (NConst 3) true 0.

(** The credits of a and b: one unit less at each action of the holder
    on another end. *)
Definition cra (p : nat) : nat := match p with 0 => 2 | 1 | 2 => 1 | _ => 0 end.
Definition crb (p : nat) : nat := match p with 0 => 3 | 1 | 2 => 2 | 3 | 4 | 5 => 1 | _ => 0 end.

Definition fp_xl (s : stt) : list (cend * centry) :=
  let '(pA, pB, pS) := s in
  (if pS =? 0 then (ef1, (2, ((KEnd, pp1), (Some 1, (Some 1, Some 6))))) :: []
   else if pS =? 1 then (ef1, (2, ((KEnd, pt_shift 1 pp1), (Some 1, (Some 1, Some 6))))) :: [] else []) ++
  (if pS =? 0 then (fa', (0, ((KEnd, pt_dual pp1), (Some 1, (Some 1, Some 6))))) :: []
   else if pS =? 1 then (fa', (0, ((KEnd, pt_shift 1 (pt_dual pp1)), (Some 1, (Some 1, Some 6))))) :: [] else []) ++
  (if pS <=? 3 then (ef2, (2, ((KEnd, pp2), (Some (2 - pS), (Some 2, Some 6))))) :: []
   else if pS =? 4 then (ef2, (2, ((KEnd, pt_shift 1 pp2), (Some 2, (Some 2, Some 6))))) :: [] else []) ++
  (if pS <=? 3 then (fb', (1, ((KEnd, pt_dual pp2), (Some 1, (Some 1, Some 6))))) :: []
   else if pS =? 4 then (fb', (1, ((KEnd, pt_shift 1 (pt_dual pp2)), (Some 1, (Some 1, Some 6))))) :: [] else []) ++
  (if pA <=? 5 then (ea, (0, ((KEnd, px), (Some (cra pA), (Some 2, Some 6))))) :: [] else []) ++
  (if pB <=? 5 then (edual ea, (1, ((KEnd, pt_dual px), (Some (cra pB), (Some 2, Some 6))))) :: [] else []) ++
  (if pA <=? 7 then (eb, (0, ((KEnd, py), (Some (crb pA), (Some 3, Some 6))))) :: [] else []) ++
  (if pB <=? 7 then (edual eb, (1, ((KEnd, pt_dual py), (Some (crb pB), (Some 3, Some 6))))) :: [] else []).

Definition fp_Ξ (s : stt) : held := Ξl (fp_xl s).

(** ** The update along a synchronization *)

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

Lemma fends_fl : fends fl = ∅.
Proof. done. Qed.

Lemma Ξl_alookup L o c : alookup o L = Some c → Ξl L !! o = Some (decE c).
Proof. intros H. by rewrite Ξl_lookup, H. Qed.

Lemma hnext_send C i j o L L' : send_target i j o L = Some L' →
  hnext C (EvSync i j (SSend o fl)) (Ξl L) (Ξl L').
Proof.
  unfold send_target. destruct (alookup o L) as [[i1 [[k x] [a m]]]|] eqn:E1; try done.
  destruct (alookup (edual o) L) as [[j1 [[k' x'] [a' m']]]|] eqn:E2; try done.
  destruct ((i1 =? i) && (j1 =? j) && credok i (o :: []) L && credok j (edual o :: []) (hdl i (o :: []) L))
    eqn:Hb; [|done].
  intros [= <-]. apply andb_true_iff in Hb as [Hb Hc2]. apply andb_true_iff in Hb as [Hb Hc1].
  apply andb_true_iff in Hb as [Hi Hj]. apply Nat.eqb_eq in Hi as ->. apply Nat.eqb_eq in Hj as ->.
  apply hnext_of. cbn [hstep].
  exists (fends fl), (pty k), x, a, m, (pty k'), x', a', m',
    (Ξl (hdl i (o :: []) L)), (Ξl (hdl j (edual o :: []) (hdl i (o :: []) L))),
    (Ξl (hdl j (edual o :: []) (hdl i (o :: []) L))).
  split_and!.
  - exact (Ξl_alookup _ _ _ E1).
  - exact (Ξl_alookup _ _ _ E2).
  - rewrite fends_fl. set_solver.
  - apply hlow_hdl; [|done]. intros o0. rewrite fends_fl. set_solver.
  - apply hlow_hdl; [|done]. intros o0. set_solver.
  - rewrite fends_fl. apply hmove_id.
  - exists ∅. split; [apply hacqs_empty|]. rewrite (right_id_L ∅ (∪)).
    assert (Hc : ∀ k0 c0 L0, Ξl ((k0, c0) :: L0) = <[k0 := decE c0]> (Ξl L0)) by done.
    by rewrite !Hc.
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

(** ** The reachable states and the check of their steps *)

Definition fp_reach : list stt :=
  (0, 0, 0) :: (1, 0, 1) :: (2, 0, 1) :: (3, 0, 2) :: (3, 0, 3) :: (3, 1, 4) :: (3, 2, 4) :: (3, 3, 5)
  :: (3, 4, 5) :: (3, 5, 5) :: (4, 0, 2) :: (4, 0, 3) :: (4, 1, 4) :: (4, 2, 4) :: (4, 3, 5) :: (4, 4, 5)
  :: (4, 5, 5) :: (5, 0, 2) :: (5, 0, 3) :: (5, 1, 4) :: (5, 2, 4) :: (5, 3, 5) :: (5, 4, 5) :: (5, 5, 5)
  :: (6, 6, 5) :: (6, 7, 5) :: (7, 6, 5) :: (7, 7, 5) :: (8, 8, 5) :: [].

Definition idx : list nat := 0 :: 1 :: 2 :: [].

Lemma idx_in i : i ≤ 2 → In i idx.
Proof. intros. destruct i as [|[|[|i]]]; simpl; tauto || lia. Qed.

Definition okb (s : stt) (i : nat) : bool :=
  let s' := bump i s in
  bool_decide (s' ∈ fp_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  aeqb (fp_xl s') (fp_xl s).

Definition oks (s : stt) (i j : nat) (o : cend) : bool :=
  let s' := bump j (bump i s) in
  bool_decide (s' ∈ fp_reach) && (meas s' <? meas s) && bool_decide (cl s' = cl s) &&
  match send_target i j o (fp_xl s) with Some L' => aeqb (fp_xl s') L' | None => false end.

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
  bool_decide (s' ∈ fp_reach) && (meas s' <? meas s) && cldiff (cl s) (ech o) (cl s') &&
  match close_target i j o (fp_xl s) with Some L' => aeqb (fp_xl s') L' | None => false end.

Definition trans_ok (s : stt) : bool :=
  forallb (λ i,
    match lab s i with
    | Some LBeta => okb s i
    | Some (LSess (SSend o _)) => bool_decide (ech o ∈ cl s) &&
        forallb (λ j, if i =? j then true else
          match lab s j with
          | Some (LSess (SRecv o' _)) => if bool_decide (o' = edual o) then oks s i j o else true
          | _ => true end) idx
    | Some (LSess (SClose o)) => bool_decide (ech o ∈ cl s) &&
        forallb (λ j, if i =? j then true else
          match lab s j with
          | Some (LSess (SClose o')) => if bool_decide (o' = edual o) then okc s i j o else true
          | _ => true end) idx
    | Some (LSess (SRecv o _)) => bool_decide (ech o ∈ cl s)
    | _ => true
    end) idx.

Lemma trans_at s i : trans_ok s = true → i ≤ 2 →
  match lab s i with
  | Some LBeta => okb s i
  | Some (LSess (SSend o _)) => bool_decide (ech o ∈ cl s) &&
      forallb (λ j, if i =? j then true else
        match lab s j with
        | Some (LSess (SRecv o' _)) => if bool_decide (o' = edual o) then oks s i j o else true
        | _ => true end) idx
  | Some (LSess (SClose o)) => bool_decide (ech o ∈ cl s) &&
      forallb (λ j, if i =? j then true else
        match lab s j with
        | Some (LSess (SClose o')) => if bool_decide (o' = edual o) then okc s i j o else true
        | _ => true end) idx
  | Some (LSess (SRecv o _)) => bool_decide (ech o ∈ cl s)
  | _ => true
  end = true.
Proof. intros H Hi. unfold trans_ok in H. rewrite forallb_forall in H. by apply H, idx_in. Qed.

Section fp.

  Lemma step_next s ev q' : trans_ok s = true → istep (qof s) ev q' →
    ∃ s', q' = qof s' ∧ s' ∈ fp_reach ∧ meas s' < meas s ∧ ev_tau ev ∧
      hnext (qof s).1 ev (fp_Ξ s) (fp_Ξ s').
  Proof.
    intros Ht Hst.
    destruct (q_step s ev q' Hst) as [(i & Hi & -> & Hl & ->)|[(i & j & o & Hi & Hj & Hij & -> & Hl & Hl' & ->)
      |[(i & j & o & Hi & Hj & Hij & -> & Hl & Hl' & ->)|(i & σ & σ0 & Hi & -> & Hl & Hσ & Hd)]]].
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H. unfold okb in H.
      apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm].
      exists (bump i s). apply bool_decide_eq_true in Hr, Hcl. apply Nat.ltb_lt in Hm.
      split_and!; [unfold qof; by rewrite Hcl|done|done|done|].
      apply hnext_of. cbn [hstep]. unfold fp_Ξ. by apply Ξl_eq.
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H. apply andb_true_iff in H as [_ H].
      rewrite forallb_forall in H. specialize (H j (idx_in j Hj)). simpl in H.
      rewrite (proj2 (Nat.eqb_neq i j) Hij), Hl', bool_decide_true in H by done.
      unfold oks in H. apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm]. apply bool_decide_eq_true in Hr, Hcl. apply Nat.ltb_lt in Hm.
      destruct (send_target i j o (fp_xl s)) as [L'|] eqn:ET; [|done].
      exists (bump j (bump i s)). split_and!; [unfold qof; by rewrite Hcl|done|done|done|].
      unfold fp_Ξ. rewrite (Ξl_eq _ _ Heq). exact (hnext_send _ _ _ _ _ _ ET).
    - pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H. apply andb_true_iff in H as [_ H].
      rewrite forallb_forall in H. specialize (H j (idx_in j Hj)). simpl in H.
      rewrite (proj2 (Nat.eqb_neq i j) Hij), Hl', bool_decide_true in H by done.
      unfold okc in H. apply andb_true_iff in H as [H Heq]. apply andb_true_iff in H as [H Hcl].
      apply andb_true_iff in H as [Hr Hm]. apply bool_decide_eq_true in Hr. apply Nat.ltb_lt in Hm.
      destruct (close_target i j o (fp_xl s)) as [L'|] eqn:ET; [|done].
      exists (bump j (bump i s)). split_and!; [unfold qof; by rewrite (cldiff_eq _ _ _ Hcl)|done|done|done|].
      unfold fp_Ξ. rewrite (Ξl_eq _ _ Heq). exact (hnext_close _ _ _ _ _ _ ET).
    - exfalso. pose proof (trans_at s i Ht Hi) as H. rewrite Hl in H.
      destruct (lab_shape s i _ Hl) as [?|[(o & Ho)|[(o & Ho)|(o & Ho)]]]; [done| | |];
        injection Ho as ->; simpl in Hσ.
      all: try (apply andb_true_iff in H as [H _]); apply bool_decide_eq_true in H.
      all: assert (ech o ∈ subjs σ) as Hx by (rewrite Hσ; set_solver).
      all: apply (Hd (ech o) Hx); by apply elem_of_list_to_set.
  Qed.
End fp.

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

Definition hok_b (s : stt) : bool :=
  let L := fp_xl s in
  forallb (λ p, (p.2.1 <=? 2) && bool_decide (is_Some (lab s p.2.1))) L &&
  forallb (λ c, bool_decide (EPos c ∈ L.*1) && bool_decide (ENeg c ∈ L.*1)) (cl s) &&
  forallb (λ p, bool_decide (p.2.2.1.1 = KEnd) &&
                match alookup (edual p.1) L with
                | Some c' => bool_decide (c'.2.1.2 = pt_dual p.2.2.1.2)
                | None => true end) L &&
  forallb (λ p, bool_decide (ech p.1 ∈ cl s)) L &&
  forallb (λ p, match p.2.2.2 with (Some a, (Some m, _)) => a <=? m | _ => false end) L &&
  forallb (λ p, match alookup (edual p.1) L with
                | Some c' => match p.2.2.2.2, c'.2.2.2 with
                             | (Some m1, Some u1), (Some m2, Some u2) => (m1 + m2 <=? u1) && (m1 + m2 <=? u2)
                             | _, _ => false end
                | None => true end) L &&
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
Proof. intros H. destruct (lab_shape s i _ H) as [?|[(o & ?)|[(o & ?)|(o & ?)]]]; simplify_eq; eauto. Qed.

Lemma sess_lab s i e σ e' : Mof s !! i = Some e → tstep e (LSess σ) e' →
  i ≤ 2 ∧ ∃ σ0, lab s i = Some (LSess σ0) ∧ sends σ = sends σ0 ∧
    (∀ σ', lfit σ0 σ' → lfit σ σ') ∧ (∀ σ', lfit σ' σ0 → lfit σ' σ).
Proof.
  intros He Hs. apply Mof_lookup in He as [Hi ->]. split; [done|].
  destruct (step_lab s i _ e' Hi Hs) as (α0 & Hl & [<-|(o & v & -> & Hv)]).
  - exists σ. done.
  - injection Hv as ->. exists (SRecv o fl). split_and!; [done|done| |]; intros σ'; by destruct σ'.
Qed.

Lemma waits_lab s i o : waits (qof s) i o → i ≤ 2 ∧ ∃ σ0, lab s i = Some (LSess σ0) ∧ act_end σ0 = Some o.
Proof.
  intros (e & σ & e' & He & Hs & Ho). destruct (sess_lab s i e σ e' He Hs) as (Hi & σ0 & Hl & Hσ & _).
  split; [done|]. exists σ0. split; [done|]. destruct (lab_end s i σ0 Hl) as (o0 & H1 & H2).
  rewrite Hσ, H2 in Ho. apply elem_of_singleton in Ho as ->. done.
Qed.

Lemma Ξl_Some L o i en : Ξl L !! o = Some (i, en) → ∃ c, alookup o L = Some c ∧ c.1 = i ∧ en = (pty c.2.1.1, c.2.1.2, c.2.2) ∧ (o, c) ∈ L.
Proof.
  rewrite Ξl_lookup. intros (c & Hc & He)%fmap_Some. unfold decE in He. injection He as -> ->.
  exists c. split_and!; [done|done|done|]. by apply alookup_in.
Qed.

Lemma hview_Ξl L o en : hview (Ξl L) !! o = Some en → ∃ i, Ξl L !! o = Some (i, en).
Proof. unfold hview. rewrite lookup_fmap. intros ([i en'] & H & ->)%fmap_Some. by exists i. Qed.

Lemma forallb_at {A} (f : A → bool) l x : forallb f l = true → x ∈ l → f x = true.
Proof. rewrite forallb_forall. intros H Hx. by apply H, list_elem_of_In. Qed.

Lemma fp_restr s : hok_b s = true → ∀ o, o ∈ dom (fp_Ξ s) → ech o ∈ (qof s).1.
Proof.
  unfold hok_b. intros H. repeat (apply andb_true_iff in H as [H ?]).
  intros o Ho. apply dom_Ξl in Ho. apply list_elem_of_fmap in Ho as ([o' c] & -> & Hin).
  pose proof (forallb_at _ _ _ H4 Hin) as Hx. apply bool_decide_eq_true in Hx. simpl.
  by apply elem_of_list_to_set.
Qed.

Lemma fp_closedX s : hok_b s = true → closedX (qof s) (fp_Ξ s).
Proof.
  unfold hok_b. intros H. repeat (apply andb_true_iff in H as [H ?]).
  intros o i en Ho. apply elem_of_dom_2 in Ho. left.
  apply dom_Ξl in Ho. apply list_elem_of_fmap in Ho as ([o' c] & -> & Hin).
  pose proof (forallb_at _ _ _ H4 Hin) as Hx. apply bool_decide_eq_true in Hx. simpl.
  by apply elem_of_list_to_set.
Qed.

Lemma hok_sound s : hok_b s = true → hok TUnit (qof s) (fp_Ξ s).
Proof.
  intros Hall. pose proof (fp_closedX s Hall) as Hcl. pose proof (fp_restr s Hall) as Hcr. unfold hok_b in Hall.
  apply andb_true_iff in Hall as [H Hfit]. apply andb_true_iff in H as [H Hred]. apply andb_true_iff in H as [H Hts].
  apply andb_true_iff in H as [H Hcap]. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H Hdu]. apply andb_true_iff in H as [Hth Hre].
  unfold fp_Ξ in *. constructor.
  - constructor.
  - intros o i en Ho. destruct (Ξl_Some _ _ _ _ Ho) as (c & _ & <- & _ & Hin).
    pose proof (forallb_at _ _ _ Hth Hin) as Hx. apply andb_true_iff in Hx as [Hx _].
    apply Nat.leb_le in Hx. eexists. by apply Mof_tm.
  - intros o Ho _. simpl in Ho. apply elem_of_list_to_set in Ho.
    pose proof (forallb_at _ _ _ Hre Ho) as Hx. apply andb_true_iff in Hx as [H1 H2].
    apply bool_decide_eq_true in H1, H2. rewrite !dom_Ξl. destruct o; simpl; done.
  - intros o i S x fm _ H1.
    destruct (Ξl_Some _ _ _ _ H1) as (c & Hc & _ & Hen & Hin).
    pose proof (forallb_at _ _ _ Hdu Hin) as Hx. simpl in Hx.
    apply andb_true_iff in Hx as [Hk _]. apply bool_decide_eq_true in Hk.
    injection Hen as -> _ _. by rewrite Hk.
  - intros o i i' S x S' x' fm fm' _ H1 H2.
    destruct (Ξl_Some _ _ _ _ H1) as (c & Hc & _ & Hen & Hin). destruct (Ξl_Some _ _ _ _ H2) as (c' & Hc' & _ & Hen' & _).
    pose proof (forallb_at _ _ _ Hdu Hin) as Hx. simpl in Hx. rewrite Hc' in Hx.
    apply andb_true_iff in Hx as [_ Hx]. apply bool_decide_eq_true in Hx.
    injection Hen as -> -> _. injection Hen' as -> -> _. done.
  - rewrite (proj2 (hifc_empty _ _) Hcr). intros o. rewrite dom_mproj, dom_empty_L. set_solver.
  - intros o en Ho. destruct (hview_Ξl _ _ _ Ho) as [i Hi].
    destruct (Ξl_Some _ _ _ _ Hi) as (c & _ & _ & -> & Hin).
    pose proof (forallb_at _ _ _ Hcap Hin) as Hx. simpl in Hx.
    destruct c as [h [[k y] [[a|] [[m|] u]]]]; simpl in *; try done.
    apply Nat.leb_le in Hx. split_and!; [by eexists|done|by eexists].
  - intros o en en' _ H1 H2. destruct (hview_Ξl _ _ _ H1) as [i Hi]. destruct (hview_Ξl _ _ _ H2) as [i' Hi'].
    destruct (Ξl_Some _ _ _ _ Hi) as (c & _ & _ & -> & Hin). destruct (Ξl_Some _ _ _ _ Hi') as (c' & Hc' & _ & -> & _).
    pose proof (forallb_at _ _ _ Hts Hin) as Hx. simpl in Hx. rewrite Hc' in Hx.
    destruct c as [h [[k y] [a [[m1|] [u1|]]]]], c' as [h' [[k' y'] [a' [[m2|] [u2|]]]]]; simpl in *; try done.
    apply andb_true_iff in Hx as [Hx1 Hx2]. apply Nat.leb_le in Hx1, Hx2. unfold tpair. simpl. lia.
  - intros s0 o Hw _. destruct (waits_lab s s0 o Hw) as (Hi & σ0 & Hl & Ho).
    pose proof (forallb_at _ _ _ Hred (proj2 (list_elem_of_In _ _) (idx_in s0 Hi))) as Hx. simpl in Hx.
    rewrite Hl, Ho in Hx. destruct (alookup o (fp_xl s)) as [c|] eqn:Hc; [|done].
    apply Nat.eqb_eq in Hx.
    exists (decE c).2. rewrite (Ξl_alookup _ _ _ Hc). destruct c; simpl in *; by subst.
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

(** ** The ranked world *)

(** A rank by the base and the offset: x⁺ lies one above x, and x‾ at
    the rank of x. *)
Definition rkn (x : point) : nat :=
  match pt_root x with NConst k => 3 * k | _ => 0 end + pt_off x.
Definition fp_ρ (x : point) : rank_ord := onat (rkn x).
Definition fp_B : gset pname := list_to_set (NConst 0 :: NConst 1 :: NConst 2 :: NConst 3 :: []).

Lemma onat_lt a b : a < b → olt (onat a : rank_ord) (onat b : rank_ord).
Proof. intros H. unfold onat. apply (oadd_le_lt _ _ b); [done|apply ole_refl]. Qed.

Lemma fp_ranks : ranks_po fp_B fp_ρ.
Proof. intros x _. unfold fp_ρ. split; apply onat_lt; unfold rkn, pt_root, pt_shift, pt_dual; simpl; lia. Qed.

Definition fp_R : world := wranked_of fp_B fp_ρ fp_ranks.

Definition rootb (x : point) : bool := match pt_root x with NConst k => k <=? 3 | _ => false end.
Definition rltb (u v : point) : bool := rootb u && rootb v && (rkn u <? rkn v).

Lemma rootb_rin x : rootb x = true → rin fp_R x.
Proof.
  unfold rootb, rin. simpl. destruct (pt_root x) as [k| |]; try done. intros H. apply Nat.leb_le in H.
  unfold fp_B. destruct k as [|[|[|[|k]]]]; try lia; set_solver.
Qed.

Lemma rltb_sound u v : rltb u v = true → fp_R ⊢ u ≺ v.
Proof.
  unfold rltb. intros H. apply andb_true_iff in H as [H Hlt]. apply andb_true_iff in H as [Hu Hv].
  right. split_and!; [by apply rootb_rin|by apply rootb_rin|]. simpl. apply onat_lt. by apply Nat.ltb_lt.
Qed.

(** ** P-Ready of a state *)

Definition hready_b (s : stt) : bool :=
  forallb (λ i, match lab s i with
    | Some (LSess σ0) => match act_end σ0 with
        | Some o =>
            let xo := default (pvar 0) ((λ c : centry, c.2.1.2) <$> alookup o (fp_xl s)) in
            forallb (λ p, if (p.2.1 =? i) && negb (bool_decide (p.1 = o)) then rltb xo (pt_dual p.2.2.1.2) else true)
              (fp_xl s)
        | None => true end
    | _ => true end) idx.

Lemma hready_sound s W : hready_b s = true → wext fp_R W → hready W (qof s) (fp_Ξ s).
Proof.
  intros H HW i o Hw _ e en He Hne _. destruct (waits_lab s i o Hw) as (Hi & σ0 & Hl & Ho).
  pose proof (forallb_at _ _ _ H (proj2 (list_elem_of_In _ _) (idx_in i Hi))) as Hx. simpl in Hx.
  rewrite Hl, Ho in Hx. destruct (Ξl_Some _ _ _ _ He) as (c & _ & Hc1 & -> & Hin).
  pose proof (forallb_at _ _ _ Hx Hin) as Hy. simpl in Hy.
  rewrite Hc1, Nat.eqb_refl, bool_decide_false in Hy by done. simpl in Hy.
  apply (w_lt_mono fp_R W); [done|]. unfold hpt, fp_Ξ. rewrite Ξl_lookup.
  destruct (alookup o (fp_xl s)); simpl in *; exact (rltb_sound _ _ Hy).
Qed.

(** ** A state that is not the last one steps *)

Definition prog_b (s : stt) : bool :=
  existsb (λ i, match lab s i with
    | Some LBeta => true
    | Some (LSess (SSend o v)) =>
        existsb (λ j, negb (i =? j) && bool_decide (lab s j = Some (LSess (SRecv (edual o) v)))) idx
    | Some (LSess (SClose o)) => bool_decide (ech o ∈ cl s) &&
        existsb (λ j, negb (i =? j) && bool_decide (lab s j = Some (LSess (SClose (edual o))))) idx
    | _ => false end) idx.

Lemma idx_le i : i ∈ idx → i ≤ 2.
Proof. intros H. repeat (apply elem_of_cons in H as [->|H]; [lia|]). by apply elem_of_nil in H. Qed.

Lemma prog_sound s : prog_b s = true → ∃ ev q', itstep (qof s) ev q'.
Proof.
  unfold prog_b. intros (i & Hi & H)%existsb_exists. apply list_elem_of_In, idx_le in Hi.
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

(** ** The last state *)

Definition fp_end : stt := (8, 8, 5).

Lemma fp_end_unit e : e ∈ soup (Mof fp_end) → e = EUnit.
Proof.
  intros (i & Hi)%elem_of_soup. apply Mof_lookup in Hi as [Hi ->].
  destruct i as [|[|[|i]]]; [done|done|done|lia].
Qed.

Lemma fp_end_pirred : pirred (erase (qof fp_end)).
Proof.
  intros π p' (q0 & ev & q0' & E0 & Hst & _ & _).
  destruct (istep_parts_nonempty _ _ _ Hst) as [t Ht].
  destruct (istep_parts_some _ _ _ _ Hst Ht) as [e He].
  destruct (istep_actor _ _ _ t e Hst Ht He) as (α & e' & Hs & _).
  assert (e = EUnit) as ->.
  { apply fp_end_unit. assert (e ∈ soup q0.2) as Hin by (apply elem_of_soup; eauto).
    unfold erase in E0. injection E0 as _ E0. by rewrite <-E0. }
  by apply (val_no_tstep _ _ _ Hs).
Qed.

Lemma fp_end_soup : soup (Mof fp_end) = {[+ EUnit +]} ⊎ ({[+ EUnit +]} ⊎ {[+ EUnit +]}).
Proof.
  unfold Mof. simpl. rewrite soup_insert by (by rewrite lookup_insert_ne, lookup_singleton_ne).
  rewrite soup_insert by (by rewrite lookup_singleton_ne).
  rewrite <-insert_empty, soup_insert by done. rewrite soup_empty. multiset_solver.
Qed.

(** ** The check of every reachable state *)

Definition fp_ok (s : stt) : bool :=
  hok_b s && hready_b s && trans_ok s && (bool_decide (s = fp_end) || prog_b s).

Lemma fp_all_ok : forallb fp_ok fp_reach = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_ok_at s : s ∈ fp_reach → fp_ok s = true.
Proof. intros Hs. exact (forallb_at _ _ _ fp_all_ok Hs). Qed.

(** ** P at every level *)

Lemma fp_P_all : ∀ s, s ∈ fp_reach → ∀ n W, wext fp_R W →
  Pm live (Some (Some tt)) n W (fp_Ξ s) TUnit (qof s).
Proof.
  intros s. induction s as [s IH] using (well_founded_ind (Wf_nat.well_founded_ltof _ meas)).
  intros Hs n W HW. pose proof (fp_ok_at s Hs) as Hok. unfold fp_ok in Hok.
  apply andb_true_iff in Hok as [Hok Hpr]. apply andb_true_iff in Hok as [Hok Htr].
  apply andb_true_iff in Hok as [Hhok Hrd].
  assert (Hstep : s ≠ fp_end → ∃ ev q', itstep (qof s) ev q').
  { intros Hne. apply prog_sound. apply orb_true_iff in Hpr as [Hpr|Hpr]; [|done].
    by apply bool_decide_eq_true in Hpr. }
  apply Pm_iff. intros _. apply MPbody_intro. intros W1 HW1. split_and!.
  - intros Hirr. destruct (decide (s = fp_end)) as [->|Hne].
    + exists EUnit, ({[+ EUnit +]} ⊎ {[+ EUnit +]}). split_and!.
      * unfold erase. simpl. by rewrite fp_end_soup.
      * apply Vm_unit_iff. split; [|done]. unfold fp_Ξ, Ξl, hifc, hview. simpl.
        by rewrite fmap_empty, map_filter_empty.
      * intros e He. multiset_solver.
    + exfalso. destruct (Hstep Hne) as (ev & q' & Hst). exact (Hirr _ _ (itstep_erase _ _ _ Hst)).
  - intros Hnirr. split.
    + intros Hstab. exfalso. destruct (decide (s = fp_end)) as [->|Hne]; [exact (Hnirr fp_end_pirred)|].
      destruct (Hstep Hne) as (ev & q' & Hst). exact (Hstab _ (itstep_erase _ _ _ Hst)).
    + simpl. apply hready_sound; [done|]. by eapply wext_trans.
  - exact (hok_sound s Hhok).
  - split_and!.
    + intros ev q' Hst Hτ _. destruct (step_next s ev q' Htr Hst) as (s' & -> & Hs' & Hm & _ & Hn).
      exists W1, (fp_Ξ s'). split_and!; [apply wext_refl|apply htau_some; exact Hn|].
      assert (wext fp_R W1) as HR1 by (by eapply wext_trans).
      split; [intros _; exact (IH s' Hm Hs' n W1 HR1)|intros _ j _; exact (IH s' Hm Hs' j W1 HR1)].
    + intros i o w q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i o w q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i o q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i o b q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i o b q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i os q' Hst. destruct (step_next s _ q' Htr Hst) as (? & _ & _ & _ & Hτ & _). done.
    + intros i o q' Hst. exfalso.
      destruct (q_step s _ q' Hst) as [(? & ? & Heq & _)|[(? & ? & ? & ? & ? & ? & Heq & _)
        |[(? & ? & ? & ? & ? & ? & Heq & _)|(? & ? & ? & ? & Heq & _)]]]; discriminate.
Qed.

(** ** The theorems *)

Definition fp_q0 : config := qof (0, 0, 0).
Definition fp_Ξ0 : held := fp_Ξ (0, 0, 0).

Lemma fp_ifc : hifc fp_q0.1 fp_Ξ0 = ∅.
Proof.
  apply hifc_empty. apply fp_restr. pose proof (fp_ok_at (0, 0, 0) ltac:(by left)) as H.
  unfold fp_ok in H. by repeat (apply andb_true_iff in H as [H ?]).
Qed.

Theorem fp_closed_P : ∀ n, Pm live (Some (Some tt)) n fp_R fp_Ξ0 TUnit fp_q0.
Proof. intros n. apply (fp_P_all (0, 0, 0)); [by left|apply wext_refl]. Qed.

Theorem fp_closed_lock_free (EM : excluded_middle) (FC : functional_choice) : lock_free (erase fp_q0).
Proof. exact (plf_adequacy EM FC TUnit fp_R fp_Ξ0 fp_q0 (wranked_of_ranked _ _ _) fp_ifc fp_closed_P). Qed.
