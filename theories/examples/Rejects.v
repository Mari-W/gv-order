(** * Four programs that deadlock freedom admits and lock freedom rejects

    Each program steps forever without a deadlock while one thread waits
    forever (docs/explorer, examples rx-relink, rx-postpone, rx-delegate
    and rx-chain). The rejections go through the credit skeleton of
    static/Skeleton.v: a derivation of the lock-free judgment at a finite
    bound N erases to a skeleton derivation ([typed_skel]), which keeps
    credits, tickets and session types, and every argument below reads
    only these.

    - rx-relink ([rl_refresh_untyped], [rx_relink_rejected]). The box
      that links the end it was handed to a new channel has no type at
      any finite N. E-Link asks a + m₂ > u₂ of the linked end at credit a
      and the end with tickets m₂ and bound u₂, and E-New asks
      m₂ + m₂' ≤ u₂ of the new channel with m₂' finite, so a > m₂'. The recursive call passes the new
      end, of credit at most m₂', where the parameter asks the credit of
      the linked end, at least a.

    The last section rejects the loop [spawn_loop] of examples/GuardEx.v
    in a closed program ([gp_main_skel], [guard_pos_rejected]), the same
    way. *)

From GV Require Export static.Skeleton examples.Tools static.FundamentalProc.
From GV Require Import examples.GuardEx.

Lemma skle_prod_inv A B C D : skle (TProd A B) (TProd C D) → skle A C ∧ skle B D.
Proof. by inversion 1. Qed.

(** A λ at an arrow type. *)
Lemma sk_abs_inv_l n Δ e ub lb c T U a c0 :
  sktyped (Some n) Δ (Lam e) (TLolli ub lb c T U a) c0 →
  ∃ Δh T1 U1 c1 a1 a', lage a' Δ Δh ∧ sktyped (Some n) (Some T1 :: Δh) e U1 c1 ∧
    skle (TLolli UNone LNone c1 T1 U1 a1) (TLolli ub lb c T U a).
Proof.
  intros H. exact (sk_abs_inv _ _ _ _ _ H (λ ss, sinsts_tt_some _ ss) _ (skle_refl _) ltac:(by intros [])).
Qed.

(** ** rx-relink

      refresh = !(f = λ⟨w, k⟩. let ⟨c, c′⟩ = new in let ∗ = link ⟨w, c⟩ in
                               let k = send ⟨∗, k⟩ in (force f) ⟨c′, k⟩)
      sink    = !(f = λk. let ⟨u, k⟩ = recv k in let ∗ = u in (force f) k)
      main    = let ⟨w, w′⟩ = new in let ⟨k, k′⟩ = new in
                let ∗ = spawn (λ_. close w′) in
                let ∗ = spawn (λ_. (force sink) k′) in (force refresh) ⟨w, k⟩ *)

Definition rl_refresh : expr :=
  EBox (Lam (LetP (Var 0) (let_new (LetU (ELink (Pair (Var 4) (Var 1)))
    (ELet (ESend (Pair EUnit (Var 3))) (App (EForce (Var 7)) (Pair (Var 1) (Var 0)))))))).

Definition rl_sink : expr :=
  EBox (Lam (LetP (ERecv (Var 0)) (LetU (Var 1) (App (EForce (Var 3)) (Var 0))))).

Definition rl_main : expr :=
  let_new (let_new (LetU (ESpawn (Lam (EClose (Var 4))))
    (LetU (ESpawn (Lam (App (EForce rl_sink) (Var 1))))
      (App (EForce rl_refresh) (Pair (Var 4) (Var 1)))))).

Theorem rl_refresh_untyped n Δ T c : ¬ sktyped (Some n) Δ rl_refresh T c.
Proof.
  intros H. unfold rl_refresh, let_new, ELet in H.
  destruct (sk_box_inst _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) H) as (cB0 & UB0 & τb & _ & HleB).
  destruct (sk_box_body _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) H _ _ HleB)
    as (_ & Γb & ρ & cb & U & τu & Hb & _ & _ & _ & Hslf).
  simpl in Hb.
  destruct (sk_lam_lcore _ _ _ _ _ Hb) as [Ab HA1].
  destruct (lcore_inst _ SVar _ HA1) as (τ1 & ub1 & lb1 & cl1 & Bb & al1 & Hlt).
  rewrite (proj1 sinst_id_mut _ SVar (λ _, eq_refl)) in Hlt.
  destruct (sk_abs_inv _ _ _ _ _ Hb (λ ss, sinsts_tt_some _ ss) _ Hlt ltac:(by intros []))
    as (Δh & P & Ui & ci & a & ah & Hah & Hb' & HlU). clear Hb. rename Hb' into Hb.
  apply skle_arr_l in HlU as (c1' & P' & U1' & a' & HU & _ & _ & HPP & _).
  injection HU as _ _ _ HP'0 _ _. subst P'.
  apply lcore_sinst_inv in HA1 as (A0 & τ0 & HA0 & ->). rewrite sinst_ty_sinst in HPP.
  (* λ⟨w, k⟩ *)
  apply sk_letp_inv in Hb as (Δ1 & Δ2 & Δ2' & T1 & T2 & T3 & c1 & c2 & Hs1 & Hv & Ha1 & Hb & _).
  apply sk_var_anc in Hv. climb Hv. apply anc_top in Hv.
  (* let ⟨c, c′⟩ = new *)
  apply sk_letp_inv in Hb as (Δ3 & Δ4 & Δ4' & A1 & A2 & T4 & c3 & c4 & Hs3 & Hn & Ha3 & Hb & _).
  apply sk_pair_inv in Hn as (Δ5 & Δ6 & Δ6' & B1 & B1' & B2 & c5 & c6 & _ & Hn & _ & _ & Hag & HlA).
  apply sk_new_inv in Hn as (S1 & m1 & m2 & _ & Htk & Hf1 & Hf2 & HlB).
  apply sk_letu_inv in Hb as (Δ7 & Δ8 & Δ8' & T5 & c7 & c8 & Hs7 & _ & Ha7 & Hb & _).
  apply sk_letp_inv in Hb as (Δ9 & Δ10 & Δ10' & C1 & C2 & T6 & c9 & c10 & Hs9 & Hq & Ha9 & Hb & _).
  apply sk_var_anc in Hq. climb Hq. apply anc_top in Hq.
  (* link ⟨w, c⟩ *)
  apply sk_letu_inv in Hb as (Δ11 & Δ12 & Δ12' & T7 & c11 & c12 & Hs11 & Hl & Ha11 & Hb & _).
  apply sk_link_inv in Hl as (S & a1 & m1' & a2 & m2' & c13 & Hp & Hg1 & _).
  apply sk_pair_inv in Hp as (Δ13 & Δ14 & Δ14' & D1 & D1' & D2 & c14 & c15 & Hs13 & Hw & Ha13 & Hc & HagD & HlD).
  apply sk_var_anc in Hw. climb Hw. apply anc_top in Hw.
  apply sk_var_anc in Hc. climb Hc. apply anc_top in Hc.
  (* let k = send ⟨∗, k⟩ in (force f) ⟨c′, k⟩ *)
  apply sk_letp_inv in Hb as (Δ15 & Δ16 & Δ16' & F1 & F2 & T8 & c16 & c17 & Hs15 & _ & Ha15 & Hb & _).
  apply sk_letu_inv in Hb as (Δ17 & Δ18 & Δ18' & T9 & c18 & c19 & Hs17 & _ & Ha17 & Hb & _).
  apply sk_app_inv in Hb as (Δ19 & Δ20 & Δ20' & c0 & Targ & Ur & a1r & c20 & c21 & Hs19 & Hf & Ha19 & Hp & _ & _).
  apply sk_force_inv in Hf as (cb' & U'' & c22 & Hfv & HlR).
  apply sk_var_anc in Hfv. climb Hfv. apply Hslf in Hfv as (?Tf & ?cf & ?cS & _ & HBf & _ & _ & Hfv).
  destruct (callbox_gen _ _ _ Hfv) as (?cS & ?UB & ss2 & HBf' & _ & Hbx).
  rewrite HBf in HBf'. injection HBf' as <- <-.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx) HlR) as Hcall.
  destruct (skle_lcore _ _ Hcall _ _ _ _ _ _ eq_refl) as (Ac & τ2 & _ & _ & _ & _ & _ & HAc & _ & HTarg).
  apply lcore_sinst_inv in HAc as (A0' & τ3 & HA0' & ->). rewrite HA0 in HA0'. injection HA0' as <-.
  rewrite sinst_ty_sinst in HTarg.
  apply sk_pair_inv in Hp as (Δ21 & Δ22 & Δ22' & E1 & E1' & E2 & c23 & c24 & Hs21 & Hc' & Ha21 & _ & HagE & HlE).
  apply sk_var_anc in Hc'. climb Hc'. apply anc_top in Hc'.
  (* The new channel: c at tickets m1, c′ at credit and tickets m2. *)
  apply skle_prod_inv in HlA as [HlA _].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HlB (tage_skle _ _ _ Hag)) HlA) Hq) as Hnew.
  apply skle_prod_inv in Hnew as [HC1 HC2].
  (* The tickets of c at the link are m1. *)
  apply skle_prod_inv in HlD as [HlD1 HlD2].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HC1 Hc) HlD2) as Hct.
  apply skle_sess_l in Hct as (? & ? & [= _ _ ->] & _ & _).
  (* The credit a1 of w at the link is at most the credit p of the parameter. *)
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ Hw (tage_skle _ _ _ HagD)) HlD1) as HT1.
  (* The recursive call passes c′ where the parameter asks the credit p:
     the pair it passes fixes the shape of the parameter of the box. *)
  pose proof (skle_trans _ _ _ HlE HTarg) as Hcall2.
  apply skle_prod_l in Hcall2 as (X1 & X2 & HX & HE1 & _).
  apply sinst_inv_prod in HX as (A01 & A02 & -> & -> & ->).
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HC2 Hc') (tage_skle _ _ _ HagE)) HE1)
    as Hcp.
  apply skle_sess_l in Hcp as (s' & p & HS & _ & Hpm).
  apply sinst_inv_sess in HS as (s0 & -> & _).
  (* The credit a1 of w at the link is at most p. *)
  pose proof (skle_trans _ _ _ HPP Hv) as HPP2. simpl in HPP2.
  apply skle_prod_inv in HPP2 as [HP1 _].
  pose proof (skle_trans _ _ _ HP1 HT1) as Hwp.
  apply skle_sess_l in Hwp as (? & ? & [= _ <- _] & _ & Hap).
  (* a1 + m1 > u1 ≥ m1 + m2 and a1 ≤ p ≤ m2, with m1 and m2 finite. *)
  destruct (Hf1 ltac:(done)) as [k1 Ek1], (Hf2 ltac:(done)) as [k2 Ek2].
  destruct m1 as [m1 u1], m2 as [m2 u2]. simpl in Ek1, Ek2. subst m1 m2.
  unfold tlink, tpair in *. destruct a1, p, u1, u2; simpl in *; lia.
Qed.

Theorem rx_relink_rejected W Θ Γ Δ F T c : ¬ typed W (Some tt) Θ Γ Δ F rl_main T c.
Proof.
  intros H. apply typed_skel in H. unfold rl_main, let_new, ELet in H. simpl in H.
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letu_inv in H as (? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letu_inv in H as (? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letu_inv in H as (? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letu_inv in H as (? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_app_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & H & _).
  apply sk_force_inv in H as (? & ? & ? & H & _).
  exact (rl_refresh_untyped _ _ _ _ H).
Qed.

Corollary rx_relink_box_rejected W Θ Γ Δ F T c : ¬ typed W (Some tt) Θ Γ Δ F rl_refresh T c.
Proof. intros H. apply typed_skel in H. exact (rl_refresh_untyped _ _ _ _ H). Qed.

(** A process of the one thread main is untypable too. *)
Corollary rx_relink_proc_rejected η W T : ¬ ptyped (Some tt) η W ∅ (∅, {[+ rl_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & H & _).
  exact (rx_relink_rejected _ _ _ _ _ _ _ H).
Qed.

(** ** rx-postpone

      chat = !(f = λa. let a = send ⟨∗, a⟩ in (force f) a)
      loop = !(f = λ⟨a, b⟩. let ⟨u, a⟩ = recv a in let ∗ = u in (force f) ⟨a, b⟩)
      main = let ⟨a, a′⟩ = new in let ⟨b, b′⟩ = new in
             let ∗ = spawn (λ_. (force chat) a′) in
             let ∗ = spawn (λ_. close b′) in (force loop) ⟨a, b⟩

    The thread of close b′ makes the session of b not idle. Each round of
    loop receives on a while it holds b, so aging asks the cost of the
    receive, at least 1, below the credit of b and lowers it by that cost.
    The recursive call passes b where the parameter asks its old credit.
    The parameter credit is finite, because main passes b from a new
    channel with finite tickets. *)

Definition pp_chat : expr :=
  EBox (Lam (ELet (ESend (Pair EUnit (Var 0))) (App (EForce (Var 2)) (Var 0)))).

Definition pp_loop : expr :=
  EBox (Lam (LetP (Var 0) (LetP (ERecv (Var 1)) (LetU (Var 1)
    (App (EForce (Var 5)) (Pair (Var 0) (Var 2))))))).

Definition pp_main : expr :=
  let_new (let_new (LetU (ESpawn (Lam (App (EForce pp_chat) (Var 4))))
    (LetU (ESpawn (Lam (EClose (Var 1))))
      (App (EForce pp_loop) (Pair (Var 4) (Var 1)))))).

Lemma skle_sess_inv s x a m s' x' a' m' :
  skle (TSess s x a m) (TSess s' x' a' m') → ssub s s' ∧ fle a' a ∧ m' = m.
Proof. inversion 1; subst. done. Qed.

Lemma teq_lolli_inv ub lb c A B a ub' lb' c' A' B' a' :
  teq (TLolli ub lb c A B a) (TLolli ub' lb' c' A' B' a') → teq A A'.
Proof. unfold teq. simpl. tauto. Qed.

Lemma teq_sess_inv s x a m s' x' a' m' :
  teq (TSess s x a m) (TSess s' x' a' m') → sequiv s s' ∧ a' = a ∧ m' = m.
Proof. unfold teq. simpl. intros (_ & -> & -> & H). done. Qed.

(** Aging an end that is not idle asks the cost below its credit. *)
Lemma tage_sess_nonidle c s x a m T' :
  tage c (TSess s x a m) T' → ¬ idle s → fle c a ∧ T' = TSess s x (fsub a c) m.
Proof. inversion 1; subst; try done. by match goal with H : tfree _ |- _ => inversion H end. Qed.

Theorem rx_postpone_skel n Δ T c : ¬ sktyped (Some n) Δ pp_main T c.
Proof.
  intros H. unfold pp_main, let_new, ELet in H. simpl in H.
  (* let ⟨a, a′⟩ = new *)
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letu_inv in H as (? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  apply sk_letp_inv in H as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & H & _).
  (* let ⟨b, b′⟩ = new *)
  apply sk_letp_inv in H as (Δ3 & Δ4 & Δ4' & A1 & A2 & T4 & c3 & c4 & Hs3 & Hn & Ha3 & H & _).
  apply sk_pair_inv in Hn as (Δ5 & Δ6 & Δ6' & B1 & B1' & B2 & c5 & c6 & _ & Hn & _ & _ & Hag & HlA).
  apply sk_new_inv in Hn as (S1 & m1 & m2 & _ & _ & Htk & _ & HlB).
  apply sk_letu_inv in H as (Δ7 & Δ8 & Δ8' & T5 & c7 & c8 & Hs7 & _ & Ha7 & H & _).
  apply sk_letp_inv in H as (Δ9 & Δ10 & Δ10' & C1 & C2 & T6 & c9 & c10 & Hs9 & Hq & Ha9 & H & _).
  apply sk_var_anc in Hq. climb Hq. apply anc_top in Hq.
  apply skle_prod_inv in HlA as [HlA _].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HlB (tage_skle _ _ _ Hag)) HlA) Hq) as Hnew.
  apply skle_prod_inv in Hnew as [HC1 HC2].
  (* the two spawns *)
  apply sk_letu_inv in H as (Δa1 & Δa2 & Δa2' & Ta & ca1 & ca2 & Hsa & _ & Haa & H & _).
  apply sk_letu_inv in H as (Δb1 & Δb2 & Δb2' & Tb & cb1 & cb2 & Hsb & Hsp & Hab & H & _).
  apply sk_spawn_inv in Hsp as (? & ? & ? & Hsp).
  apply sk_abs_inv_l in Hsp as (Δh0 & Tu & Uu & cu & au & ? & Hah0 & Hsp & _).
  apply sk_close_inv in Hsp as (S0 & a0 & mS0 & c0' & HS0 & Hv0 & _).
  destruct HS0 as [HS0|[? _]]; [|discriminate].
  apply sk_var_anc in Hv0. climb Hv0. apply anc_top in Hv0.
  (* b is not idle *)
  destruct (skle_sess_inv _ _ _ _ _ _ _ _ (skle_trans _ _ _ HC2 Hv0)) as [HdS1 _].
  assert (¬ idle S1) as HS1.
  { intros HI. apply (end_not_idle S0 HS0). apply (idle_ssub _ _ HdS1). by apply idle_dual_iff. }
  (* (force loop) ⟨a, b⟩ *)
  apply sk_app_inv in H as (Δc1 & Δc2 & Δc2' & cf & Targ & Ur & ar & cc1 & cc2 & Hsc & Hf & Hac & Hp & _ & _).
  apply sk_force_inv in Hf as (cb' & U' & cfo & Hbox & HlR).
  destruct (sk_box_body _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) Hbox _ _ (skle_refl _))
    as (_ & Γb & ρ & cb & U & ss & Hbody & _ & Hbx & _ & Hslf).
  simpl in Hbody.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx) HlR) as Hcall.
  destruct (skle_lcore _ _ Hcall _ _ _ _ _ _ eq_refl) as (Am & τm & ubm & lbm & cm & Bm & am & HAm & Hlt & HTA).
  apply lcore_sinst_inv in HAm as (A0 & τ0 & HA0 & ->). rewrite sinst_ty_sinst in Hlt, HTA.
  apply sk_pair_inv in Hp as (Δd1 & Δd2 & Δd2' & X1 & X1' & X2 & cd1 & cd2 & Hsd & _ & Had & Hvb & _ & HlP).
  apply sk_var_anc in Hvb. climb Hvb. apply anc_top in Hvb.
  (* the pair ⟨a, b⟩ fixes the shape of the parameter of loop *)
  pose proof (skle_trans _ _ _ HlP HTA) as HPA.
  apply skle_prod_l in HPA as (Y1 & Y2 & HY & _ & HX2).
  apply sinst_inv_prod in HY as (A01 & A02 & -> & -> & ->).
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HC1 Hvb) HX2) as HmR.
  apply skle_sess_l in HmR as (sR & β & HS & HsR & Hβm).
  apply sinst_inv_sess in HS as (s0 & -> & ->).
  (* the body of loop at the instance of main *)
  destruct (sk_abs_inv _ _ _ _ _ Hbody (λ ss, sinsts_tt_some _ ss) _ Hlt ltac:(by intros []))
    as (Δh & P & Ui & ci & a & ah & Hah & Hb & HlU).
  apply skle_arr_l in HlU as (c' & P' & U1' & a' & HU & _ & _ & HPP & _).
  injection HU as _ _ _ HP'0 _ _. subst P'.
  (* λ⟨a, b⟩ *)
  apply sk_letp_inv in Hb as (Δ1 & Δ2 & Δ2' & T1 & T2 & T3 & c1 & c2 & Hs1 & Hv & Ha1 & Hb & _).
  apply sk_var_anc in Hv. climb Hv. apply anc_top in Hv.
  pose proof (skle_trans _ _ _ HPP Hv) as Hv2. simpl in Hv2.
  apply skle_prod_inv in Hv2 as [_ Hv'].
  apply skle_sess_l in Hv' as (sT & t & -> & HsT & Htp).
  assert (¬ idle sT) as HsTi.
  { intros HI. apply HS1. apply (idle_ssub _ _ HsR). by apply (idle_ssub _ _ HsT). }
  (* let ⟨u, a⟩ = recv a: b is aged by the cost of the receive *)
  apply sk_letp_inv in Hb as (Δr1 & Δr2 & Δr2' & V1 & V2 & T4' & cr1 & cr2 & Hsr & Hr & Har & Hb & _).
  destruct (pass_r _ _ _ _ _ _ _ _ _ 0 (TSess sT pd t m1) Hsr Hr eq_refl Har eq_refl (λ HF : False, HF))
    as (X' & HX' & HagX).
  apply tage_sess_nonidle in HagX as [Hct ->]; [|done].
  apply sk_recv_inv in Hr as (? & ? & ? & ? & ? & ? & cr0 & _ & _ & _ & Hcr).
  (* let ∗ = u in (force f) ⟨a, b⟩ *)
  apply sk_letu_inv in Hb as (Δu1 & Δu2 & Δu2' & T5' & cu1 & cu2 & Hsu & _ & Hau & Hb & _).
  apply sk_app_inv in Hb as (Δe1 & Δe2 & Δe2' & cs & Targ2 & Ur2 & a2 & ce1 & ce2 & Hse & Hf2 & Hae & Hp2 & _ & _).
  apply sk_force_inv in Hf2 as (cb3 & U3 & cf2 & Hfv & HlR2).
  apply sk_var_anc in Hfv. climb Hfv. apply Hslf in Hfv as (?Tf & ?cf & ?cS & _ & HBf & _ & _ & Hfv).
  destruct (callbox_gen _ _ _ Hfv) as (?cS & ?UB & ss2 & HBf' & _ & Hbx2).
  rewrite HBf in HBf'. injection HBf' as <- <-.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx2) HlR2) as Hcall2.
  destruct (skle_lcore _ _ Hcall2 _ _ _ _ _ _ eq_refl) as (Ac & τc & _ & _ & _ & _ & _ & HAc & _ & HTc).
  apply lcore_sinst_inv in HAc as (A0' & τ3 & HA0' & ->). rewrite HA0 in HA0'. injection HA0' as <-.
  rewrite sinst_ty_sinst in HTc. simpl in HTc.
  apply sk_pair_inv in Hp2 as (Δf1 & Δf2 & Δf2' & Z1 & Z1' & Z2 & cf3 & cf4 & Hsf & _ & Haf & Hvb2 & _ & HlY).
  apply sk_var_anc in Hvb2. climb_to Hvb2 Δr2'.
  destruct Hvb2 as (X0 & HX0 & HlX). rewrite HX' in HX0. injection HX0 as <-.
  pose proof (skle_trans _ _ _ HlY HTc) as HYc.
  apply skle_prod_inv in HYc as [_ HY2].
  pose proof (skle_trans _ _ _ HlX HY2) as Hself.
  apply skle_sess_inv in Hself as (_ & Hβt & _).
  (* t ≤ β ≤ t − c with 1 ≤ c ≤ t, and β ≤ m1 is finite *)
  clear - Htk Hβm Htp Hct Hcr Hβt. destruct (Htk ltac:(done)) as [k1 Ek1].
  destruct m1 as [m1 u1]. simpl in Ek1. subst m1.
  destruct t, β, cr1, cr0; simpl in *; lia.
Qed.

Theorem rx_postpone_rejected W Θ Γ Δ F T c : ¬ typed W (Some tt) Θ Γ Δ F pp_main T c.
Proof. intros H. apply typed_skel in H. exact (rx_postpone_skel _ _ _ _ H). Qed.

Corollary rx_postpone_proc_rejected η W T : ¬ ptyped (Some tt) η W ∅ (∅, {[+ pp_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & H & _).
  exact (rx_postpone_rejected _ _ _ _ _ _ _ H).
Qed.

(** ** rx-delegate

      pass = !(f = λ⟨e, x, y⟩. let x = send ⟨e, x⟩ in let ⟨e, y⟩ = recv y in
                              (force f) ⟨e, x, y⟩)
      back = !(f = λ⟨x, y⟩. let ⟨e, x⟩ = recv x in let y = send ⟨e, y⟩ in
                           (force f) ⟨x, y⟩)
      main = let ⟨e, e′⟩ = new in let ⟨x, x′⟩ = new in let ⟨y, y′⟩ = new in
             let ∗ = spawn (λ_. close e′) in
             let ∗ = spawn (λ_. (force back) ⟨x′, y′⟩) in
             (force pass) ⟨e, ⟨x, y⟩⟩

    The thread of close e′ makes the session of e not idle. E-Send ages
    the payload by 1, so pass sends e on x at a payload credit p_x below
    the credit of its parameter e, and back sends the e it received on x′
    at a payload credit p_y below p_x. The two ends of a channel have dual
    sessions with the same payloads, so pass receives e on y at credit p_y
    and passes it to the recursive call, which asks the parameter credit β:
    β ≤ p_y < p_x < β. β is finite, because main passes e from a new
    channel with finite tickets. *)

Definition dl_pass : expr :=
  EBox (Lam (LetP (Var 0) (LetP (Var 0) (ELet (ESend (Pair (Var 3) (Var 1)))
    (LetP (ERecv (Var 1)) (App (EForce (Var 8)) (Pair (Var 1) (Pair (Var 2) (Var 0))))))))).

Definition dl_back : expr :=
  EBox (Lam (LetP (Var 0) (LetP (ERecv (Var 1)) (ELet (ESend (Pair (Var 1) (Var 2)))
    (App (EForce (Var 6)) (Pair (Var 1) (Var 0))))))).

Definition dl_main : expr :=
  let_new (let_new (let_new (LetU (ESpawn (Lam (EClose (Var 7))))
    (LetU (ESpawn (Lam (App (EForce dl_back) (Pair (Var 4) (Var 1)))))
      (App (EForce dl_pass) (Pair (Var 7) (Pair (Var 4) (Var 1)))))))).

(** One let ⟨c, c′⟩ = new of main: the two ends at their types C1, C2. *)
Local Ltac new_block H S m1 m2 C1 C2 Hnew Htk :=
  apply sk_letp_inv in H as (?nDx & ?nDx & ?nDx & ?nAx & ?nAx & ?nTx & ?ncx & ?ncx & ?nHsx & Hn & ?nHax & H & _);
  apply sk_pair_inv in Hn as (?nDx & ?nDx & ?nDx & ?nBx & ?nBx & ?nBx & ?ncx & ?ncx & _ & Hn & _ & _ & Hag & HlA);
  apply sk_new_inv in Hn as (S & m1 & m2 & _ & _ & Htk & _ & HlB);
  apply sk_letu_inv in H as (?nDx & ?nDx & ?nDx & ?nTx & ?ncx & ?ncx & ?nHsx & _ & ?nHax & H & _);
  apply sk_letp_inv in H as (?nDx & ?nDx & ?nDx & C1 & C2 & ?nTx & ?ncx & ?ncx & ?nHsx & Hq & ?nHax & H & _);
  apply sk_var_anc in Hq; climb Hq; apply anc_top in Hq;
  apply skle_prod_inv in HlA as [HlA _];
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HlB (tage_skle _ _ _ Hag)) HlA) Hq) as Hnew;
  clear Hag HlA HlB Hq.

Lemma teq_skel_skle A B : teq A B → skle (skel A) (skel B) ∧ skle (skel B) (skel A).
Proof. intros H. apply teq_skle_both. by apply eqT_skel. Qed.

(** A payload with lowered credits is [skle] below. *)
Lemma crT_skel_skle A : ∀ B, crT A B → skle (skel A) (skel B).
Proof.
  induction A as [|ub lb c A1 IH1 A2 IH2 a|A1 IH1 A2 IH2|A1 IH1 A2 IH2|ub c A1 IH1|s x a m|n A1 IH1
                 |n A1 IH1|k A1 IH1|lb C A1 IH1 a|lb C A1 IH1|A1 IH1];
    intros [|ub' lb' c' B1 B2 a'|B1 B2|B1 B2|ub' c' B1|s' x' a' m'|n' B1|n' B1|k' B1|lb' C' B1 a'|lb' C' B1|B1] H;
    try (by simpl; constructor); try (exact (proj1 (teq_skel_skle _ _ H))); simpl in H; try done.
  - destruct H as (-> & -> & -> & Ha & H1 & H2). simpl. constructor; [apply fle_refl|done| |].
    + exact (proj2 (teq_skel_skle _ _ H1)).
    + exact (proj1 (teq_skel_skle _ _ H2)).
  - destruct H as [H1 H2]. simpl. constructor; auto.
  - destruct H as [H1 H2]. simpl. constructor; auto.
  - destruct H as (-> & Ha & -> & Hs). simpl. constructor; [by apply sequiv_ssub|done].
  - destruct H as (-> & H). simpl. auto.
  - destruct H as (-> & -> & H). simpl. auto.
  - simpl. auto.
Qed.

Lemma dual_seq_snd S m T R : unfoldS S = SSeq (SSnd m T) R → unfoldS (dual S) = SSeq (SRcv m T) (dual R).
Proof. intros H. by rewrite <-dual_unfoldS, H. Qed.

Lemma dual_seq_rcv S m T R : unfoldS S = SSeq (SRcv m T) R → unfoldS (dual S) = SSeq (SSnd m T) (dual R).
Proof. intros H. by rewrite <-dual_unfoldS, H. Qed.

Theorem rx_delegate_skel n Δ T c : ¬ sktyped (Some n) Δ dl_main T c.
Proof.
  intros H. unfold dl_main, let_new, ELet in H. simpl in H.
  new_block H Se me me' E1 E2 HnE HtkE.
  new_block H Sx mx mx' X1 X2 HnX HtkX.
  new_block H Sy my my' Y1 Y2 HnY HtkY.
  apply skle_prod_inv in HnE as [HE1 HE2].
  apply skle_prod_inv in HnX as [HX1 HX2].
  apply skle_prod_inv in HnY as [HY1 HY2].
  (* spawn (λ_. close e′): e is not idle *)
  apply sk_letu_inv in H as (Dqa1 & Dqa2 & Dqa2' & ? & ? & ? & Hsa & Hcl & Haa & H & _).
  apply sk_spawn_inv in Hcl as (? & ? & ? & Hcl).
  apply sk_abs_inv_l in Hcl as (Dqh0 & ? & ? & ? & ? & ? & Hah0 & Hcl & _).
  apply sk_close_inv in Hcl as (S0 & ? & ? & ? & HS0 & Hv0 & _).
  destruct HS0 as [HS0|[? _]]; [|discriminate].
  apply sk_var_anc in Hv0. climb Hv0. apply anc_top in Hv0.
  destruct (skle_sess_inv _ _ _ _ _ _ _ _ (skle_trans _ _ _ HE2 Hv0)) as [HdSe _].
  assert (¬ idle Se) as HSe.
  { intros HI. apply (end_not_idle S0 HS0). apply (idle_ssub _ _ HdSe). by apply idle_dual_iff. }
  (* spawn (λ_. (force back) ⟨x′, y′⟩) *)
  apply sk_letu_inv in H as (Dqb1 & Dqb2 & Dqb2' & ? & ? & ? & Hsb & Hbk & Hab & H & _).
  apply sk_spawn_inv in Hbk as (? & ? & ? & Hbk).
  apply sk_abs_inv_l in Hbk as (Δhb & ? & ? & ? & ? & ? & Hahb & Hbk & _).
  apply sk_app_inv in Hbk as (Dqg1 & Dqg2 & Dqg2' & cgb & TargB & UrB & arB & cg1 & cg2 & Hsg & HfB & HagB & HpB & _ & _).
  apply sk_force_inv in HfB as (cbB' & UB' & cfB & HboxB & HlRB).
  assert (sktyped (Some n) Dqg1 dl_back (TBox None cbB' UB') cfB) as HboxB' by exact HboxB.
  clear HboxB. unfold dl_back, ELet in HboxB'. simpl in HboxB'.
  destruct (sk_box_body _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) HboxB' _ _ (skle_refl _))
    as (_ & ΓbB & ρB & cbB & UB & ssB & HbodyB & _ & HbxB & _ & _). clear HboxB'.
  simpl in HbodyB.
  pose proof (skle_trans _ _ _ (teq_skle _ _ HbxB) HlRB) as HcallB.
  destruct (skle_lcore _ _ HcallB _ _ _ _ _ _ eq_refl) as (AB & τB & ? & ? & ? & ? & ? & _ & HltB & HTAB).
  apply sk_pair_inv in HpB as (Dqh1 & Dqh2 & Dqh2' & Q1 & Q1' & Q2 & ch1 & ch2 & Hsh & Hvx & Hah & Hvy & HagQ & HlQ).
  apply sk_var_anc in Hvx. climb Hvx. apply anc_top in Hvx.
  apply sk_var_anc in Hvy. climb Hvy. apply anc_top in Hvy.
  destruct (sk_abs_inv _ _ _ _ _ HbodyB (λ ss, sinsts_tt_some _ ss) _ HltB ltac:(by intros []))
    as (ΔhB & PB & ? & ? & ? & ? & HahB & Hbb & HlUB). clear HbodyB.
  apply skle_arr_l in HlUB as (? & PB' & ? & ? & HUB & _ & _ & HPB & _).
  injection HUB as _ _ _ HPB'0 _ _. subst PB'.
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HlQ HTAB) HPB) as HQP.
  apply skle_prod_l in HQP as (PB1 & PB2 & -> & HPB1 & HPB2).
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HX2 Hvx) (tage_skle _ _ _ HagQ)) HPB1) as Hx'.
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HY2 Hvy) HPB2) as Hy'.
  clear HPB1 HPB2.
  apply skle_sess_l in Hx' as (sB1 & ? & -> & HsB1 & _).
  apply skle_sess_l in Hy' as (sB2 & ? & -> & HsB2 & _).
  (* the body of back: λ⟨x, y⟩. let ⟨e, x⟩ = recv x in send ⟨e, y⟩ … *)
  apply sk_letp_inv in Hbb as (Dqk1 & Dqk2 & Dqk2' & K1 & K2 & ? & ? & ? & Hsk & Hvk & Hak & Hbb & _).
  apply sk_var_anc in Hvk. climb Hvk. apply anc_top in Hvk.
  apply skle_prod_inv in Hvk as [HK1 HK2].
  apply skle_sess_l in HK1 as (sK1 & ? & -> & HsK1 & _).
  apply skle_sess_l in HK2 as (sK2 & ? & -> & HsK2 & _).
  apply sk_letp_inv in Hbb as (Dqr1 & Dqr2 & Dqr2' & V1 & V2 & ? & ? & ? & Hsr & Hr & Har & Hbb & _).
  apply sk_recv_inv in Hr as (S0b & mb & Tpay & ? & ? & ? & ? & HSb & Hrv & HlRv & _).
  apply sk_var_anc in Hrv. climb Hrv. apply anc_top in Hrv.
  apply skle_sess_inv in Hrv as [HsKb _].
  apply skle_prod_inv in HlRv as [HTpay _].
  apply sk_letp_inv in Hbb as (Dqs1 & Dqs2 & Dqs2' & ? & ? & ? & ? & ? & Hss1 & Hsd & Has1 & _ & _).
  apply sk_pair_inv in Hsd as (Dqs3 & Dqs4 & Dqs4' & ? & ? & ? & ? & ? & Hss3 & Hsd & _ & _ & _ & _).
  apply sk_send_inv in Hsd as (S0q & mq & Qpay & ? & ? & ? & Tpb & Tpb' & ? & HSq & Hsp & HagTb & HlTb & _ & _).
  apply sk_pair_inv in Hsp as (Dqt1 & Dqt2 & Dqt2' & Z1 & Z1' & Z2 & ? & ? & Hst & Hve & Hat & Hvq & HagZ & HlZ).
  apply sk_var_anc in Hve. climb Hve. apply anc_top in Hve.
  apply sk_var_anc in Hvq. climb Hvq. apply anc_top in Hvq.
  apply skle_prod_inv in HlZ as [HZ1 HZ2].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HTpay Hve) (tage_skle _ _ _ HagZ)) HZ1) as HTb.
  pose proof (skle_sess_inv _ _ _ _ _ _ _ _ (skle_trans _ _ _ Hvq HZ2)) as Hq'.
  (* (force pass) ⟨e, ⟨x, y⟩⟩ *)
  apply sk_app_inv in H as (Dqc1 & Dqc2 & Dqc2' & cf & Targ & Ur & ar & cc1 & cc2 & Hsc & Hf & Hac & Hp & _ & _).
  apply sk_force_inv in Hf as (cb' & U' & cfo & Hbox & HlR).
  assert (sktyped (Some n) Dqc1 dl_pass (TBox None cb' U') cfo) as Hbox' by exact Hbox.
  clear Hbox. unfold dl_pass, ELet in Hbox'. simpl in Hbox'.
  destruct (sk_box_body _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) Hbox' _ _ (skle_refl _))
    as (_ & Γb & ρ & cb & U & ss & Hbody & _ & Hbx & _ & Hslf). clear Hbox'.
  simpl in Hbody.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx) HlR) as Hcall.
  destruct (skle_lcore _ _ Hcall _ _ _ _ _ _ eq_refl) as (Am & τm & ? & ? & ? & ? & ? & HAm & Hlt & HTA).
  apply lcore_sinst_inv in HAm as (A0 & τ0 & HA0 & ->). rewrite sinst_ty_sinst in Hlt, HTA.
  apply sk_pair_inv in Hp as (Dqd1 & Dqd2 & Dqd2' & Ge & Ge' & G2 & ? & ? & Hsd & Hve' & Had & Hp & HagG & HlG).
  apply sk_var_anc in Hve'. climb Hve'. apply anc_top in Hve'.
  apply sk_pair_inv in Hp as (Dqe1 & Dqe2 & Dqe2' & Gx & Gx' & Gy & ? & ? & Hse & Hvx2 & Hae & Hvy2 & HagGx & HlG2).
  apply sk_var_anc in Hvx2. climb Hvx2. apply anc_top in Hvx2.
  apply sk_var_anc in Hvy2. climb Hvy2. apply anc_top in Hvy2.
  destruct (sk_abs_inv _ _ _ _ _ Hbody (λ ss, sinsts_tt_some _ ss) _ Hlt ltac:(by intros []))
    as (Δh & P & ? & ? & ? & ? & Hah' & Hb & HlU). clear Hbody.
  apply skle_arr_l in HlU as (c' & P' & U1' & a' & HU & _ & _ & HPP & _).
  injection HU as _ _ _ HP'0 _ _. subst P'.
  pose proof (skle_trans _ _ _ HlG HTA) as HGP'.
  apply skle_prod_l in HGP' as (P1' & P23' & HP'eq & HP1' & HP23').
  rewrite HP'eq in HPP.
  apply skle_prod_l in HPP as (P1 & P23 & -> & HPP1 & HPP23).
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HE1 Hve') (tage_skle _ _ _ HagG)) HP1') as He1.
  apply skle_sess_l in He1 as (sP1' & β & -> & HsP1' & Hβme).
  apply skle_sess_l in HPP1 as (sP1 & pe & -> & HsP1 & Hpeβ).
  pose proof (skle_trans _ _ _ HlG2 (skle_trans _ _ _ HP23' HPP23)) as HG23.
  apply skle_prod_l in HG23 as (P2 & P3 & -> & HP2 & HP3).
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HX1 Hvx2) (tage_skle _ _ _ HagGx)) HP2) as Hx2.
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HY1 Hvy2) HP3) as Hy2.
  clear HP2 HP3.
  apply skle_sess_l in Hx2 as (sP2 & ? & -> & HsP2 & _).
  apply skle_sess_l in Hy2 as (sP3 & ? & -> & HsP3 & _).
  apply sinst_inv_prod in HP'eq as (Ap01 & Ap02 & -> & HA01 & _).
  symmetry in HA01. apply sinst_inv_sess in HA01 as (s0 & -> & _).
  (* the body of pass: λ⟨e, ⟨x, y⟩⟩ *)
  apply sk_letp_inv in Hb as (Dq1 & Dq2 & Dq2' & T1 & T23 & ? & ? & ? & Hs1 & Hv & Ha1 & Hb & _).
  apply sk_var_anc in Hv. climb Hv. apply anc_top in Hv.
  apply skle_prod_inv in Hv as [HT1 HT23].
  apply skle_sess_l in HT1 as (sT1 & t1 & -> & HsT1 & Ht1).
  apply sk_letp_inv in Hb as (Dq3 & Dq4 & Dq4' & W1 & W2 & ? & ? & ? & Hs3 & Hv & Ha3 & Hb & _).
  apply sk_var_anc in Hv. climb Hv. apply anc_top in Hv.
  destruct (skle_prod_inv _ _ _ _ (skle_trans _ _ _ HT23 Hv)) as [HW1 HW2].
  apply skle_sess_l in HW1 as (sW1 & ? & -> & HsW1 & _).
  apply skle_sess_l in HW2 as (sW2 & ? & -> & HsW2 & _).
  (* let x = send ⟨e, x⟩ *)
  apply sk_letp_inv in Hb as (Dq5 & Dq6 & Dq6' & ? & ? & ? & ? & ? & Hs5 & Hsd' & Ha5 & Hb & _).
  apply sk_pair_inv in Hsd' as (Dq7 & Dq8 & Dq8' & ? & ? & ? & ? & ? & Hs7 & Hsd' & _ & _ & _ & _).
  apply sk_send_inv in Hsd' as (S0x & mx0 & Tpx & ? & ? & ? & Tp & Tp' & ? & HSx & Hsp & HagTp & HlTp & _ & _).
  apply sk_pair_inv in Hsp as (Dq9 & Dq10 & Dq10' & Ze & Ze' & Zx & ? & ? & Hs9 & Hve2 & Ha9 & Hvx3 & HagZe & HlZe).
  apply sk_var_anc in Hve2. climb Hve2. apply anc_top in Hve2.
  apply sk_var_anc in Hvx3. climb Hvx3. apply anc_top in Hvx3.
  apply skle_prod_inv in HlZe as [HZe HZx].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ Hve2 (tage_skle _ _ _ HagZe)) HZe) as HTp.
  apply skle_sess_l in HTp as (sTp & tp & -> & HsTp & Htp).
  destruct (skle_sess_inv _ _ _ _ _ _ _ _ (skle_trans _ _ _ Hvx3 HZx)) as [HsX0 _].
  (* let ⟨e, y⟩ = recv y *)
  apply sk_letu_inv in Hb as (Dq11 & Dq12 & Dq12' & ? & ? & ? & Hs11 & _ & Ha11 & Hb & _).
  apply sk_letp_inv in Hb as (Dq13 & Dq14 & Dq14' & J1 & J2 & ? & ? & ? & Hs13 & Hry & Ha13 & Hb & _).
  apply sk_recv_inv in Hry as (S0y & my0 & Qy & ? & ? & ? & ? & HSy & Hry & HlRy & _).
  apply sk_var_anc in Hry. climb Hry. apply anc_top in Hry.
  apply skle_sess_inv in Hry as [HsY0 _].
  apply skle_prod_inv in HlRy as [HQy _].
  (* (force f) ⟨e, x, y⟩ *)
  apply sk_app_inv in Hb as (Dq15 & Dq16 & Dq16' & ? & Targ3 & ? & ? & ? & ? & Hs15 & Hf3 & Ha15 & Hp3 & _ & _).
  apply sk_force_inv in Hf3 as (cb3 & U3 & ? & Hfv & HlR3).
  apply sk_var_anc in Hfv. climb Hfv. apply Hslf in Hfv as (?Tf & ?cf & ?cS & _ & HBf & _ & _ & Hfv).
  destruct (callbox_gen _ _ _ Hfv) as (?cS & ?UB & ss3 & HBf' & _ & Hbx3).
  rewrite HBf in HBf'. injection HBf' as <- <-.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx3) HlR3) as Hcall3.
  destruct (skle_lcore _ _ Hcall3 _ _ _ _ _ _ eq_refl) as (Ac & τc & _ & _ & _ & _ & _ & HAc & _ & HTc).
  apply lcore_sinst_inv in HAc as (A0' & τ3 & HA0' & ->). rewrite HA0 in HA0'. injection HA0' as <-.
  rewrite sinst_ty_sinst in HTc. simpl in HTc.
  apply sk_pair_inv in Hp3 as (Dq17 & Dq18 & Dq18' & G1 & G1' & ? & ? & ? & Hs17 & Hvg & Ha17 & _ & HagG1 & HlG1).
  apply sk_var_anc in Hvg. climb Hvg. apply anc_top in Hvg.
  pose proof (skle_trans _ _ _ HlG1 HTc) as HlGc.
  apply skle_prod_inv in HlGc as [HlG1' _].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HQy Hvg)
    (tage_skle _ _ _ HagG1)) HlG1') as HQβ.
  (* e is not idle in pass and in back *)
  assert (¬ idle sTp) as HnTp.
  { intros HI. apply HSe. apply (idle_ssub _ _ HsP1'), (idle_ssub _ _ HsP1), (idle_ssub _ _ HsT1).
    by apply (idle_ssub _ _ HsTp). }
  apply tage_sess_nonidle in HagTp as [H1tp ->]; [|done].
  apply skle_sess_l in HlTp as (spx & px & HTpx & HsTpx & Hpx).
  (* the payload on x: p_x in pass and in back *)
  assert (ssub Sx S0x) as HSxX.
  { eapply ssub_trans; [exact HsP2|]. eapply ssub_trans; [exact HsW1|exact HsX0]. }
  destruct (ssub_unfold_snd' _ _ _ _ _ HSxX HSx) as (Tx' & Rx' & HSxu & HTx').
  assert (ssub (dual Sx) S0b) as HSxB.
  { eapply ssub_trans; [exact HsB1|]. eapply ssub_trans; [exact HsK1|exact HsKb]. }
  destruct (ssub_unfold_rcv' _ _ _ _ _ HSxB HSb) as (Tx'' & Rx'' & HSxu' & HTx'').
  rewrite (dual_seq_snd _ _ _ _ HSxu) in HSxu'. injection HSxu' as <- <-.
  pose proof (crT_skel_skle _ _ (crT_trans _ _ _ HTx' HTx'')) as Hpxb.
  rewrite HTpx in Hpxb.
  pose proof (skle_trans _ _ _ Hpxb HTb) as HTb'.
  apply skle_sess_l in HTb' as (sTb & tb & -> & HsTb & Htb).
  assert (¬ idle sTb) as HnTb.
  { intros HI. apply HnTp. apply (idle_ssub _ _ HsTpx). by apply (idle_ssub _ _ HsTb). }
  apply tage_sess_nonidle in HagTb as [H1tb ->]; [|done].
  (* the payload on y: p_y in back and in pass *)
  assert (ssub Sy S0y) as HSyY.
  { eapply ssub_trans; [exact HsP3|]. eapply ssub_trans; [exact HsW2|exact HsY0]. }
  destruct (ssub_unfold_rcv' _ _ _ _ _ HSyY HSy) as (Qy' & Ry' & HSyu & HQy1).
  assert (ssub (dual Sy) S0q) as HSyB.
  { eapply ssub_trans; [exact HsB2|]. eapply ssub_trans; [exact HsK2|exact (proj1 Hq')]. }
  destruct (ssub_unfold_snd' _ _ _ _ _ HSyB HSq) as (Qy'' & Ry'' & HSyu' & HQy2).
  rewrite (dual_seq_rcv _ _ _ _ HSyu) in HSyu'. injection HSyu' as <- <-.
  pose proof (crT_skel_skle _ _ (crT_trans _ _ _ HQy2 HQy1)) as Hqb.
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ HlTb Hqb) HQβ) as Hq.
  apply skle_sess_inv in Hq as (_ & Hβtb & _).
  (* β ≤ t_b − 1 ≤ p_x − 1 ≤ t_p − 2 ≤ t_1 − 2 ≤ p_e − 2 ≤ β − 2, β ≤ me finite *)
  clear - HtkE Hβme Hpeβ Ht1 Htp H1tp Hpx Htb H1tb Hβtb.
  destruct (HtkE ltac:(done)) as [k1 Ek1]. destruct me as [me ue]. simpl in Ek1. subst me.
  destruct β, pe, t1, tp, px, tb; simpl in *; lia.
Qed.

Theorem rx_delegate_rejected W Θ Γ Δ F T c : ¬ typed W (Some tt) Θ Γ Δ F dl_main T c.
Proof. intros H. apply typed_skel in H. exact (rx_delegate_skel _ _ _ _ H). Qed.

Corollary rx_delegate_proc_rejected η W T : ¬ ptyped (Some tt) η W ∅ (∅, {[+ dl_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & H & _).
  exact (rx_delegate_rejected _ _ _ _ _ _ _ H).
Qed.

(** ** guard-pos, a loop that holds an end

      main = let ⟨a, a′⟩ = new in let ∗ = spawn (λ_. close a′) in
             (force spawn_loop) a

    with spawn_loop = !(f = λc. spawn (λ_. (force f) c)) of
    examples/GuardEx.v. The thread of close a′ makes the session of a not
    idle. The child of each round holds c while the force runs, so aging
    asks the cost of the force, at least 1, below the credit of c and
    lowers it by that cost. The recursive call passes c where the
    parameter asks its old credit, which is finite, because main passes a
    from a new channel with finite tickets. [spawn_loop_rejected] is the
    aging step alone. *)

Definition gp_main : expr :=
  let_new (LetU (ESpawn (Lam (EClose (Var 1)))) (App (EForce spawn_loop) (Var 1))).

Lemma sk_force_cost N Δ e T c : sktyped N Δ (EForce e) T c →
  ∃ cb U c0, sktyped N Δ e (TBox None cb U) c0 ∧ skle U T ∧ fle (fadd c0 (fadd (Some 1) cb)) c.
Proof.
  remember (EForce e) as e0 eqn:He. induction 1; try discriminate.
  - injection He as <-. do 3 eexists. split_and!; [done|apply skle_refl|apply fle_refl].
  - destruct (IHsktyped He) as (cb & U & cz & Hr). do 3 eexists. destruct_and! Hr.
    split_and!; [done|by eapply skle_trans|by eapply fle_trans].
  - exfalso; subst; match goal with H : Is_true (is_abs _) |- _ => exact H end.
  - exfalso; subst; match goal with H : Is_true (is_abs _) |- _ => exact H end.
Qed.

Theorem gp_main_skel n Δ T c : ¬ sktyped (Some n) Δ gp_main T c.
Proof.
  intros H. unfold gp_main, let_new, ELet in H. simpl in H.
  (* let ⟨a, a′⟩ = new *)
  apply sk_letp_inv in H as (Δ3 & Δ4 & Δ4' & A1 & A2 & T4 & c3 & c4 & Hs3 & Hn & Ha3 & H & _).
  apply sk_pair_inv in Hn as (Δ5 & Δ6 & Δ6' & B1 & B1' & B2 & c5 & c6 & _ & Hn & _ & _ & Hag & HlA).
  apply sk_new_inv in Hn as (S1 & m1 & m2 & _ & _ & Htk & _ & HlB).
  apply sk_letu_inv in H as (Δ7 & Δ8 & Δ8' & T5 & c7 & c8 & Hs7 & _ & Ha7 & H & _).
  apply sk_letp_inv in H as (Δ9 & Δ10 & Δ10' & C1 & C2 & T6 & c9 & c10 & Hs9 & Hq & Ha9 & H & _).
  apply sk_var_anc in Hq. climb Hq. apply anc_top in Hq.
  apply skle_prod_inv in HlA as [HlA _].
  pose proof (skle_trans _ _ _ (skle_trans _ _ _ (skle_trans _ _ _ HlB (tage_skle _ _ _ Hag)) HlA) Hq) as Hnew.
  apply skle_prod_inv in Hnew as [HC1 HC2].
  (* spawn (λ_. close a′) *)
  apply sk_letu_inv in H as (Δb1 & Δb2 & Δb2' & Tb & cb1 & cb2 & Hsb & Hsp & Hab & H & _).
  apply sk_spawn_inv in Hsp as (? & ? & ? & Hsp).
  apply sk_abs_inv_l in Hsp as (Δh0 & Tu & Uu & cu & au & ? & Hah0 & Hsp & _).
  apply sk_close_inv in Hsp as (S0 & a0 & mS0 & c0' & HS0 & Hv0 & _).
  destruct HS0 as [HS0|[? _]]; [|discriminate].
  apply sk_var_anc in Hv0. climb Hv0. apply anc_top in Hv0.
  (* a is not idle *)
  destruct (skle_sess_inv _ _ _ _ _ _ _ _ (skle_trans _ _ _ HC2 Hv0)) as [HdS1 _].
  assert (¬ idle S1) as HS1.
  { intros HI. apply (end_not_idle S0 HS0). apply (idle_ssub _ _ HdS1). by apply idle_dual_iff. }
  (* (force spawn_loop) a *)
  apply sk_app_inv in H as (Δc1 & Δc2 & Δc2' & cf & Targ & Ur & ar & cc1 & cc2 & Hsc & Hf & Hac & Hp & _ & _).
  apply sk_force_inv in Hf as (cb' & U' & cfo & Hbox & HlR).
  destruct (sk_box_body _ _ _ _ _ (λ ss, sinsts_tt_some _ ss) Hbox _ _ (skle_refl _))
    as (_ & Γb & ρ & cb & U & ss & Hbody & _ & Hbx & _ & Hslf).
  simpl in Hbody.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx) HlR) as Hcall.
  destruct (skle_lcore _ _ Hcall _ _ _ _ _ _ eq_refl) as (Am & τm & ? & ? & ? & ? & ? & HAm & Hlt & HTA).
  apply lcore_sinst_inv in HAm as (A0 & τ0 & HA0 & ->). rewrite sinst_ty_sinst in Hlt, HTA.
  apply sk_var_anc in Hp. climb Hp. apply anc_top in Hp.
  pose proof (skle_trans _ _ _ HC1 (skle_trans _ _ _ Hp HTA)) as HmR.
  apply skle_sess_l in HmR as (sR & β & HS & HsR & Hβm).
  apply sinst_inv_sess in HS as (s0 & -> & ->).
  (* the body of spawn_loop at the instance of main *)
  destruct (sk_abs_inv _ _ _ _ _ Hbody (λ ss, sinsts_tt_some _ ss) _ Hlt ltac:(by intros []))
    as (Δh & P & Ui & ci & a & ah & Hah & Hb & HlU). clear Hbody.
  apply skle_arr_l in HlU as (c' & P' & U1' & a' & HU & _ & _ & HPP & _).
  injection HU as _ _ _ HP'0 _ _. subst P'. simpl in HPP.
  apply skle_sess_l in HPP as (sP & p & -> & HsP & Hpβ).
  assert (¬ idle sP) as HsPi.
  { intros HI. apply HS1. apply (idle_ssub _ _ HsR). by apply (idle_ssub _ _ HsP). }
  (* spawn (λ_. (force f) c): the closure ages c, and the force ages it again *)
  apply sk_spawn_inv in Hb as (? & ? & ? & Hb).
  apply sk_abs_inv_l in Hb as (Δh1 & Tu1 & Uu1 & cu1 & ? & au1 & Hah1 & Hb & _).
  destruct (lage_lin _ _ _ 0 _ Hah1 eq_refl) as (X1 & HX1 & HagX1).
  apply tage_sess_nonidle in HagX1 as [Hau1 ->]; [|done].
  apply sk_app_inv in Hb as (Δe1 & Δe2 & Δe2' & cs & Targ2 & Ur2 & a2 & ce1 & ce2 & Hse & Hf2 & Hae & Hp2 & _ & _).
  destruct (pass_r _ (Some Tu1 :: Δh1) _ _ _ _ _ _ _ 1 (TSess sP pd (fsub p au1) m1) Hse Hf2 eq_refl Hae HX1 (λ HF : False, HF))
    as (X' & HX' & HagX).
  apply tage_sess_nonidle in HagX as [Hce ->]; [|done].
  apply sk_force_cost in Hf2 as (cb3 & U3 & cf2 & Hfv & HlR2 & Hcf).
  apply sk_var_anc in Hfv. climb Hfv. apply Hslf in Hfv as (?Tf & ?cf & ?cS & _ & HBf & _ & _ & Hfv).
  destruct (callbox_gen _ _ _ Hfv) as (?cS & ?UB & ss2 & HBf' & _ & Hbx2).
  rewrite HBf in HBf'. injection HBf' as <- <-.
  pose proof (skle_trans _ _ _ (teq_skle _ _ Hbx2) HlR2) as Hcall2.
  destruct (skle_lcore _ _ Hcall2 _ _ _ _ _ _ eq_refl) as (Ac & τc & _ & _ & _ & _ & _ & HAc & _ & HTc).
  apply lcore_sinst_inv in HAc as (A0' & τ3 & HA0' & ->). rewrite HA0 in HA0'. injection HA0' as <-.
  rewrite sinst_ty_sinst in HTc. simpl in HTc.
  apply sk_var_inv in Hp2 as (X0 & HX0 & HlX). rewrite HX' in HX0. injection HX0 as <-.
  pose proof (skle_trans _ _ _ HlX HTc) as Hself.
  apply skle_sess_inv in Hself as (_ & Hβt & _).
  (* β ≤ p − au1 − ce1 with 1 ≤ ce1, p ≤ β and β ≤ m1 finite *)
  clear - Htk Hβm Hpβ Hau1 Hce Hcf Hβt. destruct (Htk ltac:(done)) as [k1 Ek1].
  destruct m1 as [m1 u1]. simpl in Ek1. subst m1.
  repeat match goal with x : fuel |- _ => destruct x end; simpl in *; lia.
Qed.

Theorem guard_pos_rejected W Θ Γ Δ F T c : ¬ typed W (Some tt) Θ Γ Δ F gp_main T c.
Proof. intros H. apply typed_skel in H. exact (gp_main_skel _ _ _ _ H). Qed.

Corollary guard_pos_proc_rejected η W T : ¬ ptyped (Some tt) η W ∅ (∅, {[+ gp_main +]}) T.
Proof.
  intros H. apply ptyped_one in H as (ΘB & c & _ & _ & _ & _ & _ & _ & _ & H & _).
  exact (guard_pos_rejected _ _ _ _ _ _ _ H).
Qed.
