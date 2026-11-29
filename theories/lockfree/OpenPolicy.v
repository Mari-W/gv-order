(** * The generic policy and P along open runs (P_LF v2, stage 3)

    A component in P at every level has a causal, total and valid policy
    ([pgen_ok], excluded middle and functional choice): after a τ step or
    a send it offers every world and interface that keep P at every
    level. Totality fixes one witness for every level by [exist_prop].
    Every open run that follows a valid policy from P stays in P
    ([orun_P]): a τ step and a send keep P by validity, every other offer
    by its Q clause, a receive at the input the run reads. *)

From GV Require Import relation.ExProp relation.MClosure relation.MPClosure.
From GV Require Export lockfree.OpenRun.

Section gen.
  Context (κ : ctable) (N : fuel) (T : ty).

  Definition pgen : policy := λ k ρ w Ψ',
    wext (or_W ρ k) w ∧ (∀ n, Pm κ (Some N) n w Ψ' T (erase (or_q ρ (S k)))) ∧
    ((∃ ev, or_l ρ k = Some ev ∧ itstep (or_q ρ k) ev (or_q ρ (S k)) ∧
        ctau (Some N) (or_q ρ k).1 ev (or_Ψ ρ k) Ψ') ∨
     (∃ i o v, or_l ρ k = Some (EvOffer i (SSend o v)) ∧ istep (or_q ρ k) (EvOffer i (SSend o v)) (or_q ρ (S k)) ∧
        ooffer κ N (or_q ρ k).1 (SSend o v) (or_Ψ ρ k) (or_W ρ k) Ψ' w ∅)).

  Lemma pgen_causal : pcausal pgen.
  Proof.
    intros k ρ ρ' w Ψ' (Hq & Hl & HΨ & HW & _) H. unfold pgen in *.
    rewrite <-(HW k (le_n k)), <-(Hq (S k) (le_n _)), <-(Hq k ltac:(lia)), <-(Hl k (le_n k)), <-(HΨ k (le_n k)).
    exact H.
  Qed.

  Lemma pgen_valid : pvalid κ N T pgen.
  Proof. intros k ρ w Ψ' _ (H1 & H2 & _) _. by split. Qed.

  Section choice.
    Context (EM : excluded_middle) (FC : functional_choice).

    (** A τ step of a component in P at every level reaches P at every
        level, at one world and one interface. *)
    Lemma pm_tau_all W Ψ q ev q' :
      (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → itstep q ev q' → (erase q').1 ## chans_of (mproj Ψ) →
      ∃ W' Ψ', wext W W' ∧ ctau (Some N) q.1 ev Ψ Ψ' ∧ ∀ n, Pm κ (Some N) n W' Ψ' T (erase q').
    Proof.
      intros HP [Hst Hτ] Hd.
      destruct (exist_prop EM FC (world * menv)%type
        (λ x n, wext W x.1 ∧ ctau (Some N) q.1 ev Ψ x.2 ∧ Pm κ (Some N) n x.1 x.2 T (erase q'))) as [[W' Ψ'] H].
      - intros x a b Hab (H1 & H2 & H3). split; [done|]. split; [done|]. by eapply Pm_down.
      - intros n. set (L := osucc (oadd n (ev_cost κ ev))).
        destruct (Pm_clauses κ (Some N) L W Ψ T (erase q) I (HP L) W (wext_refl _)) as (_ & _ & Ht & _).
        destruct (Ht q ev q' eq_refl Hst Hτ Hd) as (W' & Ψ' & HW' & Hc & A).
        exists (W', Ψ'). split; [done|]. split; [done|]. simpl.
        destruct (decide (ev_cost κ ev = 0)) as [E|E].
        + eapply Pm_down; [|exact (proj1 A E)]. unfold L. rewrite E, oadd_0. apply olt_ole, olt_succ.
        + apply (proj2 A E). apply olt_ole, olt_succ.
      - exists W', Ψ'. split; [apply (H ozero)|]. split; [apply (H ozero)|]. intros n. apply H.
    Qed.

    (** A send of a component in P at every level: one interface after
        the send and one payload environment, the payload in V and the
        rest in P at every level. *)
    Lemma pm_send_all W Ψ q i o v q' :
      (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i (SSend o v)) q' →
      ∃ Ψ', ooffer κ N q.1 (SSend o v) Ψ W Ψ' W ∅ ∧ ∀ n, Pm κ (Some N) n W Ψ' T (erase q').
    Proof.
      intros HP Hst.
      set (Pw := λ (x : menv * menv) (n : Ix), ∃ S0 x0 fm m U S Ψv Ψr Θe Σe Ψe,
        Ψ !! o = Some ((S0, x0), fm) ∧ unfoldS S0 = SSeq (SSnd m U) S ∧
        Ψv ##ₘ Ψr ∧ delete o Ψ = Ψv ∪ Ψr ∧
        (∀ o', o' ∈ dom Θe ↔ o' ∈ fends v ∧ ech o' ∈ q.1) ∧ send_split (mproj Ψ) Σe Θe ∧
        mproj x.2 = mproj Ψv ∪ Θe ∧ mproj Ψe = Σe ∧
        cnt (Some N) (λ N, mhop Ψv x.2 ∧ mext N Θe x.2 Ψe ∧ mwf x.2 ∧ mwf Ψe) ∧
        Vm κ (Some N) n W x.2 (payload_at m U x0) v ∧
        x.1 = <[o := ((S, pt_shift 1 x0), (fm.2, fm.2))]> (Ψr ∪ Ψe) ∧
        Pm κ (Some N) n W x.1 T (erase q')).
      destruct (exist_prop EM FC (menv * menv)%type Pw) as [[Ψ' Ψout] H].
      - intros x a b Hab (S0 & x0 & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
        exists S0, x0, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψe.
        do 9 (split; [done|]). split; [by eapply Vm_down|]. split; [done|]. by eapply Pm_down.
      - intros n. destruct (decide (c_give κ = 0)) as [E|E].
        + set (L := osucc n).
          destruct (Pm_clauses κ (Some N) L W Ψ T (erase q) I (HP L) W (wext_refl _)) as (_ & _ & _ & Hs & _).
          destruct (Hs q i o v q' eq_refl Hst)
            as (S0 & x0 & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
          exists (<[o := ((S, pt_shift 1 x0), (fm.2, fm.2))]> (Ψr ∪ Ψe), Ψout).
          exists S0, x0, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψe. simpl.
          do 9 (split; [done|]). split; [eapply Vm_down; [|exact (proj1 A10 E)]; apply olt_ole, olt_succ|].
          split; [done|]. eapply Pm_down; [|exact (proj1 A11 E)]. apply olt_ole, olt_succ.
        + set (L := oadd n (c_give κ)).
          assert (olt n L) as HnL by exact (oadd_lt n _ L E (ole_refl _)).
          destruct (Pm_clauses κ (Some N) L W Ψ T (erase q) (ole_trans_lt ozero n L I HnL) (HP L) W (wext_refl _))
            as (_ & _ & _ & Hs & _).
          destruct (Hs q i o v q' eq_refl Hst)
            as (S0 & x0 & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
          exists (<[o := ((S, pt_shift 1 x0), (fm.2, fm.2))]> (Ψr ∪ Ψe), Ψout).
          exists S0, x0, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψe. simpl.
          do 9 (split; [done|]). split; [apply (proj2 A10 E n HnL); left; apply ole_refl|].
          split; [done|]. apply (proj2 A11 E n). apply ole_refl.
      - destruct (H ozero) as (S0 & x0 & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
        exists Ψ'. split.
        + split; [done|]. split; [done|].
          exists S0, x0, fm, m, U, S, Ψv, Ψr, Θe, Σe, Ψout, Ψe. simpl in *.
          do 9 (split; [done|]). split; [|done].
          intros j. destruct (H j) as (S0' & x0' & fm' & m' & U' & S' & ? & ? & ? & ? & ? & B1 & B2 & _ & _ & _ & _ & _ & _ & _ & B10 & _).
          rewrite A1 in B1. injection B1 as E1 E2 E3. subst. rewrite A2 in B2. injection B2 as E1 E2 E3. subst. exact B10.
        + intros n. destruct (H n) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B). exact B.
    Qed.

    Lemma pgen_total : ptotal κ N T pgen.
    Proof.
      intros k ρ HP. split.
      - intros ev Hl Hst Hd. destruct (pm_tau_all _ _ _ _ _ HP Hst Hd) as (W' & Ψ' & HW & Hc & HP').
        exists W', Ψ'. split; [done|]. split; [done|]. split; [done|]. left. by exists ev.
      - intros i o v Hl Hst. destruct (pm_send_all _ _ _ _ _ _ _ HP Hst) as (Ψ' & Ho & HP').
        destruct (ooffer_ooffer_x κ N _ _ _ _ _ _ _ Ho) as [X' HoX].
        exists Ψ', X'. split; [done|]. split; [apply wext_refl|]. split; [done|]. right. by exists i, o, v.
    Qed.

    Theorem pgen_ok : pcausal pgen ∧ ptotal κ N T pgen ∧ pvalid κ N T pgen.
    Proof. split; [apply pgen_causal|split; [apply pgen_total|apply pgen_valid]]. Qed.
  End choice.
End gen.

(** ** P along an open run *)

Section along.
  Context (κ : ctable) (N : fuel) (T : ty).

  Local Lemma union_empty_cfg (q : config) : (q.1 ∪ ∅, q.2) = q.
  Proof. destruct q as [C M]. simpl. by rewrite (right_id_L ∅ (∪)). Qed.

  Local Lemma del2_lookup (Ψ : menv) o1 o2 o :
    delete o1 (delete o2 Ψ) !! o = if decide (o = o1 ∨ o = o2) then None else Ψ !! o.
  Proof.
    destruct (decide (o = o1 ∨ o = o2)) as [[->| ->]|H].
    - by rewrite lookup_delete_eq.
    - destruct (decide (o2 = o1)) as [->|Hne]; [by rewrite lookup_delete_eq|].
      rewrite lookup_delete_ne by done. by rewrite lookup_delete_eq.
    - rewrite !lookup_delete_ne; [done|naive_solver..].
  Qed.

  Local Lemma del2_eq (Ψ : menv) o1 o2 o1' o2' : ({[o1]} ∪ {[o2]} : gset cend) = {[o1']} ∪ {[o2']} →
    delete o1 (delete o2 Ψ) = delete o1' (delete o2' Ψ).
  Proof.
    intros E. apply map_eq. intros o. rewrite !del2_lookup.
    assert (o ∈ ({[o1]} ∪ {[o2]} : gset cend) ↔ o ∈ ({[o1']} ∪ {[o2']} : gset cend)) as H by (by rewrite E).
    rewrite !elem_of_union, !elem_of_singleton in H.
    repeat case_decide; naive_solver.
  Qed.

  Local Lemma mcp_all c W Ψ p' :
    (∀ L, olt ozero L → mat_cost_P L c (Pm κ (Some N)) (Pm κ (Some N) L) W Ψ T p') →
    ∀ n, Pm κ (Some N) n W Ψ T p'.
  Proof.
    intros H n. destruct (decide (c = 0)) as [->|Hc].
    - destruct (H (osucc n) I) as [H1 _]. eapply Pm_down; [|exact (H1 eq_refl)]. apply olt_ole, olt_succ.
    - assert (olt n (oadd n c)) as Hn by exact (oadd_lt n c _ Hc (ole_refl _)).
      destruct (H (oadd n c) (ole_trans_lt ozero n _ I Hn)) as [_ H2]. apply (H2 Hc). apply ole_refl.
  Qed.

  (** An open run that follows a valid policy from P stays in P. *)
  Theorem orun_P A R Ψ0 p ρ :
    pvalid κ N T A → orun_of κ N A R Ψ0 p ρ → (∀ n, Pm κ (Some N) n R Ψ0 T p) →
    ∀ k n, Pm κ (Some N) n (or_W ρ k) (or_Ψ ρ k) T (erase (or_q ρ k)).
  Proof.
    intros Hval (Hq0 & HΨ0 & HW0 & Hext & Hst) HP k.
    induction k as [|k IH].
    - rewrite Hq0, HΨ0, HW0. exact HP.
    - destruct (Hst k) as [(ev & w & Hl & Hs & Hc & HA & Hw)|[(i & σ & q' & K & w & Hl & Hs & Eq & Ho & Hw & HA)|(_ & Eq & _ & EΨ & EW)]].
      + intros n. eapply Pm_mono; [exact Hw|]. revert n. apply (Hval k ρ _ _ IH HA). left. by exists ev.
      + intros n0. eapply Pm_mono; [exact Hw|]. revert n0. apply ooffer_x_ooffer in Ho.
        destruct σ as [o v|o v|o|o b|o b|os].
        * assert (K = ∅) as -> by apply Ho. rewrite union_empty_cfg in Eq.
          apply (Hval k ρ _ _ IH (HA o v eq_refl)). right. exists i, o, v.
          split; [done|]. split; [by rewrite Eq|exact Ho].
        * intros n. rewrite Eq.
          destruct Ho as (HW & S0 & x & fm & m & U & Sx & Ψin & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
          set (L := osucc (oadd n (c_take κ))).
          destruct (Pm_clauses κ (Some N) L _ _ T _ I (IH L) w HW) as (_ & _ & _ & _ & Hr & _).
          destruct (Hr (or_q ρ k) i o v q' eq_refl Hs) as (S0' & x' & fm' & m' & U' & Sx' & C1 & C2 & C3).
          rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2 E3. subst.
          rewrite B7. apply (C3 n Ψin); [apply olt_ole, olt_succ|exact B3|exact B4|exact (conj (proj1 B5) (proj1 (proj2 B5)))|apply B6].
        * destruct Ho as (EW & -> & S0 & x & fm & B1 & B2 & B3). rewrite union_empty_cfg in Eq.
          rewrite Eq, EW, B3. apply (mcp_all (c_give κ)). intros L HL.
          destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) (or_W ρ k) (wext_refl _)) as (_ & _ & _ & _ & _ & Hc & _).
          destruct (Hc (or_q ρ k) i o q' eq_refl Hs) as (S0' & x' & fm' & C1 & C2 & C3). exact C3.
        * destruct Ho as (EW & -> & S0 & x & fm & S1 & S2 & B1 & B2 & B3). rewrite union_empty_cfg in Eq.
          rewrite Eq, EW, B3. apply (mcp_all (c_give κ)). intros L HL.
          destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) (or_W ρ k) (wext_refl _)) as (_ & _ & _ & _ & _ & _ & Hc & _).
          destruct (Hc (or_q ρ k) i o b q' eq_refl Hs) as (S0' & x' & fm' & S1' & S2' & C1 & C2 & C3).
          rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2. subst. exact C3.
        * destruct Ho as (EW & -> & S0 & x & fm & S1 & S2 & B1 & B2 & B3). rewrite union_empty_cfg in Eq.
          rewrite Eq, EW, B3. apply (mcp_all (c_take κ)). intros L HL.
          destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) (or_W ρ k) (wext_refl _)) as (_ & _ & _ & _ & _ & _ & _ & Hc & _).
          destruct (Hc (or_q ρ k) i o b q' eq_refl Hs) as (S0' & x' & fm' & S1' & S2' & C1 & C2 & C3).
          rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2. subst. exact C3.
        * destruct Ho as (EW & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & B1 & B2 & B3 & B4 & B5). rewrite union_empty_cfg in Eq.
          rewrite Eq, EW, B5. apply (mcp_all (c_link κ)). intros L HL.
          destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) (or_W ρ k) (wext_refl _)) as (_ & _ & _ & _ & _ & _ & _ & _ & Hc).
          destruct (Hc (or_q ρ k) i os q' eq_refl Hs) as (o1' & o2' & S1' & S2' & x' & fm1' & fm2' & C1 & _ & _ & _ & _ & _ & C3).
          rewrite (del2_eq _ o1 o2 o1' o2'); [exact C3|]. by rewrite <-B1, <-C1.
      + intros n. rewrite Eq, EΨ. eapply Pm_mono; [exact EW|]. apply IH.
  Qed.

  (** P after an offer other than a send, by its Q clause (the offer case
      of [orun_P] at one position). *)
  Lemma pm_after_offer W Ψ q i σ q' Ψ' W' K :
    (∀ n, Pm κ (Some N) n W Ψ T (erase q)) → istep q (EvOffer i σ) q' →
    ooffer κ N q.1 σ Ψ W Ψ' W' K → (∀ o v, σ ≠ SSend o v) →
    ∀ n, Pm κ (Some N) n W' Ψ' T (erase (q'.1 ∪ K, q'.2)).
  Proof.
    intros IH Hs Ho Hns. destruct σ as [o v|o v|o|o b|o b|os].
    - by destruct (Hns o v).
    - intros n. destruct Ho as (HW & S0 & x & fm & m & U & Sx & Ψin & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
      set (L := osucc (oadd n (c_take κ))).
      destruct (Pm_clauses κ (Some N) L _ _ T _ I (IH L) W' HW) as (_ & _ & _ & _ & Hr & _).
      destruct (Hr q i o v q' eq_refl Hs) as (S0' & x' & fm' & m' & U' & Sx' & C1 & C2 & C3).
      rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2 E3. subst.
      apply (C3 n Ψin); [apply olt_ole, olt_succ|exact B3|exact B4|exact (conj (proj1 B5) (proj1 (proj2 B5)))|apply B6].
    - destruct Ho as (EW & -> & S0 & x & fm & B1 & B2 & B3). rewrite union_empty_cfg.
      rewrite EW, B3. apply (mcp_all (c_give κ)). intros L HL.
      destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) W (wext_refl _)) as (_ & _ & _ & _ & _ & Hc & _).
      destruct (Hc q i o q' eq_refl Hs) as (S0' & x' & fm' & C1 & C2 & C3). exact C3.
    - destruct Ho as (EW & -> & S0 & x & fm & S1 & S2 & B1 & B2 & B3). rewrite union_empty_cfg.
      rewrite EW, B3. apply (mcp_all (c_give κ)). intros L HL.
      destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) W (wext_refl _)) as (_ & _ & _ & _ & _ & _ & Hc & _).
      destruct (Hc q i o b q' eq_refl Hs) as (S0' & x' & fm' & S1' & S2' & C1 & C2 & C3).
      rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2. subst. exact C3.
    - destruct Ho as (EW & -> & S0 & x & fm & S1 & S2 & B1 & B2 & B3). rewrite union_empty_cfg.
      rewrite EW, B3. apply (mcp_all (c_take κ)). intros L HL.
      destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) W (wext_refl _)) as (_ & _ & _ & _ & _ & _ & _ & Hc & _).
      destruct (Hc q i o b q' eq_refl Hs) as (S0' & x' & fm' & S1' & S2' & C1 & C2 & C3).
      rewrite B1 in C1. injection C1 as E1 E2 E3. subst. rewrite B2 in C2. injection C2 as E1 E2. subst. exact C3.
    - destruct Ho as (EW & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & B1 & B2 & B3 & B4 & B5). rewrite union_empty_cfg.
      rewrite EW, B5. apply (mcp_all (c_link κ)). intros L HL.
      destruct (Pm_clauses κ (Some N) L _ _ T _ HL (IH L) W (wext_refl _)) as (_ & _ & _ & _ & _ & _ & _ & _ & Hc).
      destruct (Hc q i os q' eq_refl Hs) as (o1' & o2' & S1' & S2' & x' & fm1' & fm2' & C1 & _ & _ & _ & _ & _ & C3).
      rewrite (del2_eq _ o1 o2 o1' o2'); [exact C3|]. by rewrite <-B1, <-C1.
  Qed.
End along.
