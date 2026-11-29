(** * P-Connect runs, F2 of the composite (P_LF v2, stage 3, item 5')

    The composite's choice at a send meets F2 ([cF2_holds]). The argument
    follows a quiet end e of the composite back to the sides. Along the
    run, e has a representative y in one side: an end that the side map
    sends to e and that is held by the side with a bound at most e's
    counter f ([sb]): an interface end of the side whose view is at most f,
    or an end of a restricted channel of the side, quiet in the side's run
    with counter at most f. The receive that starts e's quiet stretch
    gives the representative ([cin_base]); every composite event of the
    stretch keeps one ([cin_step]); at the send the side's own F2 or its
    hop bounds the composite's payload environment, and an end that joins
    the composite interface gets its side view ([cF2_holds]).

    One side event moves a representative at most once ([sb_step]): it
    stays with its bound, or it leaves with a send whose payload
    environment bounds it one unit below. A receive gives the arriving end
    its payload entry as bound ([sb_arrive]). *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit
  lockfree.CCut lockfree.CMsg lockfree.CMsg2 lockfree.CJinv lockfree.OpenPolicy lockfree.CPm lockfree.CKc lockfree.CComp
  relation.ExProp lockfree.RunsOf lockfree.RunsSeq lockfree.CRun lockfree.CSide.

Local Ltac tss := timeout 20 set_solver.

Lemma ftick_le f : fle (ftick f) f.
Proof. unfold ftick, fsub. destruct f as [k|]; simpl; [lia|done]. Qed.

(** ** The bound of a side end along an open run *)

(** The bound of an end that moves at a send: one unit below f, and a
    unit to spare at f unless the end is idle ([f2], [mhop]). *)
Definition fsp (en : mentry) (f : fuel) : Prop := fle en.2.1 (ftick f) ∧ (idle en.1.1 ∨ fle (Some 1) f).

Lemma fsp_le en f : fsp en f → fle en.2.1 (ftick f).
Proof. by intros [H _]. Qed.

Definition sb (ρ : orun) (k : nat) (y : cend) (f : fuel) : Prop :=
  (∃ en, or_Ψ ρ k !! y = Some en ∧ fle en.2.1 f ∧ ech y ∉ (or_q ρ k).1) ∨
  (∃ j fs, quiet ρ j k y fs ∧ fle fs f).

(** Two runs agree up to k on what [sb] reads. *)
Definition hagree (ρ ρ' : orun) (k : nat) : Prop :=
  (∀ i, i ≤ k → or_q ρ i = or_q ρ' i ∧ or_Ψ ρ i = or_Ψ ρ' i) ∧
  (∀ i, i < k → OpenRun.or_l ρ i = OpenRun.or_l ρ' i ∧ or_X ρ i = or_X ρ' i).

Lemma hagree_push W H q Ψ rs xs X : hagree (hrun H q Ψ W) (hrun (hpush W H q Ψ rs xs) (hend q Ψ rs).1 (hend q Ψ rs).2 X) (length H).
Proof.
  destruct (hle_push W H q Ψ rs xs W (wext_refl W)) as (A & B & _). split; intros i Hi; [apply (A i Hi)|].
  destruct (B i Hi) as (E1 & _ & E3). by split.
Qed.

Lemma sb_hle ρ ρ' k y f : hagree ρ ρ' k → sb ρ k y f → sb ρ' k y f.
Proof.
  intros (A & B) [(en & H1 & H2 & H3)|(j & fs & (Hjk & Hqs & Hr & Hn) & Hf)].
  - left. exists en. destruct (A k (le_n k)) as [<- <-]. done.
  - right. exists j, fs. split; [|done]. split_and!.
    + done.
    + destruct Hqs as ((i & o & w & Hl) & Hc & Hx). destruct (B j Hjk) as (El & EX). destruct (A j ltac:(lia)) as [Eq EΨ].
      split_and!; [exists i, o, w; by rewrite <-El|by rewrite <-Eq|]. rewrite <-EX, <-EΨ, <-El. done.
    + intros m H1 H2. destruct (A m H2) as [<- _]. by apply Hr.
    + intros m H1 H2. destruct (B m H2) as (<- & _). by apply Hn.
Qed.

(** A τ step removes restricted channels only through its subjects. *)
Lemma evrm_subj q ev q' : istep q ev q' → ev_tau ev → evrm ev ⊆ ev_subj ev.
Proof.
  intros Hst Hτ. destruct ev as [i α k|i j σ|i σ]; [| |by inversion Hτ].
  - destruct k as [| |o1 o2]; simpl; try tss. inversion Hst; subst. simpl. tss.
  - destruct σ; simpl; tss.
Qed.

Lemma lsubj_some ev : lsubj (Some ev) = ev_subj ev.
Proof. done. Qed.

Lemma quiet_ext ρ j k y fs : quiet ρ j k y fs → ech y ∈ (or_q ρ (S k)).1 → ech y ∉ lsubj (OpenRun.or_l ρ k) →
  quiet ρ j (S k) y fs.
Proof.
  intros (Hjk & Hqs & Hr & Hn) Hy Hs. split_and!; [lia|done| |].
  - intros m H1 H2. destruct (decide (m = S k)) as [->|Hne]; [done|]. apply Hr; lia.
  - intros m H1 H2. destruct (decide (m = k)) as [->|Hne]; [done|]. apply Hn; lia.
Qed.

Lemma quiet_in ρ j k y fs : quiet ρ j k y fs → ech y ∈ (or_q ρ k).1.
Proof. intros (Hjk & _ & Hr & _). apply Hr; lia. Qed.

Lemma send_rmv q i o v q' y : istep q (EvOffer i (SSend o v)) q' → y ∉ fends v → edual y ∉ fends v →
  ech y ∈ q.1 → ech y ∈ q'.1.
Proof.
  intros Hst H1 H2 Hy. rewrite (proj1 (CMsg.offer_C_eq _ _ _ _ Hst)). apply elem_of_difference. split; [done|].
  intros (u & Hu & Eu)%fchans_elem. destruct (ech_eq u y (eq_sym Eu)) as [->| ->]; [done|].
  rewrite edual_edual in H2. done.
Qed.

Section sb_step.
  Context (κ : ctable) (N : fuel) (A : policy) (ρ : orun) (k : nat) (y : cend) (f : fuel).
  Context (Hst : ostep κ N A ρ k) (Hf2 : f2 ρ k (or_Ψ ρ (S k))).

  Local Notation q := (or_q ρ k).
  Local Notation q' := (or_q ρ (S k)).
  Local Notation Ψ := (or_Ψ ρ k).
  Local Notation Ψ' := (or_Ψ ρ (S k)).
  Local Notation X := (or_X ρ k).

  (** One position moves a representative at most once. *)
  Lemma sb_step :
    (∀ ev, OpenRun.or_l ρ k = Some ev → ev_tau ev → y ∈ dom Ψ' → ech y ∉ q'.1) →
    ech y ∉ lsubj (OpenRun.or_l ρ k) → sb ρ k y f →
    (∃ i o v, OpenRun.or_l ρ k = Some (EvOffer i (SSend o v)) ∧ y ∈ fends v ∧
       ∀ en, X !! y = Some en → fsp en f) ∨
    ((∀ i o v, OpenRun.or_l ρ k = Some (EvOffer i (SSend o v)) → y ∉ fends v) ∧ sb ρ (S k) y f).
  Proof.
    intros Hτf Hns Hsb.
    destruct Hst as [(ev & w & Hl & [Hs Hτ] & Hct & _ & _)|[(i & σ & q0 & K & w & Hl & Hs & Eq' & Ho & _ & _)|(Hstk & Eq & Hl & EΨ & _)]].
    - (* a τ step *)
      right. split; [intros i o v E; rewrite Hl in E; injection E as ->; inversion Hτ|].
      rewrite Hl, lsubj_some in Hns.
      destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
      + left. exists en. assert (Ψ' !! y = Some en) as H1'.
        { destruct Hct as [[Hm1 Hm2] _]. destruct (mlinked_dec q.1 Ψ ev) as [[o Ho]|Hno].
          - destruct (Hm1 o Ho) as (en0 & en' & _ & _ & ->). destruct Ho as (i & c & -> & _ & _).
            rewrite lookup_insert_ne; [done|]. intros <-. apply Hns. simpl. apply elem_of_map_2. tss.
          - by rewrite (Hm2 Hno). }
        split_and!; [done|done|]. apply (Hτf ev Hl Hτ). by eapply elem_of_dom_2.
      + right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
        apply (istep_C_keep _ _ _ Hs). apply elem_of_difference. split; [by eapply quiet_in|].
        intros Hr. apply Hns. by apply (evrm_subj _ _ _ Hs Hτ).
    - (* an offer *)
      rewrite Hl, lsubj_some in Hns. simpl in Hns.
      pose proof (CMsg.offer_C_eq _ _ _ _ Hs) as [Eq0 _].
      destruct σ as [o v|o v|o|o b|o b|os].
      + (* a send *)
        destruct Ho as (-> & -> & S0 & x & fm & m0 & U & S1 & Ψv & Ψr & Θe & Σe & Ψe & HΨo & HS & Hvr & Hdel &
          HΘ & Hss & Hpo & Hpe & (Hhop & _ & _ & _) & HV & EΨ').
        assert (dom X = fends v) as Hdx by apply (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))).
        assert (y ≠ o) as Hyo by (intros ->; apply Hns; simpl; tss).
        assert (∀ u, u ∈ dom X ↔ u ∈ dom Ψv ∨ u ∈ dom Θe) as Hdx'.
        { intros u. rewrite <-dom_mproj, Hpo, dom_union_L, dom_mproj. tss. }
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * assert (delete o Ψ !! y = Some en) as Hd by (by rewrite lookup_delete_ne).
          rewrite Hdel in Hd. apply lookup_union_Some_raw in Hd as [Hv|[Hv Hr]].
          -- left. exists i, o, v. split_and!; [done| |].
             ++ rewrite <-Hdx. apply Hdx'. left. by eapply elem_of_dom_2.
             ++ intros en' Hx. destruct Hhop as [Hsp Hh]. destruct (Hh y en en' Hv Hx) as [Hc _]. split.
                ** eapply fle_trans; [exact Hc|]. by apply fle_ftick.
                ** assert (en'.1 = en.1) as E1.
                   { assert (mproj X !! y = Some en'.1) as G by (by rewrite lookup_mproj, Hx).
                     rewrite Hpo in G. apply lookup_union_Some_raw in G as [G|[G _]]; rewrite lookup_mproj, Hv in G;
                       [by injection G|discriminate]. }
                   assert (Hd : idle en.1.1 ∨ ¬ idle en.1.1) by (unfold idle; destruct (unfoldS en.1.1); (by left) || (right; discriminate)).
                   destruct Hd as [Hid|Hid]; [left; by rewrite E1|right].
                   eapply fle_trans; [|exact H2]. apply (Hsp y en.2); [by eapply elem_of_dom_2|by unfold mctr; rewrite lookup_fmap, Hv|].
                   intros (S' & HSp & Hi'). unfold mpen in HSp. rewrite lookup_fmap, Hv in HSp. injection HSp as <-. done.
          -- right. split.
             ++ intros i' o' v' E. rewrite Hl in E. injection E as <- <- <-. intros Hyv.
                rewrite <-Hdx in Hyv. apply Hdx' in Hyv as [Hyv|Hyv]; [by apply (elem_of_dom_2 _ _ _) in Hr; apply not_elem_of_dom in Hv|].
                apply HΘ in Hyv as [_ Hc]. done.
             ++ left. exists en. split_and!; [|done|rewrite Eq', cfg_union_empty, Eq0; simpl; tss].
                rewrite EΨ', lookup_insert_ne by done. by apply lookup_union_Some_l.
        * pose proof (quiet_in _ _ _ _ _ Hq) as Hyq.
          destruct (decide (y ∈ fends v)) as [Hyv|Hyv].
          -- left. exists i, o, v. split_and!; [done|done|]. intros en Hx.
             destruct (Hf2 i o v y j fs Hl Hq) as [Hf _]. destruct (Hf Hyv en Hx) as [L1 L2]. split.
             ++ eapply fle_trans; [exact L1|]. by apply fle_ftick.
             ++ destruct L2 as [L2|L2]; [by left|right]. by eapply fle_trans.
          -- right. split; [intros i' o' v' E; rewrite Hl in E; by injection E as <- <- <-|].
             destruct (decide (edual y ∈ fends v)) as [Hdv|Hdv].
             ++ assert (edual y ∈ dom Θe) as HdΘ by (apply HΘ; rewrite ech_edual; done).
                assert (y ∉ dom Θe) as HyΘ by (intros H; apply HΘ in H as [H _]; done).
                destruct Hss as (Hs1 & Hs2 & _).
                assert (y ∈ dom Σe) as HyΣ by (apply Hs2; split; [done|done]).
                assert (y ∉ dom Ψ) as HyΨ.
                { destruct (Hs1 _ HdΘ) as [_ H]. rewrite edual_edual, dom_mproj in H. done. }
                assert (y ∈ dom Ψe) as HyΨe by (by rewrite <-dom_mproj, Hpe).
                apply elem_of_dom in HyΨe as [en He].
                assert (Ψ' !! y = Some en) as HΨ'.
                { rewrite EΨ', lookup_insert_ne by done. rewrite lookup_union_r; [done|].
                  apply not_elem_of_dom. intros Hr. apply HyΨ.
                  assert (y ∈ dom (delete o Ψ)) as Hd by (rewrite Hdel, dom_union_L; tss). rewrite dom_delete_L in Hd. tss. }
                left. exists en. split_and!; [done| |].
                ** destruct (Hf2 i o v y j fs Hl Hq) as [_ Hf]. eapply fle_trans; [by apply (Hf Hyv)|done].
                ** rewrite Eq', cfg_union_empty, Eq0. simpl. intros [_ Hc]%elem_of_difference. apply Hc. apply fchans_elem. exists (edual y). by rewrite ech_edual.
             ++ right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
                rewrite Eq', cfg_union_empty. exact (send_rmv _ _ _ _ _ _ Hs Hyv Hdv Hyq).
      + (* a receive *)
        right. split; [intros i' o' v' E; rewrite Hl in E; discriminate|].
        destruct Ho as (HW & S0 & x & fm & m0 & U & S1 & HΨo & HS & HC & Hrok & _ & HV & EΨ' & EK).
        assert (y ≠ o) as Hyo by (intros ->; apply Hns; simpl; tss).
        set (Ψ1 := <[o:=((S1, pt_shift 1 x), (fm.2, fm.2))]> Ψ).
        assert (dom Ψ1 ## dom X) as Hdj.
        { intros u H1 H2. destruct Hrok as [Hr1 _]. apply (Hr1 u); [by rewrite dom_mproj|by rewrite dom_mproj]. }
        assert (q'.1 = q.1 ∪ K) as EC by (rewrite Eq', Eq0; simpl; tss).
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * assert (Ψ1 !! y = Some en) as H1' by (unfold Ψ1; by rewrite lookup_insert_ne).
          destruct (decide (edual y ∈ dom X)) as [Hdx|Hdx].
          -- right. exists k, en.2.1. split; [|done]. split_and!; [lia| | |].
             ++ split_and!; [by exists i, o, v|done|]. right. split_and!.
                ** apply not_elem_of_dom. intros Hx. apply (Hdj y); [by eapply elem_of_dom_2|done].
                ** by rewrite Hl.
                ** by exists en.
             ++ intros m' H4 H5. assert (m' = S k) as -> by lia. rewrite EC. apply elem_of_union_r. rewrite EK.
                apply elem_of_map. exists (edual y). split; [by rewrite ech_edual|]. apply elem_of_filter. split; [|by rewrite dom_mproj].
                left. rewrite edual_edual, dom_mproj. by eapply elem_of_dom_2.
             ++ intros m' H4 H5. lia.
          -- left. exists en. split_and!; [|done|].
             ++ rewrite EΨ'. apply CMsg.mrecv_env_lookup; [done|]. by left.
             ++ rewrite EC. apply not_elem_of_union. split; [done|]. rewrite EK.
                intros (u & Eu & (_ & Hu)%elem_of_filter)%elem_of_map. rewrite dom_mproj in Hu.
                destruct (ech_eq y u Eu) as [->| ->]; [apply (Hdj y); [by eapply elem_of_dom_2|done]|done].
        * right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
          rewrite EC. apply elem_of_union_l. by eapply quiet_in.
      + (* a close *)
        right. split; [intros i' o' v' E; rewrite Hl in E; discriminate|].
        destruct Ho as (-> & -> & S0 & x & fm & HΨo & HS & EΨ').
        assert (y ≠ o) as Hyo by (intros ->; apply Hns; simpl; tss).
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * left. exists en. rewrite Eq', cfg_union_empty, Eq0. simpl.
          split_and!; [by rewrite EΨ', lookup_delete_ne|done|tss].
        * right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
          rewrite Eq', cfg_union_empty, Eq0. simpl. rewrite difference_empty_L. by eapply quiet_in.
      + (* a select *)
        right. split; [intros i' o' v' E; rewrite Hl in E; discriminate|].
        destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨo & HS & EΨ').
        assert (y ≠ o) as Hyo by (intros ->; apply Hns; simpl; tss).
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * left. exists en. rewrite Eq', cfg_union_empty, Eq0. simpl.
          split_and!; [by rewrite EΨ', lookup_insert_ne|done|tss].
        * right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
          rewrite Eq', cfg_union_empty, Eq0. simpl. rewrite difference_empty_L. by eapply quiet_in.
      + (* a branch *)
        right. split; [intros i' o' v' E; rewrite Hl in E; discriminate|].
        destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨo & HS & EΨ').
        assert (y ≠ o) as Hyo by (intros ->; apply Hns; simpl; tss).
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * left. exists en. rewrite Eq', cfg_union_empty, Eq0. simpl.
          split_and!; [by rewrite EΨ', lookup_insert_ne|done|tss].
        * right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
          rewrite Eq', cfg_union_empty, Eq0. simpl. rewrite difference_empty_L. by eapply quiet_in.
      + (* a link *)
        right. split; [intros i' o' v' E; rewrite Hl in E; discriminate|].
        destruct Ho as (-> & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & -> & Hne & H1o & H2o & EΨ').
        assert (y ≠ o1 ∧ y ≠ o2) as [Hy1 Hy2].
        { split; intros ->; apply Hns; simpl; apply elem_of_map_2; tss. }
        destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
        * left. exists en. rewrite Eq', cfg_union_empty, Eq0. simpl.
          split_and!; [by rewrite EΨ', !lookup_delete_ne|done|tss].
        * right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl].
          rewrite Eq', cfg_union_empty, Eq0. simpl. rewrite difference_empty_L. by eapply quiet_in.
    - (* stuck *)
      right. split; [intros i o v E; rewrite Hl in E; discriminate|].
      destruct Hsb as [(en & H1 & H2 & H3)|(j & fs & Hq & Hfs)].
      + left. exists en. by rewrite EΨ, Eq.
      + right. exists j, fs. split; [|done]. apply quiet_ext; [done| |by rewrite Hl]. rewrite Eq. by eapply quiet_in.
  Qed.

  (** A receive gives an arriving end its payload entry as bound. *)
  Lemma sb_arrive en : (∃ i o w, OpenRun.or_l ρ k = Some (EvOffer i (SRecv o w))) → X !! y = Some en → fle en.2.1 f →
    sb ρ (S k) y f.
  Proof.
    intros (i0 & o0 & w0 & Hl0) Hx Hle.
    destruct Hst as [(ev & w & Hl & [Hs Hτ] & _)|[(i & σ & q0 & K & w & Hl & Hs & Eq' & Ho & _ & _)|(_ & _ & Hl & _)]];
      rewrite Hl0 in Hl; try discriminate.
    - injection Hl as <-. inversion Hτ.
    - injection Hl as <- <-.
      pose proof (CMsg.offer_C_eq _ _ _ _ Hs) as [Eq0 _].
      destruct Ho as (HW & S0 & x & fm & m0 & U & S1 & HΨo & HS & HC & Hrok & _ & HV & EΨ' & EK).
      set (Ψ1 := <[o0:=((S1, pt_shift 1 x), (fm.2, fm.2))]> Ψ).
      assert (dom Ψ1 ## dom X) as Hdj.
      { intros u H1 H2. destruct Hrok as [Hr1 _]. apply (Hr1 u); [by rewrite dom_mproj|by rewrite dom_mproj]. }
      assert (q'.1 = q.1 ∪ K) as EC by (rewrite Eq', Eq0; simpl; tss).
      assert (ech y ∉ q.1) as Hyq by (intros Hy; apply (HC (ech y)); [apply elem_of_map_2; by eapply elem_of_dom_2|done]).
      destruct (decide (ech y ∈ K)) as [HK|HK].
      + right. exists k, en.2.1. split; [|done]. split_and!; [lia| | |].
        * split_and!; [by exists i0, o0, w0|done|]. left. by exists en.
        * intros m' H4 H5. assert (m' = S k) as -> by lia. rewrite EC. by apply elem_of_union_r.
        * intros m' H4 H5. lia.
      + left. exists en. split_and!; [|done|].
        * rewrite EΨ'. apply CMsg.mrecv_env_lookup; [done|]. right. split; [done|].
          rewrite EK in HK. split; intros Hd; apply HK; apply elem_of_map; exists y; (split; [done|]);
            apply elem_of_filter; (split; [|by rewrite dom_mproj; eapply elem_of_dom_2]); rewrite !dom_mproj; tauto.
        * rewrite EC. apply not_elem_of_union. done.
  Qed.
End sb_step.

(** ** Representatives are unique *)

(** An end held by a side: an interface end or an end of a restricted
    channel. *)
Definition held (q : config) (Ψ : menv) (y : cend) : Prop := y ∈ dom Ψ ∨ ech y ∈ q.1.

Lemma cut_ends_free N ha hb Ψa Ψb Ψs qa qb q o : cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  o ∈ dom (cU ha hb Ψa Ψb) → ech o ∉ cimg ha qa ∧ ech o ∉ cimg hb qb.
Proof.
  intros [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf] (_ & _ & _ & _ & _ & _ & HCa & HCb & _) Ho.
  destruct (decide (edual o ∈ dom (cU ha hb Ψa Ψb))) as [Hpr|Hun].
  - by destruct (Hcut o Ho Hpr) as (_ & ? & ?).
  - assert (ech o ∉ q.1) as Hq by (apply Hf; rewrite Hi; apply ifilt_dom; done).
    split; intros H; apply Hq; [by apply HCa|by apply HCb].
Qed.

Lemma held_cimg h q y : dcomm h → ech y ∈ q.1 → ech (h y) ∈ cimg h q.
Proof. intros Hh Hy. rewrite (ech_gch h y Hh). by apply elem_of_map_2. Qed.

Lemma cU_dom_a N ha hb Ψa Ψb Ψs qa qb q u : cutinv N ha hb Ψa Ψb Ψs qa qb q → u ∈ dom Ψa → ha u ∈ dom (cU ha hb Ψa Ψb).
Proof.
  intros [Hka Hkb Hd _ _ _ _ _ _] Hu. apply elem_of_dom in Hu as [en Hen].
  apply elem_of_dom_2 with en. apply cU_lookup; [done|]. left. by apply gren_lookup.
Qed.

Lemma rep_uniq_a N ha hb Ψa Ψb Ψs qa qb q x y : cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  held qa Ψa x → held qa Ψa y → ha x = ha y → x = y.
Proof.
  intros Hc Hcs Hx Hy E. pose proof Hcs as (Hha & _ & Hrj & _).
  assert (∀ u v, u ∈ dom Ψa → ech v ∈ qa.1 → ha u = ha v → False) as Hiv.
  { intros u v Hu Hv Ev. destruct (cut_ends_free _ _ _ _ _ _ _ _ _ _ Hc Hcs (cU_dom_a _ _ _ _ _ _ _ _ _ _ Hc Hu)) as [H _].
    apply H. rewrite Ev. by apply held_cimg. }
  destruct Hx as [Hx|Hx], Hy as [Hy|Hy].
  - destruct Hc as [Hka _ _ _ _ _ _ _ _]. apply elem_of_dom in Hx as [v1 H1]. apply elem_of_dom in Hy as [v2 H2].
    by apply (Hka x y v1 v2).
  - by destruct (Hiv x y Hx Hy E).
  - by destruct (Hiv y x Hy Hx (eq_sym E)).
  - assert (ech x = ech y) as Ec by (apply Hrj; [done|done|]; rewrite <-!(ech_gch ha _ Hha), E; done).
    destruct (ech_eq x y Ec) as [->| ->]; [done|]. exfalso. rewrite Hha in E. exact (edual_ne (ha x) (eq_sym E)).
Qed.

Lemma rep_uniq_ab N ha hb Ψa Ψb Ψs qa qb q x y : cutinv N ha hb Ψa Ψb Ψs qa qb q → csplit ha hb qa qb q →
  held qa Ψa x → held qb Ψb y → ha x ≠ hb y.
Proof.
  intros Hc Hcs Hx Hy E. pose proof Hcs as (Hha & Hhb & _ & _ & _ & _ & _ & _ & Hab).
  pose proof (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) as Hc'.
  destruct Hx as [Hx|Hx], Hy as [Hy|Hy].
  - destruct Hc as [Hka Hkb Hd _ _ _ _ _ _]. apply elem_of_dom in Hx as [v1 H1]. apply elem_of_dom in Hy as [v2 H2].
    apply (gren_lookup ha) in H1; [|done]. apply (gren_lookup hb) in H2; [|done].
    rewrite E in H1. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ H1 H2).
  - destruct (cut_ends_free _ _ _ _ _ _ _ _ _ _ Hc Hcs (cU_dom_a _ _ _ _ _ _ _ _ _ _ Hc Hx)) as [_ H].
    apply H. rewrite E. by apply held_cimg.
  - destruct (cut_ends_free _ _ _ _ _ _ _ _ _ _ Hc' (csplit_sym _ _ _ _ _ Hcs) (cU_dom_a _ _ _ _ _ _ _ _ _ _ Hc' Hy)) as [_ H].
    apply H. rewrite <-E. by apply held_cimg.
  - apply (Hab (ech (ha x))); [by apply held_cimg|]. rewrite E. by apply held_cimg.
Qed.

(** ** The side's F2 along its history *)

Lemma hrun_W0 H q Ψ W : H ≠ [] → or_W (hrun H q Ψ W) 0 = hR H W.
Proof. destruct H; [done|]. intros _. done. Qed.

Lemma hok_f2 κ N T R Ψ0 p Af H q Ψ W : rpol κ N T R Ψ0 p Af → hok κ N R Ψ0 p Af H q Ψ W →
  ∀ k, k < length H → f2 (hrun H q Ψ W) k (or_Ψ (hrun H q Ψ W) (S k)).
Proof.
  intros Hrp (HR & H0 & HΨ0 & Hs) k Hk.
  destruct (Hrp _ HR) as (_ & _ & _ & Hpf & _).
  assert (opre κ N (Af (hR H W)) (hR H W) Ψ0 p (hrun H q Ψ W) k) as Hpre.
  { split_and!; [done|done| |].
    - apply hrun_W0. intros ->. simpl in Hk. lia.
    - intros j Hj. apply Hs. lia. }
  intros i o v e j f Hl.
  destruct (proj2 (Hs k Hk)) as [(ev & w & Hl' & [_ Hτ] & _)|[(i' & σ & q' & K & w & Hl' & _ & _ & _ & _ & HA)|(_ & _ & Hl' & _)]];
    rewrite Hl in Hl'; try discriminate.
  - injection Hl' as <-. inversion Hτ.
  - injection Hl' as <- <-. exact (Hpf k _ w _ Hpre (HA o v eq_refl) i o v e j f Hl).
Qed.

(** ** Side records along the history *)

Lemma rnomsg_offer r i o v : rnomsg r → rev_ev r ≠ EvOffer i (SSend o v).
Proof.
  destruct r as [ea q1 w Ψ1|i' o' v' X q1 Ψ1|i' σ X q1 Ψ1]; cbn [rnomsg rev_ev]; [|done|].
  - intros Hτ ->. inversion Hτ.
  - intros [_ H] [= _ E]. by apply (H o v).
Qed.

Lemma rev_ev_tau r : ev_tau (rev_ev r) → ∃ ea q1 w Ψ1, r = RTau ea q1 w Ψ1.
Proof. destruct r as [ea q1 w Ψ1| |]; cbn [rev_ev]; [by eexists _, _, _, _|intros H; inversion H..]. Qed.

Lemma rtau1_tail r rs : rtau1 (r :: rs) → rtau1 rs.
Proof.
  intros H ea q1 w Ψ1 Hin. pose proof (H ea q1 w Ψ1 (proj2 (elem_of_cons _ _ _) (or_intror Hin))) as E.
  injection E as _ ->. by apply elem_of_nil in Hin.
Qed.

(** The records of a side with no message keep a representative and its
    bound. *)
Lemma chain_nomsg κ N A W W' y f : ∀ rs H q Ψ,
  (∀ k, length H ≤ k → k < length H + length rs →
     ostep κ N A (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W') k ∧
     f2 (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W') k
        (or_Ψ (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W') (S k))) →
  (y ∈ dom (hend q Ψ rs).2 → ech y ∉ (hend q Ψ rs).1.1) →
  rtau1 rs → Forall rnomsg rs → (∀ r, r ∈ rs → ech y ∉ ev_subj (rev_ev r)) →
  sb (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W') (length H) y f →
  sb (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W') (length H + length rs) y f.
Proof.
  induction rs as [|r rs IH]; intros H q Ψ Hst Hfr Hrt Hnm Hns Hsb.
  - by rewrite Nat.add_0_r.
  - cbn [hpush hend map default head tail length] in *.
    set (H1 := H ++ [SPos q (rev_ev r) Ψ W (rX r)]) in *.
    set (ρ' := hrun (hpush W H1 (rq r) (rΨ r) rs (map rX rs)) (hend (rq r) (rΨ r) rs).1 (hend (rq r) (rΨ r) rs).2 W') in *.
    assert (length H1 = S (length H)) as EH1 by (unfold H1; rewrite length_app; simpl; lia).
    pose proof (hagree_push W H1 (rq r) (rΨ r) rs (map rX rs) W') as Hle. fold ρ' in Hle.
    destruct Hle as (Hle1 & Hle2).
    assert (OpenRun.or_l ρ' (length H) = Some (rev_ev r)) as Hl.
    { destruct (Hle2 (length H) ltac:(lia)) as (<- & _). unfold H1. by rewrite hrun_len_l. }
    inversion Hnm as [|? ? Hr Hnm']. subst.
    destruct (Hst (length H) ltac:(lia) ltac:(lia)) as [Hos Hf2].
    destruct (sb_step κ N A ρ' (length H) y f Hos Hf2) as [(i & o & v & Hl' & _)|[_ Hsb']].
    + intros ev Hlv Hτ Hy. rewrite Hl in Hlv. injection Hlv as <-.
      destruct (rev_ev_tau r Hτ) as (ea & q1 & w & Ψ1 & ->).
      pose proof (Hrt ea q1 w Ψ1 (proj2 (elem_of_cons _ _ _) (or_introl eq_refl))) as E. injection E as ->.
      cbn [hpush hend rq rΨ] in ρ', Hfr. unfold ρ' in *. unfold H1 in *.
      rewrite hrun_S_Ψ in Hy. rewrite hrun_S_q. by apply Hfr.
    + rewrite Hl, lsubj_some. apply Hns. apply elem_of_cons. by left.
    + done.
    + rewrite Hl in Hl'. injection Hl' as E. by destruct (rnomsg_offer r i o v Hr E).
    + replace (length H + S (length rs)) with (length H1 + length rs) by lia.
      apply IH.
      * intros k Hk1 Hk2. apply Hst; lia.
      * done.
      * by eapply rtau1_tail.
      * done.
      * intros r' Hr'. apply Hns. apply elem_of_cons. by right.
      * by rewrite EH1.
Qed.

(** ** One side across one composite position *)

Section side_tr.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p0 : proc) (Af : world → policy).
  Context (Hrp : rpol κ N T R Ψ0 p0 Af).
  Context (W W' : world) (H : list spos) (q : config) (Ψ : menv).

  Local Notation H' rs := (hpush W H q Ψ rs (map rX rs)).
  Local Notation ρ' rs := (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W').

  Lemma side_steps rs : hok κ N R Ψ0 p0 Af (H' rs) (hend q Ψ rs).1 (hend q Ψ rs).2 W' →
    ∀ k, k < length H + length rs → ostep κ N (Af (hR (H' rs) W')) (ρ' rs) k ∧ f2 (ρ' rs) k (or_Ψ (ρ' rs) (S k)).
  Proof.
    intros Hh k Hk. rewrite <-(hpush_len W H q Ψ rs (map rX rs)) in Hk. split.
    - apply (proj2 (proj2 (proj2 Hh)) k Hk).
    - by apply (hok_f2 κ N T R Ψ0 p0 Af _ _ _ _ Hrp Hh).
  Qed.

  Lemma side_pre rs y f : sb (hrun H q Ψ W) (length H) y f → sb (ρ' rs) (length H) y f.
  Proof. apply sb_hle, hagree_push. Qed.

  Lemma sb_held y f : sb (hrun H q Ψ W) (length H) y f → held q Ψ y.
  Proof.
    destruct (hrun_ge H q Ψ W (length H) (le_n _)) as (Eq & _ & EΨ & _).
    intros [(en & H1 & _ & _)|(j & fs & Hq & _)].
    - left. rewrite EΨ in H1. by eapply elem_of_dom_2.
    - right. rewrite <-Eq. by eapply quiet_in.
  Qed.

  (** Records without a message. *)
  Lemma side_keep rs y f : hok κ N R Ψ0 p0 Af (H' rs) (hend q Ψ rs).1 (hend q Ψ rs).2 W' →
    chans_of (mproj (hend q Ψ rs).2) ## (hend q Ψ rs).1.1 →
    rtau1 rs → Forall rnomsg rs → (∀ r, r ∈ rs → ech y ∉ ev_subj (rev_ev r)) →
    sb (hrun H q Ψ W) (length H) y f → sb (ρ' rs) (length (H' rs)) y f.
  Proof.
    intros Hh Hfr Hrt Hnm Hns Hsb. rewrite hpush_len.
    apply (chain_nomsg κ N (Af (hR (H' rs) W')) W W' y f rs H q Ψ); try done.
    - intros k _ Hk. by apply side_steps.
    - intros Hy Hc. apply (Hfr (ech y)); [by apply chans_mproj|done].
    - by apply side_pre.
  Qed.

  (** A send to the outside or across the cut. *)
  Lemma side_send1 i o w Xs q1 Ψ1 y f :
    hok κ N R Ψ0 p0 Af (H' [RSend i o w Xs q1 Ψ1]) q1 Ψ1 W' → ech y ∉ ev_subj (EvOffer i (SSend o w)) →
    sb (hrun H q Ψ W) (length H) y f →
    (y ∈ fends w ∧ ∃ en, Xs !! y = Some en ∧ fsp en f) ∨
    (y ∉ fends w ∧ sb (ρ' [RSend i o w Xs q1 Ψ1]) (length (H' [RSend i o w Xs q1 Ψ1])) y f).
  Proof.
    intros Hh Hns Hsb.
    pose proof (side_steps [RSend i o w Xs q1 Ψ1] Hh (length H) ltac:(simpl; lia)) as [Hos Hf2].
    pose proof (side_pre [RSend i o w Xs q1 Ψ1] y f Hsb) as Hsb'.
    cbn [hpush hend map default head tail rq rΨ rev_ev rX fst snd id] in *.
    assert (OpenRun.or_l (hrun (H ++ [SPos q (EvOffer i (SSend o w)) Ψ W Xs]) q1 Ψ1 W') (length H) =
      Some (EvOffer i (SSend o w))) as Hl by apply hrun_len_l.
    destruct (sb_step κ N _ _ (length H) y f Hos Hf2) as [(i' & o' & v' & Hl' & Hy & Hb)|[Hnf Hs]].
    - intros ev E Hτ. rewrite Hl in E. injection E as <-. inversion Hτ.
    - by rewrite Hl, lsubj_some.
    - done.
    - rewrite Hl in Hl'. injection Hl' as <- <- <-. left. split; [done|].
      destruct Hos as [(ev & w0 & Hl0 & [_ Hτ] & _)|[(i0 & σ & q0 & K & w0 & Hl0 & _ & _ & Ho & _ & _)|(_ & _ & Hl0 & _)]];
        rewrite Hl in Hl0; try discriminate.
      + injection Hl0 as <-. inversion Hτ.
      + injection Hl0 as <- <-. rewrite hrun_len_X in Ho. cbn [sp_X] in Ho.
        assert (y ∈ dom Xs) as [en Hen]%elem_of_dom by (destruct Ho as (-> & -> & Ho); rewrite (xsend_dom κ N _ o w _ _ _ _ (conj eq_refl (conj eq_refl Ho))); done).
        exists en. split; [done|]. apply Hb. by rewrite hrun_len_X.
    - right. split; [exact (Hnf i o w Hl)|]. rewrite length_app. simpl. by rewrite Nat.add_1_r.
  Qed.

  (** A receive. *)
  Lemma side_recv1 i o w Xr q1 Ψ1 y f :
    hok κ N R Ψ0 p0 Af (H' [ROff i (SRecv o w) Xr q1 Ψ1]) q1 Ψ1 W' →
    ((ech y ∉ ev_subj (EvOffer i (SRecv o w)) ∧ sb (hrun H q Ψ W) (length H) y f) ∨
     (∃ en, Xr !! y = Some en ∧ fle en.2.1 f)) →
    sb (ρ' [ROff i (SRecv o w) Xr q1 Ψ1]) (length (H' [ROff i (SRecv o w) Xr q1 Ψ1])) y f.
  Proof.
    intros Hh Hy.
    pose proof (side_steps [ROff i (SRecv o w) Xr q1 Ψ1] Hh (length H) ltac:(simpl; lia)) as [Hos Hf2].
    assert (OpenRun.or_l (ρ' [ROff i (SRecv o w) Xr q1 Ψ1]) (length H) = Some (EvOffer i (SRecv o w))) as Hl.
    { cbn [hpush hend map default head tail rq rΨ rev_ev rX fst snd id]. apply hrun_len_l. }
    assert (length (H' [ROff i (SRecv o w) Xr q1 Ψ1]) = S (length H)) as EL by (rewrite hpush_len; simpl; lia).
    rewrite EL. destruct Hy as [[Hns Hsb]|(en & Hx & Hle)].
    - destruct (sb_step κ N _ _ (length H) y f Hos Hf2) as [(i' & o' & v' & Hl' & _)|[_ Hs]]; [| | |by rewrite Hl in Hl'|done].
      + intros ev E Hτ. rewrite Hl in E. injection E as <-. inversion Hτ.
      + by rewrite Hl, lsubj_some.
      + by apply side_pre.
    - apply (sb_arrive κ N _ _ (length H) y f Hos Hf2 en); [by exists i, o, w| |done].
      cbn [hpush hend map default head tail rq rΨ rev_ev rX fst snd id]. by rewrite hrun_len_X.
  Qed.

  (** A message on a fused pair: the side sends, then receives. *)
  Lemma side_two i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y f :
    hok κ N R Ψ0 p0 Af (H' (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [])) q2 Ψ2 W' →
    (ech y ∉ ev_subj (EvOffer i (SSend o w)) → ech y ∉ ev_subj (EvOffer j (SRecv ob wb)) →
      sb (hrun H q Ψ W) (length H) y f →
      (y ∈ fends w ∧ ∃ en, Xs !! y = Some en ∧ fsp en f) ∨
      sb (ρ' (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [])) (length (H' (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []))) y f) ∧
    (∀ en, Xr !! y = Some en → fle en.2.1 f →
      sb (ρ' (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [])) (length (H' (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []))) y f).
  Proof.
    intros Hh.
    set (rs := RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []).
    pose proof (side_steps rs Hh (length H) ltac:(simpl; lia)) as [Hos1 Hf1].
    pose proof (side_steps rs Hh (S (length H)) ltac:(simpl; lia)) as [Hos2 Hf2].
    set (e1 := SPos q (EvOffer i (SSend o w)) Ψ W Xs).
    set (e2 := SPos q1 (EvOffer j (SRecv ob wb)) Ψ1 W Xr).
    assert (ρ' rs = hrun ((H ++ [e1]) ++ [e2]) q2 Ψ2 W') as Eρ by done.
    assert (length (H' rs) = S (S (length H))) as EL by (rewrite hpush_len; simpl; lia).
    assert (OpenRun.or_l (ρ' rs) (length H) = Some (EvOffer i (SSend o w)) ∧ or_X (ρ' rs) (length H) = Xs) as [Hl1 HX1].
    { rewrite Eρ, hrun_snoc_l, hrun_snoc_X by (rewrite length_app; simpl; lia). unfold e1. by rewrite hrun_len_l, hrun_len_X. }
    assert (OpenRun.or_l (ρ' rs) (S (length H)) = Some (EvOffer j (SRecv ob wb)) ∧ or_X (ρ' rs) (S (length H)) = Xr) as [Hl2 HX2].
    { rewrite Eρ. replace (S (length H)) with (length (H ++ [e1])) by (rewrite length_app; simpl; lia).
      by rewrite hrun_len_l, hrun_len_X. }
    rewrite EL. split.
    - intros Hns1 Hns2 Hsb. destruct (sb_step κ N _ _ (length H) y f Hos1 Hf1) as [(i' & o' & v' & Hl' & Hyv & Hb)|[_ Hs]].
      + intros ev E Hτ. rewrite Hl1 in E. injection E as <-. inversion Hτ.
      + by rewrite Hl1, lsubj_some.
      + by apply side_pre.
      + left. rewrite Hl1 in Hl'. injection Hl' as <- <- <-. split; [done|].
        destruct Hos1 as [(ev & w0 & Hl0 & [_ Hτ] & _)|[(i0 & σ & q0 & K & w0 & Hl0 & _ & _ & Ho & _ & _)|(_ & _ & Hl0 & _)]];
          rewrite Hl1 in Hl0; try discriminate.
        * injection Hl0 as <-. inversion Hτ.
        * injection Hl0 as <- <-. rewrite HX1 in Ho.
          assert (y ∈ dom Xs) as [en Hen]%elem_of_dom by (destruct Ho as (-> & -> & Ho); rewrite (xsend_dom κ N _ o w _ _ _ _ (conj eq_refl (conj eq_refl Ho))); done).
          exists en. split; [done|]. apply Hb. by rewrite HX1.
      + right. destruct (sb_step κ N _ _ (S (length H)) y f Hos2 Hf2) as [(i' & o' & v' & Hl' & _)|[_ Hs']]; [| | |by rewrite Hl2 in Hl'|done].
        * intros ev E Hτ. rewrite Hl2 in E. injection E as <-. inversion Hτ.
        * by rewrite Hl2, lsubj_some.
        * done.
    - intros en Hx Hle. apply (sb_arrive κ N _ _ (S (length H)) y f Hos2 Hf2 en); [by exists j, ob, wb|by rewrite HX2|done].
  Qed.
End side_tr.

(** ** A side across a composite position, with its data *)

Definition spost (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p0 : proc) (Af : world → policy) (W W' : world) (h h' : cend → cend) (H : list spos) (q : config) (Ψ : menv)
    (rs : list srec) (ev : event) : Prop :=
  hok κ N R Ψ0 p0 Af (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W' ∧
  chans_of (mproj (hend q Ψ rs).2) ## (hend q Ψ rs).1.1 ∧ dcomm h' ∧ cag h h' q Ψ ev ∧ csubj h' rs ev ∧ rtau1 rs.

Definition sbs (h : cend → cend) (H : list spos) (q : config) (Ψ : menv) (W : world) (e : cend) (f : fuel) : Prop :=
  ∃ y, h y = e ∧ sb (hrun H q Ψ W) (length H) y f.

Section core_side.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψ0 : menv) (p0 : proc) (Af : world → policy).
  Context (Hrp : rpol κ N T R Ψ0 p0 Af).
  Context (W W' : world) (h h' : cend → cend) (H : list spos) (q : config) (Ψ : menv) (ev : event).

  Local Notation post rs := (hrun (hpush W H q Ψ rs (map rX rs)) (hend q Ψ rs).1 (hend q Ψ rs).2 W').
  Local Notation postn rs := (length (hpush W H q Ψ rs (map rX rs))).

  Lemma rep_ok rs y e f : spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ rs ev → h y = e → ech e ∉ ev_subj ev →
    sb (hrun H q Ψ W) (length H) y f → h' y = e ∧ ∀ r, r ∈ rs → ech y ∉ ev_subj (rev_ev r).
  Proof.
    intros (_ & _ & Hdc & Hag & Hsj & _) E He Hsb.
    assert (h' y = e) as E' by (rewrite <-E; apply Hag; [exact (sb_held W H q Ψ y f Hsb)|by rewrite E]).
    split; [done|]. intros r Hr Hy. apply He. rewrite <-E', (ech_gch h' y Hdc). apply (Hsj r Hr). by apply elem_of_map_2.
  Qed.

  Lemma core_keep rs y e f : spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ rs ev → Forall rnomsg rs →
    h y = e → ech e ∉ ev_subj ev → sb (hrun H q Ψ W) (length H) y f → h' y = e ∧ sb (post rs) (postn rs) y f.
  Proof.
    intros Hs Hnm E He Hsb. destruct (rep_ok rs y e f Hs E He Hsb) as [E' Hns]. split; [done|].
    destruct Hs as (Hh & Hfr & _ & _ & _ & Hrt). by apply (side_keep κ N T R Ψ0 p0 Af Hrp W W' H q Ψ rs y f).
  Qed.

  Lemma core_send1 i o w Xs q1 Ψ1 y e f : spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ [RSend i o w Xs q1 Ψ1] ev →
    h y = e → ech e ∉ ev_subj ev → sb (hrun H q Ψ W) (length H) y f →
    (y ∈ fends w ∧ ∃ en, Xs !! y = Some en ∧ fsp en f) ∨
    (y ∉ fends w ∧ h' y = e ∧ sb (post [RSend i o w Xs q1 Ψ1]) (postn [RSend i o w Xs q1 Ψ1]) y f).
  Proof.
    intros Hs E He Hsb. destruct (rep_ok _ y e f Hs E He Hsb) as [E' Hns].
    destruct Hs as (Hh & _). destruct (side_send1 κ N T R Ψ0 p0 Af Hrp W W' H q Ψ i o w Xs q1 Ψ1 y f Hh) as [?|(? & ?)];
      [exact (Hns _ (proj2 (elem_of_cons _ _ _) (or_introl eq_refl)))|done|by left|by right].
  Qed.

  Lemma core_recv1 i o w Xr q1 Ψ1 y e f : spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ [ROff i (SRecv o w) Xr q1 Ψ1] ev →
    ((h y = e ∧ ech e ∉ ev_subj ev ∧ sb (hrun H q Ψ W) (length H) y f) ∨ (∃ en, Xr !! y = Some en ∧ fle en.2.1 f)) →
    sb (post [ROff i (SRecv o w) Xr q1 Ψ1]) (postn [ROff i (SRecv o w) Xr q1 Ψ1]) y f.
  Proof.
    intros Hs [(E & He & Hsb)|Ha].
    - destruct (rep_ok _ y e f Hs E He Hsb) as [E' Hns]. destruct Hs as (Hh & _).
      apply (side_recv1 κ N T R Ψ0 p0 Af Hrp W W' H q Ψ i o w Xr q1 Ψ1 y f Hh). left. split; [|done].
      exact (Hns _ (proj2 (elem_of_cons _ _ _) (or_introl eq_refl))).
    - destruct Hs as (Hh & _). apply (side_recv1 κ N T R Ψ0 p0 Af Hrp W W' H q Ψ i o w Xr q1 Ψ1 y f Hh). by right.
  Qed.

  Lemma core_two_a i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y e f :
    spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []) ev →
    h y = e → ech e ∉ ev_subj ev → sb (hrun H q Ψ W) (length H) y f →
    (y ∈ fends w ∧ ∃ en, Xs !! y = Some en ∧ fsp en f) ∨
    (h' y = e ∧ sb (post (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []))
      (postn (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [])) y f).
  Proof.
    intros Hs E He Hsb. destruct (rep_ok _ y e f Hs E He Hsb) as [E' Hns]. destruct Hs as (Hh & _).
    destruct (proj1 (side_two κ N T R Ψ0 p0 Af Hrp W W' H q Ψ i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y f Hh)) as [?|?];
      [exact (Hns _ (proj2 (elem_of_cons _ _ _) (or_introl eq_refl)))|exact (Hns _ (proj2 (elem_of_cons _ _ _) (or_intror (proj2 (elem_of_cons _ _ _) (or_introl eq_refl)))))|done|by left|by right].
  Qed.

  Lemma core_two_b i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y f en :
    spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []) ev →
    Xr !! y = Some en → fle en.2.1 f →
    sb (post (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: []))
      (postn (RSend i o w Xs q1 Ψ1 :: ROff j (SRecv ob wb) Xr q2 Ψ2 :: [])) y f.
  Proof.
    intros (Hh & _) Hx Hle. by apply (proj2 (side_two κ N T R Ψ0 p0 Af Hrp W W' H q Ψ i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y f Hh) en).
  Qed.

  (** The moved end of a send record is held: interface or restricted. *)
  Lemma send_rec_held i o w Xs q1 Ψ1 x : spost κ N T R Ψ0 p0 Af W W' h h' H q Ψ [RSend i o w Xs q1 Ψ1] ev →
    x ∈ dom Xs → held q Ψ x ∧ x ∈ fends w.
  Proof.
    intros (Hh & _) Hx.
    pose proof (side_steps κ N T R Ψ0 p0 Af Hrp W W' H q Ψ [RSend i o w Xs q1 Ψ1] Hh (length H) ltac:(simpl; lia)) as [Hos _].
    cbn [hpush hend map default head tail rq rΨ rev_ev rX fst snd id] in Hos.
    destruct Hos as [(ev' & w0 & Hl0 & [_ Hτ] & _)|[(i0 & σ & q0 & K & w0 & Hl0 & _ & _ & Ho & _ & _)|(_ & _ & Hl0 & _)]];
      rewrite hrun_len_l in Hl0; try discriminate.
    - injection Hl0 as <-. inversion Hτ.
    - injection Hl0 as <- <-. rewrite hrun_len_X, hrun_len_q, hrun_len_Ψ, hrun_len_W in Ho. cbn [sp_X sp_q sp_Ψ sp_W] in Ho.
      destruct Ho as (-> & -> & Ho). pose proof (conj (eq_refl W) (conj (eq_refl (∅ : gset chan)) Ho)) as Ho'.
      split; [exact (xsend_held κ N _ o w _ _ _ _ x Ho' Hx)|]. by rewrite <-(xsend_dom κ N _ o w _ _ _ _ Ho').
  Qed.
End core_side.

(** ** Both sides across a composite position *)

Section core.
  Context (κ : ctable) (N : fuel) (Tu Tt : ty) (R : world) (Ψu0 Ψt0 : menv) (pu pt : proc) (Afu Aft : world → policy).
  Context (Hru : rpol κ N Tu R Ψu0 pu Afu) (Hrt : rpol κ N Tt R Ψt0 pt Aft).
  Context (W W' : world) (hu ht hu' ht' : cend → cend) (Hu Ht : list spos) (qu qt : config) (Ψu Ψt : menv)
    (ev : event) (X : menv).

  Local Notation sbu' ru := (sbs hu' (hpush W Hu qu Ψu ru (map rX ru)) (hend qu Ψu ru).1 (hend qu Ψu ru).2 W').
  Local Notation sbt' rt := (sbs ht' (hpush W Ht qt Ψt rt (map rX rt)) (hend qt Ψt rt).1 (hend qt Ψt rt).2 W').

  Lemma core_nil_t e f : spost κ N Tt R Ψt0 pt Aft W W' ht ht' Ht qt Ψt [] ev → ech e ∉ ev_subj ev →
    sbs ht Ht qt Ψt W e f → sbt' [] e f.
  Proof.
    intros Spt He (y & E & Hsb). exists y.
    exact (core_keep κ N Tt R Ψt0 pt Aft Hrt W W' ht ht' Ht qt Ψt ev [] y e f Spt (Forall_nil _) E He Hsb).
  Qed.

  (** A position of the stretch keeps a representative. *)
  Lemma core_step ru rt e f (q q' : config) :
    spost κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu ru ev → spost κ N Tt R Ψt0 pt Aft W W' ht ht' Ht qt Ψt rt ev →
    cfl1 ev X hu hu' ht' ru rt →
    (∀ i o v, ev = EvOffer i (SSend o v) → q'.1 = q.1 ∖ fchans v) → ech e ∈ q'.1 → ech e ∉ ev_subj ev →
    sbs hu Hu qu Ψu W e f ∨ sbs ht Ht qt Ψt W e f → sbu' ru e f ∨ sbt' rt e f.
  Proof.
    intros Spu Spt Hfl Hrm He' He Hpre.
    destruct Hfl as [(i & o & w & Xs & q1 & Ψ1 & -> & -> & Eev & EX)
                    |[(i & o & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & _ & Hfl)
                    |[(i & o & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & _ & Hfl)
                    |(i & o & w & Xr & q1 & Ψ1 & -> & -> & _ & _ & _)]]].
    - (* a send to the outside *)
      destruct Hpre as [(y & E & Hsb)|Hb]; [|right; by apply core_nil_t].
      destruct (core_send1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xs q1 Ψ1 y e f Spu E He Hsb)
        as [(Hyw & _)|(_ & E' & Hs')]; [|left; by exists y].
      exfalso. assert (hu' y = e) as E' by (by destruct (rep_ok κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu ev _ y e f Spu E He Hsb)).
      rewrite (Hrm _ _ _ Eev) in He'. apply elem_of_difference in He' as [_ Hn]. apply Hn.
      apply fchans_elem. exists e. split; [|done]. rewrite fends_emap, <-E'. by apply elem_of_map_2.
    - (* a message across the cut *)
      destruct Hpre as [(y & E & Hsb)|(y & E & Hsb)].
      + destruct (core_send1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xs q1 Ψ1 y e f Spu E He Hsb)
          as [(Hyw & en & Hx & Hle)|(_ & E' & Hs')]; [|left; by exists y].
        right. destruct (Hfl y en Hx) as (y' & Ey' & Hy'). exists y'. split; [by rewrite Ey'|].
        apply (core_recv1 κ N Tt R Ψt0 pt Aft Hrt W W' ht ht' Ht qt Ψt ev j ob wb Xr q2 Ψ2 y' e f Spt).
        right. exists en. split; [done|]. eapply fle_trans; [exact (fsp_le _ _ Hle)|apply ftick_le].
      + right. exists y. split; [by destruct (rep_ok κ N Tt R Ψt0 pt Aft W W' ht ht' Ht qt Ψt ev _ y e f Spt E He Hsb)|].
        apply (core_recv1 κ N Tt R Ψt0 pt Aft Hrt W W' ht ht' Ht qt Ψt ev j ob wb Xr q2 Ψ2 y e f Spt). by left.
    - (* a message on a fused pair *)
      destruct Hpre as [(y & E & Hsb)|Hb]; [|right; by apply core_nil_t].
      left. destruct (core_two_a κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y e f Spu E He Hsb)
        as [(Hyw & en & Hx & Hle)|(E' & Hs')]; [|by exists y].
      destruct (Hfl y en Hx) as (y' & Ey' & Hy'). exists y'. split; [by rewrite Ey'|].
      apply (core_two_b κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xs q1 Ψ1 j ob wb Xr q2 Ψ2 y' f en Spu Hy').
      eapply fle_trans; [exact (fsp_le _ _ Hle)|apply ftick_le].
    - (* a receive from the outside *)
      destruct Hpre as [(y & E & Hsb)|Hb]; [|right; by apply core_nil_t].
      left. exists y. split; [by destruct (rep_ok κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu ev _ y e f Spu E He Hsb)|].
      apply (core_recv1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xr q1 Ψ1 y e f Spu). by left.
  Qed.

  (** The receive that starts the stretch: an arriving end. *)
  Lemma core_arrive ru rt e en : spost κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu ru ev →
    cfl1 ev X hu hu' ht' ru rt → (∃ i o w, ev = EvOffer i (SRecv o w)) → X !! e = Some en → sbu' ru e en.2.1.
  Proof.
    intros Spu Hfl (i0 & o0 & w0 & Eev) Hx.
    destruct Hfl as [(i & o & w & Xs & q1 & Ψ1 & -> & -> & Eev' & _)
                    |[(i & o & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & (i' & j' & σ' & Eev') & _)
                    |[(i & o & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & (i' & j' & σ' & Eev') & _)
                    |(i & o & w & Xr & q1 & Ψ1 & -> & -> & _ & _ & Hf2)]]]; try (rewrite Eev in Eev'; discriminate).
    destruct (Hf2 e en Hx) as (u & Eu & Hu'). exists u. split; [done|].
    apply (core_recv1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu ev i o w Xr q1 Ψ1 u e en.2.1 Spu).
    right. exists en. split; [done|apply fle_refl].
  Qed.
End core.

(** ** At the composite's send *)

Section core_final.
  Context (κ : ctable) (N : fuel) (Tu Tt : ty) (R : world) (Ψu0 Ψt0 : menv) (pu pt : proc) (Afu Aft : world → policy).
  Context (Hru : rpol κ N Tu R Ψu0 pu Afu) (Hrt : rpol κ N Tt R Ψt0 pt Aft).
  Context (W W' : world) (hu ht hu' ht' : cend → cend) (Hu Ht : list spos) (qu qt : config) (Ψu Ψt : menv).

  Local Notation qu' ru := (hend qu Ψu ru).1.
  Local Notation Ψu' ru := (hend qu Ψu ru).2.
  Local Notation qt' rt := (hend qt Ψt rt).1.
  Local Notation Ψt' rt := (hend qt Ψt rt).2.

  (** The composite's payload environment and the ends that join its
      interface, from the sending side. *)
  Lemma core_final ev X ru rt e f i o v :
    spost κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu ru ev → spost κ N Tt R Ψt0 pt Aft W W' ht ht' Ht qt Ψt rt ev →
    cfl1 ev X hu hu' ht' ru rt → ev = EvOffer i (SSend o v) →
    (∀ x y, held qu Ψu x → held qu Ψu y → hu x = hu y → x = y) → (∀ x y, held qu Ψu x → held qt Ψt y → hu x ≠ ht y) →
    (∀ x y, held (qu' ru) (Ψu' ru) x → held (qu' ru) (Ψu' ru) y → hu' x = hu' y → x = y) →
    (∀ x y, held (qt' rt) (Ψt' rt) x → held (qt' rt) (Ψt' rt) y → ht' x = ht' y → x = y) →
    (∀ x y, held (qu' ru) (Ψu' ru) x → held (qt' rt) (Ψt' rt) y → hu' x ≠ ht' y) →
    ech e ∉ ev_subj ev → sbs hu Hu qu Ψu W e f ∨ sbs ht Ht qt Ψt W e f →
    (∀ en, X !! e = Some en → fsp en f) ∧
    (e ∉ fends v → ∀ en, (∃ z, (hu' z = e ∧ Ψu' ru !! z = Some en) ∨ (ht' z = e ∧ Ψt' rt !! z = Some en)) → fle en.2.1 f).
  Proof.
    intros Spu Spt Hfl -> Uu Uut Uu' Ut' Uut' He Hpre.
    destruct Hfl as [(i0 & o0 & w & Xs & q1 & Ψ1 & -> & -> & Eev & ->)
                    |[(i0 & o0 & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & (i' & j' & σ' & Eev) & _)
                    |[(i0 & o0 & w & Xs & q1 & Ψ1 & j & ob & wb & Xr & q2 & Ψ2 & -> & -> & (i' & j' & σ' & Eev) & _)
                    |(i0 & o0 & w & Xr & q1 & Ψ1 & -> & -> & (i' & o' & w' & Eev) & _ & _)]]]; try discriminate.
    injection Eev as <- Eo Ev.
    split.
    - intros en (x & -> & Hx)%gren_lookup_inv.
      destruct (send_rec_held κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu _ i o0 w Xs q1 Ψ1 x Spu (elem_of_dom_2 _ _ _ Hx))
        as [Hhx Hxw].
      destruct Hpre as [(y & E & Hsb)|(y & E & Hsb)].
      + assert (x = y) as <- by (apply Uu; [done|exact (sb_held W Hu qu Ψu y f Hsb)|done]).
        destruct (core_send1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu _ i o0 w Xs q1 Ψ1 x (hu x) f Spu
          eq_refl He Hsb) as [(_ & en' & Hx' & Hle)|(Hn & _)]; [|done].
        rewrite Hx in Hx'. by injection Hx' as ->.
      + exfalso. apply (Uut x y Hhx (sb_held W Ht qt Ψt y f Hsb)). done.
    - intros Hev en (z & Hz).
      assert (∃ y, ((hu' y = e ∧ sb (hrun (hpush W Hu qu Ψu [RSend i o0 w Xs q1 Ψ1] (map rX [RSend i o0 w Xs q1 Ψ1])) q1 Ψ1 W')
                      (length (hpush W Hu qu Ψu [RSend i o0 w Xs q1 Ψ1] (map rX [RSend i o0 w Xs q1 Ψ1]))) y f)) ∨
                   (ht' y = e ∧ sb (hrun Ht qt Ψt W') (length Ht) y f)) as (y & Hy).
      { destruct Hpre as [(y & E & Hsb)|(y & E & Hsb)].
        - destruct (core_send1 κ N Tu R Ψu0 pu Afu Hru W W' hu hu' Hu qu Ψu _ i o0 w Xs q1 Ψ1 y e f Spu
            E He Hsb) as [(Hyw & _)|(_ & E' & Hs')].
          + exfalso. apply Hev. rewrite Ev, fends_emap.
            destruct (rep_ok κ N Tu R Ψu0 pu Afu W W' hu hu' Hu qu Ψu _ _ y e f Spu E He Hsb) as [<- _]. by apply elem_of_map_2.
          + exists y. by left.
        - exists y. right. exact (core_keep κ N Tt R Ψt0 pt Aft Hrt W W' ht ht' Ht qt Ψt _ [] y e f Spt (Forall_nil _) E He Hsb). }
      destruct Spu as (_ & Fu & _). destruct Spt as (_ & Ft & _). cbn [hend rq rΨ fst snd] in Fu, Ft, Uu', Ut', Uut', Hz.
      cbn [hpush hend map default head tail rq rΨ rev_ev rX fst snd id] in Hy.
      destruct Hy as [(Ey & Hsb)|(Ey & Hsb)];
        [pose proof (sb_held W' (Hu ++ [SPos qu (EvOffer i (SSend o0 w)) Ψu W Xs]) q1 Ψ1 y f) as Hhy
        |pose proof (sb_held W' Ht qt Ψt y f Hsb) as Hhy].
      + rewrite length_app in Hsb, Hhy. simpl in Hsb, Hhy.
        replace (length Hu + 1) with (length (Hu ++ [SPos qu (EvOffer i (SSend o0 w)) Ψu W Xs])) in Hsb, Hhy by (rewrite length_app; done).
        specialize (Hhy Hsb).
        destruct (hrun_ge (Hu ++ [SPos qu (EvOffer i (SSend o0 w)) Ψu W Xs]) q1 Ψ1 W' _ (le_n _)) as (Eq & _ & EΨ & _).
        destruct Hz as [(Ez & Hz)|(Ez & Hz)].
        * assert (z = y) as -> by (apply Uu'; [left; by eapply elem_of_dom_2|done|by rewrite Ez, Ey]).
          destruct Hsb as [(en' & H1 & H2 & _)|(j0 & fs & Hq & _)].
          -- rewrite EΨ, Hz in H1. by injection H1 as ->.
          -- exfalso. apply (Fu (ech y)); [apply chans_mproj; by eapply elem_of_dom_2|]. rewrite <-Eq. by eapply quiet_in.
        * exfalso. apply (Uut' y z Hhy (or_introl (elem_of_dom_2 _ _ _ Hz))). by rewrite Ey, Ez.
      + destruct (hrun_ge Ht qt Ψt W' _ (le_n _)) as (Eq & _ & EΨ & _).
        destruct Hz as [(Ez & Hz)|(Ez & Hz)].
        * exfalso. apply (Uut' z y (or_introl (elem_of_dom_2 _ _ _ Hz)) Hhy). by rewrite Ey, Ez.
        * assert (z = y) as -> by (apply Ut'; [left; by eapply elem_of_dom_2|done|by rewrite Ez, Ey]).
          destruct Hsb as [(en' & H1 & H2 & _)|(j0 & fs & Hq & _)].
          -- rewrite EΨ, Hz in H1. by injection H1 as ->.
          -- exfalso. apply (Ft (ech y)); [apply chans_mproj; by eapply elem_of_dom_2|]. rewrite <-Eq. by eapply quiet_in.
  Qed.
End core_final.

(** ** The composite's quiet ends have representatives *)

Definition cin (s : cst) (W : world) (e : cend) (f : fuel) : Prop :=
  sbs (c_ha s) (c_Ha s) (c_qa s) (c_Ψa s) W e f ∨ sbs (c_hb s) (c_Hb s) (c_qb s) (c_Ψb s) W e f.

Section comp_f2.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 : menv) (pa pb : proc) (Af Bf : world → policy).
  Context (HAf : rpol κ N T R Ψa0 pa Af) (HBf : rpol κ N TUnit R Ψb0 pb Bf).

  Local Notation I := (cinv κ N T R Ψa0 Ψb0 pa pb Af Bf).

  Lemma cinv_cut q Ψ W s : I q Ψ W s → ∃ Ψs, cutinv N (c_ha s) (c_hb s) (c_Ψa s) (c_Ψb s) Ψs (c_qa s) (c_qb s) q ∧
    csplit (c_ha s) (c_hb s) (c_qa s) (c_qb s) q ∧ mle Ψs Ψ.
  Proof. by intros (_ & [HJ _] & _). Qed.

  Lemma cinv_free q Ψ W s : I q Ψ W s →
    chans_of (mproj (c_Ψa s)) ## (c_qa s).1 ∧ chans_of (mproj (c_Ψb s)) ## (c_qb s).1 ∧ dcomm (c_ha s) ∧ dcomm (c_hb s).
  Proof.
    intros (Ψs & Hc & Hcs & _)%cinv_cut. split_and!.
    - exact (cutinv_side_free _ _ _ _ _ _ _ _ _ Hc Hcs).
    - exact (cutinv_side_free _ _ _ _ _ _ _ _ _ (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs)).
    - by destruct Hcs.
    - by destruct Hcs as (_ & ? & _).
  Qed.

  Lemma cinv_uniq q Ψ W s : I q Ψ W s →
    (∀ x y, held (c_qa s) (c_Ψa s) x → held (c_qa s) (c_Ψa s) y → c_ha s x = c_ha s y → x = y) ∧
    (∀ x y, held (c_qb s) (c_Ψb s) x → held (c_qb s) (c_Ψb s) y → c_hb s x = c_hb s y → x = y) ∧
    (∀ x y, held (c_qa s) (c_Ψa s) x → held (c_qb s) (c_Ψb s) y → c_ha s x ≠ c_hb s y) ∧
    (∀ x y, held (c_qb s) (c_Ψb s) x → held (c_qa s) (c_Ψa s) y → c_hb s x ≠ c_ha s y).
  Proof.
    intros (Ψs & Hc & Hcs & _)%cinv_cut. split_and!.
    - intros x y. exact (rep_uniq_a N _ _ _ _ Ψs _ _ q x y Hc Hcs).
    - intros x y. exact (rep_uniq_a N _ _ _ _ Ψs _ _ q x y (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs)).
    - intros x y. exact (rep_uniq_ab N _ _ _ _ Ψs _ _ q x y Hc Hcs).
    - intros x y. exact (rep_uniq_ab N _ _ _ _ Ψs _ _ q x y (cutinv_sym _ _ _ _ _ _ _ _ _ Hc) (csplit_sym _ _ _ _ _ Hcs)).
  Qed.

  (** The data of both sides across a position. *)
  Lemma cpost s q Ψ W ev X q' Ψ' W' s' : I q' Ψ' W' s' → cextra s q Ψ W (Some ev) X q' Ψ' W' s' →
    ∃ ra rb, spost κ N T R Ψa0 pa Af W W' (c_ha s) (c_ha s') (c_Ha s) (c_qa s) (c_Ψa s) ra ev ∧
      spost κ N TUnit R Ψb0 pb Bf W W' (c_hb s) (c_hb s') (c_Hb s) (c_qb s) (c_Ψb s) rb ev ∧
      ((Forall rnomsg ra ∧ Forall rnomsg rb ∧ (∀ i o w, ev ≠ EvOffer i (SRecv o w)) ∧ (∀ i o w, ev ≠ EvOffer i (SSend o w))) ∨
        cfl1 ev X (c_ha s) (c_ha s') (c_hb s') ra rb ∨ cfl1 ev X (c_hb s) (c_hb s') (c_ha s') rb ra) ∧
      (∀ i o v, ev = EvOffer i (SSend o v) → q'.1 = q.1 ∖ fchans v) ∧
      c_Ha s' = hpush W (c_Ha s) (c_qa s) (c_Ψa s) ra (map rX ra) ∧
      c_qa s' = (hend (c_qa s) (c_Ψa s) ra).1 ∧ c_Ψa s' = (hend (c_qa s) (c_Ψa s) ra).2 ∧
      c_Hb s' = hpush W (c_Hb s) (c_qb s) (c_Ψb s) rb (map rX rb) ∧
      c_qb s' = (hend (c_qb s) (c_Ψb s) rb).1 ∧ c_Ψb s' = (hend (c_qb s) (c_Ψb s) rb).2.
  Proof.
    intros Hi' (ra & rb & Ea & Eqa & Eb & Eqb & (Hsa & Hsb & Hga & Hgb & Hfl) & Hta & Htb & Hrm).
    destruct (cinv_free _ _ _ _ Hi') as (Fa & Fb & Da & Db).
    destruct Hi' as (_ & _ & _ & _ & _ & _ & Hha & Hhb).
    pose proof (f_equal fst Eqa) as Eqa1. pose proof (f_equal snd Eqa) as Eqa2.
    pose proof (f_equal fst Eqb) as Eqb1. pose proof (f_equal snd Eqb) as Eqb2. simpl in Eqa1, Eqa2, Eqb1, Eqb2.
    exists ra, rb. split_and!; try done.
    - split_and!; try done.
      + by rewrite <-Ea, <-Eqa1, <-Eqa2.
      + by rewrite <-Eqa1, <-Eqa2.
    - split_and!; try done.
      + by rewrite <-Eb, <-Eqb1, <-Eqb2.
      + by rewrite <-Eqb1, <-Eqb2.
  Qed.

  Lemma cin_W s W W' e f : cin s W e f → cin s W' e f.
  Proof. intros H. exact H. Qed.

  (** A position of the stretch keeps a representative. *)
  Lemma cin_step s q Ψ W ev X q' Ψ' W' s' e f : I q' Ψ' W' s' → cextra s q Ψ W (Some ev) X q' Ψ' W' s' →
    ech e ∈ q'.1 → ech e ∉ ev_subj ev → cin s W e f → cin s' W' e f.
  Proof.
    intros Hi' Hx He' He Hc.
    destruct (cpost s q Ψ W ev X q' Ψ' W' s' Hi' Hx) as (ra & rb & Spa & Spb & Hfl & Hrm & Ea & Eqa & EΨa & Eb & Eqb & EΨb).
    unfold cin. rewrite Ea, Eqa, EΨa, Eb, Eqb, EΨb.
    destruct Hfl as [(Fa & Fb & _ & _)|[Hfa|Hfb]].
    - destruct Hc as [(y & E & Hsb)|(y & E & Hsb)].
      + left. exists y. exact (core_keep κ N T R Ψa0 pa Af HAf W W' _ _ _ _ _ _ ra y e f Spa Fa E He Hsb).
      + right. exists y. exact (core_keep κ N TUnit R Ψb0 pb Bf HBf W W' _ _ _ _ _ _ rb y e f Spb Fb E He Hsb).
    - exact (core_step κ N T TUnit R Ψa0 Ψb0 pa pb Af Bf HAf HBf W W' _ _ _ _ _ _ _ _ _ _ ev X ra rb e f q q' Spa Spb Hfa Hrm He' He Hc).
    - apply or_comm. apply (core_step κ N TUnit T R Ψb0 Ψa0 pb pa Bf Af HBf HAf W W' _ _ _ _ _ _ _ _ _ _ ev X rb ra e f q q' Spb Spa Hfb Hrm He' He).
      by apply or_comm.
  Qed.

  (** A composite interface end is a side interface end with a view at
      most the composite's. *)
  Lemma cin_iface q Ψ W s e en : I q Ψ W s → Ψ !! e = Some en → cin s W e en.2.1.
  Proof.
    intros Hi HΨ. destruct (cinv_free _ _ _ _ Hi) as (Fa & Fb & _ & _).
    destruct (cinv_cut _ _ _ _ Hi) as (Ψs & Hc & _ & Hle).
    destruct (mle_lookup_r _ _ _ _ Hle HΨ) as (ens & Hs & (_ & Hf & _)).
    destruct Hc as [_ _ Hd Hi0 _ _ _ _ _]. rewrite Hi0 in Hs. apply ifilt_lookup in Hs as [HU _].
    apply (cU_lookup _ _ _ _ _ _ Hd) in HU as [HU|HU]; apply gren_lookup_inv in HU as (y & -> & Hy); [left|right]; exists y;
      (split; [done|]); left; exists ens; [destruct (hrun_ge (c_Ha s) (c_qa s) (c_Ψa s) W _ (le_n _)) as (Eq & _ & EΨ & _)
                                         |destruct (hrun_ge (c_Hb s) (c_qb s) (c_Ψb s) W _ (le_n _)) as (Eq & _ & EΨ & _)];
      rewrite Eq, EΨ; (split; [done|]); (split; [done|]); intros Hy'; [apply (Fa (ech y))|apply (Fb (ech y))];
      try done; apply chans_mproj; by eapply elem_of_dom_2.
  Qed.

  (** The receive that starts the stretch gives a representative. *)
  Lemma cin_base s q Ψ W i o w X q' Ψ' W' s' e f : I q Ψ W s → I q' Ψ' W' s' →
    cextra s q Ψ W (Some (EvOffer i (SRecv o w))) X q' Ψ' W' s' → ech e ∈ q'.1 →
    ((∃ en, X !! e = Some en ∧ f = en.2.1) ∨
     (X !! e = None ∧ ech e ∉ ev_subj (EvOffer i (SRecv o w)) ∧ ∃ en, Ψ !! e = Some en ∧ f = en.2.1)) →
    cin s' W' e f.
  Proof.
    intros Hi Hi' Hx He' Hq.
    destruct (cpost s q Ψ W _ X q' Ψ' W' s' Hi' Hx) as (ra & rb & Spa & Spb & Hfl & Hrm & Ea & Eqa & EΨa & Eb & Eqb & EΨb).
    unfold cin. rewrite Ea, Eqa, EΨa, Eb, Eqb, EΨb.
    destruct Hfl as [(_ & _ & Hnr & _)|[Hfa|Hfb]]; [by destruct (Hnr i o w)| |].
    - destruct Hq as [(en & Hx' & ->)|(_ & He & en & HΨ & ->)].
      + left. exact (core_arrive κ N T R Ψa0 pa Af HAf W W' _ _ _ _ _ _ _ X ra rb e en Spa Hfa
          ltac:(by exists i, o, w) Hx').
      + exact (core_step κ N T TUnit R Ψa0 Ψb0 pa pb Af Bf HAf HBf W W' _ _ _ _ _ _ _ _ _ _ _ X ra rb e en.2.1 q q' Spa Spb Hfa Hrm He' He
          (cin_iface q Ψ W s e en Hi HΨ)).
    - destruct Hq as [(en & Hx' & ->)|(_ & He & en & HΨ & ->)].
      + right. exact (core_arrive κ N TUnit R Ψb0 pb Bf HBf W W' _ _ _ _ _ _ _ X rb ra e en Spb Hfb
          ltac:(by exists i, o, w) Hx').
      + apply or_comm. apply (core_step κ N TUnit T R Ψb0 Ψa0 pb pa Bf Af HBf HAf W W' _ _ _ _ _ _ _ _ _ _ _ X rb ra e en.2.1 q q' Spb Spa Hfb Hrm He' He).
        apply or_comm. exact (cin_iface q Ψ W s e en Hi HΨ).
  Qed.

  (** Along the quiet stretch of e. *)
  Lemma cin_quiet (ρ : orun) (sk : nat → cst) k j e f :
    (∀ m, m ≤ k → I (or_q ρ m) (or_Ψ ρ m) (or_W ρ m) (sk m)) →
    (∀ m, m < k → cextra (sk m) (or_q ρ m) (or_Ψ ρ m) (or_W ρ m) (OpenRun.or_l ρ m) (or_X ρ m) (or_q ρ (S m)) (or_Ψ ρ (S m))
       (or_W ρ (S m)) (sk (S m))) →
    quiet ρ j k e f → ∀ m, j < m → m ≤ k → cin (sk m) (or_W ρ m) e f.
  Proof.
    intros HI HX (Hjk & (Hl & Hcq & Hx) & Hr & Hn). induction m as [|m IH]; intros H1 H2; [lia|].
    destruct (decide (j = m)) as [<-|Hne].
    - destruct Hl as (i & o & w & Hl). pose proof (HX j ltac:(lia)) as Hxj. rewrite Hl in Hxj.
      apply (cin_base (sk j) _ _ _ i o w _ _ _ _ (sk (S j)) e f (HI j ltac:(lia)) (HI (S j) H2) Hxj (Hr (S j) ltac:(lia) H2)).
      destruct Hx as [(en & Hx & ->)|(Hx & Hs & en & HΨ & ->)]; [left; by exists en|right; split_and!; [done| |by exists en]].
      by rewrite Hl in Hs.
    - pose proof (HX m ltac:(lia)) as Hxm. pose proof (Hn m ltac:(lia) ltac:(lia)) as Hs.
      destruct (OpenRun.or_l ρ m) as [ev|] eqn:Hlm.
      + apply (cin_step (sk m) _ _ _ ev _ _ _ _ (sk (S m)) e f (HI (S m) H2) Hxm (Hr (S m) ltac:(lia) H2)); [done|].
        apply IH; lia.
      + cbn in Hxm. rewrite Hxm. apply (cin_W _ (or_W ρ m)). apply IH; lia.
  Qed.

  Lemma quiet_osx ρ k X' j e f : quiet (osx ρ k X') j k e f → quiet ρ j k e f.
  Proof.
    intros (Hjk & (Hl & Hcq & Hx) & Hr & Hn). split_and!; [done| |done|done].
    split_and!; [done|done|]. cbn [osx or_X] in Hx. by rewrite decide_False in Hx by lia.
  Qed.
End comp_f2.

(** ** F2 of the composite *)

Section f2_holds.
  Context (κ : ctable) (N : fuel) (T : ty) (R : world) (Ψa0 Ψb0 Ψ0 : menv) (pa pb p : proc).
  Context (HT : tfree T).

  Theorem cF2_holds : cF2 κ N T R Ψa0 Ψb0 Ψ0 pa pb p.
  Proof.
    intros Af Bf HAf HBf ρ k sk i o v HI HS Hl Hst.
    pose proof (λ R' H, proj1 (HAf R' H)) as HAc. pose proof (λ R' H, proj1 (proj2 (HAf R' H))) as HAt.
    pose proof (λ R' H, proj1 (proj2 (proj2 (HAf R' H)))) as HAv.
    pose proof (λ R' H, proj1 (HBf R' H)) as HBc. pose proof (λ R' H, proj1 (proj2 (HBf R' H))) as HBt.
    pose proof (λ R' H, proj1 (proj2 (proj2 (HBf R' H)))) as HBv.
    destruct (cinv_comp κ N T R Ψa0 Ψb0 pa pb Af Bf HAc HAt HAv HBc HBt HBv HT (or_q ρ k) (or_Ψ ρ k) (or_W ρ k) (sk k)
      (EvOffer i (SSend o v)) (or_X ρ k) (or_q ρ (S k)) (HI k (le_n k)) Hst ltac:(right; by exists i, o, v))
      as (w & Ψ' & s' & X' & Hcc & HP & Hsu & Hex & Hi' & _ & Hsx).
    destruct Hcc as [(Hτ & _)|(i' & o' & v' & [= <- <- <-] & _ & ->)]; [inversion Hτ|].
    destruct (Hsx i o v eq_refl) as [HoX Hjoin].
    exists Ψ', X', s'. split; [done|]. split; [done|]. split; [split; [done|done]|]. split; [done|].
    intros i' o' v' e j f Hl' Hq. cbn [osx OpenRun.or_l] in Hl'. rewrite Hl in Hl'. injection Hl' as <- <- <-.
    cbn [osx or_X]. rewrite decide_True by done.
    apply quiet_osx in Hq.
    assert (cin (sk k) (or_W ρ k) e f) as Hc.
    { apply (cin_quiet κ N T R Ψa0 Ψb0 pa pb Af Bf HAf HBf ρ sk k j e f HI (λ m Hm, proj2 (HS m Hm)) Hq k); [|done].
      by destruct Hq. }
    assert (ech e ∈ (or_q ρ k).1) as Heq by (by eapply quiet_in).
    assert (ech e ∉ ev_subj (EvOffer i (SSend o v))) as He.
    { intros Hs. simpl in Hs. apply elem_of_singleton in Hs.
      destruct HoX as (_ & _ & S0 & x & fm & m0 & U & S1 & Ψv & Ψr & Θe & Σe & Ψe & HΨo & _).
      apply (jinv_free N (or_Ψ ρ k) _ _ _ _ _ _ _ o (proj1 (proj1 (proj2 (HI k (le_n k)))))); [by eapply elem_of_dom_2|].
      by rewrite <-Hs. }
    assert (e ∉ dom (or_Ψ ρ k)) as HeΨ by (intros Hd; exact (jinv_free N _ _ _ _ _ _ _ _ e (proj1 (proj1 (proj2 (HI k (le_n k))))) Hd Heq)).
    destruct (cpost κ N T R Ψa0 Ψb0 pa pb Af Bf (sk k) _ _ _ _ X' _ _ _ s' Hi' Hex)
      as (ra & rb & Spa & Spb & Hfl & Hrm & Ea & Eqa & EΨa & Eb & Eqb & EΨb).
    destruct (cinv_uniq κ N T R Ψa0 Ψb0 pa pb Af Bf _ _ _ _ (HI k (le_n k))) as (Ua & Ub & Uab & Uba).
    destruct (cinv_uniq κ N T R Ψa0 Ψb0 pa pb Af Bf _ _ _ _ Hi') as (Ua' & Ub' & Uab' & Uba').
    rewrite Eqa, EΨa in Ua'. rewrite Eqb, EΨb in Ub'. rewrite Eqa, EΨa, Eqb, EΨb in Uab'. rewrite Eqa, EΨa, Eqb, EΨb in Uba'.
    assert (∀ en, Ψ' !! e = Some en → ∃ z, (c_ha s' z = e ∧ c_Ψa s' !! z = Some en) ∨ (c_hb s' z = e ∧ c_Ψb s' !! z = Some en)) as Hz.
    { intros en Hen. pose proof (Hjoin e en HeΨ Hen) as HU.
      destruct (cinv_cut κ N T R Ψa0 Ψb0 pa pb Af Bf _ _ _ _ Hi') as (Ψs' & [_ _ Hd' _ _ _ _ _ _] & _).
      apply (cU_lookup _ _ _ _ _ _ Hd') in HU as [HU|HU]; apply gren_lookup_inv in HU as (z & Ez & Hz); exists z; [left|right]; done. }
    rewrite EΨa, EΨb in Hz.
    destruct Hfl as [(_ & _ & _ & Hns)|[Hfa|Hfb]]; [by destruct (Hns i o v)| |].
    - destruct (core_final κ N T TUnit R Ψa0 Ψb0 pa pb Af Bf HAf HBf (or_W ρ k) (or_W ρ k) _ _ _ _ _ _ _ _ _ _ _ X' ra rb e f i o v
        Spa Spb Hfa eq_refl Ua Uab Ua' Ub' Uab' He Hc) as [H1 H2].
      split; [intros _ en Hen; by apply H1|]. intros Hev en Hen. apply (H2 Hev en (Hz en Hen)).
    - destruct (core_final κ N TUnit T R Ψb0 Ψa0 pb pa Bf Af HBf HAf (or_W ρ k) (or_W ρ k) _ _ _ _ _ _ _ _ _ _ _ X' rb ra e f i o v
        Spb Spa Hfb eq_refl Ub Uba Ub' Ua' Uba' He (proj1 (or_comm _ _) Hc)) as [H1 H2].
      split; [intros _ en Hen; by apply H1|]. intros Hev en Hen. destruct (Hz en Hen) as (z & [Hz'|Hz']); apply (H2 Hev en); exists z; [right|left]; done.
  Qed.
End f2_holds.
