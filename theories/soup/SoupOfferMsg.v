(** * The soup across a receive and a send to the interface (P_LF v2, stage 3)

    A receive of thread i on the interface end o adds the received ends
    Ψin to its holdings, at their counters and tickets, and the channels
    whose two ends meet become restricted ([ooffer_recv]). The soup moves
    to the world the environment grew to. A send removes the moved ends,
    and the partners of the moved restricted ends join the interface
    ([ooffer_send]). *)

From stdpp Require Import relations.
From GV Require Export soup.SoupOffer soup.PSoup.
From GV Require Import compat.PTerm.

(** ** Consistency after an action on an interface end *)

Section act_cons.
  Context (N : nat) (η : iann) (Σ : senv) (n : Ix) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  Lemma osoup_act_cons i e' o h v Ws' :
    K !! o = Some h → h.(h_th) = i → ech o ∉ C → is_Some (Mq !! i) →
    soup_consistent (Some N) η (<[o := v]> Σ)
      (LFState (C, <[i := e']> Mq) (kact o i v.2 (ktick i i ∅ K)) Ws') (<[o := v]> A).
  Proof.
    intros Ho Hi Hc _. pose proof (o_dA _ _ _ _ _ _ _ _ _ _ _ _ Hs) as Hd.
    set (K0 := ktick i i ∅ K).
    assert (HK0 : K0 !! o = Some (htick h)).
    { unfold K0, ktick. rewrite lookup_kmod, Ho. simpl. rewrite decide_True; [done|]. split; [by left|set_solver]. }
    assert (Hcap : kcap K0 o = h.(h_cap)) by (rewrite (kcap_lookup _ _ _ HK0); done).
    unfold kact. rewrite Hcap.
    assert (HdK0 : dom K0 = dom K) by (unfold K0, ktick; by rewrite dom_kmod).
    assert (HdK : dom (<[o := Hold i v.2 h.(h_cap) h.(h_cap)]> K0) = dom K).
    { rewrite dom_insert_L, HdK0. apply elem_of_dom_2 in Ho. set_solver. }
    assert (Hcm : ∀ o0, ech o0 ∈ C → o ≠ o0) by (intros o0 H0 <-; done).
    split_and!; simpl.
    - rewrite !fmap_insert. simpl. f_equal. apply map_eq. intros o0. rewrite !lookup_fmap. unfold K0, ktick.
      rewrite lookup_kmod. pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs o0) as Hp. cbn [s_K] in Hp.
      rewrite Hp. destruct (K !! o0); simpl; [|done]. by case_decide.
    - intros o0 h0 Ho0. rewrite lookup_insert_is_Some'. apply lookup_insert_Some in Ho0 as [[<- <-]|[_ Ho0]];
        [by left|]. unfold K0, ktick in Ho0. rewrite lookup_kmod in Ho0. apply fmap_Some in Ho0 as (h1 & Ho1 & ->).
      case_decide; simpl; (destruct (decide (i = h1.(h_th))); [by left|right; exact (os_owner _ _ _ _ _ _ _ _ _ Hs o0 h1 Ho1)]).
    - intros o0 Ho0. rewrite HdK in Ho0. rewrite dom_insert_L.
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o0 Ho0) as [|H0]; [by left|right; by apply elem_of_union_r].
    - intros o0 Ho0 Hc0. rewrite HdK in Ho0 |- *. exact (os_pair _ _ _ _ _ _ _ _ _ Hs o0 Ho0 Hc0).
    - intros o0 S x S' x' H1 H2 Hc0.
      rewrite lookup_insert_ne in H1 by (by apply Hcm).
      rewrite lookup_insert_ne in H2 by (apply Hcm; by rewrite ech_edual).
      exact (os_sdual _ _ _ _ _ _ _ _ _ Hs o0 S x S' x' H1 H2 Hc0).
    - intros o0 P x P' x' H1 H2 Hc0.
      rewrite lookup_insert_ne in H1 by (by apply Hcm).
      rewrite lookup_insert_ne in H2 by (apply Hcm; by rewrite ech_edual).
      exact (os_pdual _ _ _ _ _ _ _ _ _ Hs o0 P x P' x' H1 H2 Hc0).
    - intros o0 y Hy. apply lookup_insert_Some in Hy as [[<- <-]|[Hne Hy]]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. exact (sp_sig _ _ _ _ _ _ _ _ Hs o0 y Hy).
    - intros o0 h0 Ho0. apply lookup_insert_Some in Ho0 as [[<- <-]|[_ Ho0]].
      + simpl. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o h Ho) as [_ Hc']. destruct (h_cap h); [by eexists|done].
      + unfold K0 in Ho0. exact (kfin_ktick _ _ _ _ (sp_fin _ _ _ _ _ _ _ _ Hs) o0 h0 Ho0).
    - pose proof (kcap_ok_kact (Some N) o i v.2 K0 (kcap_ok_ktick _ _ _ _ _ (os_cap _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 Ho0. exact (H o0 h0 Ho0).
    - pose proof (ktsumC_kact (Some N) C o i v.2 K0 (ktsumC_ktick _ _ _ _ _ _ (os_tsum _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 h0' H1 H2 Hc0. exact (H o0 h0 h0' H1 H2 Hc0).
    - pose proof (ksigcap_kact η Σ o i v.2 K0 (ksigcap_ktick _ _ _ _ _ _ (os_sigcap _ _ _ _ _ _ _ _ _ Hs))
        ltac:(rewrite HdK0; by eapply elem_of_dom_2)) as H. unfold kact in H. rewrite Hcap in H.
      intros o0 h0 Hd0 Ho0. rewrite dom_insert_L in Hd0. apply (H o0 h0); [|done].
      apply elem_of_union in Hd0 as [Hd0|Hd0]; [|done]. apply elem_of_singleton in Hd0 as ->.
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs o ltac:(by eapply elem_of_dom_2)) as [?|?]; done.
  Qed.
End act_cons.

(** ** Received ends *)

Definition kin (i : nat) (Ψin : menv) : own := (λ en : mentry, Hold i en.1.2 en.2.1 en.2.2) <$> Ψin.

Lemma lookup_kin i Ψin o h : kin i Ψin !! o = Some h ↔ ∃ en, Ψin !! o = Some en ∧ h = Hold i en.1.2 en.2.1 en.2.2.
Proof. unfold kin. rewrite lookup_fmap_Some. naive_solver. Qed.

Lemma dom_kin i Ψin : dom (kin i Ψin) = dom Ψin.
Proof. apply dom_fmap_L. Qed.

(** The tickets of an entry and of a larger view. *)
Lemma tsum_ok_le N m1 m2 m2' : fle m2 m2' → tsum_ok N m1 m2' → tsum_ok N m1 m2.
Proof. intros H1 H2. eapply tsum_ok_mono; [apply fle_refl|exact H1|exact H2]. Qed.

Section recv_cons.
  Context (N : nat) (η : iann) (Hηtop : ∀ o, fle (Some N) (η o).2).
  Context (Σ1 : senv) (C : gset chan) (M : gmap nat expr) (K1 : own) (W' : world) (A1 : senv).
  Context (Hc : soup_consistent (Some N) η Σ1 (LFState (C, M) K1 W') A1).
  Context (i : nat) (Hi : is_Some (M !! i)) (Ψin : menv).
  Context (HC : set_map ech (dom Ψin) ## C) (Hrok : recv_ok Σ1 (mproj Ψin)).
  Context (Hmok : ∀ o en en', Ψin !! o = Some en → (mfiltC C (kfull A1 K1) ∪ Ψin) !! edual o = Some en' →
    mpair (Some N) en en').
  Context (Hwf : mwf Ψin) (HcapN : ∀ o en, Ψin !! o = Some en → fle en.2.2 (Some N)).

  Local Notation K' := (K1 ∪ kin i Ψin).
  Local Notation A' := (A1 ∪ mproj Ψin).
  Local Notation C' := (C ∪ recv_back Σ1 (mproj Ψin)).
  Local Notation Σ' := (recv_env Σ1 (mproj Ψin)).

  Local Lemma rc_pts : snd <$> A1 = h_pt <$> K1. Proof. apply Hc. Qed.
  Local Lemma rc_dA : dom A1 = dom K1.
  Proof. pose proof (f_equal dom rc_pts) as H. by rewrite !dom_fmap_L in H. Qed.
  Local Lemma rc_closed o : o ∈ dom K1 → ech o ∈ C ∨ o ∈ dom Σ1. Proof. apply Hc. Qed.
  Local Lemma rc_sig o y : Σ1 !! o = Some y → A1 !! o = Some y. Proof. apply Hc. Qed.

  Local Lemma rc_notK o : o ∈ dom Ψin → o ∉ dom K1.
  Proof.
    intros Ho HK. destruct (rc_closed o HK) as [H|H].
    - apply (HC (ech o)); [apply elem_of_map; by exists o|done].
    - apply (proj1 Hrok o); [by rewrite dom_mproj|done].
  Qed.

  Local Lemma rc_notC o : o ∈ dom Ψin → ech o ∉ C.
  Proof. intros Ho Hc'. apply (HC (ech o)); [apply elem_of_map; by exists o|done]. Qed.

  Local Lemma rc_K' o h : K' !! o = Some h ↔ K1 !! o = Some h ∨ (o ∈ dom Ψin ∧ kin i Ψin !! o = Some h).
  Proof.
    rewrite lookup_union_Some_raw. split.
    - intros [H|[_ H]]; [by left|right]. split; [rewrite <-(dom_kin i); by eapply elem_of_dom_2|done].
    - intros [H|[Hd H]]; [by left|right]. split; [|done]. apply not_elem_of_dom. by apply rc_notK.
  Qed.

  Local Lemma rc_A' o v : A' !! o = Some v ↔ A1 !! o = Some v ∨ (o ∈ dom Ψin ∧ mproj Ψin !! o = Some v).
  Proof.
    rewrite lookup_union_Some_raw. split.
    - intros [H|[_ H]]; [by left|right]. split; [rewrite <-dom_mproj; by eapply elem_of_dom_2|done].
    - intros [H|[Hd H]]; [by left|right]. split; [|done]. apply not_elem_of_dom. rewrite rc_dA. by apply rc_notK.
  Qed.

  Local Lemma rc_back o : o ∈ dom Ψin → (edual o ∈ dom Σ1 ∨ edual o ∈ dom Ψin) → ech o ∈ recv_back Σ1 (mproj Ψin).
  Proof.
    intros Ho Hd. unfold recv_back. apply elem_of_map. exists o. split; [done|].
    apply elem_of_filter. rewrite !dom_mproj. done.
  Qed.

  Local Lemma rc_back_inv c : c ∈ recv_back Σ1 (mproj Ψin) →
    ∃ p, c = ech p ∧ p ∈ dom Ψin ∧ (edual p ∈ dom Σ1 ∨ edual p ∈ dom Ψin).
  Proof.
    unfold recv_back. intros H. apply elem_of_map in H as (p & -> & Hp). apply elem_of_filter in Hp as [Hp Hd].
    rewrite !dom_mproj in Hp, Hd. eauto.
  Qed.

  Local Lemma rc_sig_dom o : o ∈ dom Σ1 → o ∈ dom K1.
  Proof. intros H. apply elem_of_dom in H as [y Hy]. rewrite <-rc_dA. by eapply elem_of_dom_2, rc_sig. Qed.

  Local Lemma rc_back_end o : o ∈ dom Ψin → ech o ∈ recv_back Σ1 (mproj Ψin) →
    edual o ∈ dom Σ1 ∨ edual o ∈ dom Ψin.
  Proof.
    intros Ho Hb. destruct (rc_back_inv _ Hb) as (p & Hp & Hpd & Hd).
    destruct (ech_inj_dual' o p Hp) as [Ep|Ep]; subst o; [done|]. rewrite edual_edual. by right.
  Qed.

  (** A pair of a restricted channel of C': its two ends and their entries. *)
  Local Lemma rc_newpair o : ech o ∈ recv_back Σ1 (mproj Ψin) →
    o ∈ dom Ψin ∨ edual o ∈ dom Ψin.
  Proof.
    intros Hb. destruct (rc_back_inv _ Hb) as (p & Hp & Hpd & _).
    destruct (ech_inj_dual' o p Hp) as [Ep|Ep]; subst o; [by left|right; by rewrite edual_edual].
  Qed.

  Lemma recv_cons : soup_consistent (Some N) η Σ'
      (LFState (C', M) K' W') A'.
  Proof.
    destruct Hc as (Hpts & Hown & Hcl & Hpr & Hsd & Hpd & Hsg & Hfin & Hcap & Hts & Hsc). simpl in *.
    split_and!; simpl.
    - rewrite map_fmap_union. unfold kin. rewrite map_fmap_union, Hpts. f_equal.
      unfold mproj. rewrite <-!map_fmap_compose. by apply map_fmap_ext.
    - intros o h Ho. apply rc_K' in Ho as [Ho|[_ Ho]]; [by apply (Hown o h)|].
      apply lookup_kin in Ho as (en & _ & ->). done.
    - intros o Ho. rewrite dom_union_L, elem_of_union, dom_kin in Ho. unfold recv_env.
      rewrite dom_union_L, !elem_of_union. destruct Ho as [Ho|Ho].
      + destruct (Hcl o Ho) as [H|H]; [left; by left|].
        destruct (decide (edual o ∈ dom (mproj Ψin))) as [Hd|Hd].
        * left. right. rewrite <-(ech_edual o). apply rc_back; [by rewrite dom_mproj in Hd|].
          left. by rewrite edual_edual.
        * right. left. apply elem_of_dom. apply elem_of_dom in H as [y Hy]. exists y.
          apply map_lookup_filter_Some. done.
      + destruct (decide (edual o ∈ dom Σ1 ∨ edual o ∈ dom Ψin)) as [Hd|Hd].
        * left. right. by apply rc_back.
        * right. right. rewrite <-dom_mproj in Ho. apply elem_of_dom in Ho as [y Hy]. apply elem_of_dom. exists y.
          apply map_lookup_filter_Some. rewrite !dom_mproj. split; [done|]. simpl. tauto.
    - intros o Ho Hco. rewrite dom_union_L, elem_of_union, dom_kin in Ho |- *.
      apply elem_of_union in Hco as [Hco|Hco].
      + destruct Ho as [Ho|Ho]; [left; by apply Hpr|by apply rc_notC in Ho].
      + destruct (rc_back_inv _ Hco) as (p & Hp & Hpdm & Hdd).
        destruct (ech_inj_dual' o p Hp) as [Ep|Ep]; subst o.
        * destruct Hdd as [H|H]; [left; by apply rc_sig_dom|by right].
        * rewrite edual_edual. by right.
    - intros o S x S' x' H1 H2 Hco. apply rc_A' in H1, H2. apply elem_of_union in Hco as [Hco|Hco].
      + assert (o ∉ dom Ψin) as N1 by (intros Hx; by apply (rc_notC o)).
        assert (edual o ∉ dom Ψin) as N2 by (intros Hx; apply (rc_notC (edual o)); [done|by rewrite ech_edual]).
        destruct H1 as [H1|[? _]]; [|done]. destruct H2 as [H2|[? _]]; [|done]. exact (Hsd o S x S' x' H1 H2 Hco).
      + destruct (decide (o ∈ dom Ψin)) as [Hin|Hin].
        * destruct H1 as [H1|[_ H1]]; [exfalso; apply (rc_notK o Hin); rewrite <-rc_dA; by eapply elem_of_dom_2|].
          assert ((Σ1 ∪ mproj Ψin) !! edual o = Some (S', x')) as H2'.
          { destruct H2 as [H2|[Hd H2]].
            - apply lookup_union_Some_raw. destruct (Σ1 !! edual o) as [y|] eqn:E.
              + left. rewrite (rc_sig _ _ E) in H2. by injection H2 as ->.
              + exfalso. destruct (rc_back_end o Hin Hco) as [Hd|Hd].
                * apply not_elem_of_dom in E. done.
                * apply (rc_notK _ Hd). rewrite <-rc_dA. by eapply elem_of_dom_2.
            - apply lookup_union_Some_raw. right. split; [|done]. apply not_elem_of_dom. intros HΣ.
              apply (rc_notK _ Hd). by apply rc_sig_dom. }
          exact (proj2 Hrok o S x S' x' H1 H2').
        * assert (edual o ∈ dom Ψin) as Hin' by (destruct (rc_newpair o Hco) as [|]; [contradiction|done]).
          destruct H2 as [H2|[_ H2]]; [exfalso; apply (rc_notK _ Hin'); rewrite <-rc_dA; by eapply elem_of_dom_2|].
          destruct H1 as [H1|[? _]]; [|done].
          assert ((Σ1 ∪ mproj Ψin) !! edual (edual o) = Some (S, x)) as H1'.
          { rewrite edual_edual. apply lookup_union_Some_raw. destruct (Σ1 !! o) as [y|] eqn:E.
            - left. rewrite (rc_sig _ _ E) in H1. by injection H1 as ->.
            - exfalso. destruct (rc_back_end (edual o) Hin' ltac:(by rewrite ech_edual)) as [Hd|Hd];
                rewrite edual_edual in Hd; [apply not_elem_of_dom in E; done|done]. }
          destruct (proj2 Hrok (edual o) S' x' S x H2 H1') as [-> Hs'].
          split; [by rewrite pt_dual_dual|by apply sdual_sym].
    - intros o P x P' x' H1 H2 Hco. apply rc_A' in H1, H2. apply elem_of_union in Hco as [Hco|Hco].
      + assert (o ∉ dom Ψin) as N1 by (intros Hx; by apply (rc_notC o)).
        assert (edual o ∉ dom Ψin) as N2 by (intros Hx; apply (rc_notC (edual o)); [done|by rewrite ech_edual]).
        destruct H1 as [H1|[? _]]; [|done]. destruct H2 as [H2|[? _]]; [|done]. exact (Hpd o P x P' x' H1 H2 Hco).
      + assert (∀ p Q y Q' y', p ∈ dom Ψin → mproj Ψin !! p = Some (Q, y) →
          (A1 !! edual p = Some (Q', y') ∨ (edual p ∈ dom Ψin ∧ mproj Ψin !! edual p = Some (Q', y'))) →
          ssub (dual Q) Q') as Hpp.
        { intros p Q y Q' y' Hp E1 E2. apply lookup_mproj_Some in E1 as [fm E1].
          destruct E2 as [E2|[Hd E2]].
          - assert (edual p ∈ dom K1) as Hk by (rewrite <-rc_dA; by eapply elem_of_dom_2).
            apply elem_of_dom in Hk as [h Hh].
            assert ((mfiltC C (kfull A1 K1) ∪ Ψin) !! edual p = Some ((Q', y'), hctr h)) as E3.
            { apply lookup_union_Some_l. apply mfiltC_lookup. split; [apply kfull_lookup; split; [done|by exists h]|].
              rewrite ech_edual. by apply rc_notC. }
            exact (proj2 (Hmok p _ _ E1 E3)).
          - apply lookup_mproj_Some in E2 as [fm' E2].
            assert ((mfiltC C (kfull A1 K1) ∪ Ψin) !! edual p = Some ((Q', y'), fm')) as E3.
            { apply lookup_union_Some_raw. right. split; [|done]. apply eq_None_not_Some. intros [en' Hen'].
              apply mfiltC_lookup in Hen' as [Hen' _]. apply kfull_lookup in Hen' as [_ (h & Hh & _)].
              apply (rc_notK _ Hd). by eapply elem_of_dom_2. }
            exact (proj2 (Hmok p _ _ E1 E3)). }
        destruct (decide (o ∈ dom Ψin)) as [Hin|Hin].
        * destruct H1 as [H1|[_ H1]]; [exfalso; apply (rc_notK o Hin); rewrite <-rc_dA; by eapply elem_of_dom_2|].
          exact (Hpp o P x P' x' Hin H1 H2).
        * assert (edual o ∈ dom Ψin) as Hin' by (destruct (rc_newpair o Hco) as [|]; [contradiction|done]).
          destruct H2 as [H2|[_ H2]]; [exfalso; apply (rc_notK _ Hin'); rewrite <-rc_dA; by eapply elem_of_dom_2|].
          apply pdual_sym. apply (Hpp (edual o) P' x' P x Hin' H2). rewrite edual_edual. done.
    - intros o y Hy. unfold recv_env in Hy. apply lookup_union_Some_raw in Hy as [Hy|[_ Hy]].
      + apply map_lookup_filter_Some in Hy as [Hy _]. apply rc_A'. left. by apply rc_sig.
      + apply map_lookup_filter_Some in Hy as [Hy _]. apply rc_A'. right. split; [|done].
        rewrite <-dom_mproj. by eapply elem_of_dom_2.
    - intros o h Ho. apply rc_K' in Ho as [Ho|[_ Ho]]; [by apply (Hfin o h)|].
      apply lookup_kin in Ho as (en & He & ->). simpl. pose proof (Hwf o en He) as W1. pose proof (HcapN o en He) as W2.
      destruct en as [? [[f|] [m|]]]; simpl in *; try done; by eexists.
    - intros o h Ho. apply rc_K' in Ho as [Ho|[_ Ho]]; [by apply (Hcap o h)|].
      apply lookup_kin in Ho as (en & He & ->). simpl. split; [exact (Hwf o en He)|exact (HcapN o en He)].
    - intros o h h' H1 H2 Hco. apply rc_K' in H1, H2. apply elem_of_union in Hco as [Hco|Hco].
      + destruct H1 as [H1|[Hd _]]; [|by apply rc_notC in Hd].
        destruct H2 as [H2|[Hd _]]; [|exfalso; apply (rc_notC _ Hd); by rewrite ech_edual]. exact (Hts o h h' H1 H2 Hco).
      + assert (∀ p h1 h2, p ∈ dom Ψin → kin i Ψin !! p = Some h1 →
          (K1 !! edual p = Some h2 ∨ (edual p ∈ dom Ψin ∧ kin i Ψin !! edual p = Some h2)) →
          tsum_ok (Some N) h1.(h_cap) h2.(h_cap)) as Htp.
        { intros p h1 h2 Hp E1 E2. apply lookup_kin in E1 as (en & E1 & ->). simpl.
          destruct E2 as [E2|[Hd E2]].
          - assert (∃ v, A1 !! edual p = Some v) as [v Hv] by (apply elem_of_dom; rewrite rc_dA; by eapply elem_of_dom_2).
            assert ((mfiltC C (kfull A1 K1) ∪ Ψin) !! edual p = Some (v, hctr h2)) as E3.
            { apply lookup_union_Some_l. apply mfiltC_lookup. split; [apply kfull_lookup; split; [done|by exists h2]|].
              rewrite ech_edual. by apply rc_notC. }
            exact (proj1 (Hmok p _ _ E1 E3)).
          - apply lookup_kin in E2 as (en' & E2 & ->). simpl.
            assert ((mfiltC C (kfull A1 K1) ∪ Ψin) !! edual p = Some en') as E3.
            { apply lookup_union_Some_raw. right. split; [|done]. apply eq_None_not_Some. intros [en'' Hen'].
              apply mfiltC_lookup in Hen' as [Hen' _]. apply kfull_lookup in Hen' as [_ (hx & Hhx & _)].
              apply (rc_notK _ Hd). by eapply elem_of_dom_2. }
            exact (proj1 (Hmok p _ _ E1 E3)). }
        destruct (decide (o ∈ dom Ψin)) as [Hin|Hin].
        * destruct H1 as [H1|[_ H1]]; [exfalso; apply (rc_notK o Hin); by eapply elem_of_dom_2|].
          exact (Htp o h h' Hin H1 H2).
        * assert (edual o ∈ dom Ψin) as Hin' by (destruct (rc_newpair o Hco) as [|]; [contradiction|done]).
          destruct H2 as [H2|[_ H2]]; [exfalso; apply (rc_notK _ Hin'); by eapply elem_of_dom_2|].
          apply tsum_ok_comm. apply (Htp (edual o) h' h Hin' H2). rewrite edual_edual.
          destruct H1 as [H1|[Hd _]]; [by left|done].
    - intros o h _ Ho. apply rc_K' in Ho as [Ho|[_ Ho]].
      + destruct (Hcap o h Ho) as [_ H]. eapply fle_trans; [exact H|apply Hηtop].
      + apply lookup_kin in Ho as (en & He & ->). simpl. eapply fle_trans; [exact (HcapN o en He)|apply Hηtop].
  Qed.
End recv_cons.

(** ** The environments after adding received ends *)

Section kin_env.
  Context (K1 : own) (A1 : senv) (i : nat) (Ψin : menv).
  Context (HdA : dom A1 = dom K1) (Hd : ∀ o, o ∈ dom Ψin → o ∉ dom K1).

  Local Lemma K1_none o : o ∈ dom Ψin → K1 !! o = None.
  Proof. intros Ho. apply not_elem_of_dom. by apply Hd. Qed.
  Local Lemma A1_none o : o ∈ dom Ψin → A1 !! o = None.
  Proof. intros Ho. apply not_elem_of_dom. rewrite HdA. by apply Hd. Qed.

  Lemma kres_kin_same : kres (K1 ∪ kin i Ψin) i (A1 ∪ mproj Ψin) = kres K1 i A1 ∪ mproj Ψin.
  Proof.
    apply map_eq_some. intros o v. rewrite (lookup_union_Some_raw (kres K1 i A1) (mproj Ψin)), !lookup_kres.
    setoid_rewrite lookup_union_Some_raw. split.
    - intros [[HA|[HAn Hm]] (h & [Hk|[Hkn Hki]] & Ht)].
      + left. split; [done|]. by exists h.
      + exfalso. apply lookup_kin in Hki as (en & He & _). rewrite (A1_none o) in HA; [done|by eapply elem_of_dom_2].
      + exfalso. assert (o ∈ dom K1) as Hk' by (by eapply elem_of_dom_2). rewrite <-HdA in Hk'. apply not_elem_of_dom in HAn. done.
      + right. split; [|done]. apply lookup_kres_None. by left.
    - intros [[HA (h & Hk & Ht)]|[Hn Hm]].
      + split; [by left|]. exists h. split; [by left|done].
      + assert (o ∈ dom Ψin) as Ho by (rewrite <-dom_mproj; by eapply elem_of_dom_2).
        split; [right; split; [by apply A1_none|done]|]. apply lookup_mproj_Some in Hm as [fm Hm].
        exists (Hold i (v, fm).1.2 (v, fm).2.1 (v, fm).2.2). split; [|done]. right. split; [by apply K1_none|].
        apply lookup_kin. by exists (v, fm).
  Qed.

  Lemma kres_kin_other t : t ≠ i → kres (K1 ∪ kin i Ψin) t (A1 ∪ mproj Ψin) = kres K1 t A1.
  Proof.
    intros Ht. apply map_eq_some. intros o v. rewrite !lookup_kres, lookup_union_Some_raw.
    setoid_rewrite lookup_union_Some_raw. split.
    - intros [[HA|[HAn Hm]] (h & [Hk|[Hkn Hki]] & Ht')].
      + split; [done|]. by exists h.
      + exfalso. apply lookup_kin in Hki as (en & _ & ->). simpl in Ht'. congruence.
      + exfalso. assert (o ∈ dom K1) as Hk' by (by eapply elem_of_dom_2). rewrite <-HdA in Hk'. apply not_elem_of_dom in HAn. done.
      + exfalso. apply lookup_kin in Hki as (en & _ & ->). simpl in Ht'. congruence.
    - intros [HA (h & Hk & Ht')]. split; [by left|]. exists h. split; [by left|done].
  Qed.

  Lemma ctrs_kin_same : ctrs (K1 ∪ kin i Ψin) i = ctrs K1 i ∪ mctr Ψin.
  Proof.
    apply map_eq_some. intros o f. rewrite (lookup_union_Some_raw (ctrs K1 i) (mctr Ψin)), lookup_mctr, !lookup_ctrs.
    setoid_rewrite lookup_union_Some_raw. split.
    - intros (h & [Hk|[Hkn Hki]] & Ht & <-).
      + left. by exists h.
      + right. apply lookup_kin in Hki as (en & He & ->). split.
        * apply lookup_ctrs_None. intros (h' & Hh' & _). by rewrite Hkn in Hh'.
        * rewrite He. by destruct en as [? []].
    - intros [(h & Hk & Ht & <-)|[Hn Hm]].
      + exists h. split; [by left|done].
      + apply fmap_Some in Hm as (en & He & ->). exists (Hold i en.1.2 en.2.1 en.2.2). split; [|by destruct en as [? []]].
        right. split; [apply K1_none; by eapply elem_of_dom_2|]. apply lookup_kin. by exists en.
  Qed.

  Lemma ctrs_kin_other t : t ≠ i → ctrs (K1 ∪ kin i Ψin) t = ctrs K1 t.
  Proof.
    intros Ht. apply map_eq_some. intros o f. rewrite !lookup_ctrs. setoid_rewrite lookup_union_Some_raw. split.
    - intros (h & [Hk|[Hkn Hki]] & Ht' & <-); [by exists h|].
      exfalso. apply lookup_kin in Hki as (en & _ & ->). simpl in Ht'. congruence.
    - intros (h & Hk & Ht' & <-). exists h. split; [by left|done].
  Qed.
End kin_env.

(** ** A receive on an interface end *)

Section orecv.
  Context (N : nat) (η : iann) (Hηtop : ∀ o, fle (Some N) (η o).2).
  Context (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  Theorem ooffer_recv i e e' o w S0 x m U0 S W' Ws' Ψin :
    Mq !! i = Some e → tstep e (LSess (SRecv o w)) e' → ech o ∉ C →
    A !! o = Some (S0, x) → unfoldS S0 = SSeq (SRcv m U0) S → W ⊑ W' →
    set_map ech (dom Ψin) ## C → recv_ok (<[o := (S, pt_shift 1 x)]> Σ) (mproj Ψin) →
    (∀ o' en en', Ψin !! o' = Some en →
       (mfiltC C (kfull (<[o := (S, pt_shift 1 x)]> A) (kact o i (pt_shift 1 x) (ktick i i ∅ K))) ∪ Ψin) !! edual o' = Some en' →
       mpair (Some N) en en') →
    mwf Ψin → (∀ o' en, Ψin !! o' = Some en → fle en.2.2 (Some N)) →
    Vm live (Some (Some N)) lv W' Ψin (payload_at m U0 x) w →
    soup_invk N η lv W' (recv_env (<[o := (S, pt_shift 1 x)]> Σ) (mproj Ψin)) T
      (LFState (C ∪ recv_back (<[o := (S, pt_shift 1 x)]> Σ) (mproj Ψin), <[i := e']> Mq)
         (kact o i (pt_shift 1 x) (ktick i i ∅ K) ∪ kin i Ψin) Ws')
      (<[o := (S, pt_shift 1 x)]> A ∪ mproj Ψin) U.
  Proof.
    intros He Hst Hc HA Hu HW HC Hrok Hmok Hwf HcapN HV.
    pose proof (o_dA _ _ _ _ _ _ _ _ _ _ _ _ Hs) as Hd.
    pose proof (Em_step live (Some (Some N)) n W W' _ _ _ _ _ _ _ (o_E _ _ _ _ _ _ _ _ _ _ _ _ Hs i e He) HW Hst) as HE.
    cbn [MEobl] in HE. destruct HE as (S0' & x' & fm & m' & U' & S' & Ho & Hu' & _ & HR).
    destruct (oheld_entry K A i o _ _ Ho) as (h & Kh & Hth & HA' & <-).
    rewrite HA in HA'. injection HA' as <- <-. rewrite Hu in Hu'. injection Hu' as <- <- <-.
    set (K1 := kact o i (pt_shift 1 x) (ktick i i ∅ K)). set (A1 := <[o := (S, pt_shift 1 x)]> A).
    pose proof (osoup_act_cons _ _ _ _ _ _ _ _ _ _ _ _ Hs i e' o h (S, pt_shift 1 x) Ws' Kh Hth Hc ltac:(by eexists))
      as Hcons. simpl in Hcons. fold K1 A1 in Hcons.
    assert (HdA1 : dom A1 = dom K1).
    { destruct Hcons as (Hp & _). pose proof (f_equal dom Hp) as Hx. by rewrite !dom_fmap_L in Hx. }
    assert (HdK1 : ∀ o', o' ∈ dom Ψin → o' ∉ dom K1).
    { intros o' Ho' HK. destruct Hcons as (_ & _ & Hcl & _). destruct (Hcl o' HK) as [H|H].
      - apply (HC (ech o')); [apply elem_of_map; by exists o'|done].
      - apply (proj1 Hrok o'); [by rewrite dom_mproj|done]. }
    apply soup_gen_iff. split_and!.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. cbn [s_K s_q fst snd] in *. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
      + split; [|exact (os_ty _ _ _ _ _ _ _ _ _ Hs i e He)].
        assert (Hdisj : kenv A K i ##ₘ Ψin).
        { apply map_disjoint_dom. rewrite dom_kenv by done. intros o' H1 H2.
          apply elem_of_dom_kth in H1 as (h1 & Hh1 & _). apply (HdK1 o' H2). unfold K1, kact.
          rewrite dom_insert_L. apply elem_of_union_r. unfold ktick. rewrite dom_kmod. by eapply elem_of_dom_2. }
        pose proof (HR lv Ψin ltac:(cbn; exact Hlv) Hdisj HV) as HEr. rewrite ftick_none in HEr. cbn in HEr.
        assert (HdA' : dom (A1 ∪ mproj Ψin) = dom (K1 ∪ kin i Ψin)) by (by rewrite !dom_union_L, dom_mproj, dom_kin, HdA1).
        rewrite (kenv_of _ _ i (<[o := ((S, pt_shift 1 x), ((hctr h).2, (hctr h).2))]> (mtick (kenv A K i)) ∪ Ψin));
          [exact HEr|exact HdA'| |].
        * rewrite (kres_kin_same K1 A1 i Ψin HdA1 HdK1), mproj_union, mproj_insert, mproj_mtick,
            (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs). f_equal. unfold K1, A1, kact. rewrite kres_insert. simpl.
          rewrite decide_True by done. by rewrite kres_ktick_same.
        * rewrite (ctrs_kin_same K1 i Ψin HdK1), mctr_union, mctr_insert, mctr_mtick,
            (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs). f_equal. unfold K1, kact.
          assert (kcap (ktick i i ∅ K) o = h.(h_cap)) as ->.
          { assert (ktick i i ∅ K !! o = Some (htick h)) as H0.
            { unfold ktick. rewrite lookup_kmod, Kh. simpl. rewrite decide_True; [done|].
              split; [by left|apply not_elem_of_empty]. }
            by rewrite (kcap_lookup _ _ _ H0). }
          rewrite ctrs_insert. simpl. rewrite decide_True by done. by rewrite ctrs_ktick_self.
      + split; [|exact (os_ty _ _ _ _ _ _ _ _ _ Hs t e1 He1)].
        rewrite (kenv_same' K A).
        * eapply Em_mono; [exact HW|]. eapply Em_down; [|exact (os_rel _ _ _ _ _ _ _ _ _ Hs t e1 He1)]. by apply olt_ole.
        * rewrite (kres_kin_other K1 A1 i Ψin HdA1 t (not_eq_sym Hti)). unfold K1, A1, kact. rewrite kres_insert. simpl.
          rewrite decide_False by done. rewrite kres_ktick_same. apply delete_id. apply lookup_kres_None. right.
          intros (h' & Hh' & Ht'). rewrite Kh in Hh'. injection Hh' as <-. congruence.
        * rewrite (ctrs_kin_other K1 i Ψin t (not_eq_sym Hti)). unfold K1, kact. rewrite ctrs_insert. simpl.
          rewrite decide_False by done. rewrite ctrs_ktick_other by done. apply delete_id. apply lookup_ctrs_None.
          intros (h' & Hh' & Ht'). rewrite Kh in Hh'. injection Hh' as <-. congruence.
    - exact (recv_cons N η Hηtop _ C _ K1 Ws' A1 Hcons i ltac:(rewrite lookup_insert_is_Some'; by left) Ψin HC Hrok
        Hmok Hwf HcapN).
  Qed.
End orecv.

(** ** A send on an interface end *)

(** The partners of the moved restricted ends join the interface. *)
Definition sendsig (A : senv) (C : gset chan) (M : gset cend) : senv :=
  filter (λ oe : cend * (sty * point), oe.1 ∉ M ∧ edual oe.1 ∈ M ∧ ech oe.1 ∈ C) A.

Lemma lookup_sendsig A C M a y :
  sendsig A C M !! a = Some y ↔ A !! a = Some y ∧ a ∉ M ∧ edual a ∈ M ∧ ech a ∈ C.
Proof. unfold sendsig. by rewrite map_lookup_filter_Some. Qed.

Lemma mproj_mres R (Ψ : menv) : mproj (mres R Ψ) = mres R (mproj Ψ).
Proof.
  apply map_eq. intros o. rewrite lookup_mproj. unfold mres. rewrite !map_lookup_filter, lookup_mproj.
  destruct (Ψ !! o); simpl; [|done]. by repeat case_guard.
Qed.

Lemma mctr_mres R (Ψ : menv) : mctr (mres R Ψ) = mres R (mctr Ψ).
Proof.
  apply map_eq. intros o. rewrite lookup_mctr. unfold mres. rewrite !map_lookup_filter, lookup_mctr.
  destruct (Ψ !! o); simpl; [|done]. by repeat case_guard.
Qed.

Lemma ktsumC_mrem N C M K : ktsumC N C K → ktsumC N C (mrem M K).
Proof.
  intros HK o h h' Ho Ho' Hc. apply lookup_mrem_Some in Ho as [Ho _], Ho' as [Ho' _]. exact (HK o h h' Ho Ho' Hc).
Qed.

Lemma ktsumC_sub N C C' K : C' ⊆ C → ktsumC N C K → ktsumC N C' K.
Proof. intros HC HK o h h' H1 H2 Hc. apply (HK o h h' H1 H2). by apply HC. Qed.

Section osend.
  Context (N : nat) (η : iann) (Hηtop : ∀ o, fle (Some N) (η o).2).
  Context (Σ : senv) (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan)
    (Mq : gmap nat expr) (K : own) (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_invk N η n W Σ T (LFState (C, Mq) K Ws) A U).

  Theorem ooffer_send i e e' o w :
    Mq !! i = Some e → tstep e (LSess (SSend o w)) e' → ech o ∉ C →
    ∃ S0 x m U0 S h, A !! o = Some (S0, x) ∧ unfoldS S0 = SSeq (SSnd m U0) S ∧ K !! o = Some h ∧ h.(h_th) = i ∧
      o ∉ fends w ∧ fends w ⊆ dom (kth K i) ∧
      fspare (mpen (kenv A K i)) (mctr (kenv A K i)) (fends w) ∧
      Vm live (Some (Some N)) lv W (mtick (mres (fends w) (kenv A K i))) (payload_at m U0 x) w ∧
      soup_invk N η lv W (<[o := (S, pt_shift 1 x)]> (mrem (fends w) Σ ∪ sendsig A C (fends w))) T
        (LFState (C ∖ fchans w, <[i := e']> Mq)
           (kact o i (pt_shift 1 x) (ktick i i ∅ (mrem (fends w) K))) Ws)
        (<[o := (S, pt_shift 1 x)]> (mrem (fends w) A)) U.
  Proof.
    intros He Hst Hc. pose proof (o_dA _ _ _ _ _ _ _ _ _ _ _ _ Hs) as Hd.
    pose proof (o_obl _ _ _ _ _ _ _ _ _ _ _ _ Hs i e _ e' He Hst) as HE. cbn [MEobl] in HE.
    destruct HE as (S0 & x & fm & m & U0 & S & ΨM & Ψr & Ho & Hu & HdMr & HΨ & _ & Hsp & HV & HE').
    destruct (oheld_entry K A i o _ _ Ho) as (h & Kh & Hth & HA & <-).
    pose proof (mat_cost_V_live (Some (Some N)) (c_give live) n lv W _ _ _ ltac:(cbn; lia) HV Hlv) as HVp.
    assert (HM : dom ΨM = fends w) by (rewrite <-(Vm_exact _ _ _ _ _ _ _ HVp); by rewrite dom_mtick).
    destruct (msplit_parts _ _ _ HdMr HΨ) as [[HM1 HM2] [Hr1 Hr2]]. rewrite HM in HM1, HM2, Hr1, Hr2.
    rewrite mproj_delete, (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs) in HM1, Hr1.
    rewrite mctr_delete, (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs) in HM2, Hr2.
    set (M := fends w) in *.
    assert (HoM : o ∉ M).
    { intros Hin. rewrite <-HM, <-dom_mproj, HM1, dom_mres, dom_delete_L in Hin. set_solver. }
    assert (HMi : M ⊆ dom (kth K i)).
    { rewrite <-HM, <-dom_mproj, HM1, dom_mres, dom_delete_L, dom_kres. set_solver. }
    assert (HMK : ∀ a, a ∈ M → ∃ h', K !! a = Some h' ∧ h'.(h_th) = i).
    { intros a Ha. pose proof (HMi a Ha) as Hx. apply elem_of_dom_kth in Hx. done. }
    assert (HΨM : ΨM = mres M (kenv A K i)).
    { apply menv_ext.
      - rewrite HM1, mproj_mres, (o_proj _ _ _ _ _ _ _ _ _ _ _ _ Hs). by rewrite mres_delete_notin.
      - rewrite HM2, mctr_mres, (o_ctr _ _ _ _ _ _ _ _ _ _ _ _ Hs). by rewrite mres_delete_notin. }
    exists S0, x, m, U0, S, h. split; [done|]. split; [done|]. split; [done|]. split; [done|].
    split; [done|]. split; [done|]. split; [cbn in Hsp; by rewrite <-HM|]. split; [rewrite <-HΨM; exact HVp|].
    set (K0 := ktick i i ∅ (mrem M K)).
    assert (HK0 : K0 !! o = Some (htick h)).
    { unfold K0, ktick. rewrite lookup_kmod, (proj2 (lookup_mrem_Some _ _ _ _) (conj Kh HoM)). simpl.
      rewrite decide_True; [done|]. split; [by left|apply not_elem_of_empty]. }
    assert (Hcap : kcap K0 o = h.(h_cap)) by (rewrite (kcap_lookup _ _ _ HK0); done).
    unfold kact. rewrite Hcap. fold K0.
    assert (HdK0 : dom K0 = dom K ∖ M) by (unfold K0, ktick; by rewrite dom_kmod, dom_mrem).
    assert (HoK : o ∈ dom K) by (by eapply elem_of_dom_2).
    assert (HdK : dom (<[o := Hold i (pt_shift 1 x) h.(h_cap) h.(h_cap)]> K0) = dom K ∖ M).
    { rewrite dom_insert_L, HdK0. apply set_eq. intros a. rewrite elem_of_union, elem_of_singleton, elem_of_difference.
      split; [intros [->|?]; [done|done]|tauto]. }
    assert (HdA : dom (<[o := (S, pt_shift 1 x)]> (mrem M A)) = dom (<[o := Hold i (pt_shift 1 x) h.(h_cap) h.(h_cap)]> K0)).
    { rewrite HdK, dom_insert_L, dom_mrem, Hd. apply set_eq. intros a.
      rewrite elem_of_union, elem_of_singleton, elem_of_difference. split; [intros [->|?]; [done|done]|tauto]. }
    assert (HK' : ∀ a h', <[o := Hold i (pt_shift 1 x) h.(h_cap) h.(h_cap)]> K0 !! a = Some h' →
      (a = o ∧ h' = Hold i (pt_shift 1 x) h.(h_cap) h.(h_cap)) ∨
      (a ≠ o ∧ a ∉ M ∧ ∃ h0, K !! a = Some h0 ∧ h'.(h_pt) = h0.(h_pt) ∧ h'.(h_cap) = h0.(h_cap) ∧
          h'.(h_th) = h0.(h_th) ∧ fle h'.(h_ctr) h0.(h_ctr))).
    { intros a h' Ha. apply lookup_insert_Some in Ha as [[<- <-]|[Hne Ha]]; [by left|right].
      unfold K0 in Ha. destruct (lookup_ktick_if true i _ a h' Ha) as (h0 & E0 & P1 & P2 & P3 & P4).
      apply lookup_mrem_Some in E0 as [E0 HnM]. split; [done|]. split; [done|]. exists h0. done. }
    assert (Hnot : ∀ t, t ≠ i → ∀ a, (a = o ∨ a ∈ M) → ¬ ∃ h', K !! a = Some h' ∧ h'.(h_th) = t).
    { intros t Ht a [->|Ha] (h' & Hh' & Ht').
      - rewrite Kh in Hh'. injection Hh' as <-. congruence.
      - destruct (HMK a Ha) as (h'' & Hh'' & Hi'). rewrite Hh' in Hh''. injection Hh'' as <-. congruence. }
    assert (HnC : ∀ a, ech a ∈ C ∖ fchans w → a ≠ o ∧ a ∉ M ∧ edual a ∉ M ∧ edual a ≠ o).
    { intros a Ha. apply elem_of_difference in Ha as [Ha Hn]. split_and!.
      - intros ->. done.
      - intros HaM. apply Hn, elem_of_fchans. by exists a.
      - intros HaM. apply Hn, elem_of_fchans. exists (edual a). by rewrite ech_edual.
      - intros Ha'. apply Hc. by rewrite <-Ha', ech_edual. }
    constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
      + rewrite (kenv_of _ _ i (<[o := ((S, pt_shift 1 x), (h.(h_cap), h.(h_cap)))]> (mtick Ψr))); [|exact HdA| |].
        * rewrite ftick_none in HE'. eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
        * rewrite mproj_insert, mproj_mtick, Hr1, kres_insert. simpl. rewrite decide_True by done.
          unfold K0. rewrite kres_ktick_same, kres_mrem.
          rewrite <-delete_mrem. by rewrite insert_delete_eq.
        * rewrite mctr_insert, mctr_mtick, Hr2, ctrs_insert. simpl. rewrite decide_True by done.
          unfold K0. rewrite ctrs_ktick_self, ctrs_mrem. rewrite <-delete_mrem, fmap_delete. by rewrite insert_delete_eq.
      + rewrite (kenv_same' K A).
        * eapply Em_down; [|exact (os_rel _ _ _ _ _ _ _ _ _ Hs t e1 He1)]. by apply olt_ole.
        * rewrite kres_insert. simpl. rewrite decide_False by done. unfold K0. rewrite kres_ktick_same, kres_mrem.
          apply map_eq_some. intros a v. rewrite lookup_delete_Some, lookup_mrem_Some. split; [tauto|].
          intros Hv. apply lookup_kres in Hv as Hv'. destruct Hv' as [_ Hv']. split; [|split; [done|]].
          -- intros <-. apply (Hnot t (not_eq_sym Hti) o (or_introl eq_refl) Hv').
          -- intros HaM. apply (Hnot t (not_eq_sym Hti) a (or_intror HaM) Hv').
        * rewrite ctrs_insert. simpl. rewrite decide_False by done. unfold K0.
          rewrite ctrs_ktick_other, ctrs_mrem by done.
          apply map_eq_some. intros a f. rewrite lookup_delete_Some, lookup_mrem_Some. split; [tauto|].
          intros Hf. apply lookup_ctrs in Hf as Hf'. destruct Hf' as (h' & Hh' & Ht' & _). split; [|split; [done|]].
          -- intros <-. apply (Hnot t (not_eq_sym Hti) o (or_introl eq_refl)). eauto.
          -- intros HaM. apply (Hnot t (not_eq_sym Hti) a (or_intror HaM)). eauto.
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]];
        [exact (os_ty _ _ _ _ _ _ _ _ _ Hs i e He)|exact (os_ty _ _ _ _ _ _ _ _ _ Hs t e1 He1)].
    - apply map_eq. intros a. rewrite !lookup_fmap. destruct (decide (a = o)) as [->|Hne].
      { by rewrite !lookup_insert_eq. }
      rewrite !lookup_insert_ne by done. unfold K0, ktick. rewrite lookup_kmod.
      unfold mrem. rewrite !map_lookup_filter. pose proof (os_pts _ _ _ _ _ _ _ _ _ Hs a) as Hp. cbn [s_K] in Hp.
      destruct (A !! a) eqn:EA, (K !! a) eqn:EK; simpl in *; try done; repeat case_guard; simpl; try done;
        try (case_decide; simpl); congruence.
    - intros a h0 Ha. rewrite lookup_insert_is_Some'. destruct (HK' a h0 Ha) as [[-> ->]|(_ & _ & h1 & E1 & _ & _ & Ht & _)];
        [by left|]. rewrite Ht. destruct (decide (i = h1.(h_th))); [by left|right; exact (os_owner _ _ _ _ _ _ _ _ _ Hs a h1 E1)].
    - intros a Ha. rewrite HdK in Ha. apply elem_of_difference in Ha as [Ha HaM].
      rewrite dom_insert_L, dom_union_L, dom_mrem.
      destruct (decide (a = o)) as [->|Hne]; [right; set_solver|].
      destruct (os_closed _ _ _ _ _ _ _ _ _ Hs a Ha) as [Hca|HaΣ].
      + destruct (decide (ech a ∈ fchans w)) as [Hf|Hf].
        * right. apply elem_of_union_r, elem_of_union_r. apply elem_of_fchans in Hf as (p & Hp & Ep).
          destruct (ech_inj_dual' a p (eq_sym Ep)) as [Eap|Eap]; [subst p; done|].
          assert (a ∈ dom A) as HaA by (by rewrite Hd). apply elem_of_dom in HaA as [y Hy].
          apply elem_of_dom. exists y. apply lookup_sendsig. split_and!; [done|done| |done].
          rewrite Eap, edual_edual. done.
        * left. by apply elem_of_difference.
      + right. apply elem_of_union_r, elem_of_union_l. by apply elem_of_difference.
    - intros a Ha Hca. rewrite HdK in Ha |- *. apply elem_of_difference in Ha as [Ha HaM].
      destruct (HnC a Hca) as (_ & _ & Hn2 & _). apply elem_of_difference. split; [|done].
      apply elem_of_difference in Hca as [Hca _]. exact (os_pair _ _ _ _ _ _ _ _ _ Hs a Ha Hca).
    - intros a S1 x1 S2 x2 H1 H2 Hca. destruct (HnC a Hca) as (N1 & N2 & N3 & N4).
      rewrite lookup_insert_ne in H1, H2 by done. apply lookup_mrem_Some in H1 as [H1 _], H2 as [H2 _].
      apply elem_of_difference in Hca as [Hca _]. exact (os_sdual _ _ _ _ _ _ _ _ _ Hs a S1 x1 S2 x2 H1 H2 Hca).
    - intros a P1 x1 P2 x2 H1 H2 Hca. destruct (HnC a Hca) as (N1 & N2 & N3 & N4).
      rewrite lookup_insert_ne in H1, H2 by done. apply lookup_mrem_Some in H1 as [H1 _], H2 as [H2 _].
      apply elem_of_difference in Hca as [Hca _]. exact (os_pdual _ _ _ _ _ _ _ _ _ Hs a P1 x1 P2 x2 H1 H2 Hca).
    - intros a y Hy. apply lookup_insert_Some in Hy as [[<- <-]|[Hne Hy]]; [by rewrite lookup_insert_eq|].
      rewrite lookup_insert_ne by done. apply lookup_union_Some_raw in Hy as [Hy|[_ Hy]].
      + apply lookup_mrem_Some in Hy as [Hy HaM]. apply lookup_mrem_Some. split; [|done].
        exact (sp_sig _ _ _ _ _ _ _ _ Hs a y Hy).
      + apply lookup_sendsig in Hy as (Hy & HaM & _). apply lookup_mrem_Some. done.
    - intros a h0 Ha. destruct (HK' a h0 Ha) as [[-> ->]|(_ & _ & h1 & E1 & _ & _ & _ & Hle)].
      + simpl. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o h Kh) as [_ Hc']. destruct (h_cap h); [by eexists|done].
      + destruct (sp_fin _ _ _ _ _ _ _ _ Hs a h1 E1) as [f Hf]. destruct (h_ctr h0) as [f'|] eqn:Ef; [by eexists|].
        rewrite Hf in Hle. done.
    - intros a h0 Ha. destruct (HK' a h0 Ha) as [[-> ->]|(_ & _ & h1 & E1 & _ & Hc1 & _ & Hle)].
      + simpl. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o h Kh) as [_ Hc']. split; [apply fle_refl|done].
      + destruct (os_cap _ _ _ _ _ _ _ _ _ Hs a h1 E1) as [L1 L2]. rewrite Hc1. split; [eapply fle_trans; [exact Hle|done]|done].
    - pose proof (ktsumC_kact (Some N) (C ∖ fchans w) o i (pt_shift 1 x) K0
        (ktsumC_ktick _ _ _ _ _ _ (ktsumC_mrem _ _ _ _ (ktsumC_sub _ C _ _ ltac:(apply subseteq_difference_l; done)
          (os_tsum _ _ _ _ _ _ _ _ _ Hs))))
        ltac:(rewrite HdK0; apply elem_of_difference; by split)) as H.
      unfold kact in H. rewrite Hcap in H. intros a h0 h0' H1 H2 Hca. exact (H a h0 h0' H1 H2 Hca).
    - intros a h0 _ Ha. destruct (HK' a h0 Ha) as [[-> ->]|(_ & _ & h1 & E1 & _ & Hc1 & _ & _)].
      + simpl. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs o h Kh) as [_ Hc']. eapply fle_trans; [exact Hc'|apply Hηtop].
      + rewrite Hc1. destruct (os_cap _ _ _ _ _ _ _ _ _ Hs a h1 E1) as [_ Hc']. eapply fle_trans; [exact Hc'|apply Hηtop].
  Qed.
End osend.
