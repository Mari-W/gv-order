(** * P-Connect, P-Held and P-Ready of the composite (on held ends)

    At mode [Some N] the composite's held ends Ξ1 ∪ Ξ2 are consistent
    ([hok_comp]): the cut channels are restricted in the composite, their
    two entries are dual by [conn] and make a pair by [hcut]. A thread of
    the composite is a thread of one side, so P-Ready's order condition
    is that side's ([hready_comp]). *)

From GV Require Export compat.ConnectCross.

(** A thread with a redex rules out P-Stop's irreducible configuration. *)
Lemma waits_not_irred κ cm n Vl Pl X W1 Ξ T (q : config) s o :
  MPclauses κ cm n Vl Pl (Vm κ cm n) X W1 Ξ T q → waits q s o → ¬ pirred (erase q).
Proof.
  intros (Hs & _) (e & σ & e' & He & Hst & _) Hi. destruct (Hs Hi) as (v & E & Eq & Hv & HE).
  assert (e ∈ (erase q).2) as Hin by (apply elem_of_soup; eauto). rewrite Eq in Hin. simpl in Hin.
  apply gmultiset_elem_of_disj_union in Hin as [Hin|Hin].
  - apply gmultiset_elem_of_singleton in Hin as ->. apply (val_no_tstep v _ e' Hst). by eapply Vm_val.
  - rewrite (HE e Hin) in Hst. by apply (val_no_tstep EUnit _ e' Hst).
Qed.

Lemma lfit_sym σ σ' : lfit σ σ' → lfit σ' σ.
Proof. destruct σ, σ'; simpl; tauto. Qed.

Section held.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma hok1 N : cm = Some N → hok N T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok N TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut N K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma nd12 t : t ∈ dom q1.2 → t ∉ dom q2.2.
  Proof. intros A B. pose proof HMd as H. apply map_disjoint_dom in H. by apply (H t). Qed.
  Local Lemma lkΞ1 o he : Ξ1 !! o = Some he → (Ξ1 ∪ Ξ2) !! o = Some he.
  Proof. intros E. by apply lookup_union_Some_l. Qed.
  Local Lemma lkΞ2 o he : Ξ2 !! o = Some he → (Ξ1 ∪ Ξ2) !! o = Some he.
  Proof. intros E. rewrite lookup_union_r_held; [done|]. intros A. apply (Hdis o); [done|by eapply elem_of_dom_2]. Qed.
  Local Lemma lkΞ o he : (Ξ1 ∪ Ξ2) !! o = Some he → Ξ1 !! o = Some he ∨ Ξ2 !! o = Some he.
  Proof. intros E. apply lookup_union_Some_raw in E as [?|[_ ?]]; auto. Qed.
  Local Lemma lkq t e : qc.2 !! t = Some e → q1.2 !! t = Some e ∨ q2.2 !! t = Some e.
  Proof. intros E. apply lookup_union_Some_raw in E as [?|[_ ?]]; auto. Qed.

  (** The entries of the two ends of a channel of the composite. *)
  Local Lemma both N o he he' : cm = Some N → ech o ∈ qc.1 → (Ξ1 ∪ Ξ2) !! o = Some he → (Ξ1 ∪ Ξ2) !! edual o = Some he' →
    (Ξ1 !! o = Some he ∧ Ξ1 !! edual o = Some he' ∧ ech o ∈ q1.1) ∨
    (Ξ2 !! o = Some he ∧ Ξ2 !! edual o = Some he' ∧ ech o ∈ q2.1) ∨
    (Ξ1 !! o = Some he ∧ Ξ2 !! edual o = Some he' ∧ ech o ∈ K) ∨
    (Ξ2 !! o = Some he ∧ Ξ1 !! edual o = Some he' ∧ ech o ∈ K).
  Proof.
    intros Hcm Ho E1 E2. pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (hc_KD _ _ _ _ _ _ _ _ _ Hm) as HKD.
    destruct (lkΞ _ _ E1) as [A|A], (lkΞ _ _ E2) as [B|B].
    - left. split_and!; [done|done|]. apply (hk_both N T q1 Ξ1 o (hok1 N Hcm)); by eapply elem_of_dom_2.
    - right; right; left. split_and!; [done|done|]. pose proof (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o (elem_of_dom_2 _ _ _ A)) as Z.
      pose proof (hc_ch2 _ _ _ _ _ _ _ _ _ Hm (edual o) (elem_of_dom_2 _ _ _ B)) as Z'.
      rewrite ech_edual in Z'. destruct Z as [Z|[Z|Z]], Z' as [Z'|[Z'|Z']]; try done; set_solver.
    - right; right; right. split_and!; [done|done|]. pose proof (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o (elem_of_dom_2 _ _ _ A)) as Z.
      pose proof (hc_ch1 _ _ _ _ _ _ _ _ _ Hm (edual o) (elem_of_dom_2 _ _ _ B)) as Z'.
      rewrite ech_edual in Z'. destruct Z as [Z|[Z|Z]], Z' as [Z'|[Z'|Z']]; try done; set_solver.
    - right; left. split_and!; [done|done|]. apply (hk_both N TUnit q2 Ξ2 o (hok2 N Hcm)); by eapply elem_of_dom_2.
  Qed.

  Lemma hok_comp N : cm = Some N → hok N T qc (Ξ1 ∪ Ξ2).
  Proof.
    intros Hcm. pose proof (hok1 N Hcm) as Hk1. pose proof (hok2 N Hcm) as Hk2. pose proof (hcut0 N Hcm) as Hct.
    pose proof Hc as [Hd1 Hd2 [Hcd Hcl] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (hc_KD _ _ _ _ _ _ _ _ _ Hm) as HKD.
    assert (∀ o, o ∈ dom ΣC → o ∈ dom Ξ1) as DC.
    { intros o Ho. apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. set_solver. }
    assert (∀ o, o ∈ dom ΣD → o ∈ dom Ξ2) as DD.
    { intros o Ho. apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. set_solver. }
    (* the protocols and points of the two ends of a cut channel *)
    assert (∀ o t t' S x S' x' fm fm', ech o ∈ K → Ξ1 !! o = Some (t, ((S, x), fm)) → Ξ2 !! edual o = Some (t', ((S', x'), fm')) →
      x' = x‾) as Pt.
    { intros o t t' S x S' x' fm fm' Ho E1 E2.
      assert ((Σ1 ∪ ΣC) !! o = Some (S, x)) as L1.
      { rewrite (hc_look1 _ _ _ _ _ _ _ _ _ Hm). rewrite decide_False by set_solver. by rewrite lookup_hfst, E1. }
      assert ((Σ2 ∪ ΣD) !! edual o = Some (S', x')) as L2.
      { rewrite (hc_look2 _ _ _ _ _ _ _ _ _ Hm). rewrite decide_False by (rewrite ech_edual; set_solver). by rewrite lookup_hfst, E2. }
      apply lookup_union_Some_raw in L1 as [L1|[_ L1]].
      { exfalso. apply (H1C (ech o)); [apply elem_of_chans_of; by eapply elem_of_dom_2|done]. }
      apply lookup_union_Some_raw in L2 as [L2|[_ L2]].
      { exfalso. apply (H2C (ech o)); [rewrite <-ech_edual; apply elem_of_chans_of; by eapply elem_of_dom_2|done]. }
      destruct (Hcl _ _ _ L1) as (S'' & L2' & _). rewrite L2 in L2'. by injection L2' as _ ->. }
    constructor.
    - exact (hk_tfree Hk1).
    - intros o i en E. destruct (lkΞ _ _ E) as [A|A].
      + destruct (hk_thread Hk1 o i en A) as [e He]. exists e. by apply lookup_union_Some_l.
      + destruct (hk_thread Hk2 o i en A) as [e He]. exists e. apply lookup_union_Some_r; [exact HMd|done].
    - intros o Ho. simpl in Ho. rewrite !dom_union_L, !elem_of_union.
      apply elem_of_union in Ho as [Ho|Ho]; [apply elem_of_union in Ho as [Ho|Ho]|].
      + destruct (hk_restr Hk1 o Ho). tauto.
      + destruct (hk_restr Hk2 o Ho). tauto.
      + apply chans_of_elem in Ho as (u & Hu & Eu). apply ech_eq in Eu as [->| ->].
        * split; [left; by apply DC|right; apply DD, Hcd; by rewrite edual_edual].
        * split; [right; apply DD, Hcd; by rewrite edual_edual|left; rewrite edual_edual; by apply DC].
    - intros o i i' S x S' x' fm fm' Ho E1 E2.
      destruct (both N o _ _ Hcm Ho E1 E2) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]].
      + exact (hk_dual Hk1 o i i' S x S' x' fm fm' C A B).
      + exact (hk_dual Hk2 o i i' S x S' x' fm fm' C A B).
      + split; [exact (Pt o i i' S x S' x' fm fm' C A B)|]. exact (mpair_idle _ _ _ (Hct o _ _ C A B)).
      + split.
        * pose proof (Pt (edual o) i' i S' x' S x fm' fm ltac:(by rewrite ech_edual) B ltac:(by rewrite edual_edual)) as P.
          rewrite P. by rewrite pt_dual_dual.
        * exact (mpair_idle _ _ _ (mpair_sym _ _ _ (Hct (edual o) _ _ ltac:(by rewrite ech_edual) B ltac:(by rewrite edual_edual)))).
    - rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hm). by apply pfree_union.
    - intros o en E. unfold hview in E. rewrite lookup_fmap in E. apply fmap_Some in E as (he & E & ->).
      destruct (lkΞ _ _ E) as [A|A].
      + apply (hk_cap Hk1 o). unfold hview. by rewrite lookup_fmap, A.
      + apply (hk_cap Hk2 o). unfold hview. by rewrite lookup_fmap, A.
    - intros o en en' Ho E1 E2. unfold hview in E1, E2. rewrite lookup_fmap in E1, E2.
      apply fmap_Some in E1 as (he & E1 & ->). apply fmap_Some in E2 as (he' & E2 & ->).
      destruct (both N o _ _ Hcm Ho E1 E2) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]].
      + apply (hk_tsum Hk1 o); [done|unfold hview; by rewrite lookup_fmap, A|unfold hview; by rewrite lookup_fmap, B].
      + apply (hk_tsum Hk2 o); [done|unfold hview; by rewrite lookup_fmap, A|unfold hview; by rewrite lookup_fmap, B].
      + exact (proj1 (Hct o _ _ C A B)).
      + exact (proj1 (mpair_sym _ _ _ (Hct (edual o) _ _ ltac:(by rewrite ech_edual) B ltac:(by rewrite edual_edual)))).
    - intros s o (e & σ & e' & He & Hst & Ho). destruct (lkq _ _ He) as [A|A].
      + destruct (hk_redex Hk1 s o) as [en E]; [by exists e, σ, e'|]. exists en. by apply lkΞ1.
      + destruct (hk_redex Hk2 s o) as [en E]; [by exists e, σ, e'|]. exists en. by apply lkΞ2.
    - intros s o e σ e' en He Hst Ho Nl E. unfold hview in E. rewrite lookup_fmap in E. apply fmap_Some in E as (he & E & ->).
      destruct (lkq _ _ He) as [A|A].
      + destruct (hk_redex Hk1 s o) as [en1 E1]; [by exists e, σ, e'|]. rewrite (lkΞ1 _ _ E1) in E. simplify_eq.
        refine (hk_wait Hk1 s o e σ e' en1 A Hst Ho Nl _). unfold hview. by rewrite lookup_fmap, E1.
      + destruct (hk_redex Hk2 s o) as [en1 E1]; [by exists e, σ, e'|]. rewrite (lkΞ2 _ _ E1) in E. simplify_eq.
        refine (hk_wait Hk2 s o e σ e' en1 A Hst Ho Nl _). unfold hview. by rewrite lookup_fmap, E1.
    - intros s s' e e' f f' σ σ' o Ho He Hst Hos Hf Hst' Hos'.
      destruct (lkq _ _ He) as [A|A], (lkq _ _ Hf) as [B|B].
      + destruct (hk_redex Hk1 s o) as [en1 E1]; [by exists e, σ, e'|].
        destruct (hk_redex Hk1 s' (edual o)) as [en2 E2]; [by exists f, σ', f'|].
        apply (hk_fit Hk1 s s' e e' f f' σ σ' o); try done.
        apply (hk_both N T q1 Ξ1 o Hk1); by eapply elem_of_dom_2.
      + destruct (hk_redex Hk1 s o) as [en1 E1]; [by exists e, σ, e'|].
        destruct (hk_redex Hk2 s' (edual o)) as [en2 E2]; [by exists f, σ', f'|].
        destruct (both N o _ _ Hcm Ho (lkΞ1 _ _ E1) (lkΞ2 _ _ E2)) as [(_ & B' & _)|[(A' & _ & _)|[(_ & _ & Hk)|(A' & _ & _)]]];
          [exfalso; apply (Hdis (edual o)); by eapply elem_of_dom_2|exfalso; apply (Hdis o); by eapply elem_of_dom_2
          | |exfalso; apply (Hdis o); by eapply elem_of_dom_2].
        apply (skind_fit σ σ' (s, en1).2.1.1 (s', en2).2.1.1); [| |exact (proj2 (Hct o _ _ Hk E1 E2))].
        * eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ1 T q1.1 q1.2); [|exact A|exact Hst|exact Hos|set_solver|].
          -- pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). rewrite (surjective_pairing q1) in HS. exact HS.
          -- unfold hview. by rewrite lookup_fmap, E1.
        * eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ2 TUnit q2.1 q2.2); [|exact B|exact Hst'|exact Hos'|rewrite ech_edual; set_solver|].
          -- pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). rewrite (surjective_pairing q2) in HS. exact HS.
          -- unfold hview. by rewrite lookup_fmap, E2.
      + destruct (hk_redex Hk2 s o) as [en1 E1]; [by exists e, σ, e'|].
        destruct (hk_redex Hk1 s' (edual o)) as [en2 E2]; [by exists f, σ', f'|].
        destruct (both N o _ _ Hcm Ho (lkΞ2 _ _ E1) (lkΞ1 _ _ E2)) as [(A' & _ & _)|[(_ & B' & _)|[(A' & _ & _)|(_ & _ & Hk)]]];
          [exfalso; apply (Hdis o); by eapply elem_of_dom_2|exfalso; apply (Hdis (edual o)); by eapply elem_of_dom_2
          |exfalso; apply (Hdis o); by eapply elem_of_dom_2|].
        apply lfit_sym.
        apply (skind_fit σ' σ (s', en2).2.1.1 (s, en1).2.1.1);
          [| |exact (proj2 (Hct (edual o) _ _ ltac:(by rewrite ech_edual) E2 ltac:(by rewrite edual_edual; exact E1)))].
        * eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ1 T q1.1 q1.2); [|exact B|exact Hst'|exact Hos'|rewrite ech_edual; set_solver|].
          -- pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). rewrite (surjective_pairing q1) in HS. exact HS.
          -- unfold hview. by rewrite lookup_fmap, E2.
        * eapply (ifc_kind κ cm n _ _ _ _ W1 Ξ2 TUnit q2.1 q2.2); [|exact A|exact Hst|exact Hos|set_solver|].
          -- pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & HS). rewrite (surjective_pairing q2) in HS. exact HS.
          -- unfold hview. by rewrite lookup_fmap, E1.
      + destruct (hk_redex Hk2 s o) as [en1 E1]; [by exists e, σ, e'|].
        destruct (hk_redex Hk2 s' (edual o)) as [en2 E2]; [by exists f, σ', f'|].
        apply (hk_fit Hk2 s s' e e' f f' σ σ' o); try done.
        apply (hk_both N TUnit q2 Ξ2 o Hk2); by eapply elem_of_dom_2.
    - intros o i en E Hid. destruct (lkΞ _ _ E) as [B|B].
      + destruct (hk_busy Hk1 o i en B Hid) as (e & α & e' & He & Hs). exists e, α, e'. split; [by apply lookup_union_Some_l|done].
      + destruct (hk_busy Hk2 o i en B Hid) as (e & α & e' & He & Hs). exists e, α, e'.
        split; [apply lookup_union_Some_r; [exact HMd|done]|done].
  Qed.

  Lemma hready_comp N : cm = Some N → hready W1 qc (Ξ1 ∪ Ξ2).
  Proof.
    intros Hcm s o (e & σ & e' & He & Hst & Ho) Nl k en Ek Nk Nid.
    destruct (lkq _ _ He) as [A|A].
    - pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as H1. pose proof H1 as (_ & Hr & _).
      assert (waits q1 s o) as W by (by exists e, σ, e').
      destruct (Hr (waits_not_irred _ _ _ _ _ _ _ _ _ _ _ _ H1 W)) as [_ Hrd]. rewrite Hcm in Hrd.
      destruct (lkΞ _ _ Ek) as [B|B].
      + destruct (hk_redex (hok1 N Hcm) s o W) as [eno Eo].
        unfold hpt. rewrite (lkΞ1 _ _ Eo). pose proof (Hrd s o W) as Hr1.
        assert (¬ link_at q1 s) as Nl1 by (intros (e1 & os & e1' & E1 & S1); apply Nl; exists e1, os, e1'; split; [by apply lookup_union_Some_l|done]).
        pose proof (Hr1 Nl1 k en B Nk Nid) as R. unfold hpt in R. by rewrite Eo in R.
      + exfalso. destruct (hk_thread (hok2 N Hcm) k s en B) as [? ?]. apply (nd12 s); by eapply elem_of_dom_2.
    - pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as H2. pose proof H2 as (_ & Hr & _).
      assert (waits q2 s o) as W by (by exists e, σ, e').
      destruct (Hr (waits_not_irred _ _ _ _ _ _ _ _ _ _ _ _ H2 W)) as [_ Hrd]. rewrite Hcm in Hrd.
      destruct (lkΞ _ _ Ek) as [B|B].
      + exfalso. destruct (hk_thread (hok1 N Hcm) k s en B) as [? ?]. apply (nd12 s); by eapply elem_of_dom_2.
      + destruct (hk_redex (hok2 N Hcm) s o W) as [eno Eo].
        unfold hpt. rewrite (lkΞ2 _ _ Eo). pose proof (Hrd s o W) as Hr1.
        assert (¬ link_at q2 s) as Nl1.
        { intros (e1 & os & e1' & E1 & S1). apply Nl. exists e1, os, e1'. split; [apply lookup_union_Some_r; [exact HMd|done]|done]. }
        pose proof (Hr1 Nl1 k en B Nk Nid) as R. unfold hpt in R. by rewrite Eo in R.
  Qed.
End held.
