(** * P-Connect, external messages of the composite (stage S4)

    Q-Send and Q-Recv of the composite. A send of a component can move
    cut ends, whose dual ends in the other component then join the
    interface. A receive can bring ends whose dual ends lie in the other
    component, and they become cut ends. Both re-split the cut by the
    composite's new interface (compat/ConnectSendEnv.v). *)

From GV Require Export compat.ConnectExt compat.ConnectSendEnv.

(** ** Facts on cuts and hops the external messages read *)

Lemma mhop_sub Ψv Ψv1 Ψout : Ψv ⊆ Ψv1 → mhop Ψv1 Ψout → mhop Ψv Ψout.
Proof.
  intros Hs [Hf Hh]. split.
  - intros o f Ho Hf' Hi. apply elem_of_dom in Ho as [en E]. pose proof (lookup_weaken _ _ _ _ E Hs) as E1.
    apply (Hf o f).
    + by eapply elem_of_dom_2.
    + unfold mctr in *. rewrite lookup_fmap in Hf' |- *. rewrite E in Hf'. by rewrite E1.
    + intros (S & HS & Hid). apply Hi. exists S. split; [|done]. unfold mpen in *.
      rewrite lookup_fmap in HS |- *. rewrite E1 in HS. by rewrite E.
  - intros o en en' Hv Ho. apply (Hh o en en'); [by eapply lookup_weaken|done].
Qed.

(** The two sides of a cut hold no common end. *)
Lemma conn_dom_disj (A B : senv) C1 (D E : senv) C2 : conn A B C1 D E C2 → dom (A ∪ B) ## dom (D ∪ E).
Proof.
  intros [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C _ _ _]. pose proof (cut_dual_chans _ _ Hcut) as HKD.
  destruct Hcut as [Hcd _]. rewrite !dom_union_L. intros o Ho1 Ho2.
  apply elem_of_union in Ho1 as [Ho1|Ho1]; apply elem_of_union in Ho2 as [Ho2|Ho2].
  - apply (H12 (ech o)); by apply elem_of_chans_of.
  - apply (H1C (ech o)); [by apply elem_of_chans_of|]. rewrite <-HKD. by apply elem_of_chans_of.
  - apply (H2C (ech o)); [by apply elem_of_chans_of|by apply elem_of_chans_of].
  - apply Hcd in Ho2. by apply (HfC o).
Qed.

Lemma mconn_dom_disj cm (A B : menv) C1 (D E : menv) C2 : mconn cm A B C1 D E C2 → (A ∪ B) ##ₘ (D ∪ E).
Proof.
  intros [Hc _]. apply map_disjoint_dom. pose proof (conn_dom_disj _ _ _ _ _ _ Hc) as H.
  by rewrite <-!dom_mproj, !mproj_union.
Qed.

(** ** The views of a send of a component on an interface end *)

Section sendm.
  #[local] Set Default Proof Using "All".
  Context (cm : option fuel) (Ψ1 ΨC Ψ2 ΨD : menv) (C1 C2 : gset chan) (Hm : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2).
  Context (o : cend) (Do : o ∈ dom (mproj Ψ1)).
  Context (Ψv1 Ψr1 : menv) (Dvr : Ψv1 ##ₘ Ψr1) (Edel : delete o (Ψ1 ∪ ΨC) = Ψv1 ∪ Ψr1).
  Context (Θe1 Σe1 : senv) (HΘe : ∀ o', o' ∈ dom Θe1 → ech o' ∈ C1) (Hss : send_split (mproj (Ψ1 ∪ ΨC)) Σe1 Θe1).
  Context (Ψout Ψe1 : menv) (Hout : mproj Ψout = mproj Ψv1 ∪ Θe1) (Hpe : mproj Ψe1 = Σe1).
  Context (Hcnt : cnt cm (λ N, mhop Ψv1 Ψout ∧ mext N Θe1 Ψout Ψe1 ∧ mwf Ψout ∧ mwf Ψe1)).
  Context (vo : mentry) (Hvo : fle vo.2.1 vo.2.2).

  Local Abbreviation Σ := (mproj Ψ1 ∪ mproj Ψ2).
  Local Abbreviation ΨDm := (filter (λ kv : cend * mentry, edual kv.1 ∈ dom Ψv1) ΨD).
  Local Abbreviation E1m := (<[o := vo]> (Ψr1 ∪ Ψe1)).
  Local Abbreviation E2m := (Ψ2 ∪ ΨD).
  Local Abbreviation Σ'm := (<[o := vo]> ((mfin Σ Ψr1 ∪ Ψ2) ∪ (Ψe1 ∪ ΨDm))).
  Local Abbreviation Σ' := (mproj Σ'm).

  Local Lemma Hc : conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2.
  Proof. by destruct Hm. Qed.
  Local Lemma Dvr' : mproj Ψv1 ##ₘ mproj Ψr1.
  Proof. by apply mdisj. Qed.
  Local Lemma Edel' : delete o (mproj Ψ1 ∪ mproj ΨC) = mproj Ψv1 ∪ mproj Ψr1.
  Proof. by rewrite <-mproj_union, <-mproj_union, <-Edel, mproj_delete. Qed.
  Local Lemma Hss' : send_split (mproj Ψ1 ∪ mproj ΨC) Σe1 Θe1.
  Proof. by rewrite <-mproj_union. Qed.

  Local Lemma dm (X : menv) e : e ∈ dom (mproj X) ↔ e ∈ dom X.
  Proof. by rewrite dom_mproj. Qed.

  Local Lemma pDm : mproj ΨDm = filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) (mproj ΨD).
  Proof. apply mproj_filter. intros e en. simpl. by rewrite dom_mproj. Qed.

  Local Lemma pΣ' : Σ' = <[o := vo.1]> ((fin Σ (mproj Ψr1) ∪ mproj Ψ2) ∪
      (Σe1 ∪ filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) (mproj ΨD))).
  Proof. by rewrite mproj_insert, !mproj_union, mproj_mfin, Hpe, pDm. Qed.

  Local Lemma pE1 : mproj E1m = <[o := vo.1]> (mproj Ψr1 ∪ Σe1).
  Proof. by rewrite mproj_insert, mproj_union, Hpe. Qed.

  Local Lemma pE2 : mproj E2m = mproj Ψ2 ∪ mproj ΨD.
  Proof. by rewrite mproj_union. Qed.

  Local Lemma Lv e en : Ψv1 !! e = Some en → (Ψ1 ∪ ΨC) !! e = Some en ∧ e ≠ o.
  Proof. intros H. assert ((Ψv1 ∪ Ψr1) !! e = Some en) as H' by (by apply lookup_union_Some_l).
    rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. Qed.
  Local Lemma Lr e en : Ψr1 !! e = Some en → (Ψ1 ∪ ΨC) !! e = Some en ∧ e ≠ o.
  Proof. intros H. assert ((Ψv1 ∪ Ψr1) !! e = Some en) as H' by (by apply lookup_union_Some_r).
    rewrite <-Edel in H'. apply lookup_delete_Some in H' as [? ?]. done. Qed.

  Local Lemma De e : e ∈ dom Σe1 → ech e ∈ C1 ∧ edual e ∈ dom Θe1 ∧ e ∉ dom Θe1.
  Proof.
    intros H. destruct Hss as (_ & Hs2 & _). apply Hs2 in H as [A B]. split; [|done].
    rewrite <-ech_edual. by apply HΘe.
  Qed.

  Local Lemma side1 e en : (Ψ1 ∪ ΨC) !! e = Some en → (Ψ1 !! e = Some en ∧ e ∈ dom (mproj Ψ1)) ∨ (ΨC !! e = Some en ∧ e ∈ dom (mproj ΨC)).
  Proof.
    intros H. apply lookup_union_Some_raw in H as [H|[_ H]]; [left|right]; split; try done;
      rewrite dom_mproj; by eapply elem_of_dom_2.
  Qed.

  Local Lemma not_c1 e : ech e ∈ C1 → e ∉ dom Ψ1 ∧ e ∉ dom ΨC ∧ e ∉ dom Ψ2 ∧ e ∉ dom ΨD.
  Proof. intros H. destruct (cls_c1 _ _ _ _ _ _ Hc e H) as (A1 & A2 & A3 & A4 & _). rewrite !dom_mproj in *. tauto. Qed.

  Local Lemma dout e : e ∈ dom Ψout ↔ e ∈ dom Ψv1 ∨ e ∈ dom Θe1.
  Proof. by rewrite <-dom_mproj, Hout, dom_union_L, elem_of_union, dom_mproj. Qed.

  Lemma sm_vr : mfin Σ Ψv1 ##ₘ mfin Σ Ψr1 ∪ Ψ2.
  Proof.
    apply mdisj. rewrite mproj_union, !mproj_mfin.
    exact (snd_vr _ _ _ _ _ _ Hc o Do _ _ _ _ Dvr' Edel' HΘe Hss' vo.1).
  Qed.

  Lemma sm_del : delete o (Ψ1 ∪ Ψ2) = mfin Σ Ψv1 ∪ (mfin Σ Ψr1 ∪ Ψ2).
  Proof.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    assert ((Ψ1 ∪ ΨC) ##ₘ Ψ2) as D12.
    { apply mdisj. rewrite mproj_union. apply map_disjoint_union_l. split; apply chans_disj_map; set_solver. }
    apply (submap_dom_eq _ _ (Ψ1 ∪ ΨC ∪ Ψ2)).
    - apply map_subseteq_spec. intros e en He. apply lookup_delete_Some in He as [_ He].
      apply lookup_union_Some_raw in He as [He|[N1 He]].
      + by do 2 apply lookup_union_Some_l.
      + by apply lookup_union_Some_r.
    - apply map_union_least; [|apply map_union_least].
      + etrans; [apply map_filter_subseteq|]. etrans; [apply map_union_subseteq_l|]. rewrite <-Edel.
        etrans; [apply delete_subseteq|]. apply map_union_subseteq_l.
      + etrans; [apply map_filter_subseteq|]. etrans; [apply map_union_subseteq_r; exact Dvr|]. rewrite <-Edel.
        etrans; [apply delete_subseteq|]. apply map_union_subseteq_l.
      + by apply map_union_subseteq_r.
    - rewrite <-!dom_mproj, mproj_delete, !mproj_union, !mproj_mfin.
      by rewrite (snd_del _ _ _ _ _ _ Hc o Do _ _ _ _ Dvr' Edel' HΘe Hss' vo.1).
  Qed.

  Lemma sm_cnt : cnt cm (λ N, mhop (mfin Σ Ψv1) Ψout ∧ mext N (fout Σ (mproj Ψv1) ∪ Θe1) Ψout (Ψe1 ∪ ΨDm) ∧
    mwf Ψout ∧ mwf (Ψe1 ∪ ΨDm)).
  Proof.
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcnt) as (Hhop & Hext & Hwo & Hwe).
    destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & W1 & WC & W2 & WD).
    split_and!; [eapply mhop_sub; [apply map_filter_subseteq|done]| |done|].
    - intros c en en' Dc Hc_ He. rewrite dom_union_L, elem_of_union in Dc.
      destruct Dc as [Dc|Dc].
      + apply fout_dom in Dc as [Dv NΣ]. rewrite dm in Dv. apply elem_of_dom in Dv as [ev Ev].
        destruct (Lv _ _ Ev) as [Ev1 _]. destruct (side1 _ _ Ev1) as [[_ D1]|[HC DC]].
        { exfalso. apply NΣ. rewrite dom_union_L. set_solver. }
        destruct (cls_C _ _ _ _ _ _ Hc c DC) as (_ & _ & _ & Nc1 & _ & Nd1 & NdC & Nd2 & DdD).
        assert (ΨD !! edual c = Some en') as HD.
        { apply lookup_union_Some_raw in He as [He|[NE He]].
          - apply lookup_union_Some_raw in He as [He|[_ He]].
            + exfalso. assert (edual c ∈ dom Σe1) as Hs by (rewrite <-Hpe, dm; by eapply elem_of_dom_2).
              destruct (De _ Hs) as (Hc1 & _). apply Nc1. by rewrite <-ech_edual.
            + by apply map_lookup_filter_Some in He as [? _].
          - exfalso. assert (edual c ∈ dom Ψout) as Do' by (by eapply elem_of_dom_2). apply dout in Do' as [Do'|Do'].
            + apply elem_of_dom in Do' as [e2 E2]. destruct (Lv _ _ E2) as [F2 _].
              destruct (side1 _ _ F2) as [[_ D]|[_ D]]; [by apply Nd1|by apply NdC].
            + apply Nc1. rewrite <-ech_edual. by apply HΘe. }
        eapply mpair_mono; [| |exact (Hcut c ev en' HC HD)].
        * destruct Hhop as [_ Hh]. by destruct (Hh c ev en Ev Hc_).
        * rewrite (payload_proj Ψv1 Ψout Θe1 c ev en Hout Ev Hc_). apply ssub_refl.
      + apply (Hext c en en' Dc Hc_). apply lookup_union_Some_raw in He as [He|[NE He]].
        * apply lookup_union_Some_raw in He as [He|[_ He]]; [by apply lookup_union_Some_l|].
          exfalso. apply map_lookup_filter_Some in He as [He _]. destruct (not_c1 c (HΘe c Dc)) as (_ & _ & _ & ND).
          destruct (cls_c1 _ _ _ _ _ _ Hc (edual c) ltac:(rewrite ech_edual; by apply HΘe)) as (_ & _ & _ & ND' & _).
          apply ND'. rewrite dm. by eapply elem_of_dom_2.
        * apply lookup_union_Some_raw. right. split; [|done].
          apply lookup_union_None in NE as [NE _]. done.
    - apply mwf_union; [done|]. eapply mwf_sub; [apply map_filter_subseteq|done].
  Qed.

  Local Lemma Hcn : conn (fin Σ' (mproj E1m)) (fout Σ' (mproj E1m)) (C1 ∖ set_map ech (dom (mproj Ψv1) ∪ dom Θe1))
      (fin Σ' (mproj E2m)) (fout Σ' (mproj E2m)) C2.
  Proof. rewrite pΣ', pE1, pE2. exact (snd_conn _ _ _ _ _ _ Hc o Do _ _ _ _ Dvr' Edel' HΘe Hss' vo.1). Qed.

  Local Lemma Hif : fin Σ' (mproj E1m) ∪ fin Σ' (mproj E2m) = Σ'.
  Proof. rewrite pΣ', pE1, pE2. exact (snd_iface _ _ _ _ _ _ Hc o Do _ _ _ _ Dvr' Edel' HΘe Hss' vo.1). Qed.

  Lemma sm_conn : mconn cm (mfin Σ' E1m) (mfout Σ' E1m) (C1 ∖ set_map ech (dom (mproj Ψv1) ∪ dom Θe1))
      (mfin Σ' E2m) (mfout Σ' E2m) C2.
  Proof.
    split; [rewrite !mproj_mfin, !mproj_mfout; exact Hcn|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcnt) as (Hhop & Hext & Hwo & Hwe).
    destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & W1 & WC & W2 & WD).
    assert (mwf E1m) as HW1.
    { apply mwf_insert; [|done]. apply mwf_union; [|done].
      intros e en He. destruct (Lr _ _ He) as [H _]. by apply (mwf_union _ _ W1 WC e en). }
    assert (mwf E2m) as HW2 by (by apply mwf_union).
    split_and!; [|by apply mwf_mfin|by apply mwf_mfout|by apply mwf_mfin|by apply mwf_mfout].
    intros c en en' H1 H2. apply mfout_lookup in H1 as [H1 Nc1]. apply mfout_lookup in H2 as [H2 Nc2].
    assert (c ≠ o) as Nco.
    { intros ->. apply Nc1. rewrite dm, dom_insert_L. set_solver. }
    rewrite lookup_insert_ne in H1 by done.
    apply lookup_union_Some_raw in H1 as [Hr|[_ He]].
    - destruct (Lr _ _ Hr) as [H _]. destruct (side1 _ _ H) as [[H1' D1]|[HC DC]].
      + exfalso. apply Nc1. rewrite dm. apply elem_of_dom. exists en.
        rewrite lookup_insert_ne by done. apply lookup_union_Some_l, lookup_union_Some_l.
        apply mfin_lookup. split; [done|]. rewrite dom_union_L. set_solver.
      + destruct (cls_C _ _ _ _ _ _ Hc c DC) as (_ & _ & _ & _ & _ & _ & _ & Nd2 & _).
        apply lookup_union_Some_raw in H2 as [H2|[_ HD]]; [exfalso; apply Nd2; rewrite dm; by eapply elem_of_dom_2|].
        by apply (Hcut c).
    - exfalso. apply Nc1. rewrite dm. apply elem_of_dom. exists en. rewrite lookup_insert_ne by done.
      apply lookup_union_Some_raw. right. split; [|by apply lookup_union_Some_l].
      assert (c ∈ dom Σe1) as Hs by (rewrite <-Hpe, dm; by eapply elem_of_dom_2).
      destruct (De _ Hs) as (Hc1 & _). destruct (not_c1 c Hc1) as (N1 & NC & N2 & _).
      apply lookup_union_None. split.
      + apply map_lookup_filter_None. left. apply eq_None_not_Some. intros [? Hr]. destruct (Lr _ _ Hr) as [Hr' _]. apply elem_of_dom_2 in Hr'. rewrite dom_union_L in Hr'. set_solver.
      + by apply not_elem_of_dom.
  Qed.

  Lemma sm_iface : mfin Σ' E1m ∪ mfin Σ' E2m = Σ'm.
  Proof.
    pose proof (mconn_dom_disj _ _ _ _ _ _ _ sm_conn) as D. rewrite !mfin_fout in D.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    apply (submap_dom_eq _ _ (E1m ∪ E2m)).
    - apply map_union_least.
      + etrans; [apply map_filter_subseteq|apply map_union_subseteq_l].
      + etrans; [apply map_filter_subseteq|by apply map_union_subseteq_r].
    - apply map_subseteq_spec. intros e en He. apply lookup_insert_Some in He as [[<- <-]|[Ne He]].
      { apply lookup_union_Some_l. apply lookup_insert_eq. }
      apply lookup_union_Some_raw in He as [He|[NL He]].
      + apply lookup_union_Some_raw in He as [He|[_ He]].
        * apply mfin_lookup in He as [He _]. apply lookup_union_Some_l. rewrite lookup_insert_ne by done.
          by apply lookup_union_Some_l.
        * apply lookup_union_Some_r; [done|]. by apply lookup_union_Some_l.
      + apply lookup_union_Some_raw in He as [He|[_ He]].
        * apply lookup_union_Some_l. rewrite lookup_insert_ne by done. apply lookup_union_Some_raw. right.
          split; [|done]. apply eq_None_not_Some. intros [? Hr].
          assert (e ∈ dom Σe1) as Hs by (rewrite <-Hpe, dm; by eapply elem_of_dom_2).
          destruct (De _ Hs) as (Hc1 & _). destruct (not_c1 e Hc1) as (N1 & NC & _).
          destruct (Lr _ _ Hr) as [Hr' _]. apply elem_of_dom_2 in Hr'. rewrite dom_union_L in Hr'. set_solver.
        * apply map_lookup_filter_Some in He as [He _]. apply lookup_union_Some_r; [done|].
          apply lookup_union_Some_raw. right. split; [|done]. apply not_elem_of_dom.
          intros D2. assert (e ∈ dom (mproj ΨD)) as DD by (rewrite dm; by eapply elem_of_dom_2).
          destruct (cls_D _ _ _ _ _ _ e Hc DD) as (N2 & _). apply N2. by rewrite dm.
    - rewrite <-(dom_mproj (mfin Σ' E1m ∪ mfin Σ' E2m)), <-(dom_mproj Σ'm), mproj_union, !mproj_mfin, Hif. done.
  Qed.
End sendm.

(** ** The views of a receive of a component on an interface end *)

Section recvm.
  #[local] Set Default Proof Using "All".
  Context (cm : option fuel) (Ψ1 ΨC Ψ2 ΨD : menv) (C1 C2 : gset chan) (Hm : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2).
  Context (Ψin : menv) (HΘ : set_map ech (dom (mproj Ψin)) ## C1 ∪ C2 ∪ chans_of (mproj ΨC)).
  Context (Hok : recv_ok (mproj Ψ1 ∪ mproj Ψ2) (mproj Ψin)).
  Context (Hcnt : cnt cm (λ N, mwf Ψin ∧ mrecv_ok N (Ψ1 ∪ Ψ2) Ψin)).

  Local Abbreviation E1m := (mrecv_env (Ψ1 ∪ ΨC) Ψin).
  Local Abbreviation E2m := (Ψ2 ∪ ΨD).
  Local Abbreviation Σ'm := (mrecv_env (Ψ1 ∪ Ψ2) Ψin).
  Local Abbreviation Σ' := (mproj Σ'm).

  Local Lemma Hcr : conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2.
  Proof. by destruct Hm. Qed.
  Local Lemma dmr (X : menv) e : e ∈ dom (mproj X) ↔ e ∈ dom X.
  Proof. by rewrite dom_mproj. Qed.

  (** An end of Ψin: new to every side, and off the cut. *)
  Local Lemma CΨ e : e ∈ dom Ψin → e ∉ dom Ψ1 ∧ e ∉ dom Ψ2 ∧ e ∉ dom ΨC ∧ e ∉ dom ΨD ∧
    edual e ∉ dom ΨC ∧ edual e ∉ dom ΨD ∧ ech e ∉ C1.
  Proof.
    intros H. rewrite <-dmr in H. pose proof Hcr as Hc0. destruct Hc0 as [_ _ Hcut _ _ _ _ _ _ _ _ _].
    pose proof (cut_dual_chans _ _ Hcut) as HKD.
    assert (ech e ∈ (set_map ech (dom (mproj Ψin)) : gset chan)) as Hm' by (by apply elem_of_map_2).
    assert (e ∉ dom (mproj Ψ1 ∪ mproj Ψ2)) as HnΣ by (by apply Hok). rewrite dom_union_L, not_elem_of_union in HnΣ.
    assert (∀ a (X : senv), a ∈ dom X → ech a ∈ chans_of X) as Hx by (intros; by apply elem_of_chans_of).
    rewrite <-!dmr. split_and!; try tauto.
    - intros D. apply Hx in D. clear -D Hm' HΘ. set_solver.
    - intros D. apply Hx in D. rewrite HKD in D. clear -D Hm' HΘ. set_solver.
    - intros D. apply Hx in D. rewrite ech_edual in D. clear -D Hm' HΘ. set_solver.
    - intros D. apply Hx in D. rewrite ech_edual, HKD in D. clear -D Hm' HΘ. set_solver.
    - clear -Hm' HΘ. set_solver.
  Qed.

  Lemma rm_ok1 : cnt cm (λ N, mwf Ψin ∧ mrecv_ok N (Ψ1 ∪ ΨC) Ψin).
  Proof.
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcnt) as [Hw Hr]. split; [done|].
    intros c en en' Hc_ He. apply (Hr c en en' Hc_).
    assert (c ∈ dom Ψin) as Dc by (by eapply elem_of_dom_2). destruct (CΨ c Dc) as (_ & _ & _ & _ & NdC & _).
    apply lookup_union_Some_raw in He as [He|[NE He]].
    - apply lookup_union_Some_raw in He as [He|[_ He]]; [by do 2 apply lookup_union_Some_l|].
      exfalso. apply NdC. by eapply elem_of_dom_2.
    - apply lookup_union_Some_raw. right. split; [|done]. apply lookup_union_None.
      apply lookup_union_None in NE as [N1 _]. split; [done|].
      apply not_elem_of_dom. intros D2. destruct (CΨ (edual c)) as (_ & N2 & _); [by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma Hcn_r : conn (fin Σ' (mproj E1m)) (fout Σ' (mproj E1m)) (C1 ∪ recv_back (mproj Ψ1 ∪ mproj ΨC) (mproj Ψin))
      (fin Σ' (mproj E2m)) (fout Σ' (mproj E2m)) C2.
  Proof.
    rewrite !mproj_mrecv_env, !mproj_union. exact (rcv_conn _ _ _ _ _ _ Hcr (mproj Ψin) HΘ Hok).
  Qed.

  Lemma rm_conn : mconn cm (mfin Σ' E1m) (mfout Σ' E1m) (C1 ∪ recv_back (mproj Ψ1 ∪ mproj ΨC) (mproj Ψin))
      (mfin Σ' E2m) (mfout Σ' E2m) C2.
  Proof.
    split; [rewrite !mproj_mfin, !mproj_mfout; exact Hcn_r|].
    apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcnt) as [Hw Hr].
    destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & W1 & WC & W2 & WD).
    assert (mwf E1m) as HW1 by (apply mwf_mrecv_env; [by apply mwf_union|done]).
    assert (mwf E2m) as HW2 by (by apply mwf_union).
    split_and!; [|by apply mwf_mfin|by apply mwf_mfout|by apply mwf_mfin|by apply mwf_mfout].
    intros c en en' H1 H2. apply mfout_lookup in H1 as [H1 Nc1]. apply mfout_lookup in H2 as [H2 Nc2].
    destruct (mrecv_env_lookup _ _ _ _ H1) as [[H1' Nd]|[H1' [Nd1 Nd2]]].
    - apply lookup_union_Some_raw in H1' as [H1'|[N1 HC]].
      + exfalso. apply Nc1. rewrite dmr. apply elem_of_dom. exists en. unfold mrecv_env.
        apply lookup_union_Some_l. apply map_lookup_filter_Some. split; [by apply lookup_union_Some_l|done].
      + assert (c ∈ dom (mproj ΨC)) as DC by (rewrite dmr; by eapply elem_of_dom_2).
        destruct (cls_C _ _ _ _ _ _ Hcr c DC) as (_ & _ & _ & _ & _ & _ & _ & Nd2' & _).
        apply lookup_union_Some_raw in H2 as [H2|[_ HD]]; [exfalso; apply Nd2'; rewrite dmr; by eapply elem_of_dom_2|].
        by apply (Hcut c).
    - assert (c ∈ dom Ψin) as Dc by (by eapply elem_of_dom_2).
      assert (edual c ∈ dom Ψ2) as D2.
      { destruct (decide (edual c ∈ dom Ψ2)) as [|N2]; [done|]. exfalso. apply Nc1. rewrite dmr.
        apply elem_of_dom. exists en. unfold mrecv_env. apply lookup_union_Some_raw. right. split.
        - apply map_lookup_filter_None. left. destruct (CΨ c Dc) as (N1' & N2' & _).
          apply lookup_union_None. split; by apply not_elem_of_dom.
        - apply map_lookup_filter_Some. split; [done|]. simpl. split; [|done].
          rewrite dom_union_L, not_elem_of_union. split; [|done]. intros D1. apply Nd1. rewrite dom_union_L. set_solver. }
      apply lookup_union_Some_raw in H2 as [H2|[N2 _]]; [|exfalso; apply not_elem_of_dom in N2; done].
      apply (Hr c en en' H1'). apply lookup_union_Some_l. apply lookup_union_Some_raw. right. split; [|done].
      apply not_elem_of_dom. intros D1. apply Nd1. rewrite dom_union_L. set_solver.
  Qed.

  Lemma rm_iface : mfin Σ' E1m ∪ mfin Σ' E2m = Σ'm.
  Proof.
    pose proof (mconn_dom_disj _ _ _ _ _ _ _ rm_conn) as D. rewrite !mfin_fout in D.
    apply (submap_dom_eq _ _ (E1m ∪ E2m)).
    - apply map_union_least.
      + etrans; [apply map_filter_subseteq|apply map_union_subseteq_l].
      + etrans; [apply map_filter_subseteq|by apply map_union_subseteq_r].
    - apply map_subseteq_spec. intros e en He. destruct (mrecv_env_lookup _ _ _ _ He) as [[He' Nd]|[He' [Nd1 Nd2]]].
      + apply lookup_union_Some_raw in He' as [H1|[N1 H2]].
        * apply lookup_union_Some_l. unfold mrecv_env. apply lookup_union_Some_l. apply map_lookup_filter_Some.
          split; [by apply lookup_union_Some_l|done].
        * apply lookup_union_Some_r; [done|]. by apply lookup_union_Some_l.
      + assert (e ∈ dom Ψin) as De by (by eapply elem_of_dom_2). destruct (CΨ e De) as (_ & _ & _ & _ & NdC & _).
        apply lookup_union_Some_l. unfold mrecv_env. apply lookup_union_Some_raw. right. split.
        * apply map_lookup_filter_None. left. destruct (CΨ e De) as (N1' & _ & NC' & _).
          apply lookup_union_None. split; by apply not_elem_of_dom.
        * apply map_lookup_filter_Some. split; [done|]. simpl. split; [|done].
          rewrite dom_union_L, not_elem_of_union. split; [|done]. intros D1. apply Nd1. rewrite dom_union_L. set_solver.
    - rewrite <-(dom_mproj (mfin Σ' E1m ∪ mfin Σ' E2m)), <-(dom_mproj Σ'm), mproj_union, !mproj_mfin.
      pose proof (rcv_iface _ _ _ _ _ _ Hcr (mproj Ψin) HΘ Hok) as Hi. rewrite <-!mproj_union, <-!mproj_mrecv_env in Hi. by rewrite Hi.
  Qed.
End recvm.

Section extmsg.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ψ1 ΨC Ψ2 ΨD : menv) (q1 q2 : proc) (CC : cctx κ cm n W1 T X1 X2 Ψ1 ΨC Ψ2 ΨD q1 q2).
  Local Abbreviation Σ1 := (mproj Ψ1).
  Local Abbreviation ΣC := (mproj ΨC).
  Local Abbreviation Σ2 := (mproj Ψ2).
  Local Abbreviation ΣD := (mproj ΨD).
  Let HT := cc_HT CC. Let Hc := cc_Hc CC. Let Hm := cc_Hm CC.
  Let H1 := cc_H1 CC. Let H2 := cc_H2 CC. Let L := cc_L CC.
  Let HP1 := cc_HP1 CC. Let HP2 := cc_HP2 CC.
  Let G1 := cc_G1 CC. Let G2 := cc_G2 CC.
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation pc := (pconn q1 q2 K).

  Local Lemma Hq1e M1 : soup M1 = q1.2 → erase (q1.1, M1) = q1.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q1. Qed.
  Local Lemma Hq2e M2 : soup M2 = q2.2 → erase (q2.1, M2) = q2.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q2. Qed.
  Local Lemma side (M1 M2 : gmap nat expr) i e : (M1 ∪ M2) !! i = Some e → M1 !! i = Some e ∨ M2 !! i = Some e.
  Proof. intros [H|[_ H]]%lookup_union_Some_raw; auto. Qed.

  Local Lemma Hw : cnt cm (λ _, mwf (Ψ1 ∪ ΨC)) ∧ cnt cm (λ _, mwf (Ψ2 ∪ ΨD)).
  Proof. exact (mconn_mwf _ _ _ _ _ _ _ Hm). Qed.

  Local Lemma iface1 o en : (Ψ1 ∪ ΨC) !! o = Some en → ech o ∉ K → Ψ1 !! o = Some en ∧ o ∈ dom Σ1.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]].
    - split; [done|]. rewrite dom_mproj. by eapply elem_of_dom_2.
    - exfalso. apply Hn. apply elem_of_chans_of. rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.
  Local Lemma iface2 o en : (Ψ2 ∪ ΨD) !! o = Some en → ech o ∉ K → Ψ2 !! o = Some en ∧ o ∈ dom Σ2.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]].
    - split; [done|]. rewrite dom_mproj. by eapply elem_of_dom_2.
    - exfalso. apply Hn. rewrite <-(cut_dual_chans ΣC ΣD) by (by destruct Hc). apply elem_of_chans_of.
      rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma soup1 M1 M2 i e e' : M1 ##ₘ M2 → M1 !! i = Some e →
    soup (<[i := e']> (M1 ∪ M2)) = soup (<[i := e']> M1) ⊎ soup M2.
  Proof.
    intros Hd Hi. assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_l, soup_union; [done|]. apply map_disjoint_insert_l. by split.
  Qed.
  Local Lemma soup2 M1 M2 i e e' : M1 ##ₘ M2 → M2 !! i = Some e →
    soup (<[i := e']> (M1 ∪ M2)) = soup M1 ⊎ soup (<[i := e']> M2).
  Proof.
    intros Hd Hi. assert (M1 !! i = None) as Hi1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_r by done. rewrite soup_union; [done|]. apply map_disjoint_insert_r. by split.
  Qed.

  (** The external step of the composite as a step of a component. *)
  Local Lemma ext_split q i σ q' : erase q = pc → istep q (EvOffer i σ) q' →
    ∃ M1 M2 e e', M1 ##ₘ M2 ∧ soup M1 = q1.2 ∧ soup M2 = q2.2 ∧ tstep e (LSess σ) e' ∧
      subjs σ ## q1.1 ∪ q2.1 ∪ K ∧
      ((M1 !! i = Some e ∧ istep (q1.1, M1) (EvOffer i σ) (q1.1 ∖ sentc σ, <[i := e']> M1) ∧
         erase q' = ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, soup (<[i := e']> M1) ⊎ q2.2)) ∨
       (M2 !! i = Some e ∧ istep (q2.1, M2) (EvOffer i σ) (q2.1 ∖ sentc σ, <[i := e']> M2) ∧
         erase q' = ((q1.1 ∪ q2.1 ∪ K) ∖ sentc σ, q1.2 ⊎ soup (<[i := e']> M2)))).
  Proof.
    intros Hq Hst. destruct (pconn_lift _ _ _ _ Hq) as (M1 & M2 & -> & Hd & HM1 & HM2).
    inversion Hst; subst. exists M1, M2, e, e'. split_and!; try done.
    match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ _ _ H) as [Hi|Hi] end; [left|right]; split_and!; try done.
    - eapply p_act_session; [exact Hi|done|cc_set_solver].
    - unfold erase. simpl. by rewrite soup1 with (e := e), HM2.
    - eapply p_act_session; [exact Hi|done|cc_set_solver].
    - unfold erase. simpl. by rewrite soup2 with (e := e), HM1.
  Qed.

  Local Lemma HΣ12 : Ψ1 ∪ Ψ2 = Ψ2 ∪ Ψ1.
  Proof. apply map_union_comm, mdisj, chans_disj_map. by destruct Hc. Qed.

  Local Lemma HKD : chans_of ΣD = K.
  Proof. apply cut_dual_chans. by destruct Hc. Qed.

  Local Lemma HP1id j : ole j n → Pm κ cm j W1 (Ψ1 ∪ ΨC) T q1.
  Proof.
    intros Hj. pose proof (HP1 id ∅ (fuse_ok_id _ _) (mfz_id _ _ (proj1 Hw))) as P.
    rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in P. eapply Pm_down; [|exact P]. exact Hj.
  Qed.
  Local Lemma HP2id j : ole j n → Pm κ cm j W1 (Ψ2 ∪ ΨD) TUnit q2.
  Proof.
    intros Hj. pose proof (HP2 id ∅ (fuse_ok_id _ _) (mfz_id _ _ (proj2 Hw))) as P.
    rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in P. eapply Pm_down; [|exact P]. exact Hj.
  Qed.

  (** A step of p1 after which the cut is re-split. *)
  Lemma ext_comp1' c E1 Ψ1' ΨC' Ψ2' ΨD' p1' :
    mat_cost_P n c (Pm κ cm) X1 W1 E1 T p1' → E1 = Ψ1' ∪ ΨC' → Ψ2 ∪ ΨD = Ψ2' ∪ ΨD' →
    mconn cm Ψ1' ΨC' p1'.1 Ψ2' ΨD' q2.1 →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (Ψ1' ∪ Ψ2') T (pconn p1' q2 (chans_of (mproj ΨC'))).
  Proof.
    intros [A0 A1] -> E2 Hc'. pose proof (mconn_mwf _ _ _ _ _ _ _ Hc') as [Hw1 _]. split.
    - intros Hz. pose proof (G1 p1' _ id Ψ1' ΨC' Ψ2' ΨD' q2 (A0 Hz) (fuse_ok_id _ _) (mfz_id _ _ Hw1)) as HG.
      rewrite msdrop_empty, mren_id_map, pfuse_empty, pmap_id in HG. apply HG; [done| |done].
      rewrite <-E2. by apply HP2id, ole_refl.
    - intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1' ΨC' Ψ2' ΨD'); [by apply A1| |done].
      rewrite <-E2. apply HP2id. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
  Qed.

  (** A step of p2 after which the cut is re-split. *)
  Lemma ext_comp2' c E2 Ψ1' ΨC' Ψ2' ΨD' p2' :
    mat_cost_P n c (Pm κ cm) X2 W1 E2 TUnit p2' → E2 = Ψ2' ∪ ΨD' → Ψ1 ∪ ΨC = Ψ1' ∪ ΨC' →
    mconn cm Ψ1' ΨC' q1.1 Ψ2' ΨD' p2'.1 →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W1 (Ψ1' ∪ Ψ2') T (pconn q1 p2' (chans_of (mproj ΨC'))).
  Proof.
    intros [A0 A1] -> E1 Hc'. pose proof (mconn_mwf _ _ _ _ _ _ _ Hc') as [Hw1 Hw2]. split.
    - intros Hz. pose proof (G2 p2' _ id Ψ1' ΨC' Ψ2' ΨD' id ∅ (A0 Hz) (fuse_ok_id _ _) (mfz_id _ _ Hw2)) as HG.
      rewrite !msdrop_empty, !mren_id_map, !pfuse_empty, !pmap_id in HG.
      apply HG; [done|apply fuse_ok_id|apply mfz_id, (proj1 Hw)|exact E1|done].
    - intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1' ΨC' Ψ2' ΨD'); [|by apply A1|done].
      rewrite <-E1. apply HP1id. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
  Qed.

  (** Q-Send of the composite. *)
  Lemma ext_send q i o w q' : erase q = pc → istep q (EvOffer i (SSend o w)) q' →
    mq_send κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T pc o w (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      simpl in Hsub; assert (ech o ∉ K) as HnK by (clear -Hsub; cc_set_solver); rewrite Eq.
    - destruct H1 as (_ & _ & (_ & S1 & _)).
      destruct (S1 _ _ _ _ _ (Hq1e M1 HM1) Hs) as (S0 & x & fm & m & U & Sc & Ψv1 & Ψr1 & Θe1 & Σe1 & Ψout & Ψe1 & Lo & Uo & Dvr & Edel & HΘ1 & Hss & HΨo & HΨe & Hcnt & AV & AP).
      assert (fends w = dom (mproj Ψv1) ∪ dom Θe1) as HM
        by (rewrite <-dom_union_L, <-HΨo, dom_mproj; symmetry; exact (mat_cost_V_exact κ cm _ _ _ _ _ _ (cc_Hn CC) AV)).
      destruct (iface1 _ _ Lo HnK) as [Lo' Do].
      assert (∀ o', o' ∈ dom Θe1 → ech o' ∈ q1.1) as HΘe by (intros o' Ho'; by apply HΘ1).
      assert (delete o (Σ1 ∪ ΣC) = mproj Ψv1 ∪ mproj Ψr1) as Edel' by (by rewrite <-!mproj_union, <-Edel, mproj_delete).
      pose proof Hss as HssM. rewrite mproj_union in Hss.
      pose proof (proj1 (mdisj _ _) Dvr) as Dvr'.
      destruct (snd_moved Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺) (fends w) HΘ1 HM) as [HΘ HM'].
      pose proof (snd_chans Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)) as Hch.
      set (vo := ((Sc, x⁺), (fm.2, fm.2)) : mentry).
      pose proof (sm_conn cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)) as Hc'.
      pose proof (sm_iface cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)) as Hif.
      exists S0, x, fm, m, U, Sc, (mfin (Σ1 ∪ Σ2) Ψv1), (mfin (Σ1 ∪ Σ2) Ψr1 ∪ Ψ2), (fout (Σ1 ∪ Σ2) (mproj Ψv1) ∪ Θe1),
        (Σe1 ∪ filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣD), Ψout,
        (Ψe1 ∪ filter (λ kv : cend * mentry, edual kv.1 ∈ dom Ψv1) ΨD).
      split_and!.
      + by apply lookup_union_Some_l.
      + done.
      + exact (sm_vr cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + exact (sm_del cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + exact HΘ.
      + rewrite mproj_union. exact (snd_split Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)).
      + rewrite mproj_mfin, HΨo. symmetry.
        exact (snd_payload Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)).
      + rewrite mproj_union, HΨe. f_equal. apply mproj_filter. intros e0 en0. simpl. by rewrite dom_mproj.
      + exact (sm_cnt cm Ψ1 ΨC Ψ2 ΨD q1.1 q2.1 Hm o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + exact AV.
      + simpl in AP |- *. unfold fchans in AP |- *. rewrite HM in AP. fold vo. rewrite <-Hif.
        set (E1m := <[o := vo]> (Ψr1 ∪ Ψe1)) in *.
        match type of Hif with _ = ?S => set (Σ'm := S) in * end.
        pose proof (ext_comp1' _ _ _ _ _ _ _ AP (eq_sym (mfin_fout (mproj Σ'm) E1m)) (eq_sym (mfin_fout (mproj Σ'm) (Ψ2 ∪ ΨD)))) as R.
        unfold erase in R at 2. simpl in R. specialize (R Hc').
        refine (eq_rect _ (λ p, mat_cost_P n (c_give κ) (Pm κ cm) (Pm κ cm n) W1 _ T p) R _ _).
        unfold pconn, erase. simpl. unfold fchans. rewrite HM.
        assert (mproj Σ'm = <[o := (Sc, x⁺)]> ((fin (Σ1 ∪ Σ2) (mproj Ψr1) ∪ Σ2) ∪
          (Σe1 ∪ filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣD))) as EΣ.
        { unfold Σ'm. rewrite mproj_insert, !mproj_union, mproj_mfin, HΨe. do 3 f_equal.
          apply mproj_filter. intros e0 en0. simpl. by rewrite dom_mproj. }
        rewrite mproj_mfout, EΣ. unfold E1m. rewrite mproj_insert, mproj_union, HΨe. simpl.
        f_equal. by rewrite Hch.
    - rewrite HΣ12. pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs. pose proof (mconn_sym _ _ _ _ _ _ _ Hm) as Hms.
      destruct H2 as (_ & _ & (_ & S2 & _)).
      destruct (S2 _ _ _ _ _ (Hq2e M2 HM2) Hs) as (S0 & x & fm & m & U & Sc & Ψv1 & Ψr1 & Θe1 & Σe1 & Ψout & Ψe1 & Lo & Uo & Dvr & Edel & HΘ1 & Hss & HΨo & HΨe & Hcnt & AV & AP).
      assert (fends w = dom (mproj Ψv1) ∪ dom Θe1) as HM
        by (rewrite <-dom_union_L, <-HΨo, dom_mproj; symmetry; exact (mat_cost_V_exact κ cm _ _ _ _ _ _ (cc_Hn CC) AV)).
      destruct (iface2 _ _ Lo HnK) as [Lo' Do].
      assert (∀ o', o' ∈ dom Θe1 → ech o' ∈ q2.1) as HΘe by (intros o' Ho'; by apply HΘ1).
      assert (delete o (Σ2 ∪ ΣD) = mproj Ψv1 ∪ mproj Ψr1) as Edel' by (by rewrite <-!mproj_union, <-Edel, mproj_delete).
      pose proof Hss as HssM. rewrite mproj_union in Hss.
      pose proof (proj1 (mdisj _ _) Dvr) as Dvr'.
      destruct (snd_moved Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺) (fends w) HΘ1 HM) as [HΘ HM'].
      pose proof (snd_chans Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)) as Hch.
      set (vo := ((Sc, x⁺), (fm.2, fm.2)) : mentry).
      pose proof (sm_conn cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)) as Hc'.
      pose proof (sm_iface cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)) as Hif.
      exists S0, x, fm, m, U, Sc, (mfin (Σ2 ∪ Σ1) Ψv1), (mfin (Σ2 ∪ Σ1) Ψr1 ∪ Ψ1), (fout (Σ2 ∪ Σ1) (mproj Ψv1) ∪ Θe1),
        (Σe1 ∪ filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣC), Ψout,
        (Ψe1 ∪ filter (λ kv : cend * mentry, edual kv.1 ∈ dom Ψv1) ΨC).
      split_and!.
      + by apply lookup_union_Some_l.
      + done.
      + exact (sm_vr cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + exact (sm_del cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + intros o'. rewrite (HΘ o'). simpl. rewrite HKD. clear. cc_set_solver.
      + rewrite mproj_union. exact (snd_split Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)).
      + rewrite mproj_mfin, HΨo. symmetry.
        exact (snd_payload Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o Do (mproj Ψv1) (mproj Ψr1) Θe1 Σe1 Dvr' Edel' HΘe Hss (Sc, x⁺)).
      + rewrite mproj_union, HΨe. f_equal. apply mproj_filter. intros e0 en0. simpl. by rewrite dom_mproj.
      + exact (sm_cnt cm Ψ2 ΨD Ψ1 ΨC q2.1 q1.1 Hms o Do Ψv1 Ψr1 Dvr Edel Θe1 Σe1 HΘe HssM Ψout Ψe1 HΨo HΨe Hcnt vo (fle_refl _)).
      + exact AV.
      + simpl in AP |- *. unfold fchans in AP |- *. rewrite HM in AP. fold vo. rewrite <-Hif.
        set (E2m := <[o := vo]> (Ψr1 ∪ Ψe1)) in *.
        match type of Hif with _ = ?S => set (Σ'm := S) in * end.
        pose proof (mconn_sym _ _ _ _ _ _ _ Hc') as Hc''.
        pose proof Hc' as [Hc3 _]. destruct Hc3 as [_ _ Hcut3 _ _ _ H123 _ _ _ _ _].
        pose proof (cut_dual_chans _ _ Hcut3) as Hch'.
        pose proof (ext_comp2' _ _ _ _ _ _ _ AP (eq_sym (mfin_fout (mproj Σ'm) E2m)) (eq_sym (mfin_fout (mproj Σ'm) (Ψ1 ∪ ΨC)))) as R.
        unfold erase in R at 2. simpl in R. specialize (R Hc'').
        rewrite map_union_comm by (apply mdisj; rewrite !mproj_mfin; apply chans_disj_map; rewrite <-!mproj_mfin; clear -H123; cc_set_solver).
        refine (eq_rect _ (λ p, mat_cost_P n (c_give κ) (Pm κ cm) (Pm κ cm n) W1 _ T p) R _ _).
        unfold pconn, erase. simpl. unfold fchans. rewrite HM.
        assert (mproj Σ'm = <[o := (Sc, x⁺)]> ((fin (Σ2 ∪ Σ1) (mproj Ψr1) ∪ Σ1) ∪
          (Σe1 ∪ filter (λ kv : cend * (sty * point), edual kv.1 ∈ dom (mproj Ψv1)) ΣC))) as EΣ.
        { unfold Σ'm. rewrite mproj_insert, !mproj_union, mproj_mfin, HΨe. do 3 f_equal.
          apply mproj_filter. intros e0 en0. simpl. by rewrite dom_mproj. }
        first [rewrite Hch'|rewrite <-Hch'|(rewrite mproj_mfout; rewrite <-Hch')]. rewrite ?mproj_mfout.
        rewrite EΣ. unfold E2m. rewrite mproj_insert, mproj_union, HΨe. simpl. f_equal.
        rewrite <-HKD. assert (q1.1 ∪ q2.1 ∪ chans_of ΣD = q2.1 ∪ q1.1 ∪ chans_of ΣD) as -> by (clear; set_solver).
        rewrite Hch. clear. set_solver.
  Qed.

  (** Q-Recv of the composite. *)
  Lemma ext_recv q i o w q' : erase q = pc → istep q (EvOffer i (SRecv o w)) q' →
    mq_recv κ cm n (Vm κ cm) (Pm κ cm) W1 (Ψ1 ∪ Ψ2) T pc o w (erase q').
  Proof.
    intros Hq Hst. destruct (ext_split _ _ _ _ Hq Hst) as (M1 & M2 & e & e' & Hd & HM1 & HM2 & He & Hsub & [(Hi & Hs & Eq)|(Hi & Hs & Eq)]);
      simpl in Hsub; assert (ech o ∉ K) as HnK by (clear -Hsub; cc_set_solver); rewrite Eq.
    - destruct H1 as (_ & _ & (_ & _ & R1 & _)).
      destruct (R1 _ _ _ _ _ (Hq1e M1 HM1) Hs) as (S0 & x & fm & m & U & Sc & Lo & Uo & AR).
      destruct (iface1 _ _ Lo HnK) as [Lo' Do].
      exists S0, x, fm, m, U, Sc. split_and!; [by apply lookup_union_Some_l|done|]. intros j Ψin Hj Hdj Hok Hcnt HV.
      set (v := ((Sc, x⁺), (fm.2, fm.2)) : mentry).
      pose proof (c_take_pos κ) as Ht.
      assert (mconn cm (<[o := v]> Ψ1) ΨC q1.1 Ψ2 ΨD q2.1) as Hm1.
      { destruct Hm as [Hc0 Hm0]. split; [rewrite mproj_insert; by apply conn_retype1|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D' & E).
        split_and!; [done|apply mwf_insert; [done|apply fle_refl]|done..]. }
      rewrite insert_union_l in Hok, Hcnt |- *. rewrite insert_union_l in AR.
      rewrite mproj_union in Hok.
      assert (set_map ech (dom (mproj Ψin)) ## q1.1 ∪ q2.1 ∪ chans_of ΣC) as HΘ by (by rewrite dom_mproj).
      pose proof (rcv_ok1 _ ΣC Σ2 ΣD q1.1 q2.1 (proj1 Hm1) (mproj Ψin) HΘ Hok) as Hok1.
      pose proof (rm_ok1 cm (<[o := v]> Ψ1) ΨC Ψ2 ΨD q1.1 q2.1 Hm1 Ψin HΘ Hok Hcnt) as Hcnt1.
      pose proof (AR j Ψin Hj ltac:(clear -HΘ; rewrite dom_mproj in HΘ; cc_set_solver) ltac:(by rewrite mproj_union) Hcnt1 HV) as P1.
      pose proof (rm_conn cm (<[o := v]> Ψ1) ΨC Ψ2 ΨD q1.1 q2.1 Hm1 Ψin HΘ Hok Hcnt) as Hc'.
      pose proof (rm_iface cm (<[o := v]> Ψ1) ΨC Ψ2 ΨD q1.1 q2.1 Hm1 Ψin HΘ Hok Hcnt) as Hif.
      pose proof (rcv_chans _ ΣC Σ2 ΣD q1.1 q2.1 (proj1 Hm1) (mproj Ψin) HΘ Hok) as Hch.
      match type of Hif with _ = ?S => set (Σ'm := S) in * end.
      fold v in P1. rewrite mproj_union in P1.
      set (E1m := mrecv_env (<[o := v]> Ψ1 ∪ ΨC) Ψin) in *.
      unfold erase in P1. simpl in P1. rewrite difference_empty_L in P1.
      rewrite <-(mfin_fout (mproj Σ'm) E1m) in P1.
      pose proof (HP2id j (olt_ole _ _ (c_take_lt κ n j Hj))) as P2. rewrite <-(mfin_fout (mproj Σ'm) (Ψ2 ∪ ΨD)) in P2.
      pose proof (L j (c_take_lt κ n j Hj) _ _ _ _ _ _ P1 P2 Hc') as HL. rewrite Hif in HL.
      refine (eq_rect _ (λ p, Pm κ cm j W1 Σ'm T p) HL _ _).
      unfold pconn, erase. simpl. rewrite !difference_empty_L. f_equal.
      rewrite mproj_mfout. unfold Σ'm, E1m. rewrite !mproj_mrecv_env, !mproj_union, mproj_insert.
      rewrite mproj_insert in Hch. rewrite <-Hch. rewrite ?mproj_union, ?mproj_insert. done.
    - rewrite HΣ12. pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs. pose proof (mconn_sym _ _ _ _ _ _ _ Hm) as Hms.
      destruct H2 as (_ & _ & (_ & _ & R2 & _)).
      destruct (R2 _ _ _ _ _ (Hq2e M2 HM2) Hs) as (S0 & x & fm & m & U & Sc & Lo & Uo & AR).
      destruct (iface2 _ _ Lo HnK) as [Lo' Do].
      exists S0, x, fm, m, U, Sc. split_and!; [by apply lookup_union_Some_l|done|]. intros j Ψin Hj Hdj Hok Hcnt HV.
      set (v := ((Sc, x⁺), (fm.2, fm.2)) : mentry).
      pose proof (c_take_pos κ) as Ht.
      assert (mconn cm (<[o := v]> Ψ2) ΨD q2.1 Ψ1 ΨC q1.1) as Hm1.
      { destruct Hms as [Hc0 Hm0]. split; [rewrite mproj_insert; by apply conn_retype1|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm0) as (A & B & C & D' & E).
        split_and!; [done|apply mwf_insert; [done|apply fle_refl]|done..]. }
      rewrite insert_union_l in Hok, Hcnt |- *. rewrite insert_union_l in AR.
      rewrite mproj_union in Hok.
      assert (set_map ech (dom (mproj Ψin)) ## q2.1 ∪ q1.1 ∪ chans_of ΣD) as HΘ.
      { rewrite HKD, dom_mproj. simpl in Hdj. clear -Hdj. cc_set_solver. }
      pose proof (rcv_ok1 _ ΣD Σ1 ΣC q2.1 q1.1 (proj1 Hm1) (mproj Ψin) HΘ Hok) as Hok1.
      pose proof (rm_ok1 cm (<[o := v]> Ψ2) ΨD Ψ1 ΨC q2.1 q1.1 Hm1 Ψin HΘ Hok Hcnt) as Hcnt1.
      pose proof (AR j Ψin Hj ltac:(clear -HΘ; rewrite dom_mproj in HΘ; cc_set_solver) ltac:(by rewrite mproj_union) Hcnt1 HV) as P2.
      pose proof (rm_conn cm (<[o := v]> Ψ2) ΨD Ψ1 ΨC q2.1 q1.1 Hm1 Ψin HΘ Hok Hcnt) as Hc'.
      pose proof (rm_iface cm (<[o := v]> Ψ2) ΨD Ψ1 ΨC q2.1 q1.1 Hm1 Ψin HΘ Hok Hcnt) as Hif.
      pose proof (rcv_chans _ ΣD Σ1 ΣC q2.1 q1.1 (proj1 Hm1) (mproj Ψin) HΘ Hok) as Hch.
      match type of Hif with _ = ?S => set (Σ'm := S) in * end.
      fold v in P2. rewrite mproj_union in P2.
      set (E2m := mrecv_env (<[o := v]> Ψ2 ∪ ΨD) Ψin) in *.
      pose proof (mconn_sym _ _ _ _ _ _ _ Hc') as Hc''.
      pose proof Hc' as [Hc3 _]. destruct Hc3 as [_ _ Hcut3 _ _ _ H123 _ _ _ _ _].
      pose proof (cut_dual_chans _ _ Hcut3) as Hch'.
      unfold erase in P2. simpl in P2. rewrite difference_empty_L in P2.
      rewrite <-(mfin_fout (mproj Σ'm) E2m) in P2.
      pose proof (HP1id j (olt_ole _ _ (c_take_lt κ n j Hj))) as P1. rewrite <-(mfin_fout (mproj Σ'm) (Ψ1 ∪ ΨC)) in P1.
      pose proof (L j (c_take_lt κ n j Hj) _ _ _ _ _ _ P1 P2 Hc'') as HL.
      rewrite map_union_comm in HL by (apply mdisj; rewrite !mproj_mfin; apply chans_disj_map; rewrite <-!mproj_mfin; clear -H123; cc_set_solver).
      rewrite Hif in HL.
      refine (eq_rect _ (λ p, Pm κ cm j W1 Σ'm T p) HL _ _).
      unfold pconn, erase. simpl. rewrite !difference_empty_L. f_equal.
      rewrite !mproj_mfout in Hch' |- *. rewrite Hch'. unfold Σ'm, E2m. rewrite !mproj_mrecv_env, !mproj_union, mproj_insert.
      rewrite mproj_insert in Hch.
      rewrite <-HKD. assert (q1.1 ∪ q2.1 ∪ chans_of ΣD = q2.1 ∪ q1.1 ∪ chans_of ΣD) as -> by (clear; cc_set_solver).
      rewrite ?mproj_mfout, ?mproj_mrecv_env, ?mproj_union, ?mproj_insert.
      rewrite Hch. clear. cc_set_solver.
  Qed.

  (** The clauses of P for the composite. *)
  Lemma pc_clauses : MPclauses κ cm n (Vm κ cm) (Pm κ cm) (Vm κ cm n) (Pm κ cm n) W1 (Ψ1 ∪ Ψ2) T pc.
  Proof.
    pose proof (MPclauses_shape _ _ _ _ _ _ _ _ _ _ H1) as S1. pose proof (MPclauses_shape _ _ _ _ _ _ _ _ _ _ H2) as S2.
    rewrite mproj_union in S1, S2.
    split_and!.
    - intros Hi. destruct (pc_stop (VNm κ cm n) (VNm κ cm n) (VNm_ok κ cm n) (VNm_ok κ cm n) W1 T TUnit Σ1 ΣC Σ2 ΣD q1 q2 Hc S1 S2 HT tfree_unit eq_refl Hi)
        as (v & E & Ep & (Ψv & EΨ & Hv) & HE).
      exists v, E. split_and!; [done| |done].
      pose proof (Vm_tfree_nil _ _ _ _ _ _ _ HT Hv) as ->. rewrite mproj_empty in EΨ.
      assert (Ψ1 ∪ Ψ2 = ∅) as -> by (apply mproj_empty_iff; by rewrite mproj_union, <-EΨ). done.
    - intros _. rewrite mproj_union. exact (pc_ready (VNm κ cm n) (VNm κ cm n) (VNm_ok κ cm n) (VNm_ok κ cm n) W1 T TUnit Σ1 ΣC Σ2 ΣD q1 q2 Hc S1 S2 HT tfree_unit eq_refl).
    - split_and!.
      + intros q ev q' Hq Hst Hτ Hfr. eapply tau_all; eassumption.
      + intros q i o w q' Hq Hst. by eapply ext_send.
      + intros q i o w q' Hq Hst. by eapply ext_recv.
      + intros q i o q' Hq Hst. eapply ext_close; eassumption.
      + intros q i o b q' Hq Hst. eapply ext_select; eassumption.
      + intros q i o b q' Hq Hst. eapply ext_branch; eassumption.
      + intros q i os q' Hq Hst. eapply ext_link; eassumption.
  Qed.
End extmsg.
