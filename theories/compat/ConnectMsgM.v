(** * P-Connect, the views of a message across the cut (P_LF stage 2)

    The counter half of compat/ConnectMsg.v. A component sends on a cut
    end o, the other receives on o‾. At mode [Some N] the arriving ends
    make pairs with the receiver's dual ends ([msgm_recv_ok]), the new
    cut keeps the bound N and the duality of protocols up to ⊑, every view
    keeps its counter below its tickets ([msgm_cut]), and the composite's
    interface holds views of the components' entries ([msgm_iface]): a
    moved interface end sits below its view (Q-Send). *)

From GV Require Export compat.ConnectSteps compat.ConnectMsg.

Section msg_m.
  #[local] Set Default Proof Using "All".
  Context (cm : option fuel) (Ψ1 ΨC Ψ2 ΨD : menv) (C1 C2 : gset chan).
  Context (Hm : mconn cm Ψ1 ΨC C1 Ψ2 ΨD C2).
  Context (o : cend) (en_o en_d : mentry) (Lo : ΨC !! o = Some en_o) (Ld : ΨD !! edual o = Some en_d).
  Context (Ψv Ψr : menv) (Dvr : Ψv ##ₘ Ψr) (Edel : delete o (Ψ1 ∪ ΨC) = Ψv ∪ Ψr).
  Context (Θe Σe : senv) (HΘe : ∀ o', o' ∈ dom Θe → ech o' ∈ C1) (Hss : send_split (mproj (Ψ1 ∪ ΨC)) Σe Θe).
  Context (Ψout Ψe : menv) (Hout : mproj Ψout = mproj Ψv ∪ Θe) (Hpe : mproj Ψe = Σe).
  Context (Hcnt : cnt cm (λ N, mhop Ψv Ψout ∧ mext N Θe Ψout Ψe ∧ mwf Ψout ∧ mwf Ψe)).
  Context (S S' : sty) (y : point) (Hdu : cnt cm (λ _, ssub (dual S) S')).

  Local Abbreviation E1m := (<[o := ((S, y), (en_o.2.2, en_o.2.2))]> (Ψr ∪ Ψe)).
  Local Abbreviation E2m' := (<[edual o := ((S', y‾), (en_d.2.2, en_d.2.2))]> (Ψ2 ∪ ΨD)).
  Local Abbreviation E2m := (mrecv_env E2m' Ψout).
  Local Abbreviation Σ := (mproj Ψ1 ∪ mproj Ψ2).

  Local Lemma Hc : conn (mproj Ψ1) (mproj ΨC) C1 (mproj Ψ2) (mproj ΨD) C2.
  Proof. by destruct Hm. Qed.

  Local Lemma dm (X : menv) e : e ∈ dom (mproj X) ↔ e ∈ dom X.
  Proof. by rewrite dom_mproj. Qed.

  Local Lemma HoC : o ∈ dom (mproj ΨC).
  Proof. rewrite dom_mproj. by eapply elem_of_dom_2. Qed.

  Local Lemma Lvr e en : (Ψv ∪ Ψr) !! e = Some en ↔ (Ψ1 ∪ ΨC) !! e = Some en ∧ e ≠ o.
  Proof. rewrite <-Edel, lookup_delete_Some. naive_solver. Qed.

  Local Lemma Lv e en : Ψv !! e = Some en → (Ψ1 ∪ ΨC) !! e = Some en ∧ e ≠ o.
  Proof. intros H. apply Lvr. by apply lookup_union_Some_l. Qed.

  Local Lemma Lr e en : Ψr !! e = Some en → (Ψ1 ∪ ΨC) !! e = Some en ∧ e ≠ o.
  Proof. intros H. apply Lvr. by apply lookup_union_Some_r. Qed.

  Local Lemma side1 e en : (Ψ1 ∪ ΨC) !! e = Some en → (Ψ1 !! e = Some en ∧ e ∈ dom (mproj Ψ1)) ∨ (ΨC !! e = Some en ∧ e ∈ dom (mproj ΨC)).
  Proof.
    intros H. apply lookup_union_Some_raw in H as [H|[_ H]]; [left|right]; split; try done;
      rewrite dom_mproj; by eapply elem_of_dom_2.
  Qed.

  Local Lemma dout e : e ∈ dom Ψout ↔ e ∈ dom Ψv ∨ e ∈ dom Θe.
  Proof. by rewrite <-dom_mproj, Hout, dom_union_L, elem_of_union, dom_mproj. Qed.

  Local Lemma De e : e ∈ dom Σe → ech e ∈ C1 ∧ edual e ∈ dom Θe ∧ e ∉ dom Θe.
  Proof.
    intros H. destruct Hss as (_ & Hs2 & _). apply Hs2 in H as [A B]. split; [|done].
    rewrite <-ech_edual. by apply HΘe.
  Qed.

  Local Lemma not_c1 e : ech e ∈ C1 → e ∉ dom Ψ1 ∧ e ∉ dom ΨC ∧ e ∉ dom Ψ2 ∧ e ∉ dom ΨD.
  Proof. intros H. destruct (cls_c1 _ _ _ _ _ _ Hc e H) as (A1 & A2 & A3 & A4 & _). rewrite !dom_mproj in *. tauto. Qed.

  Local Lemma not_c1d e : ech e ∈ C1 → edual e ∉ dom Ψ1 ∧ edual e ∉ dom ΨC ∧ edual e ∉ dom Ψ2 ∧ edual e ∉ dom ΨD.
  Proof. intros H. apply not_c1. by rewrite ech_edual. Qed.

  (** The arriving ends pair with the receiver's dual ends. *)
  Lemma msgm_recv_ok : cnt cm (λ N, mrecv_ok N E2m' Ψout).
  Proof.
    apply cnt_intro. intros N Ecm. pose proof (cnt_elim _ _ _ Ecm Hcnt) as (Hhop & Hext & Hwo & Hwe).
    pose proof (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & W1 & WC & W2 & WD).
    intros c en en' Hc_ He2. assert (c ∈ dom Ψout) as Dc by (by eapply elem_of_dom_2).
    apply lookup_union_Some_raw in He2 as [He2|[NE He2]].
    2:{ (* both ends of a channel arrive *)
      assert (edual c ∈ dom Ψout) as Dd by (by eapply elem_of_dom_2).
      apply dout in Dc as [Dc|Dc].
      - exfalso. apply elem_of_dom in Dc as [e1 E1]. destruct (Lv _ _ E1) as [F1 _].
        apply dout in Dd as [Dd|Dd].
        + apply elem_of_dom in Dd as [e2 E2]. destruct (Lv _ _ E2) as [F2 _].
          apply (pfree_1C _ _ _ _ _ _ Hc c); rewrite <-mproj_union, dom_mproj; by eapply elem_of_dom_2.
        + apply HΘe in Dd. rewrite ech_edual in Dd. destruct (not_c1 c Dd) as (N1 & NC & _).
          apply elem_of_dom_2 in F1. rewrite dom_union_L in F1. set_solver.
      - apply (Hext c en en' Dc Hc_). apply lookup_union_Some_raw. right. split; [|done].
        apply not_elem_of_dom. intros Hin. assert (edual c ∈ dom Σe) as Hs by (by rewrite <-Hpe, dom_mproj).
        destruct Hss as (_ & Hs2 & _). apply Hs2 in Hs as [_ Hn]. apply Hn.
        apply dout in Dd as [Dd|Dd]; [|done]. exfalso.
        apply elem_of_dom in Dd as [e2 E2]. destruct (Lv _ _ E2) as [F2 _].
        apply HΘe in Dc. destruct (not_c1d c Dc) as (N1 & NC & _).
        apply elem_of_dom_2 in F2. rewrite dom_union_L in F2. set_solver. }
    apply lookup_insert_Some in He2 as [[Ec _]|[Nc He2]].
    - apply edual_inj in Ec. subst c. exfalso. apply dout in Dc as [Dc|Dc].
      + apply elem_of_dom in Dc as [? Dc]. by destruct (Lv _ _ Dc) as [_ []].
      + apply HΘe in Dc. pose proof HoC as Ho'. destruct (cls_C _ _ _ _ _ _ Hc o Ho') as (_ & _ & _ & ? & _). done.
    - apply dout in Dc as [Dc|Dc].
      + apply elem_of_dom in Dc as [ev Hev]. destruct (Lv _ _ Hev) as [Hv1 _].
        destruct (side1 _ _ Hv1) as [[H1 D1]|[HC DC]].
        * exfalso. destruct (cls_1 _ _ _ _ _ _ Hc c D1) as (_ & _ & _ & _ & _ & _ & _ & N2 & ND).
          apply elem_of_dom_2 in He2. rewrite dom_union_L, elem_of_union, <-!dm in He2. tauto.
        * assert (ΨD !! edual c = Some en') as HD.
          { apply lookup_union_Some_raw in He2 as [H2|[_ HD]]; [|done]. exfalso.
            destruct (cls_C _ _ _ _ _ _ Hc c DC) as (_ & _ & _ & _ & _ & _ & _ & N2 & _).
            apply N2. rewrite dm. by eapply elem_of_dom_2. }
          eapply mpair_mono; [| |exact (Hcut c ev en' HC HD)].
          -- destruct Hhop as [_ Hh]. by destruct (Hh c ev en Hev Hc_).
          -- rewrite (payload_proj Ψv Ψout Θe c ev en Hout Hev Hc_). apply ssub_refl.
      + exfalso. apply HΘe in Dc. destruct (not_c1d c Dc) as (_ & _ & N2 & ND).
        apply elem_of_dom_2 in He2. rewrite dom_union_L, elem_of_union in He2. tauto.
  Qed.

  Local Lemma mwfE1 : cnt cm (λ _, mwf E1m).
  Proof.
    apply cnt_intro. intros N Ecm. pose proof (cnt_elim _ _ _ Ecm Hcnt) as (_ & _ & _ & Hwe).
    pose proof (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & W1 & WC & _ & _).
    apply mwf_insert; [|apply fle_refl]. apply mwf_union; [|done].
    intros e en He. destruct (Lr _ _ He) as [H _]. apply (mwf_union _ _ W1 WC e en H).
  Qed.

  Local Lemma mwfE2 : cnt cm (λ _, mwf E2m).
  Proof.
    apply cnt_intro. intros N Ecm. pose proof (cnt_elim _ _ _ Ecm Hcnt) as (_ & _ & Hwo & _).
    pose proof (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & _ & _ & W2 & WD).
    apply mwf_mrecv_env; [|done]. apply mwf_insert; [|apply fle_refl]. by apply mwf_union.
  Qed.

  (** The new cut. *)
  Lemma msgm_cut : cnt cm (λ N, mcut N (mfout Σ E1m) (mfout Σ E2m) ∧ mwf (mfin Σ E1m) ∧ mwf (mfout Σ E1m) ∧
    mwf (mfin Σ E2m) ∧ mwf (mfout Σ E2m)).
  Proof.
    pose proof mwfE1 as HW1. pose proof mwfE2 as HW2.
    apply cnt_intro. intros N Ecm. apply (cnt_elim _ _ _ Ecm) in HW1, HW2. pose proof (cnt_elim _ _ _ Ecm Hcnt) as (Hhop & Hext & Hwo & Hwe).
    pose proof (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & W1 & WC & W2 & WD).
    split_and!; [|by apply mwf_mfin|by apply mwf_mfout|by apply mwf_mfin|by apply mwf_mfout].
    pose proof HoC as Ho'. destruct (cls_C _ _ _ _ _ _ Hc o Ho') as (No1 & No2 & NoD & NoC1 & NoC2 & Nd1 & NdC & Nd2 & DdD).
    assert (o ∉ dom Ψout) as Noout.
    { intros Dc. apply dout in Dc as [Dc|Dc]; [apply elem_of_dom in Dc as [? Dc]; by destruct (Lv _ _ Dc) as [_ []]|].
      by apply NoC1, HΘe. }
    assert (edual o ∉ dom Ψout) as Ndout.
    { intros Dc. apply dout in Dc as [Dc|Dc].
      - apply elem_of_dom in Dc as [? Dc]. destruct (Lv _ _ Dc) as [H _].
        destruct (side1 _ _ H) as [[_ D]|[_ D]]; [by apply Nd1|by apply NdC].
      - apply NoC1. rewrite <-ech_edual. by apply HΘe. }
    intros c en en' H1 H2. apply mfout_lookup in H1 as [H1 Nc1]. apply mfout_lookup in H2 as [H2 Nc2].
    apply lookup_insert_Some in H1 as [[<- <-]|[Nco H1]].
    - (* the end that sent and its partner *)
      destruct (mrecv_env_lookup _ _ _ _ H2) as [[H2' _]|[H2' _]]; [|exfalso; apply Ndout; by eapply elem_of_dom_2].
      rewrite lookup_insert_eq in H2'. injection H2' as <-.
      destruct (Hcut o en_o en_d Lo Ld) as [T1 _]. split; [done|]. exact (cnt_elim _ _ _ Ecm Hdu).
    - apply lookup_union_Some_raw in H1 as [Hr|[Nr He]].
      + destruct (Lr _ _ Hr) as [H Hne]. destruct (side1 _ _ H) as [[_ D1]|[HC DC]].
        { exfalso. apply Nc1. rewrite dom_union_L. set_solver. }
        destruct (cls_C _ _ _ _ _ _ Hc c DC) as (_ & _ & _ & Nc1' & _ & Nd1' & NdC' & Nd2' & DdD').
        destruct (mrecv_env_lookup _ _ _ _ H2) as [[H2' _]|[H2' _]].
        * apply lookup_insert_Some in H2' as [[E _]|[_ H2']]; [apply edual_inj in E; by subst|].
          apply lookup_union_Some_raw in H2' as [H2'|[_ HD]]; [exfalso; apply Nd2'; rewrite dm; by eapply elem_of_dom_2|].
          by apply (Hcut c).
        * exfalso. assert (edual c ∈ dom Ψout) as Dc by (by eapply elem_of_dom_2). apply dout in Dc as [Dc|Dc].
          -- apply elem_of_dom in Dc as [? Dc]. destruct (Lv _ _ Dc) as [H' _].
             destruct (side1 _ _ H') as [[_ D]|[_ D]]; [by apply Nd1'|by apply NdC'].
          -- apply Nc1'. rewrite <-ech_edual. by apply HΘe.
      + assert (c ∈ dom Σe) as Dc by (rewrite <-Hpe, dom_mproj; by eapply elem_of_dom_2).
        destruct (De c Dc) as (Hc1 & Dd & Nd).
        destruct (mrecv_env_lookup _ _ _ _ H2) as [[H2' _]|[H2' _]].
        * exfalso. apply elem_of_dom_2 in H2'. rewrite dom_insert_L, dom_union_L, !elem_of_union, elem_of_singleton in H2'.
          destruct (not_c1d c Hc1) as (_ & _ & N2 & ND). destruct H2' as [E|[?|?]]; [|done|done].
          apply edual_inj in E. subst. by apply NoC1.
        * apply mpair_sym. apply (Hext (edual c) en' en); [exact Dd|done|].
          rewrite edual_edual. by apply lookup_union_Some_l.
  Qed.

  (** The composite's interface holds views of the entries of the two
      components after the message. *)
  Lemma msgm_iface : mproj (mfin Σ E1m ∪ mfin Σ E2m) = Σ → cmrel cm (mfin Σ E1m ∪ mfin Σ E2m) (Ψ1 ∪ Ψ2).
  Proof.
    intros Hif. apply cmrel_of; [by rewrite Hif, mproj_union|]. intros N Ecm e en He.
    pose proof (cnt_elim _ _ _ Ecm Hcnt) as (Hhop & _ & _ & _).
    assert (∀ e, e ∈ dom (mproj Ψ1) → e ∉ dom Ψ2) as N12.
    { intros e' D. destruct (cls_1 _ _ _ _ _ _ Hc e' D) as (_ & N2 & _). by rewrite <-dm. }
    apply lookup_union_Some_raw in He as [He|[_ He]].
    - apply mfin_lookup in He as [He Di]. apply lookup_insert_Some in He as [[<- _]|[Neo He]].
      { exfalso. rewrite dom_union_L, elem_of_union in Di. pose proof HoC as Ho'.
        destruct (cls_C _ _ _ _ _ _ Hc o Ho') as (No1 & No2 & _). tauto. }
      apply lookup_union_Some_raw in He as [Hr|[_ He]].
      + destruct (Lr _ _ Hr) as [H _]. destruct (side1 _ _ H) as [[H1 _]|[_ DC]].
        * exists en. split; [by apply lookup_union_Some_l|apply eleq_refl].
        * exfalso. destruct (cls_C _ _ _ _ _ _ Hc e DC) as (No1 & No2 & _). rewrite dom_union_L, elem_of_union in Di. tauto.
      + exfalso. assert (e ∈ dom Σe) as Dc by (rewrite <-Hpe, dom_mproj; by eapply elem_of_dom_2).
        destruct (De e Dc) as (Hc1 & _). destruct (not_c1 e Hc1) as (N1 & _ & N2 & _).
        rewrite dom_union_L, elem_of_union, !dm in Di. tauto.
    - apply mfin_lookup in He as [He Di]. destruct (mrecv_env_lookup _ _ _ _ He) as [[He' _]|[He' _]].
      + apply lookup_insert_Some in He' as [[<- _]|[_ He']].
        { exfalso. rewrite dom_union_L, elem_of_union in Di. pose proof HoC as Ho'.
          destruct (cls_C _ _ _ _ _ _ Hc o Ho') as (_ & _ & _ & _ & _ & Nd1 & _ & Nd2 & _). tauto. }
        apply lookup_union_Some_raw in He' as [H2|[_ HD]].
        * exists en. split; [|apply eleq_refl]. apply lookup_union_Some_raw. right. split; [|done].
          apply not_elem_of_dom. intros D1. apply (N12 e); [by rewrite dm|by eapply elem_of_dom_2].
        * exfalso. assert (e ∈ dom (mproj ΨD)) as DD by (rewrite dm; by eapply elem_of_dom_2).
          destruct (cls_D _ _ _ _ _ _ e Hc DD) as (N2 & N1 & _). rewrite dom_union_L, elem_of_union in Di. tauto.
      + assert (e ∈ dom Ψout) as Dc by (by eapply elem_of_dom_2). apply dout in Dc as [Dc|Dc].
        * apply elem_of_dom in Dc as [ev Hev]. destruct (Lv _ _ Hev) as [H _].
          destruct (side1 _ _ H) as [[H1 _]|[_ DC]].
          -- exists ev. split; [by apply lookup_union_Some_l|].
             eapply mhop_eleq; [exact Hhop|exact Hev|exact He'|]. exact (payload_proj _ _ _ _ _ _ Hout Hev He').
          -- exfalso. destruct (cls_C _ _ _ _ _ _ Hc e DC) as (No1 & No2 & _). rewrite dom_union_L, elem_of_union in Di. tauto.
        * exfalso. apply HΘe in Dc. destruct (not_c1 e Dc) as (N1 & _ & N2 & _).
          rewrite dom_union_L, elem_of_union, !dm in Di. tauto.
  Qed.
End msg_m.
