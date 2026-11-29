(** * P-Connect runs, the cut invariant at messages (P_LF v2, stage 3, item 3)

    The four message cases of [cutinv] (lockfree/CCut.v): a send of side a
    to the environment of the composite ([cut_send_out_a]), a receive of
    side a from it ([cut_recv_out_a]), a message across the cut
    ([cut_cross_msg]) and a message within side a on a fused pair
    ([cut_two_msg]).

    At a send to the outside the composite takes the send choice of side a.
    The moved ends of side a's interface split by U: an unpaired one is a
    moved end of the composite interface, a paired one is an end of a
    restricted channel of the composite (a cut or fused channel) and its
    dual end, when it stays, joins the composite interface at its U entry. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit lockfree.CCut.

Local Ltac tss := timeout 20 set_solver.

(** ** Small facts *)

Lemma offer_C_eq q i σ q' : istep q (EvOffer i σ) q' → q'.1 = q.1 ∖ sentc σ ∧ subjs σ ## q.1.
Proof. inversion 1; subst. simpl. done. Qed.

Lemma mpair_le_r N en en' ep : ep.1 = en'.1 → fle ep.2.2 en'.2.2 → mpair N en en' → mpair N en ep.
Proof.
  intros E1 E2 [H1 H2]. split; [by eapply tsum_ok_mono; [apply fle_refl|exact E2|]|by rewrite E1].
Qed.

Lemma mpair_sdual N en en' : mpair N en en' → sdual en.1.1 en'.1.1.
Proof. intros [_ H]. unfold sdual, seqv. apply sequiv_sym. by apply ssub_df. Qed.

Lemma mwf_mren h (Ψ : menv) : mwf Ψ → mwf (mren h Ψ).
Proof. intros H o en (u & -> & Hu)%gren_lookup_inv. by apply (H u). Qed.

Lemma fchans_elem v c : c ∈ fchans v ↔ ∃ o, o ∈ fends v ∧ c = ech o.
Proof. unfold fchans. rewrite elem_of_map. split; intros (o & ? & ?); eauto. Qed.

(** The cut invariant reads the side map on the live channels and the
    interface channels of the side only. *)
Lemma cutinv_ag N ha ha' hb Ψa Ψb Ψ qa qb q :
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  cutinv N ha hb Ψa Ψb Ψ qa qb q → cutinv N ha' hb Ψa Ψb Ψ qa qb q.
Proof.
  intros Hag [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  set (X := live qa ∪ chans_of (mproj Ψa)) in *.
  assert (mren ha' Ψa = mren ha Ψa) as EA by (apply (mren_ag ha ha' Ψa X Hag); unfold X; tss).
  assert (kinj ha' Ψa) as Hka' by (apply (kinj_ag ha ha' Ψa X Hag); [unfold X; tss|done]).
  assert (cimg ha' qa = cimg ha qa) as EC.
  { unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. split; intros (c0 & -> & H0); exists c0;
      (split; [|done]); unfold gch; rewrite Hag; [done| |done|]; unfold X; apply elem_of_union_l, live_l; done. }
  assert (cU ha' hb Ψa Ψb = cU ha hb Ψa Ψb) as EU by (unfold cU; by rewrite EA).
  constructor; rewrite ?EU, ?EC, ?EA; done.
Qed.

Lemma csplit_ag ha ha' hb qa qb q :
  dcomm ha' → (∀ o, ech o ∈ live qa → ha' o = ha o) → csplit ha hb qa qb q → csplit ha' hb qa qb q.
Proof.
  intros Hd' Hag (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  assert (∀ c, c ∈ live qa → gch ha' c = gch ha c) as Eg by (intros c Hc; unfold gch; rewrite Hag; done).
  assert (cimg ha' qa = cimg ha qa) as EC.
  { unfold cimg. apply set_eq. intros c. rewrite !elem_of_map. split; intros (c0 & -> & H0); exists c0;
      (split; [|done]); rewrite Eg; [done| |done|]; by apply live_l. }
  assert (sideM ha' qa = sideM ha qa) as EM.
  { unfold sideM. apply map_eq. intros i. rewrite !lookup_fmap. destruct (qa.2 !! i) as [e|] eqn:He; [|done].
    simpl. f_equal. apply emap_ext_on. intros o Ho. apply Hag. unfold live. apply elem_of_union_r.
    apply echans_lookup. exists i, e. split; [done|]. apply fchans_elem. eauto. }
  unfold csplit. rewrite EC, EM. split_and!; try done.
  intros c c' Hc Hc' E. apply H3; [done|done|]. rewrite <-!Eg; [done|by apply live_l|by apply live_l].
Qed.

(** ** A send of side a to the environment of the composite *)

Section send_out.
  Context (κ : ctable) (N : fuel) (h hb : cend → cend) (Ψa Ψb Ψ : menv) (qa qb q qa' q'' : config).
  Context (i : nat) (oa : cend) (wa : expr) (W : world).
  Context (Hka : kinj h Ψa) (Hkb : kinj hb Ψb) (Hd : mren h Ψa ##ₘ mren hb Ψb)
    (Hi : Ψ = ifilt (cU h hb Ψa Ψb)) (Hp : upair N (cU h hb Ψa Ψb)) (Hc : mcap N (cU h hb Ψa Ψb))
    (Hw : mwf (cU h hb Ψa Ψb))
    (Hcut : ∀ o, o ∈ dom (cU h hb Ψa Ψb) → edual o ∈ dom (cU h hb Ψa Ψb) →
       ech o ∈ q.1 ∧ ech o ∉ cimg h qa ∧ ech o ∉ cimg hb qb)
    (Hf : ∀ o, o ∈ dom Ψ → ech o ∉ q.1).
  Context (Hh : dcomm h) (Hrj : rinj h qa) (HCa : cimg h qa ⊆ q.1)
    (HrX : rinjX h qa (chans_of (mproj Ψa))) (Hsf : chans_of (mproj Ψa) ## qa.1).
  Context (Hst : istep qa (EvOffer i (SSend oa wa)) qa')
    (Hst' : istep q (EvOffer i (SSend (h oa) (emap h wa))) q'').
  Context (S0 : sty) (x : point) (fm : fuel * fuel) (m : nat) (T0 : ty) (S : sty)
    (Ψv Ψr : menv) (Θe Σe : senv) (Ψout Ψe : menv).
  Context (HΨo : Ψa !! oa = Some ((S0, x), fm)) (HS : unfoldS S0 = SSeq (SSnd m T0) S)
    (Hvr : Ψv ##ₘ Ψr) (Hdel : delete oa Ψa = Ψv ∪ Ψr)
    (HΘ : ∀ o', o' ∈ dom Θe ↔ o' ∈ fends wa ∧ ech o' ∈ qa.1) (Hss : send_split (mproj Ψa) Σe Θe)
    (Hpo : mproj Ψout = mproj Ψv ∪ Θe) (Hpe : mproj Ψe = Σe)
    (Hhop : mhop Ψv Ψout) (Hext : mext N Θe Ψout Ψe) (Hwo : mwf Ψout) (Hwe : mwf Ψe)
    (HV : ∀ j, Vm κ (Some N) j W Ψout (payload_at m T0 x) wa).

  Local Notation UU := (cU h hb Ψa Ψb).
  Local Notation B := (mren hb Ψb).
  Local Notation V := (mren h Ψv).
  Local Notation E := (mren h Ψe).
  Local Notation O := (mren h Ψout).

  (** The channels after the two offers. *)
  Local Lemma qa'_C : qa'.1 = qa.1 ∖ fchans wa.
  Proof. apply (offer_C_eq _ _ _ _ Hst). Qed.

  Local Lemma q''_C : q''.1 = q.1 ∖ fchans (emap h wa).
  Proof. apply (offer_C_eq _ _ _ _ Hst'). Qed.

  Local Lemma oa_free : ech (h oa) ∉ q.1.
  Proof. pose proof (proj2 (offer_C_eq _ _ _ _ Hst')) as H. simpl in H. tss. Qed.

  Local Lemma dom_out : dom Ψout = fends wa.
  Proof. apply (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))). Qed.

  Local Lemma dom_out' u : u ∈ dom Ψout ↔ u ∈ dom Ψv ∨ u ∈ dom Θe.
  Proof. rewrite <-dom_mproj, Hpo, dom_union_L, dom_mproj. tss. Qed.

  Local Lemma dom_e : dom Ψe = dom Σe.
  Proof. by rewrite <-dom_mproj, Hpe. Qed.

  Local Lemma Lv u en : Ψv !! u = Some en → Ψa !! u = Some en ∧ u ≠ oa.
  Proof.
    intros H. assert ((Ψv ∪ Ψr) !! u = Some en) as H' by (by apply lookup_union_Some_l).
    rewrite <-Hdel in H'. by apply lookup_delete_Some in H' as [? ?].
  Qed.

  Local Lemma Lr u en : Ψr !! u = Some en → Ψa !! u = Some en ∧ u ≠ oa.
  Proof.
    intros H. assert ((Ψv ∪ Ψr) !! u = Some en) as H' by (by apply lookup_union_Some_r).
    rewrite <-Hdel in H'. by apply lookup_delete_Some in H' as [? ?].
  Qed.

  Local Lemma La u en : Ψa !! u = Some en → u ≠ oa → Ψv !! u = Some en ∨ Ψr !! u = Some en.
  Proof.
    intros H Hne. assert (delete oa Ψa !! u = Some en) as H' by (by rewrite lookup_delete_ne).
    rewrite Hdel in H'. apply lookup_union_Some_raw in H' as [?|[_ ?]]; tauto.
  Qed.

  Local Lemma dv u : u ∈ dom Ψv → u ∈ dom Ψa ∧ u ≠ oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (Lv u en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma dr u : u ∈ dom Ψr → u ∈ dom Ψa ∧ u ≠ oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (Lr u en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma Θq u : u ∈ dom Θe → ech u ∈ qa.1 ∧ u ∈ fends wa.
  Proof. intros H. apply HΘ in H. tauto. Qed.

  Local Lemma Σq s : s ∈ dom Σe → edual s ∈ dom Θe ∧ s ∉ dom Θe ∧ ech s ∈ qa.1.
  Proof.
    intros H. destruct Hss as (_ & H2 & _). apply H2 in H as [H3 H4]. split_and!; [done|done|].
    rewrite <-ech_edual. by apply Θq.
  Qed.

  (** Separation of names. *)
  Local Lemma U_cimg o : o ∈ dom UU → ech o ∉ cimg h qa.
  Proof.
    intros Ho. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
    - by destruct (Hcut o Ho Hpr) as (_ & ? & _).
    - intros Hin. apply (Hf o); [rewrite Hi; by apply ifilt_dom|]. by apply HCa.
  Qed.

  Local Lemma img_q u : ech u ∈ qa.1 → ech (h u) ∈ cimg h qa.
  Proof. intros H. rewrite (ech_gch h u Hh). by apply elem_of_map_2. Qed.

  Local Lemma img_U u : ech u ∈ qa.1 → h u ∉ dom UU ∧ edual (h u) ∉ dom UU.
  Proof.
    intros H. pose proof (img_q u H) as Hc'. split; intros Hd'; apply U_cimg in Hd'; [done|].
    by rewrite ech_edual in Hd'.
  Qed.

  Local Lemma inj_q u u' : ech u ∈ qa.1 → ech u' ∈ qa.1 → h u = h u' → u = u'.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply Hrj; [done|done|]. by rewrite <-!(ech_gch h _ Hh), E'. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hh in E'. by apply (edual_ne (h u)).
  Qed.

  Local Lemma inj_qa u u' : ech u ∈ qa.1 → u' ∈ dom Ψa → h u ≠ h u'.
  Proof.
    intros H1 H2 E'. assert (ech u' ∈ chans_of (mproj Ψa)) as H3 by (by apply chans_mproj).
    assert (ech u = ech u') as Ec.
    { apply HrX; [done|done|]. by rewrite <-!(ech_gch h _ Hh), E'. }
    rewrite Ec in H1. tss.
  Qed.

  Local Lemma A_lookup u en : Ψa !! u = Some en → UU !! h u = Some en.
  Proof. intros H. apply cU_lookup; [done|]. left. by apply gren_lookup. Qed.

  Local Lemma oa_unp : edual (h oa) ∉ dom UU.
  Proof.
    intros Hpr. apply oa_free. apply (Hcut (h oa)); [|done].
    apply elem_of_dom_2 with ((S0, x), fm). by apply A_lookup.
  Qed.

  Local Lemma Ψ_oa : Ψ !! h oa = Some ((S0, x), fm).
  Proof. rewrite Hi. apply ifilt_lookup. split; [by apply A_lookup|apply oa_unp]. Qed.
  Local Lemma ka_dom u1 u2 : u1 ∈ dom Ψa → u2 ∈ dom Ψa → h u1 = h u2 → u1 = u2.
  Proof. intros (v1 & H1)%elem_of_dom (v2 & H2)%elem_of_dom. by apply (Hka u1 u2 v1 v2). Qed.

  Local Lemma kinj_dom {Y : Type} (mp : gmap cend Y) :
    (∀ u1 u2, u1 ∈ dom mp → u2 ∈ dom mp → h u1 = h u2 → u1 = u2) → kinj h mp.
  Proof. intros H u1 u2 v1 v2 H1 H2. apply H; by eapply elem_of_dom_2. Qed.

  Local Lemma kv : kinj h Ψv.
  Proof. apply kinj_dom. intros u1 u2 H1 H2. apply ka_dom; [apply (dv _ H1)|apply (dv _ H2)]. Qed.

  Local Lemma kr : kinj h Ψr.
  Proof. apply kinj_dom. intros u1 u2 H1 H2. apply ka_dom; [apply (dr _ H1)|apply (dr _ H2)]. Qed.

  Local Lemma ke : kinj h Ψe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. rewrite dom_e in H1, H2.
    apply Σq in H1 as (_ & _ & H1), H2 as (_ & _ & H2). apply inj_q; [done|done].
  Qed.

  Local Lemma ko : kinj h Ψout.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2 E'. apply dom_out' in H1, H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    - apply ka_dom; [apply (dv _ H1)|apply (dv _ H2)|done].
    - exfalso. apply (inj_qa u2 u1); [apply (Θq _ H2)|apply (dv _ H1)|done].
    - exfalso. apply (inj_qa u1 u2); [apply (Θq _ H1)|apply (dv _ H2)|done].
    - apply inj_q; [apply (Θq _ H1)|apply (Θq _ H2)|done].
  Qed.

  Local Lemma V_lookup o en : V !! o = Some en ↔ ∃ u, o = h u ∧ Ψv !! u = Some en.
  Proof. split; [apply gren_lookup_inv|intros (u & -> & Hu); by apply gren_lookup; [apply kv|]]. Qed.

  Local Lemma V_U o en : V !! o = Some en → UU !! o = Some en ∧ o ≠ h oa.
  Proof.
    intros (u & -> & Hu)%V_lookup. destruct (Lv u en Hu) as [Ha Hne]. split; [by apply A_lookup|].
    intros E'. apply Hne. apply ka_dom; [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma dV o : o ∈ dom V → o ∈ dom UU ∧ o ≠ h oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (V_U o en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma dV_inv o : o ∈ dom V ↔ ∃ u, o = h u ∧ u ∈ dom Ψv.
  Proof.
    split.
    - intros (en & (u & -> & Hu)%V_lookup)%elem_of_dom. exists u. split; [done|by eapply elem_of_dom_2].
    - intros (u & -> & (en & Hu)%elem_of_dom). apply elem_of_dom_2 with en. apply V_lookup. eauto.
  Qed.

  Local Lemma E_dom o : o ∈ dom E → ∃ s, o = h s ∧ s ∈ dom Σe.
  Proof.
    intros (en & (s & -> & Hs)%gren_lookup_inv)%elem_of_dom. exists s. split; [done|].
    rewrite <-dom_e. by eapply elem_of_dom_2.
  Qed.

  Local Lemma E_sep o : o ∈ dom E → ech o ∈ cimg h qa ∧ o ∉ dom UU ∧ edual o ∉ dom UU.
  Proof.
    intros (s & -> & Hs)%E_dom. destruct (Σq s Hs) as (_ & _ & Hq).
    split; [by apply img_q|by apply img_U].
  Qed.

  Local Lemma E_lookup s en : Ψe !! s = Some en → E !! h s = Some en.
  Proof. intros H. apply gren_lookup; [apply ke|done]. Qed.

  Local Lemma O_lookup u en : Ψout !! u = Some en → O !! h u = Some en.
  Proof. intros H. apply gren_lookup; [apply ko|done]. Qed.

  Local Lemma O_lookup_held u en : u ∈ dom Ψout → O !! h u = Some en → Ψout !! u = Some en.
  Proof. intros H1 H2. by apply (gren_lookup_held h Ψout u en ko H1). Qed.

  Local Lemma oa_V : h oa ∉ dom V.
  Proof. intros H. by destruct (dV _ H). Qed.

  Local Lemma oa_E : h oa ∉ dom E ∧ edual (h oa) ∉ dom E.
  Proof.
    assert (h oa ∈ dom UU) as Hu by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    split; intros H; apply E_sep in H as (_ & H1 & H2); [done|]. apply H2. by rewrite edual_edual.
  Qed.

  (** The composite data of the send. *)
  Local Definition newe : mentry := ((S, pt_shift 1 x), (fm.2, fm.2)).
  Local Definition Vu : menv := filter (λ kv : cend * mentry, edual kv.1 ∉ dom UU) V.
  Local Definition Vp : menv := filter (λ kv : cend * mentry, edual kv.1 ∈ dom UU) V.
  Local Definition Σp : menv := filter (λ kv : cend * mentry, edual kv.1 ∈ dom V ∧ kv.1 ∉ dom V) UU.
  Local Definition Θc : senv := gren h Θe ∪ mproj Vp.
  Local Definition Σc : senv := gren h Σe ∪ mproj Σp.
  Local Definition Ψrc : menv := filter (λ kv : cend * mentry, kv.1 ∉ dom V) (delete (h oa) Ψ).
  Local Definition Ψec : menv := E ∪ Σp.
  Local Definition Ψ' : menv := <[h oa := newe]> (Ψrc ∪ Ψec).
  Local Definition Ψa' : menv := <[oa := newe]> (Ψr ∪ Ψe).

  Local Lemma Vu_lookup o en : Vu !! o = Some en ↔ V !! o = Some en ∧ edual o ∉ dom UU.
  Proof. unfold Vu. by rewrite map_lookup_filter_Some. Qed.

  Local Lemma Vp_lookup o en : Vp !! o = Some en ↔ V !! o = Some en ∧ edual o ∈ dom UU.
  Proof. unfold Vp. by rewrite map_lookup_filter_Some. Qed.

  Local Lemma Σp_lookup o en : Σp !! o = Some en ↔ UU !! o = Some en ∧ edual o ∈ dom V ∧ o ∉ dom V.
  Proof. unfold Σp. by rewrite map_lookup_filter_Some. Qed.

  Local Lemma Ψrc_lookup o en : Ψrc !! o = Some en ↔ o ≠ h oa ∧ Ψ !! o = Some en ∧ o ∉ dom V.
  Proof. unfold Ψrc. rewrite map_lookup_filter_Some, lookup_delete_Some. simpl. naive_solver. Qed.

  Local Lemma Ψ_lookup o en : Ψ !! o = Some en ↔ UU !! o = Some en ∧ edual o ∉ dom UU.
  Proof. rewrite Hi. apply ifilt_lookup. Qed.

  Local Lemma dom_Vp o : o ∈ dom Vp ↔ o ∈ dom V ∧ edual o ∈ dom UU.
  Proof.
    split.
    - intros (en & (H1 & H2)%Vp_lookup)%elem_of_dom. split; [by eapply elem_of_dom_2|done].
    - intros [(en & H1)%elem_of_dom H2]. apply elem_of_dom_2 with en. by apply Vp_lookup.
  Qed.

  Local Lemma dom_Σp o : o ∈ dom Σp ↔ o ∈ dom UU ∧ edual o ∈ dom V ∧ o ∉ dom V.
  Proof.
    split.
    - intros (en & (H1 & H2 & H3)%Σp_lookup)%elem_of_dom. split_and!; [by eapply elem_of_dom_2|done|done].
    - intros [(en & H1)%elem_of_dom [H2 H3]]. apply elem_of_dom_2 with en. by apply Σp_lookup.
  Qed.

  Local Lemma gren_dom_inv {Y : Type} (mp : gmap cend Y) o : o ∈ dom (gren h mp) → ∃ u, o = h u ∧ u ∈ dom mp.
  Proof. intros (en & (u & -> & Hu)%gren_lookup_inv)%elem_of_dom. exists u. split; [done|by eapply elem_of_dom_2]. Qed.

  Local Lemma gren_dom_in {Y : Type} (mp : gmap cend Y) u : kinj h mp → u ∈ dom mp → h u ∈ dom (gren h mp).
  Proof. intros Hk (en & Hu)%elem_of_dom. apply elem_of_dom_2 with en. by apply gren_lookup. Qed.

  Local Lemma kΘ : kinj h Θe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. apply inj_q; [apply (Θq _ H1)|apply (Θq _ H2)].
  Qed.

  Local Lemma kΣ : kinj h Σe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. apply Σq in H1 as (_ & _ & H1), H2 as (_ & _ & H2).
    apply inj_q; [done|done].
  Qed.

  Local Lemma dom_Θc o : o ∈ dom Θc ↔ (∃ u, o = h u ∧ u ∈ dom Θe) ∨ o ∈ dom Vp.
  Proof.
    unfold Θc. rewrite dom_union_L, elem_of_union, dom_mproj. split.
    - intros [H|H]; [left; by apply gren_dom_inv|by right].
    - intros [(u & -> & Hu)|H]; [left; by apply gren_dom_in; [apply kΘ|]|by right].
  Qed.

  Local Lemma dom_Σc o : o ∈ dom Σc ↔ (∃ u, o = h u ∧ u ∈ dom Σe) ∨ o ∈ dom Σp.
  Proof.
    unfold Σc. rewrite dom_union_L, elem_of_union, dom_mproj. split.
    - intros [H|H]; [left; by apply gren_dom_inv|by right].
    - intros [(u & -> & Hu)|H]; [left; by apply gren_dom_in; [apply kΣ|]|by right].
  Qed.
  (** The composite offer. *)
  Local Lemma C1 : Vu ##ₘ Ψrc.
  Proof.
    apply map_disjoint_spec. intros o e1 e2 H1 H2. apply Vu_lookup in H1 as [H1 _].
    apply Ψrc_lookup in H2 as (_ & _ & H2). apply H2. by eapply elem_of_dom_2.
  Qed.

  Local Lemma C2 : delete (h oa) Ψ = Vu ∪ Ψrc.
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite lookup_delete_Some, lookup_union_Some by apply C1.
    rewrite Vu_lookup, Ψrc_lookup. split.
    - intros [Hne HΨ]. destruct (decide (o ∈ dom V)) as [Hv|Hv]; [|right; done].
      left. apply elem_of_dom in Hv as [en' Hen']. apply Ψ_lookup in HΨ as [HU Hun].
      destruct (V_U o en' Hen') as [HU' _]. rewrite HU in HU'. injection HU' as <-. done.
    - intros [[HV' Hun]|(Hne & HΨ & _)]; [|done]. destruct (V_U o en HV') as [HU Hne].
      split; [done|]. by apply Ψ_lookup.
  Qed.

  Local Lemma fends_w : fends (emap h wa) = set_map h (dom Ψout).
  Proof. by rewrite fends_emap, dom_out. Qed.

  Local Lemma Vp_q o : o ∈ dom Vp → ech o ∈ q.1.
  Proof. intros [H1 H2]%dom_Vp. apply (Hcut o); [apply (dV _ H1)|done]. Qed.

  Local Lemma C3 o' : o' ∈ dom Θc ↔ o' ∈ fends (emap h wa) ∧ ech o' ∈ q.1.
  Proof.
    rewrite dom_Θc, fends_w, elem_of_map. split.
    - intros [(u & -> & Hu)|Hp'].
      + split; [exists u; split; [done|apply dom_out'; by right]|]. apply HCa, img_q, (Θq _ Hu).
      + split; [|by apply Vp_q]. apply dom_Vp in Hp' as [Hv _]. apply dV_inv in Hv as (u & -> & Hu).
        exists u. split; [done|apply dom_out'; by left].
    - intros [(u & -> & Hu) Hq]. apply dom_out' in Hu as [Hu|Hu]; [|left; eauto].
      right. apply dom_Vp. assert (h u ∈ dom V) as Hv by (apply dV_inv; eauto). split; [done|].
      destruct (decide (edual (h u) ∈ dom UU)) as [?|Hun]; [done|]. exfalso. apply (Hf (h u)); [|done].
      apply elem_of_dom. destruct (dV _ Hv) as [(en & Hen)%elem_of_dom _]. exists en. by apply Ψ_lookup.
  Qed.

  Local Lemma Θc_q o : o ∈ dom Θc → ech o ∈ q.1.
  Proof. intros H. by apply C3 in H as [_ H]. Qed.

  Local Lemma C4 : send_split (mproj Ψ) Σc Θc.
  Proof.
    split_and!.
    - intros o Ho. rewrite !dom_mproj. pose proof (Θc_q o Ho) as Hq. split.
      + intros H. by apply (Hf o).
      + intros H. apply (Hf _ H). by rewrite ech_edual.
    - intros o. rewrite dom_Σc, !dom_Θc, !dom_Vp, dom_Σp. split.
      + intros [(s & -> & Hs)|(HU & Hv & Hnv)].
        * destruct (Σq s Hs) as (H1 & H2 & H3). split.
          -- left. exists (edual s). split; [by rewrite Hh|done].
          -- intros [(u & E' & Hu)|[Hv _]].
             ++ apply H2. rewrite (inj_q s u H3 (proj1 (Θq _ Hu)) E'). done.
             ++ apply (proj1 (img_U s H3)). apply (dV _ Hv).
        * split; [right; split; [done|by rewrite edual_edual]|].
          intros [(u & -> & Hu)|[Hv' _]]; [|done]. apply (proj1 (img_U u (proj1 (Θq _ Hu)))). done.
      + intros [[(u & E' & Hu)|[Hv HU]] Hn].
        * left. exists (edual u). split; [by rewrite Hh, <-E', edual_edual|].
          destruct Hss as (_ & H2 & _). apply H2. rewrite edual_edual. split; [done|].
          intros Hu'. apply Hn. left. exists (edual u). split; [by rewrite Hh, <-E', edual_edual|done].
        * right. rewrite edual_edual in HU. split_and!; [done|done|].
          intros Hv'. apply Hn. right. split; [done|]. apply (dV _ Hv).
    - intros o S' y Hl. unfold Θc in Hl. apply lookup_union_Some_raw in Hl as [Hl|[Hn Hl]].
      + apply gren_lookup_inv in Hl as (u & -> & Hu).
        destruct Hss as (_ & _ & H3). destruct (H3 u S' y Hu) as (S'' & Hl' & Hsd).
        exists S''. split; [|done]. rewrite <-Hh.
        assert (ech u ∈ qa.1) as Hq by (apply (Θq u); by eapply elem_of_dom_2).
        assert (gren h Σe !! h (edual u) = Σe !! edual u) as EΣ.
        { destruct (Σe !! edual u) as [z|] eqn:Ez; [by apply gren_lookup; [apply kΣ|]|].
          apply eq_None_not_Some. intros [z (s & Es & Hs)%gren_lookup_inv].
          assert (s = edual u) as ->.
          { symmetry. apply inj_q; [by rewrite ech_edual|apply (Σq s ltac:(by eapply elem_of_dom_2))|done]. }
          congruence. }
        assert (mproj Σp !! h (edual u) = None) as EΣp.
        { unfold mproj; rewrite lookup_fmap. apply fmap_None. apply eq_None_not_Some. intros [z (Hz & _)%Σp_lookup].
          apply (proj1 (img_U (edual u) ltac:(by rewrite ech_edual))). by eapply elem_of_dom_2. }
        apply lookup_union_Some_raw in Hl' as [Hl'|[Hn' Hl']].
        * apply lookup_union_Some_l. unfold Σc. apply lookup_union_Some_l. by rewrite EΣ.
        * apply lookup_union_Some_raw. right. split.
          { unfold Σc. apply lookup_union_None. split; [by rewrite EΣ|done]. }
          unfold Θc. apply lookup_union_Some_l. apply gren_lookup; [apply kΘ|done].
      + unfold mproj in Hl; rewrite lookup_fmap in Hl. apply fmap_Some in Hl as (en & (HVo & HUd)%Vp_lookup & Een).
        destruct en as [[s0 y0] f0]. simpl in Een. injection Een as <- <-.
        destruct (V_U o _ HVo) as [HUo _]. apply elem_of_dom in HUd as [en' HUd].
        destruct (Hp o _ en' HUo HUd) as [Hmp Hpt].
        exists en'.1.1. assert (en'.1 = (en'.1.1, y‾)) as Ee by (destruct en' as [[? ?] ?]; simpl in *; by rewrite Hpt).
        split; [|apply mpair_sdual in Hmp; exact Hmp].
        rewrite <-Ee.
        assert (gren h Σe !! edual o = None) as EΣ.
        { apply eq_None_not_Some. intros [z (s & Es & Hs)%gren_lookup_inv].
          apply (proj2 (img_U s (proj2 (proj2 (Σq s ltac:(by eapply elem_of_dom_2)))))).
          rewrite <-Es, edual_edual. by eapply elem_of_dom_2. }
        assert (gren h Θe !! edual o = None) as EΘ.
        { apply eq_None_not_Some. intros [z (s & Es & Hs)%gren_lookup_inv].
          apply (proj1 (img_U s (proj1 (Θq s ltac:(by eapply elem_of_dom_2))))).
          rewrite <-Es. by eapply elem_of_dom_2. }
        destruct (decide (edual o ∈ dom V)) as [Hv|Hv].
        * apply lookup_union_Some_raw. right. split.
          { unfold Σc. apply lookup_union_None. split; [done|]. unfold mproj; rewrite lookup_fmap. apply fmap_None.
            apply eq_None_not_Some. intros [z (_ & _ & Hz)%Σp_lookup]. done. }
          unfold Θc. apply lookup_union_Some_raw. right. split; [done|].
          unfold mproj; rewrite lookup_fmap. apply elem_of_dom in Hv as [ev Hev]. destruct (V_U _ _ Hev) as [HU' _].
          rewrite HUd in HU'. injection HU' as <-. apply fmap_Some. exists en'. split; [|done].
          apply Vp_lookup. split; [done|]. rewrite edual_edual. by eapply elem_of_dom_2.
        * apply lookup_union_Some_l. unfold Σc. apply lookup_union_Some_raw. right. split; [done|].
          unfold mproj; rewrite lookup_fmap. apply fmap_Some. exists en'. split; [|done]. apply Σp_lookup.
          split_and!; [done| |done]. rewrite edual_edual. by eapply elem_of_dom_2.
  Qed.
  Local Lemma out_v u ev eo : Ψv !! u = Some ev → Ψout !! u = Some eo → eo.1 = ev.1.
  Proof.
    intros H1 H2. assert (mproj Ψout !! u = Some eo.1) as H3 by (unfold mproj; by rewrite lookup_fmap, H2).
    rewrite Hpo in H3. apply lookup_union_Some_raw in H3 as [H3|[H3 _]].
    - unfold mproj in H3. rewrite lookup_fmap, H1 in H3. simpl in H3. by injection H3.
    - unfold mproj in H3. rewrite lookup_fmap, H1 in H3. done.
  Qed.

  Local Lemma out_Θ u eo : u ∉ dom Ψv → Ψout !! u = Some eo → Θe !! u = Some eo.1.
  Proof.
    intros H1 H2. assert (mproj Ψout !! u = Some eo.1) as H3 by (unfold mproj; by rewrite lookup_fmap, H2).
    rewrite Hpo in H3. apply lookup_union_Some_raw in H3 as [H3|[_ H3]]; [|done].
    exfalso. apply H1. rewrite <-dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma out_in_Θ u z : Θe !! u = Some z → ∃ eo, Ψout !! u = Some eo.
  Proof.
    intros H. assert (u ∈ dom Ψout) as Hu by (apply dom_out'; right; by eapply elem_of_dom_2).
    by apply elem_of_dom in Hu.
  Qed.

  Local Lemma C5 : mproj O = mproj Vu ∪ Θc.
  Proof.
    apply map_eq. intros o. unfold Θc, mproj. rewrite !lookup_union, !lookup_fmap.
    destruct (decide (o ∈ dom V)) as [Hv|Hv].
    - pose proof Hv as (u & -> & Hu)%dV_inv. apply elem_of_dom in Hu as [ev Hev].
      assert (u ∈ dom Ψout) as Hu' by (apply dom_out'; left; by eapply elem_of_dom_2).
      apply elem_of_dom in Hu' as [eo Heo]. rewrite (O_lookup _ _ Heo). simpl.
      rewrite (out_v u ev eo Hev Heo).
      assert (V !! h u = Some ev) as HVu by (apply V_lookup; eauto).
      assert (gren h Θe !! h u = None) as EΘ.
      { apply eq_None_not_Some. intros [z (s & Es & Hs)%gren_lookup_inv].
        apply (proj1 (img_U s (proj1 (Θq s ltac:(by eapply elem_of_dom_2))))). rewrite <-Es. apply (dV _ Hv). }
      rewrite EΘ. destruct (decide (edual (h u) ∈ dom UU)) as [Hpr|Hun].
      + assert (Vu !! h u = None) as E1.
        { apply eq_None_not_Some. intros [z (_ & Hz)%Vu_lookup]. done. }
        assert (Vp !! h u = Some ev) as E2 by (by apply Vp_lookup).
        rewrite E1, E2. done.
      + assert (Vu !! h u = Some ev) as E1 by (by apply Vu_lookup). rewrite E1. simpl. by destruct (Vp !! h u).
    - assert (Vu !! o = None) as E1.
      { apply eq_None_not_Some. intros [z (Hz & _)%Vu_lookup]. apply Hv. by eapply elem_of_dom_2. }
      assert (Vp !! o = None) as E2.
      { apply eq_None_not_Some. intros [z (Hz & _)%Vp_lookup]. apply Hv. by eapply elem_of_dom_2. }
      rewrite E1, E2. simpl. destruct (O !! o) as [eo|] eqn:Eo.
      + apply gren_lookup_inv in Eo as (u & -> & Hu).
        assert (u ∉ dom Ψv) as Hnv by (intros Hu'; apply Hv, dV_inv; eauto).
        rewrite (gren_lookup h Θe u eo.1 kΘ (out_Θ u eo Hnv Hu)). done.
      + destruct (gren h Θe !! o) as [z|] eqn:Ez; [|done].
        apply gren_lookup_inv in Ez as (u & -> & Hu). destruct (out_in_Θ u z Hu) as [eo Heo].
        by rewrite (O_lookup _ _ Heo) in Eo.
  Qed.

  Local Lemma C6 : mproj Ψec = Σc.
  Proof.
    unfold Ψec, Σc. rewrite <-Hpe, gren_kren, <-(mproj_mren h Ψe ke). unfold mproj. apply map_fmap_union.
  Qed.

  Local Lemma C7 : mhop Vu O.
  Proof.
    apply (mhop_ren h Ψv Ψout); [|done]. intros k en (HV' & _)%Vu_lookup. apply V_lookup in HV' as (u & -> & Hu).
    exists u. split_and!; [done|done|]. intros en' Ho. apply O_lookup_held; [|done].
    apply dom_out'. left. by eapply elem_of_dom_2.
  Qed.

  Local Lemma Ψec_E o : (∀ z, Σp !! o ≠ Some z) → Ψec !! o = E !! o.
  Proof.
    intros H. unfold Ψec. destruct (E !! o) as [z|] eqn:Ez; [by apply lookup_union_Some_l|].
    apply lookup_union_None. split; [done|]. apply eq_None_not_Some. intros [z Hz]. by apply (H z).
  Qed.

  Local Lemma C8 : mext N Θc O Ψec.
  Proof.
    intros c en en' Hcc Ho Ho'. apply dom_Θc in Hcc as [(u & -> & Hu)|Hcc].
    - assert (u ∈ dom Ψout) as Hu' by (apply dom_out'; by right).
      apply (O_lookup_held _ _ Hu') in Ho. rewrite <-Hh in Ho'.
      assert (ech u ∈ qa.1) as Hq by apply (Θq u Hu).
      assert (∀ z, Σp !! h (edual u) ≠ Some z) as HnΣ.
      { intros z (Hz & _)%Σp_lookup. apply (proj1 (img_U (edual u) ltac:(by rewrite ech_edual))).
        by eapply elem_of_dom_2. }
      apply (Hext u en en' Hu Ho). apply lookup_union_Some_raw in Ho' as [Ho'|[Hn Ho']].
      + rewrite (Ψec_E _ HnΣ) in Ho'. apply gren_lookup_inv in Ho' as (s & Es & Hs).
        assert (s = edual u) as ->.
        { symmetry. apply inj_q; [by rewrite ech_edual| |done]. apply (Σq s).
          rewrite <-dom_e. by eapply elem_of_dom_2. }
        by apply lookup_union_Some_l.
      + apply gren_lookup_inv in Ho' as (u' & Eu & Hu'').
        assert (u' = edual u) as ->.
        { assert (u' ∈ dom Ψout) as Hd' by (by eapply elem_of_dom_2). apply dom_out' in Hd' as [Hd'|Hd'].
          - exfalso. apply (inj_qa (edual u) u'); [by rewrite ech_edual|apply (dv _ Hd')|done].
          - symmetry. apply inj_q; [by rewrite ech_edual|apply (Θq _ Hd')|done]. }
        apply lookup_union_Some_raw. right. split; [|done].
        rewrite (Ψec_E _ HnΣ) in Hn. apply eq_None_not_Some. intros [z Hz].
        by rewrite (E_lookup _ _ Hz) in Hn.
    - apply dom_Vp in Hcc as [Hv Hpr]. pose proof Hv as (u & -> & Hu)%dV_inv.
      apply elem_of_dom in Hu as [ev Hev].
      assert (u ∈ dom Ψout) as Hu' by (apply dom_out'; left; by eapply elem_of_dom_2).
      apply (O_lookup_held _ _ Hu') in Ho.
      destruct (V_U (h u) ev ltac:(apply V_lookup; eauto)) as [HUo _].
      apply elem_of_dom in Hpr as [ep Hep]. destruct (Hp (h u) ev ep HUo Hep) as [Hmp _].
      destruct Hhop as [_ Hhp]. destruct (Hhp u ev en Hev Ho) as [_ Ht].
      pose proof (out_v u ev en Hev Ho) as E1.
      assert (mpair N en ep) as Hmp' by (eapply mpair_le; [exact E1|exact Ht|exact Hmp]).
      assert (∀ z, E !! edual (h u) ≠ Some z) as HnE.
      { intros z Hz. apply elem_of_dom_2 in Hz. apply E_sep in Hz as (_ & H1 & _). apply H1. by eapply elem_of_dom_2. }
      destruct (decide (edual (h u) ∈ dom V)) as [Hv'|Hv'].
      + assert (Ψec !! edual (h u) = None) as En.
        { unfold Ψec. apply lookup_union_None. split; [apply eq_None_not_Some; intros [z Hz]; by apply (HnE z)|].
          apply eq_None_not_Some. intros [z (_ & _ & Hz)%Σp_lookup]. done. }
        apply lookup_union_Some_raw in Ho' as [Ho'|[_ Ho']]; [by rewrite En in Ho'|].
        apply gren_lookup_inv in Ho' as (u2 & Eu2 & Hu2).
        pose proof Hv' as (u3 & Eu3 & Hu3)%dV_inv.
        assert (u2 = u3) as <-.
        { assert (u3 ∈ dom Ψout) as Hd3 by (apply dom_out'; by left). apply elem_of_dom in Hd3 as [e3 He3].
          apply (ko u2 u3 en' e3 Hu2 He3). congruence. }
        apply elem_of_dom in Hu3 as [ev2 Hev2]. rewrite <-Eu3 in *.
        destruct (V_U (edual (h u)) ev2 ltac:(apply V_lookup; exists u2; split; [congruence|done])) as [HU2 _].
        rewrite Hep in HU2. injection HU2 as <-.
        destruct (Hhp u2 ep en' Hev2 Hu2) as [_ Ht2].
        eapply mpair_le_r; [exact (out_v u2 ep en' Hev2 Hu2)|exact Ht2|exact Hmp'].
      + assert (Σp !! edual (h u) = Some ep) as HΣ.
        { apply Σp_lookup. split_and!; [done| |done]. rewrite edual_edual. done. }
        assert (Ψec !! edual (h u) = Some ep) as Hec.
        { unfold Ψec. apply lookup_union_Some_raw. right. split; [|done].
          apply eq_None_not_Some. intros [z Hz]. by apply (HnE z). }
        apply lookup_union_Some_raw in Ho' as [Ho'|[Hn _]]; [|by rewrite Hec in Hn].
        rewrite Hec in Ho'. injection Ho' as <-. done.
  Qed.

  Local Lemma C9 : mwf O ∧ mwf Ψec.
  Proof.
    split; [by apply mwf_mren|]. unfold Ψec. apply mwf_union; [by apply mwf_mren|].
    intros o en (Hl & _)%Σp_lookup. by apply (Hw o).
  Qed.

  Local Lemma C10 j : Vm κ (Some N) j W O (payload_at m T0 x) (emap h wa).
  Proof. apply Vm_rename; [apply ko|apply HV]. Qed.

  Theorem send_out_offer : ooffer κ N q.1 (SSend (h oa) (emap h wa)) Ψ W Ψ' W ∅.
  Proof.
    split; [done|]. split; [done|].
    exists S0, x, fm, m, T0, S, Vu, Ψrc, Θc, Σc, O, Ψec. split_and!.
    - apply Ψ_oa.
    - done.
    - apply C1.
    - apply C2.
    - apply C3.
    - apply C4.
    - apply C5.
    - apply C6.
    - simpl. split_and!; [apply C7|apply C8|apply C9|apply C9].
    - apply C10.
    - done.
  Qed.
  (** The new invariant. *)
  Local Lemma dA' u : u ∈ dom Ψa' → (u ∈ dom Ψa ∧ (u = oa ∨ u ∈ dom Ψr)) ∨ u ∈ dom Σe.
  Proof.
    unfold Ψa'. rewrite dom_insert_L, dom_union_L, dom_e. intros [Hu|Hu]%elem_of_union; [|apply elem_of_union in Hu as [Hu|Hu]].
    - apply elem_of_singleton in Hu as ->. left. split; [by eapply elem_of_dom_2|by left].
    - left. split; [apply (dr _ Hu)|by right].
    - by right.
  Qed.

  Local Lemma K1 : kinj h Ψa'.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2 E'. apply dA' in H1, H2.
    destruct H1 as [[H1 _]|H1], H2 as [[H2 _]|H2].
    - by apply ka_dom.
    - exfalso. apply (inj_qa u2 u1); [apply (Σq _ H2)|done|done].
    - exfalso. apply (inj_qa u1 u2); [apply (Σq _ H1)|done|done].
    - apply inj_q; [apply (Σq _ H1)|apply (Σq _ H2)|done].
  Qed.

  Local Lemma R_lookup o en : mren h Ψr !! o = Some en → UU !! o = Some en ∧ o ∉ dom V ∧ o ≠ h oa.
  Proof.
    intros (u & -> & Hu)%gren_lookup_inv. destruct (Lr u en Hu) as [Ha Hne].
    split_and!; [by apply A_lookup| |].
    - intros (u' & E' & Hu')%dV_inv. apply ka_dom in E'; [|by eapply elem_of_dom_2|apply (dv _ Hu')].
      subst u'. apply elem_of_dom in Hu' as [z Hz]. by apply (proj1 (map_disjoint_spec Ψv Ψr) Hvr u z en).
    - intros E'. apply Hne. apply ka_dom; [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma A'_lookup o en : mren h Ψa' !! o = Some en ↔
    (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ (mren h Ψr !! o = Some en ∨ E !! o = Some en)).
  Proof.
    assert (kinj h (Ψr ∪ Ψe)) as Hk by (apply (kinj_mono _ Ψa'); [unfold Ψa'; rewrite dom_insert_L; tss|apply K1]).
    unfold Ψa'. rewrite (gren_insert h _ oa newe K1), (gren_union h Ψr Ψe Hk), lookup_insert_Some.
    rewrite lookup_union_Some_raw. split.
    - intros [[<- <-]|[Hne [H|[_ H]]]]; [by left|by right; split; [|left]|by right; split; [|right]].
    - intros [[-> ->]|[Hne [H|H]]]; [by left|right; split; [done|by left]|right; split; [done|right]].
      split; [|done]. apply eq_None_not_Some. intros [z Hz]. apply R_lookup in Hz as [Hz _].
      apply elem_of_dom_2 in Hz. apply elem_of_dom_2 in H. by apply E_sep in H as (_ & ? & _).
  Qed.

  Local Lemma K2 : mren h Ψa' ##ₘ B.
  Proof.
    apply map_disjoint_spec. intros o e1 e2 H1 H2. apply A'_lookup in H1 as [[-> _]|[_ [H1|H1]]].
    - apply gren_lookup with (h := h) in HΨo; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ HΨo H2).
    - apply gren_lookup_inv in H1 as (u & -> & Hu). destruct (Lr u e1 Hu) as [Ha _].
      apply gren_lookup with (h := h) in Ha; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ Ha H2).
    - apply elem_of_dom_2 in H1. apply E_sep in H1 as (_ & H1 & _). apply H1.
      apply elem_of_dom_2 with e2. apply cU_lookup; [done|by right].
  Qed.

  Local Lemma U'_lookup o en : cU h hb Ψa' Ψb !! o = Some en ↔
    (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ ((UU !! o = Some en ∧ o ∉ dom V) ∨ E !! o = Some en)).
  Proof.
    rewrite (cU_lookup _ _ _ _ _ _ K2), A'_lookup. split.
    - intros [[[-> ->]|[Hne [H|H]]]|H]; [by left| |by right; split; [|right]|].
      + right. split; [done|left]. by destruct (R_lookup o en H) as (? & ? & _).
      + right. assert (UU !! o = Some en) as HU by (apply cU_lookup; [done|by right]).
        split; [|left; split; [done|]].
        * intros ->. apply gren_lookup with (h := h) in HΨo; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ HΨo H).
        * intros (u & -> & Hu)%dV_inv. apply elem_of_dom in Hu as [z Hz]. destruct (Lv u z Hz) as [Ha _].
          apply gren_lookup with (h := h) in Ha; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ Ha H).
    - intros [[-> ->]|[Hne [[HU Hv]|HE]]]; [by left; left| |by left; right; split; [|right]].
      apply cU_lookup in HU as [HA|HB]; [|by right|done].
      left. right. split; [done|left]. apply gren_lookup_inv in HA as (u & -> & Hu).
      destruct (La u en Hu ltac:(intros ->; by apply Hne)) as [Hu'|Hu'].
      + exfalso. apply Hv. apply dV_inv. exists u. split; [reflexivity|]. by eapply elem_of_dom_2.
      + by apply gren_lookup; [apply kr|].
  Qed.

  Local Lemma dU' o : o ∈ dom (cU h hb Ψa' Ψb) ↔ (o ∈ dom UU ∧ o ∉ dom V) ∨ o ∈ dom E.
  Proof.
    assert (h oa ∈ dom UU) as Hoa by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    split.
    - intros (en & Hen)%elem_of_dom. apply U'_lookup in Hen as [[-> _]|[_ [[H1 H2]|H1]]].
      + left. split; [done|apply oa_V].
      + left. split; [by eapply elem_of_dom_2|done].
      + right. by eapply elem_of_dom_2.
    - intros [[(en & Hen)%elem_of_dom Hv]|(en & Hen)%elem_of_dom].
      + destruct (decide (o = h oa)) as [->|Hne].
        * apply elem_of_dom_2 with newe. apply U'_lookup. by left.
        * apply elem_of_dom_2 with en. apply U'_lookup. right. split; [done|left; done].
      + apply elem_of_dom_2 with en. apply U'_lookup. right. split; [|by right].
        intros ->. apply (proj1 oa_E). by eapply elem_of_dom_2.
  Qed.

  Local Lemma E_unp o : o ∈ dom E → edual o ∉ dom E.
  Proof.
    intros (s & -> & Hs)%E_dom (s' & E' & Hs')%E_dom. rewrite <-Hh in E'.
    destruct (Σq s Hs) as (H1 & _ & H3). destruct (Σq s' Hs') as (_ & H2' & _).
    assert (edual s = s') as <-.
    { apply inj_q; [by rewrite ech_edual|apply (Σq s' Hs')|done]. }
    done.
  Qed.

  Local Lemma Ψ'_lookup o en : Ψ' !! o = Some en ↔
    (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ ((Ψ !! o = Some en ∧ o ∉ dom V) ∨ E !! o = Some en ∨ Σp !! o = Some en)).
  Proof.
    unfold Ψ', Ψec. rewrite lookup_insert_Some, !lookup_union_Some_raw, Ψrc_lookup. split.
    - intros [[<- <-]|[Hne H]]; [by left|right; split; [done|]].
      destruct H as [(_ & H1 & H2)|[_ [H|[_ H]]]]; [by left|by right; left|by right; right].
    - intros [[-> ->]|[Hne H]]; [by left|right; split; [done|]].
      destruct H as [[H1 H2]|[H|H]]; [by left; split_and!| |].
      + right. split.
        * apply eq_None_not_Some. intros [z (_ & Hz & _)%Ψrc_lookup]. apply Ψ_lookup in Hz as [Hz _].
          apply elem_of_dom_2 in Hz. apply elem_of_dom_2 in H. by apply E_sep in H as (_ & ? & _).
        * by left.
      + right. apply Σp_lookup in H as Hp'. destruct Hp' as (HU & Hv & Hnv). split.
        * apply eq_None_not_Some. intros [z (_ & Hz & _)%Ψrc_lookup]. apply Ψ_lookup in Hz as [_ Hz].
          apply Hz. apply (dV _ Hv).
        * right. split; [|done]. apply eq_None_not_Some. intros [z Hz]. apply elem_of_dom_2 in Hz.
          apply E_sep in Hz as (_ & Hz & _). apply Hz. by eapply elem_of_dom_2.
  Qed.

  Local Lemma K3 : Ψ' = ifilt (cU h hb Ψa' Ψb).
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite ifilt_lookup, U'_lookup, dU', Ψ'_lookup.
    split.
    - intros [[-> ->]|[Hne [[HΨ Hv]|[HE|HΣ]]]].
      + split; [by left|]. intros [[H1 _]|H1]; [by apply oa_unp|by apply (proj2 oa_E)].
      + apply Ψ_lookup in HΨ as [HU Hun]. split; [right; split; [done|left; done]|].
        intros [[H1 _]|H1]; [done|]. apply E_sep in H1 as (_ & _ & H1). rewrite edual_edual in H1.
        apply H1. by eapply elem_of_dom_2.
      + pose proof (elem_of_dom_2 _ _ _ HE) as Hd'. split; [right; split; [done|by right]|].
        intros [[H1 _]|H1]; [apply E_sep in Hd' as (_ & _ & ?); done|by apply (E_unp o)].
      + apply Σp_lookup in HΣ as (HU & Hv & Hnv). split; [right; split; [done|left; done]|].
        intros [[_ H2]|H1]; [done|]. apply E_sep in H1 as (_ & _ & H1). rewrite edual_edual in H1.
        apply H1. by eapply elem_of_dom_2.
    - intros [[[-> ->]|[Hne [[HU Hv]|HE]]] Hn]; [by left| |by right; split; [|right; left]].
      right. split; [done|]. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
      + destruct (decide (edual o ∈ dom V)) as [Hv'|Hv']; [|exfalso; apply Hn; left; done].
        right; right. by apply Σp_lookup.
      + left. split; [by apply Ψ_lookup|done].
  Qed.

  Local Lemma U'_pair o en : cU h hb Ψa' Ψb !! o = Some en → edual o ∈ dom (cU h hb Ψa' Ψb) →
    UU !! o = Some en ∧ o ∉ dom V.
  Proof.
    intros H1 H2. rewrite dU' in H2. apply U'_lookup in H1 as [[-> _]|[_ [H|H]]]; [|done|].
    - exfalso. destruct H2 as [[H2 _]|H2]; [by apply oa_unp|by apply (proj2 oa_E)].
    - exfalso. pose proof (elem_of_dom_2 _ _ _ H) as Hd'. destruct H2 as [[H2 _]|H2].
      + apply E_sep in Hd' as (_ & _ & ?). done.
      + by apply (E_unp o).
  Qed.

  Local Lemma K4 : upair N (cU h hb Ψa' Ψb).
  Proof.
    intros o en en' H1 H2. apply (Hp o).
    - apply (U'_pair o en H1). by eapply elem_of_dom_2.
    - apply (U'_pair (edual o) en' H2). rewrite edual_edual. by eapply elem_of_dom_2.
  Qed.

  Local Lemma K5 : mcap N (cU h hb Ψa' Ψb).
  Proof.
    intros o en H. apply U'_lookup in H as [[-> ->]|[_ [[H _]|H]]].
    - simpl. apply (Hc (h oa) ((S0, x), fm)). by apply A_lookup.
    - by apply (Hc o).
    - apply gren_lookup_inv in H as (s & -> & Hs).
      assert (s ∈ dom Σe) as HsΣ by (rewrite <-dom_e; by eapply elem_of_dom_2).
      destruct (Σq s HsΣ) as (H1 & _ & _). apply elem_of_dom in H1 as [z Hz].
      destruct (out_in_Θ _ _ Hz) as [eo Heo].
      assert ((Ψe ∪ Ψout) !! edual (edual s) = Some en) as Hl by (rewrite edual_edual; by apply lookup_union_Some_l).
      destruct (Hext (edual s) eo en ltac:(by eapply elem_of_dom_2) Heo Hl) as [Ht _].
      by eapply tsum_ok_fle_r.
  Qed.

  Local Lemma K6 : mwf (cU h hb Ψa' Ψb).
  Proof.
    intros o en H. apply U'_lookup in H as [[-> ->]|[_ [[H _]|H]]].
    - simpl. apply fle_refl.
    - by apply (Hw o).
    - by apply (mwf_mren h Ψe Hwe o).
  Qed.

  Local Lemma fchans_w p : p ∈ fends (emap h wa) → ech p ∉ q''.1.
  Proof.
    intros Hp'. rewrite q''_C. intros [_ Hn]%elem_of_difference. apply Hn. apply fchans_elem. eauto.
  Qed.

  Local Lemma K7 o : o ∈ dom (cU h hb Ψa' Ψb) → edual o ∈ dom (cU h hb Ψa' Ψb) →
    ech o ∈ q''.1 ∧ ech o ∉ cimg h qa' ∧ ech o ∉ cimg hb qb.
  Proof.
    intros H1 H2. pose proof H1 as (en & Hen)%elem_of_dom. pose proof H2 as (en' & Hen')%elem_of_dom.
    destruct (U'_pair o en Hen H2) as [HU Hv].
    destruct (U'_pair (edual o) en' Hen' ltac:(by rewrite edual_edual)) as [HU' Hv'].
    destruct (Hcut o ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2)) as (Hq & Hca & Hcb).
    split_and!; [|intros Hc'; apply Hca; unfold cimg in *; rewrite qa'_C in Hc';
      apply elem_of_map in Hc' as (c0 & -> & Hc0); apply elem_of_map_2; tss|done].
    rewrite q''_C. apply elem_of_difference. split; [done|].
    intros (p & Hp' & Ep)%fchans_elem. rewrite fends_w in Hp'. apply elem_of_map in Hp' as (u & -> & Hu).
    apply dom_out' in Hu as [Hu|Hu].
    - destruct (ech_eq o (h u) Ep) as [E'|E'].
      + apply Hv. apply dV_inv. exists u. split; [done|done].
      + apply Hv'. apply dV_inv. exists u. split; [done|done].
    - apply Hca. rewrite Ep. apply img_q, (Θq _ Hu).
  Qed.

  Local Lemma K8 o : o ∈ dom Ψ' → ech o ∉ q''.1.
  Proof.
    assert (q''.1 ⊆ q.1) as Hsub by (rewrite q''_C; tss).
    intros (en & Hen)%elem_of_dom. apply Ψ'_lookup in Hen as [[-> _]|[_ [[HΨ _]|[HE|HΣ]]]].
    - intros H. by apply oa_free, Hsub.
    - intros H. apply (Hf o); [by eapply elem_of_dom_2|by apply Hsub].
    - apply gren_lookup_inv in HE as (s & -> & Hs).
      assert (s ∈ dom Σe) as HsΣ by (rewrite <-dom_e; by eapply elem_of_dom_2).
      destruct (Σq s HsΣ) as (H1 & _ & _). rewrite <-ech_edual, <-Hh. apply fchans_w.
      rewrite fends_w. apply elem_of_map_2. apply dom_out'. by right.
    - apply Σp_lookup in HΣ as (_ & Hv & _). rewrite <-ech_edual. apply fchans_w.
      apply dV_inv in Hv as (u & -> & Hu). rewrite fends_w. apply elem_of_map_2. apply dom_out'. by left.
  Qed.

  Theorem send_out_main : ooffer κ N q.1 (SSend (h oa) (emap h wa)) Ψ W Ψ' W ∅ ∧
    cutinv N h hb Ψa' Ψb Ψ' qa' qb q''.
  Proof.
    split; [apply send_out_offer|]. constructor.
    - apply K1.
    - done.
    - apply K2.
    - apply K3.
    - apply K4.
    - apply K5.
    - apply K6.
    - apply K7.
    - apply K8.
  Qed.

  (** F2: the composite's payload environment is side a's, renamed, and
      an end that joins the composite interface gets its side view. *)
  Theorem send_out_x : ooffer_x κ N q.1 (SSend (h oa) (emap h wa)) Ψ W Ψ' W ∅ O.
  Proof.
    split; [done|]. split; [done|].
    exists S0, x, fm, m, T0, S, Vu, Ψrc, Θc, Σc, Ψec. split_and!.
    - apply Ψ_oa.
    - done.
    - apply C1.
    - apply C2.
    - apply C3.
    - apply C4.
    - apply C5.
    - apply C6.
    - simpl. split_and!; [apply C7|apply C8|apply C9|apply C9].
    - apply C10.
    - done.
  Qed.

  Theorem send_out_join o en : o ∉ dom Ψ → Ψ' !! o = Some en → cU h hb Ψa' Ψb !! o = Some en.
  Proof.
    intros Ho H. apply U'_lookup. unfold Ψ' in H. apply lookup_insert_Some in H as [[<- _]|[Hne H]].
    { exfalso. apply Ho. apply elem_of_dom_2 with ((S0, x), fm). apply Ψ_oa. }
    right. split; [done|]. apply lookup_union_Some_raw in H as [H|[_ H]].
    { exfalso. apply Ho. apply Ψrc_lookup in H as (_ & H & _). by eapply elem_of_dom_2. }
    unfold Ψec in H. apply lookup_union_Some_raw in H as [H|[_ H]]; [by right|].
    apply Σp_lookup in H as (H1 & _ & H3). by left.
  Qed.
End send_out.

(** [cut_send_out_a] at the side's payload environment X. *)
Theorem cut_send_out_a_x κ N ha hb ha' Ψa Ψa' Ψb Ψ W qa qb q qa' q'' i oa wa X :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ X →
  istep q (EvOffer i (SSend (ha' oa) (emap ha' wa))) q'' →
  ∃ Ψ', ooffer_x κ N q.1 (SSend (ha' oa) (emap ha' wa)) Ψ W Ψ' W ∅ (mren ha' X) ∧ cutinv N ha' hb Ψa' Ψb Ψ' qa' qb q'' ∧
    ∀ o en, o ∉ dom Ψ → Ψ' !! o = Some en → cU ha' hb Ψa' Ψb !! o = Some en.
Proof.
  intros Hci Hcs Hha' Hst Hag Ho Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hag Hci) as Hci'.
  assert (csplit ha' hb qa qb q) as Hcs'.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hag. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci' Hcs') as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci' Hcs') as Hsf.
  pose proof Hcs' as (_ & _ & Hrj & _ & _ & _ & HCa & _).
  destruct Hci' as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists. split_and!.
  - eapply (send_out_x κ N ha' hb Ψa Ψb Ψ qa qb q qa' q'' i oa wa W) with (S0 := S0) (m := m) (T0 := T0)
      (Θe := Θe) (Σe := Σe) (Ψout := X) (Ψv := Ψv) (Ψr := Ψr) (Ψe := Ψe); done.
  - eapply (send_out_main κ N ha' hb Ψa Ψb Ψ qa qb q qa' q'' i oa wa W) with (S0 := S0) (m := m) (T0 := T0)
      (Θe := Θe) (Σe := Σe) (Ψout := X) (Ψv := Ψv) (Ψr := Ψr) (Ψe := Ψe); done.
  - intros o en. eapply (send_out_join κ N ha' hb Ψa Ψb Ψ qa qb q qa' q'' i oa wa W) with (S0 := S0) (m := m) (T0 := T0)
      (Θe := Θe) (Σe := Σe) (Ψout := X) (Ψv := Ψv) (Ψr := Ψr) (Ψe := Ψe); done.
Qed.

Theorem cut_send_out_a κ N ha hb ha' Ψa Ψa' Ψb Ψ W qa qb q qa' q'' i oa wa :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
  istep q (EvOffer i (SSend (ha' oa) (emap ha' wa))) q'' →
  ∃ Ψ', ooffer κ N q.1 (SSend (ha' oa) (emap ha' wa)) Ψ W Ψ' W ∅ ∧ cutinv N ha' hb Ψa' Ψb Ψ' qa' qb q''.
Proof.
  intros Hci Hcs Hha' Hst Hag Ho Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hag Hci) as Hci'.
  assert (csplit ha' hb qa qb q) as Hcs'.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hag. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci' Hcs') as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci' Hcs') as Hsf.
  pose proof Hcs' as (_ & _ & Hrj & _ & _ & _ & HCa & _).
  destruct Hci' as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists. eapply (send_out_main κ N ha' hb Ψa Ψb Ψ qa qb q qa' q'' i oa wa W) with (S0 := S0) (m := m) (T0 := T0)
    (Θe := Θe) (Σe := Σe) (Ψout := Ψout); done.
Qed.

(** ** Q-Recv on U, as pure map facts *)
Lemma mrecv_env_lookup (A Bm : menv) o en : dom A ## dom Bm →
  mrecv_env A Bm !! o = Some en ↔
    (A !! o = Some en ∧ edual o ∉ dom Bm) ∨ (Bm !! o = Some en ∧ edual o ∉ dom A ∧ edual o ∉ dom Bm).
Proof.
  intros HAB. unfold mrecv_env. rewrite lookup_union_Some_raw, !map_lookup_filter_Some. simpl. split.
  - intros [H|[_ H]]; [by left|by right].
  - intros [H|H]; [by left|right]. split; [|done]. apply map_lookup_filter_None. left.
    apply eq_None_not_Some. intros [z Hz]. destruct H as (H & _).
    apply (HAB o); by eapply elem_of_dom_2.
Qed.

Lemma recv_U_lookup (A B Bm : menv) o en : A ##ₘ B → dom (A ∪ B) ## dom Bm →
  (mrecv_env A Bm ∪ B) !! o = Some en ↔
    ((A ∪ B) !! o = Some en ∧ (o ∈ dom B ∨ edual o ∉ dom Bm)) ∨
    (Bm !! o = Some en ∧ edual o ∉ dom A ∧ edual o ∉ dom Bm).
Proof.
  intros HAB HR. assert (dom A ## dom Bm) as HR' by (rewrite dom_union_L in HR; tss).
  rewrite lookup_union_Some_raw, (mrecv_env_lookup A Bm o en HR'), lookup_union_Some by done. split.
  - intros [[[H1 H2]|H]|[Hn HB]]; [left; split; [by left|by right]|by right|].
    left. split; [by right|left; by eapply elem_of_dom_2].
  - intros [[[H1|H1] [H2|H2]]|H].
    + exfalso. apply elem_of_dom in H2 as [z Hz]. by apply (proj1 (map_disjoint_spec A B) HAB o en z).
    + left. left. done.
    + right. split; [|done]. apply eq_None_not_Some. intros [z Hz].
      apply (mrecv_env_lookup A Bm o z HR') in Hz as [[Hz _]|[Hz _]].
      * by apply (proj1 (map_disjoint_spec A B) HAB o z en).
      * apply (HR o); [rewrite dom_union_L; apply elem_of_union_r; by eapply elem_of_dom_2|by eapply elem_of_dom_2].
    + right. split; [|done]. apply eq_None_not_Some. intros [z Hz].
      apply (mrecv_env_lookup A Bm o z HR') in Hz as [[Hz _]|[Hz _]].
      * by apply (proj1 (map_disjoint_spec A B) HAB o z en).
      * apply (HR o); [rewrite dom_union_L; apply elem_of_union_r; by eapply elem_of_dom_2|by eapply elem_of_dom_2].
    + left. by right.
Qed.

Lemma recv_U_dom (A B Bm : menv) o : A ##ₘ B → dom (A ∪ B) ## dom Bm →
  o ∈ dom (mrecv_env A Bm ∪ B) ↔
    (o ∈ dom (A ∪ B) ∧ (o ∈ dom B ∨ edual o ∉ dom Bm)) ∨ (o ∈ dom Bm ∧ edual o ∉ dom A ∧ edual o ∉ dom Bm).
Proof.
  intros HAB HR. split.
  - intros (en & Hen)%elem_of_dom. apply (recv_U_lookup A B Bm o en HAB HR) in Hen as [[H1 H2]|(H1 & H2)].
    + left. split; [by eapply elem_of_dom_2|done].
    + right. split; [by eapply elem_of_dom_2|done].
  - intros [[(en & Hen)%elem_of_dom H2]|[(en & Hen)%elem_of_dom H2]]; apply elem_of_dom_2 with en;
      apply (recv_U_lookup A B Bm o en HAB HR); [left|right]; done.
Qed.

Lemma recv_U_iface (A B Bm : menv) : A ##ₘ B → dom (A ∪ B) ## dom Bm →
  ifilt (mrecv_env A Bm ∪ B) = mrecv_env (ifilt (A ∪ B)) Bm.
Proof.
  intros HAB HR. assert (dom (ifilt (A ∪ B)) ## dom Bm) as HR'.
  { intros o Ho1 Ho2. apply ifilt_dom in Ho1 as [Ho1 _]. by apply (HR o). }
  assert (∀ o, o ∈ dom A → o ∈ dom (A ∪ B)) as HA by (intros o; rewrite dom_union_L; tss).
  assert (∀ o, o ∈ dom B → o ∈ dom (A ∪ B)) as HB by (intros o; rewrite dom_union_L; tss).
  assert (∀ o, o ∈ dom (A ∪ B) → o ∉ dom A → o ∈ dom B) as HAB' by (intros o; rewrite dom_union_L; tss).
  assert (∀ o, o ∈ dom B → o ∉ dom A) as HBA.
  { intros o (z1 & Hz1)%elem_of_dom (z2 & Hz2)%elem_of_dom. by apply (proj1 (map_disjoint_spec A B) HAB o z2 z1). }
  assert (∀ o, o ∈ dom (A ∪ B) → o ∉ dom Bm) as HRo by (intros o H1 H2; by apply (HR o)).
  apply map_eq. intros o. apply option_eq. intros en.
  rewrite ifilt_lookup, (recv_U_lookup _ _ _ _ _ HAB HR), (recv_U_dom _ _ _ _ HAB HR).
  rewrite (mrecv_env_lookup _ _ _ _ HR'), ifilt_lookup, ifilt_dom. split.
  - intros [[[HU Hcx]|(H1 & H2 & H3)] Hn].
    + assert (o ∈ dom (A ∪ B)) as Ho by (by eapply elem_of_dom_2).
      left. split; [split; [done|]|].
      * intros Hd'. apply Hn. left. split; [done|]. right. rewrite edual_edual. by apply HRo.
      * intros Hd'. destruct Hcx as [Hcx|Hcx]; [|done]. apply Hn. right. split; [done|].
        rewrite edual_edual. split; [by apply HBA|by apply HRo].
    + right. split_and!; [done| |done]. intros [Hd' _]. apply Hn. left. split; [done|].
      left. apply HAB'; done.
  - intros [[[HU Hn1] Hn2]|(H1 & H2 & H3)].
    + split; [left; split; [done|by right]|]. intros [[Hd' _]|(Hd' & _)]; done.
    + assert (o ∉ dom (A ∪ B)) as Ho by (intros Ho; apply (HR o); [done|by eapply elem_of_dom_2]).
      assert (edual o ∉ dom (A ∪ B)) as Hno by (intros Hd'; apply H2; split; [done|by rewrite edual_edual]).
      split; [right; split_and!; [done|intros Hd'; apply Hno; by apply HA|done]|].
      intros [[Hd' _]|(Hd' & _)]; done.
Qed.

Lemma recv_U_pairs (A B Bm : menv) o : A ##ₘ B → dom (A ∪ B) ## dom Bm →
  o ∈ dom (mrecv_env A Bm ∪ B) → edual o ∈ dom (mrecv_env A Bm ∪ B) →
  (o ∈ dom (A ∪ B) ∧ edual o ∈ dom (A ∪ B)) ∨ (o ∈ dom Bm ∧ edual o ∈ dom B) ∨ (edual o ∈ dom Bm ∧ o ∈ dom B).
Proof.
  intros HAB HR. rewrite !(recv_U_dom _ _ _ _ HAB HR), edual_edual.
  assert (∀ o, o ∈ dom B → o ∈ dom (A ∪ B)) as HB by (intros o'; rewrite dom_union_L; tss).
  assert (∀ o, o ∈ dom (A ∪ B) → o ∉ dom A → o ∈ dom B) as HAB' by (intros o'; rewrite dom_union_L; tss).
  intros [[H1 H2]|(H1 & H2 & H3)] [[H4 H5]|(H4 & H5 & H6)].
  - by left.
  - right; right. split; [done|]. destruct H2 as [H2|H2]; [done|]. done.
  - right; left. split; [done|]. destruct H5 as [H5|H5]; [done|]. done.
  - done.
Qed.

Lemma recv_U_upair N (A B Bm : menv) : A ##ₘ B → dom (A ∪ B) ## dom Bm → upair N (A ∪ B) →
  mrecv_ok N (ifilt (A ∪ B)) Bm →
  (∀ o S y S' y', mproj Bm !! o = Some (S, y) → (mproj (ifilt (A ∪ B)) ∪ mproj Bm) !! edual o = Some (S', y') →
     y' = y‾) →
  upair N (mrecv_env A Bm ∪ B).
Proof.
  intros HAB HR Hpu Hmu Hpt.
  assert (∀ o, o ∈ dom (A ∪ B) → o ∉ dom Bm) as HRo by (intros o H1 H2; by apply (HR o)).
  assert (∀ o, o ∈ dom B → o ∈ dom (A ∪ B)) as HB by (intros o'; rewrite dom_union_L; tss).
  (* an arriving end whose dual end side b holds, with that end *)
  assert (∀ o en en', Bm !! o = Some en → B !! edual o = Some en' → mpair N en en' ∧ en'.1.2 = pt_dual en.1.2) as Hnew.
  { intros o en en' H1 H2.
    assert ((A ∪ B) !! edual o = Some en') as HU by (by apply lookup_union_Some_r).
    assert (ifilt (A ∪ B) !! edual o = Some en') as HI.
    { apply ifilt_lookup. split; [done|]. rewrite edual_edual. intros Hd'. apply (HRo o Hd'). by eapply elem_of_dom_2. }
    split.
    - apply (Hmu o en en' H1). by apply lookup_union_Some_l.
    - destruct en as [[S y] f], en' as [[S' y'] f']. simpl. apply (Hpt o S y S' y').
      + unfold mproj. by rewrite lookup_fmap, H1.
      + unfold mproj. rewrite <-map_fmap_union, lookup_fmap. rewrite (lookup_union_Some_l _ _ _ _ HI). done. }
  intros o en en' H1 H2.
  pose proof (elem_of_dom_2 _ _ _ H1) as D1. pose proof (elem_of_dom_2 _ _ _ H2) as D2.
  destruct (recv_U_pairs A B Bm o HAB HR D1 D2) as [[E1 E2]|[[E1 E2]|[E1 E2]]].
  - apply (recv_U_lookup _ _ _ _ _ HAB HR) in H1 as [[H1 _]|[H1 _]]; [|exfalso; apply (HRo o); [done|by eapply elem_of_dom_2]].
    apply (recv_U_lookup _ _ _ _ _ HAB HR) in H2 as [[H2 _]|[H2 _]]; [|exfalso; apply (HRo (edual o)); [done|by eapply elem_of_dom_2]].
    by apply (Hpu o).
  - apply (recv_U_lookup _ _ _ _ _ HAB HR) in H1 as [[H1 _]|[H1 _]]; [exfalso; apply (HRo o); [by eapply elem_of_dom_2|done]|].
    apply (recv_U_lookup _ _ _ _ _ HAB HR) in H2 as [[H2 _]|[H2 _]]; [|exfalso; apply (HRo (edual o)); [by apply HB|by eapply elem_of_dom_2]].
    apply lookup_union_Some_raw in H2 as [H2|[_ H2]].
    + exfalso. apply elem_of_dom in E2 as [z Hz]. by apply (proj1 (map_disjoint_spec A B) HAB (edual o) en' z).
    + by apply (Hnew o).
  - apply (recv_U_lookup _ _ _ _ _ HAB HR) in H2 as [[H2 _]|[H2 _]]; [exfalso; apply (HRo (edual o)); [by eapply elem_of_dom_2|done]|].
    apply (recv_U_lookup _ _ _ _ _ HAB HR) in H1 as [[H1 _]|[H1 _]]; [|exfalso; apply (HRo o); [by apply HB|by eapply elem_of_dom_2]].
    apply lookup_union_Some_raw in H1 as [H1|[_ H1]].
    + exfalso. apply elem_of_dom in E2 as [z Hz]. by apply (proj1 (map_disjoint_spec A B) HAB o en z).
    + rewrite <-(edual_edual o) in H1. destruct (Hnew (edual o) en' en H2 H1) as [Hmu' Hpt'].
      split; [by apply mpair_sym|]. rewrite Hpt'. by rewrite pt_dual_dual.
Qed.

(** ** A receive of side a from the environment of the composite

    The environment of the composite chose the input Ψin and the world W'.
    Side a reads the same input, pulled back along a left inverse of ha'
    on the received ends. The received value of side a is pulled back
    injectively (R1), and an arriving end whose dual end is an interface
    end of side a is its dual in side a's names too (R2). An arriving end
    whose dual end side b holds makes a new cut pair. *)

Module RecvOut.
Section recv_out.
  Context (κ : ctable) (N : fuel) (h hb : cend → cend) (Ψa Ψb Ψ : menv) (qa qb q qa' : config).
  Context (i : nat) (oa : cend) (wa : expr) (W W' : world).
  Context (Hka : kinj h Ψa) (Hkb : kinj hb Ψb) (Hd : mren h Ψa ##ₘ mren hb Ψb)
    (Hi : Ψ = ifilt (cU h hb Ψa Ψb)) (Hp : upair N (cU h hb Ψa Ψb)) (Hc : mcap N (cU h hb Ψa Ψb))
    (Hw : mwf (cU h hb Ψa Ψb))
    (Hcut : ∀ o, o ∈ dom (cU h hb Ψa Ψb) → edual o ∈ dom (cU h hb Ψa Ψb) →
       ech o ∈ q.1 ∧ ech o ∉ cimg h qa ∧ ech o ∉ cimg hb qb)
    (Hf : ∀ o, o ∈ dom Ψ → ech o ∉ q.1).
  Context (Hh : dcomm h) (HCa : cimg h qa ⊆ q.1) (HCb : cimg hb qb ⊆ q.1).
  Context (Hst : istep qa (EvOffer i (SRecv oa wa)) qa').
  Context (HR1 : cinj h (fchans wa))
    (HR2 : ∀ u a, u ∈ fends wa → a ∈ dom Ψa → h u = edual (h a) → u = edual a).
  Context (Hoa : oa ∈ dom Ψa).
  Context (S0 : sty) (x : point) (fm : fuel * fuel) (m : nat) (T0 : ty) (S : sty) (Ψin : menv).
  Context (HΨo : Ψ !! h oa = Some ((S0, x), fm)) (HS : unfoldS S0 = SSeq (SRcv m T0) S)
    (HCin : set_map ech (dom Ψin) ## q.1)
    (Hrok : recv_ok (mproj (<[h oa := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) (mproj Ψin))
    (Hwin : mwf Ψin) (Hmrok : mrecv_ok N (<[h oa := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ) Ψin)
    (Hcap : ∀ o' en, Ψin !! o' = Some en → fle en.2.2 N)
    (HV : ∀ j, Vm κ (Some N) j W' Ψin (payload_at m T0 x) (emap h wa)).

  Local Notation UU := (cU h hb Ψa Ψb).
  Local Notation B := (mren hb Ψb).
  Local Definition newe : mentry := ((S, pt_shift 1 x), (fm.2, fm.2)).
  Local Definition g : cend → cend := linv h (fends wa).
  Local Definition Ψin_a : menv := mren g Ψin.
  Local Definition Ψa1 : menv := <[oa := newe]> Ψa.
  Local Definition Ψ1 : menv := <[h oa := newe]> Ψ.
  Local Definition Ψa' : menv := mrecv_env Ψa1 Ψin_a.
  Local Definition Ka : gset chan := recv_back (mproj Ψa1) (mproj Ψin_a).

  Local Lemma A_lookup u en : Ψa !! u = Some en → UU !! h u = Some en.
  Proof. intros H. apply cU_lookup; [done|]. left. by apply gren_lookup. Qed.

  Local Lemma Ψ_lookup o en : Ψ !! o = Some en ↔ UU !! o = Some en ∧ edual o ∉ dom UU.
  Proof. rewrite Hi. apply ifilt_lookup. Qed.

  Local Lemma oa_entry : Ψa !! oa = Some ((S0, x), fm).
  Proof.
    apply elem_of_dom in Hoa as [en Hen]. pose proof (A_lookup _ _ Hen) as HU.
    apply Ψ_lookup in HΨo as [HU' _]. rewrite HU in HU'. by injection HU' as ->.
  Qed.

  Local Lemma oa_unp : edual (h oa) ∉ dom UU.
  Proof. by apply Ψ_lookup in HΨo as [_ ?]. Qed.

  Local Lemma qa'_C : qa'.1 = qa.1.
  Proof. rewrite (proj1 (offer_C_eq _ _ _ _ Hst)). simpl. tss. Qed.

  Local Lemma domin : dom Ψin = set_map h (fends wa).
  Proof. rewrite (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))). apply fends_emap. Qed.

  Local Lemma din o : o ∈ dom Ψin ↔ ∃ u, o = h u ∧ u ∈ fends wa.
  Proof. rewrite domin, elem_of_map. done. Qed.

  Local Lemma R1e u u' : u ∈ fends wa → u' ∈ fends wa → h u = h u' → u = u'.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply HR1; [apply fchans_elem; eauto|apply fchans_elem; eauto|]. by rewrite <-!(ech_gch h _ Hh), E'. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hh in E'. by apply (edual_ne (h u)).
  Qed.

  Local Lemma R1d u u' : u ∈ fends wa → u' ∈ fends wa → h u' = edual (h u) → u' = edual u.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply HR1; [apply fchans_elem; eauto|apply fchans_elem; eauto|]. by rewrite <-!(ech_gch h _ Hh), E', ech_edual. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [|done]. exfalso. by apply (edual_ne (h u)).
  Qed.

  Local Lemma g_left u : u ∈ fends wa → g (h u) = u.
  Proof. intros Hu. unfold g. apply linv_left; [|done]. intros o o' H1 H2. by apply R1e. Qed.

  Local Lemma kg : kinj g Ψin.
  Proof.
    intros o1 o2 v1 v2 H1 H2 E'. apply elem_of_dom_2, din in H1 as (u1 & -> & Hu1).
    apply elem_of_dom_2, din in H2 as (u2 & -> & Hu2). rewrite !g_left in E' by done. by subst.
  Qed.

  Local Lemma ina_lookup u en : Ψin_a !! u = Some en ↔ u ∈ fends wa ∧ Ψin !! h u = Some en.
  Proof.
    split.
    - intros (o & -> & Ho)%gren_lookup_inv. pose proof (elem_of_dom_2 _ _ _ Ho) as (u & -> & Hu)%din.
      rewrite g_left by done. done.
    - intros [Hu Ho]. rewrite <-(g_left u Hu). unfold Ψin_a. by apply gren_lookup; [apply kg|].
  Qed.

  Local Lemma dina u : u ∈ dom Ψin_a ↔ u ∈ fends wa.
  Proof.
    split.
    - intros (en & Hen)%elem_of_dom. by apply ina_lookup in Hen as [? _].
    - intros Hu. assert (h u ∈ dom Ψin) as (en & Hen)%elem_of_dom by (apply din; eauto).
      apply elem_of_dom_2 with en. by apply ina_lookup.
  Qed.

  Local Lemma dΨ1 : dom Ψ1 = dom Ψ.
  Proof. unfold Ψ1. rewrite dom_insert_L. apply elem_of_dom_2 in HΨo. tss. Qed.

  Local Lemma dΨa1 : dom Ψa1 = dom Ψa.
  Proof. unfold Ψa1. rewrite dom_insert_L. tss. Qed.

  Local Lemma R_U o : o ∈ dom Ψin → o ∉ dom UU ∧ ech o ∉ q.1.
  Proof.
    intros Ho. assert (ech o ∉ q.1) as Hq by (intros Hq; apply (HCin (ech o)); [by apply elem_of_map_2|done]).
    split; [|done]. intros HU. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
    - by destruct (Hcut o HU Hpr) as (? & _ & _).
    - destruct Hrok as [Hr1 _]. apply (Hr1 o); [by rewrite dom_mproj|].
      rewrite dom_mproj, dom_insert_L. apply elem_of_union_r. apply elem_of_dom in HU as [en Hen].
      apply elem_of_dom_2 with en. by apply Ψ_lookup.
  Qed.

  Local Lemma hu_U u : u ∈ fends wa → h u ∉ dom UU ∧ ech (h u) ∉ q.1.
  Proof. intros Hu. apply R_U, din. eauto. Qed.

  Local Lemma hu_A u : u ∈ fends wa → u ∉ dom Ψa.
  Proof.
    intros Hu (en & Hen)%elem_of_dom. apply (proj1 (hu_U u Hu)). apply elem_of_dom_2 with en. by apply A_lookup.
  Qed.

  Local Lemma oa_w : oa ∉ fends wa.
  Proof. intros H. by apply (hu_A oa H). Qed.

  Local Lemma Ψ1_lookup o en : Ψ1 !! o = Some en ↔ (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ Ψ !! o = Some en).
  Proof. unfold Ψ1. rewrite lookup_insert_Some. naive_solver. Qed.

  Local Lemma Ψa1_lookup u en : Ψa1 !! u = Some en ↔ (u = oa ∧ en = newe) ∨ (u ≠ oa ∧ Ψa !! u = Some en).
  Proof. unfold Ψa1. rewrite lookup_insert_Some. naive_solver. Qed.

  (** The interface end h a of side a is unpaired when its dual arrives. *)
  Local Lemma A1_Ψ1 a en : Ψa1 !! a = Some en → edual a ∈ fends wa → Ψ1 !! h a = Some en.
  Proof.
    intros Ha Hw'. apply Ψ1_lookup. apply Ψa1_lookup in Ha as [[-> ->]|[Hne Ha]]; [by left|].
    right. split.
    - intros E'. apply Hne. exact (Hka _ _ _ _ Ha oa_entry E').
    - apply Ψ_lookup. split; [by apply A_lookup|]. rewrite <-Hh. apply (hu_U _ Hw').
  Qed.

  Local Lemma A1_dom a : a ∈ dom Ψa1 → h a ∈ dom UU.
  Proof. rewrite dΨa1. intros (en & Hen)%elem_of_dom. apply elem_of_dom_2 with en. by apply A_lookup. Qed.
  (** The offer of side a. *)
  Local Lemma SR1 : set_map ech (dom Ψin_a) ## qa.1.
  Proof.
    intros c (u & -> & Hu)%elem_of_map Hq. apply dina in Hu.
    apply (proj2 (hu_U u Hu)). apply HCa. rewrite (ech_gch h u Hh). by apply elem_of_map_2.
  Qed.

  Local Lemma transfer u en : u ∈ fends wa → (Ψa1 ∪ Ψin_a) !! edual u = Some en → (Ψ1 ∪ Ψin) !! edual (h u) = Some en.
  Proof.
    intros Hu H. apply lookup_union_Some_raw in H as [H|[Hn H]].
    - apply lookup_union_Some_l. rewrite <-Hh. apply A1_Ψ1; [done|by rewrite edual_edual].
    - apply ina_lookup in H as [Hu' H]. rewrite Hh in H. apply lookup_union_Some_raw. right. split; [|done].
      apply eq_None_not_Some. intros [z Hz]. destruct Hrok as [Hr1 _].
      apply (Hr1 (edual (h u))); [rewrite dom_mproj; by eapply elem_of_dom_2|].
      rewrite dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma mproj_union_lookup (A1 A2 : menv) o sx : (mproj A1 ∪ mproj A2) !! o = Some sx ↔ ∃ fm', (A1 ∪ A2) !! o = Some (sx, fm').
  Proof. unfold mproj. rewrite <-map_fmap_union. fold (mproj (A1 ∪ A2)). apply lookup_mproj_Some. Qed.

  Local Lemma SR2 : recv_ok (mproj Ψa1) (mproj Ψin_a).
  Proof.
    split.
    - intros u. rewrite !dom_mproj, dina, dΨa1. apply hu_A.
    - intros u S' y S'' y'' H1 H2. apply lookup_mproj_Some in H1 as [f1 H1]. apply ina_lookup in H1 as [Hu H1].
      apply mproj_union_lookup in H2 as [f2 H2]. apply (transfer u _ Hu) in H2.
      destruct Hrok as [_ Hr2]. apply (Hr2 (h u) S' y S'' y'').
      + apply lookup_mproj_Some. eauto.
      + apply mproj_union_lookup. eauto.
  Qed.

  Local Lemma SR3 : mrecv_ok N Ψa1 Ψin_a.
  Proof.
    intros u en en' H1 H2. apply ina_lookup in H1 as [Hu H1]. apply (transfer u _ Hu) in H2.
    by apply (Hmrok (h u)).
  Qed.

  Local Lemma SR4 : mwf Ψin_a ∧ ∀ o' en, Ψin_a !! o' = Some en → fle en.2.2 N.
  Proof.
    split; [by apply mwf_mren|]. intros o' en (Hu & H)%ina_lookup. by apply (Hcap (h o')).
  Qed.

  Local Lemma SR5 j : Vm κ (Some N) j W' Ψin_a (payload_at m T0 x) wa.
  Proof.
    assert (emap g (emap h wa) = wa) as E'.
    { rewrite emap_emap. rewrite <-(emap_id wa) at 2. apply emap_ext_on. intros u Hu. simpl. by apply g_left. }
    rewrite <-E'. apply Vm_rename; [apply kg|apply HV].
  Qed.

  Theorem recv_out_offer : wext W W' → ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka.
  Proof.
    intros HW. split; [done|]. exists S0, x, fm, m, T0, S, Ψin_a. split_and!.
    - apply oa_entry.
    - done.
    - apply SR1.
    - apply SR2.
    - simpl. split_and!; [apply SR4|apply SR3|apply SR4].
    - apply SR5.
    - done.
    - done.
  Qed.
  (** The new invariant. *)
  Context (q'' : config) (Hst' : istep q (EvOffer i (SRecv (h oa) (emap h wa))) q'').

  Local Lemma q''_C : q''.1 = q.1.
  Proof. rewrite (proj1 (offer_C_eq _ _ _ _ Hst')). simpl. tss. Qed.

  Local Lemma ka1 : kinj h Ψa1.
  Proof. unfold Ψa1. by apply kinj_insert_in. Qed.

  Local Lemma dΨa' u : u ∈ dom Ψa' → u ∈ dom Ψa ∨ u ∈ fends wa.
  Proof.
    intros (en & Hen)%elem_of_dom. unfold Ψa' in Hen.
    assert (dom Ψa1 ## dom Ψin_a) as Hdj by (intros u' H1 H2; rewrite dΨa1 in H1; apply dina in H2; by apply (hu_A u')).
    apply (mrecv_env_lookup _ _ _ _ Hdj) in Hen as [[H _]|[H _]].
    - left. rewrite <-dΨa1. by eapply elem_of_dom_2.
    - right. by apply ina_lookup in H as [? _].
  Qed.

  Local Lemma K1r : kinj h Ψa'.
  Proof.
    intros u1 u2 v1 v2 H1 H2 E'. apply elem_of_dom_2, dΨa' in H1, H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    - apply elem_of_dom in H1 as [z1 Hz1], H2 as [z2 Hz2]. by apply (Hka u1 u2 z1 z2).
    - exfalso. apply (proj1 (hu_U u2 H2)). rewrite <-E'. apply elem_of_dom in H1 as [z Hz].
      apply elem_of_dom_2 with z. by apply A_lookup.
    - exfalso. apply (proj1 (hu_U u1 H1)). rewrite E'. apply elem_of_dom in H2 as [z Hz].
      apply elem_of_dom_2 with z. by apply A_lookup.
    - by apply R1e.
  Qed.

  Local Lemma L1 : cU h hb Ψa1 Ψb = <[h oa := newe]> UU ∧ mren h Ψa1 ##ₘ B.
  Proof. destruct (cU_insert_a h hb Ψa Ψb oa newe Hka Hoa Hd) as (E1 & E2 & _). done. Qed.

  Local Lemma L2 : Ψ1 = ifilt (mren h Ψa1 ∪ B).
  Proof.
    fold (cU h hb Ψa1 Ψb). rewrite (proj1 L1). unfold Ψ1. rewrite Hi. symmetry. apply ifilt_insert_unp.
    - apply oa_unp.
    - apply elem_of_dom in Hoa as [en Hen]. apply elem_of_dom_2 with en. by apply A_lookup.
  Qed.

  Local Lemma dU1 : dom (mren h Ψa1 ∪ B) = dom UU.
  Proof.
    fold (cU h hb Ψa1 Ψb). rewrite (proj1 L1), dom_insert_L. apply elem_of_dom in Hoa as [en Hen].
    pose proof (elem_of_dom_2 _ _ _ (A_lookup _ _ Hen)). tss.
  Qed.

  Local Lemma L3 : dom (mren h Ψa1 ∪ B) ## dom Ψin.
  Proof. rewrite dU1. intros o H1 H2. by apply (proj1 (R_U o H2)). Qed.

  Local Lemma dA1 o : o ∈ dom (mren h Ψa1) ↔ ∃ a, o = h a ∧ a ∈ dom Ψa.
  Proof. rewrite (gren_dom h Ψa1 ka1), elem_of_map, dΨa1. done. Qed.

  Local Lemma L4 : mren h Ψa' = mrecv_env (mren h Ψa1) Ψin.
  Proof.
    assert (dom Ψa1 ## dom Ψin_a) as Hdj by (intros u' H1 H2; rewrite dΨa1 in H1; apply dina in H2; by apply (hu_A u')).
    assert (dom (mren h Ψa1) ## dom Ψin) as Hdj'.
    { intros o H1 H2. apply (L3 o); [|done]. rewrite dom_union_L. tss. }
    apply map_eq. intros o. apply option_eq. intros en. rewrite (mrecv_env_lookup _ _ _ _ Hdj'). split.
    - intros (u & -> & Hu)%gren_lookup_inv. unfold Ψa' in Hu.
      apply (mrecv_env_lookup _ _ _ _ Hdj) in Hu as [[H1 H2]|(H1 & H2 & H3)].
      + left. split; [by apply gren_lookup; [apply ka1|]|]. intros (u' & E' & Hu')%din.
        assert (u ∈ dom Ψa) as Hua by (rewrite <-dΨa1; by eapply elem_of_dom_2).
        apply H2. apply dina. rewrite <-(HR2 u' u Hu' Hua); [done|by rewrite <-E'].
      + apply ina_lookup in H1 as [Hu H1]. right. split_and!; [done| |].
        * intros (a & E' & Ha)%dA1. apply H2. rewrite dΨa1.
          assert (h u = edual (h a)) as E'' by (by rewrite <-E', edual_edual).
          rewrite (HR2 u a Hu Ha E''), edual_edual. done.
        * intros (u' & E' & Hu')%din. apply H3. apply dina. rewrite <-(R1d u u'); [done|done|done|by rewrite <-E'].
    - intros [[H1 H2]|(H1 & H2 & H3)].
      + apply gren_lookup_inv in H1 as (a & -> & Ha). apply gren_lookup; [apply K1r|].
        apply (mrecv_env_lookup _ _ _ _ Hdj). left. split; [done|]. intros Hda. apply dina in Hda.
        apply H2. rewrite <-Hh. apply din. eauto.
      + pose proof (elem_of_dom_2 _ _ _ H1) as (u & -> & Hu)%din. apply gren_lookup; [apply K1r|].
        apply (mrecv_env_lookup _ _ _ _ Hdj). right. split_and!.
        * by apply ina_lookup.
        * intros Hd'. apply H2. rewrite <-Hh. apply dA1. exists (edual u). split; [done|by rewrite <-dΨa1].
        * intros Hd'. apply dina in Hd'. apply H3. rewrite <-Hh. apply din. eauto.
  Qed.

  Local Lemma recv_disj (A Bx Bm : menv) : A ##ₘ Bx → dom Bx ## dom Bm → dom A ## dom Bm → mrecv_env A Bm ##ₘ Bx.
  Proof.
    intros H1 H2 H3. apply map_disjoint_spec. intros o z1 z2 Hz1 Hz2.
    apply (mrecv_env_lookup _ _ _ _ H3) in Hz1 as [[Hz1 _]|[Hz1 _]].
    - by apply (proj1 (map_disjoint_spec _ _) H1 o z1 z2).
    - apply (H2 o); by eapply elem_of_dom_2.
  Qed.

  Local Lemma Ka_inv c : c ∈ Ka → ∃ u, c = ech u ∧ u ∈ fends wa ∧ (edual u ∈ dom Ψa ∨ edual u ∈ fends wa).
  Proof.
    unfold Ka, recv_back. intros (u & -> & Hu)%elem_of_map. apply elem_of_filter in Hu as [Hcf Hu].
    rewrite !dom_mproj, dina in Hu. rewrite !dom_mproj, dΨa1, dina in Hcf. exists u. done.
  Qed.

  Local Lemma K_in o : o ∈ dom Ψin → edual o ∈ dom Ψ1 → ech o ∈ recv_back (mproj Ψ1) (mproj Ψin).
  Proof.
    intros H1 H2. unfold recv_back. apply elem_of_map_2. apply elem_of_filter. rewrite !dom_mproj. split; [by left|done].
  Qed.

  Local Lemma K_inv c : c ∈ recv_back (mproj Ψ1) (mproj Ψin) → ∃ p, c = ech p ∧ p ∈ dom Ψin ∧ (edual p ∈ dom Ψ1 ∨ edual p ∈ dom Ψin).
  Proof.
    unfold recv_back. intros (p & -> & Hp')%elem_of_map. apply elem_of_filter in Hp' as [Hcf Hp'].
    rewrite !dom_mproj in Hp', Hcf. rewrite ?dom_mproj in Hcf. exists p. split_and!; done.
  Qed.

  Local Lemma cimg_qa'' c : c ∈ cimg h (qa'.1 ∪ Ka, qa'.2) → c ∈ cimg h qa ∨ ∃ u, c = ech (h u) ∧ u ∈ fends wa ∧ (edual u ∈ dom Ψa ∨ edual u ∈ fends wa).
  Proof.
    unfold cimg. simpl. rewrite qa'_C. intros (c0 & -> & Hc0)%elem_of_map. apply elem_of_union in Hc0 as [Hc0|Hc0].
    - left. by apply elem_of_map_2.
    - right. destruct (Ka_inv c0 Hc0) as (u & -> & Hu & Hd'). exists u. split; [|done]. by rewrite (ech_gch h u Hh).
  Qed.

  Local Lemma dΨ1_U o : o ∈ dom Ψ1 → o ∈ dom UU.
  Proof. rewrite dΨ1. intros (en & Hen)%elem_of_dom. apply Ψ_lookup in Hen as [Hen _]. by eapply elem_of_dom_2. Qed.

  Local Lemma B_Ψ1 o : o ∈ dom B → edual o ∉ dom UU → o ∈ dom Ψ1.
  Proof.
    intros (en & Hen)%elem_of_dom Hn. rewrite dΨ1. apply elem_of_dom_2 with en. apply Ψ_lookup. split; [|done].
    apply cU_lookup; [done|by right].
  Qed.

  Local Lemma newcut o : o ∈ dom Ψin → edual o ∈ dom B →
    ech o ∈ q''.1 ∪ recv_back (mproj Ψ1) (mproj Ψin) ∧ ech o ∉ cimg h (qa'.1 ∪ Ka, qa'.2) ∧ ech o ∉ cimg hb qb.
  Proof.
    intros E1 E2. assert (dom B ⊆ dom UU) as HBU by (unfold cU; rewrite dom_union_L; tss).
    assert (edual o ∈ dom Ψ1) as HΨ1.
    { apply B_Ψ1; [done|]. rewrite edual_edual. intros HU. by apply (proj1 (R_U o E1)). }
    split_and!.
    - apply elem_of_union_r. by apply K_in.
    - intros [Hc'|(u & Eu & Hu & Hdu)]%cimg_qa''; [apply (proj2 (R_U o E1)); by apply HCa|].
      destruct (ech_eq o (h u) Eu) as [E'|E'].
      + destruct Hdu as [Hdu|Hdu].
        * apply elem_of_dom in Hdu as [z Hz]. apply elem_of_dom in E2 as [z' Hz'].
          apply (proj1 (map_disjoint_spec _ _) Hd (edual o) z z'); [|done]. rewrite <-E', <-Hh. by apply gren_lookup.
        * apply (proj1 (R_U (edual o) ltac:(rewrite <-E', <-Hh; apply din; eauto))). by apply HBU.
      + apply (proj1 (hu_U u Hu)). rewrite E'. by apply HBU.
    - intros Hc'. apply (proj2 (R_U o E1)). by apply HCb.
  Qed.

  Local Lemma newfree o : o ∈ dom (mrecv_env Ψ1 Ψin) → ech o ∉ q''.1 ∪ recv_back (mproj Ψ1) (mproj Ψin).
  Proof.
    assert (dom Ψ1 ## dom Ψin) as Hdj.
    { intros o' H1 H2. destruct Hrok as [Hr1 _]. apply (Hr1 o'); by rewrite dom_mproj. }
    intros (en & Hen)%elem_of_dom. rewrite q''_C.
    apply (mrecv_env_lookup _ _ _ _ Hdj) in Hen as [[H1 H2]|(H1 & H2 & H3)];
      apply not_elem_of_union; split.
    - apply Hf. rewrite <-dΨ1. by eapply elem_of_dom_2.
    - intros (p & Ep & Hp' & _)%K_inv. destruct (ech_eq o p Ep) as [-> | ->].
      + apply (Hdj o); [by eapply elem_of_dom_2|done].
      + done.
    - apply (R_U o). by eapply elem_of_dom_2.
    - intros (p & Ep & Hp' & Hdp)%K_inv. destruct (ech_eq o p Ep) as [-> | ->].
      + by destruct Hdp.
      + done.
  Qed.

  Theorem recv_out_inv : cutinv N h hb Ψa' Ψb (mrecv_env Ψ1 Ψin) (qa'.1 ∪ Ka, qa'.2) qb
    (q''.1 ∪ recv_back (mproj Ψ1) (mproj Ψin), q''.2).
  Proof.
    destruct L1 as [EU1 Hd1].
    assert (cU h hb Ψa' Ψb = mrecv_env (mren h Ψa1) Ψin ∪ B) as EU' by (unfold cU; by rewrite L4).
    constructor.
    - apply K1r.
    - done.
    - rewrite L4. apply recv_disj; [done| |].
      + intros o H1 H2. apply (L3 o); [rewrite dom_union_L; tss|done].
      + intros o H1 H2. apply (L3 o); [rewrite dom_union_L; tss|done].
    - rewrite EU', recv_U_iface; [|done|apply L3]. by rewrite <-L2.
    - rewrite EU'. apply recv_U_upair; [done|apply L3| |rewrite <-L2; done|].
      + fold (cU h hb Ψa1 Ψb). rewrite EU1. intros o en en' H1 H2.
        apply lookup_insert_Some in H1 as [[<- <-]|[Hne1 H1]].
        * exfalso. apply oa_unp. rewrite lookup_insert_ne in H2 by (apply not_eq_sym, edual_ne). by eapply elem_of_dom_2.
        * apply lookup_insert_Some in H2 as [[E' <-]|[Hne2 H2]]; [|by apply (Hp o)].
          exfalso. apply oa_unp. rewrite E', edual_edual. by eapply elem_of_dom_2.
      + intros o S' y S'' y'' H1 H2. rewrite <-L2 in H2. destruct Hrok as [_ Hr2].
        by destruct (Hr2 o S' y S'' y'' H1 H2) as [? _].
    - rewrite EU'. intros o en H. apply (recv_U_lookup _ _ _ _ _ Hd1 L3) in H as [[H _]|[H _]]; [|by apply (Hcap o)].
      fold (cU h hb Ψa1 Ψb) in H. rewrite EU1 in H. apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [|by apply (Hc o)].
      simpl. apply (Hc (h oa) ((S0, x), fm)). apply A_lookup, oa_entry.
    - rewrite EU'. intros o en H. apply (recv_U_lookup _ _ _ _ _ Hd1 L3) in H as [[H _]|[H _]]; [|by apply (Hwin o)].
      fold (cU h hb Ψa1 Ψb) in H. rewrite EU1 in H. apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [|by apply (Hw o)].
      simpl. apply fle_refl.
    - rewrite EU'. intros o H1 H2. simpl.
      destruct (recv_U_pairs _ _ _ o Hd1 L3 H1 H2) as [[E1 E2]|[[E1 E2]|[E1 E2]]].
      + rewrite dU1 in E1, E2. destruct (Hcut o E1 E2) as (Hq & Hca & Hcb). rewrite q''_C. split_and!; [tss| |done].
        intros [Hc'|(u & Eu & Hu & _)]%cimg_qa''; [done|].
        destruct (ech_eq o (h u) Eu) as [E'|E']; apply (proj1 (hu_U u Hu)); rewrite E'; done.
      + by apply newcut.
      + rewrite <-ech_edual. apply newcut; [done|by rewrite edual_edual].
    - intros o Ho. by apply newfree.
  Qed.

  (** F2: side a receives the composite's arriving entries, renamed. *)
  Theorem recv_out_x : wext W W' → ooffer_x κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka Ψin_a.
  Proof.
    intros HW. split; [done|]. exists S0, x, fm, m, T0, S. split_and!.
    - apply oa_entry.
    - done.
    - apply SR1.
    - apply SR2.
    - simpl. split_and!; [apply SR4|apply SR3|apply SR4].
    - apply SR5.
    - done.
    - done.
  Qed.

  Theorem recv_out_flow : (∀ u en, Ψin_a !! u = Some en → Ψin !! h u = Some en) ∧
    (∀ o en, Ψin !! o = Some en → ∃ u, h u = o ∧ Ψin_a !! u = Some en).
  Proof.
    split.
    - intros u en H. by apply ina_lookup in H as [_ H].
    - intros o en H. pose proof (elem_of_dom_2 _ _ _ H) as (u & -> & Hu)%din.
      exists u. split; [done|]. by apply ina_lookup.
  Qed.
End recv_out.
End RecvOut.

Theorem cut_recv_out_a_x κ N ha hb ha' Ψa Ψb Ψ Ψ' W W' K qa qb q qa' q'' i oa wa X :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa (EvOffer i (SRecv oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  oa ∈ dom Ψa →
  cinj ha' (fchans wa) →
  (∀ u a, u ∈ fends wa → a ∈ dom Ψa → ha' u = edual (ha' a) → u = edual a) →
  istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
  ooffer_x κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K X →
  ∃ Ψa' Ka Xa, ooffer_x κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka Xa ∧
    cutinv N ha' hb Ψa' Ψb Ψ' (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2) ∧
    (∀ u en, Xa !! u = Some en → X !! ha' u = Some en) ∧ (∀ o en, X !! o = Some en → ∃ u, ha' u = o ∧ Xa !! u = Some en).
Proof.
  intros Hci Hcs Hha' Hst Hag Hoa HR1 HR2 Hst' Ho.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hag Hci) as Hci'.
  assert (csplit ha' hb qa qb q) as Hcs'.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hag. by apply elem_of_union_l. }
  pose proof Hcs' as (_ & _ & _ & _ & _ & _ & HCa & HCb & _).
  destruct Hci' as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (HW & S0 & x & fm & m & T0 & S & HΨo & HS & HCin & Hrok & (Hwin & Hmrok & Hcap) & HV & -> & ->).
  eexists _, _, _. split_and!.
  - eapply RecvOut.recv_out_x; eauto.
  - eapply RecvOut.recv_out_inv; eauto.
  - eapply RecvOut.recv_out_flow; eauto.
  - eapply RecvOut.recv_out_flow; eauto.
Qed.


Theorem cut_recv_out_a κ N ha hb ha' Ψa Ψb Ψ Ψ' W W' K qa qb q qa' q'' i oa wa :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' →
  istep qa (EvOffer i (SRecv oa wa)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  oa ∈ dom Ψa →
  cinj ha' (fchans wa) →
  (∀ u a, u ∈ fends wa → a ∈ dom Ψa → ha' u = edual (ha' a) → u = edual a) →
  istep q (EvOffer i (SRecv (ha' oa) (emap ha' wa))) q'' →
  ooffer κ N q.1 (SRecv (ha' oa) (emap ha' wa)) Ψ W Ψ' W' K →
  ∃ Ψa' Ka, ooffer κ N qa.1 (SRecv oa wa) Ψa W Ψa' W' Ka ∧
    cutinv N ha' hb Ψa' Ψb Ψ' (qa'.1 ∪ Ka, qa'.2) qb (q''.1 ∪ K, q''.2).
Proof.
  intros Hci Hcs Hha' Hst Hag Hoa HR1 HR2 Hst' Ho.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hag Hci) as Hci'.
  assert (csplit ha' hb qa qb q) as Hcs'.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hag. by apply elem_of_union_l. }
  pose proof Hcs' as (_ & _ & _ & _ & _ & _ & HCa & HCb & _).
  destruct Hci' as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (HW & S0 & x & fm & m & T0 & S & Ψin & HΨo & HS & HCin & Hrok & (Hwin & Hmrok & Hcap) & HV & -> & ->).
  eexists _, _. split.
  - eapply RecvOut.recv_out_offer; eauto.
  - eapply RecvOut.recv_out_inv; eauto.
Qed.

(** ** The composite interface above the side view

    A message across the cut moves an end of the composite interface from
    one side to the other at the view of the payload, which may lie below
    the composite's view (a hop lowers counters and tickets, Q-Send). The
    composite interface does not change at that τ step. So along a run the
    composite interface Ψ is only above the interface ifilt U that the
    sides see ([mle], relation/MPClosure.v), and the run invariant is
    [cutinv … Ψs …] for some Ψs with [mle Ψs Ψ]. The steps of the composite
    lift along mle: a τ step ([ctau_mle]), an offer chosen by the
    environment ([ooffer_mle_down]) and a send chosen by the composite
    policy from the side's ([ooffer_mle_up_send]). *)

Lemma mlinked_uniq C C' Ψ Ψ' ev o o' : mlinked C Ψ ev o → mlinked C' Ψ' ev o' → o = o'.
Proof. intros (i & c & -> & _) (i' & c' & E & _). by injection E. Qed.

Lemma ctau_mle N C ev Ψs Ψ Ψs' : mle Ψs Ψ → ctau (Some N) C ev Ψs Ψs' →
  ∃ Ψ', ctau (Some N) C ev Ψ Ψ' ∧ mle Ψs' Ψ'.
Proof.
  intros Hle [[Hm1 Hm2] Hh]. pose proof (mle_dom _ _ Hle) as Ed.
  assert (∀ o, mlinked C Ψ ev o ↔ mlinked C Ψs ev o) as El by (intros o; unfold mlinked; by rewrite Ed).
  assert (mheld C Ψ ev) as Hh'.
  { intros i c o E Hc. destruct (Hh i c o E Hc) as [H|H]; [left; by rewrite <-Ed|by right]. }
  destruct (mlinked_dec C Ψs ev) as [[o Ho]|Hno].
  - destruct (Hm1 o Ho) as (en & en' & Hen & Hfit & ->). destruct (mle_lookup _ _ _ _ Hle Hen) as (enC & HenC & Heq).
    exists (<[o := en']> Ψ). split; [split; [split|done]|].
    + intros o' Ho'. rewrite <-(mlinked_uniq _ _ _ _ _ _ _ Ho Ho'). exists enC, en'.
      split_and!; [done|by eapply mixfit_mle|done].
    + intros Hn. exfalso. apply (Hn o). by apply El.
    + apply mle_insert; [done|apply eleq_refl].
  - exists Ψ. split; [split; [split|done]|].
    + intros o Ho. exfalso. apply (Hno o). by apply El.
    + done.
    + by rewrite (Hm2 Hno).
Qed.

Lemma mrecv_ok_mle N (A A' Ψin : menv) : mle A A' → mrecv_ok N A' Ψin → mrecv_ok N A Ψin.
Proof.
  intros Hle Hm o en en' H1 H2.
  destruct (mle_lookup _ _ _ _ (mle_union _ _ _ _ Hle (mle_refl Ψin)) H2) as (en'' & H2' & (E1 & _ & E3)).
  eapply mpair_le_r; [exact E1|exact E3|]. by apply (Hm o).
Qed.

Lemma ooffer_mle_down κ N C σ Ψs Ψ W Ψ' W' K : (∀ o v, σ ≠ SSend o v) → mle Ψs Ψ →
  ooffer κ N C σ Ψ W Ψ' W' K → ∃ Ψs', ooffer κ N C σ Ψs W Ψs' W' K ∧ mle Ψs' Ψ'.
Proof.
  intros Hns Hle Ho. destruct σ as [o v|o v|o|o b|o b|os]; [by destruct (Hns o v)|..]; simpl in Ho.
  - destruct Ho as (HW & S0 & x & fm & m & U & S & Ψin & HΨ & HS & HC & Hrok & (Hwin & Hm & Hcap) & HV & -> & ->).
    destruct (mle_lookup_r _ _ _ _ Hle HΨ) as ([[S0' x'] fmS] & HΨs & (E1 & E2 & E3)). simpl in E1, E2, E3.
    injection E1 as -> ->.
    assert (mle (<[o := ((S, pt_shift 1 x), (fmS.2, fmS.2))]> Ψs) (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) as Hle1.
    { apply mle_insert; [done|]. split_and!; [done|done|done]. }
    pose proof (mle_mproj _ _ Hle1) as Ep.
    exists (mrecv_env (<[o := ((S, pt_shift 1 x), (fmS.2, fmS.2))]> Ψs) Ψin). split.
    + split; [done|]. exists S0, x, fmS, m, U, S, Ψin. rewrite Ep. split_and!; try done.
      simpl. split_and!; [done|by eapply mrecv_ok_mle|done].
    + by apply mle_mrecv_env.
  - destruct Ho as (-> & -> & S0 & x & fm & HΨ & HS & ->).
    destruct (mle_lookup_r _ _ _ _ Hle HΨ) as ([[S0' x'] fmS] & HΨs & (E1 & _ & _)). simpl in E1. injection E1 as -> ->.
    exists (delete o Ψs). split; [split; [done|]; split; [done|]; by exists S0, x, fmS|by apply mle_delete].
  - destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨ & HS & ->).
    destruct (mle_lookup_r _ _ _ _ Hle HΨ) as ([[S0' x'] fmS] & HΨs & (E1 & _ & E3)). simpl in E1, E3. injection E1 as -> ->.
    exists (<[o := ((bsel b S1 S2, sel_pt x b), (fmS.2, fmS.2))]> Ψs). split.
    + split; [done|]. split; [done|]. by exists S0, x, fmS, S1, S2.
    + apply mle_insert; [done|]. split_and!; [done|done|done].
  - destruct Ho as (-> & -> & S0 & x & fm & S1 & S2 & HΨ & HS & ->).
    destruct (mle_lookup_r _ _ _ _ Hle HΨ) as ([[S0' x'] fmS] & HΨs & (E1 & _ & E3)). simpl in E1, E3. injection E1 as -> ->.
    exists (<[o := ((bsel b S1 S2, bra_pt x b), (fmS.2, fmS.2))]> Ψs). split.
    + split; [done|]. split; [done|]. by exists S0, x, fmS, S1, S2.
    + apply mle_insert; [done|]. split_and!; [done|done|done].
  - destruct Ho as (-> & -> & o1 & o2 & S1 & S2 & x & fm1 & fm2 & Eos & Hne & H1 & H2 & ->).
    destruct (mle_lookup_r _ _ _ _ Hle H1) as ([[S1' x1] f1] & H1s & (E1 & _ & _)). simpl in E1. injection E1 as -> ->.
    destruct (mle_lookup_r _ _ _ _ Hle H2) as ([[S2' x2] f2] & H2s & (E2 & _ & _)). simpl in E2. injection E2 as -> ->.
    exists (delete o1 (delete o2 Ψs)). split.
    + split; [done|]. split; [done|]. by exists o1, o2, S1, S2, x, f1, f2.
    + by apply mle_delete, mle_delete.
Qed.

Lemma ooffer_mle_up_send κ N C o w Ψs Ψ W Ψs' : mle Ψs Ψ →
  ooffer κ N C (SSend o w) Ψs W Ψs' W ∅ → ∃ Ψ', ooffer κ N C (SSend o w) Ψ W Ψ' W ∅ ∧ mle Ψs' Ψ'.
Proof.
  intros Hle (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & HΨ & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  destruct (mle_lookup _ _ _ _ Hle HΨ) as ([[S0' x'] fmC] & HΨC & (E1 & E2 & E3)). simpl in E1, E2, E3.
  injection E1 as <- <-.
  destruct (mle_split _ _ Ψv Ψr (mle_delete _ _ o Hle) Hdel Hvr) as (Ψv' & Ψr' & Hdel' & Hvr' & Hlv & Hlr).
  exists (<[o := ((S, pt_shift 1 x), (fmC.2, fmC.2))]> (Ψr' ∪ Ψe)). split.
  - split; [done|]. split; [done|].
    exists S0, x, fmC, m, U, S, Ψv', Ψr', Θe, Σe, Ψout, Ψe. split_and!; try done.
    + by rewrite <-(mle_mproj _ _ Hle).
    + by rewrite <-(mle_mproj _ _ Hlv).
    + simpl. split_and!; [by eapply mhop_mle|done|done|done].
  - apply mle_insert; [apply mle_union; [done|apply mle_refl]|]. split_and!; [done|done|done].
Qed.

(** The same at the payload environment X; outside the old interface the
    two interfaces after the send agree. *)
Lemma ooffer_x_mle_up_send κ N C o w Ψs Ψ W Ψs' X : mle Ψs Ψ →
  ooffer_x κ N C (SSend o w) Ψs W Ψs' W ∅ X → ∃ Ψ', ooffer_x κ N C (SSend o w) Ψ W Ψ' W ∅ X ∧ mle Ψs' Ψ' ∧
    ∀ y, y ∉ dom Ψ → Ψ' !! y = Ψs' !! y.
Proof.
  intros Hle (_ & _ & S0 & x & fm & m & U & S & Ψv & Ψr & Θe & Σe & Ψe & HΨ & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  destruct (mle_lookup _ _ _ _ Hle HΨ) as ([[S0' x'] fmC] & HΨC & (E1 & E2 & E3)). simpl in E1, E2, E3.
  injection E1 as <- <-.
  destruct (mle_split _ _ Ψv Ψr (mle_delete _ _ o Hle) Hdel Hvr) as (Ψv' & Ψr' & Hdel' & Hvr' & Hlv & Hlr).
  exists (<[o := ((S, pt_shift 1 x), (fmC.2, fmC.2))]> (Ψr' ∪ Ψe)). split_and!.
  - split; [done|]. split; [done|].
    exists S0, x, fmC, m, U, S, Ψv', Ψr', Θe, Σe, Ψe. split_and!; try done.
    + by rewrite <-(mle_mproj _ _ Hle).
    + by rewrite <-(mle_mproj _ _ Hlv).
    + simpl. split_and!; [by eapply mhop_mle|done|done|done].
  - apply mle_insert; [apply mle_union; [done|apply mle_refl]|]. split_and!; [done|done|done].
  - intros y Hy. assert (y ≠ o) as Hne by (intros ->; apply Hy; by eapply elem_of_dom_2).
    rewrite !lookup_insert_ne by done.
    assert (y ∉ dom Ψr') as Hr'.
    { intros Hr. apply Hy. assert (y ∈ dom (delete o Ψ)) as Hd by (rewrite Hdel', dom_union_L; tss).
      rewrite dom_delete_L in Hd. tss. }
    assert (y ∉ dom Ψr) as Hr.
    { intros Hr. apply Hr'. by rewrite <-(mle_dom _ _ Hlr). }
    rewrite !lookup_union_r; [done| |]; by apply not_elem_of_dom.
Qed.

(** [ooffer_mle_down] for a receive at the arriving entries X. *)
Lemma ooffer_x_mle_down_recv κ N C o w Ψs Ψ W Ψ' W' K X : mle Ψs Ψ →
  ooffer_x κ N C (SRecv o w) Ψ W Ψ' W' K X → ∃ Ψs', ooffer_x κ N C (SRecv o w) Ψs W Ψs' W' K X ∧ mle Ψs' Ψ'.
Proof.
  intros Hle Ho. destruct (ooffer_mle_down κ N C (SRecv o w) Ψs Ψ W Ψ' W' K ltac:(intros ? ? ?; discriminate) Hle
    (ooffer_x_ooffer κ N C _ _ _ _ _ _ X Ho)) as (Ψs' & _ & Hle').
  destruct Ho as (HW & S0 & x & fm & m & U & S & HΨ & HS & HC & Hrok & (Hwin & Hm & Hcap) & HV & -> & ->).
  destruct (mle_lookup_r _ _ _ _ Hle HΨ) as ([[S0' x'] fmS] & HΨs & (E1 & E2 & E3)). simpl in E1, E2, E3.
  injection E1 as -> ->.
  assert (mle (<[o := ((S, pt_shift 1 x), (fmS.2, fmS.2))]> Ψs) (<[o := ((S, pt_shift 1 x), (fm.2, fm.2))]> Ψ)) as Hle1.
  { apply mle_insert; [done|]. split_and!; [done|done|done]. }
  pose proof (mle_mproj _ _ Hle1) as Ep.
  exists (mrecv_env (<[o := ((S, pt_shift 1 x), (fmS.2, fmS.2))]> Ψs) X). split.
  - split; [done|]. exists S0, x, fmS, m, U, S. rewrite Ep. split_and!; try done.
    simpl. split_and!; [done|by eapply mrecv_ok_mle|done].
  - by apply mle_mrecv_env.
Qed.

(** ** A message across the cut

    Side a sends on oa (its send choice), side b receives on ob with
    hb ob = (ha' oa)‾, a cut pair of U. Side b reads the payload views of
    side a in its own names (Ψin_b, the pulled back mren ha' Ψout). The
    composite interface stays, and the side view of it can only drop: a
    moved end of the composite interface reaches side b at its payload
    view ([mle], see [ctau_mle] below). A moved restricted end of side a
    whose dual end stays makes a new cut pair, as does a moved paired end
    whose dual end side a keeps; a moved end whose dual end side b holds
    (or that arrives with its dual end) becomes restricted at side b. *)

Module CrossMsg.
Section cross.
  Context (κ : ctable) (N : fuel) (h hb : cend → cend) (Ψa Ψb Ψ : menv) (qa qb q qa' qb' q'' : config).
  Context (i j : nat) (oa ob : cend) (wa wb : expr) (W : world).
  Context (Hka : kinj h Ψa) (Hkb : kinj hb Ψb) (Hd : mren h Ψa ##ₘ mren hb Ψb)
    (Hi : Ψ = ifilt (cU h hb Ψa Ψb)) (Hp : upair N (cU h hb Ψa Ψb)) (Hc : mcap N (cU h hb Ψa Ψb))
    (Hw : mwf (cU h hb Ψa Ψb))
    (Hcut : ∀ o, o ∈ dom (cU h hb Ψa Ψb) → edual o ∈ dom (cU h hb Ψa Ψb) →
       ech o ∈ q.1 ∧ ech o ∉ cimg h qa ∧ ech o ∉ cimg hb qb)
    (Hf : ∀ o, o ∈ dom Ψ → ech o ∉ q.1).
  Context (Hh : dcomm h) (Hrj : rinj h qa) (HCa : cimg h qa ⊆ q.1)
    (HrX : rinjX h qa (chans_of (mproj Ψa))) (Hsf : chans_of (mproj Ψa) ## qa.1).
  Context (Hhb : dcomm hb) (HCb : cimg hb qb ⊆ q.1) (Hab : cimg h qa ## cimg hb qb).
  Context (Hst : istep qa (EvOffer i (SSend oa wa)) qa') (Hstb : istep qb (EvOffer j (SRecv ob wb)) qb')
    (Hst' : istep q (EvSync i j (SSend (h oa) (emap h wa))) q'').
  Context (Hob : hb ob = edual (h oa)) (Hwv : emap hb wb = emap h wa).
  Context (HR1 : cinj hb (fchans wb))
    (HR2 : ∀ u b, u ∈ fends wb → b ∈ dom Ψb → hb u = edual (hb b) → u = edual b).
  Context (S0 : sty) (x : point) (fm : fuel * fuel) (m : nat) (T0 : ty) (S : sty)
    (Ψv Ψr : menv) (Θe Σe : senv) (Ψout Ψe : menv).
  Context (HΨo : Ψa !! oa = Some ((S0, x), fm)) (HS : unfoldS S0 = SSeq (SSnd m T0) S)
    (Hvr : Ψv ##ₘ Ψr) (Hdel : delete oa Ψa = Ψv ∪ Ψr)
    (HΘ : ∀ o', o' ∈ dom Θe ↔ o' ∈ fends wa ∧ ech o' ∈ qa.1) (Hss : send_split (mproj Ψa) Σe Θe)
    (Hpo : mproj Ψout = mproj Ψv ∪ Θe) (Hpe : mproj Ψe = Σe)
    (Hhop : mhop Ψv Ψout) (Hext : mext N Θe Ψout Ψe) (Hwo : mwf Ψout) (Hwe : mwf Ψe)
    (HV : ∀ j, Vm κ (Some N) j W Ψout (payload_at m T0 x) wa).
  Context (S0' : sty) (x' : point) (fm' : fuel * fuel) (m' : nat) (T0' : ty) (S' : sty)
    (HΨob : Ψb !! ob = Some ((S0', x'), fm')) (HS' : unfoldS S0' = SSeq (SRcv m' T0') S').

  Local Notation UU := (cU h hb Ψa Ψb).
  Local Notation B := (mren hb Ψb).
  Local Notation V := (mren h Ψv).
  Local Notation E := (mren h Ψe).
  Local Notation O := (mren h Ψout).

  Local Lemma qa'_C : qa'.1 = qa.1 ∖ fchans wa.
  Proof. apply (offer_C_eq _ _ _ _ Hst). Qed.

  Local Lemma dom_out : dom Ψout = fends wa.
  Proof. apply (relation.MClosure.Vm_exact κ (Some N) _ _ _ _ _ (HV (onat 0))). Qed.

  Local Lemma dom_out' u : u ∈ dom Ψout ↔ u ∈ dom Ψv ∨ u ∈ dom Θe.
  Proof. rewrite <-dom_mproj, Hpo, dom_union_L, dom_mproj. tss. Qed.

  Local Lemma dom_e : dom Ψe = dom Σe.
  Proof. by rewrite <-dom_mproj, Hpe. Qed.

  Local Lemma Lv u en : Ψv !! u = Some en → Ψa !! u = Some en ∧ u ≠ oa.
  Proof.
    intros H. assert ((Ψv ∪ Ψr) !! u = Some en) as H' by (by apply lookup_union_Some_l).
    rewrite <-Hdel in H'. by apply lookup_delete_Some in H' as [? ?].
  Qed.

  Local Lemma Lr u en : Ψr !! u = Some en → Ψa !! u = Some en ∧ u ≠ oa.
  Proof.
    intros H. assert ((Ψv ∪ Ψr) !! u = Some en) as H' by (by apply lookup_union_Some_r).
    rewrite <-Hdel in H'. by apply lookup_delete_Some in H' as [? ?].
  Qed.

  Local Lemma La u en : Ψa !! u = Some en → u ≠ oa → Ψv !! u = Some en ∨ Ψr !! u = Some en.
  Proof.
    intros H Hne. assert (delete oa Ψa !! u = Some en) as H' by (by rewrite lookup_delete_ne).
    rewrite Hdel in H'. apply lookup_union_Some_raw in H' as [?|[_ ?]]; tauto.
  Qed.

  Local Lemma dv u : u ∈ dom Ψv → u ∈ dom Ψa ∧ u ≠ oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (Lv u en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma dr u : u ∈ dom Ψr → u ∈ dom Ψa ∧ u ≠ oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (Lr u en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma Θq u : u ∈ dom Θe → ech u ∈ qa.1 ∧ u ∈ fends wa.
  Proof. intros H. apply HΘ in H. tauto. Qed.

  Local Lemma Σq s : s ∈ dom Σe → edual s ∈ dom Θe ∧ s ∉ dom Θe ∧ ech s ∈ qa.1.
  Proof.
    intros H. destruct Hss as (_ & H2 & _). apply H2 in H as [H3 H4]. split_and!; [done|done|].
    rewrite <-ech_edual. by apply Θq.
  Qed.

  Local Lemma U_cimg o : o ∈ dom UU → ech o ∉ cimg h qa.
  Proof.
    intros Ho. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
    - by destruct (Hcut o Ho Hpr) as (_ & ? & _).
    - intros Hin. apply (Hf o); [rewrite Hi; by apply ifilt_dom|]. by apply HCa.
  Qed.

  Local Lemma img_q u : ech u ∈ qa.1 → ech (h u) ∈ cimg h qa.
  Proof. intros H. rewrite (ech_gch h u Hh). by apply elem_of_map_2. Qed.

  Local Lemma img_U u : ech u ∈ qa.1 → h u ∉ dom UU ∧ edual (h u) ∉ dom UU.
  Proof.
    intros H. pose proof (img_q u H) as Hc'. split; intros Hd'; apply U_cimg in Hd'; [done|].
    by rewrite ech_edual in Hd'.
  Qed.

  Local Lemma inj_q u u' : ech u ∈ qa.1 → ech u' ∈ qa.1 → h u = h u' → u = u'.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply Hrj; [done|done|]. by rewrite <-!(ech_gch h _ Hh), E'. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hh in E'. by apply (edual_ne (h u)).
  Qed.

  Local Lemma inj_qa u u' : ech u ∈ qa.1 → u' ∈ dom Ψa → h u ≠ h u'.
  Proof.
    intros H1 H2 E'. assert (ech u' ∈ chans_of (mproj Ψa)) as H3 by (by apply chans_mproj).
    assert (ech u = ech u') as Ec.
    { apply HrX; [done|done|]. by rewrite <-!(ech_gch h _ Hh), E'. }
    rewrite Ec in H1. tss.
  Qed.

  Local Lemma A_lookup u en : Ψa !! u = Some en → UU !! h u = Some en.
  Proof. intros H. apply cU_lookup; [done|]. left. by apply gren_lookup. Qed.

  Local Lemma ka_dom u1 u2 : u1 ∈ dom Ψa → u2 ∈ dom Ψa → h u1 = h u2 → u1 = u2.
  Proof. intros (v1 & H1)%elem_of_dom (v2 & H2)%elem_of_dom. by apply (Hka u1 u2 v1 v2). Qed.

  Local Lemma kinj_dom {Y : Type} (mp : gmap cend Y) :
    (∀ u1 u2, u1 ∈ dom mp → u2 ∈ dom mp → h u1 = h u2 → u1 = u2) → kinj h mp.
  Proof. intros H u1 u2 v1 v2 H1 H2. apply H; by eapply elem_of_dom_2. Qed.

  Local Lemma kv : kinj h Ψv.
  Proof. apply kinj_dom. intros u1 u2 H1 H2. apply ka_dom; [apply (dv _ H1)|apply (dv _ H2)]. Qed.

  Local Lemma kr : kinj h Ψr.
  Proof. apply kinj_dom. intros u1 u2 H1 H2. apply ka_dom; [apply (dr _ H1)|apply (dr _ H2)]. Qed.

  Local Lemma ke : kinj h Ψe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. rewrite dom_e in H1, H2.
    apply Σq in H1 as (_ & _ & H1), H2 as (_ & _ & H2). apply inj_q; [done|done].
  Qed.

  Local Lemma ko : kinj h Ψout.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2 E'. apply dom_out' in H1, H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    - apply ka_dom; [apply (dv _ H1)|apply (dv _ H2)|done].
    - exfalso. apply (inj_qa u2 u1); [apply (Θq _ H2)|apply (dv _ H1)|done].
    - exfalso. apply (inj_qa u1 u2); [apply (Θq _ H1)|apply (dv _ H2)|done].
    - apply inj_q; [apply (Θq _ H1)|apply (Θq _ H2)|done].
  Qed.

  Local Lemma V_lookup o en : V !! o = Some en ↔ ∃ u, o = h u ∧ Ψv !! u = Some en.
  Proof. split; [apply gren_lookup_inv|intros (u & -> & Hu); by apply gren_lookup; [apply kv|]]. Qed.

  Local Lemma V_U o en : V !! o = Some en → UU !! o = Some en ∧ o ≠ h oa.
  Proof.
    intros (u & -> & Hu)%V_lookup. destruct (Lv u en Hu) as [Ha Hne]. split; [by apply A_lookup|].
    intros E'. apply Hne. apply ka_dom; [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma dV o : o ∈ dom V → o ∈ dom UU ∧ o ≠ h oa.
  Proof. intros (en & Hen)%elem_of_dom. destruct (V_U o en Hen). split; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma dV_inv o : o ∈ dom V ↔ ∃ u, o = h u ∧ u ∈ dom Ψv.
  Proof.
    split.
    - intros (en & (u & -> & Hu)%V_lookup)%elem_of_dom. exists u. split; [done|by eapply elem_of_dom_2].
    - intros (u & -> & (en & Hu)%elem_of_dom). apply elem_of_dom_2 with en. apply V_lookup. eauto.
  Qed.

  Local Lemma E_dom o : o ∈ dom E → ∃ s, o = h s ∧ s ∈ dom Σe.
  Proof.
    intros (en & (s & -> & Hs)%gren_lookup_inv)%elem_of_dom. exists s. split; [done|].
    rewrite <-dom_e. by eapply elem_of_dom_2.
  Qed.

  Local Lemma E_sep o : o ∈ dom E → ech o ∈ cimg h qa ∧ o ∉ dom UU ∧ edual o ∉ dom UU.
  Proof.
    intros (s & -> & Hs)%E_dom. destruct (Σq s Hs) as (_ & _ & Hq).
    split; [by apply img_q|by apply img_U].
  Qed.

  Local Lemma E_lookup s en : Ψe !! s = Some en → E !! h s = Some en.
  Proof. intros H. apply gren_lookup; [apply ke|done]. Qed.

  Local Lemma O_lookup u en : Ψout !! u = Some en → O !! h u = Some en.
  Proof. intros H. apply gren_lookup; [apply ko|done]. Qed.

  Local Lemma O_lookup_held u en : u ∈ dom Ψout → O !! h u = Some en → Ψout !! u = Some en.
  Proof. intros H1 H2. by apply (gren_lookup_held h Ψout u en ko H1). Qed.

  Local Lemma oa_V : h oa ∉ dom V.
  Proof. intros H. by destruct (dV _ H). Qed.

  Local Lemma oa_E : h oa ∉ dom E ∧ edual (h oa) ∉ dom E.
  Proof.
    assert (h oa ∈ dom UU) as Hu by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    split; intros H; apply E_sep in H as (_ & H1 & H2); [done|]. apply H2. by rewrite edual_edual.
  Qed.

  Local Definition newe : mentry := ((S, pt_shift 1 x), (fm.2, fm.2)).

  Local Definition Ψa' : menv := <[oa := newe]> (Ψr ∪ Ψe).

  Local Lemma Ψ_lookup o en : Ψ !! o = Some en ↔ UU !! o = Some en ∧ edual o ∉ dom UU.
  Proof. rewrite Hi. apply ifilt_lookup. Qed.

  Local Lemma gren_dom_inv {Y : Type} (mp : gmap cend Y) o : o ∈ dom (gren h mp) → ∃ u, o = h u ∧ u ∈ dom mp.
  Proof. intros (en & (u & -> & Hu)%gren_lookup_inv)%elem_of_dom. exists u. split; [done|by eapply elem_of_dom_2]. Qed.

  Local Lemma gren_dom_in {Y : Type} (mp : gmap cend Y) u : kinj h mp → u ∈ dom mp → h u ∈ dom (gren h mp).
  Proof. intros Hk (en & Hu)%elem_of_dom. apply elem_of_dom_2 with en. by apply gren_lookup. Qed.

  Local Lemma kΘ : kinj h Θe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. apply inj_q; [apply (Θq _ H1)|apply (Θq _ H2)].
  Qed.

  Local Lemma kΣ : kinj h Σe.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2. apply Σq in H1 as (_ & _ & H1), H2 as (_ & _ & H2).
    apply inj_q; [done|done].
  Qed.

  Local Lemma out_v u ev eo : Ψv !! u = Some ev → Ψout !! u = Some eo → eo.1 = ev.1.
  Proof.
    intros H1 H2. assert (mproj Ψout !! u = Some eo.1) as H3 by (unfold mproj; by rewrite lookup_fmap, H2).
    rewrite Hpo in H3. apply lookup_union_Some_raw in H3 as [H3|[H3 _]].
    - unfold mproj in H3. rewrite lookup_fmap, H1 in H3. simpl in H3. by injection H3.
    - unfold mproj in H3. rewrite lookup_fmap, H1 in H3. done.
  Qed.

  Local Lemma out_Θ u eo : u ∉ dom Ψv → Ψout !! u = Some eo → Θe !! u = Some eo.1.
  Proof.
    intros H1 H2. assert (mproj Ψout !! u = Some eo.1) as H3 by (unfold mproj; by rewrite lookup_fmap, H2).
    rewrite Hpo in H3. apply lookup_union_Some_raw in H3 as [H3|[_ H3]]; [|done].
    exfalso. apply H1. rewrite <-dom_mproj. by eapply elem_of_dom_2.
  Qed.

  Local Lemma out_in_Θ u z : Θe !! u = Some z → ∃ eo, Ψout !! u = Some eo.
  Proof.
    intros H. assert (u ∈ dom Ψout) as Hu by (apply dom_out'; right; by eapply elem_of_dom_2).
    by apply elem_of_dom in Hu.
  Qed.

  Local Lemma dA' u : u ∈ dom Ψa' → (u ∈ dom Ψa ∧ (u = oa ∨ u ∈ dom Ψr)) ∨ u ∈ dom Σe.
  Proof.
    unfold Ψa'. rewrite dom_insert_L, dom_union_L, dom_e. intros [Hu|Hu]%elem_of_union; [|apply elem_of_union in Hu as [Hu|Hu]].
    - apply elem_of_singleton in Hu as ->. left. split; [by eapply elem_of_dom_2|by left].
    - left. split; [apply (dr _ Hu)|by right].
    - by right.
  Qed.

  Local Lemma K1 : kinj h Ψa'.
  Proof.
    apply kinj_dom. intros u1 u2 H1 H2 E'. apply dA' in H1, H2.
    destruct H1 as [[H1 _]|H1], H2 as [[H2 _]|H2].
    - by apply ka_dom.
    - exfalso. apply (inj_qa u2 u1); [apply (Σq _ H2)|done|done].
    - exfalso. apply (inj_qa u1 u2); [apply (Σq _ H1)|done|done].
    - apply inj_q; [apply (Σq _ H1)|apply (Σq _ H2)|done].
  Qed.

  Local Lemma R_lookup o en : mren h Ψr !! o = Some en → UU !! o = Some en ∧ o ∉ dom V ∧ o ≠ h oa.
  Proof.
    intros (u & -> & Hu)%gren_lookup_inv. destruct (Lr u en Hu) as [Ha Hne].
    split_and!; [by apply A_lookup| |].
    - intros (u' & E' & Hu')%dV_inv. apply ka_dom in E'; [|by eapply elem_of_dom_2|apply (dv _ Hu')].
      subst u'. apply elem_of_dom in Hu' as [z Hz]. by apply (proj1 (map_disjoint_spec Ψv Ψr) Hvr u z en).
    - intros E'. apply Hne. apply ka_dom; [by eapply elem_of_dom_2|by eapply elem_of_dom_2|done].
  Qed.

  Local Lemma A'_lookup o en : mren h Ψa' !! o = Some en ↔
    (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ (mren h Ψr !! o = Some en ∨ E !! o = Some en)).
  Proof.
    assert (kinj h (Ψr ∪ Ψe)) as Hk by (apply (kinj_mono _ Ψa'); [unfold Ψa'; rewrite dom_insert_L; tss|apply K1]).
    unfold Ψa'. rewrite (gren_insert h _ oa newe K1), (gren_union h Ψr Ψe Hk), lookup_insert_Some.
    rewrite lookup_union_Some_raw. split.
    - intros [[<- <-]|[Hne [H|[_ H]]]]; [by left|by right; split; [|left]|by right; split; [|right]].
    - intros [[-> ->]|[Hne [H|H]]]; [by left|right; split; [done|by left]|right; split; [done|right]].
      split; [|done]. apply eq_None_not_Some. intros [z Hz]. apply R_lookup in Hz as [Hz _].
      apply elem_of_dom_2 in Hz. apply elem_of_dom_2 in H. by apply E_sep in H as (_ & ? & _).
  Qed.

  Local Lemma K2 : mren h Ψa' ##ₘ B.
  Proof.
    apply map_disjoint_spec. intros o e1 e2 H1 H2. apply A'_lookup in H1 as [[-> _]|[_ [H1|H1]]].
    - apply gren_lookup with (h := h) in HΨo; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ HΨo H2).
    - apply gren_lookup_inv in H1 as (u & -> & Hu). destruct (Lr u e1 Hu) as [Ha _].
      apply gren_lookup with (h := h) in Ha; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd _ _ _ Ha H2).
    - apply elem_of_dom_2 in H1. apply E_sep in H1 as (_ & H1 & _). apply H1.
      apply elem_of_dom_2 with e2. apply cU_lookup; [done|by right].
  Qed.

  Local Lemma E_unp o : o ∈ dom E → edual o ∉ dom E.
  Proof.
    intros (s & -> & Hs)%E_dom (s' & E' & Hs')%E_dom. rewrite <-Hh in E'.
    destruct (Σq s Hs) as (H1 & _ & H3). destruct (Σq s' Hs') as (_ & H2' & _).
    assert (edual s = s') as <-.
    { apply inj_q; [by rewrite ech_edual|apply (Σq s' Hs')|done]. }
    done.
  Qed.
  (** The cut pair of the message, and the payload ends. *)
  Local Lemma qb'_C : qb'.1 = qb.1.
  Proof. rewrite (proj1 (offer_C_eq _ _ _ _ Hstb)). simpl. tss. Qed.

  Local Lemma q''_C : q''.1 = q.1.
  Proof. by inversion Hst'. Qed.

  Local Lemma ob_U : B !! hb ob = Some ((S0', x'), fm') ∧ UU !! hb ob = Some ((S0', x'), fm').
  Proof.
    assert (B !! hb ob = Some ((S0', x'), fm')) as H by (by apply gren_lookup).
    split; [done|]. apply cU_lookup; [done|by right].
  Qed.

  Local Lemma pair0 : mpair N ((S0, x), fm) ((S0', x'), fm') ∧ x' = x‾.
  Proof.
    pose proof (A_lookup _ _ HΨo) as H1. pose proof (proj2 ob_U) as H2. rewrite <-(edual_edual (h oa)), <-Hob in H1.
    destruct (Hp (hb ob) _ _ H2 H1) as [Hm Hpt].
    split; [by apply mpair_sym|]. simpl in Hpt. rewrite Hpt, pt_dual_dual. done.
  Qed.

  Local Lemma pair0' : m' = m ∧ crT T0 T0' ∧ ssub (dual S) S'.
  Proof. destruct pair0 as [[_ Hss'] _]. by apply (pdual_snd S0 S0' m T0 S m' T0' S'). Qed.

  Local Definition newb : mentry := ((S', pt_shift 1 x'), (fm'.2, fm'.2)).
  Local Definition Ψb1 : menv := <[ob := newb]> Ψb.

  Local Lemma dO o : o ∈ dom O ↔ ∃ u, o = h u ∧ u ∈ dom Ψout.
  Proof. rewrite (gren_dom h Ψout ko), elem_of_map. done. Qed.

  Local Lemma dO_b o : o ∈ dom O ↔ ∃ u, o = hb u ∧ u ∈ fends wb.
  Proof.
    assert (dom O = set_map hb (fends wb)) as E'.
    { rewrite (gren_dom h Ψout ko), dom_out, <-fends_emap, <-Hwv. apply fends_emap. }
    rewrite E', elem_of_map. done.
  Qed.

  Local Lemma O_cases o : o ∈ dom O → o ∈ dom V ∨ (∃ u, o = h u ∧ u ∈ dom Θe ∧ o ∉ dom UU ∧ edual o ∉ dom UU).
  Proof.
    intros (u & -> & Hu)%dO. apply dom_out' in Hu as [Hu|Hu].
    - left. apply dV_inv. eauto.
    - right. exists u. split_and!; [done|done|apply (img_U u (proj1 (Θq u Hu)))|apply (img_U u (proj1 (Θq u Hu)))].
  Qed.

  Local Lemma V_B o : o ∈ dom V → o ∉ dom B.
  Proof.
    intros (en & Hen)%elem_of_dom (en' & Hen')%elem_of_dom. apply V_lookup in Hen as (u & -> & Hu).
    destruct (Lv u en Hu) as [Ha _]. apply gren_lookup with (h := h) in Ha; [|done].
    by apply (proj1 (map_disjoint_spec _ _) Hd (h u) en en').
  Qed.

  Local Lemma B_U o : o ∈ dom B → o ∈ dom UU.
  Proof. unfold cU. rewrite dom_union_L. tss. Qed.

  Local Lemma O_B o : o ∈ dom O → o ∉ dom B.
  Proof. intros [Hv|(u & -> & _ & Hn & _)]%O_cases; [by apply V_B|]. intros Hb. by apply Hn, B_U. Qed.

  Local Lemma Ub_cimg o : o ∈ dom UU → ech o ∉ cimg hb qb.
  Proof.
    intros Ho. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
    - by destruct (Hcut o Ho Hpr) as (_ & _ & ?).
    - intros Hin. apply (Hf o); [rewrite Hi; by apply ifilt_dom|]. by apply HCb.
  Qed.

  (** Side b: the input, pulled back. *)
  Local Definition gb : cend → cend := linv hb (fends wb).
  Local Definition Ψin_b : menv := mren gb O.
  Local Definition Ψb' : menv := mrecv_env Ψb1 Ψin_b.
  Local Definition Kb : gset chan := recv_back (mproj Ψb1) (mproj Ψin_b).

  Local Lemma R1e u u' : u ∈ fends wb → u' ∈ fends wb → hb u = hb u' → u = u'.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply HR1; [apply fchans_elem; eauto|apply fchans_elem; eauto|]. by rewrite <-!(ech_gch hb _ Hhb), E'. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [done|]. exfalso. rewrite Hhb in E'. by apply (edual_ne (hb u)).
  Qed.

  Local Lemma R1d u u' : u ∈ fends wb → u' ∈ fends wb → hb u' = edual (hb u) → u' = edual u.
  Proof.
    intros H1 H2 E'. assert (ech u = ech u') as Ec.
    { apply HR1; [apply fchans_elem; eauto|apply fchans_elem; eauto|]. by rewrite <-!(ech_gch hb _ Hhb), E', ech_edual. }
    destruct (ech_eq u u' Ec) as [-> | ->]; [|done]. exfalso. by apply (edual_ne (hb u)).
  Qed.

  Local Lemma gb_left u : u ∈ fends wb → gb (hb u) = u.
  Proof. intros Hu. unfold gb. apply linv_left; [|done]. intros o o' H1 H2. by apply R1e. Qed.

  Local Lemma kgb : kinj gb O.
  Proof.
    intros o1 o2 v1 v2 H1 H2 E'. apply elem_of_dom_2, dO_b in H1 as (u1 & -> & Hu1).
    apply elem_of_dom_2, dO_b in H2 as (u2 & -> & Hu2). rewrite !gb_left in E' by done. by subst.
  Qed.

  Local Lemma inb_lookup u en : Ψin_b !! u = Some en ↔ u ∈ fends wb ∧ O !! hb u = Some en.
  Proof.
    split.
    - intros (o & -> & Ho)%gren_lookup_inv. pose proof (elem_of_dom_2 _ _ _ Ho) as (u & -> & Hu)%dO_b.
      rewrite gb_left by done. done.
    - intros [Hu Ho]. rewrite <-(gb_left u Hu). unfold Ψin_b. by apply gren_lookup; [apply kgb|].
  Qed.

  Local Lemma dinb u : u ∈ dom Ψin_b ↔ u ∈ fends wb.
  Proof.
    split.
    - intros (en & Hen)%elem_of_dom. by apply inb_lookup in Hen as [? _].
    - intros Hu. assert (hb u ∈ dom O) as (en & Hen)%elem_of_dom by (apply dO_b; eauto).
      apply elem_of_dom_2 with en. by apply inb_lookup.
  Qed.

  Local Lemma hu_Ab u : u ∈ fends wb → u ∉ dom Ψb.
  Proof.
    intros Hu (en & Hen)%elem_of_dom. apply (O_B (hb u)); [apply dO_b; eauto|].
    apply elem_of_dom_2 with en. by apply gren_lookup.
  Qed.

  Local Lemma kb1 : kinj hb Ψb1.
  Proof. unfold Ψb1. apply kinj_insert_in; [by eapply elem_of_dom_2|done]. Qed.

  Local Lemma dΨb1 : dom Ψb1 = dom Ψb.
  Proof. unfold Ψb1. rewrite dom_insert_L. apply elem_of_dom_2 in HΨob. tss. Qed.

  Local Lemma Bk1_eq : mren hb Ψb1 = <[hb ob := newb]> B.
  Proof. unfold Ψb1. apply gren_insert, kb1. Qed.

  Local Lemma dBk1 : dom (mren hb Ψb1) = dom B.
  Proof. rewrite Bk1_eq, dom_insert_L. pose proof (elem_of_dom_2 _ _ _ (proj1 ob_U)). tss. Qed.

  Local Lemma transfer_b u en : u ∈ fends wb → (Ψb1 ∪ Ψin_b) !! edual u = Some en →
    (mren hb Ψb1 ∪ O) !! edual (hb u) = Some en.
  Proof.
    intros Hu H. apply lookup_union_Some_raw in H as [H|[Hn H]].
    - apply lookup_union_Some_l. rewrite <-Hhb. by apply gren_lookup; [apply kb1|].
    - apply inb_lookup in H as [Hu' H]. rewrite Hhb in H. apply lookup_union_Some_raw. right. split; [|done].
      apply eq_None_not_Some. intros [z Hz]. apply elem_of_dom_2 in Hz. rewrite dBk1 in Hz.
      apply (O_B (edual (hb u))); [by eapply elem_of_dom_2|done].
  Qed.
  (** An arriving end and its dual end, held by side b or arriving too. *)
  Local Lemma arr_pair o en en' : O !! o = Some en → (mren hb Ψb1 ∪ O) !! edual o = Some en' →
    mpair N en en' ∧ en'.1.2 = pt_dual en.1.2.
  Proof.
    intros Ho Ho'. destruct (O_cases o ltac:(by eapply elem_of_dom_2)) as [Hv|(u & -> & Hu & HnU & HnU')].
    - pose proof Hv as (v & -> & Hv')%dV_inv. apply elem_of_dom in Hv' as [ev Hev].
      destruct (V_U (h v) ev ltac:(apply V_lookup; eauto)) as [HUo _].
      assert (v ∈ dom Ψout) as Hvo by (apply dom_out'; left; by eapply elem_of_dom_2).
      apply (O_lookup_held _ _ Hvo) in Ho. pose proof (out_v _ _ _ Hev Ho) as E1.
      destruct Hhop as [_ Hhp]. destruct (Hhp v ev en Hev Ho) as [_ Ht].
      apply lookup_union_Some_raw in Ho' as [Ho'|[_ Ho']].
      + rewrite Bk1_eq in Ho'. apply lookup_insert_Some in Ho' as [[E' _]|[_ Ho']].
        { exfalso. apply oa_V. rewrite <-(edual_edual (h oa)), <-Hob, E', edual_edual. done. }
        assert (UU !! edual (h v) = Some en') as HU' by (apply cU_lookup; [done|by right]).
        destruct (Hp _ _ _ HUo HU') as [Hm Hpt]. split; [by eapply mpair_le|by rewrite E1].
      + pose proof (elem_of_dom_2 _ _ _ Ho') as Hd'. destruct (O_cases _ Hd') as [Hv2|(u2 & _ & _ & _ & HnU2)].
        * pose proof Hv2 as (v2 & E2 & Hv2')%dV_inv. apply elem_of_dom in Hv2' as [ev2 Hev2].
          rewrite E2 in Ho', Hv2.
          assert (v2 ∈ dom Ψout) as Hvo2 by (apply dom_out'; left; by eapply elem_of_dom_2).
          apply (O_lookup_held _ _ Hvo2) in Ho'.
          destruct (V_U (h v2) ev2 ltac:(apply V_lookup; eauto)) as [HU2 _]. rewrite <-E2 in HU2.
          destruct (Hp _ _ _ HUo HU2) as [Hm Hpt]. destruct (Hhp v2 ev2 en' Hev2 Ho') as [_ Ht2].
          pose proof (out_v _ _ _ Hev2 Ho') as E3.
          split; [eapply mpair_le_r; [exact E3|exact Ht2|]; by eapply mpair_le|by rewrite E1, E3].
        * exfalso. apply HnU2. rewrite edual_edual. by apply dV.
    - assert (u ∈ dom Ψout) as Huo by (apply dom_out'; by right).
      apply (O_lookup_held _ _ Huo) in Ho.
      apply lookup_union_Some_raw in Ho' as [Ho'|[_ Ho']].
      + exfalso. apply HnU'. apply B_U. rewrite <-dBk1. by eapply elem_of_dom_2.
      + apply gren_lookup_inv in Ho' as (u2 & E2 & Hu2). rewrite <-Hh in E2.
        assert (ech u ∈ qa.1) as Hq by apply (Θq u Hu).
        assert (u2 = edual u) as ->.
        { assert (u2 ∈ dom Ψout) as Hd2 by (by eapply elem_of_dom_2). apply dom_out' in Hd2 as [Hd2|Hd2].
          - exfalso. apply (inj_qa (edual u) u2); [by rewrite ech_edual|apply (dv _ Hd2)|done].
          - symmetry. apply inj_q; [by rewrite ech_edual|apply (Θq _ Hd2)|done]. }
        assert (edual u ∉ dom Ψe) as HnE.
        { rewrite dom_e. intros HΣ. destruct (Σq _ HΣ) as (_ & H2 & _). apply H2.
          assert (edual u ∈ dom Ψout) as Hd3 by (by eapply elem_of_dom_2). apply dom_out' in Hd3 as [Hd3|Hd3]; [|done].
          exfalso. apply (inj_qa (edual u) (edual u) ltac:(by rewrite ech_edual) (proj1 (dv _ Hd3))). done. }
        assert ((Ψe ∪ Ψout) !! edual u = Some en') as Hl.
        { apply lookup_union_Some_raw. right. split; [by apply not_elem_of_dom|done]. }
        split; [by apply (Hext u en en' Hu Ho Hl)|].
        assert (u ∉ dom Ψv) as Hnv by (intros Hv; apply (inj_qa u u Hq (proj1 (dv _ Hv))); done).
        assert (edual u ∉ dom Ψv) as Hnv'.
        { intros Hv. apply (inj_qa (edual u) (edual u) ltac:(by rewrite ech_edual) (proj1 (dv _ Hv))). done. }
        pose proof (out_Θ u en Hnv Ho) as HΘu. pose proof (out_Θ (edual u) en' Hnv' Hu2) as HΘu'.
        destruct Hss as (_ & _ & H3). destruct en as [[Su yu] fu]. simpl in HΘu.
        destruct (H3 u Su yu HΘu) as (S'' & Hl' & _).
        apply lookup_union_Some_raw in Hl' as [Hl'|[_ Hl']].
        * exfalso. apply HnE. rewrite dom_e. by eapply elem_of_dom_2.
        * rewrite HΘu' in Hl'. injection Hl' as ->. done.
  Qed.

  Local Lemma O_cap o en : O !! o = Some en → fle en.2.2 N.
  Proof.
    intros Ho. pose proof (elem_of_dom_2 _ _ _ Ho) as (u & -> & Hu)%dO. apply (O_lookup_held _ _ Hu) in Ho.
    apply dom_out' in Hu as [Hu|Hu].
    - apply elem_of_dom in Hu as [ev Hev]. destruct Hhop as [_ Hhp]. destruct (Hhp u ev en Hev Ho) as [_ Ht].
      eapply fle_trans; [exact Ht|]. apply (Hc (h u)). apply A_lookup. apply (Lv u ev Hev).
    - destruct Hss as (_ & _ & H3). pose proof (out_Θ u en ltac:(intros Hv; apply (inj_qa u u (proj1 (Θq u Hu)) (proj1 (dv _ Hv))); done) Ho) as HΘu.
      destruct en as [[Su yu] fu]. destruct (H3 u Su yu HΘu) as (S'' & Hl' & _).
      apply lookup_union_Some_raw in Hl' as [Hl'|[_ Hl']].
      + rewrite <-Hpe in Hl'. apply lookup_mproj_Some in Hl' as [f' Hl'].
        destruct (Hext u _ _ Hu Ho ltac:(by apply lookup_union_Some_l)) as [Ht _]. by eapply tsum_ok_fle_l.
      + destruct (out_in_Θ _ _ Hl') as [eo Heo].
        assert (edual u ∉ dom Ψe) as HnE.
        { rewrite dom_e. intros HΣ. destruct (Σq _ HΣ) as (_ & H2 & _). apply H2. by eapply elem_of_dom_2. }
        destruct (Hext u _ eo Hu Ho ltac:(apply lookup_union_Some_raw; right; split; [by apply not_elem_of_dom|done])) as [Ht _].
        by eapply tsum_ok_fle_l.
  Qed.

  (** The offer of side b. *)
  Local Lemma SRb1 : set_map ech (dom Ψin_b) ## qb.1.
  Proof.
    intros c (u & -> & Hu)%elem_of_map Hq. apply dinb in Hu.
    assert (ech (hb u) ∈ cimg hb qb) as Hc' by (rewrite (ech_gch hb u Hhb); by apply elem_of_map_2).
    destruct (O_cases (hb u) ltac:(apply dO_b; eauto)) as [Hv|(u' & E' & Hu' & _)].
    - apply (Ub_cimg (hb u)); [by apply dV|done].
    - apply (Hab (ech (hb u))); [|done]. rewrite E'. apply img_q, (Θq _ Hu').
  Qed.

  Local Lemma SRb2 : recv_ok (mproj Ψb1) (mproj Ψin_b) ∧ mrecv_ok N Ψb1 Ψin_b.
  Proof.
    split; [split|].
    - intros u. rewrite !dom_mproj, dinb, dΨb1. apply hu_Ab.
    - intros u Su yu S'' y'' H1 H2. apply lookup_mproj_Some in H1 as [f1 H1]. apply inb_lookup in H1 as [Hu H1].
      apply RecvOut.mproj_union_lookup in H2 as [f2 H2]. apply (transfer_b u _ Hu) in H2.
      destruct (arr_pair _ _ _ H1 H2) as [Hm Hpt]. split; [done|]. by apply mpair_sdual in Hm.
    - intros u en en' H1 H2. apply inb_lookup in H1 as [Hu H1]. apply (transfer_b u _ Hu) in H2.
      by destruct (arr_pair _ _ _ H1 H2).
  Qed.

  Local Lemma SRb5 jj : Vm κ (Some N) jj W Ψin_b (payload_at m' T0' x') wb.
  Proof.
    destruct pair0' as (Em & Hcr & _). rewrite Em, (proj2 pair0), payload_at_dual.
    apply Vm_payload_crT_cm with T0; [done|].
    assert (emap gb (emap hb wb) = wb) as E'.
    { rewrite emap_emap. rewrite <-(emap_id wb) at 2. apply emap_ext_on. intros u Hu. simpl. by apply gb_left. }
    rewrite <-E', Hwv. apply Vm_rename; [apply kgb|]. apply Vm_rename; [apply ko|apply HV].
  Qed.

  Theorem cross_recv_offer : ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb.
  Proof.
    split; [apply wext_refl|]. exists S0', x', fm', m', T0', S', Ψin_b. split_and!.
    - done.
    - done.
    - apply SRb1.
    - apply SRb2.
    - simpl. split_and!; [by apply mwf_mren, mwf_mren|apply SRb2|].
      intros u en (_ & Hu)%inb_lookup. by apply (O_cap (hb u)).
    - apply SRb5.
    - done.
    - done.
  Qed.
  (** The new U. *)
  Local Lemma dΨb' u : u ∈ dom Ψb' → u ∈ dom Ψb ∨ u ∈ fends wb.
  Proof.
    intros (en & Hen)%elem_of_dom. unfold Ψb' in Hen.
    assert (dom Ψb1 ## dom Ψin_b) as Hdj by (intros u' H1 H2; rewrite dΨb1 in H1; apply dinb in H2; by apply (hu_Ab u')).
    apply (mrecv_env_lookup _ _ _ _ Hdj) in Hen as [[H _]|[H _]].
    - left. rewrite <-dΨb1. by eapply elem_of_dom_2.
    - right. by apply inb_lookup in H as [? _].
  Qed.

  Local Lemma K1b : kinj hb Ψb'.
  Proof.
    intros u1 u2 v1 v2 H1 H2 E'. apply elem_of_dom_2, dΨb' in H1, H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    - apply elem_of_dom in H1 as [z1 Hz1], H2 as [z2 Hz2]. by apply (Hkb u1 u2 z1 z2).
    - exfalso. apply (O_B (hb u2)); [apply dO_b; eauto|]. rewrite <-E'.
      apply elem_of_dom in H1 as [z Hz]. apply elem_of_dom_2 with z. by apply gren_lookup.
    - exfalso. apply (O_B (hb u1)); [apply dO_b; eauto|]. rewrite E'.
      apply elem_of_dom in H2 as [z Hz]. apply elem_of_dom_2 with z. by apply gren_lookup.
    - by apply R1e.
  Qed.

  Local Lemma dA1b o : o ∈ dom (mren hb Ψb1) ↔ ∃ b, o = hb b ∧ b ∈ dom Ψb.
  Proof. rewrite (gren_dom hb Ψb1 kb1), elem_of_map, dΨb1. done. Qed.

  Local Lemma L4b : mren hb Ψb' = mrecv_env (mren hb Ψb1) O.
  Proof.
    assert (dom Ψb1 ## dom Ψin_b) as Hdj by (intros u' H1 H2; rewrite dΨb1 in H1; apply dinb in H2; by apply (hu_Ab u')).
    assert (dom (mren hb Ψb1) ## dom O) as Hdj'.
    { intros o H1 H2. rewrite dBk1 in H1. by apply (O_B o). }
    apply map_eq. intros o. apply option_eq. intros en. rewrite (mrecv_env_lookup _ _ _ _ Hdj'). split.
    - intros (u & -> & Hu)%gren_lookup_inv. unfold Ψb' in Hu.
      apply (mrecv_env_lookup _ _ _ _ Hdj) in Hu as [[H1 H2]|(H1 & H2 & H3)].
      + left. split; [by apply gren_lookup; [apply kb1|]|]. intros (u' & E' & Hu')%dO_b.
        assert (u ∈ dom Ψb) as Hub by (rewrite <-dΨb1; by eapply elem_of_dom_2).
        apply H2. apply dinb. rewrite <-(HR2 u' u Hu' Hub); [done|by rewrite <-E'].
      + apply inb_lookup in H1 as [Hu H1]. right. split_and!; [done| |].
        * intros (b & E' & Hb)%dA1b. apply H2. rewrite dΨb1.
          assert (hb u = edual (hb b)) as E'' by (by rewrite <-E', edual_edual).
          rewrite (HR2 u b Hu Hb E''), edual_edual. done.
        * intros (u' & E' & Hu')%dO_b. apply H3. apply dinb. rewrite <-(R1d u u'); [done|done|done|by rewrite <-E'].
    - intros [[H1 H2]|(H1 & H2 & H3)].
      + apply gren_lookup_inv in H1 as (b & -> & Hb). apply gren_lookup; [apply K1b|].
        apply (mrecv_env_lookup _ _ _ _ Hdj). left. split; [done|]. intros Hdb. apply dinb in Hdb.
        apply H2. rewrite <-Hhb. apply dO_b. eauto.
      + pose proof (elem_of_dom_2 _ _ _ H1) as (u & -> & Hu)%dO_b. apply gren_lookup; [apply K1b|].
        apply (mrecv_env_lookup _ _ _ _ Hdj). right. split_and!.
        * by apply inb_lookup.
        * intros Hd'. apply H2. rewrite <-Hhb. apply dA1b. exists (edual u). split; [done|by rewrite <-dΨb1].
        * intros Hd'. apply dinb in Hd'. apply H3. rewrite <-Hhb. apply dO_b. eauto.
  Qed.

  Local Lemma O_V_E o : o ∈ dom O → o ∉ dom E.
  Proof.
    intros Ho HE. destruct (E_sep o HE) as (Hc' & HnU & _). destruct (O_cases o Ho) as [Hv|(u & -> & Hu & _)].
    - apply (U_cimg o); [by apply dV|done].
    - apply E_dom in HE as (s & E' & Hs). pose proof (proj2 (proj2 (Σq s Hs))) as Hq.
      assert (s = u) as ->.
      { apply inj_q; [done|apply (Θq _ Hu)|by rewrite E']. }
      by destruct (Σq u Hs) as (_ & ? & _).
  Qed.

  Local Lemma Bx_dom o : o ∈ dom (mren h Ψa') → o = h oa ∨ (o ∈ dom UU ∧ o ∉ dom V ∧ o ∉ dom B) ∨ o ∈ dom E.
  Proof.
    intros (en & Hen)%elem_of_dom. apply A'_lookup in Hen as [[-> _]|[_ [H|H]]]; [by left| |by right; right; eapply elem_of_dom_2].
    right; left. destruct (R_lookup o en H) as (HU & Hv & _). split_and!; [by eapply elem_of_dom_2|done|].
    intros (z & Hz)%elem_of_dom. apply gren_lookup_inv in H as (u & -> & Hu). destruct (Lr u en Hu) as [Ha _].
    apply gren_lookup with (h := h) in Ha; [|done]. by apply (proj1 (map_disjoint_spec _ _) Hd (h u) en z).
  Qed.

  Local Lemma oa_B : h oa ∉ dom B.
  Proof.
    intros (z & Hz)%elem_of_dom. apply gren_lookup with (h := h) in HΨo; [|done].
    by apply (proj1 (map_disjoint_spec _ _) Hd (h oa) ((S0, x), fm) z).
  Qed.

  Local Lemma oa_O : h oa ∉ dom O.
  Proof.
    intros Ho. destruct (O_cases _ Ho) as [Hv|(u & _ & _ & Hn & _)]; [by apply oa_V|].
    apply Hn. apply elem_of_dom_2 with ((S0, x), fm). by apply A_lookup.
  Qed.

  Local Lemma Bx_O o : o ∈ dom (mren h Ψa') → o ∉ dom O.
  Proof.
    intros Ho Ho'. destruct (Bx_dom o Ho) as [->|[(HU & Hv & _)|HE]]; [by apply oa_O| |by apply (O_V_E o)].
    destruct (O_cases o Ho') as [?|(u & _ & _ & Hn & _)]; done.
  Qed.

  Local Lemma A_Bx : mren hb Ψb1 ##ₘ mren h Ψa'.
  Proof.
    apply map_disjoint_dom. intros o H1 H2. rewrite dBk1 in H1. destruct (Bx_dom o H2) as [->|[(_ & _ & Hb)|HE]].
    - by apply oa_B.
    - done.
    - apply E_sep in HE as (_ & HnU & _). by apply HnU, B_U.
  Qed.

  Local Lemma AB_O : dom (mren hb Ψb1 ∪ mren h Ψa') ## dom O.
  Proof.
    intros o H1 H2. rewrite dom_union_L in H1. apply elem_of_union in H1 as [H1|H1].
    - rewrite dBk1 in H1. by apply (O_B o).
    - by apply (Bx_O o).
  Qed.

  Local Lemma U'_eq : cU h hb Ψa' Ψb' = mrecv_env (mren hb Ψb1) O ∪ mren h Ψa'.
  Proof.
    unfold cU. rewrite L4b. apply map_union_comm. apply map_disjoint_sym, RecvOut.recv_disj.
    - apply A_Bx.
    - intros o H1 H2. by apply (Bx_O o).
    - intros o H1 H2. apply (AB_O o); [rewrite dom_union_L; tss|done].
  Qed.

  Local Notation Umid := (mren hb Ψb1 ∪ mren h Ψa').

  Local Lemma R_B o : o ∈ dom (mren h Ψr) → o ∉ dom B.
  Proof.
    intros (en & H)%elem_of_dom (z & Hz)%elem_of_dom. apply gren_lookup_inv in H as (u & -> & Hu).
    destruct (Lr u en Hu) as [Ha _]. apply gren_lookup with (h := h) in Ha; [|done].
    by apply (proj1 (map_disjoint_spec _ _) Hd (h u) en z).
  Qed.

  Local Lemma Umid_lookup o en : Umid !! o = Some en ↔
    (o = hb ob ∧ en = newb) ∨ (o = h oa ∧ en = newe) ∨
    (o ≠ hb ob ∧ o ≠ h oa ∧ o ∉ dom V ∧ UU !! o = Some en) ∨ E !! o = Some en.
  Proof.
    assert (hb ob ∈ dom B) as Hob' by (apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U).
    rewrite lookup_union_Some by apply A_Bx. rewrite Bk1_eq, lookup_insert_Some, A'_lookup. split.
    - intros [[[<- <-]|[Hne H]]|[[<- <-]|[Hne [H|H]]]].
      + by left.
      + right; right; left. split_and!; [done| |intros Hv; apply (V_B o Hv); by eapply elem_of_dom_2|by apply cU_lookup; [|right]].
        intros ->. apply oa_B. by eapply elem_of_dom_2.
      + by right; left.
      + destruct (R_lookup o en H) as (HU & Hv & Hne'). right; right; left. split_and!; [|done|done|done].
        intros ->. by apply (R_B (hb ob)); [eapply elem_of_dom_2|].
      + by right; right; right.
    - intros [[-> ->]|[[-> ->]|[(Hne1 & Hne2 & Hv & HU)|HE]]].
      + by left; left.
      + right. by left.
      + apply cU_lookup in HU as [HA|HB]; [|by left; right|done].
        right. right. split; [done|left]. apply gren_lookup_inv in HA as (u & -> & Hu).
        destruct (La u en Hu ltac:(intros ->; by apply Hne2)) as [Hu'|Hu'].
        * exfalso. apply Hv. apply dV_inv. exists u. split; [done|by eapply elem_of_dom_2].
        * by apply gren_lookup; [apply kr|].
      + right. right. split; [|by right]. intros ->. apply (proj1 oa_E). by eapply elem_of_dom_2.
  Qed.

  Local Lemma dUmid o : o ∈ dom Umid ↔ (o ∈ dom UU ∧ o ∉ dom V) ∨ o ∈ dom E.
  Proof.
    assert (hb ob ∈ dom UU) as Hob' by (apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U).
    assert (h oa ∈ dom UU) as Hoa' by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    split.
    - intros (en & Hen)%elem_of_dom. apply Umid_lookup in Hen as [[-> _]|[[-> _]|[(_ & _ & Hv & HU)|HE]]].
      + left. split; [done|intros Hv; apply (V_B _ Hv); apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U].
      + left. split; [done|apply oa_V].
      + left. split; [by eapply elem_of_dom_2|done].
      + right. by eapply elem_of_dom_2.
    - intros [[(en & Hen)%elem_of_dom Hv]|(en & Hen)%elem_of_dom].
      + destruct (decide (o = hb ob)) as [->|Hne1]; [apply elem_of_dom_2 with newb; apply Umid_lookup; by left|].
        destruct (decide (o = h oa)) as [->|Hne2]; [apply elem_of_dom_2 with newe; apply Umid_lookup; by right; left|].
        apply elem_of_dom_2 with en. apply Umid_lookup. by right; right; left.
      + apply elem_of_dom_2 with en. apply Umid_lookup. by right; right; right.
  Qed.

  Local Lemma O_Umid o : o ∈ dom O → o ∉ dom Umid.
  Proof.
    intros Ho. rewrite dUmid. intros [[HU Hv]|HE]; [|by apply (O_V_E o)].
    destruct (O_cases o Ho) as [?|(u & _ & _ & Hn & _)]; done.
  Qed.
  Local Lemma Umid_oa : Umid !! h oa = Some newe.
  Proof. apply Umid_lookup. by right; left. Qed.

  Local Lemma Umid_ob : Umid !! hb ob = Some newb.
  Proof. apply Umid_lookup. by left. Qed.

  Local Lemma new_pair : (mpair N newe newb ∧ newb.1.2 = pt_dual newe.1.2) ∧ (mpair N newb newe ∧ newe.1.2 = pt_dual newb.1.2).
  Proof.
    destruct pair0 as [[Ht _] Ex]. destruct pair0' as (_ & _ & Hss').
    assert (mpair N newe newb) as Hm by (split; [exact Ht|exact Hss']).
    simpl. rewrite Ex, pt_dual_shift, pt_dual_dual. split; split; [done|done|by apply mpair_sym|done].
  Qed.

  Local Lemma fle_ftick f : fle (ftick f) f.
  Proof. unfold ftick, fsub. destruct f as [k|]; simpl; [lia|done]. Qed.

  (** An arriving end and its dual end, unpaired in the middle U. *)
  Local Lemma arr2 o en en' : O !! o = Some en → (ifilt Umid ∪ O) !! edual o = Some en' →
    mpair N en en' ∧ en'.1.2 = pt_dual en.1.2.
  Proof.
    intros Ho Ho'. apply lookup_union_Some_raw in Ho' as [Ho'|[Hn Ho']].
    - apply ifilt_lookup in Ho' as [Ho' _].
      destruct (O_cases o ltac:(by eapply elem_of_dom_2)) as [Hv|(u & -> & Hu & HnU & HnU')].
      + pose proof Hv as (v & -> & Hv')%dV_inv. apply elem_of_dom in Hv' as [ev Hev].
        destruct (V_U (h v) ev ltac:(apply V_lookup; eauto)) as [HUo _].
        assert (v ∈ dom Ψout) as Hvo by (apply dom_out'; left; by eapply elem_of_dom_2).
        apply (O_lookup_held _ _ Hvo) in Ho. pose proof (out_v _ _ _ Hev Ho) as E1.
        destruct Hhop as [_ Hhp]. destruct (Hhp v ev en Hev Ho) as [_ Ht].
        apply Umid_lookup in Ho' as [[E' _]|[[E' _]|[(_ & _ & _ & HU')|HE]]].
        * exfalso. apply oa_V. rewrite <-(edual_edual (h oa)), <-Hob, <-E', edual_edual. done.
        * exfalso. apply (V_B (h v) Hv). rewrite <-(edual_edual (h v)), E', <-(edual_edual (h oa)), <-Hob, edual_edual.
          apply elem_of_dom_2 with ((S0', x'), fm'). apply ob_U.
        * destruct (Hp _ _ _ HUo HU') as [Hm Hpt]. split; [by eapply mpair_le|by rewrite E1].
        * exfalso. apply elem_of_dom_2, E_sep in HE as (Hc' & _). rewrite ech_edual in Hc'.
          apply (U_cimg (h v)); [by apply dV|done].
      + assert (u ∈ dom Ψout) as Huo by (apply dom_out'; by right). apply (O_lookup_held _ _ Huo) in Ho.
        apply Umid_lookup in Ho' as [[E' _]|[[E' _]|[(_ & _ & _ & HU')|HE]]].
        * exfalso. apply HnU'. rewrite E'. apply elem_of_dom_2 with ((S0', x'), fm'). apply ob_U.
        * exfalso. apply HnU'. rewrite E'. apply elem_of_dom_2 with ((S0, x), fm). by apply A_lookup.
        * exfalso. apply HnU'. by eapply elem_of_dom_2.
        * apply gren_lookup_inv in HE as (s & E2 & Hs). rewrite <-Hh in E2.
          assert (ech u ∈ qa.1) as Hq by apply (Θq u Hu).
          assert (s ∈ dom Σe) as HsΣ by (rewrite <-dom_e; by eapply elem_of_dom_2).
          assert (s = edual u) as ->.
          { symmetry. apply inj_q; [by rewrite ech_edual|apply (Σq s HsΣ)|done]. }
          assert ((Ψe ∪ Ψout) !! edual u = Some en') as Hl by (by apply lookup_union_Some_l).
          split; [by apply (Hext u en en' Hu Ho Hl)|].
          assert (u ∉ dom Ψv) as Hnv by (intros Hv; apply (inj_qa u u Hq (proj1 (dv _ Hv))); done).
          pose proof (out_Θ u en Hnv Ho) as HΘu.
          destruct Hss as (_ & _ & H3). destruct en as [[Su yu] fu]. simpl in HΘu.
          destruct (H3 u Su yu HΘu) as (S'' & Hl' & _).
          apply lookup_union_Some_raw in Hl' as [Hl'|[Hn' _]].
          -- rewrite <-Hpe in Hl'. apply lookup_mproj_Some in Hl' as [f' Hl']. rewrite Hs in Hl'.
             injection Hl' as ->. done.
          -- exfalso. rewrite <-Hpe in Hn'. unfold mproj in Hn'. rewrite lookup_fmap, Hs in Hn'. done.
    - apply arr_pair with o; [done|]. apply lookup_union_Some_raw. right. split; [|done].
      apply eq_None_not_Some. intros [z Hz]. apply elem_of_dom_2 in Hz. rewrite dBk1 in Hz.
      apply eq_None_not_Some in Hn. apply Hn. apply elem_of_dom. apply ifilt_dom. split.
      + rewrite dom_union_L. apply elem_of_union_l. by rewrite dBk1.
      + rewrite edual_edual. apply O_Umid. by eapply elem_of_dom_2.
  Qed.

  Local Lemma Hdj_mid : dom (ifilt Umid) ## dom O.
  Proof. intros o H1 H2. apply ifilt_dom in H1 as [H1 _]. by apply (AB_O o). Qed.

  Local Lemma Θ_dual u : u ∈ dom Θe → edual u ∈ dom Σe ∨ edual u ∈ dom Θe.
  Proof.
    intros (z & Hz)%elem_of_dom. destruct z as [Sz yz]. destruct Hss as (_ & _ & H3).
    destruct (H3 u Sz yz Hz) as (S'' & Hl & _). apply elem_of_dom_2 in Hl. rewrite dom_union_L in Hl. tss.
  Qed.

  Local Lemma dO_in v : v ∈ dom Ψout → h v ∈ dom O.
  Proof. intros Hv. by apply gren_dom_in; [apply ko|]. Qed.

  Local Lemma U_E o : o ∈ dom UU → o ∉ dom E ∧ edual o ∉ dom E.
  Proof.
    intros Ho. split; intros HE; apply E_sep in HE as (_ & H1 & H2); [done|]. apply H2. by rewrite edual_edual.
  Qed.

  Local Lemma mle_cross : mle (mrecv_env (ifilt Umid) O) Ψ.
  Proof.
    assert (h oa ∈ dom UU) as Hoa' by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    assert (hb ob ∈ dom UU) as Hob' by (apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U).
    intros o.
    assert (∀ en, Ψ !! o = Some en → ∃ en', mrecv_env (ifilt Umid) O !! o = Some en' ∧ eleq en' en) as P1.
    { intros en HΨ. apply Ψ_lookup in HΨ as [HU Hun]. pose proof (elem_of_dom_2 _ _ _ HU) as HUd.
      assert (o ≠ h oa) as Hne1 by (intros ->; apply Hun; by rewrite <-Hob).
      assert (o ≠ hb ob) as Hne2 by (intros ->; apply Hun; by rewrite Hob, edual_edual).
      assert (edual o ∉ dom Umid) as HnM by (rewrite dUmid; intros [[? _]|HE]; [done|by apply (proj2 (U_E o HUd))]).
      assert (edual o ∉ dom O) as HnO.
      { intros Ho'. destruct (O_cases _ Ho') as [Hv|(u & _ & _ & _ & Hn)]; [by apply Hun, dV|by rewrite edual_edual in Hn]. }
      assert (edual o ∉ dom (ifilt Umid)) as HnI by (intros Hi'; apply ifilt_dom in Hi' as [? _]; done).
      destruct (decide (o ∈ dom V)) as [Hv|Hv].
      - pose proof Hv as (v & -> & Hv')%dV_inv. apply elem_of_dom in Hv' as [ev Hev].
        destruct (V_U (h v) ev ltac:(apply V_lookup; eauto)) as [HUo _]. rewrite HU in HUo. injection HUo as <-.
        assert (v ∈ dom Ψout) as Hvo by (apply dom_out'; left; by eapply elem_of_dom_2).
        apply elem_of_dom in Hvo as [eo Heo]. exists eo. split.
        + apply (mrecv_env_lookup _ _ _ _ Hdj_mid). right. split_and!; [by apply O_lookup|done|done].
        + destruct Hhop as [_ Hhp]. destruct (Hhp v en eo Hev Heo) as [Hf1 Ht].
          split_and!; [apply (out_v _ _ _ Hev Heo)|eapply fle_trans; [exact Hf1|apply fle_ftick]|done].
      - exists en. split; [|apply eleq_refl]. apply (mrecv_env_lookup _ _ _ _ Hdj_mid). left. split; [|done].
        apply ifilt_lookup. split; [|done]. apply Umid_lookup. right; right; left. done. }
    assert (∀ en', mrecv_env (ifilt Umid) O !! o = Some en' → is_Some (Ψ !! o)) as P2.
    { intros en' Hs'. apply (mrecv_env_lookup _ _ _ _ Hdj_mid) in Hs' as [[H1 H2]|(H1 & H2 & H3)].
      - apply ifilt_lookup in H1 as [H1 H1n]. apply Umid_lookup in H1 as [[-> _]|[[-> _]|[(_ & _ & Hv & HU)|HE]]].
        + exfalso. apply H1n. rewrite Hob, edual_edual. apply elem_of_dom_2 with newe. apply Umid_oa.
        + exfalso. apply H1n. rewrite <-(edual_edual (h oa)), <-Hob, edual_edual. apply elem_of_dom_2 with newb. apply Umid_ob.
        + destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
          * exfalso. destruct (decide (edual o ∈ dom V)) as [Hv'|Hv'].
            -- apply H2. apply dV_inv in Hv' as (u & -> & Hu). apply dO_in, dom_out'. by left.
            -- apply H1n. apply dUmid. by left.
          * exists en'. by apply Ψ_lookup.
        + exfalso. apply elem_of_dom_2, E_dom in HE as (s & -> & Hs). destruct (Σq s Hs) as (H4 & _).
          apply H2. rewrite <-Hh. apply dO_in, dom_out'. by right.
      - destruct (O_cases o ltac:(by eapply elem_of_dom_2)) as [Hv|(u & -> & Hu & HnU & HnU')].
        + pose proof (proj1 (dV o Hv)) as HUd. destruct (decide (edual o ∈ dom UU)) as [Hpr|Hun].
          * exfalso. destruct (decide (edual o ∈ dom V)) as [Hv'|Hv'].
            -- apply H3. apply dV_inv in Hv' as (u & -> & Hu). apply dO_in, dom_out'. by left.
            -- apply H2. apply ifilt_dom. split; [apply dUmid; by left|]. rewrite edual_edual.
               apply O_Umid. by eapply elem_of_dom_2.
          * apply elem_of_dom in HUd as [z Hz]. exists z. by apply Ψ_lookup.
        + exfalso. destruct (Θ_dual u Hu) as [HΣ|HΘ'].
          * apply H2. apply ifilt_dom. split.
            -- apply dUmid. right. rewrite <-Hh. apply gren_dom_in; [apply ke|]. by rewrite dom_e.
            -- rewrite edual_edual. apply O_Umid. by eapply elem_of_dom_2.
          * apply H3. rewrite <-Hh. apply dO_in, dom_out'. by right. }
    destruct (Ψ !! o) as [en|] eqn:E1, (mrecv_env (ifilt Umid) O !! o) as [en'|] eqn:E2.
    - destruct (P1 en eq_refl) as (en'' & E3 & Hle). injection E3 as <-. by constructor.
    - destruct (P1 en eq_refl) as (en'' & E3 & _). done.
    - destruct (P2 en' eq_refl) as [z Hz]. done.
    - constructor.
  Qed.
  Local Lemma Umid_pair o : o ∈ dom Umid → edual o ∈ dom Umid →
    (o = h oa ∨ o = hb ob) ∨ (o ≠ h oa ∧ o ≠ hb ob ∧ o ∈ dom UU ∧ edual o ∈ dom UU ∧ o ∉ dom V ∧ edual o ∉ dom V).
  Proof.
    rewrite !dUmid. intros [[H1 H2]|H1] [[H3 H4]|H3].
    - destruct (decide (o = h oa)) as [|Hne1]; [by left; left|]. destruct (decide (o = hb ob)) as [|Hne2]; [by left; right|].
      right. done.
    - exfalso. by apply (proj2 (U_E o H1)).
    - exfalso. by apply (proj2 (U_E (edual o) H3)); rewrite edual_edual.
    - exfalso. by apply (E_unp o).
  Qed.

  Local Lemma upair_mid : upair N Umid.
  Proof.
    intros o en en' H1 H2.
    destruct (Umid_pair o ltac:(by eapply elem_of_dom_2) ltac:(by eapply elem_of_dom_2)) as [[->| ->]|(Hne1 & Hne2 & HUo & _)].
    - rewrite Umid_oa in H1. injection H1 as <-. rewrite <-Hob, Umid_ob in H2.
      injection H2 as <-. apply new_pair.
    - rewrite Umid_ob in H1. injection H1 as <-. rewrite Hob, edual_edual, Umid_oa in H2.
      injection H2 as <-. apply new_pair.
    - apply Umid_lookup in H1 as [[? _]|[[? _]|[(_ & _ & _ & H1)|H1]]]; [done|done| |].
      + apply Umid_lookup in H2 as [[E' _]|[[E' _]|[(_ & _ & _ & H2)|H2]]].
        * exfalso. apply Hne1. apply (f_equal edual) in E'. by rewrite edual_edual, Hob, edual_edual in E'.
        * exfalso. apply Hne2. apply (f_equal edual) in E'. by rewrite edual_edual, <-Hob in E'.
        * by apply (Hp o).
        * exfalso. apply elem_of_dom_2 in H1, H2. by apply (proj2 (U_E o H1)).
      + exfalso. apply elem_of_dom_2 in H1. by apply (proj1 (U_E o HUo)).
  Qed.

  Local Lemma E_cap o en : E !! o = Some en → fle en.2.2 N.
  Proof.
    intros H. apply gren_lookup_inv in H as (s & -> & Hs).
    assert (s ∈ dom Σe) as HsΣ by (rewrite <-dom_e; by eapply elem_of_dom_2).
    destruct (Σq s HsΣ) as (H1 & _ & _). apply elem_of_dom in H1 as [z Hz].
    destruct (out_in_Θ _ _ Hz) as [eo Heo].
    assert ((Ψe ∪ Ψout) !! edual (edual s) = Some en) as Hl by (rewrite edual_edual; by apply lookup_union_Some_l).
    destruct (Hext (edual s) eo en ltac:(by eapply elem_of_dom_2) Heo Hl) as [Ht _].
    by eapply tsum_ok_fle_r.
  Qed.

  Local Lemma U'_entries o en : cU h hb Ψa' Ψb' !! o = Some en → Umid !! o = Some en ∨ O !! o = Some en.
  Proof.
    rewrite U'_eq. intros H. apply (recv_U_lookup _ _ _ _ _ A_Bx AB_O) in H as [[H _]|[H _]]; [by left|by right].
  Qed.

  Local Lemma Kb_inv c : c ∈ Kb → ∃ u, c = ech u ∧ u ∈ fends wb ∧ (edual u ∈ dom Ψb ∨ edual u ∈ fends wb).
  Proof.
    unfold Kb, recv_back. intros (u & -> & Hu)%elem_of_map. apply elem_of_filter in Hu as [Hcf Hu].
    rewrite !dom_mproj, dinb in Hu. rewrite ?dom_mproj, ?dΨb1, ?dinb in Hcf. exists u. done.
  Qed.

  Local Lemma cimg_qb'' c : c ∈ cimg hb (qb'.1 ∪ Kb, qb'.2) →
    c ∈ cimg hb qb ∨ ∃ u, c = ech (hb u) ∧ u ∈ fends wb ∧ (edual u ∈ dom Ψb ∨ edual u ∈ fends wb).
  Proof.
    unfold cimg. simpl. rewrite qb'_C. intros (c0 & -> & Hc0)%elem_of_map. apply elem_of_union in Hc0 as [Hc0|Hc0].
    - left. by apply elem_of_map_2.
    - right. destruct (Kb_inv c0 Hc0) as (u & -> & Hu & Hd'). exists u. split; [|done]. by rewrite (ech_gch hb u Hhb).
  Qed.

  Local Lemma Bx_B o : o ∈ dom (mren h Ψa') → o ∉ dom B.
  Proof.
    intros Ho Hb. destruct (Bx_dom o Ho) as [->|[(_ & _ & ?)|HE]]; [by apply oa_B|done|].
    apply E_sep in HE as (_ & HnU & _). by apply HnU, B_U.
  Qed.

  (** A pair with one end on the arriving side. *)
  Local Lemma Kb_apart o : o ∈ dom O → edual o ∈ dom (mren h Ψa') → ech o ∉ cimg hb (qb'.1 ∪ Kb, qb'.2) ∨ ech o ∈ cimg hb qb.
  Proof.
    intros Ho Hd'. destruct (decide (ech o ∈ cimg hb qb)) as [|Hn]; [by right|left].
    intros [?|(u & Eu & Hu & Hdu)]%cimg_qb''; [done|].
    destruct (ech_eq o (hb u) Eu) as [E'|E'].
    - destruct Hdu as [Hdu|Hdu].
      + apply (Bx_B (edual o) Hd'). rewrite <-E', <-Hhb. apply elem_of_dom in Hdu as [z Hz].
        apply elem_of_dom_2 with z. by apply gren_lookup.
      + apply (Bx_O (edual o) Hd'). rewrite <-E', <-Hhb. apply dO_b. eauto.
    - apply (Bx_O (edual o) Hd'). rewrite <-E'. apply dO_b. eauto.
  Qed.

  Local Lemma cut_ii o : o ∈ dom O → edual o ∈ dom (mren h Ψa') →
    ech o ∈ q''.1 ∧ ech o ∉ cimg h qa' ∧ ech o ∉ cimg hb (qb'.1 ∪ Kb, qb'.2).
  Proof.
    intros Ho Hd'. rewrite q''_C.
    assert (cimg h qa' ⊆ cimg h qa) as Hsub.
    { unfold cimg. rewrite qa'_C. intros c (c0 & -> & Hc0)%elem_of_map. apply elem_of_map_2. tss. }
    destruct (O_cases o Ho) as [Hv|(u & -> & Hu & HnU & HnU')].
    - pose proof (proj1 (dV o Hv)) as HU.
      assert (edual o ∈ dom UU) as HU'.
      { destruct (Bx_dom _ Hd') as [E'|[(? & _)|HE]]; [rewrite E'; apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup|done|].
        exfalso. apply E_sep in HE as (_ & _ & H). rewrite edual_edual in H. done. }
      destruct (Hcut o HU HU') as (Hq & Hca & Hcb). split_and!; [done|intros ?; by apply Hca, Hsub|].
      destruct (Kb_apart o Ho Hd'); done.
    - split_and!.
      + apply HCa, img_q, (Θq u Hu).
      + unfold cimg. rewrite qa'_C. intros (c & Ec & Hcc)%elem_of_map. apply elem_of_difference in Hcc as [Hcc Hnc].
        rewrite (ech_gch h u Hh) in Ec. assert (c = ech u) as ->.
        { apply Hrj; [exact Hcc|apply (Θq u Hu)|done]. }
        apply Hnc. apply fchans_elem. exists u. split; [apply (Θq u Hu)|done].
      + destruct (Kb_apart _ Ho Hd') as [?|Hc']; [done|]. exfalso.
        apply (Hab (ech (h u))); [apply img_q, (Θq u Hu)|done].
  Qed.

  Theorem cross_main : ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb ∧
    cutinv N h hb Ψa' Ψb' (ifilt (cU h hb Ψa' Ψb')) qa' (qb'.1 ∪ Kb, qb'.2) q'' ∧
    mle (ifilt (cU h hb Ψa' Ψb')) Ψ.
  Proof.
    assert (ifilt (cU h hb Ψa' Ψb') = mrecv_env (ifilt Umid) O) as Ei.
    { rewrite U'_eq. apply recv_U_iface; [apply A_Bx|apply AB_O]. }
    split; [apply cross_recv_offer|]. split; [|rewrite Ei; apply mle_cross]. constructor.
    - apply K1.
    - apply K1b.
    - rewrite L4b. apply map_disjoint_sym, RecvOut.recv_disj; [apply A_Bx| |].
      + intros o H1 H2. by apply (Bx_O o).
      + intros o H1 H2. apply (AB_O o); [rewrite dom_union_L; tss|done].
    - done.
    - rewrite U'_eq. apply recv_U_upair; [apply A_Bx|apply AB_O|apply upair_mid| |].
      + intros o en en' H1 H2. by destruct (arr2 o en en' H1 H2).
      + intros o Su yu S'' y'' H1 H2. apply lookup_mproj_Some in H1 as [f1 H1].
        apply RecvOut.mproj_union_lookup in H2 as [f2 H2]. by destruct (arr2 _ _ _ H1 H2) as [_ ?].
    - intros o en H. apply U'_entries in H as [H|H]; [|by apply (O_cap o)].
      apply Umid_lookup in H as [[-> ->]|[[-> ->]|[(_ & _ & _ & H)|H]]].
      + apply (Hc (hb ob) ((S0', x'), fm')). apply ob_U.
      + apply (Hc (h oa) ((S0, x), fm)). by apply A_lookup.
      + by apply (Hc o).
      + by apply (E_cap o).
    - intros o en H. apply U'_entries in H as [H|H]; [|by apply (mwf_mren h Ψout Hwo o)].
      apply Umid_lookup in H as [[-> ->]|[[-> ->]|[(_ & _ & _ & H)|H]]]; [apply fle_refl|apply fle_refl|by apply (Hw o)|].
      by apply (mwf_mren h Ψe Hwe o).
    - rewrite U'_eq. intros o H1 H2.
      destruct (recv_U_pairs _ _ _ o A_Bx AB_O H1 H2) as [[E1 E2]|[[E1 E2]|[E1 E2]]].
      + assert (∀ p, p ∈ dom Umid → edual p ∈ dom Umid → ech p ∈ q.1 ∧ ech p ∉ cimg h qa ∧ ech p ∉ cimg hb qb) as Hold.
        { intros p P1 P2. destruct (Umid_pair p P1 P2) as [[->| ->]|(_ & _ & HU & HU' & _)].
          - apply Hcut; [apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup|].
            rewrite <-Hob. apply elem_of_dom_2 with ((S0', x'), fm'). apply ob_U.
          - apply Hcut; [apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U|].
            rewrite Hob, edual_edual. apply elem_of_dom_2 with ((S0, x), fm). by apply A_lookup.
          - by apply Hcut. }
        destruct (Hold o E1 E2) as (Hq & Hca & Hcb). rewrite q''_C. split_and!; [done| |].
        * unfold cimg. rewrite qa'_C. intros (c & Ec & Hc')%elem_of_map. apply Hca. unfold cimg. rewrite Ec. apply elem_of_map_2. tss.
        * intros [?|(u & Eu & Hu & _)]%cimg_qb''; [done|].
          destruct (ech_eq o (hb u) Eu) as [E'|E']; apply (O_Umid (hb u)); [apply dO_b; eauto| |apply dO_b; eauto|];
            rewrite E'; done.
      + by apply cut_ii.
      + rewrite <-ech_edual. apply cut_ii; [done|by rewrite edual_edual].
    - intros o Ho. rewrite q''_C. apply Hf. rewrite Ei, (mle_dom _ _ mle_cross) in Ho. done.
  Qed.

  (** F2: side b receives side a's payload environment, renamed. *)
  Theorem cross_x : ooffer_x κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb Ψin_b.
  Proof.
    split; [apply wext_refl|]. exists S0', x', fm', m', T0', S'. split_and!.
    - done.
    - done.
    - apply SRb1.
    - apply SRb2.
    - simpl. split_and!; [by apply mwf_mren, mwf_mren|apply SRb2|].
      intros u en (_ & Hu)%inb_lookup. by apply (O_cap (hb u)).
    - apply SRb5.
    - done.
    - done.
  Qed.

  Theorem cross_flow u en : Ψout !! u = Some en → ∃ y, hb y = h u ∧ Ψin_b !! y = Some en.
  Proof.
    intros H. pose proof (O_lookup u en H) as HO.
    pose proof (elem_of_dom_2 _ _ _ HO) as (y & Ey & Hy)%dO_b.
    exists y. split; [done|]. apply inb_lookup. split; [done|]. by rewrite <-Ey.
  Qed.
End cross.
End CrossMsg.

(** [cut_cross_msg] at the payload environment of side a. *)
Theorem cut_cross_msg_x κ N ha hb ha' hb' Ψa Ψb Ψ Ψa' W qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xa :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' → dcomm hb' →
  istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  hb' ob = edual (ha' oa) → emap hb' wb = emap ha' wa →
  cinj hb' (fchans wb) → (∀ u b, u ∈ fends wb → b ∈ dom Ψb → hb' u = edual (hb' b) → u = edual b) →
  ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ Xa →
  Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
  ∃ Ψb' Kb Ψs' Xb, ooffer_x κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb Xb ∧
    cutinv N ha' hb' Ψa' Ψb' Ψs' qa' (qb'.1 ∪ Kb, qb'.2) q' ∧ mle Ψs' Ψ ∧
    ∀ u en, Xa !! u = Some en → ∃ y, hb' y = ha' u ∧ Xb !! y = Some en.
Proof.
  intros Hci Hcs Hha' Hhb' Hsta Hstb Haga Hagb Hob Hwv HR1 HR2 Ho HΨob HS' Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Haga Hci) as Hci1.
  pose proof (cutinv_sym _ _ _ _ _ _ _ _ _ (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hagb (cutinv_sym _ _ _ _ _ _ _ _ _ Hci1))) as Hci2.
  assert (csplit ha' hb' qa qb q) as Hcs2.
  { apply (csplit_ag ha); [done| |].
    - intros o Ho'. apply Haga. by apply elem_of_union_l.
    - apply csplit_sym. apply (csplit_ag hb); [done| |by apply csplit_sym].
      intros o Ho'. apply Hagb. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as Hsf.
  pose proof Hcs2 as (Hd1 & Hd2 & Hrj & _ & _ & _ & HCa & HCb & Hab).
  destruct Hci2 as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists _, _, _, _. split_and!.
  - eapply (CrossMsg.cross_x κ N ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm) (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xa) (Ψe := Ψe); eauto.
  - eapply (CrossMsg.cross_main κ N ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm) (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xa) (Ψe := Ψe); eauto.
  - eapply (CrossMsg.cross_main κ N ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm) (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xa) (Ψe := Ψe); eauto.
  - intros u en. eapply (CrossMsg.cross_flow κ N ha' hb' Ψa Ψb Ψ qa qb q qa' qb' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm) (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xa) (Ψe := Ψe); eauto.
Qed.

Theorem cut_cross_msg κ N ha hb ha' hb' Ψa Ψb Ψ Ψa' W qa qb q qa' qb' q' i j oa ob wa wb S0' x' fm' m' T0' S' :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm ha' → dcomm hb' →
  istep qa (EvOffer i (SSend oa wa)) qa' → istep qb (EvOffer j (SRecv ob wb)) qb' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → ha' o = ha o) →
  (∀ o, ech o ∈ live qb ∪ chans_of (mproj Ψb) → hb' o = hb o) →
  hb' ob = edual (ha' oa) → emap hb' wb = emap ha' wa →
  cinj hb' (fchans wb) → (∀ u b, u ∈ fends wb → b ∈ dom Ψb → hb' u = edual (hb' b) → u = edual b) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψa' W ∅ →
  Ψb !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (ha' oa) (emap ha' wa))) q' →
  ∃ Ψb' Kb Ψs', ooffer κ N qb.1 (SRecv ob wb) Ψb W Ψb' W Kb ∧
    cutinv N ha' hb' Ψa' Ψb' Ψs' qa' (qb'.1 ∪ Kb, qb'.2) q' ∧ mle Ψs' Ψ.
Proof.
  intros Hci Hcs Hha' Hhb' Hsta Hstb Haga Hagb Hob Hwv HR1 HR2 Ho HΨob HS' Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Haga Hci) as Hci1.
  pose proof (cutinv_sym _ _ _ _ _ _ _ _ _ (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hagb (cutinv_sym _ _ _ _ _ _ _ _ _ Hci1))) as Hci2.
  assert (csplit ha' hb' qa qb q) as Hcs2.
  { apply (csplit_ag ha); [done| |].
    - intros o Ho'. apply Haga. by apply elem_of_union_l.
    - apply csplit_sym. apply (csplit_ag hb); [done| |by apply csplit_sym].
      intros o Ho'. apply Hagb. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as Hsf.
  pose proof Hcs2 as (Hd1 & Hd2 & Hrj & _ & _ & _ & HCa & HCb & Hab).
  destruct Hci2 as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists _, _, _. eapply CrossMsg.cross_main; eauto.
Qed.
