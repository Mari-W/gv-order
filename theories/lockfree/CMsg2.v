(** * P-Connect runs, the cut invariant at a message on a fused pair (P_LF v2, stage 3, item 3)

    Side a sends on [oa] and receives the same value on [ob], with
    [ob] mapped to the dual of [oa]'s image: a composite sync on a channel
    both of whose ends side a holds. The algebra is the one of
    [CrossMsg] (lockfree/CMsg.v) with side b's receive replaced by side a's
    receive after its send. The receiver's interface is [Ψm], side a's
    interface after the send, and its map [h2] agrees with the send map [h]
    on the channels of [Ψm]. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen lockfree.CBack lockfree.CSplit lockfree.CCut lockfree.CMsg.

Local Ltac tss := timeout 20 set_solver.

Local Lemma mproj_union_lookup (A1 A2 : menv) o sx : (mproj A1 ∪ mproj A2) !! o = Some sx ↔ ∃ fm', (A1 ∪ A2) !! o = Some (sx, fm').
Proof. unfold mproj. rewrite <-map_fmap_union. fold (mproj (A1 ∪ A2)). apply lookup_mproj_Some. Qed.

Local Lemma recv_disj (A Bx Bm : menv) : A ##ₘ Bx → dom Bx ## dom Bm → dom A ## dom Bm → mrecv_env A Bm ##ₘ Bx.
Proof.
  intros H1 H2 H3. apply map_disjoint_spec. intros o z1 z2 Hz1 Hz2.
  apply (mrecv_env_lookup _ _ _ _ H3) in Hz1 as [[Hz1 _]|[Hz1 _]].
  - by apply (proj1 (map_disjoint_spec _ _) H1 o z1 z2).
  - apply (H2 o); by eapply elem_of_dom_2.
Qed.

Lemma ifilt_ghost (U0 G : menv) : (∀ o, o ∈ dom G → edual o ∈ dom G) → dom G ## dom U0 →
  ifilt (U0 ∪ G) = ifilt U0.
Proof.
  intros Hcl Hdj. apply map_eq. intros o. apply option_eq. intros en.
  rewrite !ifilt_lookup, dom_union_L, lookup_union_Some_raw. split.
  - intros [[H1|[H1 H2]] H3].
    + split; [done|]. tss.
    + exfalso. apply H3. apply elem_of_union_r. apply Hcl. by eapply elem_of_dom_2.
  - intros [H1 H2]. split; [by left|]. intros [H3|H3]%elem_of_union; [done|].
    apply Hcl in H3. rewrite edual_edual in H3. apply (Hdj o); [done|by eapply elem_of_dom_2].
Qed.

Module TwoMsg.
Section two.
  Context (κ : ctable) (N : fuel) (h h2 hb : cend → cend) (Ψa Ψb Ψ : menv) (qa qb q qm qa' q'' : config).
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
  Context (Hst : istep qa (EvOffer i (SSend oa wa)) qm) (Hstm : istep qm (EvOffer j (SRecv ob wb)) qa')
    (Hst' : istep q (EvSync i j (SSend (h oa) (emap h wa))) q'').
  Context (Hh2 : dcomm h2) (Hag2 : ∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) ∪ fchans wa → h2 o = h o).
  Context (Hob : h2 ob = edual (h oa)) (Hwv : emap h2 wb = emap h wa).
  Context (S0 : sty) (x : point) (fm : fuel * fuel) (m : nat) (T0 : ty) (S : sty)
    (Ψv Ψr : menv) (Θe Σe : senv) (Ψout Ψe : menv).
  Context (HΨo : Ψa !! oa = Some ((S0, x), fm)) (HS : unfoldS S0 = SSeq (SSnd m T0) S)
    (Hvr : Ψv ##ₘ Ψr) (Hdel : delete oa Ψa = Ψv ∪ Ψr)
    (HΘ : ∀ o', o' ∈ dom Θe ↔ o' ∈ fends wa ∧ ech o' ∈ qa.1) (Hss : send_split (mproj Ψa) Σe Θe)
    (Hpo : mproj Ψout = mproj Ψv ∪ Θe) (Hpe : mproj Ψe = Σe)
    (Hhop : mhop Ψv Ψout) (Hext : mext N Θe Ψout Ψe) (Hwo : mwf Ψout) (Hwe : mwf Ψe)
    (HV : ∀ j, Vm κ (Some N) j W Ψout (payload_at m T0 x) wa).
  (** The pulled back value: injective on ends, and an arriving end whose
      image is dual to the image of an end on a restricted channel of side a
      is its dual (fused interface ends may come back as two side ends:
      ghost pairs, below). *)
  Context (HR1 : ∀ u u', u ∈ fends wb → u' ∈ fends wb → h2 u = h2 u' → u = u')
    (HRc : ∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ y ∈ dom (<[oa := ((S, pt_shift 1 x), (fm.2, fm.2))]> (Ψr ∪ Ψe))) →
       ech (h2 y) ∈ cimg h qa → h2 u = edual (h2 y) → u = edual y).
  Context (S0' : sty) (x' : point) (fm' : fuel * fuel) (m' : nat) (T0' : ty) (S' : sty)
    (HΨob : (<[oa := ((S, pt_shift 1 x), (fm.2, fm.2))]> (Ψr ∪ Ψe)) !! ob = Some ((S0', x'), fm'))
    (HS' : unfoldS S0' = SSeq (SRcv m' T0') S').

  Local Notation UU := (cU h hb Ψa Ψb).
  Local Notation B := (mren hb Ψb).
  Local Notation V := (mren h Ψv).
  Local Notation E := (mren h Ψe).
  Local Notation O := (mren h Ψout).

  Local Lemma qm_C : qm.1 = qa.1 ∖ fchans wa.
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

  Local Definition Ψm : menv := <[oa := newe]> (Ψr ∪ Ψe).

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

  Local Lemma dA' u : u ∈ dom Ψm → (u ∈ dom Ψa ∧ (u = oa ∨ u ∈ dom Ψr)) ∨ u ∈ dom Σe.
  Proof.
    unfold Ψm. rewrite dom_insert_L, dom_union_L, dom_e. intros [Hu|Hu]%elem_of_union; [|apply elem_of_union in Hu as [Hu|Hu]].
    - apply elem_of_singleton in Hu as ->. left. split; [by eapply elem_of_dom_2|by left].
    - left. split; [apply (dr _ Hu)|by right].
    - by right.
  Qed.

  Local Lemma K1 : kinj h Ψm.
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

  Local Lemma A'_lookup o en : mren h Ψm !! o = Some en ↔
    (o = h oa ∧ en = newe) ∨ (o ≠ h oa ∧ (mren h Ψr !! o = Some en ∨ E !! o = Some en)).
  Proof.
    assert (kinj h (Ψr ∪ Ψe)) as Hk by (apply (kinj_mono _ Ψm); [unfold Ψm; rewrite dom_insert_L; tss|apply K1]).
    unfold Ψm. rewrite (gren_insert h _ oa newe K1), (gren_union h Ψr Ψe Hk), lookup_insert_Some.
    rewrite lookup_union_Some_raw. split.
    - intros [[<- <-]|[Hne [H|[_ H]]]]; [by left|by right; split; [|left]|by right; split; [|right]].
    - intros [[-> ->]|[Hne [H|H]]]; [by left|right; split; [done|by left]|right; split; [done|right]].
      split; [|done]. apply eq_None_not_Some. intros [z Hz]. apply R_lookup in Hz as [Hz _].
      apply elem_of_dom_2 in Hz. apply elem_of_dom_2 in H. by apply E_sep in H as (_ & ? & _).
  Qed.

  Local Lemma K2 : mren h Ψm ##ₘ B.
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
  (* RECEIVER *)
  (** The receive end: an end of side a's interface, fused with [oa]. *)
  Local Lemma qa'_C : qa'.1 = qm.1.
  Proof. rewrite (proj1 (offer_C_eq _ _ _ _ Hstm)). simpl. tss. Qed.

  Local Lemma q''_C : q''.1 = q.1.
  Proof. by inversion Hst'. Qed.

  Local Lemma oa_ch : ech oa ∈ chans_of (mproj Ψa).
  Proof. apply chans_mproj. by eapply elem_of_dom_2. Qed.

  Local Lemma ag_m u : u ∈ dom Ψm → h2 u = h u.
  Proof.
    intros Hu. apply Hag2. apply dA' in Hu as [[Hu _]|Hu].
    - apply elem_of_union_l, elem_of_union_r. by apply chans_mproj.
    - apply elem_of_union_r. destruct (Σq u Hu) as (H1 & _ & _). apply fchans_elem.
      exists (edual u). split; [apply (Θq _ H1)|by rewrite ech_edual].
  Qed.

  Local Lemma oa_ne : ob ≠ oa.
  Proof.
    intros ->. pose proof Hob as Hob'. pose proof oa_ch as Hc0. rewrite (Hag2 oa) in Hob' by tss. by apply (edual_ne (h oa)).
  Qed.

  Local Lemma ob_dm : ob ∈ dom Ψm.
  Proof. by eapply elem_of_dom_2. Qed.

  Local Lemma hob : h ob = edual (h oa).
  Proof. rewrite <-(ag_m ob ob_dm). exact Hob. Qed.

  Local Lemma ob_r : Ψr !! ob = Some ((S0', x'), fm').
  Proof.
    pose proof HΨob as H. rewrite lookup_insert_ne in H by (intros E'; apply oa_ne; by rewrite E').
    apply lookup_union_Some_raw in H as [H|[_ H]]; [done|]. exfalso.
    assert (ob ∈ dom Σe) as HΣ by (rewrite <-dom_e; by eapply elem_of_dom_2).
    destruct (Σq ob HΣ) as (_ & _ & Hq).
    apply (U_cimg (h oa)); [apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup|].
    rewrite <-ech_edual, <-hob. by apply img_q.
  Qed.

  Local Lemma ob_U : mren h Ψr !! h2 ob = Some ((S0', x'), fm') ∧ UU !! h2 ob = Some ((S0', x'), fm').
  Proof.
    rewrite Hob, <-hob. split; [by apply gren_lookup; [apply kr|apply ob_r]|].
    apply A_lookup. by destruct (Lr _ _ ob_r).
  Qed.

  Local Lemma pair0 : mpair N ((S0, x), fm) ((S0', x'), fm') ∧ x' = x‾.
  Proof.
    pose proof (A_lookup _ _ HΨo) as H1. pose proof (proj2 ob_U) as H2. rewrite <-(edual_edual (h oa)), <-Hob in H1.
    destruct (Hp (h2 ob) _ _ H2 H1) as [Hm Hpt].
    split; [by apply mpair_sym|]. simpl in Hpt. rewrite Hpt, pt_dual_dual. done.
  Qed.

  Local Lemma pair0' : m' = m ∧ crT T0 T0' ∧ ssub (dual S) S'.
  Proof. destruct pair0 as [[_ Hss'] _]. by apply (pdual_snd S0 S0' m T0 S m' T0' S'). Qed.

  Local Definition newb : mentry := ((S', pt_shift 1 x'), (fm'.2, fm'.2)).
  Local Definition Ψm1 : menv := <[ob := newb]> Ψm.

  Local Lemma dO o : o ∈ dom O ↔ ∃ u, o = h u ∧ u ∈ dom Ψout.
  Proof. rewrite (gren_dom h Ψout ko), elem_of_map. done. Qed.

  Local Lemma dO_b o : o ∈ dom O ↔ ∃ u, o = h2 u ∧ u ∈ fends wb.
  Proof.
    assert (dom O = set_map h2 (fends wb)) as E'.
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

  (** The input of side a's receive, pulled back. *)
  Local Definition gb : cend → cend := linv h2 (fends wb).
  Local Definition Ψin_a : menv := mren gb O.
  Local Definition Ψa2 : menv := mrecv_env Ψm1 Ψin_a.
  Local Definition Ka : gset chan := recv_back (mproj Ψm1) (mproj Ψin_a).

  Local Lemma R1e u u' : u ∈ fends wb → u' ∈ fends wb → h2 u = h2 u' → u = u'.
  Proof. apply HR1. Qed.

  Local Lemma gb_left u : u ∈ fends wb → gb (h2 u) = u.
  Proof. intros Hu. unfold gb. apply linv_left; [|done]. intros o o' H1 H2. by apply R1e. Qed.

  Local Lemma kgb : kinj gb O.
  Proof.
    intros o1 o2 v1 v2 H1 H2 E'. apply elem_of_dom_2, dO_b in H1 as (u1 & -> & Hu1).
    apply elem_of_dom_2, dO_b in H2 as (u2 & -> & Hu2). rewrite !gb_left in E' by done. by subst.
  Qed.

  Local Lemma inb_lookup u en : Ψin_a !! u = Some en ↔ u ∈ fends wb ∧ O !! h2 u = Some en.
  Proof.
    split.
    - intros (o & -> & Ho)%gren_lookup_inv. pose proof (elem_of_dom_2 _ _ _ Ho) as (u & -> & Hu)%dO_b.
      rewrite gb_left by done. done.
    - intros [Hu Ho]. rewrite <-(gb_left u Hu). unfold Ψin_a. by apply gren_lookup; [apply kgb|].
  Qed.

  Local Lemma dinb u : u ∈ dom Ψin_a ↔ u ∈ fends wb.
  Proof.
    split.
    - intros (en & Hen)%elem_of_dom. by apply inb_lookup in Hen as [? _].
    - intros Hu. assert (h2 u ∈ dom O) as (en & Hen)%elem_of_dom by (apply dO_b; eauto).
      apply elem_of_dom_2 with en. by apply inb_lookup.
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

  Local Lemma Bx_dom o : o ∈ dom (mren h Ψm) → o = h oa ∨ (o ∈ dom UU ∧ o ∉ dom V ∧ o ∉ dom B) ∨ o ∈ dom E.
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

  Local Lemma Bx_O o : o ∈ dom (mren h Ψm) → o ∉ dom O.
  Proof.
    intros Ho Ho'. destruct (Bx_dom o Ho) as [->|[(HU & Hv & _)|HE]]; [by apply oa_O| |by apply (O_V_E o)].
    destruct (O_cases o Ho') as [?|(u & _ & _ & Hn & _)]; done.
  Qed.

  Local Lemma Bx_B o : o ∈ dom (mren h Ψm) → o ∉ dom B.
  Proof.
    intros Ho Hb. destruct (Bx_dom o Ho) as [->|[(_ & _ & ?)|HE]]; [by apply oa_B|done|].
    apply E_sep in HE as (_ & HnU & _). by apply HnU, B_U.
  Qed.

  Local Lemma p_V : h2 ob ∉ dom V.
  Proof. by destruct (R_lookup _ _ (proj1 ob_U)) as (_ & ? & _). Qed.

  Local Lemma p_U : h2 ob ∈ dom UU.
  Proof. apply elem_of_dom_2 with ((S0', x'), fm'). apply ob_U. Qed.

  Local Lemma oa_U : h oa ∈ dom UU.
  Proof. apply elem_of_dom_2 with ((S0, x), fm). by apply A_lookup. Qed.

  Local Lemma p_oa : h2 ob ≠ h oa.
  Proof. rewrite Hob. apply edual_ne. Qed.

  Local Lemma gch_qm c : c ∈ live qm → gch h2 c = gch h c.
  Proof. intros Hc0. unfold gch. rewrite Hag2; [done|]. simpl. tss. Qed.

  Local Lemma cimg_qm : cimg h qm ⊆ cimg h qa.
  Proof. unfold cimg. rewrite qm_C. intros c (c0 & -> & Hc0)%elem_of_map. apply elem_of_map_2. tss. Qed.

  (** Side a's interface after the send, at the receiver's map. *)
  Local Lemma hu_Ab u : u ∈ fends wb → u ∉ dom Ψm.
  Proof.
    intros Hu Hm. apply (Bx_O (h2 u)); [|apply dO_b; eauto].
    rewrite (ag_m u Hm). by apply gren_dom_in; [apply K1|].
  Qed.

  Local Lemma km2 : kinj h2 Ψm.
  Proof.
    intros u1 u2 v1 v2 H1 H2 E'. rewrite (ag_m u1), (ag_m u2) in E' by (by eapply elem_of_dom_2).
    by apply (K1 u1 u2 v1 v2).
  Qed.

  Local Lemma kb1 : kinj h2 Ψm1.
  Proof. unfold Ψm1. apply kinj_insert_in; [apply ob_dm|apply km2]. Qed.

  Local Lemma dΨm1 : dom Ψm1 = dom Ψm.
  Proof. unfold Ψm1. rewrite dom_insert_L. pose proof ob_dm. tss. Qed.

  Local Lemma mren_m : mren h2 Ψm = mren h Ψm.
  Proof. apply gren_ext. intros o Ho. by apply ag_m. Qed.

  Local Lemma Bk1_eq : mren h2 Ψm1 = <[h2 ob := newb]> (mren h Ψm).
  Proof. unfold Ψm1. rewrite gren_insert by apply kb1. by rewrite mren_m. Qed.

  Local Lemma hob_m : h2 ob ∈ dom (mren h Ψm).
  Proof. rewrite (ag_m ob ob_dm). apply gren_dom_in; [apply K1|apply ob_dm]. Qed.

  Local Lemma dBk1 : dom (mren h2 Ψm1) = dom (mren h Ψm).
  Proof. rewrite Bk1_eq, dom_insert_L. pose proof hob_m. tss. Qed.

  Local Lemma Am_lookup o en : mren h Ψm !! o = Some en → o ≠ h oa → o ∉ dom E → UU !! o = Some en ∧ o ∉ dom V.
  Proof.
    intros H Hne HnE. apply A'_lookup in H as [[? _]|[_ [H|H]]]; [done| |by destruct HnE; eapply elem_of_dom_2].
    by destruct (R_lookup _ _ H) as (? & ? & _).
  Qed.

  Local Lemma transfer_b u en : u ∈ fends wb → (Ψm1 ∪ Ψin_a) !! edual u = Some en →
    (mren h2 Ψm1 ∪ O) !! edual (h2 u) = Some en.
  Proof.
    intros Hu H. apply lookup_union_Some_raw in H as [H|[Hn H]].
    - apply lookup_union_Some_l. rewrite <-Hh2. by apply gren_lookup; [apply kb1|].
    - apply inb_lookup in H as [Hu' H]. rewrite Hh2 in H. apply lookup_union_Some_raw. right. split; [|done].
      apply eq_None_not_Some. intros [z Hz]. apply elem_of_dom_2 in Hz. rewrite dBk1 in Hz.
      apply (Bx_O _ Hz). by eapply elem_of_dom_2.
  Qed.

  (** An arriving end and its dual end, held by side a or arriving too. *)
  Local Lemma arr_pair o en en' : O !! o = Some en → (mren h2 Ψm1 ∪ O) !! edual o = Some en' →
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
        assert (UU !! edual (h v) = Some en') as HU'.
        { apply Am_lookup in Ho' as [? _]; [done| |].
          - intros E'. apply p_V. rewrite Hob, <-E', edual_edual. done.
          - intros HE. apply E_sep in HE as (Hc' & _). rewrite ech_edual in Hc'.
            apply (U_cimg (h v)); [by apply dV|done]. }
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
      + rewrite Bk1_eq in Ho'. apply lookup_insert_Some in Ho' as [[E' _]|[_ Ho']].
        { exfalso. apply HnU'. rewrite <-E'. apply p_U. }
        apply A'_lookup in Ho' as [[E' _]|[_ [Ho'|HE]]].
        { exfalso. apply HnU'. rewrite E'. apply oa_U. }
        { exfalso. apply HnU'. apply R_lookup in Ho' as [Ho' _]. by eapply elem_of_dom_2. }
        apply gren_lookup_inv in HE as (s & E2 & Hs). rewrite <-Hh in E2.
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
        * rewrite <-Hpe in Hl'. apply lookup_mproj_Some in Hl' as [f' Hl']. rewrite Hs in Hl'.
          injection Hl' as ->. done.
        * exfalso. rewrite <-Hpe in Hn'. unfold mproj in Hn'. rewrite lookup_fmap, Hs in Hn'. done.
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

  (** The receive offer of side a. *)
  Local Lemma SRb1 : set_map ech (dom Ψin_a) ## qm.1.
  Proof.
    intros c (u & -> & Hu)%elem_of_map Hq. apply dinb in Hu.
    assert (h2 u = h u) as Eh by (apply Hag2; apply elem_of_union_l, elem_of_union_l, live_l; done).
    rewrite qm_C in Hq. apply elem_of_difference in Hq as [Hqa Hnw].
    destruct (O_cases (h2 u) ltac:(apply dO_b; eauto)) as [Hv|(u' & E' & Hu' & _)].
    - apply (U_cimg (h2 u)); [by apply dV|]. rewrite Eh. by apply img_q.
    - rewrite Eh in E'. assert (u = u') as <- by (apply inj_q; [done|apply (Θq _ Hu')|done]).
      apply Hnw. apply fchans_elem. exists u. split; [apply (Θq _ Hu')|done].
  Qed.

  Local Lemma SRb2 : recv_ok (mproj Ψm1) (mproj Ψin_a) ∧ mrecv_ok N Ψm1 Ψin_a.
  Proof.
    split; [split|].
    - intros u. rewrite !dom_mproj, dinb, dΨm1. apply hu_Ab.
    - intros u Su yu S'' y'' H1 H2. apply lookup_mproj_Some in H1 as [f1 H1]. apply inb_lookup in H1 as [Hu H1].
      apply mproj_union_lookup in H2 as [f2 H2]. apply (transfer_b u _ Hu) in H2.
      destruct (arr_pair _ _ _ H1 H2) as [Hm Hpt]. split; [done|]. by apply mpair_sdual in Hm.
    - intros u en en' H1 H2. apply inb_lookup in H1 as [Hu H1]. apply (transfer_b u _ Hu) in H2.
      by destruct (arr_pair _ _ _ H1 H2).
  Qed.

  Local Lemma SRb5 jj : Vm κ (Some N) jj W Ψin_a (payload_at m' T0' x') wb.
  Proof.
    destruct pair0' as (Em & Hcr & _). rewrite Em, (proj2 pair0), payload_at_dual.
    apply Vm_payload_crT_cm with T0; [done|].
    assert (emap gb (emap h2 wb) = wb) as E'.
    { rewrite emap_emap. rewrite <-(emap_id wb) at 2. apply emap_ext_on. intros u Hu. simpl. by apply gb_left. }
    rewrite <-E', Hwv. apply Vm_rename; [apply kgb|]. apply Vm_rename; [apply ko|apply HV].
  Qed.

  Theorem two_recv_offer : ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa2 W Ka.
  Proof.
    split; [apply wext_refl|]. exists S0', x', fm', m', T0', S', Ψin_a. split_and!.
    - exact HΨob.
    - done.
    - apply SRb1.
    - apply SRb2.
    - simpl. split_and!; [by apply mwf_mren, mwf_mren|apply SRb2|].
      intros u en (_ & Hu)%inb_lookup. by apply (O_cap (h2 u)).
    - apply SRb5.
    - done.
    - done.
  Qed.

  (** The new U. *)
  Local Lemma dΨa2 u : u ∈ dom Ψa2 → u ∈ dom Ψm ∨ u ∈ fends wb.
  Proof.
    intros (en & Hen)%elem_of_dom. unfold Ψa2 in Hen.
    assert (dom Ψm1 ## dom Ψin_a) as Hdj by (intros u' H1 H2; rewrite dΨm1 in H1; apply dinb in H2; by apply (hu_Ab u')).
    apply (mrecv_env_lookup _ _ _ _ Hdj) in Hen as [[H _]|[H _]].
    - left. rewrite <-dΨm1. by eapply elem_of_dom_2.
    - right. by apply inb_lookup in H as [? _].
  Qed.

  Local Lemma K1b : kinj h2 Ψa2.
  Proof.
    intros u1 u2 v1 v2 H1 H2 E'. apply elem_of_dom_2, dΨa2 in H1, H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    - apply elem_of_dom in H1 as [z1 Hz1], H2 as [z2 Hz2]. by apply (km2 u1 u2 z1 z2).
    - exfalso. apply (Bx_O (h2 u2)); [|apply dO_b; eauto]. rewrite <-E', (ag_m u1 H1).
      by apply gren_dom_in; [apply K1|].
    - exfalso. apply (Bx_O (h2 u1)); [|apply dO_b; eauto]. rewrite E', (ag_m u2 H2).
      by apply gren_dom_in; [apply K1|].
    - by apply R1e.
  Qed.

  Local Lemma dA1b o : o ∈ dom (mren h2 Ψm1) ↔ ∃ b, o = h2 b ∧ b ∈ dom Ψm.
  Proof. rewrite (gren_dom h2 Ψm1 kb1), elem_of_map, dΨm1. done. Qed.

  Local Notation Am := (mren h2 Ψm1).
  Local Notation MR := (mrecv_env (mren h2 Ψm1) O).

  Local Lemma Hdj_mi : dom Ψm1 ## dom Ψin_a.
  Proof. intros u' H1 H2. rewrite dΨm1 in H1. apply dinb in H2. by apply (hu_Ab u'). Qed.

  Local Lemma Hdj_AO : dom Am ## dom O.
  Proof. intros o H1 H2. rewrite dBk1 in H1. by apply (Bx_O o). Qed.

  (** The ends side a keeps after its receive. *)
  Local Lemma kept x0 : x0 ∈ dom Ψa2 → (x0 ∈ dom Ψm ∨ x0 ∈ fends wb) ∧ edual x0 ∉ fends wb ∧ (x0 ∈ fends wb → edual x0 ∉ dom Ψm).
  Proof.
    intros (en & Hen)%elem_of_dom. unfold Ψa2 in Hen.
    apply (mrecv_env_lookup _ _ _ _ Hdj_mi) in Hen as [[H1 H2]|(H1 & H2 & H3)].
    - apply elem_of_dom_2 in H1. rewrite dΨm1 in H1. split_and!; [by left|by rewrite <-dinb|].
      intros Hx. by destruct (hu_Ab x0 Hx).
    - apply elem_of_dom_2 in H1. rewrite dinb in H1. rewrite dinb in H3. rewrite dΨm1 in H2.
      split_and!; [by right|done|done].
  Qed.

  Local Lemma inj_mw x0 y0 : x0 ∈ dom Ψm ∨ x0 ∈ fends wb → y0 ∈ dom Ψm ∨ y0 ∈ fends wb → h2 x0 = h2 y0 → x0 = y0.
  Proof.
    intros [Hx|Hx] [Hy|Hy] E'.
    - apply elem_of_dom in Hx as [z1 Hz1], Hy as [z2 Hz2]. by apply (km2 x0 y0 z1 z2).
    - exfalso. apply (Bx_O (h2 y0)); [|apply dO_b; eauto]. rewrite <-E', (ag_m x0 Hx). by apply gren_dom_in; [apply K1|].
    - exfalso. apply (Bx_O (h2 x0)); [|apply dO_b; eauto]. rewrite E', (ag_m y0 Hy). by apply gren_dom_in; [apply K1|].
    - by apply R1e.
  Qed.

  Local Lemma A2_entries o en : mren h2 Ψa2 !! o = Some en → Am !! o = Some en ∨ O !! o = Some en.
  Proof.
    intros (u & -> & Hu)%gren_lookup_inv. unfold Ψa2 in Hu.
    apply (mrecv_env_lookup _ _ _ _ Hdj_mi) in Hu as [[H1 _]|(H1 & _ & _)].
    - left. by apply gren_lookup; [apply kb1|].
    - right. by apply inb_lookup in H1 as [_ H1].
  Qed.

  Local Lemma A2_kept o : o ∈ dom (mren h2 Ψa2) → ∃ x0, o = h2 x0 ∧ x0 ∈ dom Ψa2.
  Proof. rewrite (gren_dom h2 Ψa2 K1b), elem_of_map. done. Qed.

  Local Lemma A2_in x0 : x0 ∈ dom Ψa2 → h2 x0 ∈ dom (mren h2 Ψa2).
  Proof. intros Hx. rewrite (gren_dom h2 Ψa2 K1b). by apply elem_of_map_2. Qed.

  (** Every end the composite keeps, side a keeps, at the same entry. *)
  Local Lemma keep_sub : MR ⊆ mren h2 Ψa2.
  Proof.
    apply map_subseteq_spec. intros o en. rewrite (mrecv_env_lookup _ _ _ _ Hdj_AO).
    intros [[H1 H2]|(H1 & H2 & H3)].
    - apply gren_lookup_inv in H1 as (b & -> & Hb). apply gren_lookup; [apply K1b|].
      apply (mrecv_env_lookup _ _ _ _ Hdj_mi). left. split; [done|]. intros Hdb. apply dinb in Hdb.
      apply H2. rewrite <-Hh2. apply dO_b. eauto.
    - pose proof (elem_of_dom_2 _ _ _ H1) as (u & -> & Hu)%dO_b. apply gren_lookup; [apply K1b|].
      apply (mrecv_env_lookup _ _ _ _ Hdj_mi). right. split_and!.
      + by apply inb_lookup.
      + intros Hd'. apply H2. rewrite <-Hh2. apply dA1b. exists (edual u). split; [done|by rewrite <-dΨm1].
      + intros Hd'. apply dinb in Hd'. apply H3. rewrite <-Hh2. apply dO_b. eauto.
  Qed.

  (** Ghost pairs: two ends of a composite channel that side a holds on two
      different channels, both kept by side a and dropped by the composite. *)
  Local Definition G : menv := filter (λ kv : cend * mentry, kv.1 ∉ dom MR) (mren h2 Ψa2).

  Local Lemma G_lookup o en : G !! o = Some en ↔ mren h2 Ψa2 !! o = Some en ∧ o ∉ dom MR.
  Proof. unfold G. rewrite map_lookup_filter_Some. done. Qed.

  Local Lemma L4b : mren h2 Ψa2 = MR ∪ G.
  Proof.
    apply map_eq. intros o. apply option_eq. intros en. rewrite lookup_union_Some_raw, G_lookup. split.
    - intros H. destruct (MR !! o) as [en'|] eqn:E1.
      + left. pose proof (proj1 (map_subseteq_spec _ _) keep_sub o en' E1) as E2. rewrite H in E2. by injection E2 as ->.
      + right. split; [done|]. split; [done|]. by apply not_elem_of_dom.
    - intros [H|[_ [H _]]]; [|done]. by apply (proj1 (map_subseteq_spec _ _) keep_sub).
  Qed.

  Local Lemma G_dropped o : o ∈ dom G → (o ∈ dom O ∨ (o ∈ dom Am ∧ edual o ∈ dom O)) ∧ edual o ∈ dom Am ∪ dom O.
  Proof.
    intros (en & (H1 & H2)%G_lookup)%elem_of_dom. destruct (A2_entries _ _ H1) as [Ha|Ho].
    - assert (edual o ∈ dom O) as Hdd.
      { destruct (decide (edual o ∈ dom O)) as [|Hn]; [done|]. exfalso. apply H2.
        apply elem_of_dom_2 with en. apply (mrecv_env_lookup _ _ _ _ Hdj_AO). by left. }
      split; [right; split; [by eapply elem_of_dom_2|done]|tss].
    - split; [left; by eapply elem_of_dom_2|].
      destruct (decide (edual o ∈ dom Am ∪ dom O)) as [|Hn]; [done|]. exfalso. apply H2.
      apply elem_of_dom_2 with en. apply (mrecv_env_lookup _ _ _ _ Hdj_AO). right. split_and!; [done|tss|tss].
  Qed.

  Local Lemma G_in o : o ∈ dom G → o ∈ dom (mren h2 Ψa2).
  Proof. intros (en & (H1 & _)%G_lookup)%elem_of_dom. by eapply elem_of_dom_2. Qed.

  Local Lemma G_notMR o : o ∈ dom G → o ∉ dom MR.
  Proof. intros (en & (_ & H2)%G_lookup)%elem_of_dom. done. Qed.

  Local Lemma dom_AO o : o ∈ dom Am ∪ dom O → ∃ y0, o = h2 y0 ∧ (y0 ∈ dom Ψm ∨ y0 ∈ fends wb).
  Proof.
    intros [Ho|Ho]%elem_of_union.
    - apply dA1b in Ho as (b & -> & Hb). eauto.
    - apply dO_b in Ho as (u & -> & Hu). eauto.
  Qed.

  Local Lemma G_dual o : o ∈ dom G → edual o ∈ dom G.
  Proof.
    intros Ho. destruct (G_dropped o Ho) as [Hcc Hdd]. pose proof (G_notMR o Ho) as HnM.
    destruct (A2_kept o (G_in o Ho)) as (x0 & -> & Hx). destruct (kept x0 Hx) as (Hx1 & Hx2 & Hx3).
    destruct (dom_AO _ Hdd) as (y0 & Ey & Hy).
    assert (edual y0 ∉ fends wb ∧ (y0 ∈ fends wb → edual y0 ∉ dom Ψm)) as [Hy2 Hy3].
    { split.
      - intros Hy'. assert (x0 = edual y0) as ->.
        { apply inj_mw; [done|by right|]. by rewrite Hh2, <-Ey, edual_edual. }
        rewrite edual_edual in Hx2, Hx3. destruct Hy as [Hy|Hy]; [|done]. by apply Hx3.
      - intros Hyw Hy'. assert (x0 = edual y0) as ->.
        { apply inj_mw; [done|by left|]. by rewrite Hh2, <-Ey, edual_edual. }
        rewrite edual_edual in Hx2. done. }
    assert (y0 ∈ dom Ψa2) as Hya.
    { assert (y0 ∈ dom Ψm1 ∨ y0 ∈ dom Ψin_a) as Hy' by (rewrite dΨm1, dinb; done).
      destruct Hy' as [Hy'|Hy'].
      - apply elem_of_dom in Hy' as [z Hz]. apply elem_of_dom_2 with z.
        apply (mrecv_env_lookup _ _ _ _ Hdj_mi). left. split; [done|by rewrite dinb].
      - pose proof Hy' as Hyw. apply dinb in Hyw. apply elem_of_dom in Hy' as [z Hz]. apply elem_of_dom_2 with z.
        apply (mrecv_env_lookup _ _ _ _ Hdj_mi). right. split_and!; [done|rewrite dΨm1; by apply Hy3|by rewrite dinb]. }
    apply elem_of_dom. pose proof (A2_in y0 Hya) as (en & Hen)%elem_of_dom. exists en. apply G_lookup.
    rewrite Ey. split; [done|]. rewrite <-Ey. intros (z & Hz)%elem_of_dom.
    apply (mrecv_env_lookup _ _ _ _ Hdj_AO) in Hz as [[Hz' H2]|(_ & H2 & H3)].
    - rewrite edual_edual in H2. destruct Hcc as [Hcc|[_ Hcc]]; [done|].
      apply (Hdj_AO (edual (h2 x0))); [apply elem_of_dom_2 with z; exact Hz'|done].
    - rewrite edual_edual in H2, H3. destruct Hcc as [Hcc|[Hcc _]]; done.
  Qed.

  Local Lemma A_Bx : mren h2 Ψm1 ##ₘ B.
  Proof. apply map_disjoint_dom. intros o H1 H2. rewrite dBk1 in H1. by apply (Bx_B o). Qed.

  Local Lemma AB_O : dom (mren h2 Ψm1 ∪ B) ## dom O.
  Proof.
    intros o H1 H2. rewrite dom_union_L in H1. apply elem_of_union in H1 as [H1|H1].
    - rewrite dBk1 in H1. by apply (Bx_O o).
    - by apply (O_B o).
  Qed.

  Local Lemma A2_B : mren h2 Ψa2 ##ₘ B.
  Proof.
    apply map_disjoint_spec. intros o z1 z2 H1 H2. apply A2_entries in H1 as [H1|H1].
    - by apply (proj1 (map_disjoint_spec _ _) A_Bx o z1 z2).
    - apply (O_B o); by eapply elem_of_dom_2.
  Qed.

  Local Lemma G_B : G ##ₘ B.
  Proof.
    apply map_disjoint_spec. intros o z1 z2 (H1 & _)%G_lookup H2.
    by apply (proj1 (map_disjoint_spec _ _) A2_B o z1 z2).
  Qed.

  Local Lemma G_U0 : dom G ## dom (MR ∪ B).
  Proof.
    intros o H1 H2. rewrite dom_union_L in H2. apply elem_of_union in H2 as [H2|H2]; [by apply (G_notMR o)|].
    apply elem_of_dom in H1 as [z1 H1], H2 as [z2 H2]. by apply (proj1 (map_disjoint_spec _ _) G_B o z1 z2).
  Qed.

  Local Lemma U'_eq : cU h2 hb Ψa2 Ψb = (MR ∪ B) ∪ G.
  Proof.
    unfold cU. rewrite L4b. rewrite <-(map_union_assoc MR G B), (map_union_comm G B) by apply G_B.
    by rewrite map_union_assoc.
  Qed.
  Local Notation Umid := (mren h2 Ψm1 ∪ B).

  Local Lemma R_B o : o ∈ dom (mren h Ψr) → o ∉ dom B.
  Proof.
    intros (en & H)%elem_of_dom (z & Hz)%elem_of_dom. apply gren_lookup_inv in H as (u & -> & Hu).
    destruct (Lr u en Hu) as [Ha _]. apply gren_lookup with (h := h) in Ha; [|done].
    by apply (proj1 (map_disjoint_spec _ _) Hd (h u) en z).
  Qed.

  Local Lemma U_E o : o ∈ dom UU → o ∉ dom E ∧ edual o ∉ dom E.
  Proof.
    intros Ho. split; intros HE; apply E_sep in HE as (_ & H1 & H2); [done|]. apply H2. by rewrite edual_edual.
  Qed.

  Local Lemma Umid_lookup o en : Umid !! o = Some en ↔
    (o = h2 ob ∧ en = newb) ∨ (o = h oa ∧ en = newe) ∨
    (o ≠ h2 ob ∧ o ≠ h oa ∧ o ∉ dom V ∧ UU !! o = Some en) ∨ E !! o = Some en.
  Proof.
    rewrite lookup_union_Some by apply A_Bx. rewrite Bk1_eq, lookup_insert_Some, A'_lookup. split.
    - intros [[[<- <-]|[Hne [[-> ->]|[Hne' [H|H]]]]]|H].
      + by left.
      + by right; left.
      + destruct (R_lookup o en H) as (HU & Hv & _). right; right; left. split_and!; [congruence|done|done|done].
      + by right; right; right.
      + right; right; left. split_and!.
        * intros ->. apply (R_B (h2 ob)); [apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U|by eapply elem_of_dom_2].
        * intros ->. apply oa_B. by eapply elem_of_dom_2.
        * intros Hv. apply (V_B o Hv). by eapply elem_of_dom_2.
        * by apply cU_lookup; [|right].
    - intros [[-> ->]|[[-> ->]|[(Hne1 & Hne2 & Hv & HU)|HE]]].
      + by left; left.
      + left. right. split; [apply p_oa|by left].
      + apply cU_lookup in HU as [HA|HB]; [|by right|done].
        left. right. split; [congruence|]. right. split; [done|left]. apply gren_lookup_inv in HA as (u & -> & Hu).
        destruct (La u en Hu ltac:(intros ->; by apply Hne2)) as [Hu'|Hu'].
        * exfalso. apply Hv. apply dV_inv. exists u. split; [done|by eapply elem_of_dom_2].
        * by apply gren_lookup; [apply kr|].
      + left. right. split.
        * intros E'. apply (proj1 (U_E (h2 ob) p_U)). rewrite E'. by eapply elem_of_dom_2.
        * right. split; [|by right]. intros ->. apply (proj1 oa_E). by eapply elem_of_dom_2.
  Qed.

  Local Lemma dUmid o : o ∈ dom Umid ↔ (o ∈ dom UU ∧ o ∉ dom V) ∨ o ∈ dom E.
  Proof.
    pose proof p_U as Hob'. pose proof oa_U as Hoa'.
    split.
    - intros (en & Hen)%elem_of_dom. apply Umid_lookup in Hen as [[-> _]|[[-> _]|[(_ & _ & Hv & HU)|HE]]].
      + left. split; [done|apply p_V].
      + left. split; [done|apply oa_V].
      + left. split; [by eapply elem_of_dom_2|done].
      + right. by eapply elem_of_dom_2.
    - intros [[(en & Hen)%elem_of_dom Hv]|(en & Hen)%elem_of_dom].
      + destruct (decide (o = h2 ob)) as [->|Hne1]; [apply elem_of_dom_2 with newb; apply Umid_lookup; by left|].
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

  Local Lemma Umid_ob : Umid !! h2 ob = Some newb.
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
        * exfalso. apply p_V. rewrite Hob, <-E', edual_edual. done.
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

  Local Lemma mle_cross : mle (mrecv_env (ifilt Umid) O) Ψ.
  Proof.
    assert (h oa ∈ dom UU) as Hoa' by (apply elem_of_dom_2 with ((S0, x), fm); by apply A_lookup).
    assert (h2 ob ∈ dom UU) as Hob' by (apply elem_of_dom_2 with ((S0', x'), fm'); apply ob_U).
    intros o.
    assert (∀ en, Ψ !! o = Some en → ∃ en', mrecv_env (ifilt Umid) O !! o = Some en' ∧ eleq en' en) as P1.
    { intros en HΨ. apply Ψ_lookup in HΨ as [HU Hun]. pose proof (elem_of_dom_2 _ _ _ HU) as HUd.
      assert (o ≠ h oa) as Hne1 by (intros ->; apply Hun; by rewrite <-Hob).
      assert (o ≠ h2 ob) as Hne2 by (intros ->; apply Hun; by rewrite Hob, edual_edual).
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
    (o = h oa ∨ o = h2 ob) ∨ (o ≠ h oa ∧ o ≠ h2 ob ∧ o ∈ dom UU ∧ edual o ∈ dom UU ∧ o ∉ dom V ∧ edual o ∉ dom V).
  Proof.
    rewrite !dUmid. intros [[H1 H2]|H1] [[H3 H4]|H3].
    - destruct (decide (o = h oa)) as [|Hne1]; [by left; left|]. destruct (decide (o = h2 ob)) as [|Hne2]; [by left; right|].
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

  Local Lemma U'_entries o en : cU h2 hb Ψa2 Ψb !! o = Some en → Umid !! o = Some en ∨ O !! o = Some en.
  Proof.
    unfold cU. intros [H|[Hn H]]%lookup_union_Some_raw.
    - apply A2_entries in H as [H|H]; [left; by apply lookup_union_Some_l|by right].
    - left. apply lookup_union_Some_raw. right. split; [|done]. apply eq_None_not_Some. intros [z Hz].
      by apply (proj1 (map_disjoint_spec _ _) A_Bx o z en).
  Qed.

  Local Lemma ghost_pair o en en' : G !! o = Some en → G !! edual o = Some en' →
    mpair N en en' ∧ en'.1.2 = pt_dual en.1.2.
  Proof.
    intros H1 H2. pose proof (elem_of_dom_2 _ _ _ H1) as Hd1. destruct (G_dropped o Hd1) as [[Ho|[Ho Ho']] _].
    - apply G_lookup in H1 as [H1 _], H2 as [H2 _]. apply A2_entries in H1 as [H1|H1].
      { exfalso. apply (Hdj_AO o); [by eapply elem_of_dom_2|done]. }
      apply arr_pair with o; [done|]. apply A2_entries in H2 as [H2|H2]; [by apply lookup_union_Some_l|].
      apply lookup_union_Some_raw. right. split; [|done]. apply eq_None_not_Some. intros [z Hz].
      apply (Hdj_AO (edual o)); by eapply elem_of_dom_2.
    - apply G_lookup in H1 as [H1 _], H2 as [H2 _]. apply A2_entries in H1 as [H1|H1].
      2:{ exfalso. apply (Hdj_AO o); [done|by eapply elem_of_dom_2]. }
      apply A2_entries in H2 as [H2|H2].
      { exfalso. apply (Hdj_AO (edual o)); [by eapply elem_of_dom_2|done]. }
      destruct (arr_pair (edual o) en' en H2) as [Hm Hpt].
      { rewrite edual_edual. by apply lookup_union_Some_l. }
      split; [by apply mpair_sym|]. rewrite Hpt, pt_dual_dual. done.
  Qed.

  Local Lemma Ka_inv c : c ∈ Ka → ∃ u, c = ech u ∧ u ∈ fends wb ∧ (edual u ∈ dom Ψm ∨ edual u ∈ fends wb).
  Proof.
    unfold Ka, recv_back. intros (u & -> & Hu)%elem_of_map. apply elem_of_filter in Hu as [Hcf Hu].
    rewrite !dom_mproj, dinb in Hu. rewrite ?dom_mproj, ?dΨm1, ?dinb in Hcf. exists u. done.
  Qed.

  Local Lemma cimg_qa'' c : c ∈ cimg h2 (qa'.1 ∪ Ka, qa'.2) →
    c ∈ cimg h qm ∨ ∃ u, c = ech (h2 u) ∧ u ∈ fends wb ∧ (edual u ∈ dom Ψm ∨ edual u ∈ fends wb).
  Proof.
    unfold cimg. simpl. rewrite qa'_C. intros (c0 & -> & Hc0)%elem_of_map. apply elem_of_union in Hc0 as [Hc0|Hc0].
    - left. rewrite gch_qm by (by apply live_l). by apply elem_of_map_2.
    - right. destruct (Ka_inv c0 Hc0) as (u & -> & Hu & Hd'). exists u. split; [|done]. by rewrite (ech_gch h2 u Hh2).
  Qed.

  (** A new cut pair: an arriving end whose dual end side b holds. *)
  Local Lemma cut_ob o : o ∈ dom O → edual o ∈ dom B →
    ech o ∈ q''.1 ∧ ech o ∉ cimg h2 (qa'.1 ∪ Ka, qa'.2) ∧ ech o ∉ cimg hb qb.
  Proof.
    intros Ho Hb. destruct (O_cases o Ho) as [Hv|(u & -> & Hu & HnU & HnU')]; [|by destruct HnU'; apply B_U].
    destruct (Hcut o (proj1 (dV o Hv)) (B_U _ Hb)) as (Hq & Hca & Hcb). rewrite q''_C. split_and!; [done| |done].
    intros [Hc'|(u & Eu & Hu & Hdu)]%cimg_qa''; [by apply Hca, cimg_qm|].
    destruct (ech_eq o (h2 u) Eu) as [E'|E'].
    - destruct Hdu as [Hdu|Hdu].
      + apply (Bx_B (edual o)); [|done]. rewrite <-E', <-Hh2, (ag_m _ Hdu). by apply gren_dom_in; [apply K1|].
      + apply (O_B (edual o)); [|done]. rewrite <-E', <-Hh2. apply dO_b. eauto.
    - apply (O_B (edual o)); [|done]. rewrite <-E'. apply dO_b. eauto.
  Qed.

  (** A ghost pair lies on a cut or fused channel of before the step. *)
  Local Lemma cut_ghost o : o ∈ dom G → ech o ∈ q''.1 ∧ ech o ∉ cimg h2 (qa'.1 ∪ Ka, qa'.2) ∧ ech o ∉ cimg hb qb.
  Proof.
    assert (∀ p, p ∈ dom G → p ∈ dom O → ech p ∈ q''.1 ∧ ech p ∉ cimg h2 (qa'.1 ∪ Ka, qa'.2) ∧ ech p ∉ cimg hb qb) as Hp_.
    { intros p Hpg HpO. pose proof (G_dual p Hpg) as Hpg'. destruct (G_dropped p Hpg) as [_ Hpd].
      destruct (A2_kept p (G_in p Hpg)) as (x0 & Ex & Hx). destruct (A2_kept _ (G_in _ Hpg')) as (y0 & Ey & Hy).
      destruct (kept x0 Hx) as (Hx1 & Hx2 & Hx3). destruct (kept y0 Hy) as (Hy1 & Hy2 & Hy3).
      destruct (O_cases p HpO) as [Hv|(u0 & Eu0 & Hu0 & HnU & HnU')].
      - assert (edual p ∈ dom UU) as HU'.
        { apply elem_of_union in Hpd as [Hpd|Hpd].
          - rewrite Bk1_eq, dom_insert_L in Hpd. apply elem_of_union in Hpd as [Hpd|Hpd].
            + apply elem_of_singleton in Hpd. rewrite Hpd. apply p_U.
            + destruct (Bx_dom _ Hpd) as [E'|[(? & _)|HE]]; [rewrite E'; apply oa_U|done|].
              exfalso. apply E_sep in HE as (_ & _ & H). rewrite edual_edual in H. by apply H, dV.
          - destruct (O_cases _ Hpd) as [Hv'|(u1 & _ & _ & _ & Hn)]; [by apply dV|].
            exfalso. rewrite edual_edual in Hn. by apply Hn, dV. }
        destruct (Hcut p (proj1 (dV p Hv)) HU') as (Hq & Hca & Hcb). rewrite q''_C. split_and!; [done| |done].
        intros [Hc'|(u & Eu & Hu & Hdu)]%cimg_qa''; [by apply Hca, cimg_qm|].
        destruct (ech_eq p (h2 u) Eu) as [E'|E'].
        + assert (x0 = u) as -> by (apply inj_mw; [done|by right|by rewrite <-Ex, E']).
          destruct Hdu as [Hdu|Hdu]; [by apply Hx3|done].
        + assert (y0 = u) as -> by (apply inj_mw; [done|by right|by rewrite <-Ey, E']).
          destruct Hdu as [Hdu|Hdu]; [by apply Hy3|done].
      - exfalso.
        assert (x0 ∈ fends wb) as Hxw.
        { destruct Hx1 as [Hx1|Hx1]; [|done]. exfalso. apply (Bx_O p); [|done].
          rewrite Ex, (ag_m x0 Hx1). by apply gren_dom_in; [apply K1|]. }
        apply elem_of_union in Hpd as [Hpd|Hpd].
        + rewrite Bk1_eq, dom_insert_L in Hpd. apply elem_of_union in Hpd as [Hpd|Hpd].
          { apply elem_of_singleton in Hpd. apply HnU'. rewrite Hpd. apply p_U. }
          destruct (Bx_dom _ Hpd) as [E'|[(? & _)|HE]]; [apply HnU'; rewrite E'; apply oa_U|by apply HnU'|].
          pose proof (E_sep _ HE) as (HcE & _ & _). apply E_dom in HE as (s & Es & Hs).
          assert (s ∈ dom Ψm) as Hsm by (unfold Ψm; rewrite dom_insert_L, dom_union_L, dom_e; by apply elem_of_union_r, elem_of_union_r).
          assert (x0 = edual s) as ->.
          { apply HRc; [done|by right| |].
            - rewrite (ag_m s Hsm), <-Es. done.
            - rewrite (ag_m s Hsm), <-Es, edual_edual. by rewrite Ex. }
          rewrite edual_edual in Hx3. by apply Hx3.
        + destruct (O_cases _ Hpd) as [Hv'|(u1 & Eu1 & Hu1 & _)]; [apply HnU'; by apply dV|].
          assert (y0 ∈ fends wb) as Hyw.
          { destruct Hy1 as [Hy1|Hy1]; [|done]. exfalso. apply (Bx_O (edual p)); [|done].
            rewrite Ey, (ag_m y0 Hy1). by apply gren_dom_in; [apply K1|]. }
          assert (x0 = edual y0) as ->.
          { apply HRc; [done|by left| |].
            - rewrite <-Ey, Eu1. apply img_q, (Θq _ Hu1).
            - rewrite <-Ey, edual_edual. by rewrite Ex. }
          rewrite edual_edual in Hx2. done. }
    intros Ho. destruct (G_dropped o Ho) as [[HoO|[_ HoO]] _]; [by apply Hp_|].
    rewrite <-ech_edual. apply Hp_; [by apply G_dual|done].
  Qed.

  (** F2: side a receives its own payload environment back, renamed. *)
  Theorem two_x : ooffer_x κ N qm.1 (SRecv ob wb) Ψm W Ψa2 W Ka Ψin_a.
  Proof.
    split; [apply wext_refl|]. exists S0', x', fm', m', T0', S'. split_and!.
    - exact HΨob.
    - done.
    - apply SRb1.
    - apply SRb2.
    - simpl. split_and!; [by apply mwf_mren, mwf_mren|apply SRb2|].
      intros u en (_ & Hu)%inb_lookup. by apply (O_cap (h2 u)).
    - apply SRb5.
    - done.
    - done.
  Qed.

  Theorem two_flow u en : Ψout !! u = Some en → ∃ y, h2 y = h u ∧ Ψin_a !! y = Some en.
  Proof.
    intros H. pose proof (O_lookup u en H) as HO.
    pose proof (elem_of_dom_2 _ _ _ HO) as (y & Ey & Hy)%dO_b.
    exists y. split; [done|]. apply inb_lookup. split; [done|]. by rewrite <-Ey.
  Qed.

  Theorem two_main : ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa2 W Ka ∧
    cutinv N h2 hb Ψa2 Ψb (ifilt (cU h2 hb Ψa2 Ψb)) (qa'.1 ∪ Ka, qa'.2) qb q'' ∧
    mle (ifilt (cU h2 hb Ψa2 Ψb)) Ψ.
  Proof.
    assert (ifilt (cU h2 hb Ψa2 Ψb) = mrecv_env (ifilt Umid) O) as Ei.
    { rewrite U'_eq, ifilt_ghost; [|apply G_dual|apply G_U0]. apply recv_U_iface; [apply A_Bx|apply AB_O]. }
    assert (upair N (MR ∪ B)) as Hup0.
    { apply recv_U_upair; [apply A_Bx|apply AB_O|apply upair_mid| |].
      + intros o en en' H1 H2. by destruct (arr2 o en en' H1 H2).
      + intros o Su yu S'' y'' H1 H2. apply lookup_mproj_Some in H1 as [f1 H1].
        apply mproj_union_lookup in H2 as [f2 H2]. by destruct (arr2 _ _ _ H1 H2) as [_ ?]. }
    split; [apply two_recv_offer|]. split; [|rewrite Ei; apply mle_cross]. constructor.
    - apply K1b.
    - apply Hkb.
    - apply A2_B.
    - done.
    - rewrite U'_eq. intros o en en' H1 H2.
      apply lookup_union_Some_raw in H1 as [H1|[H1n H1]], H2 as [H2|[H2n H2]].
      + by apply (Hup0 o).
      + exfalso. apply (G_U0 o); [|by eapply elem_of_dom_2]. rewrite <-(edual_edual o). apply G_dual. by eapply elem_of_dom_2.
      + exfalso. apply (G_U0 (edual o)); [|by eapply elem_of_dom_2]. apply G_dual. by eapply elem_of_dom_2.
      + by apply (ghost_pair o).
    - intros o en H. apply U'_entries in H as [H|H]; [|by apply (O_cap o)].
      apply Umid_lookup in H as [[-> ->]|[[-> ->]|[(_ & _ & _ & H)|H]]].
      + apply (Hc (h2 ob) ((S0', x'), fm')). apply ob_U.
      + apply (Hc (h oa) ((S0, x), fm)). by apply A_lookup.
      + by apply (Hc o).
      + by apply (E_cap o).
    - intros o en H. apply U'_entries in H as [H|H]; [|by apply (mwf_mren h Ψout Hwo o)].
      apply Umid_lookup in H as [[-> ->]|[[-> ->]|[(_ & _ & _ & H)|H]]]; [apply fle_refl|apply fle_refl|by apply (Hw o)|].
      by apply (mwf_mren h Ψe Hwe o).
    - rewrite U'_eq. intros o H1 H2. rewrite dom_union_L in H1, H2.
      apply elem_of_union in H1 as [H1|H1]; [|by apply cut_ghost].
      apply elem_of_union in H2 as [H2|H2].
      2:{ exfalso. apply (G_U0 o); [|done]. rewrite <-(edual_edual o). by apply G_dual. }
      destruct (recv_U_pairs _ _ _ o A_Bx AB_O H1 H2) as [[E1 E2]|[[E1 E2]|[E1 E2]]].
      + assert (∀ p, p ∈ dom Umid → edual p ∈ dom Umid → ech p ∈ q.1 ∧ ech p ∉ cimg h qa ∧ ech p ∉ cimg hb qb) as Hold.
        { intros p P1 P2. destruct (Umid_pair p P1 P2) as [[->| ->]|(_ & _ & HU & HU' & _)].
          - apply Hcut; [apply oa_U|]. rewrite <-Hob. apply p_U.
          - apply Hcut; [apply p_U|]. rewrite Hob, edual_edual. apply oa_U.
          - by apply Hcut. }
        destruct (Hold o E1 E2) as (Hq & Hca & Hcb). rewrite q''_C. split_and!; [done| |done].
        intros [?|(u & Eu & Hu & _)]%cimg_qa''; [by apply Hca, cimg_qm|].
        destruct (ech_eq o (h2 u) Eu) as [E'|E']; apply (O_Umid (h2 u)); [apply dO_b; eauto| |apply dO_b; eauto|].
        * by rewrite E'.
        * by rewrite E'.
      + by apply cut_ob.
      + rewrite <-ech_edual. apply cut_ob; [done|by rewrite edual_edual].
    - intros o Ho. rewrite q''_C. apply Hf. rewrite Ei, (mle_dom _ _ mle_cross) in Ho. done.
  Qed.
End two.
End TwoMsg.

(** The fused message: side a sends on [oa] (its policy's choice, map [g])
    and receives the same value on [ob] with [ha' ob = edual (g oa)]. The
    receive map [ha'] agrees with [g] on the channels of the interface
    after the send ([fchans wa] covers the dual ends of the sent restricted
    ends). The composite interface does not change at the sync, side a's
    entries of the moved ends lie below it. A pair of fused ends may come
    back as two different side ends, both kept by side a (a ghost pair):
    the two hypotheses on the received value only ask injectivity on ends
    and the dual rule on restricted channels of side a. *)
Theorem cut_two_msg κ N ha hb g ha' Ψa Ψb Ψ Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm g → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) ∪ fchans wa → ha' o = g o) →
  ha' ob = edual (g oa) → emap ha' wb = emap g wa →
  (∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ y ∈ dom Ψm) → ech (ha' y) ∈ cimg g qa → ha' u = edual (ha' y) → u = edual y) →
  ooffer κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ →
  Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
  ∃ Ψa' Ka Ψs', ooffer κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka ∧
    cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb q' ∧ mle Ψs' Ψ.
Proof.
  intros Hci Hcs Hg Hha' Hsta Hstm Hagg Hag2 Hob Hwv HR1 HR2 Ho HΨob HS' Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hagg Hci) as Hci2.
  assert (csplit g hb qa qb q) as Hcs2.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hagg. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as Hsf.
  pose proof Hcs2 as (Hd1 & Hd2 & Hrj & _ & _ & _ & HCa & HCb & Hab).
  destruct Hci2 as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψout & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists _, _, _. eapply (TwoMsg.two_main κ N g ha' hb); eauto.
Qed.

(** [cut_two_msg] at side a's payload environment Xs; the receive reads Xr. *)
Theorem cut_two_msg_x κ N ha hb g ha' Ψa Ψb Ψ Ψm W qa qb q qm qa' q' i j oa ob wa wb S0' x' fm' m' T0' S' Xs :
  cutinv N ha hb Ψa Ψb Ψ qa qb q → csplit ha hb qa qb q → dcomm g → dcomm ha' →
  istep qa (EvOffer i (SSend oa wa)) qm → istep qm (EvOffer j (SRecv ob wb)) qa' →
  (∀ o, ech o ∈ live qa ∪ chans_of (mproj Ψa) → g o = ha o) →
  (∀ o, ech o ∈ live qm ∪ chans_of (mproj Ψa) ∪ fchans wa → ha' o = g o) →
  ha' ob = edual (g oa) → emap ha' wb = emap g wa →
  (∀ u u', u ∈ fends wb → u' ∈ fends wb → ha' u = ha' u' → u = u') →
  (∀ u y, u ∈ fends wb → (y ∈ fends wb ∨ y ∈ dom Ψm) → ech (ha' y) ∈ cimg g qa → ha' u = edual (ha' y) → u = edual y) →
  ooffer_x κ N qa.1 (SSend oa wa) Ψa W Ψm W ∅ Xs →
  Ψm !! ob = Some ((S0', x'), fm') → unfoldS S0' = SSeq (SRcv m' T0') S' →
  istep q (EvSync i j (SSend (g oa) (emap g wa))) q' →
  ∃ Ψa' Ka Ψs' Xr, ooffer_x κ N qm.1 (SRecv ob wb) Ψm W Ψa' W Ka Xr ∧
    cutinv N ha' hb Ψa' Ψb Ψs' (qa'.1 ∪ Ka, qa'.2) qb q' ∧ mle Ψs' Ψ ∧
    ∀ u en, Xs !! u = Some en → ∃ y, ha' y = g u ∧ Xr !! y = Some en.
Proof.
  intros Hci Hcs Hg Hha' Hsta Hstm Hagg Hag2 Hob Hwv HR1 HR2 Ho HΨob HS' Hst'.
  pose proof (cutinv_ag _ _ _ _ _ _ _ _ _ _ Hagg Hci) as Hci2.
  assert (csplit g hb qa qb q) as Hcs2.
  { apply (csplit_ag ha); [done| |done]. intros o Ho'. apply Hagg. by apply elem_of_union_l. }
  pose proof (cutinv_rinjX _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as HrX.
  pose proof (cutinv_side_free _ _ _ _ _ _ _ _ _ Hci2 Hcs2) as Hsf.
  pose proof Hcs2 as (Hd1 & Hd2 & Hrj & _ & _ & _ & HCa & HCb & Hab).
  destruct Hci2 as [Hka Hkb Hd Hi Hp Hc Hw Hcut Hf].
  destruct Ho as (_ & _ & S0 & x & fm & m & T0 & S & Ψv & Ψr & Θe & Σe & Ψe & HΨo & HS & Hvr & Hdel &
    HΘ & Hss & Hpo & Hpe & (Hhop & Hext & Hwo & Hwe) & HV & ->).
  eexists _, _, _, _. split_and!.
  - eapply (TwoMsg.two_x κ N g ha' hb Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm)
      (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xs) (Ψe := Ψe); eauto.
  - eapply (TwoMsg.two_main κ N g ha' hb Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm)
      (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xs) (Ψe := Ψe); eauto.
  - eapply (TwoMsg.two_main κ N g ha' hb Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob wa wb W) with (S0 := S0) (x := x) (fm := fm)
      (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xs) (Ψe := Ψe); eauto.
  - intros u en. eapply (TwoMsg.two_flow κ N g ha' hb Ψa Ψb Ψ qa qb q qm qa' q' i j oa ob wa wb W) with (S0 := S0) (x := x)
      (fm := fm) (m := m) (T0 := T0) (S := S) (Ψv := Ψv) (Ψr := Ψr) (Θe := Θe) (Σe := Σe) (Ψout := Xs) (Ψe := Ψe); eauto.
Qed.
