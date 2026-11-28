(** * P-Connect, links (stage S4)

    The step clause of the composite for a link of a thread whose
    removed channel lies outside its own component, in the context of
    compat/ConnectSteps.v, at every mode. A link of a cut end o1 with an
    interface end o2 is a mixed link of the composite: at mode [Some N] the
    composite's entry for o2 becomes the view of o1‾ the other component
    holds ([mixfit_link]), at mode None the composite keeps its protocols
    up to ≈ ([pick_iface]). A link of two cut ends fuses the other
    component on a pair whose views pair up ([mpair_link]). *)

From GV Require Export compat.ConnectSteps compat.ConnectRen.

Lemma gch_csub o1 o2 c : gch (csub o1 o2) c = if decide (c = ech o1) then ech o2 else c.
Proof.
  unfold gch. case_decide as Hc.
  - subst. destruct (csub_cases o1 o2 (EPos (ech o1))) as [(E & ->)|[(E & ->)|(N1 & N2 & _)]]; [done|by rewrite ech_edual|].
    exfalso. destruct o1; simpl in *; congruence.
  - rewrite csub_ne; [done|done].
Qed.

Lemma set_map_gch_csub o1 o2 (X : gset chan) :
  set_map (gch (csub o1 o2)) X = X ∖ {[ech o1]} ∪ (if decide (ech o1 ∈ X) then {[ech o2]} else ∅).
Proof.
  apply set_eq. intros c. rewrite elem_of_map. split.
  - intros (c0 & -> & H). rewrite gch_csub. case_decide; subst; case_decide; set_solver.
  - intros H. case_decide as Hin.
    + apply elem_of_union in H as [H|H].
      * exists c. rewrite gch_csub, decide_False; set_solver.
      * exists (ech o1). rewrite gch_csub, decide_True; set_solver.
    + exists c. rewrite gch_csub, decide_False; set_solver.
Qed.

Lemma chans_of_kren h (X : senv) : dcomm h → kinj h X → chans_of (kren h X) = set_map (gch h) (chans_of X).
Proof.
  intros Hd Hk. apply set_eq. intros c. rewrite elem_of_chans_of_iff, elem_of_map. setoid_rewrite elem_of_chans_of_iff.
  rewrite kren_dom by done. split.
  - intros (o & (a & -> & Ha)%elem_of_map & <-). exists (ech a). rewrite ech_gch by done. eauto.
  - intros (c0 & -> & (a & Ha & <-)). exists (h a). rewrite ech_gch by done. split; [by apply elem_of_map_2|done].
Qed.

Lemma chan_eq_own o1 o2 (A B K : gset chan) : ech o1 ∉ A → ech o2 ∈ A → ech o1 ∈ B ∪ K → ech o1 ≠ ech o2 →
  (A ∪ B ∪ K) ∖ {[ech o1]} =
  set_map (gch (csub o1 o2)) (A ∖ {[ech o2]}) ∪ set_map (gch (csub o1 o2)) B ∪ set_map (gch (csub o1 o2)) K.
Proof.
  intros H1 H2 H3 H4. rewrite !set_map_gch_csub. repeat case_decide.
  all: apply set_eq; intros c; destruct (decide (c = ech o2)) as [E2|N2]; [subst c|]; set_solver.
Qed.

Lemma chan_eq_own2 o1 o2 (A B K : gset chan) : ech o1 ∉ B → ech o2 ∈ B → ech o1 ∈ A ∪ K → ech o1 ≠ ech o2 →
  (A ∪ B ∪ K) ∖ {[ech o1]} =
  set_map (gch (csub o1 o2)) A ∪ set_map (gch (csub o1 o2)) (B ∖ {[ech o2]}) ∪ set_map (gch (csub o1 o2)) K.
Proof.
  intros H1 H2 H3 H4. rewrite !set_map_gch_csub. repeat case_decide.
  all: apply set_eq; intros c; destruct (decide (c = ech o2)) as [E2|N2]; [subst c|]; set_solver.
Qed.

Lemma ne_edual o : o ≠ edual o.
Proof. intros E. by apply (edual_ne o). Qed.

Lemma pair_eq (a b c d : cend) : ({[a]} ∪ {[b]} : gset cend) = {[c]} ∪ {[d]} → c ≠ d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c).
Proof.
  intros E Hcd. assert (c ∈ ({[a]} ∪ {[b]} : gset cend)) as Hc by (rewrite E; set_solver).
  assert (d ∈ ({[a]} ∪ {[b]} : gset cend)) as Hd by (rewrite E; set_solver).
  apply elem_of_union in Hc as [Hc|Hc], Hd as [Hd|Hd]; apply elem_of_singleton in Hc, Hd; subst; auto; done.
Qed.

Lemma soup_emap (g : cend → cend) M : soup (emap g <$> M) = emapE g (soup M).
Proof. apply soup_fmap. Qed.

(** ** Renaming views *)

Lemma mren_csub_eq o1 o2 (Θ : menv) v :
  Θ !! edual o1 = Some v → o1 ∉ dom Θ → o2 ∉ dom Θ → ech o2 ≠ ech o1 →
  mren (csub o1 o2) Θ = <[o2 := v]> (delete (edual o1) Θ).
Proof.
  intros Hv H1 H2 Hne.
  assert (kinj (csub o1 o2) Θ) as Hk.
  { intros a b va vb Ha Hb E.
    destruct (csub_cases o1 o2 a) as [(Ea & Ra)|[(Ea & Ra)|(Na1 & Na2 & Ra)]];
    destruct (csub_cases o1 o2 b) as [(Eb & Rb)|[(Eb & Rb)|(Nb1 & Nb2 & Rb)]];
    rewrite Ra, Rb in E; subst; try done;
    first [ by destruct (edual_ne o2) | (exfalso; apply (edual_ne o2); by symmetry)
          | (exfalso; apply H1; by eapply elem_of_dom_2)
          | (exfalso; apply H2; by eapply elem_of_dom_2) ]. }
  rewrite <-(insert_delete_id Θ (edual o1) v) at 1 by done.
  rewrite gren_insert by (by rewrite insert_delete_id).
  unfold csub at 1. rewrite decide_True by done. f_equal. apply gren_id.
  intros o Ho. apply elem_of_dom in Ho as [w Hw]. apply lookup_delete_Some in Hw as [Hne' Hw].
  destruct (csub_cases o1 o2 o) as [(Eo & _)|[(Eo & _)|(_ & _ & ->)]]; [done| |done].
  exfalso. subst. apply H1. by eapply elem_of_dom_2.
Qed.

Lemma mren_split h (Ψa Ψb : menv) : kinj h (Ψa ∪ Ψb) → (∀ o, o ∈ dom Ψa → h o = o) →
  mren h (Ψa ∪ Ψb) = Ψa ∪ mren h Ψb.
Proof. intros Hk Hf. rewrite gren_union by done. f_equal. by apply gren_id. Qed.

Lemma mwf_mren h (Ψ : menv) : mwf Ψ → mwf (mren h Ψ).
Proof. intros H o en Ho. destruct (gren_lookup_inv _ _ _ _ Ho) as (a & -> & Ha). by apply (H a). Qed.

Lemma mcut_mren N h (ΨC ΨD : menv) : dcomm h → kinj h ΨD →
  (∀ o, o ∈ dom ΨD ↔ edual o ∈ dom ΨC) → mcut N ΨC ΨD → mcut N (mren h ΨC) (mren h ΨD).
Proof.
  intros Hd HkD Hdom H o' en en' H1 H2. apply gren_lookup_inv in H1 as (a & -> & Ha). rewrite <-Hd in H2.
  apply (gren_lookup_held h ΨD (edual a)) in H2; [|done|apply Hdom; rewrite edual_edual; by eapply elem_of_dom_2].
  by apply (H a).
Qed.

(** The interface after a link of the composite, by the mode: the
    composite's own protocols at mode None, the entries the components
    hold at mode [Some N]. *)
Lemma pick_iface cm C ev (Ψ X : menv) :
  senv_eqv (mproj X) (mproj Ψ) → (∀ N, cm = Some N → mtau_env N C ev Ψ X ∧ mheld C Ψ ev) →
  ∃ Ψ', ctau cm C ev Ψ Ψ' ∧ cmrel cm X Ψ'.
Proof.
  intros He H. destruct cm as [N|].
  - exists X. split; [by apply H|apply cmrel_refl].
  - exists Ψ. split; [done|done].
Qed.

Lemma ctau_keep cm C ev (Ψ : menv) : (∀ o, ¬ mlinked C Ψ ev o) → mheld C Ψ ev → ctau cm C ev Ψ Ψ.
Proof. intros Hn Hh. destruct cm as [N|]; simpl; [|done]. split; [split|done]; [intros o Ho; by destruct (Hn o)|done]. Qed.

(** The tickets of a link. *)
Lemma lok_get N (Ψ : menv) o1 o2 e1 e2 : lok N (mctr Ψ) ({[o1]} ∪ {[o2]}) → o1 ≠ o2 →
  Ψ !! o1 = Some e1 → Ψ !! o2 = Some e2 → lgt N e1.2.1 e2.2.2 ∧ lgt N e2.2.1 e1.2.2.
Proof.
  intros H Hne H1 H2. apply (H o1 o2 e1.2 e2.2); [done|done| |]; unfold mctr; by rewrite lookup_fmap, ?H1, ?H2.
Qed.

Lemma plink_get (Ψ : menv) o1 o2 e1 e2 : plink (mpen Ψ) ({[o1]} ∪ {[o2]}) → o1 ≠ o2 →
  Ψ !! o1 = Some e1 → Ψ !! o2 = Some e2 → ssub e1.1.1 (dual e2.1.1).
Proof.
  intros (a & b & Sa & Sb & Eab & Nab & La & Lb & Hs) Hne H1 H2.
  unfold mpen in La, Lb. rewrite lookup_fmap in La, Lb.
  assert ((a = o1 ∧ b = o2) ∨ (a = o2 ∧ b = o1)) as [[-> ->]|[-> ->]].
  { assert (a ∈ ({[o1]} ∪ {[o2]} : gset cend)) as A by (rewrite Eab; set_solver).
    assert (b ∈ ({[o1]} ∪ {[o2]} : gset cend)) as B by (rewrite Eab; set_solver).
    assert (o1 ∈ ({[a]} ∪ {[b]} : gset cend)) as C by (rewrite <-Eab; set_solver).
    assert (o2 ∈ ({[a]} ∪ {[b]} : gset cend)) as D by (rewrite <-Eab; set_solver). set_solver. }
  - rewrite H1 in La. rewrite H2 in Lb. simpl in *. by simplify_eq.
  - rewrite H2 in La. rewrite H1 in Lb. simpl in *. simplify_eq. by apply plink_sym.
Qed.

(** A link of a cut end o1 with an interface end o2: the holder of o1‾
    takes o2 at its own view. *)
Lemma mixfit_link N (e1 e2 d : mentry) :
  lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 → ssub e1.1.1 (dual e2.1.1) →
  mpair N e1 d → fle e1.2.1 e1.2.2 → fle d.2.1 d.2.2 → d.1.2 = e2.1.2 → mixfit N e2 d.
Proof.
  intros L1 L2 Hs [P1 P2] W1 Wd Ep. split; [done|]. split.
  - eapply ssub_trans; [apply plink_sym; exact Hs|exact P2].
  - split; [done|]. exists e1.2.2, e1.2.1. split_and!; done.
Qed.

(** A link of two cut ends: the two dual ends make a pair. *)
Lemma mpair_link N (e1 e2 d1 d2 : mentry) :
  lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 → ssub e1.1.1 (dual e2.1.1) →
  mpair N e1 d1 → mpair N e2 d2 → fle e1.2.1 e1.2.2 → fle e2.2.1 e2.2.2 → mpair N d1 d2.
Proof.
  intros L1 L2 Hs [P1 Q1] [P2 Q2] W1 W2. split; [|by eapply pdual_link].
  unfold tsum_ok, lgt in *. destruct N as [k|]; [|apply fle_inf].
  destruct e1 as [s1 [f1 m1]], e2 as [s2 [f2 m2]], d1 as [r1 [g1 n1]], d2 as [r2 [g2 n2]]; simpl in *.
  destruct f1, m1, f2, m2, n1, n2; simpl in *; try done; lia.
Qed.

Lemma pren_ok_eqdom h (Σ Σ' : senv) p : dom Σ = dom Σ' → pren_ok h Σ p → pren_ok h Σ' p.
Proof. intros Hd H. eapply pren_ok_sub; [exact H|]. intros o [Ho|Ho]; [left; by rewrite Hd|by right]. Qed.

(** A τ step of a component seen by the composite under another event
    name: neither event is a mixed link of the composite. *)
Lemma ctau_swap cm C ev ev' (Ψ Ψ' : menv) : ctau cm C ev Ψ Ψ' → (∀ o, ¬ mlinked C Ψ ev o) →
  (∀ o, ¬ mlinked C Ψ ev' o) → mheld C Ψ ev' → ctau cm C ev' Ψ Ψ'.
Proof.
  destruct cm as [N|]; simpl; [|done]. intros [[_ H2] _] N1 N2 Hh.
  rewrite (H2 N1). split; [split|done]; [intros o Ho; by destruct (N2 o)|done].
Qed.

Lemma insert_move (A B : menv) o d : o ∈ dom A → o ∉ dom B → delete o A ∪ <[o := d]> B = <[o := d]> (A ∪ B).
Proof.
  intros HA HB. apply map_eq. intros k. destruct (decide (o = k)) as [<-|Hne].
  - rewrite lookup_insert_eq, lookup_union, lookup_delete_eq, lookup_insert_eq. done.
  - rewrite lookup_insert_ne, !lookup_union, lookup_delete_ne, lookup_insert_ne by done. done.
Qed.

Lemma insert_move_r (A B : menv) o d : o ∉ dom A → o ∈ dom B → <[o := d]> A ∪ delete o B = <[o := d]> (A ∪ B).
Proof.
  intros HA HB. apply map_eq. intros k. destruct (decide (o = k)) as [<-|Hne].
  - rewrite lookup_insert_eq, lookup_union, lookup_insert_eq, lookup_delete_eq. done.
  - rewrite lookup_insert_ne, !lookup_union, lookup_insert_ne, lookup_delete_ne by done. done.
Qed.

Section links.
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

  Local Lemma KD : chans_of ΣD = K.
  Proof. destruct Hc as [_ _ Hcut _ _ _ _ _ _ _ _ _]. by apply cut_dual_chans. Qed.

  Local Lemma Hw : cnt cm (λ _, mwf (Ψ1 ∪ ΨC)) ∧ cnt cm (λ _, mwf (Ψ2 ∪ ΨD)).
  Proof. exact (mconn_mwf _ _ _ _ _ _ _ Hm). Qed.

  Local Lemma dm (X : menv) e : e ∈ dom (mproj X) ↔ e ∈ dom X.
  Proof. by rewrite dom_mproj. Qed.

  Local Lemma side_facts1 :
    Ψ1 ##ₘ ΨC ∧ (∀ o, o ∈ dom ΨC → o ∉ dom Ψ1 ∧ o ∉ dom Ψ2) ∧
    (∀ o, o ∈ dom ΨC → ech o ∈ q1.1 ∪ q2.1 ∪ K) ∧ (∀ o, o ∈ dom (Ψ1 ∪ Ψ2) → ech o ∉ q1.1 ∪ q2.1 ∪ K).
  Proof.
    destruct Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. split_and!.
    - by apply mdisj.
    - intros o Ho. rewrite <-!dom_mproj in *. split.
      + intros H. apply (H1C (ech o)); by apply elem_of_chans_of.
      + intros H. apply (H2C (ech o)); by apply elem_of_chans_of.
    - intros o Ho. rewrite <-dom_mproj in Ho. apply elem_of_chans_of in Ho. set_solver.
    - intros o Ho. rewrite <-dom_mproj, mproj_union, dom_union_L, elem_of_union in Ho.
      destruct Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; clear -Ho H12 H1C H2C HC1 HC2; set_solver.
  Qed.

  Local Lemma side_facts2 :
    Ψ2 ##ₘ ΨD ∧ (∀ o, o ∈ dom ΨD → o ∉ dom Ψ2 ∧ o ∉ dom Ψ1) ∧
    (∀ o, o ∈ dom ΨD → ech o ∈ q1.1 ∪ q2.1 ∪ K) ∧ (∀ o, o ∈ dom (Ψ2 ∪ Ψ1) → ech o ∉ q1.1 ∪ q2.1 ∪ K).
  Proof.
    destruct Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof (cut_dual_chans _ _ Hcut) as HKD. split_and!.
    - by apply mdisj.
    - intros o Ho. rewrite <-!dom_mproj in *. apply elem_of_chans_of in Ho as Ho'. rewrite HKD in Ho'. split.
      + intros H. apply (H2C (ech o)); [by apply elem_of_chans_of|done].
      + intros H. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - intros o Ho. rewrite <-dom_mproj in Ho. apply elem_of_chans_of in Ho. rewrite HKD in Ho. set_solver.
    - intros o Ho. rewrite <-dom_mproj, mproj_union, dom_union_L, elem_of_union in Ho.
      destruct Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; clear -Ho H12 H1C H2C HC1 HC2; set_solver.
  Qed.

  Local Lemma U12 : Ψ1 ∪ Ψ2 = Ψ2 ∪ Ψ1.
  Proof. apply map_union_comm, mdisj, chans_disj_map. by destruct Hc. Qed.

  (** A renaming of the composite after a step of p1 alone. *)
  Lemma ren_comp1 W' c p1' h Ψ1' ΨC' : W1 ⊑ W' →
    mat_cost_P n c (Pm κ cm) X1 W' (Ψ1' ∪ ΨC') T p1' →
    mconn cm Ψ1' ΨC' p1'.1 Ψ2 ΨD q2.1 → dom Ψ1' = dom Ψ1 → dom ΨC' = dom ΨC →
    pren_ok h (Σ1 ∪ Σ2) (pconn p1' q2 K) →
    (∀ o, o ∈ dom (Σ1 ∪ Σ2) → h o = o) →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' (Ψ1' ∪ Ψ2) T (pconn (pmap h p1') (pmap h q2) (set_map (gch h) K)).
  Proof.
    intros HW' [A0 A1] Hm1 D1 DC Hok Hfix.
    pose proof (mconn_conn _ _ _ _ _ _ _ Hm1) as Hc1.
    assert (chans_of (mproj ΨC') = K) as EK by (unfold chans_of; by rewrite !dom_mproj, DC).
    assert (dom (mproj Ψ1' ∪ Σ2) = dom (Σ1 ∪ Σ2)) as Ed by (by rewrite !dom_union_L, !dom_mproj, D1).
    apply (pren_ok_eqdom _ _ (mproj Ψ1' ∪ Σ2)) in Hok; [|done]. rewrite <-EK in Hok.
    assert (∀ o, o ∈ dom (mproj Ψ1' ∪ Σ2) → h o = o) as Hfix' by (intros o; rewrite Ed; apply Hfix).
    assert (pren_ok h (mproj Ψ1' ∪ mproj ΨC') p1') as Hok1 by (eapply pren_ok_sub; [exact Hok|]; intros o; apply pheld_pconn_1).
    assert (pren_ok h (Σ2 ∪ ΣD) q2) as Hok2.
    { eapply pren_ok_sub; [exact Hok|]. intros o Ho. rewrite pconn_sym, (map_union_comm (mproj Ψ1') Σ2).
      - rewrite EK, <-KD. apply pheld_pconn_1. done.
      - apply chans_disj_map. by destruct Hc1. }
    assert (∀ o, o ∈ dom Ψ1' → h o = o) as F1.
    { intros o Ho. apply Hfix'. rewrite dom_union_L, !dom_mproj. set_solver. }
    assert (∀ o, o ∈ dom Ψ2 → h o = o) as F2.
    { intros o Ho. apply Hfix'. rewrite dom_union_L, !dom_mproj. set_solver. }
    assert (kinj h (Ψ1' ∪ ΨC')) as K1 by (apply kinj_mproj_iff; rewrite mproj_union; by eapply pren_ok_kinj).
    assert (kinj h (Ψ2 ∪ ΨD)) as K2 by (apply kinj_mproj_iff; rewrite mproj_union; by eapply pren_ok_kinj).
    assert (kinj h ΨC') as KC by (apply (kinj_mono _ (Ψ1' ∪ ΨC')); [rewrite dom_union_L; set_solver|done]).
    assert (kinj h ΨD) as KDk by (apply (kinj_mono _ (Ψ2 ∪ ΨD)); [rewrite dom_union_L; set_solver|done]).
    assert (mren h (Ψ1' ∪ ΨC') = Ψ1' ∪ mren h ΨC') as E1 by (by apply mren_split).
    assert (mren h (Ψ2 ∪ ΨD) = Ψ2 ∪ mren h ΨD) as E2 by (by apply mren_split).
    assert (mconn cm Ψ1' (mren h ΨC') (set_map (gch h) p1'.1) Ψ2 (mren h ΨD) (set_map (gch h) q2.1)) as Hc'.
    { split.
      - rewrite !mproj_mren by done. exact (conn_rename _ _ _ _ p1'.1 q2.1 Hc1 h (p1'.2 ⊎ q2.2) Hok Hfix').
      - apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm1)) as (Hcut & W1' & WC & W2 & WD).
        split_and!; [|done|by apply mwf_mren|done|by apply mwf_mren].
        apply mcut_mren; [by destruct Hok|done| |done].
        destruct Hc1 as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _]. intros o. rewrite <-!dm. apply Hcd. }
    assert (chans_of (mproj (mren h ΨC')) = set_map (gch h) K) as HK.
    { rewrite mproj_mren by done. rewrite <-EK. apply chans_of_kren; [by destruct Hok|]. by apply kinj_mproj_iff. }
    assert (cnt cm (λ _, mwf (Ψ1' ∪ ΨC'))) as Hw1 by exact (proj1 (mconn_mwf _ _ _ _ _ _ _ Hm1)).
    assert (Pm κ cm n W' (Ψ2 ∪ mren h ΨD) TUnit (pmap h q2)) as P2.
    { pose proof (HP2 h ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ (proj2 Hw))) as H.
      rewrite msdrop_empty, E2, pfuse_empty in H. by eapply Pm_mono. }
    rewrite <-HK. split.
    - intros Hc0. pose proof (cc_G1W CC W' p1' (Ψ1' ∪ ΨC') h Ψ1' (mren h ΨC') Ψ2 (mren h ΨD) (pmap h q2) HW' (A0 Hc0)
        ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ Hw1)) as HG.
      rewrite msdrop_empty, pfuse_empty in HG. apply HG; [done|done|done].
    - intros Hc0 j Hj. apply (cc_LW CC j W' (oadd_lt _ _ _ Hc0 Hj) Ψ1' (mren h ΨC') Ψ2 (mren h ΨD));
        [|eapply Pm_down; [|exact P2]; exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj))|done].
      rewrite <-E1, <-(msdrop_empty (mren h (Ψ1' ∪ ΨC'))), <-pfuse_empty. apply Pm_fuse; [rewrite mproj_union; by apply pren_fuse_ok| |by apply mfz_nil|by apply A1].
      rewrite mproj_union. exact (conn_fside1 _ _ _ _ _ _ p1' ∅ T HT eq_refl Hc1).
  Qed.

  (** A renaming of the composite after a step of p2 alone. *)
  Lemma ren_comp2 W' c p2' h Ψ2' ΨD' : W1 ⊑ W' →
    mat_cost_P n c (Pm κ cm) X2 W' (Ψ2' ∪ ΨD') TUnit p2' →
    mconn cm Ψ1 ΨC q1.1 Ψ2' ΨD' p2'.1 → dom Ψ2' = dom Ψ2 → dom ΨD' = dom ΨD →
    pren_ok h (Σ1 ∪ Σ2) (pconn q1 p2' K) →
    (∀ o, o ∈ dom (Σ1 ∪ Σ2) → h o = o) →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' (Ψ1 ∪ Ψ2') T (pconn (pmap h q1) (pmap h p2') (set_map (gch h) K)).
  Proof.
    intros HW' [A0 A1] Hm2 D2 DD Hok Hfix.
    pose proof (mconn_conn _ _ _ _ _ _ _ Hm2) as Hc2.
    assert (dom (Σ1 ∪ mproj Ψ2') = dom (Σ1 ∪ Σ2)) as Ed by (by rewrite !dom_union_L, !dom_mproj, D2).
    apply (pren_ok_eqdom _ _ (Σ1 ∪ mproj Ψ2')) in Hok; [|done].
    assert (∀ o, o ∈ dom (Σ1 ∪ mproj Ψ2') → h o = o) as Hfix' by (intros o; rewrite Ed; apply Hfix).
    assert (chans_of (mproj ΨD') = K) as EKD by (unfold chans_of; rewrite !dom_mproj, DD, <-!dom_mproj; apply KD).
    assert (pren_ok h (Σ1 ∪ ΣC) q1) as Hok1 by (eapply pren_ok_sub; [exact Hok|]; intros o; apply pheld_pconn_1).
    assert (pren_ok h (mproj Ψ2' ∪ mproj ΨD') p2') as Hok2.
    { eapply pren_ok_sub; [exact Hok|]. intros o Ho. rewrite pconn_sym, (map_union_comm Σ1 (mproj Ψ2')).
      - rewrite <-EKD. apply pheld_pconn_1. done.
      - apply chans_disj_map. by destruct Hc2. }
    assert (∀ o, o ∈ dom Ψ1 → h o = o) as F1.
    { intros o Ho. apply Hfix'. rewrite dom_union_L, !dom_mproj. set_solver. }
    assert (∀ o, o ∈ dom Ψ2' → h o = o) as F2.
    { intros o Ho. apply Hfix'. rewrite dom_union_L, !dom_mproj. set_solver. }
    assert (kinj h (Ψ1 ∪ ΨC)) as K1 by (apply kinj_mproj_iff; rewrite mproj_union; by eapply pren_ok_kinj).
    assert (kinj h (Ψ2' ∪ ΨD')) as K2 by (apply kinj_mproj_iff; rewrite mproj_union; by eapply pren_ok_kinj).
    assert (kinj h ΨC) as KC by (apply (kinj_mono _ (Ψ1 ∪ ΨC)); [rewrite dom_union_L; set_solver|done]).
    assert (kinj h ΨD') as KDk by (apply (kinj_mono _ (Ψ2' ∪ ΨD')); [rewrite dom_union_L; set_solver|done]).
    assert (mren h (Ψ1 ∪ ΨC) = Ψ1 ∪ mren h ΨC) as E1 by (by apply mren_split).
    assert (mren h (Ψ2' ∪ ΨD') = Ψ2' ∪ mren h ΨD') as E2 by (by apply mren_split).
    assert (mconn cm Ψ1 (mren h ΨC) (set_map (gch h) q1.1) Ψ2' (mren h ΨD') (set_map (gch h) p2'.1)) as Hc'.
    { split.
      - rewrite !mproj_mren by done.
        assert (chans_of (mproj ΨC) = K) as EK by done.
        exact (conn_rename _ _ _ _ q1.1 p2'.1 Hc2 h (q1.2 ⊎ p2'.2) Hok Hfix').
      - apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm2)) as (Hcut & W1' & WC & W2 & WD).
        split_and!; [|done|by apply mwf_mren|done|by apply mwf_mren].
        apply mcut_mren; [by destruct Hok|done| |done].
        destruct Hc2 as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _]. intros o. rewrite <-!dm. apply Hcd. }
    assert (chans_of (mproj (mren h ΨC)) = set_map (gch h) K) as HK.
    { rewrite mproj_mren by done. apply chans_of_kren; [by destruct Hok|]. by apply kinj_mproj_iff. }
    assert (cnt cm (λ _, mwf (Ψ2' ∪ ΨD'))) as Hw2 by exact (proj2 (mconn_mwf _ _ _ _ _ _ _ Hm2)).
    rewrite <-HK. split.
    - intros Hc0. pose proof (cc_G2W CC W' p2' (Ψ2' ∪ ΨD') h Ψ1 (mren h ΨC) Ψ2' (mren h ΨD') h ∅ HW' (A0 Hc0)
        ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ Hw2)) as HG.
      rewrite !msdrop_empty, !pfuse_empty in HG. apply HG; [done|rewrite mproj_union; by apply pren_fuse_ok|by apply mfz_nil, (proj1 Hw)|done|done].
    - intros Hc0 j Hj. apply (cc_LW CC j W' (oadd_lt _ _ _ Hc0 Hj) Ψ1 (mren h ΨC) Ψ2' (mren h ΨD')); [| |done].
      + pose proof (HP1 h ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ (proj1 Hw))) as H.
        rewrite msdrop_empty, E1, pfuse_empty in H.
        eapply Pm_mono; [exact HW'|]. eapply Pm_down; [|exact H]. exact (olt_ole _ _ (oadd_lt _ _ _ Hc0 Hj)).
      + rewrite <-E2, <-(msdrop_empty (mren h (Ψ2' ∪ ΨD'))), <-pfuse_empty. apply Pm_fuse; [rewrite mproj_union; by apply pren_fuse_ok| |by apply mfz_nil|by apply A1].
        rewrite mproj_union. exact (conn_fside2 _ _ _ _ _ _ p2' ∅ TUnit tfree_unit eq_refl Hc2).
  Qed.

  Local Lemma Hq1e M1 : soup M1 = q1.2 → erase (q1.1, M1) = q1.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q1. Qed.
  Local Lemma Hq2e M2 : soup M2 = q2.2 → erase (q2.1, M2) = q2.
  Proof. intros H. unfold erase. simpl. rewrite H. by destruct q2. Qed.

  Local Lemma link_sym (o1 o2 : cend) : ({[o2]} ∪ {[o1]} : gset cend) = {[o1]} ∪ {[o2]}.
  Proof. cc_set_solver. Qed.

  Local Lemma soup_ins_fmap g (M1 M2 : gmap nat expr) i e' :
    M1 ##ₘ M2 → is_Some (M1 !! i) →
    soup (emap g <$> (<[i := e']> (M1 ∪ M2))) = emapE g (soup (<[i := e']> M1)) ⊎ emapE g (soup M2).
  Proof.
    intros Hd [e Hi]. assert (M2 !! i = None) as Hi2 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_l, map_fmap_union, soup_union, !soup_emap; [done|].
    apply map_disjoint_fmap. apply map_disjoint_insert_l. by split.
  Qed.

  Local Lemma soup_ins_fmap2 g (M1 M2 : gmap nat expr) i e' :
    M1 ##ₘ M2 → is_Some (M2 !! i) →
    soup (emap g <$> (<[i := e']> (M1 ∪ M2))) = emapE g (soup M1) ⊎ emapE g (soup (<[i := e']> M2)).
  Proof.
    intros Hd [e Hi]. assert (M1 !! i = None) as Hi1 by (apply eq_None_not_Some; intros [? ?]; eapply (disj_lookup_n M1 M2); eassumption).
    rewrite insert_union_r by done. rewrite map_fmap_union, soup_union, !soup_emap; [done|].
    apply map_disjoint_fmap. apply map_disjoint_insert_r. by split.
  Qed.

  Local Lemma not_linked12 i o1 o2 : ech o2 ∈ q1.1 ∪ q2.1 ∪ K →
    ∀ o, ¬ mlinked (q1.1 ∪ q2.1 ∪ K) (Ψ1 ∪ Ψ2) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) o.
  Proof.
    intros Ho o (i' & c & E & _ & Hd). injection E. intros; subst.
    destruct side_facts1 as (_ & _ & _ & F4). exfalso. eapply F4; [exact Hd|done].
  Qed.

  Local Lemma held12 i o1 o2 : ech o2 ∈ q1.1 ∪ q2.1 ∪ K →
    mheld (q1.1 ∪ q2.1 ∪ K) (Ψ1 ∪ Ψ2) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)).
  Proof. intros Ho i' c o E _. injection E. intros; subst. by right. Qed.

  (** A link of p1 whose kept end o2 is restricted in p1 and whose
      removed channel is a cut channel or restricted in p2. p1 takes the
      link of o2, and the composite is the result renamed by csub o1 o2. *)
  Lemma tau_link_own1 M1 M2 i e e' o1 o2 :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 → M1 !! i = Some e →
    tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ q2.1 ∪ K → ech o2 ∈ q1.1 →
    ∃ W' Ψ', W1 ⊑ W' ∧ ctau cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ψ' T
        (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi He Ho1 Ho2.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    assert (ech o1 ∉ q1.1) as Hn1 by (clear -Ho1 HCC HC1; cc_set_solver).
    assert (ech o1 ≠ ech o2) as Hne by (intros E; rewrite E in Hn1; done).
    assert (istep (q1.1, M1) (EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1)) (q1.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> M1))) as Hst1.
    { eapply p_act_link; [exact Hi|by rewrite link_sym|done]. }
    destruct H1 as (_ & _ & (Ht1 & _)).
    pose proof (Ht1 (q1.1, M1) _ _ (Hq1e M1 HM1) Hst1 eq_refl) as A. simpl in A.
    set (p1'' := erase (q1.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> M1))) in A.
    destruct A as (W' & Ψa & HW' & Hct & A).
    { unfold p1'', erase. simpl. rewrite mproj_union, chans_of_union. clear -HC1. cc_set_solver. }
    destruct side_facts1 as (F1 & F2 & F3 & F4).
    destruct (side_ctau cm Ψ1 ΨC Ψ2 ΨD q1.1 (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1)) Ψa F1 F2 ltac:(set_solver) F3 F4)
      as (Ψ1' & ΨC' & -> & E1 & EC & D1 & DC & Hct' & Hm');
      [intros i' c o E; injection E; intros; subst; done|exact Hct|
       apply cnt_intro; intros N Ecm; destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (? & ? & ? & _); by split_and!|].
    exists W', (Ψ1' ∪ Ψ2). split_and!; [done| |].
    { apply (ctau_swap _ _ _ _ _ _ Hct'); [|apply not_linked12; cc_set_solver|apply held12; cc_set_solver].
      intros o (i' & c & E & _ & Hdo). injection E. intros; subst. exfalso. eapply F4; [exact Hdo|clear -Ho1; set_solver]. }
    assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2))) =
      pconn (pmap (csub o1 o2) p1'') (pmap (csub o1 o2) q2) (set_map (gch (csub o1 o2)) K)) as ->.
    { unfold erase, pconn, pmap, p1''. simpl. f_equal.
      - by apply chan_eq_own.
      - rewrite soup_ins_fmap by eauto. rewrite soup_emap, emapE_emapE, HM2. f_equal.
        apply emapE_ext. intros o. simpl. symmetry. by apply csub_csub. }
    apply (ren_comp1 W' _ _ _ Ψ1' ΨC'); [done|exact A| |done|done| |].
    - split.
      + eapply conn_conv; [apply senv_eqv_sym, E1|apply senv_eqv_sym, EC|].
        apply (conn_C1 _ _ q1.1); [done| |]; unfold p1'', erase; simpl; clear -HCC HC1; cc_set_solver.
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm') as (? & ? & ?).
        destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & _ & _ & ? & ?). by split_and!.
    - apply pren_ok_csub_r; [done| |]; intros [H|H].
      + rewrite dom_union_L in H.
        apply elem_of_union in H as [H|H]; apply elem_of_chans_of in H; clear -H Ho2 HC1; cc_set_solver.
      + unfold p1'', erase in H. simpl in H. clear -H Ho2 HCC HC1. cc_set_solver.
      + rewrite dom_union_L in H. apply elem_of_union in H as [H|H]; apply elem_of_chans_of in H;
          rewrite ech_edual in H; clear -H Ho2 HC1; cc_set_solver.
      + unfold p1'', erase in H. simpl in H. rewrite ech_edual in H. clear -H Ho2 HCC HC1. cc_set_solver.
    - intros o Ho. apply csub_ne. intros E. rewrite dom_union_L in Ho.
      apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; rewrite E in Ho;
        clear -Ho Ho1 H1C H2C HC2 HC1; cc_set_solver.
  Qed.

  (** The mirror, a link of p2. *)
  Lemma tau_link_own2 M1 M2 i e e' o1 o2 :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 → M2 !! i = Some e →
    tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ q1.1 ∪ K → ech o2 ∈ q2.1 →
    ∃ W' Ψ', W1 ⊑ W' ∧ ctau cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ψ' T
        (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi He Ho1 Ho2.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    assert (ech o1 ∉ q2.1) as Hn1 by (clear -Ho1 HCC HC2; cc_set_solver).
    assert (ech o1 ≠ ech o2) as Hne by (intros E; rewrite E in Hn1; done).
    assert (istep (q2.1, M2) (EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1)) (q2.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> M2))) as Hst2.
    { eapply p_act_link; [exact Hi|by rewrite link_sym|done]. }
    destruct H2 as (_ & _ & (Ht2 & _)).
    pose proof (Ht2 (q2.1, M2) _ _ (Hq2e M2 HM2) Hst2 eq_refl) as A. simpl in A.
    set (p2'' := erase (q2.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> M2))) in A.
    pose proof KD as HKD.
    destruct A as (W' & Ψb & HW' & Hct & A).
    { unfold p2'', erase. simpl. rewrite mproj_union, chans_of_union, HKD. clear -HC2. cc_set_solver. }
    destruct side_facts2 as (F1 & F2 & F3 & F4).
    destruct (side_ctau cm Ψ2 ΨD Ψ1 ΨC q2.1 (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o2]} ∪ {[o1]}))) (PickLink o2 o1)) Ψb F1 F2 ltac:(set_solver) F3 F4)
      as (Ψ2' & ΨD' & -> & E2 & ED & D2 & DD & Hct' & Hm');
      [intros i' c o E; injection E; intros; subst; done|exact Hct|
       apply cnt_intro; intros N Ecm; destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut0 & _ & _ & ? & ?); split_and!; [|done|done];
       apply mcut_sym; [|done]; destruct Hc as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _]; intros o0; rewrite <-!dm; apply Hcd|].
    exists W', (Ψ1 ∪ Ψ2'). split_and!; [done| |].
    { rewrite U12, (map_union_comm Ψ1 Ψ2') by (apply map_disjoint_dom; rewrite D2; apply map_disjoint_dom, mdisj, chans_disj_map; by destruct Hc).
      apply (ctau_swap _ _ _ _ _ _ Hct').
      - intros o (i' & c & E & _ & Hdo). injection E. intros; subst. exfalso. eapply F4; [exact Hdo|clear -Ho1; set_solver].
      - intros o Ho. rewrite <-U12 in Ho. revert Ho. apply not_linked12. cc_set_solver.
      - rewrite <-U12. apply held12. cc_set_solver. }
    assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2))) =
      pconn (pmap (csub o1 o2) q1) (pmap (csub o1 o2) p2'') (set_map (gch (csub o1 o2)) K)) as ->.
    { unfold erase, pconn, pmap, p2''. simpl. f_equal.
      - by apply chan_eq_own2.
      - rewrite soup_ins_fmap2 by eauto. rewrite soup_emap, emapE_emapE, HM1. f_equal.
        apply emapE_ext. intros o. simpl. symmetry. by apply csub_csub. }
    apply (ren_comp2 W' _ _ _ Ψ2' ΨD'); [done|exact A| |done|done| |].
    - split.
      + apply conn_sym. eapply conn_conv; [apply senv_eqv_sym, E2|apply senv_eqv_sym, ED|]. apply conn_sym.
        apply (conn_C2 _ _ _ _ _ q2.1); [done| |]; unfold p2'', erase; simpl; clear -HCC HC2; cc_set_solver.
      + apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hm') as (Hc2 & ? & ?).
        destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & ? & ? & _ & _). split_and!; [|done..].
        apply mcut_sym; [|done]. destruct Hc as [_ _ [Hcd _] _ _ _ _ _ _ _ _ _].
        intros o0. rewrite DD, <-!dm, (Hcd (edual o0)), edual_edual. done.
    - apply pren_ok_csub_r; [done| |]; intros [H|H].
      + rewrite dom_union_L in H.
        apply elem_of_union in H as [H|H]; apply elem_of_chans_of in H; clear -H Ho2 HC2; cc_set_solver.
      + unfold p2'', erase in H. simpl in H. clear -H Ho2 HCC HC2. cc_set_solver.
      + rewrite dom_union_L in H. apply elem_of_union in H as [H|H]; apply elem_of_chans_of in H;
          rewrite ech_edual in H; clear -H Ho2 HC2; cc_set_solver.
      + unfold p2'', erase in H. simpl in H. rewrite ech_edual in H. clear -H Ho2 HCC HC2. cc_set_solver.
    - intros o Ho. apply csub_ne. intros E. rewrite dom_union_L in Ho.
      apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_chans_of in Ho; rewrite E in Ho;
        clear -Ho Ho1 H1C H2C HC1 HC2; cc_set_solver.
  Qed.

  Local Lemma mlk (A B : menv) o sx fm : (A ∪ B) !! o = Some (sx, fm) → (mproj A ∪ mproj B) !! o = Some sx.
  Proof. intros H. rewrite <-mproj_union. apply lookup_mproj_Some. eauto. Qed.

  Local Lemma mlk_r (A B : menv) o en : (A ∪ B) !! o = Some en → o ∉ dom (mproj A) → B !! o = Some en.
  Proof. intros H Hn. apply lookup_union_Some_raw in H as [H|[_ H]]; [|done]. exfalso. apply Hn. rewrite dm. by eapply elem_of_dom_2. Qed.

  Local Lemma mlk_l (A B : menv) o en : (A ∪ B) !! o = Some en → o ∈ dom (mproj A) → A !! o = Some en.
  Proof.
    intros H Hn. apply lookup_union_Some_raw in H as [H|[N H]]; [done|]. exfalso. rewrite dm in Hn.
    apply elem_of_dom in Hn as [? ?]. congruence.
  Qed.

  Local Lemma mproj_get (A : menv) o S x : mproj A !! o = Some (S, x) → ∃ fm, A !! o = Some ((S, x), fm).
  Proof. by intros ?%lookup_mproj_Some. Qed.

  Local Lemma cut_pair N o en en' : cm = Some N → ΨC !! o = Some en → ΨD !! edual o = Some en' → mpair N en en'.
  Proof. intros Ecm H H'. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hcut & _). exact (Hcut o en en' H H'). Qed.

  Local Lemma wf_C N o en : cm = Some N → ΨC !! o = Some en → fle en.2.1 en.2.2.
  Proof. intros Ecm H. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & _ & WC & _). by apply (WC o). Qed.
  Local Lemma wf_D N o en : cm = Some N → ΨD !! o = Some en → fle en.2.1 en.2.2.
  Proof. intros Ecm H. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & _ & _ & _ & WD). by apply (WD o). Qed.
  Local Lemma wf_1 N o en : cm = Some N → Ψ1 !! o = Some en → fle en.2.1 en.2.2.
  Proof. intros Ecm H. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & W1' & _). by apply (W1' o). Qed.
  Local Lemma wf_2 N o en : cm = Some N → Ψ2 !! o = Some en → fle en.2.1 en.2.2.
  Proof. intros Ecm H. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (_ & _ & _ & W2 & _). by apply (W2 o). Qed.

  Local Lemma mcut_del2 X Y : cnt cm (λ N, mcut N ΨC ΨD) → X ⊆ ΨC → Y ⊆ ΨD → cnt cm (λ N, mcut N X Y).
  Proof.
    intros H HX HY. apply cnt_intro. intros N Ecm o en en' E1 E2.
    apply (cnt_elim _ _ _ Ecm H o); [by eapply lookup_weaken|by eapply lookup_weaken].
  Qed.

  Local Lemma Hcut0 : cnt cm (λ N, mcut N ΨC ΨD).
  Proof. apply cnt_intro. intros N Ecm. by destruct (cnt_elim _ _ _ Ecm (proj2 Hm)). Qed.

  Local Lemma mwf_of N X (Y : menv) : cm = Some N → X ⊆ Y → mwf Y → mwf X.
  Proof. intros _ HXY HY. by eapply mwf_sub. Qed.

  (** A link of p1 on two ends it does not restrict: Q-Link of p1. The
      removed end o1 is a cut end, the kept end o2 an interface end
      (the holder of o1‾ in p2 now holds o2) or a cut end (p2 holds both
      ends of the channel of o2, a fusion). *)
  Lemma tau_link_ext1 M1 M2 i e e' o1 o2 :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 → M1 !! i = Some e →
    tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ q1.1 ∪ q2.1 ∪ K → ech o1 ∉ q1.1 → ech o2 ∉ q1.1 →
    ∃ Ψ', ctau cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W1 Ψ' T
        (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi He HoC Hn1 Hn2.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof KD as HKD.
    assert (istep (q1.1, M1) (EvOffer i (SLink ({[o1]} ∪ {[o2]}))) (q1.1 ∖ sentc (SLink ({[o1]} ∪ {[o2]})), <[i := e']> M1)) as Hst1.
    { eapply p_act_session; [exact Hi|exact He|]. simpl. rewrite set_map_union_L, !set_map_singleton_L. clear -Hn1 Hn2. cc_set_solver. }
    pose proof H1 as H1'. destruct H1' as (_ & _ & (_ & _ & _ & _ & _ & _ & Hl1)).
    destruct (Hl1 _ _ _ _ (Hq1e M1 HM1) Hst1) as (oa & ob & Sa & Sb & x & fma & fmb & Eab & Nab & La & Lb & Hab & Hcl & A).
    simpl in A. rewrite difference_empty_L in A.
    assert (∃ S1 S2 y fm1 fm2, (Ψ1 ∪ ΨC) !! o1 = Some ((S1, y), fm1) ∧ (Ψ1 ∪ ΨC) !! o2 = Some ((S2, y‾), fm2) ∧ sdual S1 S2 ∧ o1 ≠ o2 ∧
      mat_cost_P n (c_link κ) (Pm κ cm) X1 W1 (delete o1 (delete o2 (Ψ1 ∪ ΨC))) T (erase (q1.1, <[i := e']> M1)))
      as (S1 & S2 & y & fm1 & fm2 & L1m & L2m & H12' & No & A').
    { destruct (pair_eq _ _ _ _ Eab Nab) as [[-> ->]|[-> ->]].
      - exists Sa, Sb, x, fma, fmb. done.
      - exists Sb, Sa, (x‾), fmb, fma. rewrite pt_dual_dual. split_and!; [done|done|by apply sdual_sym|done|].
        by rewrite delete_delete. }
    clear Eab Nab La Lb Hab A oa ob Sa Sb x fma fmb.
    pose proof (mlk _ _ _ _ _ L1m) as L1. pose proof (mlk _ _ _ _ _ L2m) as L2.
    assert (∀ N, cm = Some N → lgt N fm1.1 fm2.2 ∧ lgt N fm2.1 fm1.2 ∧ ssub S1 (dual S2)) as Hlk.
    { intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcl) as [Hlok Hpl].
      destruct (lok_get _ _ _ _ _ _ Hlok No L1m L2m) as [Q1 Q2]. split_and!; [done|done|].
      exact (plink_get _ _ _ _ _ Hpl No L1m L2m). }
    pose proof (pfree_1C _ _ _ _ _ _ Hc) as Hpf.
    assert (o1 ∈ dom ΣC) as D1.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[_ D]]; [|done]. exfalso.
      apply elem_of_chans_of in D. clear -D HoC H12 H1C HC1 HC2. cc_set_solver. }
    pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as Co1.
    assert (ΣC !! o1 = Some (S1, y)) as L1c by (destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[? _]]; [tauto|done]).
    assert (ΨC !! o1 = Some ((S1, y), fm1)) as L1cm by (apply (mlk_r Ψ1); [done|tauto]).
    assert (ech o1 ≠ ech o2) as Hne.
    { intros E. apply ech_eq in E as [E|E]; [done|]. apply (Hpf o1); [by eapply elem_of_dom_2|rewrite <-E; by eapply elem_of_dom_2]. }
    destruct (proj2 Hcut _ _ _ L1c) as (S1' & L1d & Hd1').
    destruct (mproj_get _ _ _ _ L1d) as [fmd L1dm].
    assert (ech o1 ∉ q2.1) as Hn1' by tauto.
    set (h := csub o1 o2).
    set (p1' := erase (q1.1, <[i := e']> M1)) in A'.
    assert (∀ o, pheld (delete o1 (delete o2 (Σ1 ∪ ΣC))) p1' o → h o = o) as Hfix1.
    { intros o [Ho|Ho]; apply csub_ne.
      - rewrite !dom_delete_L in Ho. intros E. apply ech_eq in E as [E|E]; [cc_set_solver|].
        apply elem_of_difference in Ho as [Ho _]. apply elem_of_difference in Ho as [Ho _].
        rewrite dom_union_L, elem_of_union in Ho. subst. rewrite edual_edual in Co1. tauto.
      - simpl in Ho. intros E. rewrite E in Ho. done. }
    destruct (ren_held_id h _ _ (csub_dcomm _ _ (not_eq_sym Hne)) Hfix1) as (Hok1 & Hk1 & Hc1').
    assert (mren h (delete o1 (delete o2 (Ψ1 ∪ ΨC))) = delete o1 (delete o2 (Ψ1 ∪ ΨC))) as Hk1m.
    { apply mren_held_id. intros o Ho. apply Hfix1. left. by rewrite <-mproj_union, <-!mproj_delete, dom_mproj. }
    assert (fuse_ok h ∅ (mproj (delete o1 (delete o2 (Ψ1 ∪ ΨC)))) p1') as Hfo1.
    { rewrite !mproj_delete, mproj_union. by apply pren_fuse_ok. }
    assert (cnt cm (λ _, mwf (delete o1 (delete o2 (Ψ1 ∪ ΨC))))) as Hwp1.
    { apply cnt_intro. intros N Ecm. apply mwf_delete, mwf_delete. exact (cnt_elim _ _ _ Ecm (proj1 Hw)). }
    assert (fside ∅ (mproj (delete o1 (delete o2 (Ψ1 ∪ ΨC)))) T p1') as Hfs1.
    { rewrite !mproj_delete, mproj_union.
      eapply fside_sub; [exact (conn_fside1 _ _ _ _ _ _ q1 ∅ T HT eq_refl Hc)| |done]. rewrite !dom_delete_L. cc_set_solver. }
    assert (set_map (gch h) q1.1 = q1.1) as G1e by (unfold h; rewrite set_map_gch_csub, decide_False by done; cc_set_solver).
    assert (set_map (gch h) q2.1 = q2.1) as G2e by (unfold h; rewrite set_map_gch_csub, decide_False by done; cc_set_solver).
    assert (soup (emap h <$> (<[i := e']> (M1 ∪ M2))) = (pmap h p1').2 ⊎ emapE h q2.2) as Es.
    { rewrite soup_ins_fmap by eauto. unfold pmap, p1', erase. simpl. by rewrite HM2. }
    destruct (conn_del _ _ _ _ _ _ o1 Hc D1) as [_ HK1].
    destruct (lookup_1C _ _ _ _ L2) as [[L2' D2]|[L2' D2]].
    - (* o2 is an interface end of p1 *)
      pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as Co2.
      assert (Ψ1 !! o2 = Some ((S2, y‾), fm2)) as L2m1 by (by apply (mlk_l _ ΨC)).
      set (d := ((S1', y‾), fmd)).
      assert (mren h (Ψ2 ∪ ΨD) = <[o2 := d]> (Ψ2 ∪ delete (edual o1) ΨD)) as Khm.
      { unfold h. rewrite (mren_csub_eq _ _ _ d).
        - rewrite delete_union, (delete_id Ψ2); [done|apply not_elem_of_dom; rewrite <-dm; tauto].
        - apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done].
        - rewrite dom_union_L, <-!dom_mproj. clear -Co1. cc_set_solver.
        - rewrite dom_union_L, <-!dom_mproj. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      assert (pren_ok h (Σ2 ∪ ΣD) q2) as Hok2.
      { apply pren_ok_csub; [by apply not_eq_sym| | |]; intros [H|H]; rewrite ?dom_union_L in H; simpl in H;
          rewrite ?ech_edual in H; clear -H Co1 Co2 Hn1'; cc_set_solver. }
      assert (Pm κ cm n W1 (<[o2 := d]> Ψ2 ∪ delete (edual o1) ΨD) TUnit (pmap h q2)) as P2.
      { pose proof (HP2 h ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ (proj2 Hw))) as P.
        rewrite msdrop_empty, pfuse_empty, Khm in P. by rewrite <-insert_union_l. }
      assert (delete o1 (delete o2 (Ψ1 ∪ ΨC)) = delete o2 Ψ1 ∪ delete o1 ΨC) as E1m.
      { rewrite !delete_union. rewrite (delete_id (delete o2 Ψ1) o1), (delete_id ΨC o2); [done| |].
        - apply not_elem_of_dom. rewrite <-dm. tauto.
        - apply not_elem_of_dom. rewrite dom_delete_L, <-dom_mproj. clear -Co1. cc_set_solver. }
      assert (delete o2 Σ1 ∪ <[o2 := (S2, y‾)]> Σ2 = Σ1 ∪ Σ2) as EI.
      { rewrite <-insert_union_r by (apply lookup_delete_eq). rewrite <-(delete_id Σ2 o2) at 1 by (apply not_elem_of_dom; tauto). rewrite <-delete_union.
        apply insert_delete_id. by apply lookup_union_Some_l. }
      pose proof (conn_link_iface _ _ _ _ _ _ o1 o2 S2 (y‾) Hc D1 L2') as Hcn0.
      assert (conn (delete o2 Σ1) (delete o1 ΣC) q1.1 (<[o2 := (S1', y‾)]> Σ2) (delete (edual o1) ΣD) q2.1) as Hcn.
      { apply conn_sym. rewrite <-(insert_insert_eq Σ2 o2 (S1', y‾) (S2, y‾)).
        apply conn_retype1; [by apply conn_sym|]. rewrite dom_insert_L. cc_set_solver. }
      assert (mconn cm (delete o2 Ψ1) (delete o1 ΨC) q1.1 (<[o2 := d]> Ψ2) (delete (edual o1) ΨD) q2.1) as Hcm.
      { split; [by rewrite !mproj_delete, mproj_insert|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hct & W1' & WC & W2 & WD).
        split_and!.
        - intros o en en' E1 E2. apply lookup_delete_Some in E1 as [_ E1]. apply lookup_delete_Some in E2 as [_ E2].
          by apply (Hct o).
        - by apply mwf_delete.
        - by apply mwf_delete.
        - apply mwf_insert; [done|]. by apply (WD (edual o1)).
        - by apply mwf_delete. }
      set (X := delete o2 Ψ1 ∪ <[o2 := d]> Ψ2).
      destruct (pick_iface cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) X)
        as (Ψ' & Hct & Hcr).
      { unfold X. rewrite !mproj_union, mproj_delete, mproj_insert. simpl. rewrite <-EI.
        apply senv_eqv_union; [apply senv_eqv_refl|]. apply senv_eqv_insert; [apply senv_eqv_refl|].
        eapply sdual_trans_l; [exact Hd1'|exact H12']. }
      { intros N Ecm. destruct (Hlk N Ecm) as (Q1 & Q2 & Q3).
        assert (mixfit N ((S2, y‾), fm2) d) as Hfit.
        { apply (mixfit_link N ((S1, y), fm1)); [done|done|done|by apply (cut_pair N o1)|by apply (wf_C N o1 _ Ecm)
            |by apply (wf_D N (edual o1) _ Ecm)|done]. }
        assert (X = <[o2 := d]> (Ψ1 ∪ Ψ2)) as EX.
        { unfold X. apply insert_move; [by eapply elem_of_dom_2|rewrite <-dm; tauto]. }
        split; [split|].
        - intros o (i' & c & E & _ & Hdo). assert (o = o2) as -> by (injection E; intros; congruence).
          exists ((S2, y‾), fm2), d. split_and!; [by apply lookup_union_Some_l|done|done].
        - intros Hno. exfalso. apply (Hno o2). exists i, o1. split_and!; [done|done|].
          rewrite dom_union_L. apply elem_of_union_l. by eapply elem_of_dom_2.
        - intros i' c o E _. assert (o = o2) as -> by (injection E; intros; congruence). left.
          rewrite dom_union_L. apply elem_of_union_l. by eapply elem_of_dom_2. }
      exists Ψ'. split; [exact Hct|].
      assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap h <$> (<[i := e']> (M1 ∪ M2))) =
        pconn (pmap h p1') (pmap h q2) (chans_of (mproj (delete o1 ΨC)))) as ->.
      { unfold erase, pconn. cbn [fst snd]. rewrite Es, mproj_delete. f_equal. unfold pmap. simpl. rewrite G1e, G2e, HK1.
        clear -Hn1 Hn1'. cc_set_solver. }
      destruct A' as [A0 A1]. split.
      + intros Hz. apply (Pm_crel κ cm n W1 X Ψ' T _ HT Hcr).
        pose proof (G1 p1' _ h (delete o2 Ψ1) (delete o1 ΨC) (<[o2 := d]> Ψ2) (delete (edual o1) ΨD) (pmap h q2) (A0 Hz) Hfo1 (mfz_nil cm h _ Hwp1)) as HG.
        rewrite msdrop_empty, pfuse_empty, Hk1m in HG. apply HG; [exact E1m|exact P2|].
        rewrite Hc1'. unfold pmap, p1', erase. simpl. by rewrite G2e.
      + intros Hz j Hj. apply (Pm_crel κ cm j W1 X Ψ' T _ HT Hcr).
        apply (L j (oadd_lt _ _ _ Hz Hj) (delete o2 Ψ1) (delete o1 ΨC) (<[o2 := d]> Ψ2) (delete (edual o1) ΨD)).
        * rewrite <-E1m, <-Hk1m, <-(msdrop_empty (mren h (delete o1 (delete o2 (Ψ1 ∪ ΨC))))), <-pfuse_empty.
          apply Pm_fuse; [done|done|by apply mfz_nil|by apply A1].
        * eapply Pm_down; [|exact P2]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
        * rewrite Hc1'. unfold pmap, p1', erase. simpl. by rewrite G2e.
    - (* o2 is a cut end of p1 *)
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2) as Co2.
      assert (ΨC !! o2 = Some ((S2, y‾), fm2)) as L2cm by (apply (mlk_r Ψ1); [done|tauto]).
      destruct (proj2 Hcut _ _ _ L2') as (S2' & L2d & Hd2'). rewrite pt_dual_dual in L2d.
      destruct (mproj_get _ _ _ _ L2d) as [fmd2 L2dm].
      assert (o2 ≠ edual o1) as No' by (intros ->; tauto).
      assert (kren h (Σ2 ∪ ΣD) = <[o2 := (S1', y‾)]> (delete (edual o1) (Σ2 ∪ ΣD))) as Kh.
      { unfold h. apply kren_csub_eq.
        - by apply (lookup_2D_D Σ1 ΣC Σ2 ΣD q1.1 q2.1).
        - rewrite dom_union_L. clear -Co1. cc_set_solver.
        - rewrite dom_union_L. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      set (d1 := ((S1', y‾), fmd)). set (d2 := ((S2', y), fmd2)).
      assert (mren h (Ψ2 ∪ ΨD) = <[o2 := d1]> (delete (edual o1) (Ψ2 ∪ ΨD))) as Khm.
      { unfold h. apply mren_csub_eq.
        - apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done].
        - rewrite dom_union_L, <-!dom_mproj. clear -Co1. cc_set_solver.
        - rewrite dom_union_L, <-!dom_mproj. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      assert (fuse_ok h {[ech o2]} (Σ2 ∪ ΣD) q2) as Hok2.
      { apply fuse_ok_csub_cut; [by apply not_eq_sym| | |].
        - intros [H|H]; rewrite ?dom_union_L in H; simpl in H; clear -H Co1 Hn1'; cc_set_solver.
        - intros [H|H]; rewrite ?dom_union_L in H; simpl in H; clear -H Co2; cc_set_solver.
        - fold h. rewrite Kh. intros o Ho. apply elem_of_singleton in Ho. apply ech_eq in Ho as [Eo|Eo].
          + subst o. exists S1', (y‾), S2'. rewrite lookup_insert_eq, lookup_insert_ne by first [apply ne_edual|apply edual_ne].
            rewrite lookup_delete_ne by (intros E; apply No; by apply edual_inj).
            split_and!; [done| |].
            * rewrite pt_dual_dual. by apply (lookup_2D_D Σ1 ΣC Σ2 ΣD q1.1 q2.1).
            * by apply (sdual_dual_dual S1 S1' S2 S2').
          + assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done). exists S2', y, S1'. rewrite edual_edual, lookup_insert_eq, lookup_insert_ne by first [apply ne_edual|apply edual_ne].
            rewrite lookup_delete_ne by (intros E; apply No; by apply edual_inj).
            split_and!; [by apply (lookup_2D_D Σ1 ΣC Σ2 ΣD q1.1 q2.1)|done|].
            apply sdual_sym. by apply (sdual_dual_dual S1 S1' S2 S2'). }
      assert (sdrop {[ech o2]} (kren h (Σ2 ∪ ΣD)) = Σ2 ∪ delete (edual o1) (delete (edual o2) ΣD)) as ES.
      { rewrite Kh. apply map_eq. intros o. destruct (decide (ech o = ech o2)) as [Eo|Eo].
        - assert (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ2 ∪ ΣD))) !! o = None) as ->.
          { apply eq_None_not_Some. intros [v Hv]. apply sdrop_lookup in Hv as [_ Hv]. apply Hv. rewrite Eo. by apply elem_of_singleton. }
          symmetry. apply lookup_union_None.
          apply ech_eq in Eo as [Eo|Eo]; [subst o|assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done)]; split.
          + apply not_elem_of_dom. tauto.
          + rewrite lookup_delete_ne by (intros E; apply No'; by rewrite E). rewrite lookup_delete_ne by apply edual_ne.
            apply not_elem_of_dom. tauto.
          + apply not_elem_of_dom. tauto.
          + rewrite lookup_delete_ne by (intros E; apply edual_inj in E; by apply No). by rewrite lookup_delete_eq.
        - destruct (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ2 ∪ ΣD))) !! o) as [v|] eqn:Ev.
          + apply sdrop_lookup in Ev as [Ev _]. rewrite lookup_insert_ne in Ev by (intros ->; done).
            apply lookup_delete_Some in Ev as [Ne Ev]. symmetry.
            rewrite <-(delete_id Σ2 (edual o1)) by (apply not_elem_of_dom; tauto).
            rewrite <-delete_union, lookup_delete_ne by done.
            rewrite <-(delete_id Σ2 (edual o2)) at 1 by (apply not_elem_of_dom; tauto).
            rewrite <-delete_union, lookup_delete_ne by (intros <-; apply Eo; by rewrite ech_edual). done.
          + symmetry. apply eq_None_not_Some. intros [v Hv].
            assert (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ2 ∪ ΣD))) !! o = Some v) as Hc'; [|congruence].
            apply sdrop_lookup. split; [|by intros ?%elem_of_singleton]. rewrite lookup_insert_ne by (intros ->; done).
            apply lookup_union_Some_raw in Hv as [Hv|[Nv Hv]].
            * rewrite lookup_delete_ne by (intros <-; apply elem_of_dom_2 in Hv; tauto).
              by apply lookup_union_Some_l.
            * apply lookup_delete_Some in Hv as [N1 Hv]. apply lookup_delete_Some in Hv as [N2 Hv].
              rewrite lookup_delete_ne by done. apply lookup_union_Some_raw. by right. }
      assert (kinj h (Ψ2 ∪ ΨD)) as Kk2 by (apply kinj_mproj_iff; rewrite mproj_union; by eapply fuse_ok_kinj).
      assert (msdrop {[ech o2]} (mren h (Ψ2 ∪ ΨD)) = Ψ2 ∪ delete (edual o1) (delete (edual o2) ΨD)) as ESm.
      { apply (submap_dom_eq _ _ (Ψ2 ∪ ΨD)).
        - apply map_subseteq_spec. intros k v Hk. apply msdrop_lookup in Hk as [Hk Nk]. rewrite Khm in Hk.
          apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [exfalso; apply Nk; set_solver|].
          by apply lookup_delete_Some in Hk as [_ Hk].
        - apply map_subseteq_spec. intros k v Hk. apply lookup_union_Some_raw in Hk as [Hk|[_ Hk]]; [by apply lookup_union_Some_l|].
          apply lookup_delete_Some in Hk as [_ Hk]. apply lookup_delete_Some in Hk as [_ Hk].
          apply lookup_union_Some_r; [by apply mdisj|done].
        - rewrite <-!dom_mproj. f_equal. rewrite mproj_fused; [|by rewrite mproj_union; eapply fuse_ok_kinj].
          rewrite mproj_union, ES, mproj_union, !mproj_delete. done. }
      assert (mfz cm h {[ech o2]} (Ψ2 ∪ ΨD)) as Hmfz.
      { apply cnt_intro. intros N Ecm. split; [|exact (cnt_elim _ _ _ Ecm (proj2 Hw))].
        destruct (Hlk N Ecm) as (Q1 & Q2 & Q3).
        assert (mpair N d1 d2) as Hp.
        { apply (mpair_link N ((S1, y), fm1) ((S2, y‾), fm2)); [done|done|done|by apply (cut_pair N o1)|by apply (cut_pair N o2)
            |by apply (wf_C N o1 _ Ecm)|by apply (wf_C N o2 _ Ecm)]. }
        assert ((Ψ2 ∪ ΨD) !! edual o2 = Some d2) as L2u.
        { apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done]. }
        rewrite Khm. intros o en en' Ho E1 E2. apply elem_of_singleton in Ho. symmetry in Ho. apply ech_eq in Ho as [Eo|Eo]; subst o.
        - rewrite lookup_insert_eq in E1. injection E1 as <-.
          rewrite lookup_insert_ne in E2 by first [apply ne_edual|apply edual_ne]. rewrite lookup_delete_ne in E2 by (intros E; apply edual_inj in E; by apply No).
          rewrite L2u in E2. by injection E2 as <-.
        - rewrite edual_edual, lookup_insert_eq in E2. injection E2 as <-.
          rewrite lookup_insert_ne in E1 by first [apply ne_edual|apply edual_ne]. rewrite lookup_delete_ne in E1 by (intros E; apply edual_inj in E; by apply No).
          rewrite L2u in E1. injection E1 as <-. by apply mpair_sym. }
      assert (delete o1 (delete o2 (Ψ1 ∪ ΨC)) = Ψ1 ∪ delete o1 (delete o2 ΨC)) as E1m.
      { rewrite !delete_union. rewrite (delete_id Ψ1 o2), (delete_id Ψ1 o1);
          [done|apply not_elem_of_dom; rewrite <-dm; tauto|apply not_elem_of_dom; rewrite <-dm; tauto]. }
      destruct (conn_del _ _ _ _ _ _ o2 Hc D2) as [Hca HKa].
      destruct (conn_del _ _ _ _ _ _ o1 Hca) as [Hcb HKb]; [rewrite dom_delete_L; clear -D1 No; cc_set_solver|].
      assert (conn Σ1 (delete o1 (delete o2 ΣC)) q1.1 Σ2 (delete (edual o1) (delete (edual o2) ΣD)) (q2.1 ∪ {[ech o2]})) as Hcn.
      { assert (ech o2 ∉ q1.1) as N2 by (destruct Co2 as (_ & _ & _ & ? & _); done).
        assert (ech o2 ∈ K) as Ek by (by apply elem_of_chans_of).
        apply (conn_C2 _ _ _ _ _ q2.1); [done| |]; rewrite ?HKb, ?HKa.
        - apply disjoint_union_l. split.
          + clear -HCC HC2. cc_set_solver.
          + apply disjoint_singleton_l. clear -N2. cc_set_solver.
        - apply disjoint_union_l. split.
          + clear -HC2. cc_set_solver.
          + apply disjoint_singleton_l. clear -Ek H1C H2C. cc_set_solver. }
      assert (mconn cm Ψ1 (delete o1 (delete o2 ΨC)) q1.1 Ψ2 (delete (edual o1) (delete (edual o2) ΨD)) (q2.1 ∪ {[ech o2]})) as Hcm.
      { split; [by rewrite !mproj_delete|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hct & W1' & WC & W2 & WD).
        split_and!.
        - intros o en en' E1 E2. apply lookup_delete_Some in E1 as [_ E1]. apply lookup_delete_Some in E1 as [_ E1].
          apply lookup_delete_Some in E2 as [_ E2]. apply lookup_delete_Some in E2 as [_ E2]. by apply (Hct o).
        - done.
        - by apply mwf_delete, mwf_delete.
        - done.
        - by apply mwf_delete, mwf_delete. }
      exists (Ψ1 ∪ Ψ2). split.
      { apply ctau_keep.
        - intros o (i' & c & E & _ & Hdo). assert (o = o2) as -> by (injection E; intros; congruence).
          rewrite dom_union_L, <-!dom_mproj in Hdo. clear -Hdo Co2. set_solver.
        - intros i' c o E _. assert (o = o2) as -> by (injection E; intros; congruence). right.
          apply elem_of_union_r. by apply elem_of_chans_of. }
      assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap h <$> (<[i := e']> (M1 ∪ M2))) =
        pconn (pmap h p1') (pfuse h {[ech o2]} q2) (chans_of (mproj (delete o1 (delete o2 ΨC))))) as ->.
      { unfold erase, pconn. cbn [fst snd]. rewrite Es, !mproj_delete. f_equal. unfold pmap, pfuse. simpl. rewrite G1e, G2e, HKb, HKa.
        apply elem_of_chans_of in D1, D2. clear -Hn1 Hn1' D1 D2 Hne. apply set_eq. intros c.
        destruct (decide (c = ech o2)) as [->|?]; cc_set_solver. }
      pose proof (HP2 h {[ech o2]} ltac:(by rewrite mproj_union) Hmfz) as P2. rewrite ESm in P2.
      destruct A' as [A0 A1]. split.
      + intros Hz. pose proof (G1 p1' _ h Ψ1 (delete o1 (delete o2 ΨC)) Ψ2 (delete (edual o1) (delete (edual o2) ΨD)) (pfuse h {[ech o2]} q2) (A0 Hz) Hfo1 (mfz_nil cm h _ Hwp1)) as HG.
        rewrite msdrop_empty, pfuse_empty, Hk1m in HG. apply HG; [exact E1m|exact P2|].
        rewrite Hc1'. unfold pfuse, p1', erase. simpl. by rewrite G2e.
      + intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1 (delete o1 (delete o2 ΨC)) Ψ2 (delete (edual o1) (delete (edual o2) ΨD))).
        * rewrite <-E1m, <-Hk1m, <-(msdrop_empty (mren h (delete o1 (delete o2 (Ψ1 ∪ ΨC))))), <-pfuse_empty.
          apply Pm_fuse; [done|done|by apply mfz_nil|by apply A1].
        * eapply Pm_down; [|exact P2]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
        * rewrite Hc1'. unfold pfuse, p1', erase. simpl. by rewrite G2e.
  Qed.

  (** The mirror, a link of p2 on two ends it does not restrict. *)
  Lemma tau_link_ext2 M1 M2 i e e' o1 o2 :
    M1 ##ₘ M2 → soup M1 = q1.2 → soup M2 = q2.2 → M2 !! i = Some e →
    tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ q1.1 ∪ q2.1 ∪ K → ech o1 ∉ q2.1 → ech o2 ∉ q2.1 →
    ∃ Ψ', ctau cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) Ψ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W1 Ψ' T
        (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> (M1 ∪ M2)))).
  Proof.
    intros Hd HM1 HM2 Hi He HoC Hn1 Hn2.
    pose proof Hc as Hc0. destruct Hc0 as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    pose proof KD as HKD. pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs.
    assert (istep (q2.1, M2) (EvOffer i (SLink ({[o1]} ∪ {[o2]}))) (q2.1 ∖ sentc (SLink ({[o1]} ∪ {[o2]})), <[i := e']> M2)) as Hst2.
    { eapply p_act_session; [exact Hi|exact He|]. simpl. rewrite set_map_union_L, !set_map_singleton_L. clear -Hn1 Hn2. cc_set_solver. }
    pose proof H2 as H2'. destruct H2' as (_ & _ & (_ & _ & _ & _ & _ & _ & Hl2)).
    destruct (Hl2 _ _ _ _ (Hq2e M2 HM2) Hst2) as (oa & ob & Sa & Sb & x & fma & fmb & Eab & Nab & La & Lb & Hab & Hcl & A).
    simpl in A. rewrite difference_empty_L in A.
    assert (∃ S1 S2 y fm1 fm2, (Ψ2 ∪ ΨD) !! o1 = Some ((S1, y), fm1) ∧ (Ψ2 ∪ ΨD) !! o2 = Some ((S2, y‾), fm2) ∧ sdual S1 S2 ∧ o1 ≠ o2 ∧
      mat_cost_P n (c_link κ) (Pm κ cm) X2 W1 (delete o1 (delete o2 (Ψ2 ∪ ΨD))) TUnit (erase (q2.1, <[i := e']> M2)))
      as (S1 & S2 & y & fm1 & fm2 & L1m & L2m & H12' & No & A').
    { destruct (pair_eq _ _ _ _ Eab Nab) as [[-> ->]|[-> ->]].
      - exists Sa, Sb, x, fma, fmb. done.
      - exists Sb, Sa, (x‾), fmb, fma. rewrite pt_dual_dual. split_and!; [done|done|by apply sdual_sym|done|].
        by rewrite delete_delete. }
    clear Eab Nab La Lb Hab A oa ob Sa Sb x fma fmb.
    pose proof (mlk _ _ _ _ _ L1m) as L1. pose proof (mlk _ _ _ _ _ L2m) as L2.
    assert (∀ N, cm = Some N → lgt N fm1.1 fm2.2 ∧ lgt N fm2.1 fm1.2 ∧ ssub S1 (dual S2)) as Hlk.
    { intros N Ecm. destruct (cnt_elim _ _ _ Ecm Hcl) as [Hlok Hpl].
      destruct (lok_get _ _ _ _ _ _ Hlok No L1m L2m) as [Q1 Q2]. split_and!; [done|done|].
      exact (plink_get _ _ _ _ _ Hpl No L1m L2m). }
    pose proof (pfree_1C _ _ _ _ _ _ Hcs) as Hpf.
    assert (o1 ∈ dom ΣD) as D1.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[_ D]]; [|done]. exfalso.
      apply elem_of_chans_of in D. clear -D HoC H12 H2C HC1 HC2 HKD. rewrite <-HKD in HoC. cc_set_solver. }
    pose proof (cls_C _ _ _ _ _ _ Hcs o1 D1) as Co1.
    assert (ΣD !! o1 = Some (S1, y)) as L1c by (destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[? _]]; [tauto|done]).
    assert (ΨD !! o1 = Some ((S1, y), fm1)) as L1dm by (apply (mlk_r Ψ2); [done|tauto]).
    assert (ech o1 ≠ ech o2) as Hne.
    { intros E. apply ech_eq in E as [E|E]; [done|]. apply (Hpf o1); [by eapply elem_of_dom_2|rewrite <-E; by eapply elem_of_dom_2]. }
    destruct (proj2 (cut_dual_sym _ _ HfC Hcut) _ _ _ L1c) as (S1' & L1d & Hd1').
    destruct (mproj_get _ _ _ _ L1d) as [fmc L1cm].
    assert (ech o1 ∉ q1.1) as Hn1' by tauto.
    set (h := csub o1 o2).
    set (p2' := erase (q2.1, <[i := e']> M2)) in A'.
    assert (∀ o, pheld (delete o1 (delete o2 (Σ2 ∪ ΣD))) p2' o → h o = o) as Hfix2.
    { intros o [Ho|Ho]; apply csub_ne.
      - rewrite !dom_delete_L in Ho. intros E. apply ech_eq in E as [E|E]; [cc_set_solver|].
        apply elem_of_difference in Ho as [Ho _]. apply elem_of_difference in Ho as [Ho _].
        rewrite dom_union_L, elem_of_union in Ho. subst. rewrite edual_edual in Co1. tauto.
      - simpl in Ho. intros E. rewrite E in Ho. done. }
    destruct (ren_held_id h _ _ (csub_dcomm _ _ (not_eq_sym Hne)) Hfix2) as (Hok2 & Hk2 & Hc2').
    assert (mren h (delete o1 (delete o2 (Ψ2 ∪ ΨD))) = delete o1 (delete o2 (Ψ2 ∪ ΨD))) as Hk2m.
    { apply mren_held_id. intros o Ho. apply Hfix2. left. by rewrite <-mproj_union, <-!mproj_delete, dom_mproj. }
    assert (fuse_ok h ∅ (mproj (delete o1 (delete o2 (Ψ2 ∪ ΨD)))) p2') as Hfo2.
    { rewrite !mproj_delete, mproj_union. by apply pren_fuse_ok. }
    assert (cnt cm (λ _, mwf (delete o1 (delete o2 (Ψ2 ∪ ΨD))))) as Hwp2.
    { apply cnt_intro. intros N Ecm. apply mwf_delete, mwf_delete. exact (cnt_elim _ _ _ Ecm (proj2 Hw)). }
    assert (fside ∅ (mproj (delete o1 (delete o2 (Ψ2 ∪ ΨD)))) TUnit p2') as Hfs2.
    { rewrite !mproj_delete, mproj_union.
      eapply fside_sub; [exact (conn_fside2 _ _ _ _ _ _ q2 ∅ TUnit tfree_unit eq_refl Hc)| |done]. rewrite !dom_delete_L. cc_set_solver. }
    assert (set_map (gch h) q1.1 = q1.1) as G1e by (unfold h; rewrite set_map_gch_csub, decide_False by done; cc_set_solver).
    assert (set_map (gch h) q2.1 = q2.1) as G2e by (unfold h; rewrite set_map_gch_csub, decide_False by done; cc_set_solver).
    assert (soup (emap h <$> (<[i := e']> (M1 ∪ M2))) = emapE h q1.2 ⊎ (pmap h p2').2) as Es.
    { rewrite soup_ins_fmap2 by eauto. unfold pmap, p2', erase. simpl. by rewrite HM1. }
    destruct (conn_del _ _ _ _ _ _ o1 Hcs D1) as [_ HK1].
    destruct (lookup_1C _ _ _ _ L2) as [[L2' D2]|[L2' D2]].
    - (* o2 is an interface end of p2 *)
      pose proof (cls_1 _ _ _ _ _ _ Hcs o2 D2) as Co2.
      assert (Ψ2 !! o2 = Some ((S2, y‾), fm2)) as L2m2 by (by apply (mlk_l _ ΨD)).
      set (c := ((S1', y‾), fmc)).
      assert (mren h (Ψ1 ∪ ΨC) = <[o2 := c]> (Ψ1 ∪ delete (edual o1) ΨC)) as Khm.
      { unfold h. rewrite (mren_csub_eq _ _ _ c).
        - rewrite delete_union, (delete_id Ψ1); [done|apply not_elem_of_dom; rewrite <-dm; tauto].
        - apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done].
        - rewrite dom_union_L, <-!dom_mproj. clear -Co1. cc_set_solver.
        - rewrite dom_union_L, <-!dom_mproj. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      assert (pren_ok h (Σ1 ∪ ΣC) q1) as Hok1.
      { apply pren_ok_csub; [by apply not_eq_sym| | |]; intros [H|H]; rewrite ?dom_union_L in H; simpl in H;
          rewrite ?ech_edual in H; clear -H Co1 Co2 Hn1'; cc_set_solver. }
      assert (Pm κ cm n W1 (<[o2 := c]> Ψ1 ∪ delete (edual o1) ΨC) T (pmap h q1)) as P1.
      { pose proof (HP1 h ∅ ltac:(rewrite mproj_union; by apply pren_fuse_ok) (mfz_nil cm h _ (proj1 Hw))) as P.
        rewrite msdrop_empty, pfuse_empty, Khm in P. by rewrite <-insert_union_l. }
      assert (delete o1 (delete o2 (Ψ2 ∪ ΨD)) = delete o2 Ψ2 ∪ delete o1 ΨD) as E2m.
      { rewrite !delete_union. rewrite (delete_id (delete o2 Ψ2) o1), (delete_id ΨD o2); [done| |].
        - apply not_elem_of_dom. rewrite <-dm. tauto.
        - apply not_elem_of_dom. rewrite dom_delete_L, <-dom_mproj. clear -Co1. cc_set_solver. }
      assert (<[o2 := (S2, y‾)]> Σ1 ∪ delete o2 Σ2 = Σ1 ∪ Σ2) as EI.
      { apply map_eq. intros k. rewrite !lookup_union. destruct (decide (o2 = k)) as [<-|Hnk].
        - assert (Σ1 !! o2 = None) as N1 by (apply not_elem_of_dom; tauto).
          rewrite lookup_insert_eq, lookup_delete_eq, N1, L2'. done.
        - rewrite lookup_insert_ne, lookup_delete_ne by done. done. }
      pose proof (conn_link_iface _ _ _ _ _ _ o1 o2 S2 (y‾) Hcs D1 L2') as Hcn0.
      assert (conn (<[o2 := (S1', y‾)]> Σ1) (delete (edual o1) ΣC) q1.1 (delete o2 Σ2) (delete o1 ΣD) q2.1) as Hcn.
      { apply conn_sym in Hcn0. rewrite <-(insert_insert_eq Σ1 o2 (S1', y‾) (S2, y‾)).
        apply conn_retype1; [done|]. rewrite dom_insert_L. cc_set_solver. }
      pose proof (cut_dual_chans _ _ (match Hcn with Conn _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ => c end)) as HKc.
      assert (mconn cm (<[o2 := c]> Ψ1) (delete (edual o1) ΨC) q1.1 (delete o2 Ψ2) (delete o1 ΨD) q2.1) as Hcm.
      { split; [by rewrite !mproj_delete, mproj_insert|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hct & W1' & WC & W2 & WD).
        split_and!.
        - intros o en en' E1 E2. apply lookup_delete_Some in E1 as [N1 E1]. apply lookup_delete_Some in E2 as [_ E2].
          by apply (Hct o).
        - apply mwf_insert; [done|]. by apply (WC (edual o1)).
        - by apply mwf_delete.
        - by apply mwf_delete.
        - by apply mwf_delete. }
      set (X := <[o2 := c]> Ψ1 ∪ delete o2 Ψ2).
      destruct (pick_iface cm (q1.1 ∪ q2.1 ∪ K) (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) (Ψ1 ∪ Ψ2) X)
        as (Ψ' & Hct & Hcr).
      { unfold X. rewrite !mproj_union, mproj_delete, mproj_insert. simpl. rewrite <-EI.
        apply senv_eqv_union; [|apply senv_eqv_refl]. apply senv_eqv_insert; [apply senv_eqv_refl|].
        eapply sdual_trans_l; [exact Hd1'|exact H12']. }
      { intros N Ecm. destruct (Hlk N Ecm) as (Q1 & Q2 & Q3).
        assert (mixfit N ((S2, y‾), fm2) c) as Hfit.
        { apply (mixfit_link N ((S1, y), fm1)); [done|done|done| |by apply (wf_D N o1 _ Ecm)
            |by apply (wf_C N (edual o1) _ Ecm)|done].
          apply mpair_sym. apply (cut_pair N (edual o1)); [done|done|by rewrite edual_edual]. }
        assert (X = <[o2 := c]> (Ψ1 ∪ Ψ2)) as EX.
        { unfold X. apply insert_move_r; [rewrite <-dm; tauto|by eapply elem_of_dom_2]. }
        split; [split|].
        - intros o (i' & c' & E & _ & Hdo). assert (o = o2) as -> by (injection E; intros; congruence).
          exists ((S2, y‾), fm2), c. split_and!; [|done|done].
          apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done].
        - intros Hno. exfalso. apply (Hno o2). exists i, o1. split_and!; [done|done|].
          rewrite dom_union_L. apply elem_of_union_r. by eapply elem_of_dom_2.
        - intros i' c' o E _. assert (o = o2) as -> by (injection E; intros; congruence). left.
          rewrite dom_union_L. apply elem_of_union_r. by eapply elem_of_dom_2. }
      exists Ψ'. split; [exact Hct|].
      assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap h <$> (<[i := e']> (M1 ∪ M2))) =
        pconn (pmap h q1) (pmap h p2') (chans_of (mproj (delete (edual o1) ΨC)))) as ->.
      { unfold erase, pconn. cbn [fst snd]. rewrite Es, mproj_delete. f_equal. unfold pmap. simpl. rewrite G1e, G2e, <-HKc, HK1, HKD.
        clear -Hn1 Hn1'. cc_set_solver. }
      destruct A' as [A0 A1]. split.
      + intros Hz. apply (Pm_crel κ cm n W1 X Ψ' T _ HT Hcr).
        pose proof (G2 p2' _ h (<[o2 := c]> Ψ1) (delete (edual o1) ΨC) (delete o2 Ψ2) (delete o1 ΨD) h ∅ (A0 Hz) Hfo2 (mfz_nil cm h _ Hwp2)) as HG.
        rewrite !msdrop_empty, !pfuse_empty, Hk2m, Khm in HG.
        apply HG; [exact E2m|rewrite mproj_union; by apply pren_fuse_ok|apply mfz_nil, (proj1 Hw)|by rewrite insert_union_l|].
        rewrite Hc2'. unfold pmap, p2', erase. simpl. by rewrite G1e.
      + intros Hz j Hj. apply (Pm_crel κ cm j W1 X Ψ' T _ HT Hcr).
        apply (L j (oadd_lt _ _ _ Hz Hj) (<[o2 := c]> Ψ1) (delete (edual o1) ΨC) (delete o2 Ψ2) (delete o1 ΨD)).
        * eapply Pm_down; [|exact P1]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
        * rewrite <-E2m, <-Hk2m, <-(msdrop_empty (mren h (delete o1 (delete o2 (Ψ2 ∪ ΨD))))), <-pfuse_empty.
          apply Pm_fuse; [done|done|by apply mfz_nil|by apply A1].
        * rewrite Hc2'. unfold pmap, p2', erase. simpl. by rewrite G1e.
    - (* o2 is a cut end of p2 *)
      pose proof (cls_C _ _ _ _ _ _ Hcs o2 D2) as Co2.
      assert (ΨD !! o2 = Some ((S2, y‾), fm2)) as L2dm by (apply (mlk_r Ψ2); [done|tauto]).
      destruct (proj2 (cut_dual_sym _ _ HfC Hcut) _ _ _ L2') as (S2' & L2d & Hd2'). rewrite pt_dual_dual in L2d.
      destruct (mproj_get _ _ _ _ L2d) as [fmc2 L2cm].
      assert (o2 ≠ edual o1) as No' by (intros ->; tauto).
      assert (kren h (Σ1 ∪ ΣC) = <[o2 := (S1', y‾)]> (delete (edual o1) (Σ1 ∪ ΣC))) as Kh.
      { unfold h. apply kren_csub_eq.
        - by apply (lookup_1C_C Σ1 ΣC Σ2 ΣD q1.1 q2.1).
        - rewrite dom_union_L. clear -Co1. cc_set_solver.
        - rewrite dom_union_L. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      set (c1 := ((S1', y‾), fmc)). set (c2 := ((S2', y), fmc2)).
      assert (mren h (Ψ1 ∪ ΨC) = <[o2 := c1]> (delete (edual o1) (Ψ1 ∪ ΨC))) as Khm.
      { unfold h. apply mren_csub_eq.
        - apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done].
        - rewrite dom_union_L, <-!dom_mproj. clear -Co1. cc_set_solver.
        - rewrite dom_union_L, <-!dom_mproj. clear -Co2. cc_set_solver.
        - by apply not_eq_sym. }
      assert (fuse_ok h {[ech o2]} (Σ1 ∪ ΣC) q1) as Hok1.
      { apply fuse_ok_csub_cut; [by apply not_eq_sym| | |].
        - intros [H|H]; rewrite ?dom_union_L in H; simpl in H; clear -H Co1 Hn1'; cc_set_solver.
        - intros [H|H]; rewrite ?dom_union_L in H; simpl in H; clear -H Co2; cc_set_solver.
        - fold h. rewrite Kh. intros o Ho. apply elem_of_singleton in Ho. apply ech_eq in Ho as [Eo|Eo].
          + subst o. exists S1', (y‾), S2'. rewrite lookup_insert_eq, lookup_insert_ne by first [apply ne_edual|apply edual_ne].
            rewrite lookup_delete_ne by (intros E; apply No; by apply edual_inj).
            split_and!; [done| |].
            * rewrite pt_dual_dual. by apply (lookup_1C_C Σ1 ΣC Σ2 ΣD q1.1 q2.1).
            * by apply (sdual_dual_dual S1 S1' S2 S2').
          + assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done). exists S2', y, S1'. rewrite edual_edual, lookup_insert_eq, lookup_insert_ne by first [apply ne_edual|apply edual_ne].
            rewrite lookup_delete_ne by (intros E; apply No; by apply edual_inj).
            split_and!; [by apply (lookup_1C_C Σ1 ΣC Σ2 ΣD q1.1 q2.1)|done|].
            apply sdual_sym. by apply (sdual_dual_dual S1 S1' S2 S2'). }
      assert (sdrop {[ech o2]} (kren h (Σ1 ∪ ΣC)) = Σ1 ∪ delete (edual o1) (delete (edual o2) ΣC)) as ES.
      { rewrite Kh. apply map_eq. intros o. destruct (decide (ech o = ech o2)) as [Eo|Eo].
        - assert (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ1 ∪ ΣC))) !! o = None) as ->.
          { apply eq_None_not_Some. intros [v Hv]. apply sdrop_lookup in Hv as [_ Hv]. apply Hv. rewrite Eo. by apply elem_of_singleton. }
          symmetry. apply lookup_union_None.
          apply ech_eq in Eo as [Eo|Eo]; [subst o|assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done)]; split.
          + apply not_elem_of_dom. tauto.
          + rewrite lookup_delete_ne by (intros E; apply No'; by rewrite E). rewrite lookup_delete_ne by apply edual_ne.
            apply not_elem_of_dom. tauto.
          + apply not_elem_of_dom. tauto.
          + rewrite lookup_delete_ne by (intros E; apply edual_inj in E; by apply No). by rewrite lookup_delete_eq.
        - destruct (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ1 ∪ ΣC))) !! o) as [v|] eqn:Ev.
          + apply sdrop_lookup in Ev as [Ev _]. rewrite lookup_insert_ne in Ev by (intros ->; done).
            apply lookup_delete_Some in Ev as [Ne Ev]. symmetry.
            rewrite <-(delete_id Σ1 (edual o1)) by (apply not_elem_of_dom; tauto).
            rewrite <-delete_union, lookup_delete_ne by done.
            rewrite <-(delete_id Σ1 (edual o2)) at 1 by (apply not_elem_of_dom; tauto).
            rewrite <-delete_union, lookup_delete_ne by (intros <-; apply Eo; by rewrite ech_edual). done.
          + symmetry. apply eq_None_not_Some. intros [v Hv].
            assert (sdrop {[ech o2]} (<[o2 := (S1', y‾)]> (delete (edual o1) (Σ1 ∪ ΣC))) !! o = Some v) as Hc'; [|congruence].
            apply sdrop_lookup. split; [|by intros ?%elem_of_singleton]. rewrite lookup_insert_ne by (intros ->; done).
            apply lookup_union_Some_raw in Hv as [Hv|[Nv Hv]].
            * rewrite lookup_delete_ne by (intros <-; apply elem_of_dom_2 in Hv; tauto).
              by apply lookup_union_Some_l.
            * apply lookup_delete_Some in Hv as [N1 Hv]. apply lookup_delete_Some in Hv as [N2 Hv].
              rewrite lookup_delete_ne by done. apply lookup_union_Some_raw. by right. }
      assert (msdrop {[ech o2]} (mren h (Ψ1 ∪ ΨC)) = Ψ1 ∪ delete (edual o1) (delete (edual o2) ΨC)) as ESm.
      { apply (submap_dom_eq _ _ (Ψ1 ∪ ΨC)).
        - apply map_subseteq_spec. intros k v Hk. apply msdrop_lookup in Hk as [Hk Nk]. rewrite Khm in Hk.
          apply lookup_insert_Some in Hk as [[<- _]|[_ Hk]]; [exfalso; apply Nk; set_solver|].
          by apply lookup_delete_Some in Hk as [_ Hk].
        - apply map_subseteq_spec. intros k v Hk. apply lookup_union_Some_raw in Hk as [Hk|[_ Hk]]; [by apply lookup_union_Some_l|].
          apply lookup_delete_Some in Hk as [_ Hk]. apply lookup_delete_Some in Hk as [_ Hk].
          apply lookup_union_Some_r; [by apply mdisj|done].
        - rewrite <-!dom_mproj. f_equal. rewrite mproj_fused; [|by rewrite mproj_union; eapply fuse_ok_kinj].
          rewrite mproj_union, ES, mproj_union, !mproj_delete. done. }
      assert (mfz cm h {[ech o2]} (Ψ1 ∪ ΨC)) as Hmfz.
      { apply cnt_intro. intros N Ecm. split; [|exact (cnt_elim _ _ _ Ecm (proj1 Hw))].
        destruct (Hlk N Ecm) as (Q1 & Q2 & Q3).
        assert (mpair N c1 c2) as Hp.
        { apply (mpair_link N ((S1, y), fm1) ((S2, y‾), fm2)); [done|done|done| | |by apply (wf_D N o1 _ Ecm)|by apply (wf_D N o2 _ Ecm)].
          - apply mpair_sym. apply (cut_pair N (edual o1)); [done|done|by rewrite edual_edual].
          - apply mpair_sym. apply (cut_pair N (edual o2)); [done|done|by rewrite edual_edual]. }
        assert ((Ψ1 ∪ ΨC) !! edual o2 = Some c2) as L2u.
        { apply lookup_union_Some_raw. right. split; [apply not_elem_of_dom; rewrite <-dm; tauto|done]. }
        rewrite Khm. intros o en en' Ho E1 E2. apply elem_of_singleton in Ho. symmetry in Ho. apply ech_eq in Ho as [Eo|Eo]; subst o.
        - rewrite lookup_insert_eq in E1. injection E1 as <-.
          rewrite lookup_insert_ne in E2 by first [apply ne_edual|apply edual_ne]. rewrite lookup_delete_ne in E2 by (intros E; apply edual_inj in E; by apply No).
          rewrite L2u in E2. by injection E2 as <-.
        - rewrite edual_edual, lookup_insert_eq in E2. injection E2 as <-.
          rewrite lookup_insert_ne in E1 by first [apply ne_edual|apply edual_ne]. rewrite lookup_delete_ne in E1 by (intros E; apply edual_inj in E; by apply No).
          rewrite L2u in E1. injection E1 as <-. by apply mpair_sym. }
      assert (delete o1 (delete o2 (Ψ2 ∪ ΨD)) = Ψ2 ∪ delete o1 (delete o2 ΨD)) as E2m.
      { rewrite !delete_union. rewrite (delete_id Ψ2 o2), (delete_id Ψ2 o1);
          [done|apply not_elem_of_dom; rewrite <-dm; tauto|apply not_elem_of_dom; rewrite <-dm; tauto]. }
      destruct (conn_del _ _ _ _ _ _ o2 Hcs D2) as [Hca HKa].
      destruct (conn_del _ _ _ _ _ _ o1 Hca) as [Hcb HKb]; [rewrite dom_delete_L; clear -D1 No; cc_set_solver|].
      assert (conn Σ2 (delete o1 (delete o2 ΣD)) q2.1 Σ1 (delete (edual o1) (delete (edual o2) ΣC)) (q1.1 ∪ {[ech o2]})) as Hcn0.
      { assert (ech o2 ∉ q2.1) as N2 by (destruct Co2 as (_ & _ & _ & ? & _); done).
        assert (ech o2 ∈ K) as Ek by (rewrite <-HKD; by apply elem_of_chans_of).
        apply (conn_C2 _ _ _ _ _ q1.1); [done| |]; rewrite ?HKb, ?HKa.
        - apply disjoint_union_l. split.
          + rewrite HKD. clear -HCC HC1. cc_set_solver.
          + apply disjoint_singleton_l. clear -N2. cc_set_solver.
        - apply disjoint_union_l. split.
          + clear -HC1. cc_set_solver.
          + apply disjoint_singleton_l. clear -Ek H1C H2C. cc_set_solver. }
      pose proof (conn_sym _ _ _ _ _ _ Hcn0) as Hcn.
      pose proof (cut_dual_chans _ _ (match Hcn with Conn _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ => c end)) as HKc.
      assert (mconn cm Ψ1 (delete (edual o1) (delete (edual o2) ΨC)) (q1.1 ∪ {[ech o2]}) Ψ2 (delete o1 (delete o2 ΨD)) q2.1) as Hcm.
      { split; [by rewrite !mproj_delete|].
        apply cnt_intro. intros N Ecm. destruct (cnt_elim _ _ _ Ecm (proj2 Hm)) as (Hct & W1' & WC & W2 & WD).
        split_and!.
        - intros o en en' E1 E2. apply lookup_delete_Some in E1 as [_ E1]. apply lookup_delete_Some in E1 as [_ E1].
          apply lookup_delete_Some in E2 as [_ E2]. apply lookup_delete_Some in E2 as [_ E2]. by apply (Hct o).
        - done.
        - by apply mwf_delete, mwf_delete.
        - done.
        - by apply mwf_delete, mwf_delete. }
      exists (Ψ1 ∪ Ψ2). split.
      { apply ctau_keep.
        - intros o (i' & c' & E & _ & Hdo). assert (o = o2) as -> by (injection E; intros; congruence).
          rewrite dom_union_L, <-!dom_mproj in Hdo. clear -Hdo Co2. set_solver.
        - intros i' c' o E _. assert (o = o2) as -> by (injection E; intros; congruence). right.
          apply elem_of_union_r. rewrite <-HKD. by apply elem_of_chans_of. }
      assert (erase ((q1.1 ∪ q2.1 ∪ K) ∖ {[ech o1]}, emap h <$> (<[i := e']> (M1 ∪ M2))) =
        pconn (pfuse h {[ech o2]} q1) (pmap h p2') (chans_of (mproj (delete (edual o1) (delete (edual o2) ΨC))))) as ->.
      { unfold erase, pconn. cbn [fst snd]. rewrite Es, !mproj_delete. f_equal. unfold pmap, pfuse. simpl. rewrite G1e, G2e, <-HKc, HKb, HKa, HKD.
        apply elem_of_chans_of in D1, D2. rewrite HKD in D1, D2. clear -Hn1 Hn1' D1 D2 Hne. apply set_eq. intros c.
        destruct (decide (c = ech o2)) as [->|?]; cc_set_solver. }
      pose proof (HP1 h {[ech o2]} ltac:(by rewrite mproj_union) Hmfz) as P1. rewrite ESm in P1.
      destruct A' as [A0 A1]. split.
      + intros Hz. pose proof (G2 p2' _ h Ψ1 (delete (edual o1) (delete (edual o2) ΨC)) Ψ2 (delete o1 (delete o2 ΨD)) h {[ech o2]} (A0 Hz) Hfo2 (mfz_nil cm h _ Hwp2)) as HG.
        rewrite msdrop_empty, pfuse_empty, Hk2m in HG. apply HG; [exact E2m|by rewrite mproj_union|exact Hmfz|exact ESm|].
        rewrite Hc2'. unfold pfuse, p2', erase. simpl. by rewrite G1e.
      + intros Hz j Hj. apply (L j (oadd_lt _ _ _ Hz Hj) Ψ1 (delete (edual o1) (delete (edual o2) ΨC)) Ψ2 (delete o1 (delete o2 ΨD))).
        * eapply Pm_down; [|exact P1]. exact (olt_ole _ _ (oadd_lt _ _ _ Hz Hj)).
        * rewrite <-E2m, <-Hk2m, <-(msdrop_empty (mren h (delete o1 (delete o2 (Ψ2 ∪ ΨD))))), <-pfuse_empty.
          apply Pm_fuse; [done|done|by apply mfz_nil|by apply A1].
        * rewrite Hc2'. unfold pfuse, p2', erase. simpl. by rewrite G1e.
  Qed.
End links.
