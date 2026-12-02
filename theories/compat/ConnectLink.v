(** * P-Connect, links of the composite that one side does not take alone (on held ends)

    A link by a thread of q1 removes the channel of o1, which q1 does not
    restrict (else the link is local, compat/ConnectSteps.v).

    - "own": q1 restricts the kept end o2. The composite could as well
      remove the channel of o2, a local link of q1; the two results differ
      by the renaming csub o1 o2 ([link_swap]).
    - "ext": q1 restricts neither end. Both are in its interface, so q1
      offers the link (Q-Link); o1 is a cut end, and the composite renames
      the other side's o1‾ to o2: if o2 is an interface end of q1 the other
      side is renamed, if o2 is a cut end the other side is fused on the
      channel of o2 ([hpaired_link] pairs the two entries). *)

From GV Require Export compat.ConnectTau.
From GV Require Import compat.Blind.

(** ** Renamings and channels *)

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

Lemma swap_chans o1 o2 (C : gset chan) : ech o1 ≠ ech o2 → ech o1 ∈ C → ech o2 ∈ C →
  set_map (gch (csub o1 o2)) (C ∖ {[ech o2]}) = C ∖ {[ech o1]}.
Proof.
  intros Hne H1 H2. rewrite set_map_gch_csub, decide_True by set_solver. apply set_eq. intros c.
  destruct (decide (c = ech o2)) as [->|Nc]; set_solver.
Qed.

Lemma disj_diff (A B : gset chan) c : A ## B → A ∖ {[c]} ## B.
Proof. set_solver. Qed.

Lemma hfz_nil cm h (Ξ : held) : hfz cm h ∅ Ξ.
Proof. destruct cm; simpl; [|done]. intros ? ? ? ? HD. set_solver. Qed.

Lemma mrel_emap_hrel h (Σ : senv) C (M : gmap nat expr) : mrel (hrel h Σ C) M (emap h <$> M).
Proof.
  intros k. rewrite lookup_fmap. destruct (M !! k) as [e|]; simpl; [|done].
  apply crel_emap. intros o _ _. done.
Qed.

(** A renaming of a configuration at a cost. *)
Lemma ren_cost κ cm n c W' Ξ T (q q' : config) h :
  mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' Ξ T q → fside ∅ (mproj (hifc q.1 Ξ)) T (erase q) →
  qfuse h ∅ (mproj (hifc q.1 Ξ)) q q' → mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' (gren h Ξ) T q'.
Proof.
  intros [A0 A1] Hs Hf. split.
  - intros Hc. eapply Pm_gfuse; [by apply A0|done|done|apply hfz_nil].
  - intros Hc j Hj. eapply Pm_gfuse; [by apply A1|done|done|apply hfz_nil].
Qed.

(** P reads the protocols of restricted ends only through their
    liveness ([Pm_reproto]). *)
Lemma mcost_reproto κ cm n c W (Ξa Ξb : held) T (q : config) : hreq q.1 Ξa Ξb →
  mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ξa T q → mat_cost_P n c (Pm κ cm) (Pm κ cm n) W Ξb T q.
Proof.
  intros Hq [A0 A1]. split.
  - intros H0. exact (Pm_reproto κ cm n _ _ _ _ _ Hq (A0 H0)).
  - intros H0 j Hj. exact (Pm_reproto κ cm j _ _ _ _ _ Hq (A1 H0 j Hj)).
Qed.

(** ** The "own" link: the same link removing the other channel, renamed *)

Lemma link_swap κ cm n W1 T (q : config) Ξ (Σ : senv) i e' o1 o2 :
  ech o1 ≠ ech o2 → ech o1 ∈ q.1 → ech o2 ∈ q.1 →
  (∀ N, cm = Some N → hok N T q Ξ) →
  mproj (hifc q.1 Ξ) = Σ → q.1 ## chans_of Σ → tfree T → pfree Σ →
  istep q (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o2 o1)) (q.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> q.2)) →
  (∃ W' Ξ'', W1 ⊑ W' ∧
     htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o2 o1)) q
       (q.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> q.2)) Ξ Ξ'' ∧
     mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ξ'' T (q.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> q.2))) →
  ∃ W' Ξ', W1 ⊑ W' ∧
    htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) q
      (q.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> q.2)) Ξ Ξ' ∧
    mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ξ' T (q.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> q.2)).
Proof.
  intros Hne Ho1 Ho2 Hok EΣ HqΣ HT HfΣ Hst (W' & Ξ'' & HW' & Hτ & A).
  set (q2 := (q.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> q.2)) : config) in *.
  set (h := csub o1 o2).
  set (Σ'' := mproj (hifc q2.1 Ξ'')).
  assert (q2.1 ## chans_of (mproj (hifc q.1 Ξ))) as Hg by (rewrite EΣ; simpl; by apply disj_diff).
  pose proof (swap_chans o1 o2 q.1 Hne Ho1 Ho2) as ESw.
  assert (dom Σ'' = dom Σ) as ED.
  { destruct (cm_cases cm) as [Hcm|[N Hcm]]; rewrite Hcm in Hτ; simpl in Hτ.
    - unfold Σ''. simpl. by rewrite Hτ, EΣ.
    - rewrite <-EΣ. apply senv_eqv_dom. apply (tau_iface N T q Ξ _ q2 Ξ'' (Hok N Hcm) Hst eq_refl Hτ Hg). }
  assert (chans_of Σ'' = chans_of Σ) as EC by (unfold chans_of; by rewrite ED).
  assert (∀ o, ech o = ech o2 → ¬ pheld Σ'' (erase q2) o) as Np.
  { intros o Eo [Hp|Hp].
    - rewrite ED in Hp. apply elem_of_chans_of in Hp. rewrite Eo in Hp. exact (HqΣ _ Ho2 Hp).
    - simpl in Hp. rewrite Eo in Hp. clear -Hp. set_solver. }
  assert (fuse_ok h ∅ Σ'' (erase q2)) as Hfo.
  { apply pren_fuse_ok, pren_ok_csub_r; [done|apply Np; done|apply Np; by rewrite ech_edual]. }
  assert (fside ∅ Σ'' T (erase q2)) as Hfs.
  { split_and!; [rewrite EC; simpl; by apply disj_diff|done|]. eapply pfree_sub; [rewrite ED; done|done]. }
  assert (qfuse h ∅ Σ'' q2 (q.1 ∖ {[ech o1]}, emap h <$> (<[i := e']> q.2))) as Hqf.
  { split_and!; [done| |].
    - unfold q2, h. simpl. by rewrite ESw, (right_id_L ∅ (∪)).
    - replace (emap h <$> (<[i := e']> q.2)) with (emap h <$> q2.2); [apply mrel_emap_hrel|].
      apply map_eq. intros k. simpl. rewrite !lookup_fmap. destruct (<[i := e']> q.2 !! k); simpl; [|done].
      f_equal. rewrite emap_emap. apply emap_ext. intros o. simpl. unfold h. by apply csub_csub. }
  pose proof (ren_cost κ cm n _ W' Ξ'' T q2 _ h A Hfs Hqf) as RC.
  destruct (cm_cases cm) as [Hcm|[N Hcm]].
  - exists W', (gren h Ξ''). split_and!; [done| |exact RC]. rewrite Hcm in Hτ |- *; simpl in Hτ |- *.
    rewrite (mproj_hifc_fused h ∅ q2 Ξ'' _ Hfo); [|unfold q2, h; simpl; by rewrite ESw, (right_id_L ∅ (∪))]. rewrite sdrop_empty.
    fold Σ''. rewrite kren_id; [unfold Σ''; simpl; by rewrite Hτ|].
    intros o Ho. apply csub_ne. intros Eo. rewrite ED in Ho. apply elem_of_chans_of in Ho. rewrite Eo in Ho. exact (HqΣ _ Ho1 Ho).
  - (* the swapped link gives o2‾ the protocol S'; the link o1 o2 keeps o1‾'s, the two differ on a restricted end only *)
    rewrite Hcm in Hτ. simpl in Hτ. destruct Hτ as (Hl & S' & [Hr1 _] & EΞ'').
    destruct (hlinkok_tau_dom _ _ _ _ _ Hl) as [D2 D1]. pose proof (hlinkok_tau_ne _ _ _ _ _ Hl) as N21.
    destruct (hk_restr (Hok N Hcm) o1 Ho1) as [_ Hd1']. apply elem_of_dom in Hd1' as [he1 E1'].
    set (X := hsty1 (edual o2) S' Ξ).
    assert (gren h Ξ'' = kmapr (csub o1 o2) (delete o1 (delete o2 X))) as EG.
    { rewrite EΞ''. assert (gren id X = X) as Eid by (apply gren_id; by intros).
      etransitivity; [apply (link_gren id h o2 o1 o1 o2 X)|by rewrite Eid].
      + intros a b va vb _ _ E. exact E.
      + unfold X. by rewrite dom_hsty1.
      + unfold X. by rewrite dom_hsty1.
      + done.
      + simpl. clear. set_solver.
      + intros o _ _ _. simpl. unfold h. by apply csub_csub. }
    assert (hreq (q.1 ∖ {[ech o1]}) (gren h Ξ'') (kmapr (csub o1 o2) (delete o1 (delete o2 Ξ)))) as Hq.
    { rewrite EG. unfold X. apply hreq_link_hsty1; [by apply not_eq_sym|intros _; set_solver|exact Hr1]. }
    exists W', (kmapr (csub o1 o2) (delete o1 (delete o2 Ξ))). split_and!; [done| |exact (mcost_reproto κ cm n _ W' _ _ T (q.1 ∖ {[ech o1]}, emap h <$> <[i:=e']> q.2) Hq RC)].
    rewrite Hcm. simpl. split; [by apply hlinkok_tau_sym|]. exists he1.2.1.1. split.
    + split; [intros he E; rewrite E1' in E; by injection E as <-|intros Hn; exfalso; by apply Hn].
    + by rewrite (hsty1_id _ _ _ E1').
Qed.

(** ** The "ext" link: environments *)

(** At mode None the composite reads its interface up to ≈. *)
Lemma mcost_conv κ n c W (Ξa Ξb : held) T (q : config) :
  senv_eqv (mproj (hifc q.1 Ξa)) (mproj (hifc q.1 Ξb)) →
  mat_cost_P n c (Pm κ None) (Pm κ None n) W Ξa T q → mat_cost_P n c (Pm κ None) (Pm κ None n) W Ξb T q.
Proof.
  intros He [A0 A1]. split.
  - intros H0. eapply Pm_none_conv; [exact He|by apply A0].
  - intros H0 j Hj. eapply Pm_none_conv; [exact He|by apply A1].
Qed.

Lemma mproj_hifc_insert_free C (Ξ : held) o he : ech o ∉ C →
  mproj (hifc C (<[o := he]> Ξ)) = <[o := he.2.1]> (mproj (hifc C Ξ)).
Proof.
  intros Ho. apply map_eq. intros k. rewrite lookup_mproj_hifc, lookup_hfst.
  destruct (decide (k = o)) as [->|Nk].
  - rewrite decide_False by done. by rewrite !lookup_insert_eq.
  - rewrite !lookup_insert_ne by done. rewrite lookup_mproj_hifc, lookup_hfst. done.
Qed.

(** Every held end is restricted or in the interface. *)
Lemma held_restr_or_ifc C (Ξ : held) o : o ∈ dom Ξ → ech o ∈ C ∨ o ∈ dom (mproj (hifc C Ξ)).
Proof.
  intros Ho. destruct (decide (ech o ∈ C)) as [|Nc]; [by left|right].
  rewrite dom_mproj. apply dom_hifc. by split.
Qed.

Lemma ne_edual_l o : o ≠ edual o.
Proof. intros E. by apply (edual_ne o). Qed.

Section ext_env.
  Context (ΣA ΣCA ΣB ΣDB : senv) (CA CB : gset chan) (Hc : conn ΣA ΣCA CA ΣB ΣDB CB).
  Context (o1 o2 : cend) (S1 S1' : sty) (x : point).
  Context (L1 : ΣCA !! o1 = Some (S1, x)) (L1d : ΣDB !! edual o1 = Some (S1', x‾)) (Ne : ech o1 ≠ ech o2).

  Local Lemma D1 : o1 ∈ dom ΣCA.
  Proof. by eapply elem_of_dom_2. Qed.

  (** Case A: o2 is an interface end of side A. *)
  Section caseA.
    Context (S2 : sty) (L2 : ΣA !! o2 = Some (S2, x‾)).
    Local Lemma D2 : o2 ∈ dom ΣA.
    Proof. by eapply elem_of_dom_2. Qed.

    Lemma extA_kren : kren (csub o1 o2) (ΣB ∪ ΣDB) = <[o2 := (S1', x‾)]> ΣB ∪ delete (edual o1) ΣDB.
    Proof using Hc L1 L1d Ne L2.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
      pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      rewrite (kren_csub_eq o1 o2 _ (S1', x‾)).
      - rewrite delete_union, (delete_id ΣB (edual o1)) by (by apply not_elem_of_dom). by rewrite insert_union_l.
      - by apply (lookup_2D_D ΣA ΣCA ΣB ΣDB CA CB Hc).
      - rewrite dom_union_L. clear -A2 A3. set_solver.
      - rewrite dom_union_L. clear -B2 B3. set_solver.
      - by apply not_eq_sym.
    Qed.

    Lemma extA_side : delete o1 (delete o2 (ΣA ∪ ΣCA)) = delete o2 ΣA ∪ delete o1 ΣCA.
    Proof using Hc L1 L1d Ne L2.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & _).
      pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1 & _).
      rewrite !delete_union, (delete_id (delete o2 ΣA) o1), (delete_id ΣCA o2); [done| |].
      - by apply not_elem_of_dom.
      - apply not_elem_of_dom. rewrite dom_delete_L. clear -A1. set_solver.
    Qed.

    Lemma extA_conn : conn (delete o2 ΣA) (delete o1 ΣCA) CA (<[o2 := (S1', x‾)]> ΣB) (delete (edual o1) ΣDB) CB.
    Proof using Hc L1 L1d Ne L2.
      pose proof (conn_link_iface _ _ _ _ _ _ o1 o2 S2 (x‾) Hc D1 L2) as Hcn0.
      apply conn_sym. rewrite <-(insert_insert_eq ΣB o2 (S1', x‾) (S2, x‾)).
      apply conn_retype1; [by apply conn_sym|]. rewrite dom_insert_L. clear. set_solver.
    Qed.

    Lemma extA_ifc : <[o2 := (S2, x‾)]> (delete o2 ΣA ∪ <[o2 := (S1', x‾)]> ΣB) = ΣA ∪ ΣB.
    Proof using Hc L1 L1d Ne L2.
      apply map_eq. intros k. destruct (decide (k = o2)) as [->|Nk].
      - rewrite lookup_insert_eq. symmetry. by apply lookup_union_Some_l.
      - rewrite lookup_insert_ne, !lookup_union, lookup_delete_ne, lookup_insert_ne by done. done.
    Qed.

    Lemma extA_eqv : sdual S1 S2 → senv_eqv (delete o2 ΣA ∪ <[o2 := (S1', x‾)]> ΣB) (ΣA ∪ ΣB).
    Proof using Hc L1 L1d Ne L2.
      intros Hs. rewrite <-extA_ifc.
      assert ((delete o2 ΣA ∪ <[o2 := (S1', x‾)]> ΣB) !! o2 = Some (S1', x‾)) as Lo.
      { rewrite lookup_union_r; [by rewrite lookup_insert_eq|by rewrite lookup_delete_eq]. }
      rewrite <-(insert_id (delete o2 ΣA ∪ <[o2 := (S1', x‾)]> ΣB) o2 (S1', x‾)) at 1 by exact Lo.
      apply senv_eqv_insert; [apply senv_eqv_refl|]. eapply sdual_trans_l; [|exact Hs].
      destruct Hc as [_ _ [_ Hct] _ _ _ _ _ _ _ _ _]. destruct (Hct _ _ _ L1) as (S' & HS' & Hsd).
      rewrite L1d in HS'. injection HS' as <-. done.
    Qed.

    Lemma extA_fuse (p : proc) : p.1 = CB → fuse_ok (csub o1 o2) ∅ (ΣB ∪ ΣDB) p.
    Proof using Hc L1 L1d Ne L2.
      intros Ep. pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      apply pren_fuse_ok, pren_ok_csub_r; [by apply not_eq_sym| |]; intros [H|H]; rewrite ?dom_union_L, ?Ep in H.
      - clear -H B2 B3. set_solver.
      - by apply B5.
      - clear -H B8 B9. set_solver.
      - rewrite ech_edual in H. by apply B5.
    Qed.
  End caseA.

  (** Case B: o2 is a cut end of side A. *)
  Section caseB.
    Context (S2 S2' : sty) (L2 : ΣCA !! o2 = Some (S2, x‾)) (L2d : ΣDB !! edual o2 = Some (S2', x)).
    Local Lemma D2' : o2 ∈ dom ΣCA.
    Proof. by eapply elem_of_dom_2. Qed.
    Local Lemma No : o2 ≠ edual o1.
    Proof. intros ->. apply Ne. by rewrite ech_edual. Qed.

    Lemma extB_kren : kren (csub o1 o2) (ΣB ∪ ΣDB) = <[o2 := (S1', x‾)]> (delete (edual o1) (ΣB ∪ ΣDB)).
    Proof using Hc L1 L1d Ne L2 L2d.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & A2 & A3 & _).
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2') as (B1 & B2 & B3 & _).
      apply kren_csub_eq.
      - by apply (lookup_2D_D ΣA ΣCA ΣB ΣDB CA CB Hc).
      - rewrite dom_union_L. clear -A2 A3. set_solver.
      - rewrite dom_union_L. clear -B2 B3. set_solver.
      - by apply not_eq_sym.
    Qed.

    Lemma extB_fuse (p : proc) : p.1 = CB → sdual S1 S2 → sdual S1 S1' → sdual S2 S2' →
      fuse_ok (csub o1 o2) {[ech o2]} (ΣB ∪ ΣDB) p.
    Proof using Hc L1 L1d Ne L2 L2d.
      intros Ep Hs Hs1 Hs2.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2') as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      pose proof No as No'.
      apply fuse_ok_csub_cut; [by apply not_eq_sym| | |].
      - intros [H|H]; rewrite ?dom_union_L, ?Ep in H; [clear -H A2 A3; set_solver|by apply A5].
      - intros [H|H]; rewrite ?dom_union_L, ?Ep in H; [clear -H B2 B3; set_solver|by apply B5].
      - rewrite extB_kren. intros o Ho. apply elem_of_singleton in Ho. apply ech_eq in Ho as [Eo|Eo].
        + subst o. exists S1', (x‾), S2'. rewrite lookup_insert_eq, lookup_insert_ne by apply ne_edual_l.
          rewrite lookup_delete_ne by (intros E; apply edual_inj in E; apply Ne; by rewrite E).
          split_and!; [done| |].
          * rewrite pt_dual_dual. by apply (lookup_2D_D ΣA ΣCA ΣB ΣDB CA CB Hc).
          * by apply (sdual_dual_dual S1 S1' S2 S2').
        + assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done).
          exists S2', x, S1'. rewrite edual_edual, lookup_insert_eq, lookup_insert_ne by apply ne_edual_l.
          rewrite lookup_delete_ne by (intros E; apply edual_inj in E; apply Ne; by rewrite E).
          split_and!; [by apply (lookup_2D_D ΣA ΣCA ΣB ΣDB CA CB Hc)|done|].
          apply sdual_sym. by apply (sdual_dual_dual S1 S1' S2 S2').
    Qed.

    Lemma extB_ifc : sdrop {[ech o2]} (kren (csub o1 o2) (ΣB ∪ ΣDB)) = ΣB ∪ delete (edual o1) (delete (edual o2) ΣDB).
    Proof using Hc L1 L1d Ne L2 L2d.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2') as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      pose proof No as No'.
      rewrite extB_kren. apply map_eq. intros o. destruct (decide (ech o = ech o2)) as [Eo|Eo].
      - assert (sdrop {[ech o2]} (<[o2 := (S1', x‾)]> (delete (edual o1) (ΣB ∪ ΣDB))) !! o = None) as ->.
        { apply eq_None_not_Some. intros [v Hv]. apply sdrop_lookup in Hv as [_ Hv]. apply Hv. rewrite Eo. by apply elem_of_singleton. }
        symmetry. apply lookup_union_None.
        apply ech_eq in Eo as [Eo|Eo]; [subst o|assert (o = edual o2) as -> by (rewrite Eo, edual_edual; done)]; split.
        + by apply not_elem_of_dom.
        + rewrite lookup_delete_ne by (intros E; apply No'; by rewrite E). rewrite lookup_delete_ne by (apply not_eq_sym, ne_edual_l).
          by apply not_elem_of_dom.
        + by apply not_elem_of_dom.
        + rewrite lookup_delete_ne by (intros E; apply edual_inj in E; apply Ne; by rewrite E). by rewrite lookup_delete_eq.
      - destruct (sdrop {[ech o2]} (<[o2 := (S1', x‾)]> (delete (edual o1) (ΣB ∪ ΣDB))) !! o) as [v|] eqn:Ev.
        + apply sdrop_lookup in Ev as [Ev _]. rewrite lookup_insert_ne in Ev by (intros ->; done).
          apply lookup_delete_Some in Ev as [Nv Ev]. symmetry.
          rewrite <-(delete_id ΣB (edual o1)) by (by apply not_elem_of_dom).
          rewrite <-delete_union, lookup_delete_ne by done.
          rewrite <-(delete_id ΣB (edual o2)) at 1 by (by apply not_elem_of_dom).
          rewrite <-delete_union, lookup_delete_ne by (intros <-; apply Eo; by rewrite ech_edual). done.
        + symmetry. apply eq_None_not_Some. intros [v Hv].
          assert (sdrop {[ech o2]} (<[o2 := (S1', x‾)]> (delete (edual o1) (ΣB ∪ ΣDB))) !! o = Some v) as Hc'; [|congruence].
          apply sdrop_lookup. split; [|by intros ?%elem_of_singleton]. rewrite lookup_insert_ne by (intros ->; done).
          apply lookup_union_Some_raw in Hv as [Hv|[Nv Hv]].
          * rewrite lookup_delete_ne by (intros <-; apply elem_of_dom_2 in Hv; by apply A8).
            by apply lookup_union_Some_l.
          * apply lookup_delete_Some in Hv as [N1 Hv]. apply lookup_delete_Some in Hv as [N2 Hv].
            rewrite lookup_delete_ne by done. apply lookup_union_Some_raw. by right.
    Qed.

    Lemma extB_side : delete o1 (delete o2 (ΣA ∪ ΣCA)) = ΣA ∪ delete o1 (delete o2 ΣCA).
    Proof using Hc L1 L1d Ne L2 L2d.
      pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & _).
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2') as (B1 & _).
      rewrite !delete_union, (delete_id ΣA o2), (delete_id ΣA o1); [done| |]; by apply not_elem_of_dom.
    Qed.

    Lemma extB_conn : conn ΣA (delete o1 (delete o2 ΣCA)) CA ΣB (delete (edual o1) (delete (edual o2) ΣDB)) (CB ∪ {[ech o2]}) ∧
      chans_of (delete o1 (delete o2 ΣCA)) = (chans_of ΣCA ∖ {[ech o2]}) ∖ {[ech o1]}.
    Proof using Hc L1 L1d Ne L2 L2d.
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2') as (B1 & B2 & B3 & B4 & B5 & _).
      pose proof D1 as D1'. pose proof No as No'.
      destruct (conn_del _ _ _ _ _ _ o2 Hc D2') as [Hca HKa].
      destruct (conn_del _ _ _ _ _ _ o1 Hca) as [Hcb HKb].
      { rewrite dom_delete_L. apply elem_of_difference. split; [done|]. intros ->%elem_of_singleton. done. }
      split; [|by rewrite HKb, HKa].
      pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
      assert (ech o2 ∈ chans_of ΣCA) as Ek by (apply elem_of_chans_of, D2').
      apply (conn_C2 _ _ _ _ _ CB); [exact Hcb| |]; rewrite ?HKb, ?HKa.
      - apply disjoint_union_l. split; [clear -HCC HC2; set_solver|]. apply disjoint_singleton_l. clear -B4 Ek HC1. set_solver.
      - apply disjoint_union_l. split; [clear -HC2; set_solver|]. apply disjoint_singleton_l. clear -Ek H1C H2C. set_solver.
    Qed.
  End caseB.
End ext_env.

(** ** The "ext" link: held ends *)

(** ** A link of a cut end, seen by the composite

    A side offers a link of a cut end o1 with o2. In the composite o1 is
    restricted, so the link is a τ step that renames o1‾, held by the
    other side, to o2. It chooses for the renamed end the protocol the
    other side holds o1‾ at, above the protocol of o2 when o2 is an
    interface end, because o2 ⊑ o1‾ by the link's duality and the pair of
    the cut. *)

Lemma mpair_link_c N e1 e1' e2 e2' :
  mpair N e1 e1' → mpair N e2 e2' → ssub e1.1.1 (dual e2.1.1) →
  lgt N e1.2.1 e2.2.2 → lgt N e2.2.1 e1.2.2 → fle e1.2.1 e1.2.2 → fle e2.2.1 e2.2.2 →
  mpair N e1' e2'.
Proof.
  intros [T1 P1] [T2 P2] Hl L1 L2 W1 W2. split.
  - exact (tsum_link N e1.2.1 e1.2.2 e1'.2.2 e2.2.1 e2.2.2 e2'.2.2 T1 T2 L1 L2 W1 W2).
  - apply ssub_dual in P1. rewrite dual_involutive in P1. eapply ssub_trans; [exact P1|].
    eapply ssub_trans; [exact Hl|exact P2].
Qed.

Lemma hpaired_link_ok N i (X : held) o1 o2 : hlinkok N i o1 o2 X → (∀ o he, X !! o = Some he → fle he.2.2.1 he.2.2.2) →
  hpaired N (ech o1) X → hpaired N (ech o2) X → hpaired N (ech o2) (kmapr (csub o1 o2) (delete o1 (delete o2 X))).
Proof.
  intros Hl Hcap P1 P2. pose proof (hlinkok_ne _ _ _ _ _ Hl) as Ne.
  apply (hpaired_link N X o1 o2 Ne (ech o2) (λ _ Nn, False_rect _ (Nn eq_refl))). intros _ Nc he1 he2 F1 F2.
  destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & L1 & L2 & Hs & G1 & G2).
  apply (mpair_link_c N ((S1, x), (a1, m1)) he1.2 ((S2, x‾), (a2, m2)) he2.2).
  - exact (P1 o1 _ _ eq_refl L1 F1).
  - exact (P2 o2 _ _ eq_refl L2 F2).
  - exact Hs.
  - exact G1.
  - exact G2.
  - exact (Hcap o1 _ L1).
  - exact (Hcap o2 _ L2).
Qed.

Lemma link_ext_hnext N C i os o1 o2 (Ξ : held) he1 : hlinkok N i o1 o2 Ξ → Ξ !! edual o1 = Some he1 →
  (ech o2 ∉ C → ∀ he, Ξ !! o1 = Some he → mpair N he.2 he1.2) →
  hnext N C (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) Ξ (kmapr (csub o1 o2) (delete o1 (delete o2 Ξ))).
Proof.
  intros Hl E Hp. cbn [hnext]. split; [by apply hlinkok_tau_of|]. exists he1.2.1.1.
  split; [split|by rewrite (hsty1_id _ _ _ E)].
  - intros he E'. rewrite E in E'. by injection E' as <-.
  - intros Hn he E2. destruct Hl as (S1 & S2 & x & a1 & m1 & a2 & m2 & L1 & L2 & Hs & _). rewrite L2 in E2. injection E2 as <-.
    destruct (Hp Hn _ L1) as [_ P]. simpl in P |- *. eapply ssub_trans; [|exact P].
    apply ssub_dual in Hs. rewrite dual_involutive in Hs. exact Hs.
Qed.

Lemma hcut_ext N K K' (Ξa Ξb : held) o1 o2 : hcut N K Ξa Ξb → K' ⊆ K → ech o1 ∉ K' → ech o2 ∉ K' →
  o1 ∉ dom Ξb → o2 ∉ dom Ξb → o1 ≠ o2 → hcut N K' (delete o1 (delete o2 Ξa)) (kmapr (csub o1 o2) Ξb).
Proof.
  intros H HK N1 N2 B1 B2 Ne o he he' Ho E1 E2.
  apply lookup_delete_Some in E1 as [Na E1]. apply lookup_delete_Some in E1 as [Nb E1].
  rewrite (lookup_kmapr_csub o1 o2 Ξb) in E2 by done.
  destruct (decide (edual o = o2)) as [Eo|Eo]; [exfalso; apply N2; by rewrite <-Eo, ech_edual|].
  destruct (decide (edual o = edual o1)) as [Eo'|Eo']; [done|].
  apply (H o he he'); [by apply HK|done|done].
Qed.

Lemma hcut_ext_r N K K' (Ξa Ξb : held) o1 o2 : hcut N K Ξa Ξb → K' ⊆ K → ech o1 ∉ K' → ech o2 ∉ K' →
  o1 ∉ dom Ξa → o2 ∉ dom Ξa → o1 ≠ o2 → hcut N K' (kmapr (csub o1 o2) Ξa) (delete o1 (delete o2 Ξb)).
Proof. intros H HK N1 N2 B1 B2 Ne. apply hcut_sym. apply (hcut_ext N K); [by apply hcut_sym|done..]. Qed.

Lemma ext_held (Ξa Ξb : held) o1 o2 : o1 ∈ dom Ξa → o2 ∈ dom Ξa → dom Ξa ## dom Ξb → edual o1 ∉ dom Ξa →
  o1 ≠ o2 → edual o1 ≠ o2 →
  kmapr (csub o1 o2) (delete o1 (delete o2 (Ξa ∪ Ξb))) = delete o1 (delete o2 Ξa) ∪ kmapr (csub o1 o2) Ξb.
Proof.
  intros H1 H2 Hd N1 Ne Ne'.
  assert (o1 ∉ dom Ξb ∧ o2 ∉ dom Ξb) as [B1 B2] by (split; intros A; [apply (Hd o1)|apply (Hd o2)]; done).
  assert (o1 ∉ dom (delete o1 (delete o2 (Ξa ∪ Ξb)))) as X1 by (rewrite !dom_delete_L; clear; set_solver).
  assert (o2 ∉ dom (delete o1 (delete o2 (Ξa ∪ Ξb)))) as X2 by (rewrite !dom_delete_L; clear; set_solver).
  apply map_eq. intros k. rewrite lookup_union.
  rewrite (lookup_kmapr_csub o1 o2 (delete o1 (delete o2 (Ξa ∪ Ξb)))) by done.
  rewrite (lookup_kmapr_csub o1 o2 Ξb) by done.
  destruct (decide (k = o2)) as [->|Nk2].
  - rewrite (lookup_delete_ne _ o1 (edual o1)) by apply ne_edual_l.
    rewrite (lookup_delete_ne _ o2 (edual o1)) by (by apply not_eq_sym).
    rewrite (lookup_delete_ne _ o1 o2) by done. rewrite lookup_delete_eq.
    rewrite lookup_union, (not_elem_of_dom_1 _ _ N1). by destruct (Ξb !! edual o1).
  - destruct (decide (k = edual o1)) as [->|Nk1].
    + rewrite (lookup_delete_ne _ o1 (edual o1)) by apply ne_edual_l.
      rewrite (lookup_delete_ne _ o2 (edual o1)) by (by apply not_eq_sym). by rewrite (not_elem_of_dom_1 _ _ N1).
    + destruct (decide (k = o1)) as [->|Nk].
      * rewrite !lookup_delete_eq. by rewrite (not_elem_of_dom_1 _ _ B1).
      * rewrite !lookup_delete_ne by (by apply not_eq_sym). by rewrite lookup_union.
Qed.

Lemma ext_held_r (Ξa Ξb : held) o1 o2 : o1 ∈ dom Ξb → o2 ∈ dom Ξb → dom Ξa ## dom Ξb → edual o1 ∉ dom Ξb →
  o1 ≠ o2 → edual o1 ≠ o2 →
  kmapr (csub o1 o2) (delete o1 (delete o2 (Ξa ∪ Ξb))) = kmapr (csub o1 o2) Ξa ∪ delete o1 (delete o2 Ξb).
Proof.
  intros H1 H2 Hd N1 Ne Ne'.
  assert (o1 ∉ dom Ξa ∧ o2 ∉ dom Ξa) as [B1 B2] by (split; intros A; [apply (Hd o1)|apply (Hd o2)]; done).
  assert (o1 ∉ dom (delete o1 (delete o2 (Ξa ∪ Ξb)))) as X1 by (rewrite !dom_delete_L; clear; set_solver).
  assert (o2 ∉ dom (delete o1 (delete o2 (Ξa ∪ Ξb)))) as X2 by (rewrite !dom_delete_L; clear; set_solver).
  apply map_eq. intros k. rewrite lookup_union.
  rewrite (lookup_kmapr_csub o1 o2 (delete o1 (delete o2 (Ξa ∪ Ξb)))) by done.
  rewrite (lookup_kmapr_csub o1 o2 Ξa) by done.
  destruct (decide (k = o2)) as [->|Nk2].
  - rewrite (lookup_delete_ne _ o1 o2) by done. rewrite lookup_delete_eq.
    rewrite (lookup_delete_ne _ o1 (edual o1)) by apply ne_edual_l.
    rewrite (lookup_delete_ne _ o2 (edual o1)) by (by apply not_eq_sym).
    rewrite lookup_union, (not_elem_of_dom_1 _ _ N1). by destruct (Ξa !! edual o1).
  - destruct (decide (k = edual o1)) as [->|Nk1].
    + rewrite (lookup_delete_ne _ o1 (edual o1)) by apply ne_edual_l.
      rewrite (lookup_delete_ne _ o2 (edual o1)) by (by apply not_eq_sym). by rewrite (not_elem_of_dom_1 _ _ N1).
    + destruct (decide (k = o1)) as [->|Nk].
      * rewrite !lookup_delete_eq. by rewrite (not_elem_of_dom_1 _ _ B1).
      * rewrite !lookup_delete_ne by (by apply not_eq_sym). by rewrite lookup_union.
Qed.

Lemma ext_disj (Ξa Ξb : held) o1 o2 : dom Ξa ## dom Ξb → o1 ∉ dom Ξb → o2 ∉ dom Ξb → o1 ≠ o2 →
  delete o1 (delete o2 Ξa) ##ₘ kmapr (csub o1 o2) Ξb.
Proof.
  intros Hd B1 B2 Ne. apply map_disjoint_spec. intros k v1 v2 F1 F2.
  rewrite (lookup_kmapr_csub o1 o2 Ξb) in F2 by done.
  apply lookup_delete_Some in F1 as [N1 F1]. apply lookup_delete_Some in F1 as [N2 F1].
  destruct (decide (k = o2)) as [->|Nk]; [done|]. destruct (decide (k = edual o1)); [done|].
  apply (Hd k); by eapply elem_of_dom_2.
Qed.

Lemma ext_disj_r (Ξa Ξb : held) o1 o2 : dom Ξa ## dom Ξb → o1 ∉ dom Ξa → o2 ∉ dom Ξa → o1 ≠ o2 →
  kmapr (csub o1 o2) Ξa ##ₘ delete o1 (delete o2 Ξb).
Proof. intros Hd B1 B2 Ne. apply map_disjoint_sym, ext_disj; [|done|done|done]. intros k A B. by apply (Hd k). Qed.

(** ** The section of the composite *)

Section links.
  Context (κ : ctable) (cm : option fuel) (n : Ix) (W1 : world) (T : ty) (X1 X2 : mprel).
  Context (Ξ1 Ξ2 : held) (Σ1 ΣC Σ2 ΣD : senv) (q1 q2 : config).
  Context (CC : cctx κ cm n W1 T X1 X2 Ξ1 Ξ2 Σ1 ΣC Σ2 ΣD q1 q2).
  Local Abbreviation K := (chans_of ΣC).
  Local Abbreviation qc := (qconn q1 q2 (chans_of ΣC)).

  Local Lemma Hm : hconn cm Ξ1 q1 Ξ2 q2 Σ1 ΣC Σ2 ΣD.
  Proof. exact (cc_Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma Hc : conn Σ1 ΣC q1.1 Σ2 ΣD q2.1.
  Proof. exact (cc_Hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). Qed.
  Local Lemma E1 : mproj (hifc q1.1 Ξ1) = Σ1 ∪ ΣC.
  Proof. exact (hc_E1 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma E2 : mproj (hifc q2.1 Ξ2) = Σ2 ∪ ΣD.
  Proof. exact (hc_E2 _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma HMd : q1.2 ##ₘ q2.2.
  Proof. exact (hc_M _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma KD : chans_of ΣD = K.
  Proof. exact (hc_KD _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma Hdis : dom Ξ1 ## dom Ξ2.
  Proof. exact (hc_disj _ _ _ _ _ _ _ _ _ Hm). Qed.
  Local Lemma ch1 o : o ∈ dom Ξ1 → ech o ∈ q1.1 ∨ ech o ∈ chans_of Σ1 ∨ ech o ∈ K.
  Proof. exact (hc_ch1 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma ch2 o : o ∈ dom Ξ2 → ech o ∈ q2.1 ∨ ech o ∈ chans_of Σ2 ∨ ech o ∈ K.
  Proof. exact (hc_ch2 _ _ _ _ _ _ _ _ _ Hm o). Qed.
  Local Lemma hok1 N : cm = Some N → hok N T q1 Ξ1.
  Proof. intros Hcm. pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hok2 N : cm = Some N → hok N TUnit q2 Ξ2.
  Proof. intros Hcm. pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & H & _). by rewrite Hcm in H. Qed.
  Local Lemma hcut0 N : cm = Some N → hcut N K Ξ1 Ξ2.
  Proof. intros Hcm. pose proof (hc_cut _ _ _ _ _ _ _ _ _ Hm) as H. by rewrite Hcm in H. Qed.
  Local Lemma fs1 D : fside D (mproj (hifc q1.1 Ξ1)) T (erase q1).
  Proof. rewrite E1. exact (conn_fside1 _ _ _ _ _ _ (erase q1) D T (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) eq_refl Hc). Qed.
  Local Lemma fs2 D : fside D (mproj (hifc q2.1 Ξ2)) TUnit (erase q2).
  Proof. rewrite E2. exact (conn_fside2 _ _ _ _ _ _ (erase q2) D TUnit tfree_unit eq_refl Hc). Qed.
  Local Lemma one1 o : ech o ∈ K → o ∈ dom Ξ1 → edual o ∈ dom Ξ2.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2].
    destruct (hc_dom1 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H1C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub2 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. apply Hcd. by rewrite edual_edual.
  Qed.
  Local Lemma one2 o : ech o ∈ K → o ∈ dom Ξ2 → edual o ∈ dom Ξ1.
  Proof.
    intros Ho Hd. pose proof Hc as [Hd1 Hd2 [Hcd _] Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    destruct (hc_dom2 _ _ _ _ _ _ _ _ _ Hm o Hd) as [A|A]; [exfalso; set_solver|].
    rewrite dom_union_L, elem_of_union in A. destruct A as [A|A].
    - exfalso. apply (H2C (ech o)); [by apply elem_of_chans_of|done].
    - apply (hc_sub1 _ _ _ _ _ _ _ _ _ Hm). rewrite dom_union_L. apply elem_of_union_r. by apply Hcd.
  Qed.
  Local Lemma cap12 N : cm = Some N → ∀ o he, (Ξ1 ∪ Ξ2) !! o = Some he → fle he.2.2.1 he.2.2.2.
  Proof.
    intros Hcm o he E. apply lookup_union_Some_raw in E as [E|[_ E]].
    - apply (hk_cap (hok1 N Hcm) o he.2). unfold hview. by rewrite lookup_fmap, E.
    - apply (hk_cap (hok2 N Hcm) o he.2). unfold hview. by rewrite lookup_fmap, E.
  Qed.
  Local Lemma hokc N : cm = Some N → hok N T qc (Ξ1 ∪ Ξ2).
  Proof. exact (hok_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC N). Qed.
  Local Lemma Ec : mproj (hifc qc.1 (Ξ1 ∪ Ξ2)) = Σ1 ∪ Σ2.
  Proof. exact (hc_iface _ _ _ _ _ _ _ _ _ Hm). Qed.

  (** Composition of a successor of q1 with a fusion of q2. *)
  Lemma comp1 W' c Ξa qa h q1' Ξ1' h2 D2 q2' Ξ2' Σ1' ΣC' Σ2' ΣD' : W1 ⊑ W' →
    mat_cost_P n c (Pm κ cm) X1 W' Ξa T qa → fz cm Ξa T qa h ∅ q1' Ξ1' →
    fz cm Ξ2 TUnit q2 h2 D2 q2' Ξ2' → hconn cm Ξ1' q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' (Ξ1' ∪ Ξ2') T (qconn q1' q2' (chans_of ΣC')).
  Proof.
    intros HW' [A0 A1] Hz1 Hz2 Hc'.
    assert (Pm κ cm n W' Ξ2' TUnit q2') as P2.
    { eapply Pm_mono; [exact HW'|exact (cc_HP2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC h2 D2 q2' Ξ2' Hz2)]. }
    split.
    - intros H0. exact (cc_G1W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC W' Ξa qa h q1' Ξ1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' HW' (A0 H0) Hz1 P2 Hc').
    - intros H0 j Hj. pose proof (oadd_lt _ _ _ H0 Hj) as Hjn.
      apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W' Hjn Ξ1' Ξ2' q1' q2' Σ1' ΣC' Σ2' ΣD');
        [|eapply Pm_down; [exact (olt_ole _ _ Hjn)|exact P2]|exact Hc'].
      destruct Hz1 as (Hs & Hf & Hz & Hcr). exact (Pm_gfuse_lvl κ cm j W' Ξa T qa q1' h ∅ Ξ1' (A1 H0 j Hj) Hs Hf Hz Hcr).
  Qed.

  (** Composition of a successor of q2 with a fusion of q1. *)
  Lemma comp2 W' c Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD' : W1 ⊑ W' →
    mat_cost_P n c (Pm κ cm) X2 W' Ξb TUnit qb → fz cm Ξb TUnit qb h ∅ q2' Ξ2' →
    fz cm Ξ1 T q1 h1 D1 q1' (gren h1 Ξ1) → hconn cm (gren h1 Ξ1) q1' Ξ2' q2' Σ1' ΣC' Σ2' ΣD' →
    mat_cost_P n c (Pm κ cm) (Pm κ cm n) W' (gren h1 Ξ1 ∪ Ξ2') T (qconn q1' q2' (chans_of ΣC')).
  Proof.
    intros HW' [A0 A1] Hz2 Hz1 Hc'. split.
    - intros H0. exact (cc_G2W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC W' Ξb qb h q2' Ξ2' h1 D1 q1' Σ1' ΣC' Σ2' ΣD' HW' (A0 H0) Hz2 Hz1 Hc').
    - intros H0 j Hj. pose proof (oadd_lt _ _ _ H0 Hj) as Hjn.
      apply (cc_LW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC j W' Hjn (gren h1 Ξ1) Ξ2' q1' q2' Σ1' ΣC' Σ2' ΣD'); [| |exact Hc'].
      + eapply Pm_mono; [exact HW'|]. eapply Pm_down; [exact (olt_ole _ _ Hjn)|].
        exact (cc_HP1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC h1 D1 q1' (gren h1 Ξ1) Hz1).
      + destruct Hz2 as (Hs & Hf & Hz & Hcr). exact (Pm_gfuse_lvl κ cm j W' Ξb TUnit qb q2' h ∅ Ξ2' (A1 H0 j Hj) Hs Hf Hz Hcr).
  Qed.

  Local Lemma qc_union : qc.2 = q1.2 ∪ q2.2.
  Proof. done. Qed.

  (** A link of q1 whose kept end q1 restricts. *)
  Lemma tau_link_own1 i e e' o1 o2 :
    q1.2 !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ qc.1 → ech o1 ∉ q1.1 → ech o2 ∈ q1.1 →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) qc
        (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ξ' T (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)).
  Proof.
    intros Hi He Ho1 Hn1 Ho2.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    assert (ech o1 ≠ ech o2) as Hne by (intros E; apply Hn1; by rewrite E).
    assert (qc.1 ## chans_of (Σ1 ∪ Σ2)) as HqΣ by (simpl; rewrite chans_of_union; clear -HC1 HC2 H1C H2C; set_solver).
    assert (istep qc (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o2 o1)) (qc.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> qc.2))) as Hst.
    { assert (({[o1]} ∪ {[o2]}) = (({[o2]} ∪ {[o1]}) : gset cend)) as -> by (clear; set_solver).
      unfold qconn. simpl. eapply p_act_link; [by apply lookup_union_Some_l|by rewrite (union_comm_L {[o2]})|clear -Ho2; set_solver]. }
    apply (link_swap κ cm n W1 T qc (Ξ1 ∪ Ξ2) (Σ1 ∪ Σ2) i e' o1 o2 Hne Ho1 ltac:(simpl; clear -Ho2; set_solver) hokc Ec HqΣ
      (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) (pfree_union _ _ Hf1 Hf2 H12) Hst).
    - eapply (tau_l1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC); [exact Hst|done| |simpl; apply disj_diff; exact HqΣ].
      split; [simpl; apply elem_of_subseteq_singleton; by eapply elem_of_dom_2|done].
  Qed.

  (** A link of q2 whose kept end q2 restricts. *)
  Lemma tau_link_own2 i e e' o1 o2 :
    q2.2 !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ qc.1 → ech o1 ∉ q2.1 → ech o2 ∈ q2.1 →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) qc
        (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W' Ξ' T (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)).
  Proof.
    intros Hi He Ho1 Hn1 Ho2.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    assert (ech o1 ≠ ech o2) as Hne by (intros E; apply Hn1; by rewrite E).
    assert (qc.1 ## chans_of (Σ1 ∪ Σ2)) as HqΣ by (simpl; rewrite chans_of_union; clear -HC1 HC2 H1C H2C; set_solver).
    assert (istep qc (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o2 o1)) (qc.1 ∖ {[ech o2]}, emap (csub o2 o1) <$> (<[i := e']> qc.2))) as Hst.
    { assert (({[o1]} ∪ {[o2]}) = (({[o2]} ∪ {[o1]}) : gset cend)) as -> by (clear; set_solver).
      unfold qconn. simpl. eapply p_act_link; [by apply lookup_union_Some_r; [exact HMd|]|by rewrite (union_comm_L {[o2]})|clear -Ho2; set_solver]. }
    apply (link_swap κ cm n W1 T qc (Ξ1 ∪ Ξ2) (Σ1 ∪ Σ2) i e' o1 o2 Hne Ho1 ltac:(simpl; clear -Ho2; set_solver) hokc Ec HqΣ
      (cc_HT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) (pfree_union _ _ Hf1 Hf2 H12) Hst).
    - eapply (tau_l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC); [exact Hst|done| |simpl; apply disj_diff; exact HqΣ].
      split; [simpl; apply elem_of_subseteq_singleton; by eapply elem_of_dom_2|done].
  Qed.

  (** The two entries of a cut channel make a pair. *)
  Local Lemma paired_cut N c : cm = Some N → c ∈ K → hpaired N c (Ξ1 ∪ Ξ2).
  Proof.
    intros Hcm Hc0 o he he' Eo F1 F2. assert (ech o ∈ K) as Ho by (by rewrite Eo).
    apply lookup_union_Some_raw in F1 as [F1|[N1' F1]].
    - assert (edual o ∈ dom Ξ2) as A by (apply one1; [done|by eapply elem_of_dom_2]).
      rewrite lookup_union_r_held in F2 by (intros B; apply (Hdis _ B A)).
      exact (hcut0 N Hcm o he he' Ho F1 F2).
    - assert (edual o ∈ dom Ξ1) as A by (apply one2; [done|by eapply elem_of_dom_2]).
      apply lookup_union_Some_raw in F2 as [F2|[N2' F2]]; [|by apply not_elem_of_dom in N2'].
      apply mpair_sym. apply (hcut0 N Hcm (edual o) he' he); [by rewrite ech_edual|done|by rewrite edual_edual].
  Qed.

  (** The composite's update at a link of a cut end o1 offered by a side. *)
  Local Lemma ext_hnext1 N i os o1 o2 : cm = Some N → hlinkok N i o1 o2 (Ξ1 ∪ Ξ2) → ech o1 ∈ K → o1 ∈ dom Ξ1 →
    edual o1 ∉ dom Ξ1 →
    hnext N qc.1 (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) (Ξ1 ∪ Ξ2) (kmapr (csub o1 o2) (delete o1 (delete o2 (Ξ1 ∪ Ξ2)))).
  Proof.
    intros Hcm Hl K1 D1 N1. assert (edual o1 ∈ dom Ξ2) as [he1 E1']%elem_of_dom by (by apply one1).
    apply (link_ext_hnext N qc.1 i os o1 o2 (Ξ1 ∪ Ξ2) he1 Hl); [by rewrite lookup_union_r_held|].
    intros _ he E. apply lookup_union_Some_raw in E as [E|[_ E]].
    - exact (hcut0 N Hcm o1 he he1 K1 E E1').
    - exfalso. apply (Hdis o1); [done|by eapply elem_of_dom_2].
  Qed.

  Local Lemma ext_hnext2 N i os o1 o2 : cm = Some N → hlinkok N i o1 o2 (Ξ1 ∪ Ξ2) → ech o1 ∈ K → o1 ∈ dom Ξ2 →
    edual o1 ∉ dom Ξ2 →
    hnext N qc.1 (EvSolo i (LSess (SLink os)) (PickLink o1 o2)) (Ξ1 ∪ Ξ2) (kmapr (csub o1 o2) (delete o1 (delete o2 (Ξ1 ∪ Ξ2)))).
  Proof.
    intros Hcm Hl K1 D1 N1. assert (edual o1 ∈ dom Ξ1) as [he1 E1']%elem_of_dom by (by apply one2).
    apply (link_ext_hnext N qc.1 i os o1 o2 (Ξ1 ∪ Ξ2) he1 Hl); [by apply lookup_union_Some_l|].
    intros _ he E. apply lookup_union_Some_raw in E as [E|[_ E]].
    - exfalso. apply (Hdis o1); [by eapply elem_of_dom_2|done].
    - apply mpair_sym. apply (hcut0 N Hcm (edual o1) he1 he); [by rewrite ech_edual|done|by rewrite edual_edual].
  Qed.

  (** A link of q1 on two ends it does not restrict: q1 offers it. *)
  Lemma tau_link_ext1 i e e' o1 o2 :
    q1.2 !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ qc.1 → ech o1 ∉ q1.1 → ech o2 ∉ q1.1 →
    ∃ Ξ', htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) qc
        (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)).
  Proof.
    intros Hi He Ho1 Hn1 Hn2.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    assert (istep q1 (EvOffer i (SLink ({[o1]} ∪ {[o2]}))) (q1.1 ∖ ∅, <[i := e']> q1.2)) as Hst1.
    { rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hi|exact He|]. simpl.
      rewrite set_map_union_L, !set_map_singleton_L. clear -Hn1 Hn2. set_solver. }
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & Hl1)).
    destruct (Hl1 i _ _ Hst1) as (a & b & Sa & Sb & y & fma & fmb & Ξ1' & Eab & Nab & La & Lb & Hab & Hif & Hnx & A).
    cbn [fst] in Hif. rewrite difference_empty_L in Hif, A.
    assert (∃ S1 S2 x fm1 fm2, hifc q1.1 Ξ1 !! o1 = Some ((S1, x), fm1) ∧ hifc q1.1 Ξ1 !! o2 = Some ((S2, x‾), fm2) ∧
       sdual S1 S2 ∧ o1 ≠ o2 ∧ mproj (hifc q1.1 Ξ1') = delete o1 (delete o2 (Σ1 ∪ ΣC)) ∧
       (∀ N, cm = Some N → hlinkok N i o1 o2 Ξ1 ∧ Ξ1' = delete o1 (delete o2 Ξ1)))
      as (S1 & S2 & x & fm1 & fm2 & L1h & L2h & Hs12 & No & Hif1 & Hnx1).
    { assert (∀ N, cm = Some N → hlinkok N i o1 o2 Ξ1 ∧ Ξ1' = delete o1 (delete o2 Ξ1)) as Hn.
      { intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hnx) as (c1 & c2 & Ec & Nc & Hl & ->).
        destruct (upair_cases' _ _ _ _ Ec) as [[<- <-]|[<- <-]]; [done|].
        split; [by apply hlinkok_sym|by rewrite delete_delete]. }
      rewrite E1 in Hif. destruct (upair_cases' _ _ _ _ Eab) as [[<- <-]|[<- <-]].
      - exists Sa, Sb, y, fma, fmb. split_and!; done.
      - exists Sb, Sa, (y‾), fmb, fma. rewrite pt_dual_dual. split_and!; [done|done|by apply sdual_sym|by apply not_eq_sym| |done].
        rewrite Hif. apply delete_delete. }
    clear Hl1 Hnx Hif Eab Nab La Lb Hab.
    assert (∀ o sx fm, hifc q1.1 Ξ1 !! o = Some (sx, fm) → (Σ1 ∪ ΣC) !! o = Some sx) as lk.
    { intros o sx fm H. rewrite <-E1. unfold mproj. by rewrite lookup_fmap, H. }
    pose proof (lk _ _ _ L1h) as L1. pose proof (lk _ _ _ L2h) as L2.
    assert (o1 ∈ dom ΣC) as D1.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[_ D]]; [|done]. exfalso.
      apply elem_of_chans_of in D. simpl in Ho1. clear -D Ho1 Hn1 H12 H1C HC1 HC2. set_solver. }
    pose proof (cls_C _ _ _ _ _ _ Hc o1 D1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    assert (ΣC !! o1 = Some (S1, x)) as L1c.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[? _]]; [by exfalso|done]. }
    destruct (proj2 Hcut _ _ _ L1c) as (S1' & L1d & Hs1).
    assert (ech o1 ≠ ech o2) as Hne.
    { intros E. apply ech_eq in E as [E|E]; [by subst|].
      apply (pfree_1C _ _ _ _ _ _ Hc o1); [by eapply elem_of_dom_2|rewrite <-E; by eapply elem_of_dom_2]. }
    assert (edual o1 ≠ o2) as Ne'.
    { intros E. apply Hne. by rewrite <-E, ech_edual. }
    set (h := csub o1 o2).
    set (p1' := (q1.1, <[i := e']> q1.2) : config) in A.
    set (q1r := (q1.1, emap h <$> (<[i := e']> q1.2)) : config).
    assert (i ∈ dom q1.2) as Hid by (by eapply elem_of_dom_2).
    assert (∀ o, pheld (mproj (hifc p1'.1 Ξ1')) (erase p1') o → h o = o) as Hfix1.
    { intros o [Ho|Ho]; apply csub_ne; intros Eo; apply ech_eq in Eo as [<-|Eo].
      - simpl in Ho. rewrite Hif1, !dom_delete_L in Ho. clear -Ho. set_solver.
      - assert (o = edual o1) as -> by (rewrite Eo, edual_edual; done).
        simpl in Ho. rewrite Hif1, !dom_delete_L, dom_union_L in Ho. clear -Ho A6 A7. set_solver.
      - simpl in Ho. by apply Hn1.
      - simpl in Ho. apply Hn1. by rewrite Eo, ech_edual. }
    assert (∀ o, o ∈ dom Ξ1' → h o = o) as HfixΞ.
    { intros o Ho. apply Hfix1. destruct (held_restr_or_ifc p1'.1 Ξ1' o Ho) as [Hr|Hr]; [by right|by left]. }
    assert (fside ∅ (mproj (hifc p1'.1 Ξ1')) T (erase p1')) as Hfs1.
    { eapply fside_sub; [exact (fs1 ∅)| |done]. simpl. rewrite Hif1, E1, !dom_delete_L. clear. set_solver. }
    pose proof (fz_ren cm Ξ1' T p1' h (csub_dcomm_all o1 o2) Hfix1 HfixΞ Hfs1) as Hz1.
    assert (edual o1 ∉ dom Ξ1) as N1d.
    { intros Hd. destruct (held_restr_or_ifc q1.1 Ξ1 _ Hd) as [Hr|Hr].
      - rewrite ech_edual in Hr. by apply Hn1.
      - rewrite E1, dom_union_L in Hr. clear -Hr A6 A7. set_solver. }
    assert (∀ N, cm = Some N → o1 ∈ dom Ξ1 ∧ o2 ∈ dom Ξ1 ∧ o1 ∉ dom Ξ2 ∧ o2 ∉ dom Ξ2) as DΞ.
    { intros N Hcm. destruct (Hnx1 N Hcm) as [Hl _]. destruct (hlinkok_dom _ _ _ _ _ Hl) as [Do1 Do2].
      split_and!; [done|done|intros B; by apply (Hdis o1)|intros B; by apply (Hdis o2)]. }
    assert (∀ N, cm = Some N → kmapr h (delete o1 (delete o2 (Ξ1 ∪ Ξ2))) = Ξ1' ∪ gren h Ξ2) as EΞ.
    { intros N Hcm. destruct (Hnx1 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (Do1 & Do2 & _).
      apply ext_held; [done|done|exact Hdis|done|done|done]. }
    assert (∀ N, cm = Some N → hlinkok N i o1 o2 (Ξ1 ∪ Ξ2)) as Hlu.
    { intros N Hcm. destruct (Hnx1 N Hcm) as [(T1 & T2 & z & a1 & m1 & a2 & m2 & F1 & F2 & Hl) _].
      exists T1, T2, z, a1, m1, a2, m2. split_and!; [by apply lookup_union_Some_l|by apply lookup_union_Some_l|apply Hl..]. }
    assert (q1.2 ##ₘ q2.2) as HM by exact HMd.
    destruct (lookup_1C _ _ _ _ L2) as [[L2' D2]|[L2' D2]].
    - (* o2 is an interface end of q1: q2 is renamed *)
      pose proof (cls_1 _ _ _ _ _ _ Hc o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      set (q2r := (q2.1, emap h <$> q2.2) : config).
      assert (fuse_ok h ∅ (mproj (hifc q2.1 Ξ2)) (erase q2)) as Hfo2.
      { rewrite E2. exact (extA_fuse Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2' (erase q2) eq_refl). }
      assert (q2r.1 = set_map (gch h) q2.1 ∪ ∅) as Eq2.
      { unfold q2r, h. simpl. rewrite set_map_gch_csub, decide_False by done. clear -A5. set_solver. }
      assert (fz cm Ξ2 TUnit q2 h ∅ q2r (gren h Ξ2)) as Hz2.
      { split_and!; [apply fs2| |apply hfz_nil|apply hcrel_refl]. split_and!; [exact Hfo2|exact Eq2|apply mrel_emap_hrel]. }
      destruct (conn_del _ _ _ _ _ _ o1 Hc D1) as [_ HK1].
      assert (hconn cm Ξ1' q1r (gren h Ξ2) q2r (delete o2 Σ1) (delete o1 ΣC) (<[o2 := (S1', x‾)]> Σ2) (delete (edual o1) ΣD)) as Hc'.
      { split_and!.
        - change (mproj (hifc q1.1 Ξ1') = delete o2 Σ1 ∪ delete o1 ΣC). rewrite Hif1.
          exact (extA_side Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2').
        - rewrite (mproj_hifc_fused h ∅ q2 Ξ2 q2r.1 Hfo2 Eq2), sdrop_empty, E2.
          exact (extA_kren Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2').
        - unfold q1r, q2r. simpl. apply map_disjoint_dom. rewrite !dom_fmap_L, dom_insert_L.
          apply map_disjoint_dom in HM. clear -HM Hid. set_solver.
        - exact (extA_conn Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2').
        - apply cnt_intro. intros N Hcm. destruct (Hnx1 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (_ & _ & Do1 & Do2).
          rewrite HK1. apply (hcut_ext N K); [exact (hcut0 N Hcm)|clear; set_solver|clear; set_solver| |done|done|done].
          apply elem_of_chans_of in D2. clear -D2 H1C. set_solver. }
      pose proof (comp1 W1 (c_link κ) Ξ1' p1' h q1r Ξ1' h ∅ q2r (gren h Ξ2) _ _ _ _ (wext_refl _) A Hz1 Hz2 Hc') as P.
      assert ((qc.1 ∖ {[ech o1]}, emap h <$> (<[i := e']> qc.2)) = qconn q1r q2r (chans_of (delete o1 ΣC))) as Eq'.
      { unfold qconn, q1r, q2r. simpl. rewrite HK1. f_equal.
        - clear -A4 A5. set_solver.
        - by rewrite insert_union_l, map_fmap_union. }
      rewrite Eq'. destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + set (Ξ' := <[o2 := (0, ((S2, x‾), fm2))]> (Ξ1' ∪ gren h Ξ2)).
        assert (ech o2 ∉ (qconn q1r q2r (chans_of (delete o1 ΣC))).1) as No2.
        { unfold qconn, q1r, q2r. simpl. rewrite HK1. apply elem_of_chans_of in D2. clear -D2 H1C B4 B5. set_solver. }
        assert (mproj (hifc (qconn q1r q2r (chans_of (delete o1 ΣC))).1 Ξ') = Σ1 ∪ Σ2) as EΞ'.
        { unfold Ξ'. rewrite (mproj_hifc_insert_free _ _ _ _ No2), (hc_iface _ _ _ _ _ _ _ _ _ Hc'). simpl.
          exact (extA_ifc Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2'). }
        exists Ξ'. split.
        * rewrite Hcm. cbn [htau]. rewrite EΞ'. symmetry. exact Ec.
        * rewrite Hcm in P |- *. eapply mcost_conv; [|exact P]. rewrite EΞ', (hc_iface _ _ _ _ _ _ _ _ _ Hc').
          exact (extA_eqv Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 L2' Hs12).
      + exists (Ξ1' ∪ gren h Ξ2). split; [|exact P]. rewrite Hcm. cbn [htau]. rewrite <-(EΞ N Hcm).
        apply ext_hnext1; [done|exact (Hlu N Hcm)|by apply elem_of_chans_of|exact (proj1 (DΞ N Hcm))|exact N1d].
    - (* o2 is a cut end: q2 is fused on the channel of o2 *)
      pose proof (cls_C _ _ _ _ _ _ Hc o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      destruct (proj2 Hcut _ _ _ L2') as (S2' & L2d & Hs2). rewrite pt_dual_dual in L2d.
      set (q2f := (q2.1 ∪ {[ech o2]}, emap h <$> q2.2) : config).
      assert (fuse_ok h {[ech o2]} (mproj (hifc q2.1 Ξ2)) (erase q2)) as Hfo2.
      { rewrite E2. exact (extB_fuse Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d (erase q2) eq_refl Hs12 Hs1 Hs2). }
      assert (q2f.1 = set_map (gch h) q2.1 ∪ {[ech o2]}) as Eq2.
      { unfold q2f, h. simpl. rewrite set_map_gch_csub, decide_False by done. clear -A5. set_solver. }
      assert (hfz cm h {[ech o2]} Ξ2) as Hhz.
      { apply cnt_intro. intros N Hcm. destruct (Hnx1 N Hcm) as [_ EΞ1']. destruct (DΞ N Hcm) as (Do1 & Do2 & No1 & No2).
        apply hdpairs_of_paired; [by apply kinj_csub|]. intros c Hc0. apply elem_of_singleton in Hc0 as ->.
        assert (ech o1 ∈ K) as K1 by (by apply elem_of_chans_of).
        assert (ech o2 ∈ K) as K2 by (by apply elem_of_chans_of).
        pose proof (hpaired_link_ok N i (Ξ1 ∪ Ξ2) o1 o2 (Hlu N Hcm) (cap12 N Hcm) (paired_cut N _ Hcm K1) (paired_cut N _ Hcm K2)) as PL.
        fold h in PL. rewrite (EΞ N Hcm) in PL. eapply hpaired_sub; [|exact PL]. apply map_union_subseteq_r.
        rewrite EΞ1'. apply ext_disj; [exact Hdis|done|done|done]. }
      assert (fz cm Ξ2 TUnit q2 h {[ech o2]} q2f (gren h Ξ2)) as Hz2.
      { split_and!; [apply fs2| |exact Hhz|apply hcrel_refl]. split_and!; [exact Hfo2|exact Eq2|apply mrel_emap_hrel]. }
      destruct (extB_conn Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d) as [Hcn HK2].
      assert (hconn cm Ξ1' q1r (gren h Ξ2) q2f Σ1 (delete o1 (delete o2 ΣC)) Σ2 (delete (edual o1) (delete (edual o2) ΣD))) as Hc'.
      { split_and!.
        - change (mproj (hifc q1.1 Ξ1') = Σ1 ∪ delete o1 (delete o2 ΣC)). rewrite Hif1.
          exact (extB_side Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d).
        - rewrite (mproj_hifc_fused h {[ech o2]} q2 Ξ2 q2f.1 Hfo2 Eq2), E2.
          exact (extB_ifc Σ1 ΣC Σ2 ΣD q1.1 q2.1 Hc o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d).
        - unfold q1r, q2f. simpl. apply map_disjoint_dom. rewrite !dom_fmap_L, dom_insert_L.
          apply map_disjoint_dom in HM. clear -HM Hid. set_solver.
        - exact Hcn.
        - apply cnt_intro. intros N Hcm. destruct (Hnx1 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (_ & _ & Do1 & Do2).
          rewrite HK2. apply (hcut_ext N K); [exact (hcut0 N Hcm)|clear; set_solver|clear; set_solver|clear; set_solver|done|done|done]. }
      pose proof (comp1 W1 (c_link κ) Ξ1' p1' h q1r Ξ1' h {[ech o2]} q2f (gren h Ξ2) _ _ _ _ (wext_refl _) A Hz1 Hz2 Hc') as P.
      assert (ech o2 ∈ K) as K2 by (by apply elem_of_chans_of).
      assert ((qc.1 ∖ {[ech o1]}, emap h <$> (<[i := e']> qc.2)) = qconn q1r q2f (chans_of (delete o1 (delete o2 ΣC)))) as Eq'.
      { unfold qconn, q1r, q2f. simpl. rewrite HK2. f_equal.
        - apply set_eq. intros c. destruct (decide (c = ech o2)) as [->|Nc]; [clear -A4 A5 K2 Hne; set_solver|clear -A4 A5 K2 Hne Nc; set_solver].
        - by rewrite insert_union_l, map_fmap_union. }
      rewrite Eq'. exists (Ξ1' ∪ gren h Ξ2). split; [|exact P].
      destruct (cm_cases cm) as [Hcm|[N Hcm]]; rewrite Hcm; cbn [htau].
      + rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc'). symmetry. exact Ec.
      + rewrite <-(EΞ N Hcm).
        apply ext_hnext1; [done|exact (Hlu N Hcm)|by apply elem_of_chans_of|exact (proj1 (DΞ N Hcm))|exact N1d].
  Qed.

  (** A link of q2 on two ends it does not restrict: q2 offers it. *)
  Lemma tau_link_ext2 i e e' o1 o2 :
    q2.2 !! i = Some e → tstep e (LSess (SLink ({[o1]} ∪ {[o2]}))) e' → ech o1 ∈ qc.1 → ech o1 ∉ q2.1 → ech o2 ∉ q2.1 →
    ∃ Ξ', htau cm (EvSolo i (LSess (SLink ({[o1]} ∪ {[o2]}))) (PickLink o1 o2)) qc
        (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)) (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (c_link κ) (Pm κ cm) (Pm κ cm n) W1 Ξ' T (qc.1 ∖ {[ech o1]}, emap (csub o1 o2) <$> (<[i := e']> qc.2)).
  Proof.
    intros Hi He Ho1 Hn1 Hn2.
    pose proof Hc as [Hd1 Hd2 Hcut Hf1 Hf2 HfC H12 H1C H2C HCC HC1 HC2]. pose proof KD as HKD.
    pose proof (conn_sym _ _ _ _ _ _ Hc) as Hcs.
    pose proof Hcs as [_ _ Hcut' _ _ HfD _ _ _ _ _ _].
    assert (istep q2 (EvOffer i (SLink ({[o1]} ∪ {[o2]}))) (q2.1 ∖ ∅, <[i := e']> q2.2)) as Hst2.
    { rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hi|exact He|]. simpl.
      rewrite set_map_union_L, !set_map_singleton_L. clear -Hn1 Hn2. set_solver. }
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & Hl2)).
    destruct (Hl2 i _ _ Hst2) as (a & b & Sa & Sb & y & fma & fmb & Ξ2' & Eab & Nab & La & Lb & Hab & Hif & Hnx & A).
    cbn [fst] in Hif. rewrite difference_empty_L in Hif, A.
    assert (∃ S1 S2 x fm1 fm2, hifc q2.1 Ξ2 !! o1 = Some ((S1, x), fm1) ∧ hifc q2.1 Ξ2 !! o2 = Some ((S2, x‾), fm2) ∧
       sdual S1 S2 ∧ o1 ≠ o2 ∧ mproj (hifc q2.1 Ξ2') = delete o1 (delete o2 (Σ2 ∪ ΣD)) ∧
       (∀ N, cm = Some N → hlinkok N i o1 o2 Ξ2 ∧ Ξ2' = delete o1 (delete o2 Ξ2)))
      as (S1 & S2 & x & fm1 & fm2 & L1h & L2h & Hs12 & No & Hif2 & Hnx2).
    { assert (∀ N, cm = Some N → hlinkok N i o1 o2 Ξ2 ∧ Ξ2' = delete o1 (delete o2 Ξ2)) as Hn.
      { intros N Hcm. destruct (cnt_elim _ _ _ Hcm Hnx) as (c1 & c2 & Ec & Nc & Hl & ->).
        destruct (upair_cases' _ _ _ _ Ec) as [[<- <-]|[<- <-]]; [done|].
        split; [by apply hlinkok_sym|by rewrite delete_delete]. }
      rewrite E2 in Hif. destruct (upair_cases' _ _ _ _ Eab) as [[<- <-]|[<- <-]].
      - exists Sa, Sb, y, fma, fmb. split_and!; done.
      - exists Sb, Sa, (y‾), fmb, fma. rewrite pt_dual_dual. split_and!; [done|done|by apply sdual_sym|by apply not_eq_sym| |done].
        rewrite Hif. apply delete_delete. }
    clear Hl2 Hnx Hif Eab Nab La Lb Hab.
    assert (∀ o sx fm, hifc q2.1 Ξ2 !! o = Some (sx, fm) → (Σ2 ∪ ΣD) !! o = Some sx) as lk.
    { intros o sx fm H. rewrite <-E2. unfold mproj. by rewrite lookup_fmap, H. }
    pose proof (lk _ _ _ L1h) as L1. pose proof (lk _ _ _ L2h) as L2.
    assert (o1 ∈ dom ΣD) as D1.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[_ D]]; [|done]. exfalso.
      apply elem_of_chans_of in D. simpl in Ho1. clear -D Ho1 Hn1 H12 H2C HC1 HC2. set_solver. }
    pose proof (cls_C _ _ _ _ _ _ Hcs o1 D1) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    assert (ΣD !! o1 = Some (S1, x)) as L1c.
    { destruct (lookup_1C _ _ _ _ L1) as [[_ D]|[? _]]; [by exfalso|done]. }
    destruct (proj2 Hcut' _ _ _ L1c) as (S1' & L1d & Hs1).
    assert (ech o1 ≠ ech o2) as Hne.
    { intros E. apply ech_eq in E as [E|E]; [by subst|].
      apply (pfree_1C _ _ _ _ _ _ Hcs o1); [by eapply elem_of_dom_2|rewrite <-E; by eapply elem_of_dom_2]. }
    assert (edual o1 ≠ o2) as Ne'.
    { intros E. apply Hne. by rewrite <-E, ech_edual. }
    set (h := csub o1 o2).
    set (p2' := (q2.1, <[i := e']> q2.2) : config) in A.
    set (q2r := (q2.1, emap h <$> (<[i := e']> q2.2)) : config).
    assert (i ∈ dom q2.2) as Hid by (by eapply elem_of_dom_2).
    assert (∀ o, pheld (mproj (hifc p2'.1 Ξ2')) (erase p2') o → h o = o) as Hfix2.
    { intros o [Ho|Ho]; apply csub_ne; intros Eo; apply ech_eq in Eo as [<-|Eo].
      - simpl in Ho. rewrite Hif2, !dom_delete_L in Ho. clear -Ho. set_solver.
      - assert (o = edual o1) as -> by (rewrite Eo, edual_edual; done).
        simpl in Ho. rewrite Hif2, !dom_delete_L, dom_union_L in Ho. clear -Ho A6 A7. set_solver.
      - simpl in Ho. by apply Hn1.
      - simpl in Ho. apply Hn1. by rewrite Eo, ech_edual. }
    assert (∀ o, o ∈ dom Ξ2' → h o = o) as HfixΞ.
    { intros o Ho. apply Hfix2. destruct (held_restr_or_ifc p2'.1 Ξ2' o Ho) as [Hr|Hr]; [by right|by left]. }
    assert (fside ∅ (mproj (hifc p2'.1 Ξ2')) TUnit (erase p2')) as Hfs2.
    { eapply fside_sub; [exact (fs2 ∅)| |done]. simpl. rewrite Hif2, E2, !dom_delete_L. clear. set_solver. }
    pose proof (fz_ren cm Ξ2' TUnit p2' h (csub_dcomm_all o1 o2) Hfix2 HfixΞ Hfs2) as Hz2.
    assert (edual o1 ∉ dom Ξ2) as N1d.
    { intros Hd. destruct (held_restr_or_ifc q2.1 Ξ2 _ Hd) as [Hr|Hr].
      - rewrite ech_edual in Hr. by apply Hn1.
      - rewrite E2, dom_union_L in Hr. clear -Hr A6 A7. set_solver. }
    assert (∀ N, cm = Some N → o1 ∈ dom Ξ2 ∧ o2 ∈ dom Ξ2 ∧ o1 ∉ dom Ξ1 ∧ o2 ∉ dom Ξ1) as DΞ.
    { intros N Hcm. destruct (Hnx2 N Hcm) as [Hl _]. destruct (hlinkok_dom _ _ _ _ _ Hl) as [Do1 Do2].
      split_and!; [done|done|intros B; by apply (Hdis o1)|intros B; by apply (Hdis o2)]. }
    assert (∀ N, cm = Some N → kmapr h (delete o1 (delete o2 (Ξ1 ∪ Ξ2))) = gren h Ξ1 ∪ Ξ2') as EΞ.
    { intros N Hcm. destruct (Hnx2 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (Do1 & Do2 & _).
      apply ext_held_r; [done|done|exact Hdis|done|done|done]. }
    assert (∀ N, cm = Some N → hlinkok N i o1 o2 (Ξ1 ∪ Ξ2)) as Hlu.
    { intros N Hcm. destruct (Hnx2 N Hcm) as [(T1 & T2 & z & a1 & m1 & a2 & m2 & F1 & F2 & Hl) _].
      destruct (DΞ N Hcm) as (_ & _ & No1 & No2).
      exists T1, T2, z, a1, m1, a2, m2. rewrite !lookup_union_r_held by done. split_and!; [done|done|apply Hl..]. }
    assert (q1.2 ##ₘ q2.2) as HM by exact HMd.
    assert (q1.2 !! i = None) as Hi1.
    { apply not_elem_of_dom. intros B. apply map_disjoint_dom in HM. by apply (HM i). }
    destruct (lookup_1C _ _ _ _ L2) as [[L2' D2]|[L2' D2]].
    - (* o2 is an interface end of q2: q1 is renamed *)
      pose proof (cls_1 _ _ _ _ _ _ Hcs o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      set (q1r := (q1.1, emap h <$> q1.2) : config).
      assert (fuse_ok h ∅ (mproj (hifc q1.1 Ξ1)) (erase q1)) as Hfo1.
      { rewrite E1. exact (extA_fuse Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2' (erase q1) eq_refl). }
      assert (q1r.1 = set_map (gch h) q1.1 ∪ ∅) as Eq1.
      { unfold q1r, h. simpl. rewrite set_map_gch_csub, decide_False by done. clear -A5. set_solver. }
      assert (fz cm Ξ1 T q1 h ∅ q1r (gren h Ξ1)) as Hz1.
      { split_and!; [apply fs1| |apply hfz_nil|apply hcrel_refl]. split_and!; [exact Hfo1|exact Eq1|apply mrel_emap_hrel]. }
      pose proof (conn_sym _ _ _ _ _ _ (extA_conn Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2')) as Hcn.
      assert (chans_of (delete (edual o1) ΣC) = K ∖ {[ech o1]}) as HK1.
      { destruct (conn_del _ _ _ _ _ _ (edual o1) Hc A9) as [_ ->]. by rewrite ech_edual. }
      assert (hconn cm (gren h Ξ1) q1r Ξ2' q2r (<[o2 := (S1', x‾)]> Σ1) (delete (edual o1) ΣC) (delete o2 Σ2) (delete o1 ΣD)) as Hc'.
      { split_and!.
        - rewrite (mproj_hifc_fused h ∅ q1 Ξ1 q1r.1 Hfo1 Eq1), sdrop_empty, E1.
          exact (extA_kren Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2').
        - change (mproj (hifc q2.1 Ξ2') = delete o2 Σ2 ∪ delete o1 ΣD). rewrite Hif2.
          exact (extA_side Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2').
        - unfold q1r, q2r. simpl. apply map_disjoint_dom. rewrite !dom_fmap_L, dom_insert_L.
          apply map_disjoint_dom in HM. clear -HM Hid. set_solver.
        - exact Hcn.
        - apply cnt_intro. intros N Hcm. destruct (Hnx2 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (_ & _ & Do1 & Do2).
          rewrite HK1. apply (hcut_ext_r N K); [exact (hcut0 N Hcm)|clear; set_solver|clear; set_solver| |done|done|done].
          apply elem_of_chans_of in D2. clear -D2 H2C. set_solver. }
      pose proof (comp2 W1 (c_link κ) Ξ2' p2' h q2r Ξ2' h ∅ q1r _ _ _ _ (wext_refl _) A Hz2 Hz1 Hc') as P.
      assert ((qc.1 ∖ {[ech o1]}, emap h <$> (<[i := e']> qc.2)) = qconn q1r q2r (chans_of (delete (edual o1) ΣC))) as Eq'.
      { unfold qconn, q1r, q2r. simpl. rewrite HK1. f_equal.
        - clear -A4 A5. set_solver.
        - by rewrite insert_union_r, map_fmap_union. }
      rewrite Eq'. destruct (cm_cases cm) as [Hcm|[N Hcm]].
      + set (Ξ' := <[o2 := (0, ((S2, x‾), fm2))]> (gren h Ξ1 ∪ Ξ2')).
        assert (ech o2 ∉ (qconn q1r q2r (chans_of (delete (edual o1) ΣC))).1) as No2.
        { unfold qconn, q1r, q2r. simpl. rewrite HK1. apply elem_of_chans_of in D2. clear -D2 H2C B4 B5. set_solver. }
        assert (<[o2 := (S1', x‾)]> Σ1 ∪ delete o2 Σ2 = delete o2 Σ2 ∪ <[o2 := (S1', x‾)]> Σ1) as Ecm.
        { apply map_union_comm, chans_disj_map. destruct Hcn as [_ _ _ _ _ _ H12' _ _ _ _ _]. done. }
        assert (Σ1 ∪ Σ2 = Σ2 ∪ Σ1) as Ecm'.
        { by apply map_union_comm, chans_disj_map. }
        assert (mproj (hifc (qconn q1r q2r (chans_of (delete (edual o1) ΣC))).1 Ξ') = Σ1 ∪ Σ2) as EΞ'.
        { unfold Ξ'. rewrite (mproj_hifc_insert_free _ _ _ _ No2), (hc_iface _ _ _ _ _ _ _ _ _ Hc'). simpl.
          rewrite Ecm, Ecm'. exact (extA_ifc Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2'). }
        exists Ξ'. split.
        * rewrite Hcm. cbn [htau]. rewrite EΞ'. symmetry. exact Ec.
        * rewrite Hcm in P |- *. eapply mcost_conv; [|exact P]. rewrite EΞ', (hc_iface _ _ _ _ _ _ _ _ _ Hc'), Ecm, Ecm'.
          exact (extA_eqv Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 L2' Hs12).
      + exists (gren h Ξ1 ∪ Ξ2'). split; [|exact P]. rewrite Hcm. cbn [htau]. rewrite <-(EΞ N Hcm).
        apply ext_hnext2; [done|exact (Hlu N Hcm)|rewrite <-KD; by apply elem_of_chans_of|exact (proj1 (DΞ N Hcm))|exact N1d].
    - (* o2 is a cut end: q1 is fused on the channel of o2 *)
      pose proof (cls_C _ _ _ _ _ _ Hcs o2 D2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      destruct (proj2 Hcut' _ _ _ L2') as (S2' & L2d & Hs2). rewrite pt_dual_dual in L2d.
      set (q1f := (q1.1 ∪ {[ech o2]}, emap h <$> q1.2) : config).
      assert (fuse_ok h {[ech o2]} (mproj (hifc q1.1 Ξ1)) (erase q1)) as Hfo1.
      { rewrite E1. exact (extB_fuse Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d (erase q1) eq_refl Hs12 Hs1 Hs2). }
      assert (q1f.1 = set_map (gch h) q1.1 ∪ {[ech o2]}) as Eq1.
      { unfold q1f, h. simpl. rewrite set_map_gch_csub, decide_False by done. clear -A5. set_solver. }
      assert (hfz cm h {[ech o2]} Ξ1) as Hhz.
      { apply cnt_intro. intros N Hcm. destruct (Hnx2 N Hcm) as [_ EΞ2']. destruct (DΞ N Hcm) as (Do1 & Do2 & No1 & No2).
        apply hdpairs_of_paired; [by apply kinj_csub|]. intros c Hc0. apply elem_of_singleton in Hc0 as ->.
        assert (ech o1 ∈ K) as K1 by (rewrite <-HKD; by apply elem_of_chans_of).
        assert (ech o2 ∈ K) as K2 by (rewrite <-HKD; by apply elem_of_chans_of).
        pose proof (hpaired_link_ok N i (Ξ1 ∪ Ξ2) o1 o2 (Hlu N Hcm) (cap12 N Hcm) (paired_cut N _ Hcm K1) (paired_cut N _ Hcm K2)) as PL.
        fold h in PL. rewrite (EΞ N Hcm) in PL. eapply hpaired_sub; [|exact PL]. apply map_union_subseteq_l. }
      assert (fz cm Ξ1 T q1 h {[ech o2]} q1f (gren h Ξ1)) as Hz1.
      { split_and!; [apply fs1| |exact Hhz|apply hcrel_refl]. split_and!; [exact Hfo1|exact Eq1|apply mrel_emap_hrel]. }
      destruct (extB_conn Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d) as [Hcn0 HK2].
      pose proof (conn_sym _ _ _ _ _ _ Hcn0) as Hcn.
      assert (chans_of (delete (edual o1) (delete (edual o2) ΣC)) = (K ∖ {[ech o2]}) ∖ {[ech o1]}) as HK2'.
      { destruct Hcn0 as [_ _ Hct _ _ _ _ _ _ _ _ _]. rewrite (cut_dual_chans _ _ Hct), HK2, HKD. done. }
      assert (hconn cm (gren h Ξ1) q1f Ξ2' q2r Σ1 (delete (edual o1) (delete (edual o2) ΣC)) Σ2 (delete o1 (delete o2 ΣD))) as Hc'.
      { split_and!.
        - rewrite (mproj_hifc_fused h {[ech o2]} q1 Ξ1 q1f.1 Hfo1 Eq1), E1.
          exact (extB_ifc Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d).
        - change (mproj (hifc q2.1 Ξ2') = Σ2 ∪ delete o1 (delete o2 ΣD)). rewrite Hif2.
          exact (extB_side Σ2 ΣD Σ1 ΣC q2.1 q1.1 Hcs o1 o2 S1 S1' x L1c L1d Hne S2 S2' L2' L2d).
        - unfold q1f, q2r. simpl. apply map_disjoint_dom. rewrite !dom_fmap_L, dom_insert_L.
          apply map_disjoint_dom in HM. clear -HM Hid. set_solver.
        - exact Hcn.
        - apply cnt_intro. intros N Hcm. destruct (Hnx2 N Hcm) as [_ ->]. destruct (DΞ N Hcm) as (_ & _ & Do1 & Do2).
          rewrite HK2'. apply (hcut_ext_r N K); [exact (hcut0 N Hcm)|clear; set_solver|clear; set_solver|clear; set_solver|done|done|done]. }
      pose proof (comp2 W1 (c_link κ) Ξ2' p2' h q2r Ξ2' h {[ech o2]} q1f _ _ _ _ (wext_refl _) A Hz2 Hz1 Hc') as P.
      assert (ech o2 ∈ K) as K2 by (rewrite <-HKD; by apply elem_of_chans_of).
      assert ((qc.1 ∖ {[ech o1]}, emap h <$> (<[i := e']> qc.2)) = qconn q1f q2r (chans_of (delete (edual o1) (delete (edual o2) ΣC)))) as Eq'.
      { unfold qconn, q1f, q2r. simpl. rewrite HK2'. f_equal.
        - apply set_eq. intros c. destruct (decide (c = ech o2)) as [->|Nc]; [clear -A4 A5 K2 Hne; set_solver|clear -A4 A5 K2 Hne Nc; set_solver].
        - by rewrite insert_union_r, map_fmap_union. }
      rewrite Eq'. exists (gren h Ξ1 ∪ Ξ2'). split; [|exact P].
      destruct (cm_cases cm) as [Hcm|[N Hcm]]; rewrite Hcm; cbn [htau].
      + rewrite (hc_iface _ _ _ _ _ _ _ _ _ Hc'). symmetry. exact Ec.
      + rewrite <-(EΞ N Hcm).
        apply ext_hnext2; [done|exact (Hlu N Hcm)|rewrite <-KD; by apply elem_of_chans_of|exact (proj1 (DΞ N Hcm))|exact N1d].
  Qed.

  (** Two threads of one side close the two ends of a channel that side
      does not restrict: both ends would be in its interface. *)
  Local Lemma close_same1 i j o e e' f f' :
    q1.2 !! i = Some e → q1.2 !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' → ech o ∉ q1.1 → False.
  Proof.
    intros Hi Hj He Hf Hn.
    pose proof (cc_H1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & Hc1 & _)).
    assert (∀ k g g' u, q1.2 !! k = Some g → tstep g (LSess (SClose u)) g' → ech u ∉ q1.1 → u ∈ dom (Σ1 ∪ ΣC)) as Hd.
    { intros k g g' u Hk Hg Hu.
      assert (istep q1 (EvOffer k (SClose u)) (q1.1 ∖ ∅, <[k := g']> q1.2)) as Hs.
      { rewrite (surjective_pairing q1) at 1. eapply p_act_session; [exact Hk|exact Hg|]. simpl. clear -Hu. set_solver. }
      destruct (Hc1 k u _ Hs) as (S0 & x & fm & Ξ' & L & _). rewrite <-E1, dom_mproj. by eapply elem_of_dom_2. }
    apply (pfree_1C _ _ _ _ _ _ Hc o); [by apply (Hd i e e')|apply (Hd j f f'); [done|done|by rewrite ech_edual]].
  Qed.

  Local Lemma close_same2 i j o e e' f f' :
    q2.2 !! i = Some e → q2.2 !! j = Some f →
    tstep e (LSess (SClose o)) e' → tstep f (LSess (SClose (edual o))) f' → ech o ∉ q2.1 → False.
  Proof.
    intros Hi Hj He Hf Hn.
    pose proof (cc_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC) as (_ & _ & _ & (_ & _ & _ & Hc2 & _)).
    assert (∀ k g g' u, q2.2 !! k = Some g → tstep g (LSess (SClose u)) g' → ech u ∉ q2.1 → u ∈ dom (Σ2 ∪ ΣD)) as Hd.
    { intros k g g' u Hk Hg Hu.
      assert (istep q2 (EvOffer k (SClose u)) (q2.1 ∖ ∅, <[k := g']> q2.2)) as Hs.
      { rewrite (surjective_pairing q2) at 1. eapply p_act_session; [exact Hk|exact Hg|]. simpl. clear -Hu. set_solver. }
      destruct (Hc2 k u _ Hs) as (S0 & x & fm & Ξ' & L & _). rewrite <-E2, dom_mproj. by eapply elem_of_dom_2. }
    apply (pfree_1C _ _ _ _ _ _ (conn_sym _ _ _ _ _ _ Hc) o); [by apply (Hd i e e')|apply (Hd j f f'); [done|done|by rewrite ech_edual]].
  Qed.

  Local Lemma parts_solo i α k (A : gset nat) : i ∈ A → ev_parts (EvSolo i α k) ⊆ A.
  Proof. simpl. clear. set_solver. Qed.
  Local Lemma parts_sync i j σ (A : gset nat) : i ∈ A → j ∈ A → ev_parts (EvSync i j σ) ⊆ A.
  Proof. simpl. clear. set_solver. Qed.

  (** Every τ step of the composite (Q-Tau). *)
  Lemma tau_all ev q' : istep qc ev q' → ev_tau ev → q'.1 ## chans_of (mproj (hifc qc.1 (Ξ1 ∪ Ξ2))) →
    ∃ W' Ξ', W1 ⊑ W' ∧ htau cm ev qc q' (Ξ1 ∪ Ξ2) Ξ' ∧
      mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q'.
  Proof.
    intros Hst Hτ Hfr. rewrite Ec in Hfr.
    assert (∀ t g, qc.2 !! t = Some g → (q1.2 !! t = Some g ∧ t ∈ dom q1.2) ∨ (q2.2 !! t = Some g ∧ t ∈ dom q2.2)) as side.
    { intros t g E. apply lookup_union_Some_raw in E as [E|[_ E]]; [left|right]; split; try done; by eapply elem_of_dom_2. }
    assert (∀ ev q', istep qc ev q' → ev_tau ev → ev_local q1.1 q1.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
      ∃ W' Ξ', W1 ⊑ W' ∧ htau cm ev qc q' (Ξ1 ∪ Ξ2) Ξ' ∧ mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q') as L1.
    { exact (tau_l1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). }
    assert (∀ ev q', istep qc ev q' → ev_tau ev → ev_local q2.1 q2.2 ev → q'.1 ## chans_of (Σ1 ∪ Σ2) →
      ∃ W' Ξ', W1 ⊑ W' ∧ htau cm ev qc q' (Ξ1 ∪ Ξ2) Ξ' ∧ mat_cost_P n (ev_cost κ ev) (Pm κ cm) (Pm κ cm n) W' Ξ' T q') as L2.
    { exact (tau_l2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC). }
    pose proof Hst as Hst0. unfold qconn in Hst0.
    inversion Hst0; subst; try (by unfold ev_tau in Hτ).
    - (* β, force *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
        [apply L1|apply L2]; try done; (split; [by apply parts_solo|done]).
    - (* new *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
        [apply L1|apply L2]; try done; (split; [by apply parts_solo|done]).
    - (* spawn *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
        [apply L1|apply L2]; try done; (split; [by apply parts_solo|done]).
    - (* message *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
      match goal with H : (_ ∪ _) !! j = Some _ |- _ => destruct (side _ _ H) as [[Hj Dj]|[Hj Dj]] end.
      + apply L1; try done. split; [by apply parts_sync|done].
      + destruct (tau_msg12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + destruct (tau_msg21 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + apply L2; try done. split; [by apply parts_sync|done].
    - (* close *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
      match goal with H : (_ ∪ _) !! j = Some _ |- _ => destruct (side _ _ H) as [[Hj Dj]|[Hj Dj]] end.
      + destruct (decide (ech o ∈ q1.1)) as [Ho|Ho]; [|exfalso; by eapply (close_same1 i j o)].
        apply L1; try done. split; [by apply parts_sync|done].
      + destruct (tau_close12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + destruct (tau_close21 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + destruct (decide (ech o ∈ q2.1)) as [Ho|Ho]; [|exfalso; by eapply (close_same2 i j o)].
        apply L2; try done. split; [by apply parts_sync|done].
    - (* choice *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end;
      match goal with H : (_ ∪ _) !! j = Some _ |- _ => destruct (side _ _ H) as [[Hj Dj]|[Hj Dj]] end.
      + apply L1; try done. split; [by apply parts_sync|done].
      + destruct (tau_choice12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + destruct (tau_choice21 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CC _ _ _ _ _ _ _ _ Hi Hj ltac:(eassumption) ltac:(eassumption)) as (Ξ' & Hτ' & A).
        exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + apply L2; try done. split; [by apply parts_sync|done].
    - (* link *)
      match goal with H : (_ ∪ _) !! i = Some _ |- _ => destruct (side _ _ H) as [[Hi Di]|[Hi Di]] end.
      + destruct (decide (ech o1 ∈ q1.1)) as [Ho1|Ho1]; [apply L1; try done; split; [by apply parts_solo|done]|].
        destruct (decide (ech o2 ∈ q1.1)) as [Ho2|Ho2].
        * exact (tau_link_own1 _ _ _ _ _ Hi ltac:(eassumption) ltac:(eassumption) Ho1 Ho2).
        * destruct (tau_link_ext1 _ _ _ _ _ Hi ltac:(eassumption) ltac:(eassumption) Ho1 Ho2) as (Ξ' & Hτ' & A).
          exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
      + destruct (decide (ech o1 ∈ q2.1)) as [Ho1|Ho1]; [apply L2; try done; split; [by apply parts_solo|done]|].
        destruct (decide (ech o2 ∈ q2.1)) as [Ho2|Ho2].
        * exact (tau_link_own2 _ _ _ _ _ Hi ltac:(eassumption) ltac:(eassumption) Ho1 Ho2).
        * destruct (tau_link_ext2 _ _ _ _ _ Hi ltac:(eassumption) ltac:(eassumption) Ho1 Ho2) as (Ξ' & Hτ' & A).
          exists W1, Ξ'. split_and!; [apply wext_refl|exact Hτ'|exact A].
  Qed.
End links.
