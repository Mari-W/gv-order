(** * Steps under a renaming of ends (P_LF v2, stage 3, P-Connect runs)

    A renaming g of ends that commutes with duality and is injective on
    the live channels of a step maps the step to a step of the renamed
    configuration ([istep_cmap]). The live channels are the restricted
    ones, those of the threads before the step, those of the actor's
    continuation and the channel a creation makes. A link renames by
    [csub], and g moves [csub o1 o2] to [csub (g o1) (g o2)] ([csub_comm]). *)

From GV Require Import lockfree.CStep compat.Rename.

Definition pkmap (g : cend → cend) (k : pick) : pick :=
  match k with PickLink o1 o2 => PickLink (g o1) (g o2) | _ => k end.

Definition evmap (g : cend → cend) (ev : event) : event :=
  match ev with
  | EvSolo i α k => EvSolo i (lmap g α) (pkmap g k)
  | EvSync i j σ => EvSync i j (smap g σ)
  | EvOffer i σ => EvOffer i (smap g σ)
  end.

Definition cmap (g : cend → cend) (q : config) : config := (set_map (gch g) q.1, emap g <$> q.2).

(** The channel an event creates and the channels the actor's
    continuation holds. *)
Definition evnew (ev : event) : gset chan := match ev with EvSolo _ (LNew c) _ => {[c]} | _ => ∅ end.

Lemma fill_fends f e e' : fends e' ⊆ fends e → fends (fill_frame f e') ⊆ fends (fill_frame f e).
Proof. destruct f; simpl; set_solver. Qed.

Lemma tstep_link_fends e os e' : tstep e (LSess (SLink os)) e' → fends e' ⊆ fends e.
Proof.
  remember (LSess (SLink os)) as α eqn:Eα. induction 1 as [e α e' Hh|f e α e' Hf Hs IH]; subst.
  - inversion Hh; subst; simpl; set_solver.
  - apply fill_fends. by apply IH.
Qed.

Section dc.
  Context (g : cend → cend) (Hg : dcomm g).

  Lemma ech_g o : ech (g o) = gch g (ech o).
  Proof.
    unfold gch. destruct o as [c|c]; [done|].
    replace (ENeg c) with (edual (EPos c)) by done. by rewrite Hg, ech_edual.
  Qed.

  Lemma set_map_ech_g (X : gset cend) :
    (set_map ech (set_map g X : gset cend) : gset chan) = set_map (gch g) (set_map ech X : gset chan).
  Proof.
    apply set_eq. intros c. rewrite !elem_of_map. split.
    - intros (o' & -> & Ho'). apply elem_of_map in Ho' as (o & -> & Ho). exists (ech o).
      split; [apply ech_g|]. apply elem_of_map. eauto.
    - intros (c' & -> & Hc'). apply elem_of_map in Hc' as (o & -> & Ho). exists (g o).
      split; [symmetry; apply ech_g|]. apply elem_of_map. eauto.
  Qed.

  Lemma fchans_emap e : fchans (emap g e) = set_map (gch g) (fchans e).
  Proof. unfold fchans. by rewrite fends_emap, set_map_ech_g. Qed.

  Lemma echans_emap (M : gmap nat expr) c :
    c ∈ echans (soup (emap g <$> M)) ↔ ∃ c', c = gch g c' ∧ c' ∈ echans (soup M).
  Proof.
    rewrite elem_of_echans. split.
    - intros (e & He & Hc). apply elem_of_soup in He as (i & Hi). rewrite lookup_fmap in Hi.
      destruct (M !! i) as [e0|] eqn:E; [|done]. injection Hi as <-.
      rewrite fchans_emap, elem_of_map in Hc. destruct Hc as (c' & -> & Hc'). exists c'. split; [done|].
      apply elem_of_echans. exists e0. split; [apply elem_of_soup; by exists i|done].
    - intros (c' & -> & Hc'). apply elem_of_echans in Hc' as (e0 & He0 & Hc').
      apply elem_of_soup in He0 as (i & Hi). exists (emap g e0). split.
      + apply elem_of_soup. exists i. by rewrite lookup_fmap, Hi.
      + rewrite fchans_emap. by apply elem_of_map_2.
  Qed.

  (** Channel injectivity on L gives end injectivity on the ends of L. *)
  Lemma g_inj_end (L : gset chan) o o' :
    (∀ c c', c ∈ L → c' ∈ L → gch g c = gch g c' → c = c') →
    ech o ∈ L → ech o' ∈ L → g o = g o' → o = o'.
  Proof.
    intros Hinj Ho Ho' E. assert (ech o = ech o') as Ec.
    { apply Hinj; [done|done|]. by rewrite <-!ech_g, E. }
    destruct (ech_eq o o' Ec) as [-> | ->]; [done|]. exfalso.
    rewrite Hg in E. by apply (edual_ne (g o)).
  Qed.

  Lemma csub_comm o1 o2 o :
    (g o = g (edual o1) → o = edual o1) → (g o = g o1 → o = o1) →
    g (csub o1 o2 o) = csub (g o1) (g o2) (g o).
  Proof.
    intros H1 H2. unfold csub.
    destruct (decide (o = edual o1)) as [->|N1].
    - rewrite Hg, decide_True by done. done.
    - destruct (decide (o = o1)) as [->|N2].
      + rewrite decide_False by (intros E; by apply (edual_ne (g o1))). rewrite decide_True by done. apply Hg.
      + rewrite decide_False by (intros E; apply N1, H1; by rewrite Hg).
        rewrite decide_False by (intros E; by apply N2, H2). done.
  Qed.

  Lemma set_map_diff_inj (L C : gset chan) c :
    (∀ c c', c ∈ L → c' ∈ L → gch g c = gch g c' → c = c') → C ⊆ L → c ∈ L →
    set_map (gch g) (C ∖ {[c]}) = (set_map (gch g) C ∖ {[gch g c]} : gset chan).
  Proof.
    intros Hinj HC Hc. apply set_eq. intros x. rewrite elem_of_difference, !elem_of_map. split.
    - intros (y & -> & Hy). apply elem_of_difference in Hy as [Hy Hy']. split; [eauto|].
      intros Hx. apply elem_of_singleton in Hx. apply Hy', elem_of_singleton. apply Hinj; [set_solver|done|done].
    - intros [(y & -> & Hy) Hx]. exists y. split; [done|]. apply elem_of_difference. split; [done|].
      intros Hy'. apply elem_of_singleton in Hy' as ->. by apply Hx, elem_of_singleton.
  Qed.

  Lemma set_map_diff_inj' (L C D : gset chan) :
    (∀ c c', c ∈ L → c' ∈ L → gch g c = gch g c' → c = c') → C ⊆ L → D ⊆ L →
    set_map (gch g) (C ∖ D) = (set_map (gch g) C ∖ set_map (gch g) D : gset chan).
  Proof.
    intros Hinj HC HD. apply set_eq. intros x. rewrite elem_of_difference, !elem_of_map. split.
    - intros (y & -> & Hy). apply elem_of_difference in Hy as [Hy Hy']. split; [eauto|].
      intros (z & Ez & Hz). apply Hy'. rewrite (Hinj y z); [done|set_solver|set_solver|done].
    - intros [(y & -> & Hy) Hx]. exists y. split; [done|]. apply elem_of_difference. split; [done|].
      intros Hy'. apply Hx. eauto.
  Qed.

  (** One step under g. *)
  Theorem istep_cmap C M ev q' :
    let L := C ∪ echans (soup M) ∪ evnew ev in
    (∀ c c', c ∈ L → c' ∈ L → gch g c = gch g c' → c = c') →
    (∀ i c k, ev = EvSolo i (LNew c) k → gpol g c) →
    istep (C, M) ev q' → istep (cmap g (C, M)) (evmap g ev) (cmap g q').
  Proof.
    intros L Hinj Hpol Hst. unfold cmap; simpl.
    assert (∀ i e, M !! i = Some e → fchans e ⊆ L) as HL.
    { intros i e Hi. pose proof (fchans_soup M i e Hi). unfold L. set_solver. }
    inversion Hst as
      [C0 M0 i α e e' HM Hs Hb' | C0 M0 i e c e' HM Hs Hc1 Hc2 | C0 M0 i j e v e' HM Hs Hj
      | C0 M0 i j o v e e' f f' Hij HMi HMj Hs Hf | C0 M0 i j o e e' f f' Hij HMi HMj Hs Hf Ho
      | C0 M0 i j o b e e' f f' Hij HMi HMj Hs Hf | C0 M0 i e o1 o2 e' HM Hs Ho | C0 M0 i e σ e' HM Hs Ho];
      subst; simpl.
    - rewrite fmap_insert. apply p_act_beta with (emap g e); [by rewrite lookup_fmap, HM| |].
      + apply tstep_emap; [done|]. by destruct Hb' as [->| ->].
      + destruct Hb' as [-> | ->]; [left|right]; done.
    - rewrite fmap_insert, set_map_union_L, set_map_singleton_L.
      apply p_act_new with (emap g e); [by rewrite lookup_fmap, HM| | |].
      + apply (tstep_emap g e (LNew c) e' Hs). by apply (Hpol i c PickNone).
      + intros Hx. apply elem_of_map in Hx as (y & Ey & Hy). apply Hc1.
        assert (c = y) as -> by (apply Hinj; [unfold L; simpl; set_solver|unfold L; set_solver|done]). done.
      + intros Hx. apply echans_emap in Hx as (y & Ey & Hy). apply Hc2.
        assert (c = y) as -> by (apply Hinj; [unfold L; simpl; set_solver|unfold L; set_solver|done]). done.
    - rewrite !fmap_insert. apply p_act_spawn with (emap g e); [by rewrite lookup_fmap, HM| |by rewrite lookup_fmap, Hj].
      by apply (tstep_emap g e (LSpawn v) e' Hs).
    - rewrite !fmap_insert. apply p_act_msg with (emap g e) (emap g f); [done|by rewrite lookup_fmap, HMi|by rewrite lookup_fmap, HMj| |].
      + by apply (tstep_emap g e (LSess (SSend o v)) e' Hs).
      + pose proof (tstep_emap g f (LSess (SRecv (edual o) v)) f' Hf I) as H. simpl in H. by rewrite Hg in H.
    - rewrite !fmap_insert.
      rewrite (set_map_diff_inj L C (ech o) Hinj); [|unfold L; set_solver|unfold L; set_solver].
      rewrite <-ech_g.
      apply p_act_close with (emap g e) (emap g f); [done|by rewrite lookup_fmap, HMi|by rewrite lookup_fmap, HMj| | |].
      + by apply (tstep_emap g e (LSess (SClose o)) e' Hs).
      + pose proof (tstep_emap g f (LSess (SClose (edual o))) f' Hf I) as H. simpl in H. by rewrite Hg in H.
      + rewrite ech_g. by apply elem_of_map_2.
    - rewrite !fmap_insert. apply p_act_choice with (emap g e) (emap g f); [done|by rewrite lookup_fmap, HMi|by rewrite lookup_fmap, HMj| |].
      + by apply (tstep_emap g e (LSess (SSel o b)) e' Hs).
      + pose proof (tstep_emap g f (LSess (SBra (edual o) b)) f' Hf I) as H. simpl in H. by rewrite Hg in H.
    - pose proof (tstep_link_fends _ _ _ Hs) as He'. pose proof (HL i e HM) as HLe.
      pose proof (tstep_subjs _ _ _ Hs) as Hsub. simpl in Hsub.
      rewrite set_map_union_L, !set_map_singleton_L in Hsub.
      rewrite (set_map_diff_inj L C (ech o1) Hinj); [|unfold L; set_solver|unfold L; set_solver].
      rewrite <-ech_g, set_map_union_L, !set_map_singleton_L.
      assert (emap g <$> (emap (csub o1 o2) <$> <[i:=e']> M) = emap (csub (g o1) (g o2)) <$> <[i := emap g e']> (emap g <$> M)) as ->.
      { rewrite <-fmap_insert, <-!map_fmap_compose. apply map_fmap_ext. intros k x Hx. simpl.
        rewrite !emap_emap. apply emap_ext_on. intros o Hoe. simpl.
        assert (ech o ∈ L) as HoL.
        { apply lookup_insert_Some in Hx as [[<- <-]|[_ Hx]].
          - apply (HLe (ech o)). apply elem_of_fchans. exists o. split; [by apply He'|done].
          - apply (HL k x Hx (ech o)). apply elem_of_fchans. by exists o. }
        assert (ech o1 ∈ L) as Ho1 by (unfold L; set_solver).
        apply csub_comm.
        - apply (g_inj_end L); [done|done|by rewrite ech_edual].
        - apply (g_inj_end L); [done|done|done]. }
      apply p_act_link with (emap g e); [by rewrite lookup_fmap, HM| |].
      + pose proof (tstep_emap g e _ e' Hs I) as H. simpl in H. by rewrite set_map_union_L, !set_map_singleton_L in H.
      + rewrite ech_g. by apply elem_of_map_2.
    - rewrite fmap_insert. pose proof (tstep_sent _ _ _ Hs) as Hsent. pose proof (HL i e HM) as HLe.
      pose proof (tstep_subjs _ _ _ Hs) as Hsub.
      assert (sentc (smap g σ) = set_map (gch g) (sentc σ)) as Es.
      { destruct σ; simpl; [by rewrite fchans_emap|..]; by rewrite set_map_empty. }
      assert (subjs (smap g σ) = set_map (gch g) (subjs σ)) as Esub.
      { destruct σ; simpl; rewrite ?set_map_singleton_L, ?ech_g; try done.
        rewrite <-!set_map_ech_g. done. }
      rewrite (set_map_diff_inj' L C (sentc σ) Hinj); [|unfold L; set_solver|unfold L; set_solver].
      rewrite <-Es. apply p_act_session with (emap g e); [by rewrite lookup_fmap, HM| |].
      + by apply (tstep_emap g e (LSess σ) e' Hs).
      + rewrite Esub. intros x Hx Hx'. apply elem_of_map in Hx as (y & -> & Hy). apply elem_of_map in Hx' as (z & Ez & Hz).
        assert (y = z) as -> by (apply Hinj; [unfold L; set_solver|unfold L; set_solver|done]).
        by apply (Ho z).
  Qed.
End dc.

(** ** A left inverse on a finite set of ends *)

Definition linv (h : cend → cend) (X : gset cend) (o : cend) : cend :=
  match list_find (λ o0, h o0 = o) (elements X) with Some (_, o0) => o0 | None => o end.

Section linv.
  Context (h : cend → cend) (X : gset cend).

  Lemma linv_spec o : (∃ o0, o0 ∈ X ∧ h o0 = o ∧ linv h X o = o0) ∨ ((∀ o0, o0 ∈ X → h o0 ≠ o) ∧ linv h X o = o).
  Proof.
    unfold linv. destruct (list_find _ _) as [[k o0]|] eqn:E.
    - apply list_find_Some in E as (Hk & Ho0 & _). left. exists o0. split; [|done].
      apply elem_of_elements. by eapply list_elem_of_lookup_2.
    - apply list_find_None in E. right. split; [|done]. intros o0 Ho0 Eh.
      rewrite Forall_forall in E. apply (E o0); [apply list_elem_of_In, elem_of_elements; done|done].
  Qed.

  Context (Hh : dcomm h) (HX : ∀ o, o ∈ X → edual o ∈ X)
    (Hinj : ∀ o o', o ∈ X → o' ∈ X → h o = h o' → o = o').

  Lemma linv_left o : o ∈ X → linv h X (h o) = o.
  Proof.
    intros Ho. destruct (linv_spec (h o)) as [(o0 & H0 & E0 & ->)|(N & _)].
    - by apply Hinj.
    - by destruct (N o Ho).
  Qed.

  Lemma linv_dcomm : dcomm (linv h X).
  Proof.
    intros o. destruct (linv_spec o) as [(o0 & H0 & E0 & E)|(N & E)]; rewrite E.
    - rewrite <-E0, <-Hh. by apply linv_left, HX.
    - destruct (linv_spec (edual o)) as [(o1 & H1 & E1 & ->)|(_ & ->)]; [|done].
      exfalso. apply (N (edual o1)); [by apply HX|]. by rewrite Hh, E1, edual_edual.
  Qed.
End linv.
