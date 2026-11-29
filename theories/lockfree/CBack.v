(** * Steps pulled back along a renaming of ends (P_LF v2, stage 3, P-Connect runs)

    A renaming h of ends that commutes with duality and is injective on
    the live channels of (C, M) reflects steps: every step of the renamed
    configuration is the image of a step of (C, M) under a renaming h'
    that agrees with h on the live channels and sends fresh channels to
    the channels the step brings in, a created channel or the channels of
    a received value that are no image of a live channel
    ([istep_cmap_back]). A received end whose dual is the image of a live
    end is pulled back to the dual of that end, so h' stays injective on
    the live channels after the step. *)

From GV Require Import lockfree.OpenRun lockfree.CStep compat.Rename lockfree.CRen.

Local Ltac tss := timeout 20 set_solver.

(** ** The ends an event mentions *)

Definition slends (σ : slabel) : gset cend :=
  match σ with
  | SSend o v | SRecv o v => {[o]} ∪ fends v
  | SClose o | SSel o _ | SBra o _ => {[o]}
  | SLink os => os
  end.

Definition tlends (α : tlabel) : gset cend :=
  match α with
  | LNew c => ({[EPos c]} ∪ {[ENeg c]})
  | LSpawn v => fends v
  | LSess σ => slends σ
  | _ => ∅
  end.

Definition pkends (k : pick) : gset cend := match k with PickLink o1 o2 => {[o1]} ∪ {[o2]} | _ => ∅ end.

Definition evends (ev : event) : gset cend :=
  match ev with
  | EvSolo _ α k => tlends α ∪ pkends k
  | EvSync _ _ σ | EvOffer _ σ => slends σ
  end.

Definition evchans (ev : event) : gset chan := set_map ech (evends ev).

Lemma set_map_ext_on (g g' : cend → cend) (X : gset cend) :
  (∀ o, o ∈ X → g o = g' o) → (set_map g X : gset cend) = set_map g' X.
Proof.
  intros H. apply set_eq. intros y. rewrite !elem_of_map. split; intros (x & -> & Hx); exists x; split; [|done| |done].
  - by rewrite H. - by rewrite H.
Qed.

Lemma evmap_ext_on g g' ev : (∀ o, o ∈ evends ev → g o = g' o) → evmap g ev = evmap g' ev.
Proof.
  intros H. destruct ev as [i α k|i j σ|i σ]; simpl in *.
  - f_equal.
    + destruct α as [| |c|v|σ]; simpl in *; try done.
      * unfold gch. rewrite H; [done|set_solver].
      * f_equal. apply emap_ext_on. set_solver.
      * f_equal. destruct σ; simpl in *; f_equal; try (apply H; set_solver); try (apply emap_ext_on; set_solver).
        apply set_map_ext_on. set_solver.
    + destruct k; simpl in *; try done. rewrite !H; [done|set_solver..].
  - f_equal. destruct σ; simpl in *; f_equal; try (apply H; set_solver); try (apply emap_ext_on; set_solver).
    apply set_map_ext_on. set_solver.
  - f_equal. destruct σ; simpl in *; f_equal; try (apply H; set_solver); try (apply emap_ext_on; set_solver).
    apply set_map_ext_on. set_solver.
Qed.

(** ** The ends of a thread after a step *)

Definition lnew (α : tlabel) : gset cend :=
  match α with
  | LNew c => ({[EPos c]} ∪ {[ENeg c]})
  | LSess (SRecv _ v) => fends v
  | _ => ∅
  end.

Lemma fends_subst1 v e : fends (subst1 v e) ⊆ fends e ∪ fends v.
Proof. apply fends_subst, allfv_forall. intros [|x]; simpl; set_solver. Qed.

Lemma fends_subst2 u v e : fends (subst2 u v e) ⊆ fends e ∪ (fends u ∪ fends v).
Proof. apply fends_subst, allfv_forall. intros [|[|x]]; simpl; set_solver. Qed.

Lemma head_step_fends e α e' : head_step e α e' → fends e' ⊆ fends e ∪ lnew α.
Proof.
  destruct 1; simpl; try set_solver.
  - pose proof (fends_subst1 v e). set_solver.
  - pose proof (fends_subst2 u v e). set_solver.
  - pose proof (fends_subst1 v e1). set_solver.
  - pose proof (fends_subst1 v e2). set_solver.
  - pose proof (fends_subst1 (EBox e) e). simpl in *. set_solver.
Qed.

Lemma tstep_fends e α e' : tstep e α e' → fends e' ⊆ fends e ∪ lnew α.
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH]; [by apply head_step_fends|].
  destruct f; simpl; set_solver.
Qed.

Lemma lnew_tlends α : lnew α ⊆ tlends α.
Proof. destruct α as [| | | |[]]; simpl; set_solver. Qed.

(** The ends a step names are ends of the actor or of the label's new
    part. *)
Lemma tstep_tlends e α e' : tstep e α e' → tlends α ⊆ fends e ∪ lnew α.
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH].
  - destruct Hh; simpl; set_solver.
  - destruct f; simpl; set_solver.
Qed.

Definition live (q : config) : gset chan := q.1 ∪ echans (soup q.2).

Lemma echans_lookup (M : gmap nat expr) c : c ∈ echans (soup M) ↔ ∃ i e, M !! i = Some e ∧ c ∈ fchans e.
Proof.
  rewrite elem_of_echans. split.
  - intros (e & He & Hc). apply elem_of_soup in He as (i & Hi). eauto.
  - intros (i & e & Hi & Hc). exists e. split; [apply elem_of_soup; by exists i|done].
Qed.

Lemma echans_insert (M : gmap nat expr) i e : echans (soup (<[i := e]> M)) ⊆ echans (soup M) ∪ fchans e.
Proof.
  intros c (j & f & Hj & Hc)%echans_lookup. apply lookup_insert_Some in Hj as [[<- <-]|[_ Hj]]; [set_solver|].
  apply elem_of_union_l, echans_lookup. eauto.
Qed.

Lemma fchans_mono e e' : fends e' ⊆ fends e → fchans e' ⊆ fchans e.
Proof. unfold fchans. set_solver. Qed.

(** The live channels after a step: the live channels before and the
    channels of the event. *)
Lemma ins_sub (M : gmap nat expr) i e (W : gset chan) :
  echans (soup M) ⊆ W → fchans e ⊆ W → echans (soup (<[i := e]> M)) ⊆ W.
Proof. intros H1 H2. pose proof (echans_insert M i e). set_solver. Qed.

Lemma map_sub (A B : gset cend) : A ⊆ B → (set_map ech A : gset chan) ⊆ set_map ech B.
Proof. set_solver. Qed.

Lemma istep_live q ev q' : istep q ev q' → live q' ⊆ live q ∪ evchans ev.
Proof.
  unfold live. intros Hst.
  assert (∀ (M : gmap nat expr) i e, M !! i = Some e → fchans e ⊆ echans (soup M)) as HM.
  { intros M i e Hi c Hc. apply echans_lookup. eauto. }
  assert (∀ e α e' (W : gset chan), tstep e α e' → fchans e ⊆ W → set_map ech (lnew α) ⊆ W → fchans e' ⊆ W) as Ht.
  { intros e α e' W Hs H1 H2. pose proof (tstep_fends _ _ _ Hs) as H. apply map_sub in H.
    unfold fchans in *. rewrite set_map_union_L in H. tss. }
  assert (∀ e α e' (W : gset chan), tstep e α e' → fchans e ⊆ W → set_map ech (lnew α) ⊆ W → set_map ech (tlends α) ⊆ W) as Hl.
  { intros e α e' W Hs H1 H2. pose proof (tstep_tlends _ _ _ Hs) as H. apply map_sub in H.
    unfold fchans in *. rewrite set_map_union_L in H. tss. }
  destruct Hst as [C M i α e e' HM' Hs Hb | C M i e c e' HM' Hs Hc1 Hc2 | C M i j e v e' HM' Hs Hj
    | C M i j o v e e' f f' Hij HMi HMj Hs Hf | C M i j o e e' f f' Hij HMi HMj Hs Hf Ho
    | C M i j o b e e' f f' Hij HMi HMj Hs Hf | C M i e o1 o2 e' HM' Hs Ho | C M i e σ e' HM' Hs Ho]; simpl.
  - assert (echans (soup (<[i := e']> M)) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [done|]. apply (Ht _ _ _ _ Hs (HM _ _ _ HM')). destruct Hb as [-> | ->]; simpl; tss.
  - assert (c ∈ evchans (EvSolo i (LNew c) PickNone)) as Hc.
    { unfold evchans. simpl. apply elem_of_map. exists (EPos c). split; [done|tss]. }
    assert (echans (soup (<[i := e']> M)) ⊆ echans (soup M) ∪ evchans (EvSolo i (LNew c) PickNone)); [|tss].
    apply ins_sub; [tss | ]. apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss] | ].
    apply union_subseteq_r', map_sub. simpl. tss.
  - set (W := echans (soup M) ∪ evchans (EvSolo i (LSpawn v) (PickChild j))).
    assert (set_map ech (tlends (LSpawn v)) ⊆ W) as Hv.
    { apply (Hl _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss]|simpl; tss]. }
    assert (echans (soup (<[j := App v EUnit]> (<[i := e']> M))) ⊆ W); [|tss].
    apply ins_sub; [apply ins_sub|].
    + tss.
    + apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss]|simpl; tss].
    + unfold fchans. simpl. rewrite union_empty_r_L. exact Hv.
  - set (W := echans (soup M) ∪ evchans (EvSync i j (SSend o v))).
    assert (set_map ech (fends v) ⊆ W) as Hv.
    { apply union_subseteq_r', map_sub. simpl. tss. }
    assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ W); [|tss].
    apply ins_sub; [apply ins_sub|].
    + tss.
    + apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HMi)|tss]|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [etrans; [exact (HM _ _ _ HMj)|tss]|exact Hv].
  - assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + done.
    + apply (Ht _ _ _ _ Hs); [apply (HM _ _ _ HMi)|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [apply (HM _ _ _ HMj)|simpl; tss].
  - assert (echans (soup (<[j := f']> (<[i := e']> M))) ⊆ echans (soup M)); [|tss].
    apply ins_sub; [apply ins_sub|].
    + done.
    + apply (Ht _ _ _ _ Hs); [apply (HM _ _ _ HMi)|simpl; tss].
    + apply (Ht _ _ _ _ Hf); [apply (HM _ _ _ HMj)|simpl; tss].
  - intros c Hc. apply elem_of_union in Hc as [Hc|Hc]; [tss | ].
    apply echans_lookup in Hc as (k & x & Hk & Hx). rewrite lookup_fmap in Hk.
    destruct (<[i := e']> M !! k) as [x0|] eqn:E; [|done]. injection Hk as <-.
    apply elem_of_fchans in Hx as (o & Ho' & <-). rewrite fends_emap in Ho'.
    apply elem_of_map in Ho' as (o0 & -> & Ho0).
    assert (ech o0 ∈ echans (soup M) ∪ fchans e) as H0.
    { pose proof (echans_insert M i e' (ech o0)) as Hi. pose proof (tstep_link_fends _ _ _ Hs) as Hs'.
      assert (ech o0 ∈ fchans x0) as Hx0 by (apply elem_of_fchans; eauto).
      assert (ech o0 ∈ echans (soup (<[i := e']> M))) as Hin by (apply echans_lookup; eauto).
      apply Hi in Hin. apply elem_of_union in Hin as [?|Hin]; [tss | ].
      apply elem_of_union_r. revert Hin. apply fchans_mono. done. }
    pose proof (HM _ _ _ HM'). unfold csub.
    destruct (decide (o0 = edual o1)); [|destruct (decide (o0 = o1))]; simpl; rewrite ?ech_edual; tss.
  - assert (echans (soup (<[i := e']> M)) ⊆ echans (soup M) ∪ evchans (EvOffer i σ)); [|tss].
    apply ins_sub; [tss | ]. apply (Ht _ _ _ _ Hs); [etrans; [exact (HM _ _ _ HM')|tss] | ].
    apply union_subseteq_r', map_sub. destruct σ; simpl; tss.
Qed.

(** ** The pull-back *)

Definition cinj (g : cend → cend) (L : gset chan) : Prop :=
  ∀ c c', c ∈ L → c' ∈ L → gch g c = gch g c' → c = c'.

Definition lends_of (L : gset chan) : gset cend := set_map EPos L ∪ set_map ENeg L.

Lemma elem_of_lends_of L o : o ∈ lends_of L ↔ ech o ∈ L.
Proof.
  unfold lends_of. rewrite elem_of_union, !elem_of_map. destruct o as [c|c]; simpl; split.
  - intros [(c' & [=->] & H)|(c' & [=] & _)]. done.
  - intros H. left. eauto.
  - intros [(c' & [=] & _)|(c' & [=->] & H)]. done.
  - intros H. right. eauto.
Qed.

Lemma set_map_compose_L (g h : cend → cend) (X : gset cend) :
  (set_map g (set_map h X : gset cend) : gset cend) = set_map (g ∘ h) X.
Proof.
  apply set_eq. intros y. rewrite !elem_of_map. split.
  - intros (x & -> & Hx). apply elem_of_map in Hx as (z & -> & Hz). by exists z.
  - intros (z & -> & Hz). exists (h z). split; [done|]. by apply elem_of_map_2.
Qed.

Lemma set_map_id_L (X : gset cend) : (set_map id X : gset cend) = X.
Proof. apply set_eq. intros y. rewrite elem_of_map. split; [by intros (x & -> & Hx)|intros Hy; by exists y]. Qed.

Lemma evmap_compose g h ev : dcomm g → evmap g (evmap h ev) = evmap (g ∘ h) ev.
Proof.
  intros Hg. destruct ev as [i α k|i j σ|i σ]; simpl.
  - f_equal.
    + destruct α as [| |c|v|σ]; simpl; f_equal; [by apply gch_compose|by rewrite emap_emap|].
      destruct σ; simpl; f_equal; try by rewrite emap_emap. apply set_map_compose_L.
    + by destruct k.
  - f_equal. destruct σ; simpl; f_equal; try by rewrite emap_emap. apply set_map_compose_L.
  - f_equal. destruct σ; simpl; f_equal; try by rewrite emap_emap. apply set_map_compose_L.
Qed.

Lemma evmap_id ev : evmap id ev = ev.
Proof.
  destruct ev as [i α k|i j σ|i σ]; simpl.
  - f_equal; [|by destruct k]. destruct α as [| |c|v|σ]; simpl; f_equal; [by rewrite emap_id|].
    destruct σ; simpl; f_equal; try by rewrite emap_id. apply set_map_id_L.
  - f_equal. destruct σ; simpl; f_equal; try by rewrite emap_id. apply set_map_id_L.
  - f_equal. destruct σ; simpl; f_equal; try by rewrite emap_id. apply set_map_id_L.
Qed.

Lemma live_cmap g q : dcomm g → live (cmap g q) = set_map (gch g) (live q).
Proof.
  intros Hg. destruct q as [C M]. unfold live, cmap. simpl. apply set_eq. intros c.
  rewrite elem_of_union, (echans_emap g Hg), !elem_of_map. setoid_rewrite elem_of_union. naive_solver.
Qed.

Lemma istep_new_fresh' C M i c k q' : istep (C, M) (EvSolo i (LNew c) k) q' → c ∉ C ∧ c ∉ echans (soup M).
Proof. inversion 1; subst; try (match goal with H : beta_lbl _ |- _ => destruct H as [Hb|Hb]; discriminate end); done. Qed.

Lemma slends_smap g σ : slends (smap g σ) = set_map g (slends σ).
Proof. destruct σ; simpl; rewrite ?fends_emap, ?set_map_union_L, ?set_map_singleton_L; done. Qed.

Lemma pkends_pkmap g k : pkends (pkmap g k) = set_map g (pkends k).
Proof. destruct k; simpl; rewrite ?set_map_union_L, ?set_map_singleton_L, ?set_map_empty; done. Qed.

Lemma set_map_ech_g g (X : gset cend) : dcomm g →
  (set_map ech (set_map g X : gset cend) : gset chan) = set_map (gch g) (set_map ech X : gset chan).
Proof.
  intros Hg. apply set_eq. intros c. rewrite !elem_of_map. split.
  - intros (o' & -> & Ho'). apply elem_of_map in Ho' as (o & -> & Ho). exists (ech o).
    split; [by apply ech_gch|by apply elem_of_map_2].
  - intros (c' & -> & Hc'). apply elem_of_map in Hc' as (o & -> & Ho). exists (g o).
    split; [symmetry; by apply ech_gch|by apply elem_of_map_2].
Qed.

Lemma evchans_evmap g ev : dcomm g → evchans (evmap g ev) = set_map (gch g) (evchans ev).
Proof.
  intros Hg. unfold evchans. destruct ev as [i α k|i j σ|i σ]; simpl; [|by rewrite slends_smap, set_map_ech_g..].
  rewrite pkends_pkmap, !set_map_union_L, set_map_ech_g by done. f_equal.
  destruct α as [| |c|v|σ]; simpl; [by rewrite ?set_map_empty..| |by rewrite fends_emap, set_map_ech_g|by rewrite slends_smap, set_map_ech_g].
  rewrite !set_map_union_L, !set_map_singleton_L. simpl. set_solver.
Qed.

Section back.
  Context (h : cend → cend) (Hh : dcomm h) (L : gset chan) (Hinj : cinj h L).

  Local Notation X := (lends_of L).

  Lemma X_dual o : o ∈ X → edual o ∈ X.
  Proof. rewrite !elem_of_lends_of, ech_edual. done. Qed.

  Lemma X_inj o o' : o ∈ X → o' ∈ X → h o = h o' → o = o'.
  Proof. rewrite !elem_of_lends_of. intros Ho Ho'. by apply (g_inj_end h Hh L). Qed.

  (** An end on an image channel is the image of an end of X. *)
  Lemma img_end o' : ech o' ∈ (set_map (gch h) L : gset chan) → ∃ o, o ∈ X ∧ h o = o'.
  Proof.
    intros (c & Ec & Hc)%elem_of_map. unfold gch in Ec. destruct (ech_eq _ _ Ec) as [E|E].
    - exists (EPos c). split; [by apply elem_of_lends_of|done].
    - exists (ENeg c). split; [by apply elem_of_lends_of|]. change (ENeg c) with (edual (EPos c)). rewrite Hh, E. apply edual_edual.
  Qed.

  (** L may be larger than the live channels, provided the image step
      creates no image of L. *)
  Theorem istep_cmap_back_gen C M ev' q'' :
    live (C, M) ⊆ L → evnew ev' ## set_map (gch h) L →
    istep (cmap h (C, M)) ev' q'' →
    ∃ h' ev q', istep (C, M) ev q' ∧ ev' = evmap h' ev ∧ q'' = cmap h' q' ∧ dcomm h' ∧
      (∀ o, ech o ∈ L → h' o = h o) ∧ cinj h' (L ∪ live q' ∪ evchans ev) ∧ live q' ⊆ L ∪ evchans ev.
  Proof.
    intros HL Hnew Hst.
    set (IL := set_map (gch h) L : gset chan).
    set (Y := evchans ev' ∖ IL).
    destruct (fresh_pull h Y L) as (kc & h' & Hk1 & Hk2 & Hk3 & Hk4 & Hk5).
    set (g := λ o, if decide (ech o ∈ Y) then lang.Syntax.cmap kc o else linv h X o).
    assert (dcomm g) as Hg.
    { intros o. unfold g. rewrite ech_edual. case_decide; [apply cmap_edual|].
      apply (linv_dcomm h X Hh X_dual X_inj). }
    assert (∀ o, o ∈ X → g (h o) = o) as Hgh.
    { intros o Ho. unfold g. rewrite decide_False.
      - exact (linv_left h X X_inj o Ho).
      - intros Hy. apply elem_of_difference in Hy as [_ Hy]. apply Hy. rewrite (ech_g h Hh).
        apply elem_of_map_2. by apply elem_of_lends_of. }
    assert (∀ o', ech o' ∈ IL ∨ ech o' ∈ Y → h' (g o') = o') as Hhg.
    { intros o' [Ho'|Ho'].
      - destruct (img_end o' Ho') as (o & Ho & <-). rewrite Hgh by done. apply Hk4. by apply elem_of_lends_of.
      - unfold g. rewrite decide_True by done. by apply Hk3. }
    assert (∀ c, c ∈ L → gch g (gch h c) = c) as Hgc.
    { intros c Hc. unfold gch at 2. rewrite <-(ech_g g Hg). rewrite Hgh; [done|by apply elem_of_lends_of]. }
    (* the image configuration is the renamed one *)
    assert (cmap g (cmap h (C, M)) = (C, M)) as Eid.
    { unfold cmap. simpl. f_equal.
      - apply set_eq. intros c. rewrite elem_of_map. split.
        + intros (c' & -> & Hc'). apply elem_of_map in Hc' as (c0 & -> & Hc0). rewrite Hgc; [done|].
          apply HL. unfold live. tss.
        + intros Hc. exists (gch h c). rewrite Hgc by (apply HL; unfold live; tss). split; [done|].
          by apply elem_of_map_2.
      - rewrite <-map_fmap_compose. rewrite <-(map_fmap_id M) at 2. apply map_fmap_ext. intros i e Hi. simpl.
        rewrite emap_emap, <-(emap_id e) at 1. rewrite emap_id. rewrite <-(emap_id e) at 2. apply emap_ext_on.
        intros o Ho. simpl. apply Hgh, elem_of_lends_of, HL. unfold live. apply elem_of_union_r, echans_lookup.
        exists i, e. split; [done|]. apply elem_of_fchans. eauto. }
    (* the live channels of the image *)
    assert (live (cmap h (C, M)) ⊆ IL) as HIL.
    { unfold live, cmap. simpl. intros c Hc. apply elem_of_union in Hc as [Hc|Hc].
      - apply elem_of_map in Hc as (c0 & -> & Hc0). apply elem_of_map_2. apply HL. unfold live. tss.
      - apply (echans_emap h Hh) in Hc as (c0 & -> & Hc0). apply elem_of_map_2. apply HL. unfold live. tss. }
    pose proof (istep_live _ _ _ Hst) as Hlive.
    (* g on the live channels of the image step *)
    assert (∀ c', c' ∈ IL → gch g c' ∈ L) as HgIL.
    { intros c' Hc'. apply elem_of_map in Hc' as (c & -> & Hc). by rewrite Hgc. }
    assert (∀ c', c' ∈ IL ∨ c' ∈ Y → gch h' (gch g c') = c') as Hgch.
    { intros c' Hc'. rewrite (gch_compose h' g c' (Hk5 Hh)). unfold gch. simpl. rewrite Hhg; [done|]. simpl. done. }
    assert (∀ c', c' ∈ Y → gch g c' = kc c') as HgY.
    { intros c' Hc'. unfold gch, g. simpl. by rewrite decide_True. }
    assert (evchans ev' ⊆ IL ∪ Y) as HevY.
    { intros c Hc. destruct (decide (c ∈ IL)); [tss | ]. apply elem_of_union_r, elem_of_difference. done. }
    (* the image step under g *)
    assert (istep (cmap g (cmap h (C, M))) (evmap g ev') (cmap g q'')) as Hst'.
    { destruct (cmap h (C, M)) as [C0 M0] eqn:E0. apply (istep_cmap g Hg C0 M0 ev' q''); [| |done].
      - intros c1 c2 Hc1 Hc2 Eg.
        assert (c1 ∈ IL ∪ Y ∧ c2 ∈ IL ∪ Y) as [H1 H2].
        { assert (live (C0, M0) ⊆ IL) as H0 by exact HIL. unfold live in H0. simpl in H0.
          assert (evnew ev' ⊆ evchans ev') as Hn.
          { destruct ev' as [? [| |c| |] ?| |]; simpl; try tss. }
          tss. }
        rewrite <-(Hgch c1), <-(Hgch c2), Eg by tss. done.
      - intros i c k ->. assert (c ∈ Y) as Hc.
        { apply elem_of_difference. split.
          - unfold evchans. simpl. rewrite !set_map_union_L, !set_map_singleton_L. tss.
          - intros Hc. apply (Hnew c); [simpl; tss|exact Hc]. }
        unfold gpol, gch, g. simpl. rewrite !decide_True by done. done. }
    rewrite Eid in Hst'.
    exists h', (evmap g ev'), (cmap g q''). split_and!.
    - done.
    - rewrite evmap_compose by (by apply Hk5). rewrite <-(evmap_id ev') at 1. apply evmap_ext_on.
      intros o Ho. symmetry. apply Hhg. assert (ech o ∈ evchans ev') as Hc by (unfold evchans; by apply elem_of_map_2).
      apply HevY in Hc. tss.
    - destruct q'' as [C'' M'']. unfold cmap. simpl. f_equal.
      + apply set_eq. intros c. rewrite elem_of_map. split.
        * intros Hc. exists (gch g c). assert (c ∈ live (C'', M'')) as Hl by (unfold live; tss).
          apply Hlive in Hl. rewrite Hgch by tss. split; [done|]. by apply elem_of_map_2.
        * intros (c' & -> & Hc'). apply elem_of_map in Hc' as (c0 & -> & Hc0). rewrite Hgch; [done|].
          assert (c0 ∈ live (C'', M'')) as Hl by (unfold live; tss). apply Hlive in Hl. tss.
      + rewrite <-map_fmap_compose. rewrite <-(map_fmap_id M'') at 1. apply map_fmap_ext. intros i e Hi. simpl.
        rewrite emap_emap, <-(emap_id e) at 1. apply emap_ext_on. intros o Ho. simpl. symmetry. apply Hhg.
        assert (ech o ∈ live (C'', M'')) as Hl.
        { unfold live. apply elem_of_union_r, echans_lookup. exists i, e. split; [done|]. apply elem_of_fchans. eauto. }
        apply Hlive in Hl. tss.
    - by apply Hk5.
    - done.
    - assert (∀ c, c ∈ L ∪ live (cmap g q'') ∪ evchans (evmap g ev') → ∃ c', c' ∈ IL ∪ Y ∧ c = gch g c') as Hpre.
      { intros c Hc. apply elem_of_union in Hc as [Hc|Hc].
        2:{ rewrite (evchans_evmap g ev' Hg) in Hc. apply elem_of_map in Hc as (c' & -> & Hc'). exists c'.
            split; [by apply HevY|done]. }
        apply elem_of_union in Hc as [Hc|Hc].
        - exists (gch h c). rewrite Hgc by done. split; [|done]. apply elem_of_union_l. by apply elem_of_map_2.
        - rewrite (live_cmap g q'' Hg) in Hc. apply elem_of_map in Hc as (c' & -> & Hc'). exists c'.
          split; [|done]. apply Hlive in Hc'. tss. }
      intros c1 c2 Hc1 Hc2 E. destruct (Hpre c1 Hc1) as (c1' & H1 & ->). destruct (Hpre c2 Hc2) as (c2' & H2 & ->).
      apply elem_of_union in H1, H2. by rewrite <-(Hgch c1' H1), <-(Hgch c2' H2), E.
    - intros c Hc. apply (istep_live _ _ _ Hst') in Hc. tss.
  Qed.

  Theorem istep_cmap_back C M ev' q'' :
    live (C, M) = L →
    istep (cmap h (C, M)) ev' q'' →
    ∃ h' ev q', istep (C, M) ev q' ∧ ev' = evmap h' ev ∧ q'' = cmap h' q' ∧ dcomm h' ∧
      (∀ o, ech o ∈ L → h' o = h o) ∧ cinj h' (L ∪ live q' ∪ evchans ev) ∧ live q' ⊆ L ∪ evchans ev.
  Proof.
    intros HLe Hst. apply istep_cmap_back_gen; [by rewrite HLe| |done].
    destruct ev' as [i [| |c| |] k| |]; simpl; try apply disjoint_empty_l.
    destruct (cmap h (C, M)) as [C0 M0] eqn:E0. destruct (istep_new_fresh' C0 M0 i c k q'' Hst) as [H1 H2].
    rewrite <-HLe, <-(live_cmap h (C, M) Hh), E0. unfold live. simpl. tss.
  Qed.
End back.

(** ** A thread step of a renamed term, pulled back *)

Lemma tstep_pull g e α x :
  tstep (emap g e) α x → (∀ o, o ∈ lnew α → g o = o) →
  ∃ α0 e0, tstep e α0 e0 ∧ α = lmap g α0 ∧ x = emap g e0 ∧ lnew α0 = lnew α.
Proof.
  intros H Hfix. destruct (tstep_emap_act g e α x H) as (a & Ha & Ho).
  assert (∀ α0, offers a α0 → lnew_ok g α0 → α = lmap g α0 → lnew α0 = lnew α →
    ∃ α0 e0, tstep e α0 e0 ∧ α = lmap g α0 ∧ x = emap g e0 ∧ lnew α0 = lnew α) as Hfin.
  { intros α0 H1 H2 Eα Hn. destruct (act_offer e a α0 Ha H1) as [e0 He0]. exists α0, e0. split_and!; [done|done| |done].
    eapply tstep_det; [exact H|]. rewrite Eα. by apply tstep_emap. }
  destruct a as [| | |v|o|o v|o|o1 o2|o i|o]; simpl in Ho;
    destruct α as [| |c|w|[o' w|o' w|o'|o' i'|o' i'|os]]; try done.
  - by apply (Hfin LBeta).
  - by apply (Hfin LForce).
  - assert (g (EPos c) = EPos c ∧ g (ENeg c) = ENeg c) as [Hp Hn] by (split; apply Hfix; simpl; set_solver).
    apply (Hfin (LNew c)); [done|..|done].
    + unfold lnew_ok, gpol, gch. rewrite Hp, Hn. done.
    + simpl. unfold gch. by rewrite Hp.
  - subst. by apply (Hfin (LSpawn v)).
  - destruct Ho as [<- Hv]. apply (Hfin (LSess (SRecv o w))); [done|done| |done]. simpl. f_equal. f_equal.
    rewrite <-(emap_id w) at 1. apply emap_ext_on. intros o0 Ho0. symmetry. by apply Hfix.
  - destruct Ho as [<- <-]. by apply (Hfin (LSess (SSend o v))).
  - subst. by apply (Hfin (LSess (SClose o))).
  - subst. apply (Hfin (LSess (SLink ({[o1]} ∪ {[o2]})))); [done|done| |done]. simpl. f_equal. f_equal.
    by rewrite set_map_union_L, !set_map_singleton_L.
  - destruct Ho as [<- <-]. by apply (Hfin (LSess (SSel o i))).
  - subst. by apply (Hfin (LSess (SBra o i'))).
Qed.

(** ** Steps pulled back along a fusion

    A fusion φ moves the ends of the channels of D onto ends of channels
    outside D and outside the restricted channels C0, and is the identity
    elsewhere. A step of the fused threads is the image of a step of the
    threads, or a sync on a fused pair, which the threads take as two
    offers ([istep_fuse_back]). *)

Definition fsync (φ : cend → cend) (σ σ' : slabel) : Prop :=
  (∃ o p v, σ = SSend o v ∧ σ' = SRecv p v ∧ p ≠ edual o ∧ φ p = edual (φ o)) ∨
  (∃ o p b, σ = SSel o b ∧ σ' = SBra p b ∧ p ≠ edual o ∧ φ p = edual (φ o)).

(** The fused channels Di of an inert part: their ends may land on any
    channel, a restricted one included, and no redex of the defused
    threads mentions them ([ract]). The other fused channels land outside
    D and C0. *)
Definition fsub (Di : gset chan) (ev : event) (φ φ' : cend → cend) : Prop :=
  dcomm φ' ∧ (∀ o, ech o ∉ Di → φ' o = φ o) ∧ (ev_nolinkx ev → φ' = φ) ∧ (∀ o, o ∈ evends ev → φ' o = φ o).

Section fuse.
  Context (φ : cend → cend) (D C0 Di : gset chan) (Hφ : dcomm φ)
    (Hid : ∀ o, ech o ∉ D → φ o = o)
    (Himg : ∀ o, ech o ∈ D → ech o ∉ Di → ech (φ o) ∉ C0 ∧ ech (φ o) ∉ D) (HD : D ## C0) (HDi : Di ⊆ D).

  Lemma fsub_refl ev : fsub Di ev φ φ.
  Proof. by split. Qed.

  Lemma fix_C0 o : ech o ∉ Di → ech (φ o) ∈ C0 → φ o = o.
  Proof. intros Hi H. apply Hid. intros Ho. by destruct (Himg o Ho Hi) as [H1 _]. Qed.

  Lemma fix_C0' o : ech o ∈ C0 → φ o = o.
  Proof. intros H. apply Hid. set_solver. Qed.

  Lemma fused_out o p : ech o ∉ Di → ech p ∉ Di → p ≠ edual o → φ p = edual (φ o) → ech o ∉ C0 ∧ ech p ∉ C0.
  Proof.
    intros Io Ip Hne E. destruct (decide (ech o ∈ D)) as [Do|Do]; destruct (decide (ech p ∈ D)) as [Dp|Dp].
    - set_solver.
    - split; [set_solver|]. rewrite <-(Hid p Dp), E, ech_edual. by destruct (Himg o Do Io).
    - split; [|set_solver]. rewrite <-(Hid o Do), <-(ech_edual (φ o)), <-E. by destruct (Himg p Dp Ip).
    - exfalso. apply Hne. rewrite <-(Hid p Dp), E, (Hid o Do). done.
  Qed.

  Lemma lookup_emap (M0 : gmap nat expr) i e' : (emap φ <$> M0) !! i = Some e' → ∃ e, M0 !! i = Some e ∧ e' = emap φ e.
  Proof. intros H. apply lookup_fmap_Some in H as (e & <- & H). eauto. Qed.

  Lemma recv_pull f o' v y : tstep (emap φ f) (LSess (SRecv o' v)) y → ∀ v0, emap φ v0 = v →
    ∃ p f0, φ p = o' ∧ tstep f (LSess (SRecv p v0)) f0 ∧ y = emap φ f0.
  Proof.
    intros Hf v0 Ev. destruct (tstep_emap_act φ f _ y Hf) as (a & Ha & Ho).
    destruct a; simpl in Ho; try done. destruct Ho as [<- Hv]. subst v. rewrite is_val_emap in Hv.
    destruct (act_offer f (ARecv o) (LSess (SRecv o v0)) Ha (conj eq_refl Hv)) as [f0 Hf0].
    exists o, f0. split_and!; [done|done|]. eapply tstep_det; [exact Hf|]. by apply (tstep_emap φ _ (LSess (SRecv o v0))).
  Qed.

  Lemma bra_pull f o' b y : tstep (emap φ f) (LSess (SBra o' b)) y →
    ∃ p f0, φ p = o' ∧ tstep f (LSess (SBra p b)) f0 ∧ y = emap φ f0.
  Proof.
    intros Hf. destruct (tstep_emap_act φ f _ y Hf) as (a & Ha & Ho).
    destruct a; simpl in Ho; try done. subst o'.
    destruct (act_offer f (ABra o) (LSess (SBra o b)) Ha eq_refl) as [f0 Hf0].
    exists o, f0. split_and!; [done|done|]. eapply tstep_det; [exact Hf|]. by apply (tstep_emap φ _ (LSess (SBra o b))).
  Qed.

  Lemma close_pull f o' y : tstep (emap φ f) (LSess (SClose o')) y →
    ∃ p f0, φ p = o' ∧ tstep f (LSess (SClose p)) f0 ∧ y = emap φ f0.
  Proof.
    intros Hf. destruct (tstep_emap_act φ f _ y Hf) as (a & Ha & Ho).
    destruct a; simpl in Ho; try done. subst o'.
    destruct (act_offer f (AClose o) (LSess (SClose o)) Ha eq_refl) as [f0 Hf0].
    exists o, f0. split_and!; [done|done|]. eapply tstep_det; [exact Hf|]. by apply (tstep_emap φ _ (LSess (SClose o))).
  Qed.

  Lemma sess_pull e σ x : tstep (emap φ e) (LSess σ) x → (∀ o, o ∈ lnew (LSess σ) → φ o = o) →
    ∃ σ0 e0, tstep e (LSess σ0) e0 ∧ σ = smap φ σ0 ∧ x = emap φ e0.
  Proof.
    intros Hs Hfix. destruct (tstep_pull φ e _ x Hs Hfix) as (α0 & e0 & Hs0 & Eα & -> & _).
    destruct α0 as [| | | |σ0]; simpl in Eα; try discriminate. injection Eα as ->. eauto.
  Qed.

  Lemma sess_pull' e σ x : tstep (emap φ e) (LSess σ) x → (∀ o, o ∈ lnew (LSess σ) → φ o = o) →
    ∃ σ0 e0, tstep e (LSess σ0) e0 ∧ σ = smap φ σ0 ∧ x = emap φ e0 ∧ lnew (LSess σ0) = lnew (LSess σ).
  Proof.
    intros Hs Hfix. destruct (tstep_pull φ e _ x Hs Hfix) as (α0 & e0 & Hs0 & Eα & -> & Hn).
    destruct α0 as [| | | |σ0]; simpl in Eα; try discriminate. injection Eα as Eσ.
    exists σ0, e0. split_and!; [done|done|done|]. rewrite Hn. by rewrite Eσ.
  Qed.

  Theorem istep_fuse_back M0 ev q :
    D ## evchans ev →
    (∀ i e σ e', i ∈ ev_parts ev → M0 !! i = Some e → tstep e (LSess σ) e' →
       subjs σ ## Di ∧ (subjs σ ## C0 → sentc σ ## Di)) →
    istep (C0, emap φ <$> M0) ev q →
    (∃ ev0 q0 φ', istep (C0, M0) ev0 q0 ∧ ev = evmap φ ev0 ∧ q = (q0.1, emap φ' <$> q0.2) ∧
       fsub Di ev0 φ φ' ∧ ∀ i o v0, ev0 = EvOffer i (SRecv o v0) → ∀ u, u ∈ fends v0 → ech u ∉ D) ∨
    (∃ i j σ σ' q1 q2, ev = EvSync i j (smap φ σ) ∧ fsync φ σ σ' ∧ istep (C0, M0) (EvOffer i σ) q1 ∧
       istep q1 (EvOffer j σ') q2 ∧ q = (C0, emap φ <$> q2.2) ∧ sentc σ ## Di).
  Proof.
    intros Hev Hact Hst.
    assert (∀ i e σ e', i ∈ ev_parts ev → M0 !! i = Some e → tstep e (LSess σ) e' → ∀ o, o ∈ sends σ → ech o ∉ Di) as Hsd.
    { intros i0 e0 σ0 e0' H0 H1 H2 o Ho Hd. apply (proj1 (Hact i0 e0 σ0 e0' H0 H1 H2) (ech o)); [|done].
      rewrite subjs_sends'. by apply elem_of_map_2. }
    assert (∀ o, o ∈ evends ev → φ o = o) as Hfix.
    { intros o Ho. apply Hid. intros HoD. assert (ech o ∈ evchans ev) by (unfold evchans; by apply elem_of_map_2). set_solver. }
    inversion Hst as [C M i α e' x HM Hs Hb | C M i e' c x HM Hs Hc1 Hc2 | C M i j e' v x HM Hs Hj
      | C M i j o' v e' x f' y Hij HMi HMj Hs Hf | C M i j o' e' x f' y Hij HMi HMj Hs Hf Ho
      | C M i j o' b e' x f' y Hij HMi HMj Hs Hf | C M i e' o1 o2 x HM Hs Ho | C M i e' σ x HM Hs Ho]; subst.
    - (* beta *)
      apply lookup_emap in HM as (e & HM0 & ->).
      destruct (tstep_pull φ e α x Hs) as (α0 & e0 & Hs0 & -> & -> & _).
      { intros o. destruct Hb as [-> | ->]; simpl; set_solver. }
      left. exists (EvSolo i α0 PickNone), (C0, <[i := e0]> M0), φ. split_and!.
      + apply p_act_beta with e; [done|done|]. destruct α0; destruct Hb as [Hb|Hb]; simpl in Hb; try discriminate; red; auto.
      + done.
      + simpl. by rewrite fmap_insert.
      + apply fsub_refl.
      + by intros ? ? ? [=].
    - (* new *)
      apply lookup_emap in HM as (e & HM0 & ->).
      destruct (tstep_pull φ e (LNew c) x Hs) as (α0 & e0 & Hs0 & Eα & -> & Hn).
      { intros o Ho. apply Hfix. simpl. set_solver. }
      destruct α0 as [| |c0| |]; simpl in Eα; try discriminate. simpl in Hn.
      assert (c0 = c) as ->.
      { assert (EPos c0 ∈ ({[EPos c]} ∪ {[ENeg c]} : gset cend)) as H by (rewrite <-Hn; set_solver).
        apply elem_of_union in H as [H|H]; apply elem_of_singleton in H; congruence. }
      left. exists (EvSolo i (LNew c) PickNone), (C0 ∪ {[c]}, <[i := e0]> M0), φ. split_and!.
      + apply p_act_new with e; [done|done|done|]. intros Hc. apply Hc2.
        apply echans_lookup in Hc as (k & f & Hk & Hcf). apply elem_of_fchans in Hcf as (o & Ho & <-).
        apply echans_lookup. exists k, (emap φ f). split; [by rewrite lookup_fmap, Hk|].
        apply elem_of_fchans. exists (φ o). rewrite fends_emap. split; [by apply elem_of_map_2|].
        rewrite (Hid o); [done|]. intros HoD. assert (ech o ∈ evchans (EvSolo i (LNew (ech o)) PickNone)) as Hin.
        { unfold evchans. simpl. apply elem_of_map. exists (EPos (ech o)). split; [done|set_solver]. }
        set_solver.
      + simpl. unfold gch. rewrite (Hfix (EPos c)); [done|simpl; set_solver].
      + simpl. by rewrite fmap_insert.
      + apply fsub_refl.
      + by intros ? ? ? [=].
    - (* spawn *)
      apply lookup_emap in HM as (e & HM0 & ->).
      destruct (tstep_pull φ e (LSpawn v) x Hs) as (α0 & e0 & Hs0 & Eα & -> & _).
      { intros o Ho. simpl in Ho. set_solver. }
      destruct α0 as [| | |v0|]; simpl in Eα; try discriminate. injection Eα as ->.
      left. exists (EvSolo i (LSpawn v0) (PickChild j)), (C0, <[j := App v0 EUnit]> (<[i := e0]> M0)), φ. split_and!.
      + apply p_act_spawn with e; [done|done|]. rewrite lookup_fmap in Hj. by destruct (M0 !! j).
      + done.
      + simpl. by rewrite !fmap_insert.
      + apply fsub_refl.
      + by intros ? ? ? [=].
    - (* message *)
      apply lookup_emap in HMi as (e & HMi0 & ->). apply lookup_emap in HMj as (f & HMj0 & ->).
      destruct (sess_pull e _ x Hs) as (σ0 & e0 & Hs0 & Eσ & ->); [simpl; set_solver|].
      destruct σ0 as [o v0| | | | |]; simpl in Eσ; try discriminate. injection Eσ as -> ->.
      destruct (recv_pull f _ _ y Hf v0 eq_refl) as (p & f0 & Ep & Hf0 & ->).
      destruct (decide (p = edual o)) as [->|Hne].
      + left. exists (EvSync i j (SSend o v0)), (C0, <[j := f0]> (<[i := e0]> M0)), φ. split_and!.
        * by apply p_act_msg with e f.
        * done.
        * simpl. by rewrite !fmap_insert.
        * apply fsub_refl.
        * by intros ? ? ? [=].
      + right. destruct (fused_out o p (Hsd i _ _ _ ltac:(simpl; set_solver) HMi0 Hs0 o ltac:(simpl; set_solver)) (Hsd j _ _ _ ltac:(simpl; set_solver) HMj0 Hf0 p ltac:(simpl; set_solver)) Hne Ep) as [Ho Hp].
        exists i, j, (SSend o v0), (SRecv p v0), (C0 ∖ fchans v0, <[i := e0]> M0),
          (C0 ∖ fchans v0 ∖ ∅, <[j := f0]> (<[i := e0]> M0)). split_and!.
        * done.
        * left. by exists o, p, v0.
        * apply p_act_session with e; [done|done|simpl; set_solver].
        * apply (p_act_session _ _ j f (SRecv p v0) f0); [by rewrite lookup_insert_ne|done|simpl; set_solver].
        * simpl. by rewrite !fmap_insert.
        * exact (proj2 (Hact i e _ _ ltac:(simpl; set_solver) HMi0 Hs0) ltac:(simpl; set_solver)).
    - (* close *)
      apply lookup_emap in HMi as (e & HMi0 & ->). apply lookup_emap in HMj as (f & HMj0 & ->).
      destruct (sess_pull e _ x Hs) as (σ0 & e0 & Hs0 & Eσ & ->); [simpl; set_solver|].
      destruct σ0 as [| |o| | |]; simpl in Eσ; try discriminate. injection Eσ as ->.
      pose proof (fix_C0 o (Hsd i _ _ _ ltac:(simpl; set_solver) HMi0 Hs0 o ltac:(simpl; set_solver)) Ho) as Eo. rewrite Eo in *.
      destruct (close_pull f _ y Hf) as (p & f0 & Ep & Hf0 & ->).
      assert (p = edual o) as ->.
      { assert (φ p = p) as Hp by (apply fix_C0; [exact (Hsd j _ _ _ ltac:(simpl; set_solver) HMj0 Hf0 p ltac:(simpl; set_solver))|by rewrite Ep, ech_edual]).
        by rewrite <-Hp. }
      left. exists (EvSync i j (SClose o)), (C0 ∖ {[ech o]}, <[j := f0]> (<[i := e0]> M0)), φ. split_and!.
      * by apply p_act_close with e f.
      * simpl. by rewrite Eo.
      * simpl. by rewrite !fmap_insert.
      * apply fsub_refl.
      * by intros ? ? ? [=].
    - (* choice *)
      apply lookup_emap in HMi as (e & HMi0 & ->). apply lookup_emap in HMj as (f & HMj0 & ->).
      destruct (sess_pull e _ x Hs) as (σ0 & e0 & Hs0 & Eσ & ->); [simpl; set_solver|].
      destruct σ0 as [| | |o b0| |]; simpl in Eσ; try discriminate. injection Eσ as -> ->.
      destruct (bra_pull f _ _ y Hf) as (p & f0 & Ep & Hf0 & ->).
      destruct (decide (p = edual o)) as [->|Hne].
      + left. exists (EvSync i j (SSel o b0)), (C0, <[j := f0]> (<[i := e0]> M0)), φ. split_and!.
        * by apply p_act_choice with e f.
        * done.
        * simpl. by rewrite !fmap_insert.
        * apply fsub_refl.
        * by intros ? ? ? [=].
      + right. destruct (fused_out o p (Hsd i _ _ _ ltac:(simpl; set_solver) HMi0 Hs0 o ltac:(simpl; set_solver)) (Hsd j _ _ _ ltac:(simpl; set_solver) HMj0 Hf0 p ltac:(simpl; set_solver)) Hne Ep) as [Ho Hp].
        exists i, j, (SSel o b0), (SBra p b0), (C0 ∖ ∅, <[i := e0]> M0),
          (C0 ∖ ∅ ∖ ∅, <[j := f0]> (<[i := e0]> M0)). split_and!.
        * done.
        * right. by exists o, p, b0.
        * apply p_act_session with e; [done|done|simpl; set_solver].
        * apply (p_act_session _ _ j f (SBra p b0) f0); [by rewrite lookup_insert_ne|done|simpl; set_solver].
        * simpl. rewrite !fmap_insert. done.
        * simpl. apply disjoint_empty_l.
    - (* link *)
      apply lookup_emap in HM as (e & HM0 & ->).
      destruct (tstep_emap_act φ e _ x Hs) as (a & Ha & Hoff).
      destruct a as [| | | | | |o|a1 a2| |]; simpl in Hoff; try done.
      destruct (act_offer e (ALink a1 a2) (LSess (SLink ({[a1]} ∪ {[a2]}))) Ha eq_refl) as [ea0 Hea0].
      assert (ech a1 ∉ Di ∧ ech a2 ∉ Di) as [Ia1 Ia2].
      { split; apply (Hsd i _ _ _ ltac:(simpl; set_solver) HM0 Hea0); simpl; set_solver. }
      assert (∃ b2, ({[a1]} ∪ {[a2]} : gset cend) = {[o1]} ∪ {[b2]} ∧ φ b2 = o2) as (b2 & Eb & Eb2).
      { assert (o1 ∈ ({[φ a1]} ∪ {[φ a2]} : gset cend)) as H1 by (rewrite <-Hoff; set_solver).
        assert (o2 ∈ ({[φ a1]} ∪ {[φ a2]} : gset cend)) as H2 by (rewrite <-Hoff; set_solver).
        assert (φ a1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H3 by (rewrite Hoff; set_solver).
        assert (φ a2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as H4 by (rewrite Hoff; set_solver).
        apply elem_of_union in H1 as [H1|H1]; apply elem_of_singleton in H1.
        - assert (a1 = o1) as -> by (rewrite <-(fix_C0 a1); [done|done|]; by rewrite <-H1).
          exists a2. split; [done|].
          apply elem_of_union in H4 as [H4|H4]; apply elem_of_singleton in H4; [|done].
          apply elem_of_union in H2 as [H2|H2]; apply elem_of_singleton in H2; congruence.
        - assert (a2 = o1) as -> by (rewrite <-(fix_C0 a2); [done|done|]; by rewrite <-H1).
          exists a1. split; [set_solver|].
          apply elem_of_union in H3 as [H3|H3]; apply elem_of_singleton in H3; [|done].
          apply elem_of_union in H2 as [H2|H2]; apply elem_of_singleton in H2; congruence. }
      assert (φ o1 = o1) as E1 by (apply fix_C0'; set_solver).
      assert (ech b2 ∉ Di) as Ib2.
      { assert (b2 ∈ ({[a1]} ∪ {[a2]} : gset cend)) as Hb2 by (rewrite Eb; set_solver).
        apply elem_of_union in Hb2 as [Hb2|Hb2]; apply elem_of_singleton in Hb2 as ->; done. }
      assert (ech o1 ∉ Di) as Io1 by set_solver.
      destruct (act_offer e (ALink a1 a2) (LSess (SLink ({[o1]} ∪ {[b2]}))) Ha ltac:(simpl; by rewrite Eb)) as [e0 Hs0].
      assert (x = emap φ e0) as ->.
      { eapply tstep_det; [exact Hs|]. pose proof (tstep_emap φ e _ e0 Hs0 I) as H. simpl in H.
        rewrite set_map_union_L, !set_map_singleton_L, E1, Eb2 in H. exact H. }
      set (φ' := λ o, if decide (ech o ∈ Di) then csub o1 o2 (φ o) else φ o).
      assert (fsub Di (EvSolo i (LSess (SLink ({[o1]} ∪ {[b2]}))) (PickLink o1 b2)) φ φ') as Hφ'.
      { split_and!.
        - intros o. unfold φ'. rewrite ech_edual. case_decide; [|done]. by rewrite Hφ, (csub_dcomm_all o1 o2).
        - intros o Ho'. unfold φ'. by rewrite decide_False.
        - intros Hn. exfalso. exact (Hn i _ o1 b2 eq_refl).
        - intros o Ho'. unfold φ'. rewrite decide_False; [done|]. simpl in Ho'.
          assert (o = o1 ∨ o = b2) as [-> | ->] by set_solver; done. }
      left. exists (EvSolo i (LSess (SLink ({[o1]} ∪ {[b2]}))) (PickLink o1 b2)),
        (C0 ∖ {[ech o1]}, emap (csub o1 b2) <$> <[i := e0]> M0), φ'. split_and!.
      + by apply p_act_link with e.
      + simpl. by rewrite set_map_union_L, !set_map_singleton_L, E1, Eb2.
      + simpl. f_equal. rewrite <-fmap_insert, <-!map_fmap_compose. apply map_fmap_ext. intros k y Hy. simpl.
        rewrite !emap_emap. apply emap_ext_on. intros o Hoy. simpl. symmetry.
        destruct (decide (ech o ∈ Di)) as [Io|Io].
        * assert (ech o ≠ ech o1) as Hne by (intros E; apply (HD (ech o)); [by apply HDi|by rewrite E]).
          rewrite (csub_ne o1 b2 o Hne). unfold φ'. by rewrite decide_True.
        * assert (ech (csub o1 b2 o) ∉ Di) as Ic.
          { destruct (csub_cases o1 b2 o) as [(_ & ->)|[(_ & ->)|(_ & _ & ->)]]; [done|by rewrite ech_edual|done]. }
          unfold φ'. rewrite decide_False by done.
          rewrite <-E1 at 2. rewrite <-Eb2. apply (csub_comm φ Hφ).
          -- intros E. rewrite Hφ, E1 in E. rewrite <-(fix_C0 o); [done|done|]. rewrite E, ech_edual. set_solver.
          -- intros E. rewrite E1 in E. rewrite <-(fix_C0 o); [done|done|]. rewrite E. set_solver.
      + done.
      + by intros ? ? ? [=].
    - (* offer *)
      apply lookup_emap in HM as (e & HM0 & ->).
      destruct (sess_pull' e σ x Hs) as (σ0 & e0 & Hs0 & -> & -> & Hln).
      { intros o Ho'. apply Hfix. destruct σ; simpl in *; set_solver. }
      assert (subjs σ0 ## C0) as Hsub.
      { rewrite subjs_sends'. intros c Hc HcC. apply elem_of_map in Hc as (o0 & -> & Ho0).
        apply (Ho (ech o0)); [|done]. rewrite subjs_sends', sends_smap. apply elem_of_map.
        exists (φ o0). rewrite (fix_C0' o0 HcC). split; [done|]. apply elem_of_map. exists o0.
        by rewrite (fix_C0' o0 HcC). }
      pose proof (proj2 (Hact i e σ0 e0 ltac:(simpl; set_solver) HM0 Hs0) Hsub) as Hsent.
      left. exists (EvOffer i σ0), (C0 ∖ sentc σ0, <[i := e0]> M0), φ. split_and!.
      + by apply p_act_session with e.
      + done.
      + simpl. rewrite fmap_insert. f_equal. destruct σ0 as [o0 v0| | | | |]; simpl; [|done..].
        apply set_eq. intros c. rewrite !elem_of_difference, !elem_of_fchans, fends_emap. split.
        * intros [HcC Hn]. split; [done|]. intros (o & Ho1 & <-). apply Hn. exists o.
          split; [|done]. apply elem_of_map. exists o. split; [by rewrite (fix_C0' o HcC)|done].
        * intros [HcC Hn]. split; [done|]. intros (o & Ho1 & <-). apply elem_of_map in Ho1 as (o2 & -> & Ho2).
          apply Hn. exists o2. rewrite (fix_C0 o2); [done| |done]. simpl in Hsent.
          intros Hi. apply (Hsent (ech o2)); [|done]. apply elem_of_fchans. by exists o2.
      + apply fsub_refl.
      + intros i' o' v0' [= _ ->] u Hu HuD. simpl in Hln. rewrite fends_emap in Hln.
        assert (u ∈ fends (emap φ v0')) as Hu' by (rewrite fends_emap, <-Hln; done).
        apply (Hev (ech u)); [done|]. unfold evchans, evends. simpl. apply elem_of_map_2. set_solver.
  Qed.
End fuse.

(** ** Renaming the auxiliary channels of a fusion

    The channels D of a fusion are names of the defused configuration
    only, so they can be moved away from any finite set X: a renaming r
    sends D to fresh channels D', and the fusion φ' on D' agrees with φ
    after r ([fuse_rename]). *)

Lemma fuse_rename (φ : cend → cend) (D C0 L X : gset chan) :
  dcomm φ → (∀ o, ech o ∉ D → φ o = o) → (∀ o, ech o ∈ D → ech (φ o) ∉ C0 ∧ ech (φ o) ∉ D) → D ## C0 →
  ∃ (r φ' : cend → cend) (D' : gset chan),
    D' ## X ∧ D' ## L ∧ D' ## D ∧ dcomm r ∧ cinj r (L ∪ D) ∧ (∀ o, ech o ∉ D → r o = o) ∧
    (∀ o, ech o ∈ D → ech (r o) ∈ D') ∧
    dcomm φ' ∧ (∀ o, ech o ∉ D' → φ' o = o) ∧ (∀ o, ech o ∈ D' → ech (φ' o) ∉ C0 ∧ ech (φ' o) ∉ D') ∧
    D' ## C0 ∧ (∀ o, ech o ∈ L ∪ D → φ' (r o) = φ o).
Proof.
  intros Hφ Hid Himg HD.
  set (IMG := set_map (λ c, ech (φ (EPos c))) D : gset chan).
  set (X' := X ∪ L ∪ D ∪ C0 ∪ IMG).
  destruct (fresh_pull id D X') as (kc & h' & Hk1 & Hk2 & Hk3 & Hk4 & Hk5).
  assert (dcomm h') as Hh' by (apply Hk5; intros o; done).
  set (D' := set_map kc D : gset chan).
  assert (∀ c, c ∈ D' → c ∉ X') as HD'.
  { intros c (c0 & -> & Hc0)%elem_of_map. by apply Hk1. }
  assert (∀ o, ech o ∈ D' → ∃ o0, ech o0 ∈ D ∧ o = lang.Syntax.cmap kc o0) as Hpre.
  { intros o Ho. apply elem_of_map in Ho as (c0 & Ec & Hc0).
    destruct o as [c|c]; simpl in Ec; subst c; [exists (EPos c0)|exists (ENeg c0)]; done. }
  assert (∀ o, ech o ∈ D → ech (φ o) ∈ IMG) as HIMG.
  { intros o Ho. apply elem_of_map. exists (ech o). split; [|done].
    destruct o as [c|c]; [done|]. simpl. change (ENeg c) with (edual (EPos c)). by rewrite Hφ, ech_edual. }
  set (r := λ o, if decide (ech o ∈ D) then lang.Syntax.cmap kc o else o).
  set (φ' := λ o, if decide (ech o ∈ D') then φ (h' o) else o).
  assert (∀ o, ech o ∈ D → r o = lang.Syntax.cmap kc o) as Er1 by (intros o Ho; unfold r; by rewrite decide_True).
  assert (∀ o, ech o ∉ D → r o = o) as Er2 by (intros o Ho; unfold r; by rewrite decide_False).
  assert (∀ o, ech o ∈ D' → φ' o = φ (h' o)) as Ep1 by (intros o Ho; unfold φ'; by rewrite decide_True).
  assert (∀ o, ech o ∉ D' → φ' o = o) as Ep2 by (intros o Ho; unfold φ'; by rewrite decide_False).
  exists r, φ', D'.
  split_and!.
  - intros c Hc Hc'. apply (HD' c Hc). unfold X'. set_solver.
  - intros c Hc Hc'. apply (HD' c Hc). unfold X'. set_solver.
  - intros c Hc Hc'. apply (HD' c Hc). unfold X'. set_solver.
  - intros o. unfold r, φ'. simpl. rewrite ech_edual. case_decide; [apply cmap_edual|done].
  - intros c1 c2 H1 H2. unfold gch, r. simpl. case_decide as E1; case_decide as E2; simpl.
    + by apply Hk2.
    + intros E. exfalso. apply (Hk1 c1 E1). rewrite E. unfold X'. set_solver.
    + intros E. exfalso. apply (Hk1 c2 E2). rewrite <-E. unfold X'. set_solver.
    + done.
  - intros o Ho. unfold r, φ'. simpl. by rewrite decide_False.
  - intros o Ho. unfold r, φ'. simpl. case_decide; [|done]. destruct o; simpl in *; by apply elem_of_map_2.
  - intros o. unfold r, φ'. simpl. rewrite ech_edual. case_decide; [by rewrite Hh', Hφ|done].
  - intros o Ho. unfold r, φ'. simpl. by rewrite decide_False.
  - intros o Ho. unfold r, φ'. simpl. rewrite decide_True by done. destruct (Hpre o Ho) as (o0 & Ho0 & ->).
    rewrite Hk3 by done. split; [by apply Himg|]. intros Hin. apply (HD' _ Hin). unfold X'.
    pose proof (HIMG o0 Ho0). set_solver.
  - intros c Hc Hc'. apply (HD' c Hc). unfold X'. set_solver.
  - intros o Ho. destruct (decide (ech o ∈ D)) as [E|E].
    + rewrite (Er1 o E). rewrite Ep1; [by rewrite Hk3|]. rewrite ech_cmap. by apply elem_of_map_2.
    + rewrite (Er2 o E). rewrite Ep2; [by rewrite Hid|]. intros Hin. apply (HD' _ Hin). unfold X'. set_solver.
Qed.
