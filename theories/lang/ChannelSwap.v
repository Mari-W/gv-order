(** * Channel renamings in the semantics (stage S1)

    A renaming h of channel names acts on ends by [cmap h], which keeps
    the sign of each end, and on terms by the one renaming [emap]. Thread
    steps are equivariant under every h ([tstep_cmap]). A transposition of
    two names maps process steps to process steps ([pstep_pswap]) and
    preserves safety ([safe_pswap_iff]). *)

From stdpp Require Import relations.
From GV Require Export lang.Safety.

(** ** Renaming of labels *)

Lemma set_map_upair (g : cend → cend) o1 o2 :
  set_map g ({[o1; o2]} : gset cend) = ({[g o1; g o2]} : gset cend).
Proof. by rewrite set_map_union_L, !set_map_singleton_L. Qed.

(** ** Thread steps are equivariant *)

(** ** Transpositions *)

Definition cswap (a b c : chan) : chan :=
  if decide (c = a) then b else if decide (c = b) then a else c.

Abbreviation oswap a b := (cmap (cswap a b)).
Abbreviation eswap a b := (emap (cmap (cswap a b))).

(** ** Soups and processes *)

Lemma emapE_empty g : emapE g ∅ = ∅.
Proof. apply gmultiset_map_empty. Qed.

Lemma emapE_emapE g h E : emapE g (emapE h E) = emapE (g ∘ h) E.
Proof.
  induction E as [|e E IH] using gmultiset_ind; [by rewrite !emapE_empty|].
  by rewrite !emapE_disj_union, !emapE_singleton, IH, emap_emap.
Qed.

Lemma emapE_ext g h E : (∀ o, g o = h o) → emapE g E = emapE h E.
Proof.
  intros Hgh. induction E as [|e E IH] using gmultiset_ind; [by rewrite !emapE_empty|].
  by rewrite !emapE_disj_union, !emapE_singleton, IH, (emap_ext g h).
Qed.

(** ** Thread steps under a renaming of channel names *)

Definition scmap (h : chan → chan) (σ : slabel) : slabel :=
  match σ with
  | SSend o v => SSend (cmap h o) (emap (cmap h) v)
  | SRecv o v => SRecv (cmap h o) (emap (cmap h) v)
  | SClose o => SClose (cmap h o)
  | SSel o i => SSel (cmap h o) i
  | SBra o i => SBra (cmap h o) i
  | SLink os => SLink (set_map (cmap h) os)
  end.

Definition lcmap (h : chan → chan) (α : tlabel) : tlabel :=
  match α with
  | LBeta => LBeta
  | LForce => LForce
  | LNew c => LNew (h c)
  | LSpawn v => LSpawn (emap (cmap h) v)
  | LSess σ => LSess (scmap h σ)
  | LDiscard o => LDiscard (cmap h o)
  end.

Lemma fchans_cmap h e : fchans (emap (cmap h) e) = (set_map h (fchans e) : gset chan).
Proof.
  unfold fchans. rewrite fends_emap. apply set_eq. intros c. rewrite !elem_of_map.
  split.
  - intros (o & -> & Ho). apply elem_of_map in Ho as (o0 & -> & Ho0). exists (ech o0).
    split; [apply ech_cmap|by apply elem_of_map_2].
  - intros (c0 & -> & Hc0). apply elem_of_map in Hc0 as (o0 & -> & Ho0). exists (cmap h o0).
    split; [by rewrite ech_cmap|by apply elem_of_map_2].
Qed.

Lemma head_step_cmap h e α e' :
  head_step e α e' → head_step (emap (cmap h) e) (lcmap h α) (emap (cmap h) e').
Proof.
  destruct 1; simpl; rewrite ?emap_subst1, ?emap_subst2, ?set_map_upair.
  all: try (constructor; by rewrite ?is_val_emap).
Qed.

Lemma tstep_cmap h e α e' :
  tstep e α e' → tstep (emap (cmap h) e) (lcmap h α) (emap (cmap h) e').
Proof.
  induction 1 as [e α e' Hh|f e α e' Hf Hs IH].
  - apply tstep_head. by apply head_step_cmap.
  - rewrite !emap_fill. apply t_act_ctx; [by apply frame_val_emap|exact IH].
Qed.

(** ** Process steps are equivariant under a transposition *)

Section swap.
  Context (a b : chan).
  Local Abbreviation h := (cswap a b).
  Local Abbreviation g := (cmap (cswap a b)).

  Lemma cswap_invol c : h (h c) = c.
  Proof. unfold cswap. repeat case_decide; subst; congruence. Qed.

  Lemma cswap_inj c d : h c = h d → c = d.
  Proof. intros E. by rewrite <-(cswap_invol c), E, cswap_invol. Qed.

  Lemma oswap_invol o : g (g o) = o.
  Proof. destruct o; simpl; by rewrite cswap_invol. Qed.

  Lemma oswap_inj o o' : g o = g o' → o = o'.
  Proof. intros E. by rewrite <-(oswap_invol o), E, oswap_invol. Qed.

  Lemma elem_of_gswap c (C : gset chan) : h c ∈ (set_map h C : gset chan) ↔ c ∈ C.
  Proof.
    rewrite elem_of_map. split; [|intros; by eexists].
    intros (c' & E & Hc'). apply cswap_inj in E. by subst.
  Qed.

  Lemma gswap_difference (C D : gset chan) :
    (set_map h (C ∖ D) : gset chan) = set_map h C ∖ set_map h D.
  Proof.
    apply set_eq. intros c. rewrite <-(cswap_invol c).
    rewrite elem_of_difference, !elem_of_gswap. set_solver.
  Qed.

  Lemma gswap_disjoint (C D : gset chan) : (set_map h C : gset chan) ## (set_map h D : gset chan) ↔ C ## D.
  Proof.
    split; intros H c.
    - intros H1 H2. apply (H (h c)); by apply elem_of_gswap.
    - rewrite <-(cswap_invol c), !elem_of_gswap. apply H.
  Qed.

  Lemma gswap_invol (C : gset chan) : (set_map h (set_map h C : gset chan) : gset chan) = C.
  Proof.
    apply set_eq. intros c. rewrite elem_of_map. split.
    - intros (c' & -> & Hc'). apply elem_of_map in Hc' as (c'' & -> & Hc''). by rewrite cswap_invol.
    - intros Hc. exists (h c). split; [by rewrite cswap_invol|]. by apply elem_of_gswap.
  Qed.

  Lemma echans_swap E : echans (emapE g E) = (set_map h (echans E) : gset chan).
  Proof.
    induction E as [|e E IH] using gmultiset_ind.
    - rewrite emapE_empty. assert (echans ∅ = ∅) as -> by (unfold echans; by rewrite gmultiset_elements_empty).
      by rewrite set_map_empty.
    - rewrite emapE_disj_union, emapE_singleton, !echans_disj_union, !echans_singleton, IH.
      by rewrite fchans_cmap, set_map_union_L.
  Qed.

  Lemma csub_swap o1 o2 o : g (csub o1 o2 o) = csub (g o1) (g o2) (g o).
  Proof.
    unfold csub. rewrite <-(cmap_edual _ o1).
    destruct (decide (o = edual o1)) as [E1|E1]; destruct (decide (g o = g (edual o1))) as [F1|F1]; simpl.
    - done.
    - exfalso. apply F1. by rewrite E1.
    - exfalso. apply E1. by apply oswap_inj.
    - destruct (decide (o = o1)) as [E2|E2]; destruct (decide (g o = g o1)) as [F2|F2]; simpl.
      + by rewrite cmap_edual.
      + exfalso. apply F2. by rewrite E2.
      + exfalso. apply E2. by apply oswap_inj.
      + done.
  Qed.

  Definition pksw (k : pick) : pick :=
    match k with PickLink o1 o2 => PickLink (g o1) (g o2) | _ => k end.

  Definition evsw (ev : event) : event :=
    match ev with
    | EvSolo i α k => EvSolo i (lcmap h α) (pksw k)
    | EvSync i j σ => EvSync i j (scmap h σ)
    | EvOffer i σ => EvOffer i (scmap h σ)
    end.

  Definition qsw (q : config) : config := (set_map h q.1, emap g <$> q.2).
  Definition psw (p : proc) : proc := (set_map h p.1, emapE g p.2).

  Lemma erase_qsw q : erase (qsw q) = psw (erase q).
  Proof. unfold erase, qsw, psw, emapE. simpl. by rewrite soup_fmap. Qed.

  Lemma subjs_swap σ : subjs (scmap h σ) = (set_map h (subjs σ) : gset chan).
  Proof.
    destruct σ; simpl; rewrite ?set_map_singleton_L, ?ech_cmap; try done.
    apply set_eq. intros c. rewrite !elem_of_map. split.
    - intros (o' & -> & Ho'). apply elem_of_map in Ho' as (o & -> & Ho).
      exists (ech o). split; [apply ech_cmap|by apply elem_of_map_2].
    - intros (c0 & -> & Hc0). apply elem_of_map in Hc0 as (o & -> & Ho).
      exists (cmap (cswap a b) o). split; [by rewrite ech_cmap|by apply elem_of_map_2].
  Qed.

  Lemma sentc_swap σ : sentc (scmap h σ) = (set_map h (sentc σ) : gset chan).
  Proof. destruct σ; simpl; rewrite ?fchans_cmap; try done; by rewrite set_map_empty. Qed.

  Lemma emap_fmap_compose (f1 f2 : cend → cend) (M : gmap nat expr) :
    emap f1 <$> (emap f2 <$> M) = emap (f1 ∘ f2) <$> M.
  Proof. rewrite <-map_fmap_compose. apply map_fmap_ext. intros i e _. apply emap_emap. Qed.

  Lemma istep_swap q ev q' : istep q ev q' → istep (qsw q) (evsw ev) (qsw q').
  Proof.
    destruct 1 as [C M i α e e' Hi Hst Hα|C M i e c e' Hi Hst HC Hc
      |C M i j e v e' Hi Hst Hj
      |C M i j o v e e' f f' Hij Hi Hj He Hf|C M i j o e e' f f' Hij Hi Hj He Hf
      |C M i j o bb e e' f f' Hij Hi Hj He Hf|C M i e o1 o2 e' Hi Hst HC
      |C M i e σ e' Hi Hst HC|C M i e o e' Hi Hst]; unfold qsw; simpl.
    - rewrite ?fmap_insert. eapply p_act_beta; [by rewrite lookup_fmap, Hi|by apply (tstep_cmap (cswap a b)) in Hst|].
      destruct Hα as [->| ->]; [by left|by right].
    - rewrite ?fmap_insert. rewrite set_map_union_L, set_map_singleton_L. eapply p_act_new.
      + by rewrite lookup_fmap, Hi.
      + by apply (tstep_cmap (cswap a b)) in Hst.
      + by rewrite elem_of_gswap.
      + rewrite soup_fmap. fold (emapE g (soup M)). by rewrite echans_swap, elem_of_gswap.
    - rewrite ?fmap_insert. eapply p_act_spawn; [by rewrite lookup_fmap, Hi|by apply (tstep_cmap (cswap a b)) in Hst
        |by rewrite lookup_fmap, Hj].
    - rewrite ?fmap_insert. eapply p_act_msg; [done|by rewrite lookup_fmap, Hi|by rewrite lookup_fmap, Hj
        |by apply (tstep_cmap (cswap a b)) in He|].
      apply (tstep_cmap (cswap a b)) in Hf. simpl in Hf. by rewrite cmap_edual in Hf.
    - rewrite ?fmap_insert, gswap_difference, set_map_singleton_L, <-ech_cmap.
      eapply p_act_close; [done|by rewrite lookup_fmap, Hi|by rewrite lookup_fmap, Hj
        |by apply (tstep_cmap (cswap a b)) in He|].
      apply (tstep_cmap (cswap a b)) in Hf. simpl in Hf. by rewrite cmap_edual in Hf.
    - rewrite ?fmap_insert. eapply p_act_choice; [done|by rewrite lookup_fmap, Hi|by rewrite lookup_fmap, Hj
        |by apply (tstep_cmap (cswap a b)) in He|].
      apply (tstep_cmap (cswap a b)) in Hf. simpl in Hf. by rewrite cmap_edual in Hf.
    - rewrite gswap_difference, set_map_singleton_L, <-ech_cmap.
      apply (tstep_cmap (cswap a b)) in Hst. simpl in Hst. rewrite set_map_upair in Hst.
      assert (emap g <$> (emap (csub o1 o2) <$> <[i := e']> M) =
              emap (csub (g o1) (g o2)) <$> <[i := emap g e']> (emap g <$> M)) as ->.
      { rewrite emap_fmap_compose, <-(fmap_insert (emap g) M i e'), emap_fmap_compose. apply map_fmap_ext. intros k x _.
        apply emap_ext. intros o. unfold compose. apply csub_swap. }
      rewrite set_map_upair. eapply p_act_link; [by rewrite lookup_fmap, Hi|exact Hst|].
      rewrite ech_cmap. by apply elem_of_gswap.
    - rewrite ?fmap_insert. rewrite gswap_difference, <-sentc_swap. eapply p_act_session.
      + by rewrite lookup_fmap, Hi.
      + by apply (tstep_cmap (cswap a b)) in Hst.
      + rewrite subjs_swap. by apply gswap_disjoint.
    - rewrite ?fmap_insert, gswap_difference, set_map_singleton_L, <-ech_cmap.
      eapply p_act_discard; [by rewrite lookup_fmap, Hi|by apply (tstep_cmap (cswap a b)) in Hst].
  Qed.

  Lemma ev_plabel_swap ev : ev_plabel (evsw ev) = PTau ↔ ev_plabel ev = PTau.
  Proof. by destruct ev. Qed.

  Lemma psw_invol p : psw (psw p) = p.
  Proof.
    destruct p as [C E]. unfold psw. simpl. rewrite gswap_invol, emapE_emapE. f_equal.
    induction E as [|e E IH] using gmultiset_ind; [apply emapE_empty|].
    rewrite emapE_disj_union, emapE_singleton, IH. f_equal. f_equal.
    rewrite <-(emap_id e) at 2. apply emap_ext. intros o. apply oswap_invol.
  Qed.

  Lemma preduction_swap p p' : preduction p p' → preduction (psw p) (psw p').
  Proof.
    intros (q & ev & q' & <- & Hst & <- & Hl). exists (qsw q), (evsw ev), (qsw q').
    split_and!; [apply erase_qsw|by apply istep_swap|apply erase_qsw|by apply ev_plabel_swap].
  Qed.

  Lemma terminated_swap p : terminated p → terminated (psw p).
  Proof.
    intros (v & E & -> & Hv & HE). exists (emap g v), (emapE g E). unfold psw. simpl.
    rewrite emapE_disj_union, emapE_singleton. split_and!; [by rewrite set_map_empty|by rewrite is_val_emap|].
    intros e He. unfold emapE in He. apply elem_of_gmultiset_map in He as (e0 & -> & He0).
    by rewrite (HE e0 He0).
  Qed.

  Lemma safe_swap p : safe p → safe (psw p).
  Proof.
    intros [Ht|(p' & Hp')]; [left; by apply terminated_swap|right].
    exists (psw p'). by apply preduction_swap.
  Qed.

  Lemma emap_ext_fends (f1 f2 : cend → cend) e : (∀ o, o ∈ fends e → f1 o = f2 o) → emap f1 e = emap f2 e.
  Proof. induction e; simpl; intros H; f_equal; auto; set_solver. Qed.

  Lemma emap_swap_fresh e : a ∉ fchans e → b ∉ fchans e → emap g e = e.
  Proof.
    intros Ha Hb. rewrite <-(emap_id e) at 2. apply emap_ext_fends. intros o Ho.
    assert (ech o ≠ a ∧ ech o ≠ b) as [Na Nb].
    { unfold fchans in Ha, Hb. split; intros E; [apply Ha|apply Hb]; rewrite <-E; by apply elem_of_map_2. }
    destruct o as [c|c]; simpl in *; unfold cswap; by rewrite !decide_False.
  Qed.

  Lemma psw_fresh p : a ∉ p.1 → b ∉ p.1 → a ∉ echans p.2 → b ∉ echans p.2 → psw p = p.
  Proof.
    destruct p as [C E]. simpl. intros Ha Hb Ea Eb. unfold psw. simpl. f_equal.
    - apply set_eq. intros c. rewrite elem_of_map. split.
      + intros (c' & -> & Hc'). unfold cswap. repeat case_decide; subst; done.
      + intros Hc. exists c. split; [|done]. unfold cswap. repeat case_decide; subst; done.
    - induction E as [|e E IH] using gmultiset_ind; [apply emapE_empty|].
      rewrite echans_disj_union, echans_singleton in Ea, Eb.
      rewrite emapE_disj_union, emapE_singleton, IH by set_solver. f_equal. f_equal.
      apply emap_swap_fresh; set_solver.
  Qed.
End swap.


