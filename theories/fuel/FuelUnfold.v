(** * The counter clauses at the identity renaming

      dom Π = dom φ →
      e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ) ↔ Fclauses N n σ d Π φ e      [FuelE_unfold]

    [Fdef] states the clauses of FuelE at every renaming of ends that is
    injective on the held ends. When the protocols and the counters have
    one domain, as the single map Φ of the paper has, the clauses at the
    identity give the clauses at every such renaming ([Fclauses_rename]).
    The proof is the forward simulation of compat/RenameInd.v for the
    counter clauses. A step of the renamed term sits at the place of a step
    of the term ([tstep_emap_act], [act_offer], [tstep_emap_back]). A
    creation is matched by a name fresh for the held ends and the ends of
    the term ([fresh_pull]). A received value is moved out of the way of
    the held ends by [eprefix] and renamed back by [eunfix], as in
    [Vty_arr_rename]. The successors are renamed by [FuelE_rename] and
    [Vfuel_rename]. Every end a clause reads is held, because F-Wait and
    the hand-over ask it in φ.

    The domain condition is needed. Without it a renaming may send an end
    of Π that φ lacks and an end of φ that Π lacks to one end, and the
    child of a spawn then reads a protocol that the child of the term does
    not have. *)

From stdpp Require Import strings.
From GV Require Export compat.Rename fuel.FuelValues.

Local Abbreviation FE := (λ j N, FuelE N j).
Local Abbreviation FV := (λ j N, Vfuel N j).

(** The counter clauses of one term: a value is in V of the counters,
    and each step meets its counter obligation. *)
Definition Fclauses (N : fuel) (n : Ix) (σ : rty) (d : fuel) (Π : penv) (φ : cenv) (e : expr) : Prop :=
  (is_val e → Vres N FE FV n σ Π φ e) ∧
  (∀ α e', tstep e α e' → Fobl N FE FV n σ d Π φ α e').

(** ** Maps under a renaming *)

(** g sends no end of D other than o to g o. *)
Definition gsep (g : cend → cend) (D : gset cend) (o : cend) : Prop :=
  ∀ o2, o2 ∈ D → g o2 = g o → o2 = o.

Lemma gsep_kinj {Y : Type} g (m : gmap cend Y) o : kinj g m → o ∈ dom m → gsep g (dom m) o.
Proof. intros Hk Ho o2 Ho2 Heq. exact (kinj_elem g m o2 o Hk Ho2 Ho Heq). Qed.

Lemma gsep_sub g D D' o : D' ⊆ D → gsep g D o → gsep g D' o.
Proof. intros HD H o2 Ho2. apply H. set_solver. Qed.

Lemma renk_pre {Y : Type} g (m m' : gmap cend Y) o' v :
  renk g m m' → m' !! o' = Some v → ∃ o, o' = g o ∧ m !! o = Some v.
Proof. intros [_ B]. apply B. Qed.

Lemma renk_back {Y : Type} g (m m' : gmap cend Y) o v :
  renk g m m' → gsep g (dom m) o → m' !! g o = Some v → m !! o = Some v.
Proof.
  intros [_ B] Hs Hv. destruct (B _ _ Hv) as (o2 & Heq & Ho2).
  rewrite (Hs o2) in Ho2; [done|by eapply elem_of_dom_2|by rewrite Heq].
Qed.

Lemma renk_none {Y : Type} g (m m' : gmap cend Y) o :
  renk g m m' → gsep g (dom m) o → m !! o = None → m' !! g o = None.
Proof.
  intros H Hs Hn. destruct (m' !! g o) as [v|] eqn:E; [|done].
  rewrite (renk_back g m m' o v H Hs E) in Hn. done.
Qed.

Lemma renk_insert {Y : Type} g (m m' : gmap cend Y) o v :
  renk g m m' → gsep g (dom m) o → renk g (<[o := v]> m) (<[g o := v]> m').
Proof.
  intros [A B] Hs. split.
  - intros o1 v1 H1. destruct (decide (o1 = o)) as [->|Hne].
    + rewrite lookup_insert_eq in H1. injection H1 as <-. by rewrite lookup_insert_eq.
    + rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne; [by apply A|].
      intros Heq. apply Hne. apply Hs; [by eapply elem_of_dom_2|by rewrite Heq].
  - intros o' v' H'. destruct (decide (o' = g o)) as [->|Hne].
    + rewrite lookup_insert_eq in H'. injection H' as <-. exists o. by rewrite lookup_insert_eq.
    + rewrite lookup_insert_ne in H' by congruence.
      destruct (B o' v' H') as (o1 & -> & H1). exists o1. split; [done|].
      rewrite lookup_insert_ne; [done|]. intros <-. by apply Hne.
Qed.

Lemma renk_delete {Y : Type} g (m m' : gmap cend Y) o :
  renk g m m' → gsep g (dom m) o → renk g (delete o m) (delete (g o) m').
Proof.
  intros [A B] Hs. split.
  - intros o1 v1 H1. apply lookup_delete_Some in H1 as [Hne H1].
    rewrite lookup_delete_ne; [by apply A|].
    intros Heq. apply Hne. symmetry. apply Hs; [by eapply elem_of_dom_2|by rewrite Heq].
  - intros o' v' H'. apply lookup_delete_Some in H' as [Hne H'].
    destruct (B o' v' H') as (o1 & -> & H1). exists o1. split; [done|].
    rewrite lookup_delete_ne; [done|]. intros <-. by apply Hne.
Qed.

Lemma kinj_insert {Y : Type} g (m : gmap cend Y) o v :
  kinj g m → gsep g (dom m) o → kinj g (<[o := v]> m).
Proof.
  intros Hk Hs o1 o2 v1 v2 H1 H2 Heq.
  destruct (decide (o1 = o)) as [->|Hne1], (decide (o2 = o)) as [->|Hne2]; [done| | |].
  - rewrite lookup_insert_ne in H2 by congruence. symmetry. apply Hs; [by eapply elem_of_dom_2|by rewrite Heq].
  - rewrite lookup_insert_ne in H1 by congruence. apply Hs; [by eapply elem_of_dom_2|done].
  - rewrite lookup_insert_ne in H1, H2 by congruence. exact (Hk o1 o2 v1 v2 H1 H2 Heq).
Qed.

Lemma renk_mrem {Y : Type} g X (m m' : gmap cend Y) :
  renk g m m' → (∀ o x, o ∈ dom m → x ∈ X → g o = g x → o = x) →
  renk g (mrem X m) (mrem (set_map g X) m').
Proof.
  intros [A B] Hs. split.
  - intros o v Ho. apply lookup_mrem_Some in Ho as [Ho Hx]. apply lookup_mrem_Some. split; [by apply A|].
    intros Hg. apply elem_of_map in Hg as (x & Heq & Hxx). apply Hx.
    rewrite (Hs o x); [done|by eapply elem_of_dom_2|done|done].
  - intros o' v Ho'. apply lookup_mrem_Some in Ho' as [Ho' Hx].
    destruct (B o' v Ho') as (o & -> & Ho). exists o. split; [done|].
    apply lookup_mrem_Some. split; [done|]. intros Hox. apply Hx. apply elem_of_map. by exists o.
Qed.

Lemma renk_mres {Y : Type} g X (m m' : gmap cend Y) :
  renk g m m' → (∀ o x, o ∈ dom m → x ∈ X → g o = g x → o = x) →
  renk g (mres X m) (mres (set_map g X) m').
Proof.
  intros [A B] Hs. split.
  - intros o v Ho. apply lookup_mres_Some in Ho as [Ho Hx]. apply lookup_mres_Some. split; [by apply A|].
    apply elem_of_map. by exists o.
  - intros o' v Ho'. apply lookup_mres_Some in Ho' as [Ho' Hx].
    destruct (B o' v Ho') as (o & -> & Ho). exists o. split; [done|].
    apply lookup_mres_Some. split; [done|]. apply elem_of_map in Hx as (x & Heq & Hxx).
    rewrite (Hs o x); [done|by eapply elem_of_dom_2|done|done].
Qed.

Lemma dom_refill_sub o (φ : cenv) : dom (refill o φ) ⊆ {[o]} ∪ dom φ.
Proof.
  unfold refill. destruct (φ !! o) as [[f m]|].
  - rewrite dom_insert_L, dom_fmap_L, dom_delete_L. set_solver.
  - rewrite dom_fmap_L. set_solver.
Qed.

Lemma renk_refill g (φ φ' : cenv) o :
  renk g φ φ' → gsep g (dom φ) o → renk g (refill o φ) (refill (g o) φ').
Proof.
  intros H Hs. unfold refill. destruct (φ !! o) as [[f m]|] eqn:E.
  - rewrite (proj1 H o (f, m) E). apply renk_insert.
    + apply renk_fmap, renk_delete; done.
    + eapply gsep_sub; [|exact Hs]. rewrite dom_fmap_L, dom_delete_L. set_solver.
  - rewrite (renk_none g φ φ' o H Hs E). by apply renk_fmap.
Qed.

(** The two ends of a new channel, renamed. *)
Lemma renk_new {Y : Type} g g' (m m' : gmap cend Y) c0 c v1 v2 :
  kinj g m → renk g m m' → (∀ o, o ∈ dom m → g' o = g o) →
  g' (EPos c0) = EPos c → g' (ENeg c0) = ENeg c → EPos c ∉ dom m' → ENeg c ∉ dom m' →
  renk g' (<[EPos c0 := v1]> (<[ENeg c0 := v2]> m)) (<[EPos c := v1]> (<[ENeg c := v2]> m')) ∧
  kinj g' (<[EPos c0 := v1]> (<[ENeg c0 := v2]> m)).
Proof.
  intros Hk Hr Hgg Hp Hn F1 F2.
  assert (Hr' : renk g' m m') by (eapply renk_ext; [exact Hgg|exact Hr]).
  assert (Hk' : kinj g' m) by (eapply kinj_ext; [exact Hgg|exact Hk]).
  assert (Him : ∀ o2, o2 ∈ dom m → g' o2 ∈ dom m').
  { intros o2 Ho2. apply elem_of_dom in Ho2 as [v Hv]. exact (elem_of_dom_2 _ _ _ (proj1 Hr' o2 v Hv)). }
  assert (S2 : gsep g' (dom m) (ENeg c0)).
  { intros o2 Ho2 Heq. exfalso. apply F2. rewrite <-Hn, <-Heq. by apply Him. }
  assert (S1 : gsep g' (dom (<[ENeg c0 := v2]> m)) (EPos c0)).
  { intros o2 Ho2 Heq. rewrite dom_insert_L in Ho2. apply elem_of_union in Ho2 as [Ho2|Ho2].
    - apply elem_of_singleton in Ho2 as ->. rewrite Hn, Hp in Heq. discriminate.
    - exfalso. apply F1. rewrite <-Hp, <-Heq. by apply Him. }
  split.
  - pose proof (renk_insert g' _ _ (ENeg c0) v2 Hr' S2) as R2. rewrite Hn in R2.
    pose proof (renk_insert g' _ _ (EPos c0) v1 R2 S1) as R1. rewrite Hp in R1. exact R1.
  - apply kinj_insert; [apply kinj_insert; [exact Hk'|exact S2]|exact S1].
Qed.

Lemma idle_at_rename g (Π Π' : penv) o : renk g Π Π' → idle_at Π o → idle_at Π' (g o).
Proof. intros [A _] (S & HS & Hi). exists S. split; [by apply A|done]. Qed.

Lemma fspare_rename g (Π Π' : penv) (φ φ' : cenv) X X' :
  renk g Π Π' →
  (∀ o' f, o' ∈ X' → φ' !! o' = Some f → ∃ o, o' = g o ∧ o ∈ X ∧ φ !! o = Some f) →
  fspare Π φ X → fspare Π' φ' X'.
Proof.
  intros HΠ HX H o' f Ho' Hf Hni. destruct (HX o' f Ho' Hf) as (o & -> & Ho & Hfo).
  apply (H o f Ho Hfo). intros Hi. apply Hni. by apply (idle_at_rename g Π Π').
Qed.

(** F-Wait and F-Tick of an action, renamed. *)
Lemma f_act_rename g (Π Π' : penv) (φ φ' : cenv) d o :
  dom Π = dom φ → kinj g Π → renk g Π Π' → renk g φ φ' →
  f_act d Π φ o → f_act d Π' φ' (g o).
Proof.
  intros Hdom Hk HΠ Hφ (Hi & Ho & Hsp & Hd).
  assert (Hkφ : kinj g φ) by (apply (kinj_dom g Π); [by rewrite Hdom|done]).
  split_and!.
  - intros (S & HS & HSi). apply Hi. exists S. split; [|done].
    apply (renk_back g Π Π' o S HΠ); [rewrite Hdom; by apply gsep_kinj|done].
  - apply elem_of_dom in Ho as [f Hf]. apply elem_of_dom. exists f. by apply (proj1 Hφ).
  - eapply fspare_rename; [exact HΠ| |exact Hsp].
    intros o' f Ho' Hf. destruct (renk_pre g φ φ' o' f Hφ Hf) as (o2 & -> & Ho2).
    exists o2. split_and!; [done| |done]. apply elem_of_difference. split; [by eapply elem_of_dom_2|].
    intros Heq%elem_of_singleton. subst o2. apply elem_of_difference in Ho' as [_ Hn]. apply Hn. set_solver.
  - done.
Qed.

(** ** One unfolding, renamed *)

Lemma Fclauses_rename N n σ d Π φ e g Π' φ' :
  dom Π = dom φ → kinj g Π → renk g Π Π' → renk g φ φ' →
  Fclauses N n σ d Π φ e → Fclauses N n σ d Π' φ' (emap g e).
Proof.
  intros Hdom Hk HΠ Hφ [Hv Hs].
  assert (Hkφ : kinj g φ) by (apply (kinj_dom g Π); [by rewrite Hdom|done]).
  split.
  - (* (stop) *)
    intros Hval. rewrite is_val_emap in Hval.
    pose proof (proj2 (Vfuel_eq N n σ Π φ e) (Hv Hval)) as HV.
    apply Vfuel_eq. exact (Vfuel_rename n N σ Π φ e g Π' φ' Hk Hkφ HΠ Hφ HV).
  - (* (step) *)
    intros α x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Hof).
    destruct a as [| | |v|o|o v|o|o1 o2|o i|o];
      destruct α as [| |c|w|[o' w|o' w|o'|o' i'|o' i'|os]]; simpl in Hof; try contradiction.
    + (* F-Beta *)
      destruct (act_offer e ABeta LBeta Ha I) as [e0 He0].
      rewrite (tstep_emap_back g g e LBeta x LBeta e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_beta in HF |- *.
      intros j Hj. apply (FuelE_rename N j σ d Π φ e0 g); [done|done|done|done|by apply HF].
    + (* F-Force *)
      destruct (act_offer e AForce LForce Ha I) as [e0 He0].
      rewrite (tstep_emap_back g g e LForce x LForce e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_force in HF |- *.
      destruct HF as (H1 & H2 & H3). split_and!; [|done|].
      * eapply fspare_rename; [exact HΠ| |exact H1].
        intros o' f _ Hf. destruct (renk_pre g φ φ' o' f Hφ Hf) as (o & -> & Ho).
        exists o. split_and!; [done|by eapply elem_of_dom_2|done].
      * intros j Hj. apply (FuelE_rename N j σ (ftick d) Π (ctick <$> φ) e0 g); [done| |done|by apply renk_fmap|by apply H3].
        apply (kinj_dom g φ); [by rewrite dom_fmap_L|done].
    + (* F-New *)
      destruct (fresh_pull g {[c]} (set_map (D:=gset chan) ech (dom φ ∪ fends e)))
        as (kc & g' & K1 & _ & K3 & K4 & _).
      assert (HXc : ∀ o, o ∈ dom φ ∪ fends e → ech o ∈ set_map (D:=gset chan) ech (dom φ ∪ fends e))
        by (intros o Ho; apply elem_of_map; by exists o).
      assert (kc c ∉ set_map (D:=gset chan) ech (dom φ ∪ fends e)) as Hc'' by (apply K1; set_solver).
      assert (g' (EPos (kc c)) = EPos c) as Hp by (apply (K3 (EPos c)); set_solver).
      assert (g' (ENeg (kc c)) = ENeg c) as Hn by (apply (K3 (ENeg c)); set_solver).
      assert (Hgg : ∀ o, o ∈ dom φ ∪ fends e → g' o = g o) by (intros o Ho; by apply K4, HXc).
      destruct (act_offer e ANew (LNew (kc c)) Ha I) as [e0 He0].
      assert (lnew_ok g' (LNew (kc c))) as Hok by (unfold lnew_ok, gpol, gch; rewrite Hp; simpl; by rewrite Hn).
      assert (lmap g' (LNew (kc c)) = LNew c) as Hl by (simpl; unfold gch; by rewrite Hp).
      rewrite (tstep_emap_back g g' e _ x _ e0 Hst He0 Hok Hl
        (emap_ext_fends g' g e ltac:(intros o Ho; apply Hgg; set_solver))).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_new in HF |- *.
      intros (F1 & F2 & F3 & F4).
      assert (ffresh (kc c) Π φ) as Hfr0.
      { unfold ffresh. rewrite Hdom.
        assert (EPos (kc c) ∉ dom φ ∧ ENeg (kc c) ∉ dom φ) as [? ?]; [|done].
        split; intros Hin; apply Hc''; apply elem_of_map.
        - exists (EPos (kc c)). split; [done|set_solver].
        - exists (ENeg (kc c)). split; [done|set_solver]. }
      destruct (HF Hfr0) as (S & m1 & m2 & Hm & HS). exists S, m1, m2. split; [done|].
      intros j Hj. specialize (HS j Hj).
      destruct (renk_new g g' Π Π' (kc c) c S (dual S) Hk HΠ ltac:(intros o Ho; apply Hgg; set_solver) Hp Hn F1 F2)
        as [RΠ KΠ].
      destruct (renk_new g g' φ φ' (kc c) c (m1, m1) (m2, m2) Hkφ Hφ ltac:(intros o Ho; apply Hgg; set_solver) Hp Hn F3 F4)
        as [Rφ Kφ].
      unfold pnew, cnew in HS |- *.
      exact (FuelE_rename N j σ d _ _ e0 g' _ _ KΠ Kφ RΠ Rφ HS).
    + (* F-Spawn *)
      subst w. destruct (act_offer e (ASpawn v) (LSpawn v) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_spawn in HF |- *.
      destruct HF as (H1 & H2 & H3).
      assert (Hsx : ∀ o y, o ∈ dom Π → y ∈ fends v → g o = g y → o = y).
      { intros o y Ho Hy Heq. apply (kinj_elem g Π o y Hk Ho); [rewrite Hdom; set_solver|done]. }
      assert (Hsxφ : ∀ o y, o ∈ dom φ → y ∈ fends v → g o = g y → o = y).
      { intros o y Ho. rewrite <-Hdom in Ho. by apply Hsx. }
      rewrite fends_emap. split_and!.
      * intros o' Ho'. apply elem_of_map in Ho' as (o & -> & Ho).
        destruct (proj1 (elem_of_dom φ o) (H1 o Ho)) as [f Hf]. apply elem_of_dom. exists f. by apply (proj1 Hφ).
      * intros j Hj. change (App (emap g v) EUnit) with (emap g (App v EUnit)).
        apply (FuelE_rename N j RThread None (mres (fends v) Π) (mres (fends v) φ) _ g).
        -- apply (kinj_dom g Π); [rewrite dom_mres; set_solver|done].
        -- apply (kinj_dom g Π); [rewrite dom_mres, Hdom; set_solver|done].
        -- apply renk_mres; [exact HΠ|exact Hsx].
        -- apply renk_mres; [exact Hφ|exact Hsxφ].
        -- by apply H2.
      * intros j Hj.
        apply (FuelE_rename N j σ d (mrem (fends v) Π) (mrem (fends v) φ) _ g).
        -- apply (kinj_dom g Π); [rewrite dom_mrem; set_solver|done].
        -- apply (kinj_dom g Π); [rewrite dom_mrem, Hdom; set_solver|done].
        -- apply renk_mrem; [exact HΠ|exact Hsx].
        -- apply renk_mrem; [exact Hφ|exact Hsxφ].
        -- by apply H3.
    + (* F-Recv *)
      destruct Hof as [<- Hw].
      destruct (act_offer e (ARecv o) (LSess (SRecv o EUnit)) Ha (conj eq_refl I)) as [e00 He00].
      pose proof (Hs _ _ He00) as HF0. cbn [Fobl] in HF0. unfold f_recv in HF0.
      destruct HF0 as (Hact & S0 & m & T & S & HS0 & Hun & _).
      assert (Ho : o ∈ dom φ) by (destruct Hact as (_ & Ho & _); done).
      set (s := slonger (set_map ech (fends e ∪ dom Π ∪ dom φ))).
      assert (Hshort : ∀ o1, o1 ∈ fends e ∪ dom Π ∪ dom φ → String.length (ech o1) < String.length s).
      { intros o1 Ho1. apply slonger_spec. apply elem_of_map. by exists o1. }
      set (g' := eunfix s g).
      assert (Hg' : ∀ o1, o1 ∈ fends e ∪ dom Π ∪ dom φ → g' o1 = g o1)
        by (intros o1 Ho1; by apply eunfix_short, Hshort).
      assert (Hinv : ∀ o1, g' (eprefix s o1) = o1) by (intros o1; apply eunfix_prefix).
      assert (Hv0 : is_val (emap (eprefix s) w)) by (by rewrite is_val_emap).
      destruct (act_offer e (ARecv o) (LSess (SRecv o (emap (eprefix s) w))) Ha (conj eq_refl Hv0))
        as [e0 He0].
      assert (Hl : lmap g' (LSess (SRecv o (emap (eprefix s) w))) = LSess (SRecv (g o) w)).
      { simpl. rewrite emap_emap, (emap_ext (g' ∘ eprefix s) id) by (intros o1; apply Hinv).
        rewrite emap_id, Hg'; [done|set_solver]. }
      rewrite (tstep_emap_back g g' e _ x _ e0 Hst He0 I Hl
        (emap_ext_fends g' g e ltac:(intros o1 Ho1; apply Hg'; set_solver))).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_recv in HF |- *.
      destruct HF as (_ & S0' & m' & T' & S' & HS0' & Hun' & Hcont).
      rewrite HS0 in HS0'. injection HS0' as <-. rewrite Hun in Hun'. injection Hun' as <- <- <-.
      split; [by apply (f_act_rename g Π Π' φ φ' d o)|].
      exists S0, m, T, S. split_and!; [by apply (proj1 HΠ)|done|].
      intros j Πi φi Hj HdΠ Hdφ Hu.
      destruct (renk_exists (eprefix s) Πi (kinj_eprefix s Πi)) as [Πi0 HΠi].
      destruct (renk_exists (eprefix s) φi (kinj_eprefix s φi)) as [φi0 Hφi].
      assert (Hfar : ∀ o1, o1 ∈ dom Π ∪ dom φ → ∀ o2, o1 ≠ eprefix s o2).
      { intros o1 Ho1 o2 ->. assert (Hs1 := Hshort (eprefix s o2) ltac:(set_solver)).
        pose proof (eprefix_len s o2). lia. }
      assert (Hu0 : Vfuel N j (RTy T) Πi0 φi0 (emap (eprefix s) w)).
      { apply (Vfuel_rename j N (RTy T) Πi φi w (eprefix s));
          [apply kinj_eprefix|apply kinj_eprefix|done|done|exact Hu]. }
      assert (HdΠ0 : Πi0 ##ₘ <[o := S]> Π).
      { apply map_disjoint_dom. rewrite (renk_dom _ _ _ HΠi), dom_insert_L. intros q Hq Hq'.
        apply elem_of_map in Hq as (r & -> & _). by apply (Hfar (eprefix s r) ltac:(set_solver) r). }
      assert (Hdφ0 : φi0 ##ₘ refill o φ).
      { apply map_disjoint_dom. rewrite (renk_dom _ _ _ Hφi). intros q Hq Hq'.
        apply elem_of_map in Hq as (r & -> & _). pose proof (dom_refill_sub o φ) as Hrs.
        by apply (Hfar (eprefix s r) ltac:(set_solver) r). }
      pose proof (Hcont j Πi0 φi0 Hj HdΠ0 Hdφ0 Hu0) as HE0.
      assert (HrΠ1 : renk g' (<[o := S]> Π) (<[g o := S]> Π')).
      { rewrite <-(Hg' o) by set_solver. apply renk_insert.
        - apply (renk_ext g); [intros o1 Ho1; apply Hg'; set_solver|done].
        - intros o2 Ho2 Heq. rewrite !Hg' in Heq by set_solver.
          apply (kinj_elem g Π o2 o Hk Ho2); [by rewrite Hdom|done]. }
      assert (Hrφ1 : renk g' (refill o φ) (refill (g o) φ')).
      { rewrite <-(Hg' o) by set_solver. apply renk_refill.
        - apply (renk_ext g); [intros o1 Ho1; apply Hg'; set_solver|done].
        - intros o2 Ho2 Heq. rewrite !Hg' in Heq by set_solver. exact (kinj_elem g φ o2 o Hkφ Ho2 Ho Heq). }
      assert (Hk' : kinj g' Π) by (apply (kinj_ext g); [intros o1 Ho1; apply Hg'; set_solver|done]).
      assert (HkΠ1 : kinj g' (<[o := S]> Π ∪ Πi0)).
      { apply kinj_union.
        - apply kinj_insert; [done|]. intros o2 Ho2 Heq. rewrite !Hg' in Heq by set_solver.
          apply (kinj_elem g Π o2 o Hk Ho2); [by rewrite Hdom|done].
        - intros q1 q2 v1 v2 H1 H2.
          destruct (proj2 HΠi q1 v1 H1) as (r1 & -> & _). destruct (proj2 HΠi q2 v2 H2) as (r2 & -> & _).
          by rewrite !Hinv => ->.
        - intros q1 q2 Hq1 Hq2 Heq. rewrite (renk_dom _ _ _ HΠi) in Hq2.
          apply elem_of_map in Hq2 as (r & -> & Hr). rewrite dom_insert_L in Hq1.
          rewrite Hinv, Hg' in Heq by set_solver.
          apply map_disjoint_dom in HdΠ. apply (HdΠ r Hr). rewrite <-Heq, dom_insert_L.
          destruct (decide (q1 = o)) as [->|Hne]; [set_solver|].
          apply elem_of_union_r. rewrite (renk_dom _ _ _ HΠ). apply elem_of_map. exists q1. split; [done|set_solver]. }
      assert (Hdi : dom φi0 = dom Πi0).
      { rewrite (renk_dom _ _ _ Hφi), (renk_dom _ _ _ HΠi). f_equal. symmetry. exact (Vfuel_dom N j T Πi φi w Hu). }
      assert (Hkφ1 : kinj g' (refill o φ ∪ φi0)).
      { apply (kinj_dom g' (<[o := S]> Π ∪ Πi0)); [|done]. rewrite !dom_union_L, dom_insert_L, Hdi.
        pose proof (dom_refill_sub o φ) as Hrs. rewrite <-Hdom in Hrs. set_solver. }
      pose proof (renk_union g' _ _ _ _ HkΠ1 HrΠ1 (renk_inv (eprefix s) g' Πi Πi0 Hinv HΠi)) as HrΠ.
      pose proof (renk_union g' _ _ _ _ Hkφ1 Hrφ1 (renk_inv (eprefix s) g' φi φi0 Hinv Hφi)) as Hrφ.
      exact (FuelE_rename N j σ (ftick d) _ _ e0 g' _ _ HkΠ1 Hkφ1 HrΠ Hrφ HE0).
    + (* F-Send *)
      destruct Hof as [<- <-].
      destruct (act_offer e (ASend o v) (LSess (SSend o v)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_send in HF |- *.
      destruct HF as (Hact & S0 & m & T & S & HS0 & Hun & Hw & Hsp & HV & HE).
      assert (Ho : o ∈ dom φ) by (destruct Hact as (_ & Ho & _); done).
      assert (Hsw : ∀ o1 y, o1 ∈ dom Π → y ∈ fends v → g o1 = g y → o1 = y).
      { intros o1 y Ho1 Hy Heq. apply (kinj_elem g Π o1 y Hk Ho1); [rewrite Hdom; set_solver|done]. }
      assert (Hswφ : ∀ o1 y, o1 ∈ dom φ → y ∈ fends v → g o1 = g y → o1 = y).
      { intros o1 y Ho1. rewrite <-Hdom in Ho1. by apply Hsw. }
      split; [by apply (f_act_rename g Π Π' φ φ' d o)|].
      exists S0, m, T, S. rewrite fends_emap. split_and!.
      * by apply (proj1 HΠ).
      * done.
      * intros o' Ho'. apply elem_of_map in Ho' as (y & -> & Hy). pose proof (Hw y Hy) as Hy'.
        apply elem_of_difference in Hy' as [Hy1 Hy2]. apply elem_of_difference. split.
        -- apply elem_of_dom in Hy1 as [f Hf]. apply elem_of_dom. exists f. by apply (proj1 Hφ).
        -- intros Heq%elem_of_singleton. apply Hy2. apply elem_of_singleton. symmetry.
           apply (kinj_elem g φ o y Hkφ Ho); [|by rewrite Heq]. set_solver.
      * eapply fspare_rename; [exact HΠ| |exact Hsp].
        intros o' f Ho' Hf. apply elem_of_map in Ho' as (y & -> & Hy). exists y. split_and!; [done|done|].
        apply (renk_back g φ φ' y f Hφ); [|done].
        intros o2 Ho2 Heq. exact (Hswφ o2 y Ho2 Hy Heq).
      * intros j Hj.
        apply (Vfuel_rename j N (RTy T) (mres (fends v) Π) (fhand (fends v) φ) v g).
        -- apply (kinj_dom g Π); [rewrite dom_mres; set_solver|done].
        -- apply (kinj_dom g Π); [unfold fhand; rewrite dom_fmap_L, dom_mres, Hdom; set_solver|done].
        -- apply renk_mres; [exact HΠ|exact Hsw].
        -- unfold fhand. apply renk_fmap. apply renk_mres; [exact Hφ|exact Hswφ].
        -- by apply HV.
      * intros j Hj.
        assert (Hgo : gsep g (dom (mrem (fends v) Π)) o).
        { intros o2 Ho2 Heq. rewrite dom_mrem in Ho2. apply (kinj_elem g Π o2 o Hk); [set_solver|by rewrite Hdom|done]. }
        assert (Hgoφ : gsep g (dom (mrem (fends v) φ)) o).
        { intros o2 Ho2 Heq. rewrite dom_mrem in Ho2. apply (kinj_elem g φ o2 o Hkφ); [set_solver|done|done]. }
        apply (FuelE_rename N j σ (ftick d) (<[o := S]> (mrem (fends v) Π)) (refill o (mrem (fends v) φ)) e0 g).
        -- apply kinj_insert; [apply (kinj_dom g Π); [rewrite dom_mrem; set_solver|done]|done].
        -- apply (kinj_dom g Π); [|done]. etrans; [apply dom_refill_sub|]. rewrite dom_mrem, Hdom. set_solver.
        -- apply renk_insert; [apply renk_mrem; [exact HΠ|exact Hsw]|done].
        -- apply renk_refill; [apply renk_mrem; [exact Hφ|exact Hswφ]|done].
        -- by apply HE.
    + (* F-Close *)
      subst o'. destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_close in HF |- *.
      destruct HF as (Hact & S0 & HS0 & Hun & HE).
      assert (Ho : o ∈ dom φ) by (destruct Hact as (_ & Ho & _); done).
      split; [by apply (f_act_rename g Π Π' φ φ' d o)|]. exists S0. split_and!; [by apply (proj1 HΠ)|done|].
      intros j Hj. apply (FuelE_rename N j σ (ftick d) (delete o Π) (ctick <$> delete o φ) e0 g).
      * apply (kinj_dom g Π); [rewrite dom_delete_L; set_solver|done].
      * apply (kinj_dom g Π); [rewrite dom_fmap_L, dom_delete_L, Hdom; set_solver|done].
      * apply renk_delete; [done|rewrite Hdom; by apply gsep_kinj].
      * apply renk_fmap, renk_delete; [done|by apply gsep_kinj].
      * by apply HE.
    + (* F-Link *)
      subst os. destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e0 He0].
      assert (Hl : lmap g (LSess (SLink ({[o1]} ∪ {[o2]}))) = LSess (SLink ({[g o1]} ∪ {[g o2]})))
        by (simpl; by rewrite set_map_upair).
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I Hl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_link in HF |- *.
      destruct HF as (Hpl & Hsub & Hlok & HE).
      destruct Hpl as (p1 & p2 & S1 & S2 & Hos & Hne & H1 & H2 & Hss).
      assert (Hos' : (({[g o1]} ∪ {[g o2]}) : gset cend) = {[g p1]} ∪ {[g p2]}).
      { rewrite <-(set_map_upair g o1 o2), Hos. apply set_map_upair. }
      rewrite Hos in Hsub, Hlok, HE. rewrite Hos'.
      assert (Hp1 : p1 ∈ dom φ) by set_solver. assert (Hp2 : p2 ∈ dom φ) by set_solver.
      assert (Hgne : g p1 ≠ g p2) by (intros Heq; apply Hne; exact (kinj_elem g φ p1 p2 Hkφ Hp1 Hp2 Heq)).
      split_and!.
      * exists (g p1), (g p2), S1, S2. split_and!; [done|done|by apply (proj1 HΠ)|by apply (proj1 HΠ)|done].
      * intros o' Ho'. apply elem_of_union in Ho' as [Ho'|Ho']; apply elem_of_singleton in Ho' as ->;
          apply elem_of_dom.
        -- apply elem_of_dom in Hp1 as [f Hf]. exists f. by apply (proj1 Hφ).
        -- apply elem_of_dom in Hp2 as [f Hf]. exists f. by apply (proj1 Hφ).
      * intros q1 q2 f1 f2 Hq Hqne Hf1 Hf2.
        destruct (renk_pre g φ φ' q1 f1 Hφ Hf1) as (r1 & -> & Hr1).
        destruct (renk_pre g φ φ' q2 f2 Hφ Hf2) as (r2 & -> & Hr2).
        assert (Hin : ∀ r, r ∈ dom φ → g r ∈ ({[g p1]} ∪ {[g p2]} : gset cend) → r = p1 ∨ r = p2).
        { intros r Hr Hgr. apply elem_of_union in Hgr as [Hgr|Hgr]; apply elem_of_singleton in Hgr;
            [left; exact (kinj_elem g φ r p1 Hkφ Hr Hp1 Hgr)|right; exact (kinj_elem g φ r p2 Hkφ Hr Hp2 Hgr)]. }
        assert (Hr1d : r1 ∈ dom φ) by (by eapply elem_of_dom_2).
        assert (Hr2d : r2 ∈ dom φ) by (by eapply elem_of_dom_2).
        assert (Hne12 : r1 ≠ r2) by (intros ->; by apply Hqne).
        destruct (Hin r1 Hr1d ltac:(rewrite Hq; set_solver)) as [->| ->];
          destruct (Hin r2 Hr2d ltac:(rewrite Hq; set_solver)) as [->| ->]; try (by destruct Hne12).
        -- by apply (Hlok p1 p2 f1 f2).
        -- apply (Hlok p2 p1 f1 f2); [set_solver|congruence|done|done].
      * intros j Hj. rewrite <-(set_map_upair g p1 p2).
        assert (Hsl : ∀ o y, o ∈ dom Π → y ∈ ({[p1]} ∪ {[p2]} : gset cend) → g o = g y → o = y).
        { intros o y Ho Hy Heq. apply (kinj_elem g Π o y Hk Ho); [rewrite Hdom; set_solver|done]. }
        apply (FuelE_rename N j σ d (mrem ({[p1]} ∪ {[p2]}) Π) (mrem ({[p1]} ∪ {[p2]}) φ) e0 g).
        -- apply (kinj_dom g Π); [rewrite dom_mrem; set_solver|done].
        -- apply (kinj_dom g Π); [rewrite dom_mrem, Hdom; set_solver|done].
        -- apply renk_mrem; [exact HΠ|exact Hsl].
        -- apply renk_mrem; [exact Hφ|]. intros o y Ho. rewrite <-Hdom in Ho. by apply Hsl.
        -- by apply HE.
    + (* F-Select *)
      destruct Hof as [<- <-].
      destruct (act_offer e (ASel o i) (LSess (SSel o i)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_select in HF |- *.
      destruct HF as (Hact & S0 & S1 & S2 & HS0 & Hun & HE).
      assert (Ho : o ∈ dom φ) by (destruct Hact as (_ & Ho & _); done).
      split; [by apply (f_act_rename g Π Π' φ φ' d o)|]. exists S0, S1, S2. split_and!; [by apply (proj1 HΠ)|done|].
      intros j Hj. apply (FuelE_rename N j σ (ftick d) (<[o := if i then S2 else S1]> Π) (refill o φ) e0 g).
      * apply kinj_insert; [done|rewrite Hdom; by apply gsep_kinj].
      * apply (kinj_dom g Π); [|done]. etrans; [apply dom_refill_sub|]. rewrite Hdom. set_solver.
      * apply renk_insert; [done|rewrite Hdom; by apply gsep_kinj].
      * apply renk_refill; [done|by apply gsep_kinj].
      * by apply HE.
    + (* F-Branch *)
      subst o'. destruct (act_offer e (ABra o) (LSess (SBra o i')) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back g g e _ x _ e0 Hst He0 I eq_refl eq_refl).
      pose proof (Hs _ _ He0) as HF. cbn [Fobl] in HF |- *. unfold f_branch in HF |- *.
      destruct HF as (Hact & S0 & S1 & S2 & HS0 & Hun & HE).
      assert (Ho : o ∈ dom φ) by (destruct Hact as (_ & Ho & _); done).
      split; [by apply (f_act_rename g Π Π' φ φ' d o)|]. exists S0, S1, S2. split_and!; [by apply (proj1 HΠ)|done|].
      intros j Hj. apply (FuelE_rename N j σ (ftick d) (<[o := if i' then S2 else S1]> Π) (refill o φ) e0 g).
      * apply kinj_insert; [done|rewrite Hdom; by apply gsep_kinj].
      * apply (kinj_dom g Π); [|done]. etrans; [apply dom_refill_sub|]. rewrite Hdom. set_solver.
      * apply renk_insert; [done|rewrite Hdom; by apply gsep_kinj].
      * apply renk_refill; [done|by apply gsep_kinj].
      * by apply HE.
Qed.

(** ** The unfolding at the identity *)

Theorem FuelE_unfold N n σ d Π φ e :
  dom Π = dom φ →
  e ∈ F^N _ n⟦σ ▷ d⟧(Π, φ) ↔ Fclauses N n σ d Π φ e.
Proof.
  intros Hdom. rewrite FuelE_eq. split.
  - intros H. rewrite <-(emap_id e).
    destruct (H id Π φ (kinj_id _) (kinj_id _) (renk_id _) (renk_id _)) as [Hv Hs].
    split; [exact Hv|exact Hs].
  - intros H g Π' φ' Hk1 _ HΠ Hφ.
    destruct (Fclauses_rename N n σ d Π φ e g Π' φ' Hdom Hk1 HΠ Hφ H) as [Hv Hs].
    split; [exact Hv|exact Hs].
Qed.
