(** * The one relation is invariant under maps of ends injective on the
      held ends, at every mode

    Let h be a map of ends that is injective on the ends of Ψ. Then

      v ∈ V[κ,cm]^W _ n⟦Ψ ⊢ T⟧          ⟹  emap h v ∈ V[κ,cm]^W _ n⟦mren h Ψ ⊢ T⟧          [Vm_rename]
      e ∈ E[κ,cm]^W _ n⟦Ψ ⊢ T ! d⟧^F    ⟹  emap h e ∈ E[κ,cm]^W _ n⟦mren h Ψ ⊢ T ! d⟧^F    [Em_rename]

    [mren h Ψ] renames every end of Ψ by h and keeps its entry, the
    protocol, the point, the counter and the tickets ([gren] on any map
    of ends). The proof is the forward simulation of compat/Rename.v. A
    creation of the renamed term is matched by a creation of a name fresh
    for Ψ and for the ends of the term, a received value and an argument
    are pulled back to fresh channels ([mpull_value]). The counter
    conditions read the protocols and counters of held ends only, and h
    is injective there, so they hold of the renamed environment
    ([ren_cact], [ren_fspare], [ren_cabove], [ren_plink], [ren_lok]). A
    call of a renamed closure reads its captured ends at counters given
    on the renamed ends, which [gpull] carries back along h. *)

From GV Require Export relation.MClosure compat.Rename.

(** ** Renaming any map of ends *)

Definition gren {Y : Type} (h : cend → cend) (m : gmap cend Y) : gmap cend Y :=
  list_to_map ((λ p : cend * Y, (h p.1, p.2)) <$> map_to_list m).

Abbreviation mren := (@gren mentry).

Lemma mpen_dom (Ψ : menv) : dom (mpen Ψ) = dom Ψ.
Proof. apply dom_fmap_L. Qed.
Lemma mctr_dom (Ψ : menv) : dom (mctr Ψ) = dom Ψ.
Proof. apply dom_fmap_L. Qed.
Lemma mctr_lookup (Ψ : menv) o : mctr Ψ !! o = snd <$> Ψ !! o.
Proof. unfold mctr. by rewrite lookup_fmap. Qed.

Lemma cnt_map cm (P Q : mode → Prop) : (∀ N, P N → Q N) → cnt cm P → cnt cm Q.
Proof. destruct cm; simpl; auto. Qed.

Section gren.
  Context {Y : Type}.
  Implicit Types (h g : cend → cend) (m : gmap cend Y).

  Lemma kinj_mono {Z : Type} h m (m1 : gmap cend Z) : dom m1 ⊆ dom m → kinj h m → kinj h m1.
  Proof.
    intros Hd Hk o1 o2 v1 v2 H1 H2 Heq.
    apply elem_of_dom_2 in H1, H2. apply Hd, elem_of_dom in H1 as [w1 W1], H2 as [w2 W2].
    exact (Hk o1 o2 w1 w2 W1 W2 Heq).
  Qed.

  Lemma renk_dom' h m m' : renk h m m' → dom m' = set_map h (dom m).
  Proof.
    intros [A B]. apply set_eq. intros o'. rewrite elem_of_map. split.
    - intros [v Hv]%elem_of_dom. destruct (B o' v Hv) as (o & -> & Ho).
      exists o. split; [done|]. by apply elem_of_dom_2 in Ho.
    - intros (o & -> & [v Hv]%elem_of_dom). apply elem_of_dom. eauto.
  Qed.

  Lemma gren_lookup_inv h m o' v : gren h m !! o' = Some v → ∃ o, o' = h o ∧ m !! o = Some v.
  Proof.
    intros H. apply elem_of_list_to_map_2 in H.
    apply list_elem_of_fmap in H as ([o v'] & Heq & Hin). simpl in Heq. simplify_eq.
    apply elem_of_map_to_list in Hin. eauto.
  Qed.

  Lemma gren_lookup h m o v : kinj h m → m !! o = Some v → gren h m !! h o = Some v.
  Proof.
    intros Hk Ho. apply elem_of_list_to_map_1.
    - assert (((λ p : cend * Y, (h p.1, p.2)) <$> map_to_list m).*1 = h <$> (map_to_list m).*1) as ->.
      { rewrite <-!list_fmap_compose. by apply list_fmap_ext. }
      apply NoDup_fmap_2_strong; [|apply NoDup_fst_map_to_list].
      intros o1 o2 (p1 & -> & Hp1)%list_elem_of_fmap (p2 & -> & Hp2)%list_elem_of_fmap Heq.
      destruct p1 as [o1 v1], p2 as [o2 v2]. apply elem_of_map_to_list in Hp1, Hp2.
      exact (Hk o1 o2 v1 v2 Hp1 Hp2 Heq).
    - apply list_elem_of_fmap. exists (o, v). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Lemma gren_renk h m : kinj h m → renk h m (gren h m).
  Proof. intros Hk. split; [intros; by apply gren_lookup|]. intros o' v H. by apply gren_lookup_inv. Qed.

  Lemma renk_gren h m m' : kinj h m → renk h m m' → gren h m = m'.
  Proof.
    intros Hk [A B]. apply map_eq. intros o'. destruct (gren h m !! o') eqn:E.
    - destruct (gren_lookup_inv _ _ _ _ E) as (o & -> & Ho). symmetry. by apply A.
    - destruct (m' !! o') eqn:E'; [|done]. destruct (B _ _ E') as (o & -> & Ho).
      by rewrite (gren_lookup h m o _ Hk Ho) in E.
  Qed.

  Lemma gren_lookup_held h m o v : kinj h m → o ∈ dom m → gren h m !! h o = Some v → m !! o = Some v.
  Proof.
    intros Hk [w Hw]%elem_of_dom H. destruct (gren_lookup_inv _ _ _ _ H) as (o1 & Heq & Ho1).
    rewrite <-(Hk o1 o v w Ho1 Hw (eq_sym Heq)). exact Ho1.
  Qed.

  Lemma gren_dom h m : kinj h m → dom (gren h m) = set_map h (dom m).
  Proof. intros Hk. by apply renk_dom', gren_renk. Qed.

  Lemma gren_empty h : gren h (∅ : gmap cend Y) = ∅.
  Proof. unfold gren. by rewrite map_to_list_empty. Qed.

  Lemma gren_singleton h o (v : Y) : gren h {[o := v]} = {[h o := v]}.
  Proof.
    assert (kinj h {[o := v]}) as Hk.
    { intros o1 o2 v1 v2 H1 H2 _. apply lookup_singleton_Some in H1 as [-> _].
      by apply lookup_singleton_Some in H2 as [-> _]. }
    apply renk_gren; [done|]. split.
    - intros o1 v1 (-> & ->)%lookup_singleton_Some. by rewrite lookup_singleton_eq.
    - intros o' v' (<- & ->)%lookup_singleton_Some. exists o. by rewrite lookup_singleton_eq.
  Qed.

  Lemma gren_insert h m o v : kinj h (<[o := v]> m) → gren h (<[o := v]> m) = <[h o := v]> (gren h m).
  Proof.
    intros Hk. assert (kinj h m) as Hk'.
    { intros o1 o2 v1 v2 H1 H2 Heq.
      destruct (decide (o1 = o)) as [->|N1]; destruct (decide (o2 = o)) as [->|N2]; [done| | |].
      - apply (Hk o o2 v v2); [by rewrite lookup_insert_eq|by rewrite lookup_insert_ne|done].
      - apply (Hk o1 o v1 v); [by rewrite lookup_insert_ne|by rewrite lookup_insert_eq|done].
      - apply (Hk o1 o2 v1 v2); [by rewrite lookup_insert_ne|by rewrite lookup_insert_ne|done]. }
    apply renk_gren; [done|]. split.
    - intros o1 v1 Ho1. destruct (decide (o1 = o)) as [->|Hne].
      + rewrite lookup_insert_eq in Ho1. simplify_eq. by rewrite lookup_insert_eq.
      + rewrite lookup_insert_ne in Ho1 by done. rewrite lookup_insert_ne; [by apply gren_lookup|].
        intros Heq. apply Hne. apply (Hk o1 o v1 v); [by rewrite lookup_insert_ne|by rewrite lookup_insert_eq|done].
    - intros o' v' Ho'. destruct (decide (h o = o')) as [<-|Hne].
      + rewrite lookup_insert_eq in Ho'. simplify_eq. exists o. by rewrite lookup_insert_eq.
      + rewrite lookup_insert_ne in Ho' by done. destruct (gren_lookup_inv _ _ _ _ Ho') as (o1 & -> & Ho1).
        exists o1. split; [done|]. rewrite lookup_insert_ne; [done|]. by intros ->.
  Qed.

  Lemma gren_delete h m o : kinj h m → o ∈ dom m → gren h (delete o m) = delete (h o) (gren h m).
  Proof.
    intros Hk [w Ho]%elem_of_dom.
    assert (kinj h (delete o m)) as Hk' by (apply (kinj_mono _ m); [set_solver|done]).
    apply renk_gren; [done|]. split.
    - intros o1 v1 (Hne & Ho1)%lookup_delete_Some. rewrite lookup_delete_ne; [by apply gren_lookup|].
      intros Heq. apply Hne. exact (Hk o o1 w v1 Ho Ho1 Heq).
    - intros o' v' (Hne & Ho')%lookup_delete_Some. destruct (gren_lookup_inv _ _ _ _ Ho') as (o1 & -> & Ho1).
      exists o1. split; [done|]. rewrite lookup_delete_ne; [done|]. by intros ->.
  Qed.

  Lemma gren_union h m1 m2 : kinj h (m1 ∪ m2) → gren h (m1 ∪ m2) = gren h m1 ∪ gren h m2.
  Proof.
    intros Hk.
    assert (kinj h m1) as K1 by (apply (kinj_mono _ (m1 ∪ m2)); [rewrite dom_union_L; set_solver|done]).
    assert (kinj h m2) as K2 by (apply (kinj_mono _ (m1 ∪ m2)); [rewrite dom_union_L; set_solver|done]).
    apply renk_gren; [done|]. split.
    - intros o v Ho. apply lookup_union_Some_raw in Ho as [Ho|[Hn Ho]].
      + apply lookup_union_Some_l. by apply gren_lookup.
      + rewrite lookup_union_r; [by apply gren_lookup|]. apply eq_None_not_Some. intros [w Hw].
        destruct (gren_lookup_inv _ _ _ _ Hw) as (o1 & Heq & Ho1).
        assert (o1 = o) as -> by (apply (Hk o1 o w v); [by apply lookup_union_Some_l|
          by rewrite lookup_union_r|done]). by rewrite Ho1 in Hn.
    - intros o' v Ho'. apply lookup_union_Some_raw in Ho' as [Ho'|[Hn Ho']];
        destruct (gren_lookup_inv _ _ _ _ Ho') as (o & -> & Ho); exists o; split; try done.
      + by apply lookup_union_Some_l.
      + destruct (m1 !! o) as [w|] eqn:E1; [|by rewrite lookup_union_r].
        by rewrite (gren_lookup h m1 o w K1 E1) in Hn.
  Qed.

  Lemma gren_disjoint h m1 m2 : kinj h (m1 ∪ m2) → m1 ##ₘ m2 → gren h m1 ##ₘ gren h m2.
  Proof.
    intros Hk Hd. apply map_disjoint_spec. intros o' v1 v2 H1 H2.
    destruct (gren_lookup_inv _ _ _ _ H1) as (o1 & -> & Ho1).
    destruct (gren_lookup_inv _ _ _ _ H2) as (o2 & Heq & Ho2).
    assert (o2 = o1) as ->.
    { apply (Hk o2 o1 v2 v1); [|by apply lookup_union_Some_l|done].
      apply lookup_union_Some; [done|by right]. }
    by apply (map_disjoint_spec m1 m2) with o1 v1 v2 in Hd.
  Qed.

  Lemma gren_ext h g m : (∀ o, o ∈ dom m → h o = g o) → gren h m = gren g m.
  Proof.
    intros H. unfold gren. f_equal. apply list_fmap_ext. intros i [o v] Hi. simpl.
    rewrite H; [done|]. apply elem_of_dom_2 with v. apply elem_of_map_to_list.
    by eapply list_elem_of_lookup_2.
  Qed.

  Lemma gren_id h m : (∀ o, o ∈ dom m → h o = o) → gren h m = m.
  Proof.
    intros H. rewrite (gren_ext h id m H). apply renk_gren; [apply kinj_id|apply renk_id].
  Qed.

  Lemma gren_gren g h m : kinj h m → kinj g (gren h m) → gren g (gren h m) = gren (g ∘ h) m.
  Proof.
    intros Hh Hg. symmetry. apply renk_gren; [eapply kinj_compose; [by apply gren_renk|done|done]|].
    eapply renk_compose; apply gren_renk; done.
  Qed.

End gren.

Lemma gren_fmap {Y Z : Type} (f : Y → Z) (h : cend → cend) (m : gmap cend Y) : kinj h m → gren h (f <$> m) = f <$> gren h m.
  Proof.
    intros Hk. apply renk_gren.
    - apply (kinj_mono _ m); [by rewrite dom_fmap_L|done].
    - split.
      + intros o v (w & <- & Hw)%lookup_fmap_Some. rewrite lookup_fmap. by rewrite (gren_lookup h m o w Hk Hw).
      + intros o' v (w & <- & Hw)%lookup_fmap_Some. destruct (gren_lookup_inv _ _ _ _ Hw) as (o & -> & Ho).
        exists o. split; [done|]. by rewrite lookup_fmap, Ho.
  Qed.

(** The renaming of an environment of the relation is [kren]. *)
Lemma gren_kren h (Θ : senv) : gren h Θ = kren h Θ.
Proof. done. Qed.

Lemma mproj_mren h Ψ : kinj h Ψ → mproj (mren h Ψ) = kren h (mproj Ψ).
Proof. intros Hk. unfold mproj. rewrite <-gren_kren. by rewrite gren_fmap. Qed.

Lemma mpen_mren h Ψ : kinj h Ψ → mpen (mren h Ψ) = gren h (mpen Ψ).
Proof. intros Hk. unfold mpen. by rewrite gren_fmap. Qed.

Lemma mctr_mren h Ψ : kinj h Ψ → mctr (mren h Ψ) = gren h (mctr Ψ).
Proof. intros Hk. unfold mctr. by rewrite gren_fmap. Qed.

Lemma mtick_mren h Ψ : kinj h Ψ → mtick (mren h Ψ) = mren h (mtick Ψ).
Proof. intros Hk. unfold mtick. by rewrite gren_fmap. Qed.

Lemma kinj_mproj h Ψ : kinj h Ψ ↔ kinj h (mproj Ψ).
Proof. split; apply kinj_mono; by rewrite dom_mproj. Qed.

(** ** The counter conditions under a renaming *)

Section ren_counters.
  Implicit Types (h : cend → cend) (Ψ : menv).

  Lemma ren_idle h Ψ o : kinj h Ψ → idle_at (mpen Ψ) o → idle_at (mpen (mren h Ψ)) (h o).
  Proof.
    intros Hk (S & HS & Hi). exists S. split; [|done]. rewrite mpen_mren by done.
    apply gren_lookup; [|done]. apply (kinj_mono _ Ψ); [by rewrite mpen_dom|done].
  Qed.

  Lemma ren_idle_inv h Ψ o' : kinj h Ψ → idle_at (mpen (mren h Ψ)) o' → ∃ o, o' = h o ∧ idle_at (mpen Ψ) o.
  Proof.
    intros Hk (S & HS & Hi). rewrite mpen_mren in HS by done.
    destruct (gren_lookup_inv _ _ _ _ HS) as (o & -> & Ho). exists o. split; [done|]. by exists S.
  Qed.

  Lemma ren_idle_held h Ψ o : kinj h Ψ → o ∈ dom Ψ → idle_at (mpen (mren h Ψ)) (h o) → idle_at (mpen Ψ) o.
  Proof.
    intros Hk Ho Hi. destruct (ren_idle_inv h Ψ (h o) Hk Hi) as (o1 & Heq & Hi1).
    destruct Hi1 as (S & HS & HSi). exists S. split; [|done].
    assert (o1 ∈ dom Ψ) as Ho1 by (apply elem_of_dom_2 in HS; by rewrite mpen_dom in HS).
    apply elem_of_dom in Ho as [w Hw], Ho1 as [w1 Hw1]. by rewrite (Hk o o1 w w1 Hw Hw1 Heq).
  Qed.

  Lemma ren_ctr_lookup h Ψ o' f : kinj h Ψ → mctr (mren h Ψ) !! o' = Some f →
    ∃ o, o' = h o ∧ mctr Ψ !! o = Some f.
  Proof. intros Hk H. rewrite mctr_mren in H by done. by apply gren_lookup_inv. Qed.

  Lemma ren_ctr_lookup_held h Ψ o f : kinj h Ψ → o ∈ dom Ψ → mctr (mren h Ψ) !! h o = Some f →
    mctr Ψ !! o = Some f.
  Proof.
    intros Hk Ho H. rewrite mctr_mren in H by done.
    apply gren_lookup_held in H; [done| |by rewrite mctr_dom].
    apply (kinj_mono _ Ψ); [by rewrite mctr_dom|done].
  Qed.

  Lemma ren_fspare h Ψ M : kinj h Ψ → M ⊆ dom Ψ →
    fspare (mpen Ψ) (mctr Ψ) M → fspare (mpen (mren h Ψ)) (mctr (mren h Ψ)) (set_map h M).
  Proof.
    intros Hk HM Hs o' f Ho' Hf Hi. apply elem_of_map in Ho' as (o & -> & Ho).
    apply (Hs o f Ho); [by apply (ren_ctr_lookup_held h Ψ); [done|set_solver|]|].
    intros Hi2. by apply Hi, ren_idle.
  Qed.

  Lemma ren_cabove h Ψ a : kinj h Ψ → cabove a (mpen Ψ) (mctr Ψ) → cabove a (mpen (mren h Ψ)) (mctr (mren h Ψ)).
  Proof.
    intros Hk Hc o' f Hf Hi. destruct (ren_ctr_lookup _ _ _ _ Hk Hf) as (o & -> & Ho).
    apply (Hc o f Ho). intros Hi2. by apply Hi, ren_idle.
  Qed.

  Lemma ren_cact h Ψ d o : kinj h Ψ → cact d (mpen Ψ) (mctr Ψ) o → cact d (mpen (mren h Ψ)) (mctr (mren h Ψ)) (h o).
  Proof.
    intros Hk (Hi & Ho & Hs & H1). assert (o ∈ dom Ψ) as HoΨ by (by rewrite <-mctr_dom).
    split_and!.
    - intros Hi2. by apply Hi, (ren_idle_held h Ψ o Hk HoΨ).
    - rewrite mctr_dom, gren_dom by done. apply elem_of_map. by exists o.
    - intros o' f Ho' Hf Hi'. destruct (ren_ctr_lookup _ _ _ _ Hk Hf) as (o1 & -> & Ho1).
      apply (Hs o1 f); [|done|intros Hi2; by apply Hi', ren_idle].
      apply elem_of_difference. split; [by eapply elem_of_dom_2|].
      intros ->%elem_of_singleton. set_solver.
    - done.
  Qed.

  Lemma ren_plink h Ψ os : kinj h Ψ → plink (mpen Ψ) os → plink (mpen (mren h Ψ)) (set_map h os).
  Proof.
    intros Hk (o1 & o2 & S1 & S2 & -> & Hne & H1 & H2 & Hs). exists (h o1), (h o2), S1, S2.
    assert (kinj h (mpen Ψ)) as Hk' by (apply (kinj_mono _ Ψ); [by rewrite mpen_dom|done]).
    split_and!.
    - by rewrite set_map_union_L, !set_map_singleton_L.
    - intros Heq. apply Hne. exact (Hk' o1 o2 S1 S2 H1 H2 Heq).
    - rewrite mpen_mren by done. by apply gren_lookup.
    - rewrite mpen_mren by done. by apply gren_lookup.
    - done.
  Qed.

  Lemma ren_lok h Ψ os : kinj h Ψ → os ⊆ dom Ψ → lok (mctr Ψ) os → lok (mctr (mren h Ψ)) (set_map h os).
  Proof.
    intros Hk Hos Hl q1 q2 p1 p2 Hq Hne G1 G2.
    destruct (ren_ctr_lookup _ _ _ _ Hk G1) as (r1 & -> & R1).
    destruct (ren_ctr_lookup _ _ _ _ Hk G2) as (r2 & -> & R2).
    assert (∀ r, r ∈ dom Ψ → h r ∈ set_map (D:=gset cend) h os → r ∈ os) as Hpre.
    { intros r Hr (r' & Heq & Hr')%elem_of_map.
      assert (r' ∈ dom Ψ) as Hr'd by set_solver.
      apply elem_of_dom in Hr as [w Hw], Hr'd as [w' Hw']. by rewrite (Hk r r' w w' Hw Hw' Heq). }
    assert (r1 ∈ dom Ψ) as D1 by (rewrite <-mctr_dom; by eapply elem_of_dom_2).
    assert (r2 ∈ dom Ψ) as D2 by (rewrite <-mctr_dom; by eapply elem_of_dom_2).
    assert (r1 ∈ os) as E1 by (apply Hpre; [done|rewrite Hq; set_solver]).
    assert (r2 ∈ os) as E2 by (apply Hpre; [done|rewrite Hq; set_solver]).
    assert (r1 ≠ r2) as Hne' by (by intros ->).
    assert (∀ x, x ∈ os → h x ∈ ({[h r1]} ∪ {[h r2]} : gset cend)) as Hall.
    { intros x Hx. rewrite <-Hq. apply elem_of_map. by exists x. }
    apply (Hl r1 r2 p1 p2); [|done|done|done].
    apply set_eq. intros x. split; [intros Hx|set_solver].
    pose proof (Hall x Hx) as Hhx. assert (x ∈ dom Ψ) as Dx by set_solver.
    apply elem_of_dom in Dx as [wx Wx], D1 as [w1 W1], D2 as [w2 W2].
    apply elem_of_union in Hhx as [Hx1|Hx2]; apply elem_of_singleton in Hx1 || apply elem_of_singleton in Hx2.
    - apply elem_of_union_l, elem_of_singleton. exact (Hk x r1 wx w1 Wx W1 Hx1).
    - apply elem_of_union_r, elem_of_singleton. exact (Hk x r2 wx w2 Wx W2 Hx2).
  Qed.

  (** The captured ends of a renamed closure, read back along h. *)
  Definition gpull (h : cend → cend) (Ψ Ψ0' : menv) : menv := map_imap (λ o _, Ψ0' !! h o) Ψ.

  Lemma gpull_facts h Ψ Ψ0' :
    kinj h Ψ → mproj Ψ0' = mproj (mren h Ψ) →
    dom (gpull h Ψ Ψ0') = dom Ψ ∧ mren h (gpull h Ψ Ψ0') = Ψ0' ∧ mproj (gpull h Ψ Ψ0') = mproj Ψ ∧
    (∀ o, mctr (gpull h Ψ Ψ0') !! o = (Ψ !! o) ≫= λ _, mctr Ψ0' !! h o).
  Proof.
    intros Hk Hp.
    assert (∀ o, o ∈ dom Ψ → is_Some (Ψ0' !! h o)) as Hin.
    { intros o [w Hw]%elem_of_dom. apply (f_equal dom) in Hp. rewrite !dom_mproj, gren_dom in Hp by done.
      apply elem_of_dom. rewrite Hp. apply elem_of_map. exists o. split; [done|by eapply elem_of_dom_2]. }
    assert (∀ o, gpull h Ψ Ψ0' !! o = (Ψ !! o) ≫= λ _, Ψ0' !! h o) as Hl.
    { intros o. unfold gpull. by rewrite map_lookup_imap. }
    assert (dom (gpull h Ψ Ψ0') = dom Ψ) as Hd.
    { apply set_eq. intros o. rewrite !elem_of_dom, Hl. destruct (Ψ !! o) eqn:E; simpl.
      - split; [intros _; by eexists|intros _; apply Hin; by eapply elem_of_dom_2].
      - split; intros []; done. }
    assert (kinj h (gpull h Ψ Ψ0')) as Hk' by (apply (kinj_mono _ Ψ); [by rewrite Hd|done]).
    split_and!.
    - done.
    - apply renk_gren; [done|]. split.
      + intros o v. rewrite Hl. destruct (Ψ !! o); simpl; [done|discriminate].
      + intros o' v Hv. assert (o' ∈ dom (mren h Ψ)) as Ho'.
        { rewrite <-dom_mproj, <-Hp, dom_mproj. by eapply elem_of_dom_2. }
        rewrite gren_dom in Ho' by done. apply elem_of_map in Ho' as (o & -> & Ho).
        exists o. split; [done|]. rewrite Hl. apply elem_of_dom in Ho as [w Hw]. by rewrite Hw.
    - apply map_eq. intros o. rewrite !lookup_mproj, Hl.
      destruct (Ψ !! o) as [w|] eqn:E; simpl; [|done].
      assert (mproj Ψ0' !! h o = Some w.1) as Hpo.
      { rewrite Hp, (mproj_mren h Ψ Hk). apply kren_lookup; [by apply kinj_mproj|]. by rewrite lookup_mproj, E. }
      rewrite lookup_mproj in Hpo. exact Hpo.
    - intros o. rewrite mctr_lookup, Hl. destruct (Ψ !! o); simpl; [|done]. by rewrite mctr_lookup.
  Qed.

  Lemma gpull_ccall h Ψ Ψ0' a :
    kinj h Ψ → mproj Ψ0' = mproj (mren h Ψ) →
    ccall a (mctr (mren h Ψ)) (mctr Ψ0') → ccall a (mctr Ψ) (mctr (gpull h Ψ Ψ0')).
  Proof.
    intros Hk Hp [Hd Hc]. destruct (gpull_facts h Ψ Ψ0' Hk Hp) as (Hdom & _ & _ & Hl).
    split; [by rewrite !mctr_dom|]. intros o f f' Hf Hf'.
    rewrite Hl in Hf'. rewrite mctr_lookup in Hf. apply fmap_Some in Hf as (en & Hen & ->).
    rewrite Hen in Hf'. simpl in Hf'.
    apply (Hc (h o)); [|done]. rewrite mctr_mren by done. apply gren_lookup.
    - apply (kinj_mono _ Ψ); [by rewrite mctr_dom|done].
    - by rewrite mctr_lookup, Hen.
  Qed.
End ren_counters.

(** ** Creations, steps on held ends and readiness *)

Lemma kinj_cmap' {Y : Type} (kc : chan → chan) (Yc : gset chan) (m : gmap cend Y) :
  set_map ech (dom m) ⊆ Yc → (∀ c1 c2, c1 ∈ Yc → c2 ∈ Yc → kc c1 = kc c2 → c1 = c2) →
  kinj (cmap kc) m.
Proof.
  intros HY Hi o1 o2 v1 v2 H1 H2 Heq.
  assert (ech o1 ∈ Yc) as Y1 by (apply HY, elem_of_map; exists o1; split; [done|by eapply elem_of_dom_2]).
  assert (ech o2 ∈ Yc) as Y2 by (apply HY, elem_of_map; exists o2; split; [done|by eapply elem_of_dom_2]).
  destruct o1 as [c1|c1], o2 as [c2|c2]; simpl in *; simplify_eq; f_equal; by apply Hi.
Qed.

Lemma mren_mnew h h' Ψ c c'' S x m1 m2 :
  kinj h Ψ → cfresh c (mproj (mren h Ψ)) → cfresh c'' (mproj Ψ) →
  h' (EPos c'') = EPos c → h' (ENeg c'') = ENeg c → (∀ o, o ∈ dom Ψ → h' o = h o) →
  kinj h' (mnew c'' S x m1 m2 Ψ) ∧ mren h' (mnew c'' S x m1 m2 Ψ) = mnew c S x m1 m2 (mren h Ψ).
Proof.
  intros Hk [Hc1 Hc2] [Hd1 Hd2] Hp Hn Hext.
  rewrite dom_mproj in Hc1, Hc2, Hd1, Hd2. rewrite gren_dom in Hc1, Hc2 by done.
  assert (kinj h' Ψ) as Hk'.
  { intros o1 o2 v1 v2 H1 H2 Heq. rewrite !Hext in Heq by (by eapply elem_of_dom_2).
    exact (Hk o1 o2 v1 v2 H1 H2 Heq). }
  assert (kinj h' (<[ENeg c'' := ((dual S, x‾), (m2.1, m2))]> Ψ)) as Hk2.
  { rewrite insert_union_singleton_l. apply kinj_union; [|done|].
    - intros o1 o2 v1 v2 H1 H2 _. apply lookup_singleton_Some in H1 as [<- _].
      by apply lookup_singleton_Some in H2 as [<- _].
    - intros o1 o2 Ho1 Ho2. rewrite dom_singleton_L, elem_of_singleton in Ho1. subst o1.
      rewrite Hn, Hext by done. intros Heq. apply Hc2. apply elem_of_map. by exists o2. }
  assert (kinj h' (mnew c'' S x m1 m2 Ψ)) as Hk1.
  { unfold mnew. rewrite insert_union_singleton_l. apply kinj_union; [|done|].
    - intros o1 o2 v1 v2 H1 H2 _. apply lookup_singleton_Some in H1 as [<- _].
      by apply lookup_singleton_Some in H2 as [<- _].
    - intros o1 o2 Ho1 Ho2. rewrite dom_singleton_L, elem_of_singleton in Ho1. subst o1. rewrite Hp.
      rewrite dom_insert_L in Ho2. apply elem_of_union in Ho2 as [->%elem_of_singleton|Ho2].
      + rewrite Hn. done.
      + rewrite Hext by done. intros Heq. apply Hc1. apply elem_of_map. by exists o2. }
  split; [done|]. unfold mnew. rewrite gren_insert by done. rewrite gren_insert by done.
  rewrite Hp, Hn. by rewrite (gren_ext h' h Ψ Hext).
Qed.

Lemma Em_sends_any κ cm n W Ψ T F d e σ e' :
  Em κ cm n W Ψ T F d e → tstep e (LSess σ) e' → sends σ ⊆ dom Ψ.
Proof.
  intros HE Hst. pose proof (Em_step κ cm n W W Ψ T F d e _ e' HE (wext_refl W) Hst) as H.
  destruct σ as [o w|o w|o|o i|o i|os]; simpl in H |- *.
  - destruct H as (? & ? & ? & ? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
  - destruct H as (? & ? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
  - destruct H as (? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
  - destruct H as (? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
  - destruct H as (? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
  - destruct H as (o1 & o2 & ? & ? & ? & ? & ? & -> & _ & H1 & H2 & _).
    apply elem_of_dom_2 in H1. apply elem_of_dom_2 in H2. set_solver.
Qed.

Lemma mready_rename W Ψ F e h :
  kinj h Ψ → (∀ σ e', tstep e (LSess σ) e' → sends σ ⊆ dom Ψ) →
  ready _ W(mproj Ψ ∣ F, e) → ready _ W(mproj (mren h Ψ) ∣ F, emap h e).
Proof.
  intros Hk Hs H. rewrite mproj_mren by done. apply ready_rename; [by apply kinj_mproj| |done].
  intros σ e' Hst. rewrite dom_mproj. by apply (Hs σ e').
Qed.

(** ** V and E under a renaming *)

Section mrel.
  Context (κ : ctable) (cm : option mode).

  Definition VRm n T : Prop :=
    ∀ W Ψ v h, kinj h Ψ → Vm κ cm n W Ψ T v → Vm κ cm n W (mren h Ψ) T (emap h v).
  Definition ERm n T : Prop :=
    ∀ W Ψ F d e h, kinj h Ψ → Em κ cm n W Ψ T F d e → Em κ cm n W (mren h Ψ) T F d (emap h e).

  (** An incoming value of the renamed term, pulled back to fresh
      channels. *)
  Lemma mpull_value n W T1 h Ψ Ψw w (X : gset chan) :
    VRm n T1 → kinj h Ψ → set_map ech (dom Ψ) ⊆ X →
    mren h Ψ ##ₘ Ψw → Vm κ cm n W Ψw T1 w →
    ∃ h' w0 Ψ0, Vm κ cm n W Ψ0 T1 w0 ∧ Ψ ##ₘ Ψ0 ∧ emap h' w0 = w ∧
      (∀ o, ech o ∈ X → h' o = h o) ∧ kinj h' (Ψ ∪ Ψ0) ∧ mren h' Ψ0 = Ψw ∧
      (∀ o, o ∈ dom Ψ0 → ech o ∉ X).
  Proof.
    intros HV Hk HX Hd Hw.
    destruct (fresh_pull h (set_map ech (dom Ψw) ∪ fchans w) X) as (kc & h' & K1 & K2 & K3 & K4 & K5).
    assert (kinj (cmap kc) Ψw) as Hkk by (eapply kinj_cmap'; [apply union_subseteq_l|done]).
    assert (∀ o, o ∈ dom Ψw → h' (cmap kc o) = o) as Hback.
    { intros o Ho. apply K3. apply elem_of_union_l, elem_of_map. by exists o. }
    assert (∀ o, o ∈ fends w → h' (cmap kc o) = o) as Hbackw.
    { intros o Ho. apply K3. apply elem_of_union_r. unfold fchans. apply elem_of_map. by exists o. }
    assert (∀ o, o ∈ dom Ψ → h' o = h o) as Hext.
    { intros o Ho. apply K4, HX, elem_of_map. by exists o. }
    assert (Ψ ##ₘ mren (cmap kc) Ψw) as Hd0.
    { apply map_disjoint_spec. intros o v1 v2 H1 H2.
      apply elem_of_dom_2 in H2. rewrite gren_dom in H2 by done.
      apply elem_of_map in H2 as (o1 & -> & Ho1).
      apply (K1 (ech o1)); [apply elem_of_union_l, elem_of_map; by exists o1|].
      rewrite <-ech_cmap. apply HX, elem_of_map. eexists; split; [reflexivity|by eapply elem_of_dom_2]. }
    assert (kinj h' (Ψ ∪ mren (cmap kc) Ψw)) as Hk'.
    { apply kinj_union.
      - intros o1 o2 v1 v2 H1 H2 Heq.
        rewrite !Hext in Heq by (by eapply elem_of_dom_2). exact (Hk o1 o2 v1 v2 H1 H2 Heq).
      - intros o1 o2 v1 v2 H1 H2 Heq.
        destruct (gren_lookup_inv _ _ _ _ H1) as (a1 & -> & A1).
        destruct (gren_lookup_inv _ _ _ _ H2) as (a2 & -> & A2).
        rewrite !Hback in Heq by (by eapply elem_of_dom_2). by subst.
      - intros o1 o2 Ho1 Ho2. rewrite Hext by done.
        rewrite gren_dom in Ho2 by done. apply elem_of_map in Ho2 as (a & -> & Ha).
        rewrite Hback by done. intros Heq.
        apply elem_of_dom in Ha as [v Hv]. apply elem_of_dom in Ho1 as [u Hu].
        apply (proj1 (map_disjoint_spec (mren h Ψ) Ψw) Hd (h o1) u v); [by apply gren_lookup|].
        by rewrite Heq. }
    exists h', (emap (cmap kc) w), (mren (cmap kc) Ψw). split_and!.
    - by apply HV.
    - done.
    - rewrite emap_emap. rewrite <-(emap_id w) at 2. apply emap_ext_on.
      intros o Ho. by apply Hbackw.
    - done.
    - done.
    - rewrite gren_gren; [|done|].
      + apply gren_id. intros o Ho. apply Hback, Ho.
      + eapply kinj_mono; [|exact Hk']. rewrite dom_union_L. set_solver.
    - intros o Ho. rewrite gren_dom in Ho by done. apply elem_of_map in Ho as (o1 & -> & Ho1).
      rewrite ech_cmap. apply K1. apply elem_of_union_l, elem_of_map. by exists o1.
  Qed.

  (** One level of V, given E where the arrow reads it. *)
  Lemma MV_step n T :
    (∀ j, olt j n → ∀ T, VRm j T ∧ ERm j T) →
    (∀ T', tsize T' < tsize T → ∀ j, ole j n → VRm j T') →
    (c_beta κ = 0 → ∀ U, tsize U < tsize T → ∀ j, ole j n → ERm j U) →
    VRm n T.
  Proof.
    intros IHl IHt IHe W Ψ v h Hk.
    destruct T as [|ub lb c T1 U a0|T1 U|T1 U|ub c U|s x a0 mt0|m T1|m T1|kk T1|lb C T1 ac|lb C T1].
    - intros [-> ->]%Vm_unit_iff. apply Vm_unit_iff. by rewrite gren_empty.
    - intros (e & -> & Hlb & Hc & H)%Vm_lolli_iff. apply Vm_lolli_iff.
      exists (emap h e). split_and!.
      + done.
      + rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
      + revert Hc. apply cnt_map. intros _. by apply ren_cabove.
      + intros W' j Ψ0' Ψw w F HW Hj Hd Hub Hp Hc' Hw.
        assert (VRm j T1) as HV1.
        { apply IHt; [simpl; lia|exact (oadd_le_l _ _ _ Hj)]. }
        assert (ERm j U) as HEU.
        { destruct (decide (c_beta κ = 0)) as [Hb|Hb]; [apply IHe; [done|simpl; lia|exact (oadd_le_l _ _ _ Hj)]|].
          by apply IHl, (oadd_lt _ _ _ Hb Hj). }
        destruct (gpull_facts h Ψ Ψ0' Hk Hp) as (Hdom & Hren0 & Hp0 & _).
        assert (kinj h (gpull h Ψ Ψ0')) as Hkc by (apply (kinj_mono _ Ψ); [by rewrite Hdom|done]).
        destruct (mpull_value j W' T1 h (gpull h Ψ Ψ0') Ψw w (set_map ech (dom Ψ) ∪ fchans e) HV1 Hkc
          ltac:(rewrite Hdom; set_solver) ltac:(by rewrite Hren0) Hw)
          as (h' & w0 & Ψ0 & Hw0 & Hd0 & Hww & Hext & Hk' & Hren & _).
        assert (emap h' e = emap h e) as He.
        { apply emap_ext_on. intros o Ho. apply Hext. apply elem_of_union_r, elem_of_fchans. by exists o. }
        assert (cnt cm (λ _, ccall a0 (mctr Ψ) (mctr (gpull h Ψ Ψ0')))) as Hcc.
        { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
        pose proof (H W' j (gpull h Ψ Ψ0') Ψ0 w0 F HW Hj Hd0 Hub Hp0 Hcc Hw0) as HE.
        pose proof (HEU W' _ F c _ h' Hk' HE) as HR.
        rewrite emap_subst1, Hww, He, gren_union in HR by done.
        rewrite (gren_ext h' h (gpull h Ψ Ψ0')) in HR.
        * by rewrite Hren0, Hren in HR.
        * intros o Ho. apply Hext. apply elem_of_union_l, elem_of_map. exists o. by rewrite <-Hdom.
    - intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2)%Vm_prod_iff. apply Vm_prod_iff.
      exists (emap h v1), (emap h v2), (mren h Ψ1), (mren h Ψ2).
      split_and!; [done|by apply gren_disjoint|by apply gren_union| |].
      + apply IHt; [simpl; lia|apply ole_refl| |done]. eapply kinj_mono; [|exact Hk]. rewrite dom_union_L. set_solver.
      + apply IHt; [simpl; lia|apply ole_refl| |done]. eapply kinj_mono; [|exact Hk]. rewrite dom_union_L. set_solver.
    - intros [(v' & -> & H)|(v' & -> & H)]%Vm_sum_iff; apply Vm_sum_iff; [left|right]; exists (emap h v');
        (split; [done|]); (apply IHt; [simpl; lia|apply ole_refl|done|done]).
    - intros (-> & e & -> & H)%Vm_box_iff. apply Vm_box_iff. rewrite gren_empty.
      split; [done|]. exists (emap h e). split_and!; [done|].
      intros W' j F HW Hj Hub.
      assert (olt j n) as Hjn.
      { pose proof (c_force_pos κ) as Hcf. apply (oadd_lt _ (c_force κ)); [lia|exact Hj]. }
      replace (subst1 (EBox (emap h e)) (emap h e)) with (emap h (subst1 (EBox e) e)) by (by rewrite emap_subst1).
      rewrite <-(gren_empty (Y:=mentry) h).
      apply (proj2 (IHl j Hjn _)); [apply kinj_nil|by apply H].
    - intros (o & s' & fm & -> & -> & Hs & Hc)%Vm_sess_iff. apply Vm_sess_iff. exists (h o), s', fm.
      by rewrite gren_singleton.
    - intros (xs & Hxs & H)%Vm_exp_iff. apply Vm_exp_iff. exists xs. split; [done|].
      apply IHt; [|apply ole_refl|done|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vm_allp_iff in H. rewrite Vm_allp_iff. intros xs Hxs.
      apply IHt; [|apply ole_refl|done|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - intros H. rewrite Vm_alls_iff in H. rewrite Vm_alls_iff. intros ss Hss Hsc Hsi.
      apply IHt; [|apply ole_refl|done|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - intros (Hv & Hlb & Hc & H)%Vm_imp_iff. apply Vm_imp_iff.
      split_and!.
      + by rewrite is_val_emap.
      + rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
      + revert Hc. apply cnt_map. intros _. by apply ren_cabove.
      + intros W' Ψ0' HW HC Hp Hc'.
        destruct (gpull_facts h Ψ Ψ0' Hk Hp) as (Hdom & Hren0 & Hp0 & _).
        assert (kinj h (gpull h Ψ Ψ0')) as Hkc by (apply (kinj_mono _ Ψ); [by rewrite Hdom|done]).
        assert (cnt cm (λ _, ccall ac (mctr Ψ) (mctr (gpull h Ψ Ψ0')))) as Hcc.
        { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
        pose proof (H W' (gpull h Ψ Ψ0') HW HC Hp0 Hcc) as HV0.
        rewrite <-Hren0. apply IHt; [|apply ole_refl|done|done]. simpl. lia.
    - intros (Hlb & HC & H)%Vm_and_iff. apply Vm_and_iff.
      rewrite mproj_mren, kren_heads; [|by apply kinj_mproj|done].
      split_and!; [done|done|]. apply IHt; [|apply ole_refl|done|done]. simpl. lia.
  Qed.

  (** One level of E at T, given V at T and at the payloads of free sends. *)
  Lemma ME_step n T :
    (∀ j, olt j n → ∀ T, VRm j T ∧ ERm j T) → VRm n T → VRm n TUnit →
    (c_give κ = 0 → ∀ T', VRm n T') →
    ERm n T.
  Proof.
    intros IHl HVT HVU HVP.
    intros W Ψ F d e h Hk HE.
    cut (∀ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e → T0 = T ∨ T0 = TUnit →
           ∀ h, kinj h Ψ → Em κ cm n W (mren h Ψ) T0 F d (emap h e));
      [intros H; by apply (H W Ψ T F d e HE (or_introl eq_refl))|].
    clear W Ψ F d e h Hk HE.
    refine (Em_ind κ cm n _ _). intros W Ψ T0 F d e Hb HT0 h Hk.
    assert (VRm n T0) as HV0 by (destruct HT0 as [->| ->]; done).
    assert (Em κ cm n W Ψ T0 F d e) as HE.
    { apply Em_iff. revert Hb. apply MEbody_mapX. by intros ? ? ? ? ? ? [? _]. }
    set (X := set_map (D:=gset chan) ech (dom Ψ) ∪ fchans e).
    assert (∀ o, o ∈ dom Ψ → ech o ∈ X) as HXd.
    { intros o Ho. apply elem_of_union_l, elem_of_map. by exists o. }
    assert (∀ h', (∀ o, ech o ∈ X → h' o = h o) → emap h' e = emap h e) as Hee.
    { intros h' Hh'. apply emap_ext_on. intros o Ho. apply Hh'.
      apply elem_of_union_r, elem_of_fchans. by exists o. }
    assert (∀ c, c ∉ X → cfresh c (mproj Ψ)) as Hcf.
    { intros c Hc. unfold cfresh. rewrite dom_mproj.
      split; intros Hin; apply Hc, elem_of_union_l, elem_of_map; eexists; (split; [|exact Hin]); done. }
    apply Em_iff, MEbody_intro. intros W1 HW1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ Hb HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    assert (∀ σ e', tstep e (LSess σ) e' → sends σ ⊆ dom Ψ) as Hsends.
    { intros σ e' Hst. exact (Em_sends_any κ cm n W Ψ T0 F d e σ e' HE Hst). }
    assert (∀ Wx c Ψ' d' e' h', kinj h' Ψ' →
      mat_cost_E n c (Em κ cm) (λ W Ψ T0 F d e, Em κ cm n W Ψ T0 F d e ∧
          (T0 = T ∨ T0 = TUnit → ∀ h, kinj h Ψ → Em κ cm n W (mren h Ψ) T0 F d (emap h e)))
        Wx Ψ' T0 F d' e' →
      mat_cost_E n c (Em κ cm) (Em κ cm n) Wx (mren h' Ψ') T0 F d' (emap h' e')) as HacW.
    { intros Wx c Ψ' d' e' h' Hk' [A1 A2]. split.
      - intros Hc. destruct (A1 Hc) as [_ HΦ]. by apply HΦ.
      - intros Hc j Hj. apply (proj2 (IHl j (oadd_lt _ _ _ Hc Hj) T0)); [done|]. by apply A2. }
    pose proof (HacW W1) as Hac.
    assert (∀ (M : menv) o v, dom M ⊆ dom Ψ → o ∈ dom Ψ → kinj h (<[o := v]> M)) as Hkins.
    { intros M o v HM Ho. eapply kinj_mono; [|exact Hk]. rewrite dom_insert_L. set_solver. }
    assert (∀ (M : menv), dom M ⊆ dom Ψ → kinj h M) as Hksub.
    { intros M HM. by eapply kinj_mono. }
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - (* (stop) *)
      intros Hi. apply irred_emap in Hi. apply HV0; [done|]. by apply Hs.
    - (* (ready) *)
      intros Hni. apply mready_rename; [done|done|]. apply Hr. intros Hi. by apply Hni, irred_emap.
    - (* O-Beta *)
      intros x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = ABeta) as -> by (destruct a; simpl in Ho; try contradiction; done).
      destruct (act_offer e ABeta LBeta Ha I) as [e0 He0].
      rewrite (tstep_emap_back h h e LBeta x LBeta e0 Hst He0 I eq_refl eq_refl).
      apply (Hac _ _ _ _ h Hk). by apply H1.
    - (* O-Force *)
      intros x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = AForce) as -> by (destruct a; simpl in Ho; try contradiction; done).
      destruct (act_offer e AForce LForce Ha I) as [e0 He0].
      rewrite (tstep_emap_back h h e LForce x LForce e0 Hst He0 I eq_refl eq_refl).
      destruct (H3 e0 He0) as [Hc A]. split.
      + revert Hc. apply cnt_map. intros _ [Hsp H1d]. split; [|done].
        rewrite gren_dom by done. by apply ren_fspare.
      + rewrite mtick_mren by done. apply Hac; [apply Hksub; by rewrite dom_mtick|exact A].
    - (* O-New *)
      intros c x Hst Hc. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      assert (a = ANew) as -> by (destruct a; simpl in Ho; try contradiction; by subst).
      destruct (fresh_pull h {[c]} X) as (kc & h' & K1 & _ & K3 & K4 & _).
      assert (kc c ∉ X) as Hc'' by (apply K1; set_solver).
      assert (h' (EPos (kc c)) = EPos c) as Hp by (apply (K3 (EPos c)); set_solver).
      assert (h' (ENeg (kc c)) = ENeg c) as Hn by (apply (K3 (ENeg c)); set_solver).
      destruct (act_offer e ANew (LNew (kc c)) Ha I) as [e0 He0].
      assert (lnew_ok h' (LNew (kc c))) as Hok by (unfold lnew_ok, gpol, gch; rewrite Hp; simpl; by rewrite Hn).
      assert (lmap h' (LNew (kc c)) = LNew c) as Hl by (simpl; unfold gch; by rewrite Hp).
      rewrite (tstep_emap_back h h' e _ x _ e0 Hst He0 Hok Hl (Hee h' K4)).
      destruct (H2 (kc c) e0 He0 (Hcf _ Hc'')) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|].
      destruct (mren_mnew h h' Ψ c (kc c) S π m1 m2 Hk Hc (Hcf _ Hc'') Hp Hn) as [Hk1 Heq].
      { intros o1 Ho1. by apply K4, HXd. }
      rewrite <-Heq. by apply HacW.
    - (* O-Spawn *)
      intros w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | |v| | | | | | |]; simpl in Ho; try contradiction. subst w.
      destruct (act_offer e (ASpawn v) (LSpawn v) Ha eq_refl) as [e0 He0].
      assert (lmap h (LSpawn v) = LSpawn (emap h v)) as Hl by reflexivity.
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H4 _ _ He0) as (ΨM & Ψr & A1 & -> & A4 & A5).
      assert (kinj h ΨM) as KM by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      assert (kinj h Ψr) as Kr by (eapply kinj_mono; [|exact Hk]; rewrite dom_union_L; set_solver).
      exists (mren h ΨM), (mren h Ψr). split_and!.
      + by apply gren_disjoint.
      + by apply gren_union.
      + destruct A4 as (e1 & -> & Hlb & Hc & HA). exists (emap h e1).
        split_and!.
        * done.
        * rewrite mproj_mren, kren_heads; [done|by apply kinj_mproj|done].
        * revert Hc. apply cnt_map. intros _. by apply ren_cabove.
        * intros W' j Ψ0' Ψ' w' F0 HW Hj Hd Hub Hp Hc'.
          destruct (gpull_facts h ΨM Ψ0' KM Hp) as (Hdom & Hren0 & Hp0 & _).
          assert (cnt cm (λ _, ccall (Some 0) (mctr ΨM) (mctr (gpull h ΨM Ψ0')))) as Hcc.
          { revert Hc'. apply cnt_map. intros _. by apply gpull_ccall. }
          destruct (HA W' j (gpull h ΨM Ψ0') ∅ EUnit F0 HW Hj (map_disjoint_empty_r _) Hub Hp0 Hcc)
            as [B1 B2].
          assert (kinj h (gpull h ΨM Ψ0')) as Hkc by (apply (kinj_mono _ ΨM); [by rewrite Hdom|done]).
          split.
          -- intros Hjn Hu. apply Vm_unit_iff in Hu as [-> ->]. rewrite map_union_empty.
             rewrite map_union_empty in B1. rewrite <-Hren0.
             change EUnit with (emap h EUnit). rewrite <-emap_subst1.
             apply (proj2 (IHl j Hjn TUnit)); [done|]. apply B1; [done|by apply Vm_unit_iff].
          -- intros Hb0 [-> ->]. rewrite map_union_empty.
             destruct (B2 Hb0 (conj eq_refl eq_refl)) as [_ B3]. rewrite map_union_empty in B3.
             rewrite <-Hren0. change EUnit with (emap h EUnit). rewrite <-emap_subst1.
             apply B3; [by right|done].
      + by apply Hac.
    - (* O-Send *)
      intros o' w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | |o v| | | | |]; simpl in Ho; try contradiction. destruct Ho as (<- & <-).
      destruct (act_offer e (ASend o v) (LSess (SSend o v)) Ha
        (conj eq_refl eq_refl)) as [e0 He0].
      assert (lmap h (LSess (SSend o v)) = LSess (SSend (h o) (emap h v))) as Hl by reflexivity.
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H5 _ _ _ He0) as (S0 & x0 & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      assert (dom ΨM ∪ dom Ψr ⊆ dom Ψ ∖ {[o]}) as Hdd by (rewrite <-dom_union_L, <-A4, dom_delete_L; done).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      assert (kinj h (ΨM ∪ Ψr)) as KMr by (apply Hksub; set_solver).
      assert (kinj h ΨM) as KM by (apply Hksub; set_solver).
      assert (kinj h Ψr) as Kr by (apply Hksub; set_solver).
      exists S0, x0, fm, m', U, S, (mren h ΨM), (mren h Ψr). split_and!.
      + by apply gren_lookup.
      + done.
      + by apply gren_disjoint.
      + rewrite <-gren_union by done. rewrite <-A4. rewrite gren_delete; [done|done|done].
      + unfold mact in *. revert A5. apply cnt_map. intros _. by apply ren_cact.
      + rewrite mtick_mren by done. destruct A6 as [B1 B2].
        assert (kinj h (mtick ΨM)) as KMt by (apply Hksub; rewrite dom_mtick; set_solver).
        split.
        * intros Hc. apply HVP; [done|done|]. by apply B1.
        * intros Hc j Hj Hj'. apply (proj1 (IHl j Hj _)); [done|]. by apply B2.
      + rewrite (mtick_mren h Ψr Kr).
        rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
        apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A7].
    - (* O-Recv *)
      intros o' w x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | |o| | | | | |]; simpl in Ho; try contradiction. destruct Ho as [<- Hw].
      destruct (act_offer e (ARecv o) (LSess (SRecv o EUnit)) Ha (conj eq_refl I)) as [e00 He00].
      destruct (H6 _ _ _ He00) as (S0 & x0 & fm & m' & U & S & A1 & A2 & A2' & _).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, m', U, S. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      intros j Ψw Hj Hd HVw. pose proof (c_take_pos κ).
      destruct (mpull_value j W1 (payload_at m' U x0) h Ψ Ψw w X (proj1 (IHl j (c_take_lt κ n j Hj) _)) Hk
        ltac:(set_solver) Hd HVw) as (h' & w0 & Ψ0 & Hw0 & Hd0 & Hww & Hext & Hk' & Hren & _).
      assert (is_val w0) as Hv0 by (rewrite <-Hww, is_val_emap in Hw; done).
      destruct (act_offer e (ARecv o) (LSess (SRecv o w0)) Ha (conj eq_refl Hv0)) as [e0 He0].
      assert (h' o = h o) as Hho by (apply Hext, HXd; done).
      assert (lmap h' (LSess (SRecv o w0)) = LSess (SRecv (h o) w)) as Hl by (simpl; by rewrite Hww, Hho).
      rewrite (tstep_emap_back h h' e _ x _ e0 Hst He0 I Hl (Hee h' Hext)).
      destruct (H6 _ _ _ He0) as (S0' & x0' & fm' & m'' & U' & S' & A1' & A2'' & _ & A3').
      rewrite A1 in A1'. injection A1' as <- <- <-. rewrite A2 in A2''. injection A2'' as <- <- <-.
      assert (Em κ cm j W1 (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψ0) T0 F (ftick d) e0) as HE0
        by (apply A3'; [exact Hj|done|done]).
      rewrite <-insert_union_l in HE0.
      assert (kinj h' (<[o := ((S, x0⁺), (fm.2.1, fm.2))]> (mtick Ψ ∪ Ψ0))) as Hk2.
      { eapply kinj_mono; [|exact Hk']. rewrite dom_insert_L, !dom_union_L, dom_mtick. set_solver. }
      pose proof (proj2 (IHl j (c_take_lt κ n j Hj) T0) W1 _ F _ e0 h' Hk2 HE0) as HR.
      assert (kinj h' (mtick Ψ ∪ Ψ0)) as Hk3.
      { eapply kinj_mono; [|exact Hk']. rewrite !dom_union_L, dom_mtick. set_solver. }
      rewrite gren_insert, gren_union, Hren, Hho in HR by done.
      rewrite (gren_ext h' h (mtick Ψ)) in HR.
      + rewrite mtick_mren by done. by rewrite insert_union_l in HR.
      + intros o1 Ho1. apply Hext, HXd. by rewrite dom_mtick in Ho1.
    - (* O-Close *)
      intros o' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | |o| | | |]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (AClose o) (LSess (SClose o)) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H7 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite <-(gren_delete h Ψ o Hk HoΨ).
      rewrite (mtick_mren h (delete o Ψ)) by (apply Hksub; rewrite dom_delete_L; set_solver).
      apply Hac; [apply Hksub; rewrite dom_mtick, dom_delete_L; set_solver|exact A3].
    - (* O-Select *)
      intros o' i x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | |o i0| |]; simpl in Ho; try contradiction. destruct Ho as [<- <-].
      destruct (act_offer e (ASel o i0) (LSess (SSel o i0)) Ha (conj eq_refl eq_refl)) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H8 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A3].
    - (* O-Branch *)
      intros o' i x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | | |o|]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (ABra o) (LSess (SBra o i)) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H9 _ _ _ He0) as (S0 & x0 & fm & S1 & S2 & A1 & A2 & A2' & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm, S1, S2. split_and!; [by apply gren_lookup|done| |].
      { unfold mact in *. revert A2'. apply cnt_map. intros _. by apply ren_cact. }
      rewrite (mtick_mren h Ψ Hk).
      rewrite <-gren_insert by (apply Hkins; [rewrite dom_mtick; set_solver|done]).
      apply Hac; [apply Hkins; [rewrite dom_mtick; set_solver|done]|exact A3].
    - (* O-Link *)
      intros os' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | |o1 o2| | |]; simpl in Ho; try contradiction. subst os'.
      destruct (act_offer e (ALink o1 o2) (LSess (SLink ({[o1]} ∪ {[o2]}))) Ha eq_refl) as [e0 He0].
      assert (lmap h (LSess (SLink ({[o1]} ∪ {[o2]}))) = LSess (SLink ({[h o1]} ∪ {[h o2]}))) as Hl
        by (simpl; by rewrite set_map_upair).
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I Hl eq_refl).
      destruct (H10 _ _ He0) as (p1 & p2 & S1 & S2 & x0 & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      assert ({[o1]} ∪ {[o2]} ⊆ dom Ψ) as Hos.
      { rewrite A1. apply elem_of_dom_2 in A3, A4. set_solver. }
      exists (h p1), (h p2), S1, S2, x0, fm1, fm2. split_and!.
      + rewrite <-set_map_upair, A1, set_map_union_L, !set_map_singleton_L. done.
      + intros Heq. apply A2. exact (Hk p1 p2 _ _ A3 A4 Heq).
      + by apply gren_lookup.
      + by apply gren_lookup.
      + done.
      + revert A5'. apply cnt_map. intros N0 [Hpl Hlk].
        rewrite <-set_map_upair. split; [by apply ren_plink|by apply ren_lok].
      + rewrite <-(gren_delete h Ψ p2); [|done|by eapply elem_of_dom_2].
        rewrite <-(gren_delete h (delete p2 Ψ) p1); [|apply Hksub; set_solver|].
        * apply Hac; [|done]. apply Hksub. set_solver.
        * apply elem_of_dom. rewrite lookup_delete_ne; [by eexists|done].
    - (* O-Discard *)
      intros o' x Hst. destruct (tstep_emap_act _ _ _ _ Hst) as (a & Ha & Ho).
      destruct a as [| | | | | | | | | |o]; simpl in Ho; try contradiction. subst o'.
      destruct (act_offer e (ADiscard o) (LDiscard o) Ha eq_refl) as [e0 He0].
      rewrite (tstep_emap_back h h e _ x _ e0 Hst He0 I eq_refl eq_refl).
      destruct (H11 _ _ He0) as (S0 & x0 & fm & A1 & A2 & A3).
      assert (o ∈ dom Ψ) as HoΨ by (by eapply elem_of_dom_2).
      exists S0, x0, fm. split_and!; [by apply gren_lookup|done|].
      rewrite <-(gren_delete h Ψ o Hk HoΨ).
      apply Hac; [apply Hksub; rewrite dom_delete_L; set_solver|exact A3].
  Qed.

  Lemma mrename_level n : ∀ T, VRm n T ∧ ERm n T.
  Proof.
    induction n as [n IHn] using oind.
    assert (∀ j, ole j n → ∀ i, olt i j → ∀ T, VRm i T ∧ ERm i T) as IHj.
    { intros j Hj i Hi. apply IHn. exact (olt_trans_le _ _ _ Hi Hj). }
    assert (∀ j, ole j n → VRm j TUnit) as HVU.
    { intros j Hj. apply MV_step; [by apply IHj|intros T' HT|intros _ U HU];
        [pose proof (tsize_pos T')|pose proof (tsize_pos U)]; simpl in *; lia. }
    assert (∀ T j, ole j n → VRm j T) as HV.
    { intros T. induction T as [T IH] using tsize_ind. intros j Hj.
      apply MV_step; [by apply IHj| |].
      - intros T' HT j' Hj'. apply IH; [done|exact (ole_trans _ _ _ Hj' Hj)].
      - intros Hb U HU j' Hj'. assert (ole j' n) as Hj'n by exact (ole_trans _ _ _ Hj' Hj).
        apply ME_step; [by apply IHj|by apply IH|by apply HVU|].
        intros Hg. pose proof (c_give_pos κ Hb). lia. }
    intros T. split; [by apply HV, ole_refl|].
    apply ME_step; [done|by apply HV, ole_refl|by apply HVU, ole_refl|].
    intros _ T'. by apply HV, ole_refl.
  Qed.
End mrel.

(** ** The theorems *)

Theorem Vm_rename κ cm n W Ψ T v h :
  kinj h Ψ → Vm κ cm n W Ψ T v → Vm κ cm n W (mren h Ψ) T (emap h v).
Proof. intros Hk Hv. by apply (mrename_level κ cm n T). Qed.

Theorem Em_rename κ cm n W Ψ T F d e h :
  kinj h Ψ → Em κ cm n W Ψ T F d e → Em κ cm n W (mren h Ψ) T F d (emap h e).
Proof. intros Hk He. by apply (mrename_level κ cm n T). Qed.
