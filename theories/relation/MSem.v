(** * The semantic term judgment of the one relation at mode Some N

      Θ ; Δ ⊨^{N,F} _ W t : T ! c      [msem κ N W Θ Δ F t T c]

    For every level n, every W' ⊒ W, every environment ΨΘ that realizes
    Θ and every grounding γ of Δ into an environment Ψγ, the instance of t
    is in E[κ, N] at ΨΘ ∪ Ψγ, at result T, future F and frame c. An
    environment realizes Θ when it holds the ends of Θ at their protocols
    and points, each counter at least the credit and the tickets of Θ
    ([threal]). A grounding gives every entry of Δ a value of the one
    relation with its own part of the environment ([GrelM]). This merges
    the judgment of compat/SemTyped.v (Θ through its erasure, Δ through
    V) and the cost judgment of cost/CostSem.v (Θ through [thfuel], Δ
    through [gfuel]). There is no renaming of the ends of Θ and no mark:
    both instances of static/Fundamental.v take no marks, because a force
    costs at least one (F3 of .claude/notes/redesign/fable-findings.md).

    A rule that splits its context binds its first premise in a frame
    that holds the other part, which ages by the cost of the hole
    ([msem_bind], from [Em_bind] of relation/MBind.v). A value read after
    i actions of the hole holds its ends at counters i units less, at or
    above the counters of the aged context ([mcle], [Vm_cle]). *)

From GV Require Export relation.MRedex compat.LiveRules.

(** ** Counters at or above *)

(** Ψ' holds the ends of Ψ at the same protocols, points and tickets,
    every counter at or above. *)
Definition mcle (Ψ Ψ' : menv) : Prop :=
  mproj Ψ = mproj Ψ' ∧
  ∀ o en en', Ψ !! o = Some en → Ψ' !! o = Some en' → fle en.2.1 en'.2.1 ∧ en'.2.2 = en.2.2.

Section mcle.
  Implicit Types (Ψ : menv).

  Lemma mcle_refl Ψ : mcle Ψ Ψ.
  Proof. split; [done|]. intros o en en' H1 H2. rewrite H1 in H2. injection H2 as <-. split; [apply fle_refl|done]. Qed.

  Lemma mcle_dom Ψ Ψ' : mcle Ψ Ψ' → dom Ψ = dom Ψ'.
  Proof. intros [Hp _]. by rewrite <-dom_mproj, Hp, dom_mproj. Qed.

  Lemma mcle_empty Ψ' : mcle ∅ Ψ' → Ψ' = ∅.
  Proof. intros [Hp _]. apply mproj_empty_iff. by rewrite <-Hp, mproj_empty. Qed.

  Lemma mcle_lookup Ψ Ψ' o en : mcle Ψ Ψ' → Ψ !! o = Some en →
    ∃ en', Ψ' !! o = Some en' ∧ en'.1 = en.1 ∧ fle en.2.1 en'.2.1 ∧ en'.2.2 = en.2.2.
  Proof.
    intros [Hp H] Ho. assert (mproj Ψ' !! o = Some en.1) as Ho' by (rewrite <-Hp, lookup_mproj, Ho; done).
    apply lookup_mproj_Some in Ho' as [fm Ho']. exists (en.1, fm). split_and!; [done|done|..];
      by destruct (H o en (en.1, fm) Ho Ho').
  Qed.

  Lemma mcle_lookup_r Ψ Ψ' o en' : mcle Ψ Ψ' → Ψ' !! o = Some en' →
    ∃ en, Ψ !! o = Some en ∧ en'.1 = en.1 ∧ fle en.2.1 en'.2.1 ∧ en'.2.2 = en.2.2.
  Proof.
    intros [Hp H] Ho. assert (mproj Ψ !! o = Some en'.1) as Ho' by (rewrite Hp, lookup_mproj, Ho; done).
    apply lookup_mproj_Some in Ho' as [fm Ho']. exists (en'.1, fm). split_and!; [done|done|..];
      by destruct (H o (en'.1, fm) en' Ho' Ho).
  Qed.

  Lemma mcle_split Ψ1 Ψ2 Ψ' :
    Ψ1 ##ₘ Ψ2 → mcle (Ψ1 ∪ Ψ2) Ψ' →
    ∃ Ψ1' Ψ2', Ψ' = Ψ1' ∪ Ψ2' ∧ Ψ1' ##ₘ Ψ2' ∧ mcle Ψ1 Ψ1' ∧ mcle Ψ2 Ψ2'.
  Proof.
    intros Hd [Hp H]. destruct (msplit_same _ _ _ _ Hp eq_refl Hd) as (Ψ1' & Ψ2' & -> & Hd' & H1 & H2).
    exists Ψ1', Ψ2'. split_and!; [done|done|split; [done|]|split; [done|]].
    - intros o en en' G1 G2. apply (H o); [by apply lookup_union_Some_l|by apply lookup_union_Some_l].
    - intros o en en' G1 G2. apply (H o); [by apply lookup_union_Some_r|by apply lookup_union_Some_r].
  Qed.

  Lemma mcle_union Ψ1 Ψ2 Ψ1' Ψ2' :
    Ψ1 ##ₘ Ψ2 → mcle Ψ1 Ψ1' → mcle Ψ2 Ψ2' → mcle (Ψ1 ∪ Ψ2) (Ψ1' ∪ Ψ2').
  Proof.
    intros Hd [Hp1 H1] [Hp2 H2]. split; [by rewrite !mproj_union, Hp1, Hp2|].
    intros o en en' G1 G2.
    apply lookup_union_Some_raw in G1 as [G1|[N1 G1]];
      apply lookup_union_Some_raw in G2 as [G2|[N2 G2]].
    - by apply (H1 o).
    - exfalso. apply elem_of_dom_2 in G1. rewrite <-dom_mproj, Hp1, dom_mproj in G1.
      apply not_elem_of_dom in N2. done.
    - exfalso. apply elem_of_dom_2 in G2. rewrite <-dom_mproj, <-Hp1, dom_mproj in G2.
      apply not_elem_of_dom in N1. done.
    - by apply (H2 o).
  Qed.

  Lemma mcle_trans Ψ1 Ψ2 Ψ3 : mcle Ψ1 Ψ2 → mcle Ψ2 Ψ3 → mcle Ψ1 Ψ3.
  Proof.
    intros [Hp1 H1] [Hp2 H2]. split; [congruence|].
    intros o en en' G1 G3. destruct (mcle_lookup _ _ _ _ (conj Hp1 H1) G1) as (en2 & G2 & _ & A & B).
    destruct (H2 o en2 en' G2 G3) as [C D]. split; [by eapply fle_trans|congruence].
  Qed.

  Lemma mpen_mproj Ψ Ψ' : mproj Ψ = mproj Ψ' → mpen Ψ = mpen Ψ'.
  Proof.
    intros Hp. apply map_eq. intros o. rewrite !lookup_mpen.
    assert (fst <$> Ψ !! o = fst <$> Ψ' !! o) as H by (by rewrite <-!lookup_mproj, Hp).
    destruct (Ψ !! o) as [[]|], (Ψ' !! o) as [[]|]; simpl in *; congruence.
  Qed.

  Lemma cabove_mcle a Ψ Ψ' : mcle Ψ Ψ' → cabove a (mpen Ψ) (mctr Ψ) → cabove a (mpen Ψ') (mctr Ψ').
  Proof.
    intros Hc H o f Hf Hi. rewrite <-(mpen_mproj _ _ (proj1 Hc)) in Hi.
    rewrite lookup_mctr in Hf. apply fmap_Some in Hf as (en' & Hen' & ->).
    destruct (mcle_lookup_r _ _ _ _ Hc Hen') as (en & Hen & _ & Hle & _).
    eapply fle_trans; [|exact Hle]. apply (H o en.2); [by rewrite lookup_mctr, Hen|done].
  Qed.

  Lemma ccall_mcle a Ψ Ψ' φ0 : mcle Ψ Ψ' → ccall a (mctr Ψ') φ0 → ccall a (mctr Ψ) φ0.
  Proof.
    intros Hc [Hd H]. split; [by rewrite Hd, !dom_mctr, (mcle_dom _ _ Hc)|].
    intros o f f' Hf Hf'. rewrite lookup_mctr in Hf. apply fmap_Some in Hf as (en & Hen & ->).
    destruct (mcle_lookup _ _ _ _ Hc Hen) as (en' & Hen' & _ & Hle & Ht).
    destruct (H o en'.2 f') as [E1 E2]; [by rewrite lookup_mctr, Hen'|done|].
    split; [congruence|]. eapply fle_trans; [|exact E2]. by apply fsub_mono_l.
  Qed.

  (** The counters at a call are at or above the counters at creation
      minus the credit. *)
  Lemma ccall_mfsub a Ψ Ψ0 : mproj Ψ0 = mproj Ψ → ccall a (mctr Ψ) (mctr Ψ0) → mcle (mfsub a Ψ) Ψ0.
  Proof.
    intros Hp [_ H]. split; [by rewrite mproj_mfsub|].
    intros o en en' G G0. unfold mfsub in G. apply lookup_fmap_Some in G as (en0 & <- & G).
    destruct (H o en0.2 en'.2) as [E1 E2]; [by rewrite lookup_mctr, G|by rewrite lookup_mctr, G0|].
    simpl. split; [done|congruence].
  Qed.

  Lemma mcle_mfsub_mminus c i Ψ : fle (Some i) c → mcle (mfsub c Ψ) (mminus i Ψ).
  Proof.
    intros Hi. split; [by rewrite mproj_mfsub, mproj_mminus|].
    intros o en en' G G'. unfold mfsub in G. unfold mminus in G'.
    apply lookup_fmap_Some in G as (en0 & <- & G). apply lookup_fmap_Some in G' as (en1 & <- & G').
    rewrite G in G'. injection G' as <-. simpl. split; [|done]. by apply fsub_anti_r.
  Qed.

  Lemma mcle_mfsub c Ψ Ψ' : mcle Ψ Ψ' → mcle (mfsub c Ψ) (mfsub c Ψ').
  Proof.
    intros [Hp H]. split; [by rewrite !mproj_mfsub|].
    intros o en en' G G'. unfold mfsub in G, G'.
    apply lookup_fmap_Some in G as (en0 & <- & G). apply lookup_fmap_Some in G' as (en1 & <- & G').
    destruct (H o en0 en1 G G') as [A B]. simpl. split; [by apply fsub_mono_l|done].
  Qed.

  Lemma mdisj_mcle Ψ1 Ψ2 Ψ : mcle Ψ1 Ψ2 → Ψ1 ##ₘ Ψ ↔ Ψ2 ##ₘ Ψ.
  Proof. intros Hc. by rewrite !map_disjoint_dom, (mcle_dom _ _ Hc). Qed.
End mcle.

Section counters.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  (** V reads counters from below: higher counters keep a value. *)
  Lemma Vm_cle n W Ψ Ψ' T v : mcle Ψ Ψ' → V n W Ψ T v → V n W Ψ' T v.
  Proof.
    revert W Ψ Ψ' v. induction T as [T IH] using tsize_ind. intros W Ψ Ψ' v Hc.
    destruct T as [|ub lb c T1 U a|T1 U|T1 U|ub c U|s x a mt|m T1|m T1|kk T1|lb C T1 ac|lb C T1].
    - rewrite !Vm_unit_iff. intros [-> ->]. by rewrite (mcle_empty _ Hc).
    - rewrite !Vm_lolli_iff. intros (e & -> & Hlb & Hca & H). exists e.
      split_and!; [done|by rewrite <-(proj1 Hc)|by eapply cabove_mcle|].
      intros W' j Ψ0 Ψ1 w F HW Hj Hd Hub Hp Hcc Hw.
      apply H; [done|done|done|done|by rewrite (proj1 Hc)|by eapply ccall_mcle|done].
    - rewrite !Vm_prod_iff. intros (v1 & v2 & Ψ1 & Ψ2 & -> & Hd & -> & H1 & H2).
      destruct (mcle_split _ _ _ Hd Hc) as (Ψ1' & Ψ2' & -> & Hd' & C1 & C2).
      exists v1, v2, Ψ1', Ψ2'. split_and!; [done|done|done| |];
        [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_sum_iff. intros [(v' & -> & H)|(v' & -> & H)]; [left|right]; exists v';
        (split; [done|]); [eapply (IH T1)|eapply (IH U)]; eauto; simpl; lia.
    - rewrite !Vm_box_iff. intros (-> & Hb). by rewrite (mcle_empty _ Hc).
    - rewrite !Vm_sess_iff. intros (o & s' & fm & -> & -> & Hs & Hcn).
      destruct (mproj_singleton_inv Ψ' o (s', x)) as [fm' ->].
      { by rewrite <-(proj1 Hc), mproj_singleton. }
      destruct (proj2 Hc o ((s', x), fm) ((s', x), fm')) as [Hle Ht]; [by rewrite lookup_singleton_eq|by rewrite lookup_singleton_eq|].
      simpl in Hle, Ht. destruct Hcn as (Hm & Hss & Ha).
      exists o, s', fm'. split_and!; [done|done|done|]. simpl. split_and!; [congruence|done|by eapply fle_trans].
    - rewrite !Vm_exp_iff. intros (xs & Hxs & H).
      exists xs. split; [done|]. eapply (IH (ty_inst xs T1)); [|done|done].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_allp_iff. intros H xs Hxs. eapply (IH (ty_inst xs T1)); [|done|by apply H].
      unfold ty_inst. rewrite tsize_pinst. simpl. lia.
    - rewrite !Vm_alls_iff. intros H ss Hss Hsc Hsi. eapply (IH (sinst_ty (slist ss) T1)); [|done|by apply H].
      rewrite tsize_sinst. simpl. lia.
    - rewrite !Vm_imp_iff. intros (Hv & Hlb & Hca & H).
      split_and!; [done|by rewrite <-(proj1 Hc)|by eapply cabove_mcle|].
      intros W' Ψ0 HW HC Hp Hcc.
      apply H; [done|done|by rewrite (proj1 Hc)|by eapply ccall_mcle].
    - rewrite !Vm_and_iff. intros (Hlb & HC & H). split_and!; [by rewrite <-(proj1 Hc)|done|].
      eapply (IH T1); [simpl; lia|done|done].
  Qed.
End counters.

(** ** Realizations of Θ *)

(** Ψ holds the ends of Θ at their protocols and points, each counter at
    least its credit, at the tickets of Θ. *)
Definition threal (Θ : tenv) (Ψ : menv) : Prop :=
  mproj Ψ = tenv_erase Θ ∧
  ∀ o te fm, Θ !! o = Some te → Ψ !! o = Some ((te_sty te, te_pt te), fm) →
    fle (te_cr te) fm.1 ∧ fm.2 = te_tk te.

Section threal.
  Implicit Types (Ψ : menv) (Θ : tenv).

  Lemma threal_lookup Θ Ψ o te : threal Θ Ψ → Θ !! o = Some te →
    ∃ fm, Ψ !! o = Some ((te_sty te, te_pt te), fm) ∧ fle (te_cr te) fm.1 ∧ fm.2 = te_tk te.
  Proof.
    intros [Hp H] Ho. assert (mproj Ψ !! o = Some (te_sty te, te_pt te)) as Hm.
    { rewrite Hp. unfold tenv_erase. by rewrite lookup_fmap, Ho. }
    apply lookup_mproj_Some in Hm as [fm Hm]. exists fm. split; [done|]. by apply (H o te fm).
  Qed.

  Lemma threal_lookup_r Θ Ψ o en : threal Θ Ψ → Ψ !! o = Some en →
    ∃ te, Θ !! o = Some te ∧ en.1 = (te_sty te, te_pt te) ∧ fle (te_cr te) en.2.1 ∧ en.2.2 = te_tk te.
  Proof.
    intros [Hp H] Ho. assert (tenv_erase Θ !! o = Some en.1) as Hm by (by rewrite <-Hp, lookup_mproj, Ho).
    unfold tenv_erase in Hm. apply lookup_fmap_Some in Hm as (te & Hte & Ho').
    exists te. destruct en as [sx fm]. simpl in *. subst sx.
    destruct (H o te fm Ho' Ho) as [A B]. by split_and!.
  Qed.

  Lemma threal_empty Ψ : threal ∅ Ψ → Ψ = ∅.
  Proof. intros [Hp _]. apply mproj_empty_iff. by rewrite Hp, tenv_erase_empty. Qed.

  Lemma threal_single o S x a mt Ψ : threal {[o := TE S x a mt]} Ψ →
    ∃ fm, Ψ = {[o := ((S, x), fm)]} ∧ fle a fm.1 ∧ fm.2 = mt.
  Proof.
    intros Ht. pose proof (proj1 Ht) as Hp. rewrite tenv_erase_singleton in Hp.
    destruct (mproj_singleton_inv _ _ _ Hp) as [fm ->]. exists fm. split; [done|].
    destruct (threal_lookup _ _ o (TE S x a mt) Ht ltac:(by rewrite lookup_singleton_eq)) as (fm' & Hfm & H1 & H2).
    rewrite lookup_singleton_eq in Hfm. injection Hfm as <-. done.
  Qed.

  Lemma threal_split Θ Θ1 Θ2 Ψ : tsplit Θ Θ1 Θ2 → threal Θ Ψ →
    ∃ Ψ1 Ψ2, Ψ = Ψ1 ∪ Ψ2 ∧ Ψ1 ##ₘ Ψ2 ∧ threal Θ1 Ψ1 ∧ threal Θ2 Ψ2.
  Proof.
    intros [Hd ->] [Hp H].
    assert (tenv_erase (Θ1 ∪ Θ2) = tenv_erase Θ1 ∪ tenv_erase Θ2) as Hu by (unfold tenv_erase; apply map_fmap_union).
    assert (tenv_erase Θ1 ##ₘ tenv_erase Θ2) as Hd2 by (unfold tenv_erase; by apply map_disjoint_fmap).
    rewrite Hu in Hp.
    destruct (msplit Ψ _ _ Hd2 Hp) as (Ψ1 & Ψ2 & -> & Hd' & H1 & H2).
    exists Ψ1, Ψ2. split_and!; [done|done|split; [done|]|split; [done|]].
    - intros o te fm Ho Ho'. apply (H o te fm); [by apply lookup_union_Some_l|by apply lookup_union_Some_l].
    - intros o te fm Ho Ho'. apply (H o te fm); [by apply lookup_union_Some_r|by apply lookup_union_Some_r].
  Qed.

  Lemma threal_mcle Θ Ψ Ψ' : threal Θ Ψ → mcle Ψ Ψ' → threal Θ Ψ'.
  Proof.
    intros [Hp H] Hc. split; [by rewrite <-(proj1 Hc)|].
    intros o te fm Ho Ho'. destruct (mcle_lookup_r _ _ _ _ Hc Ho') as (en & Hen & E1 & Hle & Ht).
    destruct en as [sx fm0]. simpl in *. subst sx.
    destruct (H o te fm0 Ho Hen) as [A B]. split; [by eapply fle_trans|congruence].
  Qed.

  Lemma threal_age c Θ Θ' Ψ : thage c Θ Θ' → threal Θ Ψ → threal Θ' (mfsub c Ψ).
  Proof.
    intros Ha [Hp H]. split.
    - rewrite mproj_mfsub, Hp. apply map_eq. intros o. unfold tenv_erase. rewrite !lookup_fmap.
      specialize (Ha o). destruct (Θ !! o), (Θ' !! o); simpl in *; try done.
      destruct Ha as (E1 & E2 & _). by rewrite E1, E2.
    - intros o te' fm Ho' Hfm. unfold mfsub in Hfm. apply lookup_fmap_Some in Hfm as ([sx fm0] & Heq & Hfm).
      injection Heq as -> <-. specialize (Ha o). rewrite Ho' in Ha.
      destruct (Θ !! o) as [te|] eqn:Ho; [|done]. destruct Ha as (E1 & E2 & E3 & _ & E5 & _).
      rewrite E1, E2 in Hfm. destruct (H o te fm0 Ho Hfm) as [A B]. simpl.
      rewrite E5, E3. split; [by apply fsub_mono_l|done].
  Qed.

  Lemma threal_age_above c Θ Θ' Ψ : thage c Θ Θ' → threal Θ Ψ → cabove c (mpen Ψ) (mctr Ψ).
  Proof.
    intros Ha Ht o f Hf Hi. rewrite lookup_mctr in Hf. apply fmap_Some in Hf as (en & Hen & ->).
    destruct (threal_lookup_r _ _ _ _ Ht Hen) as (te & Hte & E1 & Hle & _).
    specialize (Ha o). rewrite Hte in Ha. destruct (Θ' !! o); [|done].
    destruct Ha as (_ & _ & _ & [Hc|Hid] & _); [by eapply fle_trans|].
    exfalso. apply Hi. exists (te_sty te). rewrite lookup_mpen, Hen. simpl. rewrite E1. done.
  Qed.
End threal.

(** ** Groundings *)

Fixpoint GrelM (κ : ctable) (N : mode) (n : Ix) (W : world) (Ψ : menv) (Δ : lenv) (γ : nat → expr)
    : Prop :=
  match Δ with
  | [] => Ψ = ∅
  | None :: Δ' => GrelM κ N n W Ψ Δ' (λ x, γ (S x))
  | Some T :: Δ' =>
      ∃ Ψ1 Ψ2, Ψ1 ##ₘ Ψ2 ∧ Ψ = Ψ1 ∪ Ψ2 ∧
        Vm κ (Some N) n W Ψ1 T (γ 0) ∧ GrelM κ N n W Ψ2 Δ' (λ x, γ (S x))
  end.

Lemma kabove_union c Ψ1 Ψ2 : Ψ1 ##ₘ Ψ2 →
  cabove c (mpen Ψ1) (mctr Ψ1) → cabove c (mpen Ψ2) (mctr Ψ2) → cabove c (mpen (Ψ1 ∪ Ψ2)) (mctr (Ψ1 ∪ Ψ2)).
Proof.
  intros Hd H1 H2 o f Hf Hi. rewrite mctr_union in Hf.
  apply lookup_union_Some_raw in Hf as [Hf|[Hn Hf]].
  - apply (H1 o f Hf). intros Hi'. apply Hi. apply idle_at_union_l'; [|done].
    apply elem_of_dom_2 in Hf. rewrite dom_mctr in Hf. apply map_disjoint_dom in Hd. set_solver.
  - apply (H2 o f Hf). intros Hi'. apply Hi. apply idle_at_union_r'; [|done].
    rewrite <-dom_mctr. by apply not_elem_of_dom.
Qed.

Lemma kabove_empty c : cabove c (mpen ∅) (mctr ∅).
Proof. intros o f. unfold mctr. by rewrite fmap_empty, lookup_empty. Qed.

Section ground.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).
  Local Abbreviation G := (GrelM κ N).

  Lemma GrelM_mono n W W' Ψ Δ γ : W ⊑ W' → G n W Ψ Δ γ → G n W' Ψ Δ γ.
  Proof.
    intros HW. revert Ψ γ. induction Δ as [|[T|] Δ IH]; intros Ψ γ; simpl; [done| |auto].
    intros (Ψ1 & Ψ2 & Hd & -> & HV & HG). exists Ψ1, Ψ2. split_and!; try done; [|auto].
    by eapply Vm_mono.
  Qed.

  Lemma GrelM_down n m W Ψ Δ γ : ole m n → G n W Ψ Δ γ → G m W Ψ Δ γ.
  Proof.
    intros Hm. revert Ψ γ. induction Δ as [|[T|] Δ IH]; intros Ψ γ; simpl; [done| |auto].
    intros (Ψ1 & Ψ2 & Hd & -> & HV & HG). exists Ψ1, Ψ2. split_and!; try done; [|auto].
    by eapply Vm_down.
  Qed.

  Lemma GrelM_unl n W Ψ Δ γ : lenv_unl Δ → G n W Ψ Δ γ → Ψ = ∅.
  Proof.
    revert Ψ γ. induction Δ as [|o Δ IH]; intros Ψ γ HΔ; simpl; [done|].
    assert (lenv_unl Δ) as HΔ' by (intros o' Ho'; apply HΔ; by right).
    destruct (HΔ o ltac:(left)) as [->|(U & -> & HU)]; simpl.
    - apply IH, HΔ'.
    - intros (Ψ1 & Ψ2 & _ & -> & HV & HG).
      rewrite (Vm_unl_empty κ _ _ _ _ _ _ HU HV), (IH _ _ HΔ' HG). apply map_empty_union.
  Qed.

  Lemma GrelM_split n W Ψ Δ Δ1 Δ2 γ :
    lenv_split Δ Δ1 Δ2 → G n W Ψ Δ γ →
    ∃ Ψ1 Ψ2, Ψ1 ##ₘ Ψ2 ∧ Ψ = Ψ1 ∪ Ψ2 ∧ G n W Ψ1 Δ1 γ ∧ G n W Ψ2 Δ2 γ.
  Proof.
    intros Hs. revert Ψ γ. induction Hs as [|Δ Δ1 Δ2 Hs IH|T Δ Δ1 Δ2 Hs IH|T Δ Δ1 Δ2 Hs IH
      |U Δ Δ1 Δ2 Hu Hs IH]; intros Ψ γ; simpl.
    - intros ->. exists ∅, ∅. split_and!; [apply map_disjoint_empty_l|by rewrite map_empty_union|done|done].
    - apply IH.
    - intros (Ψa & Ψb & Hd & -> & HV & HG).
      destruct (IH _ _ HG) as (Ψ1 & Ψ2 & Hd' & -> & H1 & H2).
      apply map_disjoint_union_r in Hd as [Hd1 Hd2].
      exists (Ψa ∪ Ψ1), Ψ2. split_and!.
      + apply map_disjoint_union_l. split; done.
      + by rewrite map_union_assoc.
      + exists Ψa, Ψ1. split_and!; done.
      + done.
    - intros (Ψa & Ψb & Hd & -> & HV & HG).
      destruct (IH _ _ HG) as (Ψ1 & Ψ2 & Hd' & -> & H1 & H2).
      apply map_disjoint_union_r in Hd as [Hd1 Hd2].
      exists Ψ1, (Ψa ∪ Ψ2). split_and!.
      + apply map_disjoint_union_r. split; [by symmetry|done].
      + rewrite map_union_assoc, (map_union_comm Ψa Ψ1) by done. by rewrite map_union_assoc.
      + done.
      + exists Ψa, Ψ2. split_and!; done.
    - intros (Ψa & Ψb & Hd & -> & HV & HG).
      pose proof (Vm_unl_empty κ _ _ _ _ _ _ Hu HV) as ->.
      destruct (IH _ _ HG) as (Ψ1 & Ψ2 & Hd' & -> & H1 & H2).
      exists Ψ1, Ψ2. split_and!; [done|by rewrite map_empty_union| |].
      + exists ∅, Ψ1. split_and!; [apply map_disjoint_empty_l|by rewrite map_empty_union|done|done].
      + exists ∅, Ψ2. split_and!; [apply map_disjoint_empty_l|by rewrite map_empty_union|done|done].
  Qed.

  Lemma GrelM_heads n W Ψ Δ γ :
    G n W Ψ Δ γ → lenv_bot Δ = false →
    ∀ o S x, mproj Ψ !! o = Some (S, x) → ∃ h, h ∈ lenv_heads Δ ∧ w_le W h x‾.
  Proof.
    revert Ψ γ. induction Δ as [|[T|] Δ IH]; intros Ψ γ; simpl.
    - intros -> _ o S x Hx. by rewrite mproj_empty, lookup_empty in Hx.
    - intros HG Hb o S x Hx. apply orb_false_iff in Hb as [Hb1 Hb2].
      destruct HG as (Ψ1 & Ψ2 & _ & -> & HV & HG). rewrite mproj_union in Hx.
      apply lookup_union_Some_raw in Hx as [Hx|[_ Hx]].
      + destruct (Vm_heads κ _ _ _ _ _ _ HV Hb1 o S x Hx) as (h & ? & ?). exists h. set_solver.
      + destruct (IH _ _ HG Hb2 o S x Hx) as (h & ? & ?). exists h. set_solver.
    - intros HG Hb. by apply (IH _ _ HG Hb).
  Qed.

  Lemma GrelM_only n W Ψ Δ γ x T :
    lenv_only Δ x T → G n W Ψ Δ γ → V n W Ψ T (γ x).
  Proof.
    revert Ψ γ x. induction Δ as [|o Δ IH]; intros Ψ γ x [Hx Hy]; [done|].
    destruct x as [|x]; simpl in Hx.
    - injection Hx as ->. simpl. intros (Ψ1 & Ψ2 & _ & -> & HV & HG).
      assert (lenv_unl Δ) as He.
      { intros o Ho. destruct o as [U|]; [|by left]. apply list_elem_of_lookup in Ho as [i Hi].
        right. exists U. split; [done|]. exact (Hy (S i) U ltac:(done) Hi). }
      rewrite (GrelM_unl _ _ _ _ _ He HG), map_union_empty. done.
    - assert (∀ y σ', y ≠ x → Δ !! y = Some (Some σ') → unlimited σ') as Hy'.
      { intros y σ' Hne Hσ. apply (Hy (S y) σ'); [lia|done]. }
      destruct o as [T'|]; simpl.
      + pose proof (Hy 0 T' ltac:(done) eq_refl) as Hu. simpl in Hu.
        intros (Ψ1 & Ψ2 & _ & -> & HV & HG).
        rewrite (Vm_unl_empty κ _ _ _ _ _ _ Hu HV), map_empty_union.
        exact (IH Ψ2 (λ y, γ (S y)) x (conj Hx Hy') HG).
      + intros HG. exact (IH Ψ (λ y, γ (S y)) x (conj Hx Hy') HG).
  Qed.

  Lemma GrelM_pick n W Ψ Δ γ i T1 :
    Δ !! i = Some (Some T1) → G n W Ψ Δ γ →
    ∃ Ψi, V n W Ψi T1 (γ i) ∧
      ∀ T2, V n W Ψi T2 (γ i) → G n W Ψ (<[i := Some T2]> Δ) γ.
  Proof.
    revert Ψ γ i. induction Δ as [|o Δ IH]; intros Ψ γ i Hi; [done|].
    destruct i as [|i]; simpl in Hi |- *.
    - injection Hi as ->. intros (Ψ1 & Ψ2 & Hd & -> & HV & HG).
      exists Ψ1. split; [done|]. intros T2 HV2. exists Ψ1, Ψ2. split_and!; done.
    - destruct o as [U|]; simpl.
      + intros (Ψ1 & Ψ2 & Hd & -> & HV & HG).
        destruct (IH _ _ i Hi HG) as (Ψi & HVi & Hk). exists Ψi. split; [done|].
        intros T2 HV2. exists Ψ1, Ψ2. split_and!; auto.
      + intros HG. destruct (IH _ _ i Hi HG) as (Ψi & HVi & Hk). exists Ψi. split; [done|].
        intros T2 HV2. by apply Hk.
  Qed.

  Lemma GrelM_age n W c Δ Δ' : lage c Δ Δ' → ∀ Ψ γ, G n W Ψ Δ γ → G n W (mfsub c Ψ) Δ' γ.
  Proof.
    induction 1 as [|Δ Δ' _ IH|T T' Δ Δ' Ha _ IH]; intros Ψ γ; simpl.
    - intros ->. apply mfsub_empty.
    - apply IH.
    - intros (Ψ1 & Ψ2 & Hd & -> & HV & HG).
      exists (mfsub c Ψ1), (mfsub c Ψ2). split_and!.
      + by apply mdisj_mfsub.
      + by rewrite mfsub_union.
      + by eapply Vm_age.
      + by apply IH.
  Qed.

  Lemma GrelM_age_above n W c Δ Δ' : lage c Δ Δ' → ∀ Ψ γ, G n W Ψ Δ γ → cabove c (mpen Ψ) (mctr Ψ).
  Proof.
    induction 1 as [|Δ Δ' _ IH|T T' Δ Δ' Ha _ IH]; intros Ψ γ; simpl.
    - intros ->. apply kabove_empty.
    - apply IH.
    - intros (Ψ1 & Ψ2 & Hd & -> & HV & HG).
      apply kabove_union; [done|exact (Vm_age_above κ N _ _ _ _ _ _ _ Ha HV)|exact (IH _ _ HG)].
  Qed.

  Lemma GrelM_mcle n W Δ : ∀ Ψ Ψ' γ, mcle Ψ Ψ' → G n W Ψ Δ γ → G n W Ψ' Δ γ.
  Proof.
    induction Δ as [|[T|] Δ IH]; intros Ψ Ψ' γ Hc; simpl.
    - intros ->. by apply mcle_empty.
    - intros (Ψ1 & Ψ2 & Hd & -> & HV & HG).
      destruct (mcle_split _ _ _ Hd Hc) as (Ψ1' & Ψ2' & -> & Hd' & C1 & C2).
      exists Ψ1', Ψ2'. split_and!; [done|done|by eapply Vm_cle|by eapply IH].
    - exact (IH _ _ _ Hc).
  Qed.

  (** A grounding after i ≤ c actions of a hole that aged it by c. *)
  Lemma GrelM_after n m W W' c i Δ Δ' Ψ γ :
    lage c Δ Δ' → fle (Some i) c → ole m n → W ⊑ W' →
    G n W Ψ Δ γ → G m W' (mminus i Ψ) Δ' γ.
  Proof.
    intros Ha Hi Hm HW HG. eapply GrelM_mcle; [by apply mcle_mfsub_mminus|].
    eapply GrelM_down; [exact Hm|]. eapply GrelM_mono; [exact HW|]. by eapply GrelM_age.
  Qed.
End ground.

Lemma threal_after c i Θ Θ' Ψ : thage c Θ Θ' → fle (Some i) c → threal Θ Ψ → threal Θ' (mminus i Ψ).
Proof. intros Ha Hi Ht. eapply threal_mcle; [by eapply threal_age|by apply mcle_mfsub_mminus]. Qed.

(** ** The future of a term, covered *)

Section mcover.
  Context (κ : ctable) (cm : option mode).

  Lemma Em_cover n : ∀ W Ψ T F F' d e,
    fcover W F' F → Em κ cm n W Ψ T F d e → Em κ cm n W Ψ T F' d e.
  Proof.
    induction n as [n IHn] using oind. intros W Ψ T F F' d e HF HE.
    revert W Ψ T F d e HE F' HF.
    refine (Em_ind κ cm n (λ W Ψ T F d e, ∀ F', fcover W F' F → Em κ cm n W Ψ T F' d e) _).
    intros W Ψ T F d e H F' HF.
    assert (plain T ∨ ∃ T0, T = TFresh T0) as [Hp|(T0 & ->)] by (destruct T; eauto).
    2: { apply Em_fresh_iff. intros W1 ρ HW1 Hρ. destruct (H W1 ρ HW1 Hρ) as [_ HΦ]. apply HΦ.
         by eapply fcover_mono. }
    apply Em_iff, MEbody_intro; [done|]. intros W1 HW1.
    pose proof (fcover_mono _ _ _ _ HW1 HF) as HF1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ Hp H HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (∀ Wx c Ψ0 T0 d0 e', W1 ⊑ Wx →
      mat_cost_E n c (Em κ cm) (λ W Ψ T F d e, Em κ cm n W Ψ T F d e ∧
                                     ∀ F', fcover W F' F → Em κ cm n W Ψ T F' d e) Wx Ψ0 T0 F d0 e' →
      mat_cost_E n c (Em κ cm) (Em κ cm n) Wx Ψ0 T0 F' d0 e') as HacW.
    { intros Wx c Ψ0 T0 d0 e' HWx [A1 A2]. pose proof (fcover_mono _ _ _ _ HWx HF1) as HFx. split.
      - intros Hc. by apply A1.
      - intros Hc j Hj. apply (IHn j (oadd_lt _ _ _ Hc Hj) Wx Ψ0 T0 F F' d0 e'); [done|by apply A2]. }
    pose proof (λ c Ψ0 T0 d0 e', HacW W1 c Ψ0 T0 d0 e' (wext_refl W1)) as Hac.
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - done.
    - intros Hirr. eapply ready_t_cover; [exact HF1|by apply Hr].
    - intros e' Hst. by apply Hac, H1.
    - intros e' Hst. destruct (H3 e' Hst) as [A1 A2]. split; [done|]. by apply Hac.
    - intros c e' Hst Hc. destruct (H2 c e' Hst Hc) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|]. by apply HacW.
    - intros v e' Hst. destruct (H4 v e' Hst) as (ΨM & Ψr & A1 & A2 & A4 & A5).
      exists ΨM, Ψr. split_and!; [done|done| |by apply Hac].
      revert A4. apply MVarr_mono; [by intros|by intros|by intros|]. by intros _ ? ? ? ? ? ? [? _].
    - intros o w e' Hst.
      destruct (H5 o w e' Hst) as (S0 & x & fm & m' & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      exists S0, x, fm, m', U, S, ΨM, Ψr. split_and!; [done..|by apply Hac].
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & fm & m' & U & S & A1 & A2 & A2' & A3).
      exists S0, x, fm, m', U, S. split_and!; [done|done|done|].
      intros j Ψin Hj Hd Hw.
      apply (IHn j (c_take_lt κ n j Hj) W1 _ T F F'); [done|by apply A3].
    - intros o e' Hst. destruct (H7 o e' Hst) as (S0 & x & fm & A1 & A2 & A2' & A3).
      exists S0, x, fm. split_and!; [done|done|done|by apply Hac].
    - intros o i e' Hst. destruct (H8 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|by apply Hac].
    - intros o i e' Hst. destruct (H9 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      exists S0, x, fm, S1, S2. split_and!; [done|done|done|by apply Hac].
    - intros os e' Hst.
      destruct (H10 os e' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; [done..|by apply Hac].
  Qed.
End mcover.

(** ** Arithmetic of frames *)

Lemma mf_fadd_l a b : fle a (fadd a b).
Proof. destruct a, b; simpl; lia. Qed.
Lemma mf_seq i c1 c2 : fle (Some i) c1 → fle c2 (fsub (fadd c1 c2) (Some i)).
Proof. destruct c1, c2; simpl; lia. Qed.
Lemma mf_mid i c1 c2 c : fle (Some i) c1 → fle c2 (fsub (fadd c1 (fadd c2 c)) (Some i)).
Proof. destruct c1, c2, c; simpl; lia. Qed.
Lemma mf_app i i2 c1 c2 c : fle (Some i) c1 → fle (Some i2) c2 →
  fle c (fsub (fsub (fadd c1 (fadd c2 c)) (Some i)) (Some i2)).
Proof. destruct c1, c2, c; simpl; lia. Qed.
Lemma mf_case i c0 c1 c2 : fle (Some i) c0 →
  fle c1 (fsub (fadd c0 (fmax c1 c2)) (Some i)) ∧ fle c2 (fsub (fadd c0 (fmax c1 c2)) (Some i)).
Proof. destruct c0, c1, c2; simpl; lia. Qed.

Lemma mminus_empty i : mminus i ∅ = ∅.
Proof. apply fmap_empty. Qed.

Lemma union4 {A : Type} (a b c d : gmap cend A) : b ##ₘ c → (a ∪ b) ∪ (c ∪ d) = (a ∪ c) ∪ (b ∪ d).
Proof.
  intros H. rewrite <-!map_union_assoc. f_equal. rewrite !map_union_assoc. f_equal. by apply map_union_comm.
Qed.

(** ** The judgment *)

Definition msem (κ : ctable) (N : mode) (W : world) (Θ : tenv) (Δ : lenv) (F : gset point)
    (t : expr) (T : ty) (c : fuel) : Prop :=
  ∀ n W' ΨΘ Ψγ γ, W ⊑ W' → threal Θ ΨΘ → ΨΘ ##ₘ Ψγ → GrelM κ N n W' Ψγ Δ γ →
    Em κ (Some N) n W' (ΨΘ ∪ Ψγ) T F c (subst γ t).

Section rules.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  Lemma threal_nil : threal ∅ ∅.
  Proof. split; [by rewrite mproj_empty, tenv_erase_empty|]. intros o te fm H. by rewrite lookup_empty in H. Qed.

  Lemma msem_future W Θ Δ F F' t T c :
    F' ⊆ F → msem κ N W Θ Δ F t T c → msem κ N W Θ Δ F' t T c.
  Proof. intros HF H n W' ΨΘ Ψγ γ HW HT Hd HG. eapply Em_future; [exact HF|]. by apply H. Qed.

  (** A conversion of values in the worlds above W, and a frame that
      rises. Subtyping gives one ([Vm_tsub], relation/MSub.v). *)
  Lemma msem_conv W Θ Δ F e T T' c c' :
    plain T →
    (∀ m W2 Ψ v, W ⊑ W2 → V m W2 Ψ T v → V m W2 Ψ T' v) → fle c c' →
    msem κ N W Θ Δ F e T c → msem κ N W Θ Δ F e T' c'.
  Proof.
    intros Hp Hs Hc He n W' ΨΘ Ψγ γ HW HT Hd HG.
    eapply (Em_ty_mono κ (Some N) n W' T T' c c'); [done| |done|by apply He].
    intros m W2 Ψ v HW2 _. apply Hs. by eapply wext_trans.
  Qed.

  (** E-Inst-Pt, E-Inst-Sess, E-Inst-Imp: V at ∀ is V at every
      instance, V at C ⇒ T is V at T where C holds, with the counters it
      holds. *)
  Lemma msem_instp W Θ Δ F e m T xs c :
    length xs = m → msem κ N W Θ Δ F e (TAllP m T) c → msem κ N W Θ Δ F e (ty_inst xs T) c.
  Proof.
    intros Hxs. apply msem_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 H. rewrite Vm_allp_iff in H. by apply H.
  Qed.

  Lemma msem_insts W Θ Δ F e k T ss c :
    length ss = k → Forall contractive ss ∧ Forall sscoped ss → sinsts N ss →
    msem κ N W Θ Δ F e (TAllS k T) c → msem κ N W Θ Δ F e (sinst_ty (slist ss) T) c.
  Proof.
    intros Hss Hsc Hsi. apply msem_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 H. rewrite Vm_alls_iff in H. by apply H.
  Qed.

  Lemma msem_instc W Θ Δ F e lb C T a c :
    wholds W C [] → msem κ N W Θ Δ F e (TImp lb C T a) c → msem κ N W Θ Δ F e T c.
  Proof.
    intros HC. apply msem_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 (_ & _ & _ & H)%Vm_imp_iff.
    apply (H W2 Ψ); [apply wext_refl|by eapply wholds_mono|done|apply ccall_refl].
  Qed.

  (** E-Gen-Pt, E-Gen-Sess: an abstraction is a value, read at every
      instance in the same world and with the same counters. *)
  Lemma msem_genp W Θ Δ F e m T c c' :
    is_abs e → plain T →
    (∀ xs, length xs = m → msem κ N W Θ Δ F e (ty_inst xs T) c) →
    msem κ N W Θ Δ F e (TAllP m T) c'.
  Proof.
    intros Hab Hp Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em. rewrite Vm_allp_iff. intros xs Hxs.
    pose proof (Hbody xs Hxs n W' ΨΘ Ψγ γ HW HT Hd HG) as HE.
    eapply Em_stop; [by apply plain_pinst|exact HE|by apply val_irred].
  Qed.

  Lemma msem_gens W Θ Δ F e k T c c' :
    is_abs e → plain T →
    (∀ ss, length ss = k → Forall contractive ss ∧ Forall sscoped ss → sinsts N ss →
       msem κ N W Θ Δ F e (sinst_ty (slist ss) T) c) →
    msem κ N W Θ Δ F e (TAllS k T) c'.
  Proof.
    intros Hab Hp Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em. rewrite Vm_alls_iff. intros ss Hss Hsc Hsi. simpl in Hsi.
    pose proof (Hbody ss Hss Hsc Hsi n W' ΨΘ Ψγ γ HW HT Hd HG) as HE.
    eapply Em_stop; [by apply plain_sinst|exact HE|by apply val_irred].
  Qed.

  (** E-Gen-Imp: the abstraction captures its context aged by the credit
      a of C ⇒ T, as a closure does (msem_abs). *)
  Lemma msem_genc W Θ Θh Δ Δh F e lb C T a c c' :
    is_abs e → plain T →
    (lb = LBot ∨ (lenv_bot Δ = false ∧ lbx_le W lb (tenv_heads Θ ∪ lenv_heads Δ))) →
    thage a Θ Θh → lage a Δ Δh →
    (∀ W1, W ⊑ W1 → wholds W1 C [] → msem κ N W1 Θh Δh F e T c) →
    msem κ N W Θ Δ F e (TImp lb C T a) c'.
  Proof.
    intros Hab Hp Hlb0 HaT HaD Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em, Vm_imp_iff. split_and!.
    - done.
    - destruct Hlb0 as [->|[Hb Hlb]]; [done|].
      rewrite mproj_union, (proj1 HT).
      destruct lb as [| |l]; simpl in Hlb |- *; [| done |].
      + apply senv_heads_empty_iff.
        assert (tenv_heads Θ = ∅ ∧ lenv_heads Δ = ∅) as [H1 H2] by set_solver.
        assert (mproj Ψγ = ∅) as ->.
        { apply map_empty. intros o. destruct (mproj Ψγ !! o) as [[S x]|] eqn:E; [|done].
          destruct (GrelM_heads κ N _ _ _ _ _ HG Hb o S x E) as (h0 & Hh & _). set_solver. }
        rewrite map_union_empty. apply senv_heads_empty_iff. by rewrite senv_heads_erase.
      + intros y Hy. apply senv_heads_union in Hy as [Hy|Hy].
        * rewrite senv_heads_erase in Hy. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
        * apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
          destruct (GrelM_heads κ N _ _ _ _ _ HG Hb o S x Ho) as (h0 & Hh & Hle).
          eapply w_le_trans; [|exact Hle]. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
    - simpl. apply kabove_union; [done|by eapply threal_age_above|by eapply GrelM_age_above].
    - intros W'' Ψ0 HW' HC Hp Hcc. simpl in Hcc.
      pose proof (ccall_mfsub a _ _ Hp Hcc) as Hc0. rewrite mfsub_union in Hc0.
      destruct (mcle_split _ _ _ (proj2 (mdisj_mfsub a _ _) Hd) Hc0) as (Ψ1' & Ψ2' & -> & Hd12 & C1 & C2).
      pose proof (Hbody W'' (wext_trans _ _ _ HW HW') HC n W'' Ψ1' Ψ2' γ (wext_refl _)) as HE.
      eapply Em_stop; [done|apply HE|by apply val_irred].
      + eapply threal_mcle; [eapply threal_age; [exact HaT|exact HT]|exact C1].
      + done.
      + eapply GrelM_mcle; [exact C2|]. eapply GrelM_mono; [exact HW'|]. by eapply GrelM_age.
  Qed.

  (** A rule that splits its context binds its first premise e in a frame
      that holds the other part. That part ages by the cost c1 of e. *)
  Lemma msem_bind (mk : (nat → expr) → frame) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e t T U c1 d :
    plain T → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' → fle c1 d →
    (∀ γ, subst γ t = fill_frame (mk γ) (subst γ e)) → (∀ γ, frame_val (mk γ)) →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e T c1) →
    (∀ W' j Ψv v ΨΘ Ψγ γ i, W ⊑ W' → fle (Some i) c1 → threal Θ2' ΨΘ → ΨΘ ##ₘ Ψγ →
       GrelM κ N j W' Ψγ Δ2' γ → Ψv ##ₘ ΨΘ ∪ Ψγ → V j W' Ψv T v →
       E j W' (Ψv ∪ (ΨΘ ∪ Ψγ)) U F (fsub d (Some i)) (fill_frame (mk γ) v)) →
    msem κ N W Θ Δ F t U d.
  Proof.
    intros HpT Hs Hl HaT HaD Hcd Ht Hf He Hk n W' ΨΘ Ψγ γ HW HT Hd HG.
    destruct (threal_split _ _ _ _ Hs HT) as (ΨΘ1 & ΨΘ2 & -> & HdΘ & HT1 & HT2).
    destruct (GrelM_split κ N _ _ _ _ _ _ _ Hl HG) as (Ψγ1 & Ψγ2 & Hdγ & -> & HG1 & HG2).
    apply map_disjoint_union_l in Hd as [Hd1 Hd2].
    apply map_disjoint_union_r in Hd1 as [Hd11 Hd12]. apply map_disjoint_union_r in Hd2 as [Hd21 Hd22].
    rewrite union4 by done. rewrite Ht.
    apply (Em_bind κ N n (mk γ) W' (ΨΘ1 ∪ Ψγ1) (ΨΘ2 ∪ Ψγ2) T U F c1 d).
    - exact HpT.
    - apply Hf.
    - apply map_disjoint_union_l. split; apply map_disjoint_union_r; split; try done; by symmetry.
    - unfold kabove. apply kabove_union; [done|by eapply threal_age_above|by eapply GrelM_age_above].
    - done.
    - eapply Em_cover; [|exact (He (senv_heads (mproj (ΨΘ2 ∪ Ψγ2))) n W' ΨΘ1 Ψγ1 γ HW HT1 Hd11 HG1)].
      intros y [Hy|Hy]%elem_of_union.
      { exists y. split; [set_solver|by left]. }
      destruct (lenv_bot Δ2) eqn:Hb.
      { exists y. split; [set_solver|by left]. }
      rewrite mproj_union in Hy. apply senv_heads_union in Hy as [Hy|Hy].
      + exists y. split; [|by left]. rewrite (proj1 HT2), senv_heads_erase in Hy. set_solver.
      + apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
        destruct (GrelM_heads κ N _ _ _ _ _ HG2 Hb o S x Ho) as (h & Hh & Hle).
        exists h. split; [set_solver|done].
    - intros W'' j Ψv v i HW' Hj Hdv Hi HV.
      rewrite mminus_union.
      apply (Hk W'' j Ψv v (mminus i ΨΘ2) (mminus i Ψγ2) γ i); [by eapply wext_trans|done
        |by eapply threal_after| |eapply GrelM_after; [exact HaD|exact Hi|exact Hj|exact HW'|exact HG2]| |done].
      + apply map_disjoint_dom. rewrite !dom_mminus. by apply map_disjoint_dom.
      + apply map_disjoint_dom. rewrite dom_union_L, !dom_mminus, <-dom_union_L. by apply map_disjoint_dom.
  Qed.

  (** A frame that holds no end of its own: an operator or an injection. *)
  Lemma msem_frame0 (f : frame) W Θ Δ F e t Targ Tres c0 c :
    plain Targ → frame_val f → (∀ γ, subst γ t = fill_frame f (subst γ e)) → fle c0 c →
    (∀ W' j Ψv v i, W ⊑ W' → fle (Some i) c0 → V j W' Ψv Targ v →
       E j W' Ψv Tres F (fsub c (Some i)) (fill_frame f v)) →
    msem κ N W Θ Δ F e Targ c0 → msem κ N W Θ Δ F t Tres c.
  Proof.
    intros Hp Hf Ht Hc Hred He n W' ΨΘ Ψγ γ HW HT Hd HG. rewrite Ht.
    rewrite <-(map_union_empty (ΨΘ ∪ Ψγ)).
    apply (Em_bind κ N n f W' _ ∅ Targ Tres F c0 c); [done|done|apply map_disjoint_empty_r|apply kabove_empty|done| |].
    - rewrite mproj_empty, senv_heads_empty, union_empty_r_L. by apply He.
    - intros W'' j Ψv v i HW' _ _ Hi Hv. rewrite mminus_empty, map_union_empty.
      apply Hred; [by eapply wext_trans|done|done].
  Qed.

  (** The rule of an operator, for a redex lemma at the value. *)
  Lemma msem_op k W Θ Δ F e Targ Tres c0 c :
    fle c0 c →
    (∀ W' j Ψv v i, W ⊑ W' → fle (Some i) c0 → V j W' Ψv Targ v →
       E j W' Ψv Tres F (fsub c (Some i)) (Op k v)) →
    msem κ N W Θ Δ F e Targ c0 → msem κ N W Θ Δ F (Op k e) Tres c.
  Proof. intros Hc H. by apply (msem_frame0 (FOp k)). Qed.

  (** *** Values *)

  Lemma msem_unit W Δ F c : lenv_unl Δ → msem κ N W ∅ Δ F EUnit TUnit c.
  Proof.
    intros HΔ n W' ΨΘ Ψγ γ HW HT Hd HG.
    rewrite (GrelM_unl κ N _ _ _ _ _ HΔ HG), (threal_empty _ HT), map_union_empty.
    apply Vm_Em. by apply Vm_unit_iff.
  Qed.

  Lemma msem_var W Δ F x T c : lenv_only Δ x T → msem κ N W ∅ Δ F (Var x) T c.
  Proof.
    intros HΔ n W' ΨΘ Ψγ γ HW HT Hd HG. rewrite (threal_empty _ HT), map_empty_union.
    apply Vm_Em. by eapply GrelM_only.
  Qed.

  Lemma msem_chan W Δ F o S x a mt c :
    lenv_unl Δ → msem κ N W {[o := TE S x a mt]} Δ F (Chan o) (TSess S x a mt) c.
  Proof.
    intros HΔ n W' ΨΘ Ψγ γ HW HT Hd HG. rewrite (GrelM_unl κ N _ _ _ _ _ HΔ HG), map_union_empty.
    destruct (threal_single _ _ _ _ _ _ HT) as (fm & -> & Ha & Hm).
    apply Vm_Em. apply Vm_sess_iff. exists o, S, fm. split_and!; [done|done|apply seqv_refl|].
    simpl. split_and!; [done|apply ssub_refl|done].
  Qed.

  Lemma msem_inj (i : bool) W Θ Δ F e T U c :
    msem κ N W Θ Δ F e (if i then U else T) c → msem κ N W Θ Δ F (Inj i e) (TSum T U) c.
  Proof.
    apply (msem_frame0 (FInj i)); [done|done|apply fle_refl|]. intros W' j Ψv v i' _ _ HV.
    apply Vm_Em, Vm_sum_iff. destruct i; [right|left]; eauto.
  Qed.

  (** E-At and E-Fresh (2026-12-14, split-fresh): E at Иι. T is E at
      every placement, so each placement is a projection. *)
  Lemma msem_at W Θ Δ F e T p c :
    msem κ N W Θ Δ F e (TFresh T) c → msem κ N W Θ Δ F e (ty_inst [p] T) c.
  Proof.
    intros H n W' ΨΘ Ψγ γ HW HT Hd HG. specialize (H n W' ΨΘ Ψγ γ HW HT Hd HG).
    rewrite Em_fresh_iff in H. exact (H W' (PAt p) (wext_refl W') I).
  Qed.

  Lemma msem_fresh W Θ Δ F e T C c :
    new_sem W C → msem κ N W Θ Δ F e (TFresh T) c → msem κ N W Θ Δ F e (TEx LBot 1 C T) c.
  Proof.
    intros HC H n W' ΨΘ Ψγ γ HW HT Hd HG. specialize (H n W' ΨΘ Ψγ γ HW HT Hd HG).
    rewrite Em_fresh_iff in H. exact (H W' (PFresh C) (wext_refl W') (new_sem_mono _ _ _ HW HC)).
  Qed.

  Lemma msem_packp W Θ Δ F e m T xs c :
    length xs = m → plain T → msem κ N W Θ Δ F e (ty_inst xs T) c → msem κ N W Θ Δ F e (TExP m T) c.
  Proof.
    intros Hxs Hp. apply msem_conv; [by apply plain_pinst| |apply fle_refl]. intros m' W2 Ψ v HW2 HV.
    apply Vm_exp_iff. by exists xs.
  Qed.

  Lemma msem_conj W Θ Δ F e lb C T c :
    plain T → wholds W C [] → lbx_ok W lb T →
    msem κ N W Θ Δ F e T c → msem κ N W Θ Δ F e (TAnd lb C T) c.
  Proof.
    intros Hp HC Hlb. apply msem_conv; [done| |apply fle_refl]. intros m' W2 Ψ v HW2 HV.
    apply Vm_and_iff. split_and!; [|by eapply wholds_mono|done].
    pose proof (lbx_ok_mono _ _ _ _ HW2 Hlb) as Hlb2.
    destruct lb as [| |l]; simpl in Hlb2 |- *; [|done|].
    - destruct Hlb2 as [Hh Hb]. apply senv_heads_empty_iff. apply map_empty. intros o.
      destruct (mproj Ψ !! o) as [[S x]|] eqn:E; [|done].
      destruct (Vm_heads κ _ _ _ _ _ _ HV Hb o S x E) as (h0 & Hh0 & _). set_solver.
    - destruct Hlb2 as [Hh Hb]. intros y Hy. apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
      destruct (Vm_heads κ _ _ _ _ _ _ HV Hb o S x Ho) as (h0 & Hh0 & Hle).
      eapply w_le_trans; [by apply Hh|exact Hle].
  Qed.

  (** E-Abs. The body sees the context aged by the credit a, at counters
      at or above the counters at creation minus a. *)
  Lemma msem_abs W Θ Θh Δ Δh F e T U a ub lb c c' :
    tfacts Θ Δ (Lam e) →
    (lb = LBot ∨ (lenv_bot Δ = false ∧ lbx_le W lb (tenv_heads Θ ∪ lenv_heads Δ))) →
    thage a Θ Θh → lage a Δ Δh →
    (∀ W1 F', W ⊑ W1 → ub_ltu W1 ub F' → msem κ N W1 Θh (Some T :: Δh) F' e U c) →
    msem κ N W Θ Δ F (Lam e) (TLolli ub lb c T U a) c'.
  Proof.
    intros Htf Hlb0 HaT HaD Hbody n W' ΨΘ Ψγ γ HW HT Hd HG. apply Vm_Em, Vm_lolli_iff.
    assert (dom ΨΘ = dom Θ) as HdΘ by (by rewrite <-dom_mproj, (proj1 HT), dom_tenv_erase).
    exists (subst (up γ) e). split_and!.
    - done.
    - destruct Hlb0 as [->|[Hb Hlb]]; [done|].
      rewrite mproj_union, (proj1 HT).
      destruct lb as [| |l]; simpl in Hlb |- *; [| done |].
      + apply senv_heads_empty_iff.
        assert (tenv_heads Θ = ∅ ∧ lenv_heads Δ = ∅) as [H1 H2] by set_solver.
        assert (mproj Ψγ = ∅) as ->.
        { apply map_empty. intros o. destruct (mproj Ψγ !! o) as [[S x]|] eqn:E; [|done].
          destruct (GrelM_heads κ N _ _ _ _ _ HG Hb o S x E) as (h0 & Hh & _). set_solver. }
        rewrite map_union_empty. apply senv_heads_empty_iff. by rewrite senv_heads_erase.
      + intros y Hy. apply senv_heads_union in Hy as [Hy|Hy].
        * rewrite senv_heads_erase in Hy. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
        * apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
          destruct (GrelM_heads κ N _ _ _ _ _ HG Hb o S x Ho) as (h0 & Hh & Hle).
          eapply w_le_trans; [|exact Hle]. eapply w_le_mono; [exact HW|]. apply Hlb. set_solver.
    - simpl. apply kabove_union; [done|by eapply threal_age_above|by eapply GrelM_age_above].
    - intros W'' j Ψ0 Ψ' w F' HW' Hj Hd0 Hub Hp Hcc Hw. rewrite subst1_subst. simpl in Hcc.
      pose proof (ccall_mfsub a _ _ Hp Hcc) as Hc0. rewrite mfsub_union in Hc0.
      destruct (mcle_split _ _ _ (proj2 (mdisj_mfsub a _ _) Hd) Hc0) as (Ψ1' & Ψ2' & -> & Hd12 & C1 & C2).
      apply map_disjoint_union_l in Hd0 as [Hd1' Hd2'].
      assert ((Ψ1' ∪ Ψ2') ∪ Ψ' = Ψ1' ∪ (Ψ' ∪ Ψ2')) as ->.
      { rewrite <-map_union_assoc. f_equal. by apply map_union_comm. }
      apply (Hbody W'' F' (wext_trans _ _ _ HW HW') Hub j W'' Ψ1' (Ψ' ∪ Ψ2') (w .: γ) (wext_refl _)).
      + eapply threal_mcle; [eapply threal_age; [exact HaT|exact HT]|exact C1].
      + apply map_disjoint_union_r. split; [done|done].
      + simpl. exists Ψ', Ψ2'. split_and!; [by symmetry|done|done|].
        eapply GrelM_mcle; [exact C2|]. eapply GrelM_down; [exact (oadd_le_l _ _ _ Hj)|].
        eapply GrelM_mono; [exact HW'|]. by eapply GrelM_age.
  Qed.

  (** *** Compound terms *)

  Lemma msem_app W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 :
    plain T → tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → ub_ltu W ub F →
    thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' → fle c2 a1 →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1
            (TLolli ub lb c T U a1) c1) →
    (∀ B, msem κ N W Θ2' Δ2' (F ∪ lb_heads lb ∪ (if lb_bot lb then B else ∅)) e2 T c2) →
    msem κ N W Θ Δ F (App e1 e2) U (fadd c1 (fadd c2 c)).
  Proof.
    intros HpT Hs Hl Hub HaT HaD Hc2a He1 He2.
    eapply (msem_bind (λ γ, FAppL (subst γ e2)) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 _
              (TLolli ub lb c T U a1) U c1); [exact I|done|done|done|done|apply mf_fadd_l|done|done|exact He1|].
    intros W' j Ψv v ΨΘ Ψγ γ i HW Hi HT Hd HG Hdv HV. simpl.
    pose proof (Vm_val κ _ _ _ _ _ _ HV) as Hvv.
    pose proof HV as (eb & -> & Hlbv & _)%Vm_lolli_iff.
    rewrite (map_union_comm Ψv) by done.
    change (App (Lam eb) (subst γ e2)) with (fill_frame (FAppR (Lam eb)) (subst γ e2)).
    apply (Em_bind κ N j _ W' _ _ T U F c2); [exact HpT|done|by symmetry| |by apply mf_mid| |].
    - unfold kabove. by eapply (Vm_age_above κ N c2 _ (TLolli ub lb c T U (fsub a1 c2))); [apply age_arr|].
    - eapply Em_cover; [|exact (He2 (senv_heads (mproj Ψv)) j W' ΨΘ Ψγ γ HW HT Hd HG)].
      intros y [Hy|Hy]%elem_of_union; [exists y; split; [set_solver|by left]|].
      destruct lb as [| |l]; simpl in Hlbv.
      + rewrite Hlbv in Hy. set_solver.
      + exists y. split; [set_solver|by left].
      + exists l. split; [set_solver|by apply Hlbv].
    - intros W'' j' Ψw w i2 HW' Hj' Hdw Hi2 Hw. simpl.
      rewrite map_union_comm by (apply map_disjoint_dom; rewrite dom_mminus; by apply map_disjoint_dom).
      apply (Em_app κ (Some N) j' W'' (mminus i2 Ψv) Ψw ub lb c T U (fsub a1 c2));
        [apply map_disjoint_dom; rewrite dom_mminus; apply map_disjoint_dom; by symmetry| |by apply mf_app| |done].
      + eapply ub_ltu_mono; [eapply wext_trans; [exact HW|exact HW']|exact Hub].
      + eapply Vm_cle; [by apply mcle_mfsub_mminus|].
        eapply Vm_age; [by apply age_arr|]. eapply Vm_down; [exact Hj'|]. by eapply Vm_mono.
  Qed.

  Lemma msem_pair W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 :
    plain T1 → plain T2 →
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' → tage c2 T1 T1' →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1 T1 c1) →
    (∀ B, msem κ N W Θ2' Δ2' (F ∪ heads T1 ∪ (if hbot T1 then B else ∅)) e2 T2 c2) →
    msem κ N W Θ Δ F (Pair e1 e2) (TProd T1' T2) (fadd c1 c2).
  Proof.
    intros Hp1 Hp2 Hs Hl HaT HaD Hag He1 He2.
    eapply (msem_bind (λ γ, FPairL (subst γ e2)) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 _ T1 _ c1);
      [exact Hp1|done|done|done|done|apply mf_fadd_l|done|done|exact He1|].
    intros W' j Ψv v ΨΘ Ψγ γ i HW Hi HT Hd HG Hdv HV. simpl.
    pose proof (Vm_val κ _ _ _ _ _ _ HV) as Hvv.
    rewrite (map_union_comm Ψv) by done.
    change (Pair v (subst γ e2)) with (fill_frame (FPairR v) (subst γ e2)).
    apply (Em_bind κ N j _ W' _ _ T2 _ F c2); [exact Hp2|done|by symmetry| |by apply mf_seq| |].
    - unfold kabove. by eapply Vm_age_above.
    - eapply Em_cover; [|exact (He2 (senv_heads (mproj Ψv)) j W' ΨΘ Ψγ γ HW HT Hd HG)].
      intros y [Hy|Hy]%elem_of_union; [exists y; split; [set_solver|by left]|].
      destruct (hbot T1) eqn:Hb; [exists y; split; [set_solver|by left]|].
      apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
      destruct (Vm_heads κ _ _ _ _ _ _ HV Hb o S x Ho) as (h0 & ? & ?).
      exists h0. split; [set_solver|done].
    - intros W'' j' Ψw w i2 HW' Hj' Hdw Hi2 Hw. simpl.
      rewrite map_union_comm by (apply map_disjoint_dom; rewrite dom_mminus; by apply map_disjoint_dom).
      apply Vm_Em, Vm_prod_iff. exists v, w, (mminus i2 Ψv), Ψw. split_and!; [done| |done| |done].
      + apply map_disjoint_dom. rewrite dom_mminus. apply map_disjoint_dom. by symmetry.
      + eapply Vm_cle; [by apply mcle_mfsub_mminus|].
        eapply Vm_age; [exact Hag|]. eapply Vm_down; [exact Hj'|]. by eapply Vm_mono.
  Qed.

  Lemma msem_letu W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 :
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1 TUnit c1) →
    msem κ N W Θ2' Δ2' F e2 T c2 →
    msem κ N W Θ Δ F (LetU e1 e2) T (fadd c1 c2).
  Proof.
    intros Hs Hl HaT HaD He1 He2.
    eapply (msem_bind (λ γ, FLetU (subst γ e2)) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 _ TUnit _ c1);
      [exact I|done|done|done|done|apply mf_fadd_l|done|done|exact He1|].
    intros W' j Ψv v ΨΘ Ψγ γ i HW Hi HT Hd HG Hdv HV. simpl.
    apply Vm_unit_iff in HV as [-> ->]. rewrite map_empty_union.
    apply (Em_beta κ (Some N) _ _ _ _ _ _ _ (subst γ e2)).
    - intros α e'' Hst. assert (head_step (LetU EUnit (subst γ e2)) α e'') as Hh by head_only.
      inversion Hh; by subst.
    - apply tstep_head, t_act_let_unit.
    - intros jb Hjb. eapply (Em_fle κ (Some N) jb W' _ T _ c2); [by apply mf_seq|].
      apply He2; [done|done|done|]. eapply GrelM_down; [|exact HG]. exact (oadd_le_l _ _ _ Hjb).
  Qed.

  Lemma msem_letp W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 :
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → thage c1 Θ2 Θ2' → lage c1 Δ2 Δ2' →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e1
            (TProd T1 T2) c1) →
    msem κ N W Θ2' (Some T2 :: Some T1 :: Δ2') F e2 T c2 →
    msem κ N W Θ Δ F (LetP e1 e2) T (fadd c1 c2).
  Proof.
    intros Hs Hl HaT HaD He1 He2.
    eapply (msem_bind (λ γ, FLetP (subst (up (up γ)) e2)) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e1 _
              (TProd T1 T2) _ c1); [exact I|done|done|done|done|apply mf_fadd_l|done|done|exact He1|].
    intros W' j Ψv v ΨΘ Ψγ γ i HW Hi HT Hd HG Hdv HV. simpl.
    apply Vm_prod_iff in HV as (v1 & v2 & Ψa & Ψb & -> & Hdab & -> & H1 & H2).
    pose proof (Vm_val κ _ _ _ _ _ _ H1) as Hv1. pose proof (Vm_val κ _ _ _ _ _ _ H2) as Hv2.
    apply (Em_beta κ (Some N) _ _ _ _ _ _ _ (subst (v2 .: v1 .: γ) e2)).
    - intros α e'' Hst. assert (head_step (LetP (Pair v1 v2) (subst (up (up γ)) e2)) α e'') as Hh
        by head_only.
      inversion Hh; subst. split; [done|]. by rewrite subst2_subst.
    - rewrite <-(subst2_subst v1 v2 γ e2). by apply tstep_head, t_act_let_pair.
    - intros jb Hjb. assert (ole jb j) as Hjbj by exact (oadd_le_l _ _ _ Hjb).
      apply map_disjoint_union_l in Hdv as [Hda Hdb].
      apply map_disjoint_union_r in Hda as [Hda1 Hda2]. apply map_disjoint_union_r in Hdb as [Hdb1 Hdb2].
      assert ((Ψa ∪ Ψb) ∪ (ΨΘ ∪ Ψγ) = ΨΘ ∪ (Ψb ∪ (Ψa ∪ Ψγ))) as ->.
      { rewrite (map_union_comm Ψa Ψb) by done.
        rewrite <-(map_union_assoc Ψb Ψa), (map_union_assoc Ψa ΨΘ Ψγ).
        rewrite (map_union_comm Ψa ΨΘ) by done.
        rewrite <-(map_union_assoc ΨΘ Ψa Ψγ), (map_union_assoc Ψb ΨΘ).
        rewrite (map_union_comm Ψb ΨΘ) by done.
        by rewrite <-(map_union_assoc ΨΘ Ψb). }
      eapply (Em_fle κ (Some N) jb W' _ T _ c2); [by apply mf_seq|].
      apply He2; [done|done| |].
      + apply map_disjoint_union_r. split; [by symmetry|].
        apply map_disjoint_union_r. split; [by symmetry|done].
      + simpl. exists Ψb, (Ψa ∪ Ψγ). split_and!.
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * done.
        * eapply Vm_down; [|exact H2]. exact Hjbj.
        * exists Ψa, Ψγ. split_and!; [done|done| |].
          { eapply Vm_down; [|exact H1]. exact Hjbj. }
          { eapply GrelM_down; [|exact HG]. exact Hjbj. }
  Qed.

  Lemma msem_case W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 :
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → thage c0 Θ2 Θ2' → lage c0 Δ2 Δ2' →
    (∀ B, msem κ N W Θ1 Δ1 (F ∪ tenv_heads Θ2 ∪ lenv_heads Δ2 ∪ (if lenv_bot Δ2 then B else ∅)) e
            (TSum T1 T2) c0) →
    msem κ N W Θ2' (Some T1 :: Δ2') F e1 T c1 →
    msem κ N W Θ2' (Some T2 :: Δ2') F e2 T c2 →
    msem κ N W Θ Δ F (Case e e1 e2) T (fadd c0 (fmax c1 c2)).
  Proof.
    intros Hs Hl HaT HaD He He1 He2.
    eapply (msem_bind (λ γ, FCase (subst (up γ) e1) (subst (up γ) e2)) W Θ Θ1 Θ2 Θ2' Δ Δ1 Δ2 Δ2' F e _
              (TSum T1 T2) _ c0); [exact I|done|done|done|done|apply mf_fadd_l|done|done|exact He|].
    intros W' j Ψv v ΨΘ Ψγ γ i HW Hi HT Hd HG Hdv HV. simpl.
    destruct (mf_case i c0 c1 c2 Hi) as [F1 F2].
    apply map_disjoint_union_r in Hdv as [Hdv1 Hdv2].
    rewrite map_union_assoc, (map_union_comm Ψv ΨΘ), <-map_union_assoc by done.
    apply Vm_sum_iff in HV as [(v' & -> & HV)|(v' & -> & HV)];
      pose proof (Vm_val κ _ _ _ _ _ _ HV) as Hv.
    - apply (Em_beta κ (Some N) _ _ _ _ _ _ _ (subst (v' .: γ) e1)).
      + intros α e'' Hst. assert (head_step (Case (Inj false v') (subst (up γ) e1) (subst (up γ) e2)) α e'')
          as Hh by head_only.
        inversion Hh; subst. split; [done|]. by rewrite subst1_subst.
      + rewrite <-(subst1_subst v' γ e1). by apply tstep_head, t_act_case_inl.
      + intros jb Hjb. eapply (Em_fle κ (Some N) jb W' _ T _ c1); [exact F1|].
        apply He1; [done|done| |].
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * simpl. exists Ψv, Ψγ. split_and!; [done|done| |].
          { eapply Vm_down; [|exact HV]. exact (oadd_le_l _ _ _ Hjb). }
          { eapply GrelM_down; [|exact HG]. exact (oadd_le_l _ _ _ Hjb). }
    - apply (Em_beta κ (Some N) _ _ _ _ _ _ _ (subst (v' .: γ) e2)).
      + intros α e'' Hst. assert (head_step (Case (Inj true v') (subst (up γ) e1) (subst (up γ) e2)) α e'')
          as Hh by head_only.
        inversion Hh; subst. split; [done|]. by rewrite subst1_subst.
      + rewrite <-(subst1_subst v' γ e2). by apply tstep_head, t_act_case_inr.
      + intros jb Hjb. eapply (Em_fle κ (Some N) jb W' _ T _ c2); [exact F2|].
        apply He2; [done|done| |].
        * apply map_disjoint_union_r. split; [by symmetry|done].
        * simpl. exists Ψv, Ψγ. split_and!; [done|done| |].
          { eapply Vm_down; [|exact HV]. exact (oadd_le_l _ _ _ Hjb). }
          { eapply GrelM_down; [|exact HG]. exact (oadd_le_l _ _ _ Hjb). }
  Qed.
End rules.

(** ** Groundings with marks (2026-12-13, split-box)

    A marked variable of Δ holds, at level n, a value in V at every level
    below n with no ends, as [GrelL] of compat/LiveRules.v. E-Rec marks
    its self, and only a box carries marks, so the rules with marks are
    the rules a box can end with. *)

Fixpoint GrelML (κ : ctable) (N : mode) (n : Ix) (W : world) (Ψ : menv) (Δ : lenv) (L : nat → bool)
    (γ : nat → expr) : Prop :=
  match Δ with
  | [] => Ψ = ∅
  | None :: Δ' => GrelML κ N n W Ψ Δ' (λ x, L (S x)) (λ x, γ (S x))
  | Some T :: Δ' =>
      if L 0 then
        (unlimited T ∧ ∀ j, olt j n → Vm κ (Some N) j W ∅ T (γ 0)) ∧
        GrelML κ N n W Ψ Δ' (λ x, L (S x)) (λ x, γ (S x))
      else
        ∃ Ψ1 Ψ2, Ψ1 ##ₘ Ψ2 ∧ Ψ = Ψ1 ∪ Ψ2 ∧
          Vm κ (Some N) n W Ψ1 T (γ 0) ∧ GrelML κ N n W Ψ2 Δ' (λ x, L (S x)) (λ x, γ (S x))
  end.

Definition msemL (κ : ctable) (N : mode) (W : world) (Θ : tenv) (Δ : lenv) (L : nat → bool)
    (F : gset point) (t : expr) (T : ty) (c : fuel) : Prop :=
  ∀ n W' ΨΘ Ψγ γ, W ⊑ W' → threal Θ ΨΘ → ΨΘ ##ₘ Ψγ → GrelML κ N n W' Ψγ Δ L γ →
    Em κ (Some N) n W' (ΨΘ ∪ Ψγ) T F c (subst γ t).

Section marks.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).
  Local Abbreviation G := (GrelML κ N).

  Lemma GrelML_nomarks n W Ψ Δ : ∀ L γ, (∀ x, L x = false) → G n W Ψ Δ L γ ↔ GrelM κ N n W Ψ Δ γ.
  Proof.
    revert Ψ. induction Δ as [|[T|] Δ IH]; intros Ψ L γ HL; simpl; [done| |].
    - rewrite HL. setoid_rewrite (IH _ (λ x, L (S x))); [done|intros x; apply HL].
    - apply IH. intros x. apply HL.
  Qed.

  Lemma msemL_nomarks W Θ Δ L F t T c :
    (∀ x, L x = false) → msemL κ N W Θ Δ L F t T c ↔ msem κ N W Θ Δ F t T c.
  Proof.
    intros HL. split; intros H n W' ΨΘ Ψγ γ HW HT Hd HG; apply H; try done.
    - by apply (GrelML_nomarks _ _ _ _ L).
    - by apply (GrelML_nomarks _ _ _ _ L).
  Qed.

  Lemma msemL_false W Θ Δ F t T c : msemL κ N W Θ Δ (λ _, false) F t T c ↔ msem κ N W Θ Δ F t T c.
  Proof. by apply msemL_nomarks. Qed.

  Lemma GrelML_mono n W W' Ψ Δ L γ : W ⊑ W' → G n W Ψ Δ L γ → G n W' Ψ Δ L γ.
  Proof.
    intros HW. revert Ψ L γ. induction Δ as [|[T|] Δ IH]; intros Ψ L γ; simpl; [done| |auto].
    destruct (L 0).
    - intros [(Hu & HV) HG]. split; [|auto]. split; [done|]. intros j Hj. eapply Vm_mono; [done|auto].
    - intros (Ψ1 & Ψ2 & Hd & -> & HV & HG). exists Ψ1, Ψ2. split_and!; try done; [|auto].
      by eapply Vm_mono.
  Qed.

  Lemma GrelML_down n m W Ψ Δ L γ : ole m n → G n W Ψ Δ L γ → G m W Ψ Δ L γ.
  Proof.
    intros Hm. revert Ψ L γ. induction Δ as [|[T|] Δ IH]; intros Ψ L γ; simpl; [done| |auto].
    destruct (L 0).
    - intros [(Hu & HV) HG]. split; [|auto]. split; [done|]. intros j Hj. apply HV.
      exact (olt_trans_le _ _ _ Hj Hm).
    - intros (Ψ1 & Ψ2 & Hd & -> & HV & HG). exists Ψ1, Ψ2. split_and!; try done; [|auto].
      by eapply Vm_down.
  Qed.

  (** Below the level, a marked value is in V. *)
  Lemma GrelML_clear n j W Ψ Δ L γ : olt j n → G n W Ψ Δ L γ → GrelM κ N j W Ψ Δ γ.
  Proof.
    intros Hj. revert Ψ L γ. induction Δ as [|[T|] Δ IH]; intros Ψ L γ; simpl; [done| |].
    - destruct (L 0).
      + intros [(Hu & HV) HG]. exists ∅, Ψ. split_and!; [apply map_disjoint_empty_l
          |by rewrite map_empty_union|by apply HV|]. eapply IH, HG.
      + intros (Ψ1 & Ψ2 & Hd & -> & HV & HG). exists Ψ1, Ψ2. split_and!; try done.
        * eapply Vm_down; [|exact HV]. by apply olt_ole.
        * eapply IH, HG.
    - intros HG. eapply IH, HG.
  Qed.

  Lemma GrelML_unl n W Ψ Δ L γ : lenv_unl Δ → G n W Ψ Δ L γ → Ψ = ∅.
  Proof.
    revert Ψ L γ. induction Δ as [|o Δ IH]; intros Ψ L γ HΔ; simpl; [done|].
    assert (lenv_unl Δ) as HΔ' by (intros o' Ho'; apply HΔ; by right).
    destruct (HΔ o ltac:(left)) as [->|(U & -> & HU)]; simpl.
    - apply IH, HΔ'.
    - destruct (L 0).
      + intros [_ HG]. exact (IH _ _ _ HΔ' HG).
      + intros (Ψ1 & Ψ2 & _ & -> & HV & HG).
        rewrite (Vm_unl_empty κ _ _ _ _ _ _ HU HV), (IH _ _ _ HΔ' HG). apply map_empty_union.
  Qed.

  (** The rules a box ends with, at any marks. *)
  Lemma msemL_conv W Θ Δ L F e T T' c c' :
    plain T →
    (∀ m W2 Ψ v, W ⊑ W2 → V m W2 Ψ T v → V m W2 Ψ T' v) → fle c c' →
    msemL κ N W Θ Δ L F e T c → msemL κ N W Θ Δ L F e T' c'.
  Proof.
    intros Hp Hs Hc He n W' ΨΘ Ψγ γ HW HT Hd HG.
    eapply (Em_ty_mono κ (Some N) n W' T T' c c'); [done| |done|by apply He].
    intros m W2 Ψ v HW2 _. apply Hs. by eapply wext_trans.
  Qed.

  Lemma msemL_instp W Θ Δ L F e m T xs c :
    length xs = m → msemL κ N W Θ Δ L F e (TAllP m T) c → msemL κ N W Θ Δ L F e (ty_inst xs T) c.
  Proof.
    intros Hxs. apply msemL_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 H. rewrite Vm_allp_iff in H. by apply H.
  Qed.

  Lemma msemL_insts W Θ Δ L F e k T ss c :
    length ss = k → Forall contractive ss ∧ Forall sscoped ss → sinsts N ss →
    msemL κ N W Θ Δ L F e (TAllS k T) c → msemL κ N W Θ Δ L F e (sinst_ty (slist ss) T) c.
  Proof.
    intros Hss Hsc Hsi. apply msemL_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 H. rewrite Vm_alls_iff in H. by apply H.
  Qed.

  Lemma msemL_instc W Θ Δ L F e lb C T a c :
    wholds W C [] → msemL κ N W Θ Δ L F e (TImp lb C T a) c → msemL κ N W Θ Δ L F e T c.
  Proof.
    intros HC. apply msemL_conv; [done| |apply fle_refl].
    intros m0 W2 Ψ v HW2 (_ & _ & _ & H)%Vm_imp_iff.
    apply (H W2 Ψ); [apply wext_refl|by eapply wholds_mono|done|apply ccall_refl].
  Qed.

  (** E-Sub at every type (2026-12-14, split-fresh): at a plain type by
      the inclusion of values ([Vm_tsub]), at Иι. T placement by
      placement, by induction on the number of leading И. At a fresh
      base the inclusion is read at the witness of the existential. *)
  Lemma Em_tsub W0 Γ : ∀ T T', tsub W0 Γ T T' → ∀ σ n W Ψ F d d' e,
    wmodels W W0 → hsat W σ Γ → fle d d' →
    E n W Ψ (pinst_ty σ T) F d e → E n W Ψ (pinst_ty σ T') F d' e.
  Proof.
    intros T. remember (fdepth T) as k eqn:Hk. revert T Hk.
    induction k as [k IHk] using lt_wf_ind; intros T Hk T' Hsub σ n W Ψ F d d' e HW Hs Hdd HE.
    destruct T as [| | | | | | | | | | |T0]; try (
      eapply (Em_ty_mono κ (Some N) n W _ _ d d'); [by apply plain_pinst| |exact Hdd|exact HE];
      intros m W2 Ψ2 v HW2 _; apply (Vm_tsub κ N W0 Γ _ _ Hsub σ m W2 Ψ2 v);
      [by apply (wmodels_mono W)|by apply (hsat_mono W)]).
    inversion Hsub as [| | | | | | | | | | |Γ0 T0a T0' Hsub0]; subst.
    cbn [pinst_ty] in HE |- *. rewrite Em_fresh_iff in HE. apply Em_fresh_iff.
    intros W1 ρ HW1 Hρ. specialize (HE W1 ρ HW1 Hρ).
    assert (wmodels W1 W0) as HW1' by (by apply (wmodels_mono W)).
    destruct ρ as [p|C]; simpl in HE |- *.
    - rewrite <-!pclose_ty in HE |- *.
      eapply (IHk (fdepth T0)); [simpl in Hk; lia|done|exact Hsub0|exact HW1'| |exact Hdd|exact HE].
      exact (hsat_open W1 σ Γ 1 bcs_true [p] eq_refl (hsat_mono _ _ _ _ HW1 Hs) (wholds_true W1 [p])).
    - eapply (Em_ty_mono κ (Some N) n W1 _ _ d d'); [done| |exact Hdd|exact HE]. intros m W2 Ψ2 v HW2 _ Hv.
      apply Vm_exp_iff in Hv as (xs & Hxs & Hv). apply Vm_exp_iff. exists xs. split; [done|].
      destruct xs as [|π [|]]; simpl in Hxs; try lia.
      unfold ty_inst in Hv |- *. cbn [pinst_ty] in Hv |- *.
      apply Vm_and_iff in Hv as (Hlb & HC & Hv). apply Vm_and_iff. split_and!; [done|done|].
      change (pinst_ty (plist [π]) (pinst_ty (pup 1 σ) T0)) with (ty_inst [π] (pinst_ty (pup 1 σ) T0)) in Hv.
      change (pinst_ty (plist [π]) (pinst_ty (pup 1 σ) T0')) with (ty_inst [π] (pinst_ty (pup 1 σ) T0')).
      rewrite <-!pclose_ty in Hv |- *.
      apply (Vm_tsub κ N W0 (hc_open 1 bcs_true Γ) T0 T0' Hsub0 (pclose [π] 1 σ) m W2 Ψ2 v).
      + apply (wmodels_mono W1); [|done]. by eapply wext_trans.
      + apply (hsat_open W2 σ Γ 1 bcs_true [π] eq_refl); [|apply wholds_true].
        apply (hsat_mono W); [by eapply wext_trans|done].
      + exact Hv.
  Qed.

  Lemma msemL_tsub W0 Γ σ W1 Θ Δ L F e T T' c c' :
    tsub W0 Γ T T' → wmodels W1 W0 → hsat W1 σ Γ → fle c c' →
    msemL κ N W1 Θ Δ L F e (pinst_ty σ T) c → msemL κ N W1 Θ Δ L F e (pinst_ty σ T') c'.
  Proof.
    intros Hsub HW Hs Hc He n W' ΨΘ Ψγ γ HW' HT Hd HG. specialize (He n W' ΨΘ Ψγ γ HW' HT Hd HG).
    eapply (Em_tsub W0 Γ T T' Hsub σ); [by apply (wmodels_mono W1)|by apply (hsat_mono W1)|exact Hc|exact He].
  Qed.

  Lemma msemL_at W Θ Δ L F e T p c :
    msemL κ N W Θ Δ L F e (TFresh T) c → msemL κ N W Θ Δ L F e (ty_inst [p] T) c.
  Proof.
    intros H n W' ΨΘ Ψγ γ HW HT Hd HG. specialize (H n W' ΨΘ Ψγ γ HW HT Hd HG).
    rewrite Em_fresh_iff in H. exact (H W' (PAt p) (wext_refl W') I).
  Qed.

  Lemma msemL_fresh W Θ Δ L F e T C c :
    new_sem W C → msemL κ N W Θ Δ L F e (TFresh T) c → msemL κ N W Θ Δ L F e (TEx LBot 1 C T) c.
  Proof.
    intros HC H n W' ΨΘ Ψγ γ HW HT Hd HG. specialize (H n W' ΨΘ Ψγ γ HW HT Hd HG).
    rewrite Em_fresh_iff in H. exact (H W' (PFresh C) (wext_refl W') (new_sem_mono _ _ _ HW HC)).
  Qed.

  Lemma msemL_packp W Θ Δ L F e m T xs c :
    length xs = m → plain T → msemL κ N W Θ Δ L F e (ty_inst xs T) c → msemL κ N W Θ Δ L F e (TExP m T) c.
  Proof.
    intros Hxs Hp. apply msemL_conv; [by apply plain_pinst| |apply fle_refl]. intros m' W2 Ψ v HW2 HV.
    apply Vm_exp_iff. by exists xs.
  Qed.

  Lemma msemL_conj W Θ Δ L F e lb C T c :
    plain T → wholds W C [] → lbx_ok W lb T →
    msemL κ N W Θ Δ L F e T c → msemL κ N W Θ Δ L F e (TAnd lb C T) c.
  Proof.
    intros Hp HC Hlb. apply msemL_conv; [done| |apply fle_refl]. intros m' W2 Ψ v HW2 HV.
    apply Vm_and_iff. split_and!; [|by eapply wholds_mono|done].
    pose proof (lbx_ok_mono _ _ _ _ HW2 Hlb) as Hlb2.
    destruct lb as [| |l]; simpl in Hlb2 |- *; [|done|].
    - destruct Hlb2 as [Hh Hb]. apply senv_heads_empty_iff. apply map_empty. intros o.
      destruct (mproj Ψ !! o) as [[S x]|] eqn:E; [|done].
      destruct (Vm_heads κ _ _ _ _ _ _ HV Hb o S x E) as (h0 & Hh0 & _). set_solver.
    - destruct Hlb2 as [Hh Hb]. intros y Hy. apply elem_of_senv_heads in Hy as (o & S & x & Ho & ->).
      destruct (Vm_heads κ _ _ _ _ _ _ HV Hb o S x Ho) as (h0 & Hh0 & Hle).
      eapply w_le_trans; [by apply Hh|exact Hle].
  Qed.

  Lemma msemL_genp W Θ Δ L F e m T c c' :
    is_abs e → plain T →
    (∀ xs, length xs = m → msemL κ N W Θ Δ L F e (ty_inst xs T) c) →
    msemL κ N W Θ Δ L F e (TAllP m T) c'.
  Proof.
    intros Hab Hp Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em. rewrite Vm_allp_iff. intros xs Hxs.
    pose proof (Hbody xs Hxs n W' ΨΘ Ψγ γ HW HT Hd HG) as HE.
    eapply Em_stop; [by apply plain_pinst|exact HE|by apply val_irred].
  Qed.

  Lemma msemL_gens W Θ Δ L F e k T c c' :
    is_abs e → plain T →
    (∀ ss, length ss = k → Forall contractive ss ∧ Forall sscoped ss → sinsts N ss →
       msemL κ N W Θ Δ L F e (sinst_ty (slist ss) T) c) →
    msemL κ N W Θ Δ L F e (TAllS k T) c'.
  Proof.
    intros Hab Hp Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em. rewrite Vm_alls_iff. intros ss Hss Hsc Hsi. simpl in Hsi.
    pose proof (Hbody ss Hss Hsc Hsi n W' ΨΘ Ψγ γ HW HT Hd HG) as HE.
    eapply Em_stop; [by apply plain_sinst|exact HE|by apply val_irred].
  Qed.

  (** E-Gen-Imp over a context with no end: the value holds no counter. *)
  Lemma msemL_genc_unl W Δ L F e lb C T a c c' :
    is_abs e → plain T → lenv_unl Δ →
    (∀ W1, W ⊑ W1 → wholds W1 C [] → msemL κ N W1 ∅ Δ L F e T c) →
    msemL κ N W ∅ Δ L F e (TImp lb C T a) c'.
  Proof.
    intros Hab Hp Hu Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    pose proof (threal_empty _ HT) as ->. pose proof (GrelML_unl _ _ _ _ _ _ Hu HG) as ->.
    rewrite map_union_empty.
    assert (is_val (subst γ e)) as Hv by (apply is_abs_val, is_abs_subst, Hab).
    apply Vm_Em, Vm_imp_iff. split_and!.
    - done.
    - rewrite mproj_empty, senv_heads_empty. destruct lb; simpl; [done|done|set_solver].
    - simpl. apply kabove_empty.
    - intros W'' Ψ0 HW' HC Hp Hcc. rewrite mproj_empty in Hp. apply mproj_empty_iff in Hp as ->.
      pose proof (Hbody W'' (wext_trans _ _ _ HW HW') HC n W'' ∅ ∅ γ (wext_refl _) threal_nil
                    (map_disjoint_empty_l _) (GrelML_mono _ _ _ _ _ _ _ HW' HG)) as HE.
      rewrite map_union_empty in HE.
      eapply Em_stop; [done|exact HE|by apply val_irred].
  Qed.

  (** E-Box at any marks. A force costs κ(force) ≥ 1, so the box reads
      its body below the level, where every marked value is in V. *)
  Lemma msemL_box W Δ L F e ub c U c' :
    lenv_unl Δ →
    (∀ W1 F', W ⊑ W1 → ub_lt W1 ub F' → msem κ N W1 ∅ (None :: Δ) F' e U c) →
    msemL κ N W ∅ Δ L F (EBox e) (TBox ub c U) c'.
  Proof.
    intros Hu Hbody n W' ΨΘ Ψγ γ HW HT Hd HG.
    pose proof (threal_empty _ HT) as ->. pose proof (GrelML_unl _ _ _ _ _ _ Hu HG) as ->.
    rewrite map_union_empty.
    apply Vm_Em, Vm_box_iff. split; [done|].
    exists (subst (up γ) e). split; [done|]. intros W2 j F' HW2 Hj Hub.
    assert (olt j n) as Hjn.
    { pose proof (c_force_pos κ) as Hcf. apply (oadd_lt _ (c_force κ)); [lia|exact Hj]. }
    assert (GrelM κ N j W2 ∅ (None :: Δ) (EBox (subst (up γ) e) .: γ)) as HG'.
    { cbn [GrelM]. eapply GrelM_mono; [exact HW2|]. exact (GrelML_clear _ _ _ _ _ _ _ Hjn HG). }
    pose proof (Hbody W2 F' (wext_trans _ _ _ HW HW2) (proj1 (ub_ltu_of _ _ _) Hub)
                  j W2 ∅ ∅ (EBox (subst (up γ) e) .: γ) (wext_refl _) threal_nil
                  (map_disjoint_empty_l _) HG') as Hb.
    rewrite map_union_empty in Hb. rewrite subst1_subst. exact Hb.
  Qed.

  (** E-Rec. The premise reads its self marked, below the level only, and
      its box unrolls to the term of the box itself ([Vm_box_eq]). *)
  Lemma msemL_rec W Δ L F e T c :
    lenv_unl Δ → unlimited T →
    (∀ W1, W ⊑ W1 → msemL κ N W1 ∅ (Some T :: Δ) (true .: L) F (EBox (rename S e)) T c) →
    msemL κ N W ∅ Δ L F (EBox e) T c.
  Proof.
    intros Hu HT Hp n W' ΨΘ Ψγ γ HW HΘ Hd HG.
    pose proof (threal_empty _ HΘ) as ->. pose proof (GrelML_unl _ _ _ _ _ _ Hu HG) as ->.
    rewrite map_union_empty.
    assert (∀ j W2, ole j n → W' ⊑ W2 → V j W2 ∅ T (EBox (subst (up γ) e))) as Hlob.
    { induction j as [j IH] using oind. intros W2 Hj HW2.
      set (v := EBox (subst (up γ) e)).
      assert (G j W2 ∅ (Some T :: Δ) (true .: L) (v .: γ)) as HG'.
      { simpl. split; [split; [done|]|].
        - intros j' Hj'. apply IH; [exact Hj'|exact (ole_trans _ _ _ (olt_ole _ _ Hj') Hj)|done].
        - eapply GrelML_down; [exact Hj|]. eapply GrelML_mono; [exact HW2|exact HG]. }
      pose proof (Hp W2 (wext_trans _ _ _ HW HW2) j W2 ∅ ∅ (v .: γ) (wext_refl _) threal_nil
                    (map_disjoint_empty_l _) HG') as He.
      rewrite map_union_empty in He. cbn [subst] in He.
      pose proof (Em_stop κ _ _ _ _ _ _ _ _ (unlimited_plain _ HT) He ltac:(by apply val_irred)) as HV.
      eapply Vm_box_eq; [|exact HV].
      unfold v. rewrite !subst1_subst, subst_rename. apply subst_ext. intros x. reflexivity. }
    apply Vm_Em. cbn [subst]. apply Hlob; [apply ole_refl|apply wext_refl].
  Qed.
End marks.
