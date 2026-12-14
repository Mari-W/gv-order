(** * The bind lemma of the one relation at mode Some N

      e ∈ E[κ,N]^W _ n⟦Ψ1 ⊢ T ! c1⟧^(F ∪ heads Ψ2)
      every busy end of Ψ2 has a counter at least c1, and c1 ≤ d
      ∀ W' ⊒ W, j ≤ n, i ≤ c1, Ψv. v ∈ V[κ,N]^W' _ j⟦Ψv ⊢ T⟧ ⟹
          K[v] ∈ E[κ,N]^W' _ j⟦Ψv ∪ (Ψ2 − i) ⊢ U ! d − i⟧^F
      ─────────────────────────────────────────────────────────────
      K[e] ∈ E[κ,N]^W _ n⟦Ψ1 ∪ Ψ2 ⊢ U ! d⟧^F

    for one evaluation frame K ([Em_bind]). The frame holds Ψ2. A step of
    the hole is a step of K[e] at the same cost. An action of the hole
    ticks the counters of Ψ2 and the frame d once, so after i actions the
    continuation reads Ψ2 − i at frame d − i (fuel/FuelBind.v, F1). The
    readiness of K[e] is the readiness of the hole with the heads of Ψ2 in
    its future (compat/Bind.v). *)

From GV Require Export relation.MClosure.

(** Every counter i units less. *)
Definition mminus (i : nat) (Ψ : menv) : menv :=
  (λ en : mentry, (en.1, (fsub en.2.1 (Some i), en.2.2))) <$> Ψ.

Section menv_more.
  Implicit Types (Ψ : menv).

  Lemma mpen_union Ψ1 Ψ2 : mpen (Ψ1 ∪ Ψ2) = mpen Ψ1 ∪ mpen Ψ2.
  Proof. apply map_fmap_union. Qed.
  Lemma mctr_union Ψ1 Ψ2 : mctr (Ψ1 ∪ Ψ2) = mctr Ψ1 ∪ mctr Ψ2.
  Proof. apply map_fmap_union. Qed.
  Lemma mtick_union Ψ1 Ψ2 : mtick (Ψ1 ∪ Ψ2) = mtick Ψ1 ∪ mtick Ψ2.
  Proof. apply map_fmap_union. Qed.
  Lemma mtick_delete Ψ o : mtick (delete o Ψ) = delete o (mtick Ψ).
  Proof. apply fmap_delete. Qed.
  Lemma mminus_union i Ψ1 Ψ2 : mminus i (Ψ1 ∪ Ψ2) = mminus i Ψ1 ∪ mminus i Ψ2.
  Proof. apply map_fmap_union. Qed.
  Lemma dom_mminus i Ψ : dom (mminus i Ψ) = dom Ψ.
  Proof. apply dom_fmap_L. Qed.
  Lemma dom_mpen Ψ : dom (mpen Ψ) = dom Ψ.
  Proof. apply dom_fmap_L. Qed.
  Lemma dom_mctr Ψ : dom (mctr Ψ) = dom Ψ.
  Proof. apply dom_fmap_L. Qed.

  Lemma mminus_0 Ψ : mminus 0 Ψ = Ψ.
  Proof.
    apply map_eq. intros o. unfold mminus. rewrite lookup_fmap.
    destruct (Ψ !! o) as [[sx [[f|] m]]|]; simpl; [repeat f_equal; lia|done|done].
  Qed.

  Lemma mminus_tick i Ψ : mminus i (mtick Ψ) = mminus (S i) Ψ.
  Proof.
    apply map_eq. intros o. unfold mminus, mtick. rewrite !lookup_fmap.
    destruct (Ψ !! o) as [[sx [[f|] m]]|]; simpl; [|done|done].
    unfold ctick, ftick. simpl. do 4 f_equal. lia.
  Qed.

  Lemma mpen_mtick Ψ : mpen (mtick Ψ) = mpen Ψ.
  Proof. apply map_eq. intros o. unfold mpen, mtick. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

  Lemma mctr_mtick Ψ : mctr (mtick Ψ) = ctick <$> mctr Ψ.
  Proof. apply map_eq. intros o. unfold mctr, mtick. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

  Lemma mpen_mminus i Ψ : mpen (mminus i Ψ) = mpen Ψ.
  Proof. apply map_eq. intros o. unfold mpen, mminus. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

  Lemma mproj_mminus i Ψ : mproj (mminus i Ψ) = mproj Ψ.
  Proof. apply map_eq. intros o. unfold mproj, mminus. rewrite !lookup_fmap. by destruct (Ψ !! o) as [[]|]. Qed.

  Lemma mdisj_mminus i Ψ1 Ψ2 : Ψ1 ##ₘ mminus i Ψ2 ↔ Ψ1 ##ₘ Ψ2.
  Proof. by rewrite !map_disjoint_dom, dom_mminus. Qed.

  Lemma mdisj_mtick_r Ψ1 Ψ2 : Ψ1 ##ₘ mtick Ψ2 ↔ Ψ1 ##ₘ Ψ2.
  Proof. by rewrite !map_disjoint_dom, dom_mtick. Qed.

  Lemma lookup_mctr Ψ o : mctr Ψ !! o = snd <$> Ψ !! o.
  Proof. unfold mctr. by rewrite lookup_fmap. Qed.

  Lemma lookup_mpen Ψ o : mpen Ψ !! o = (λ en : mentry, en.1.1) <$> Ψ !! o.
  Proof. unfold mpen. by rewrite lookup_fmap. Qed.

  Lemma idle_at_union_l' Ψ1 Ψ2 o : o ∉ dom Ψ2 → idle_at (mpen (Ψ1 ∪ Ψ2)) o ↔ idle_at (mpen Ψ1) o.
  Proof.
    intros Ho. unfold idle_at. rewrite mpen_union.
    rewrite lookup_union_l; [done|]. apply not_elem_of_dom. by rewrite dom_mpen.
  Qed.

  Lemma idle_at_union_r' Ψ1 Ψ2 o : o ∉ dom Ψ1 → idle_at (mpen (Ψ1 ∪ Ψ2)) o ↔ idle_at (mpen Ψ2) o.
  Proof.
    intros Ho. unfold idle_at. rewrite mpen_union.
    rewrite lookup_union_r; [done|]. apply not_elem_of_dom. by rewrite dom_mpen.
  Qed.
End menv_more.

Lemma fsub_0' d : fsub d (Some 0) = d.
Proof. destruct d; simpl; [f_equal; lia|done]. Qed.

Lemma fsub_tick' i f : fsub (ftick f) (Some i) = fsub f (Some (S i)).
Proof. unfold ftick. destruct f; simpl; [f_equal; lia|done]. Qed.

Lemma fle_ftick' f f' : fle f f' → fle (ftick f) (ftick f').
Proof. unfold ftick. destruct f, f'; simpl; lia. Qed.

Section bind.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  (** The ends of the context are busy at least c. *)
  Definition kabove (c : fuel) (Ψ : menv) : Prop := cabove c (mpen Ψ) (mctr Ψ).

  Lemma kabove_tick c Ψ : kabove c Ψ → kabove (ftick c) (mtick Ψ).
  Proof.
    unfold kabove, cabove. rewrite mpen_mtick, mctr_mtick. intros H o f Hf Hi.
    apply lookup_fmap_Some in Hf as (f0 & <- & Hf). apply fle_ftick'. by apply (H o f0).
  Qed.

  (** The ends a step acts on are held. *)
  Lemma Em_sends n W Ψ T F d e σ e' :
    E n W Ψ T F d e → tstep e (LSess σ) e' → sends σ ⊆ dom Ψ.
  Proof.
    intros HE Hst. destruct (Em_step_desc κ (Some N) n W W Ψ T F d e _ e' HE (wext_refl W) Hst) as (T' & _ & _ & H).
    destruct σ as [o w|o w|o|o i|o i|os]; simpl in H |- *.
    - destruct H as (? & ? & ? & ? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
    - destruct H as (? & ? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
    - destruct H as (? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
    - destruct H as (? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
    - destruct H as (? & ? & ? & ? & ? & Ho & _). apply elem_of_dom_2 in Ho. set_solver.
    - destruct H as (o1 & o2 & ? & ? & ? & ? & ? & -> & _ & H1 & H2 & _).
      apply elem_of_dom_2 in H1. apply elem_of_dom_2 in H2. set_solver.
  Qed.

  (** ** Readiness under a frame *)

  Section readiness.
    Context (n : Ix) (W : world) (Ψ1 Ψ2 : menv) (T : ty) (F F' : gset point) (c1 : fuel).
    Context (f : frame) (e : expr) (Hf : frame_val f) (Hv : ¬ is_val e).
    Context (Hd : Ψ1 ##ₘ Ψ2) (HF : F ∪ senv_heads (mproj Ψ2) ⊆ F').
    Context (HpT : plain T) (HE : E n W Ψ1 T F' c1 e).

    Lemma mbind_offered_up o : offered_t (mproj Ψ1) e o → offered_t (mproj (Ψ1 ∪ Ψ2)) (fill_frame f e) o.
    Proof.
      intros [Ho (σ & e' & Hst & Hs)]. split; [rewrite mproj_union, dom_union_L; set_solver|].
      exists σ, (fill_frame f e'). split; [by apply tstep_fill|done].
    Qed.

    Lemma mbind_offered_down o : offered_t (mproj (Ψ1 ∪ Ψ2)) (fill_frame f e) o → offered_t (mproj Ψ1) e o.
    Proof.
      intros [_ (σ & E' & Hst & Hs)].
      destruct (tstep_fill_inv _ _ _ _ Hf Hv Hst) as (e' & Hst' & ->).
      split; [rewrite dom_mproj; by apply (Em_sends _ _ _ _ _ _ _ _ _ HE Hst')|]. eauto.
    Qed.

    Lemma mbind_ready : ready _ W(mproj (Ψ1 ∪ Ψ2) ∣ F, fill_frame f e).
    Proof.
      assert (¬ irred e) as Hni.
      { intros Hi. apply Hv. eapply Vm_val, (Em_stop _ _ _ _ _ _ _ _ _ HpT HE Hi). }
      intros Hs. assert (stable_t e) as Hse.
      { intros α e' Hst. exact (Hs _ _ (tstep_fill _ _ _ _ Hf Hst)). }
      destruct (Em_ready _ _ _ _ _ _ _ _ _ HE Hni Hse) as [[o0 Ho0] Hab]. split; [exists o0; by apply mbind_offered_up|].
      destruct Hab as [(os & e1 & Hl)|Hab].
      { left. exists os, (fill_frame f e1). by apply tstep_fill. }
      right. intros o S x Hoff Hx. pose proof (mbind_offered_down o Hoff) as Hoff1.
      rewrite mproj_union in Hx.
      assert (mproj Ψ1 !! o = Some (S, x)) as Hx1.
      { destruct Hoff1 as [Hin _]. apply elem_of_dom in Hin as [[S1 x1] H1].
        rewrite (lookup_union_Some_l _ _ _ _ H1) in Hx. by simplify_eq. }
      destruct (Hab o S x Hoff1 Hx1) as [H1 H2]. split.
      + intros o' S' x' Hx' Hno. rewrite mproj_union in Hx'.
        apply lookup_union_Some_raw in Hx' as [Hx'|[_ Hx']].
        * apply (H1 o' S' x' Hx'). intros Ho'. by apply Hno, mbind_offered_up.
        * apply H2, HF, elem_of_union_r, elem_of_senv_heads. eauto.
      + intros y Hy. apply H2, HF. set_solver.
    Qed.
  End readiness.

  (** ** The continuation *)

  Definition kont (n : Ix) (f : frame) (T U : ty) (F : gset point) (W : world) (Ψ2 : menv)
      (c1 d : fuel) : Prop :=
    ∀ W' j Ψv v i, W ⊑ W' → ole j n → Ψv ##ₘ Ψ2 → fle (Some i) c1 → V j W' Ψv T v →
      E j W' (Ψv ∪ mminus i Ψ2) U F (fsub d (Some i)) (fill_frame f v).

  Lemma kont_down m n f T U F W Ψ2 c1 d :
    ole m n → kont n f T U F W Ψ2 c1 d → kont m f T U F W Ψ2 c1 d.
  Proof. intros Hmn H W' j Ψv v i HW Hj. apply H; [done|exact (ole_trans _ _ _ Hj Hmn)]. Qed.

  Lemma kont_mono n f T U F W W1 Ψ2 c1 d :
    W ⊑ W1 → kont n f T U F W Ψ2 c1 d → kont n f T U F W1 Ψ2 c1 d.
  Proof. intros HW H W' j Ψv v i HW'. apply H. by eapply wext_trans. Qed.

  Lemma kont_tick n f T U F W Ψ2 c1 d :
    fle (Some 1) c1 → kont n f T U F W Ψ2 c1 d → kont n f T U F W (mtick Ψ2) (ftick c1) (ftick d).
  Proof.
    intros H1 H W' j Ψv v i HW Hj Hd Hi HV. rewrite mminus_tick, fsub_tick'.
    apply H; [done|done|exact (proj1 (mdisj_mtick_r _ _) Hd)|..|done].
    unfold ftick in Hi. destruct c1; simpl in *; lia.
  Qed.

  Lemma Em_bind_plain n : ∀ f W Ψ1 Ψ2 T U F c1 d e,
    plain T → plain U →
    frame_val f → Ψ1 ##ₘ Ψ2 → kabove c1 Ψ2 → fle c1 d →
    E n W Ψ1 T (F ∪ senv_heads (mproj Ψ2)) c1 e →
    kont n f T U F W Ψ2 c1 d →
    E n W (Ψ1 ∪ Ψ2) U F d (fill_frame f e).
  Proof.
    induction n as [n IHn] using oind.
    intros f W Ψ1 Ψ2 T U F c1 d e HpT HpU Hf Hd Hab Hcd HE HK.
    cut (∀ W Ψ1 T F' c1 e, E n W Ψ1 T F' c1 e → plain T → ∀ Ψ2 d, Ψ1 ##ₘ Ψ2 → F ∪ senv_heads (mproj Ψ2) ⊆ F' →
           kabove c1 Ψ2 → fle c1 d → kont n f T U F W Ψ2 c1 d →
           E n W (Ψ1 ∪ Ψ2) U F d (fill_frame f e)).
    { intros H. eapply H; [exact HE|done|done|done|done|done|exact HK]. }
    clear W Ψ1 Ψ2 T c1 d e HpT Hd Hab Hcd HE HK.
    refine (Em_ind κ (Some N) n _ _).
    intros W Ψ1 T F' c1 e Hb HpT Ψ2 d Hd HF Hab Hcd HK.
    assert (E n W Ψ1 T F' c1 e) as HE.
    { apply Em_iff. revert Hb. apply MEbody_mono; [intros; reflexivity|by intros
        |by intros|by intros|by intros ? ? ? ? ? ? ? []|by intros ? ? ? ? []]. }
    destruct (is_val e) eqn:Hv.
    { pose proof (HK W n Ψ1 e 0 (wext_refl W) (ole_refl n) Hd ltac:(by destruct c1; simpl; lia)) as HC.
      rewrite mminus_0, fsub_0' in HC. apply HC.
      apply (Em_stop _ _ _ _ _ _ _ _ _ HpT HE), val_irred. by rewrite Hv. }
    assert (¬ is_val e) as Hnv by (rewrite Hv; intros []).
    apply Em_iff, MEbody_intro; [done|]. intros W1 HW1.
    pose proof (Em_mono κ _ _ _ _ _ _ _ _ _ HW1 HE) as HE1.
    pose proof (kont_mono _ _ _ _ _ _ _ _ _ _ HW1 HK) as HK1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ HpT Hb HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    (* the continuation after a step of cost c, with the context Ψ2' and frames c1', d' *)
    assert (∀ Wx c Ψ1' Ψ2' c1' d' e', W1 ⊑ Wx → Ψ1' ##ₘ Ψ2' → senv_heads (mproj Ψ2') = senv_heads (mproj Ψ2) →
      kabove c1' Ψ2' → fle c1' d' → kont n f T U F W1 Ψ2' c1' d' →
      mat_cost_E n c (E)
        (λ W Ψ1 T F' c1 e, E n W Ψ1 T F' c1 e ∧
          (plain T → ∀ Ψ2 d, Ψ1 ##ₘ Ψ2 → F ∪ senv_heads (mproj Ψ2) ⊆ F' → kabove c1 Ψ2 → fle c1 d →
            kont n f T U F W Ψ2 c1 d → E n W (Ψ1 ∪ Ψ2) U F d (fill_frame f e))) Wx Ψ1' T F' c1' e' →
      mat_cost_E n c (E) (E n) Wx (Ψ1' ∪ Ψ2') U F d' (fill_frame f e')) as Hac.
    { intros Wx c Ψ1' Ψ2' c1' d' e' HWx Hd' Hh Hab' Hcd' HK' [A1 A2]. split.
      - intros Hc. destruct (A1 Hc) as [_ HΦ]. apply HΦ; [done|done|by rewrite Hh|done|done|].
        by eapply kont_mono.
      - intros Hc j Hj. eapply (IHn j (oadd_lt _ _ _ Hc Hj)); [done|done|done|done|done|done| |].
        + eapply Em_future; [|exact (A2 Hc j Hj)]. by rewrite Hh.
        + eapply kont_down; [exact (oadd_le_l _ _ _ Hj)|]. by eapply kont_mono. }
    (* an action ticks the context and both frames *)
    assert (fle (Some 1) c1 → kabove (ftick c1) (mtick Ψ2) ∧ fle (ftick c1) (ftick d) ∧
              kont n f T U F W1 (mtick Ψ2) (ftick c1) (ftick d) ∧
              senv_heads (mproj (mtick Ψ2)) = senv_heads (mproj Ψ2)) as Htick.
    { intros H1c. split_and!; [by apply kabove_tick|by apply fle_ftick'|by apply kont_tick|by rewrite mproj_mtick]. }
    (* an action of the hole is an action of the composite *)
    assert (∀ o, o ∈ dom Ψ1 → cact N c1 (mpen Ψ1) (mctr Ψ1) o →
              cact N d (mpen (Ψ1 ∪ Ψ2)) (mctr (Ψ1 ∪ Ψ2)) o) as Hact.
    { intros o Ho1 (Hi & Ho & Hsp & H1c).
      assert (o ∉ dom Ψ2) as Ho2 by (apply map_disjoint_dom in Hd; set_solver).
      split_and!.
      - destruct Hi as [Hi|Hi]; [by left|right]. by rewrite idle_at_union_l'.
      - rewrite dom_mctr, dom_union_L. set_solver.
      - intros o' fo Ho' Hfo Hi'. rewrite mctr_union in Hfo.
        apply lookup_union_Some_raw in Hfo as [Hfo|[Hn Hfo]].
        + apply (Hsp o' fo); [|done|].
          * apply elem_of_difference. rewrite dom_mctr. split; [rewrite <-dom_mctr; by eapply elem_of_dom_2|set_solver].
          * intros Hi2. apply Hi'. apply idle_at_union_l'; [|done].
            intros Ho'2. apply elem_of_dom_2 in Hfo. rewrite dom_mctr in Hfo.
            apply map_disjoint_dom in Hd. set_solver.
        + eapply fle_trans; [exact H1c|]. apply (Hab o' fo Hfo). intros Hi2. apply Hi'.
          apply idle_at_union_r'; [|done]. rewrite <-dom_mctr. by apply not_elem_of_dom.
      - by eapply fle_trans. }
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - (* (stop) *)
      intros Hirr. exfalso. apply Hnv. eapply Vm_val, Hs.
      intros α e' Hst. by apply (Hirr α (fill_frame f e')), tstep_fill.
    - (* (ready) *)
      intros _. exact (mbind_ready n W1 Ψ1 Ψ2 T F F' c1 f e Hf Hnv Hd HF HpT HE1).
    - (* O-Beta *)
      intros E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      by eapply Hac; [apply wext_refl|done|done|done|done|done|apply H1].
    - (* O-Force *)
      intros E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H3 e' Hst') as [[Hsp H1c] A]. simpl in Hsp, H1c.
      destruct (Htick H1c) as (Ht1 & Ht2 & Ht3 & Ht4). split.
      + split; [|by eapply fle_trans].
        intros o fo Ho Hfo Hi. rewrite mctr_union in Hfo.
        apply lookup_union_Some_raw in Hfo as [Hfo|[Hn Hfo]].
        * apply (Hsp o fo); [rewrite <-dom_mctr; by eapply elem_of_dom_2|done|].
          intros Hi2. apply Hi. apply idle_at_union_l'; [|done].
          intros Ho2. apply elem_of_dom_2 in Hfo. rewrite dom_mctr in Hfo.
          apply map_disjoint_dom in Hd. set_solver.
        * eapply fle_trans; [exact H1c|]. apply (Hab o fo Hfo). intros Hi2. apply Hi.
          apply idle_at_union_r'; [|done]. rewrite <-dom_mctr. by apply not_elem_of_dom.
      + rewrite mtick_union. eapply Hac; [apply wext_refl| |done|done|done|done|exact A].
        rewrite mdisj_mtick_r. apply map_disjoint_dom. rewrite dom_mtick. by apply map_disjoint_dom.
    - (* O-New *)
      intros c E' Hst Hc. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct Hc as [Hc1 Hc2]. rewrite mproj_union, dom_union_L in Hc1, Hc2.
      destruct (H2 c e' Hst' ltac:(split; rewrite ?mproj_union; set_solver)) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|].
      assert (mnew c S π m1 m2 (Ψ1 ∪ Ψ2) = mnew c S π m1 m2 Ψ1 ∪ Ψ2) as -> by (unfold mnew; by rewrite !insert_union_l).
      eapply Hac; [done| |done|done|done|done|exact HS].
      rewrite !dom_mproj in Hc1, Hc2.
      apply map_disjoint_insert_l. split; [apply not_elem_of_dom; set_solver|].
      apply map_disjoint_insert_l. split; [apply not_elem_of_dom; set_solver|done].
    - (* O-Spawn *)
      intros v E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H4 v e' Hst') as (ΨM & Ψr & A1 & -> & A4 & A5).
      apply map_disjoint_union_l in Hd as [HdM Hdr].
      exists ΨM, (Ψr ∪ Ψ2). split_and!.
      + by apply map_disjoint_union_r.
      + by rewrite map_union_assoc.
      + revert A4. apply MVarr_mono; [by intros|by intros|by intros|]. by intros _ ? ? ? ? ? ? [? _].
      + by eapply Hac; [apply wext_refl|done|done|done|done|done|].
    - (* O-Send *)
      intros o w E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H5 o w e' Hst') as (S0 & x & fm & m & U' & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      simpl in A5.
      assert (Ψ2 !! o = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      assert (ΨM ##ₘ Ψ2 ∧ Ψr ##ₘ Ψ2) as [HdM Hdr].
      { apply map_disjoint_union_l. rewrite <-A4. by apply map_disjoint_delete_l. }
      assert (o ∈ dom Ψ1) as Ho1 by (by eapply elem_of_dom_2).
      assert (dom ΨM ⊆ dom Ψ1) as HM.
      { intros o' Ho'. apply (f_equal dom) in A4. rewrite dom_delete_L, dom_union_L in A4. set_solver. }
      destruct (Htick (proj2 (proj2 (proj2 A5)))) as (Ht1 & Ht2 & Ht3 & Ht4).
      exists S0, x, fm, m, U', S, ΨM, (Ψr ∪ Ψ2). split_and!; try done.
      + by apply lookup_union_Some_l.
      + by apply map_disjoint_union_r.
      + by rewrite delete_union, A4, (delete_id Ψ2 o Ho2), map_union_assoc.
      + by apply Hact.
      + rewrite mtick_union, insert_union_l. eapply Hac; [apply wext_refl| |done|done|done|done|exact A7].
        apply map_disjoint_insert_l. split; [unfold mtick; by rewrite lookup_fmap, Ho2|].
        apply map_disjoint_dom. rewrite !dom_mtick. by apply map_disjoint_dom.
    - (* O-Recv *)
      intros o w E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H6 o w e' Hst') as (S0 & x & fm & m & U' & S & A1 & A2 & A2' & A3). simpl in A2'.
      assert (Ψ2 !! o = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      assert (o ∈ dom Ψ1) as Ho1 by (by eapply elem_of_dom_2).
      destruct (Htick (proj2 (proj2 (proj2 A2')))) as (Ht1 & Ht2 & Ht3 & Ht4).
      exists S0, x, fm, m, U', S. split_and!; [by apply lookup_union_Some_l|done|by apply Hact|].
      intros j Ψin Hj Hdin Hw.
      apply map_disjoint_union_l in Hdin as [Hd1 Hd2].
      assert (<[o:=((S, x⁺), (fm.2.1, fm.2))]> (mtick (Ψ1 ∪ Ψ2)) ∪ Ψin =
              (<[o:=((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψ1) ∪ Ψin) ∪ mtick Ψ2) as ->.
      { rewrite mtick_union, insert_union_l, <-!map_union_assoc. f_equal. apply map_union_comm.
        apply map_disjoint_dom. rewrite dom_mtick. apply map_disjoint_dom. by symmetry. }
      eapply (IHn j (c_take_lt κ n j Hj)); [done|done|done| |exact Ht1|exact Ht2| |].
      + apply map_disjoint_union_l. split.
        * apply map_disjoint_insert_l. split; [unfold mtick; by rewrite lookup_fmap, Ho2|].
          apply map_disjoint_dom. rewrite !dom_mtick. by apply map_disjoint_dom.
        * apply map_disjoint_dom. rewrite dom_mtick. apply map_disjoint_dom. by symmetry.
      + eapply Em_future; [|apply A3; [exact Hj|done|done]]. by rewrite Ht4.
      + eapply kont_down; [exact (oadd_le_l _ _ _ Hj)|]. exact Ht3.
    - (* O-Close *)
      intros o E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H7 o e' Hst') as (S0 & x & fm & A1 & A2 & A2' & A3). simpl in A2'.
      assert (Ψ2 !! o = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      assert (o ∈ dom Ψ1) as Ho1 by (by eapply elem_of_dom_2).
      destruct (Htick (proj2 (proj2 (proj2 A2')))) as (Ht1 & Ht2 & Ht3 & Ht4).
      exists S0, x, fm. split_and!; [by apply lookup_union_Some_l|done|by apply Hact|].
      rewrite delete_union, (delete_id Ψ2 o Ho2), mtick_union.
      eapply Hac; [apply wext_refl| |done|done|done|done|exact A3].
      apply map_disjoint_dom. rewrite !dom_mtick, dom_delete_L. apply map_disjoint_dom in Hd. set_solver.
    - (* O-Select *)
      intros o i E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H8 o i e' Hst') as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3). simpl in A2'.
      assert (Ψ2 !! o = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      assert (o ∈ dom Ψ1) as Ho1 by (by eapply elem_of_dom_2).
      destruct (Htick (proj2 (proj2 (proj2 A2')))) as (Ht1 & Ht2 & Ht3 & Ht4).
      exists S0, x, fm, S1, S2. split_and!; [by apply lookup_union_Some_l|done|by apply Hact|].
      rewrite mtick_union, insert_union_l.
      eapply Hac; [apply wext_refl| |done|done|done|done|exact A3].
      apply map_disjoint_insert_l. split; [unfold mtick; by rewrite lookup_fmap, Ho2|].
      apply map_disjoint_dom. rewrite !dom_mtick. by apply map_disjoint_dom.
    - (* O-Branch *)
      intros o i E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H9 o i e' Hst') as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3). simpl in A2'.
      assert (Ψ2 !! o = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      assert (o ∈ dom Ψ1) as Ho1 by (by eapply elem_of_dom_2).
      destruct (Htick (proj2 (proj2 (proj2 A2')))) as (Ht1 & Ht2 & Ht3 & Ht4).
      exists S0, x, fm, S1, S2. split_and!; [by apply lookup_union_Some_l|done|by apply Hact|].
      rewrite mtick_union, insert_union_l.
      eapply Hac; [apply wext_refl| |done|done|done|done|exact A3].
      apply map_disjoint_insert_l. split; [unfold mtick; by rewrite lookup_fmap, Ho2|].
      apply map_disjoint_dom. rewrite !dom_mtick. by apply map_disjoint_dom.
    - (* O-Link *)
      intros os E' Hst. destruct (tstep_fill_inv _ _ _ _ Hf Hnv Hst) as (e' & Hst' & ->).
      destruct (H10 os e' Hst') as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      simpl in A5'. destruct A5' as (Hpl & Hlok).
      assert (Ψ2 !! o1 = None) as Ho1 by (eapply map_disjoint_Some_l; eauto).
      assert (Ψ2 !! o2 = None) as Ho2 by (eapply map_disjoint_Some_l; eauto).
      exists o1, o2, S1, S2, x, fm1, fm2. split_and!; try done; try by apply lookup_union_Some_l.
      + simpl. split.
        * destruct Hpl as (p1 & p2 & P1 & P2 & -> & Hne & G1 & G2 & Hsub).
          exists p1, p2, P1, P2. split_and!; [done|done| | |done].
          { rewrite mpen_union. by apply lookup_union_Some_l. }
          { rewrite mpen_union. by apply lookup_union_Some_l. }
        * subst os. intros q1 q2 r1 r2 Hos Hne G1 G2. apply (Hlok q1 q2 r1 r2 Hos Hne).
          -- rewrite mctr_union in G1. apply lookup_union_Some in G1 as [G1|G1]; [done| |].
             ++ exfalso. apply elem_of_dom_2 in G1. rewrite dom_mctr in G1.
                assert (q1 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as Hq.
                { rewrite Hos. set_solver. }
                apply elem_of_union in Hq as [Hq|Hq]; apply elem_of_singleton in Hq as ->;
                  apply not_elem_of_dom in Ho1; apply not_elem_of_dom in Ho2; done.
             ++ apply map_disjoint_dom. rewrite !dom_mctr. by apply map_disjoint_dom.
          -- rewrite mctr_union in G2. apply lookup_union_Some in G2 as [G2|G2]; [done| |].
             ++ exfalso. apply elem_of_dom_2 in G2. rewrite dom_mctr in G2.
                assert (q2 ∈ ({[o1]} ∪ {[o2]} : gset cend)) as Hq.
                { rewrite Hos. set_solver. }
                apply elem_of_union in Hq as [Hq|Hq]; apply elem_of_singleton in Hq as ->;
                  apply not_elem_of_dom in Ho1; apply not_elem_of_dom in Ho2; done.
             ++ apply map_disjoint_dom. rewrite !dom_mctr. by apply map_disjoint_dom.
      + rewrite !delete_union, (delete_id Ψ2 o2 Ho2), (delete_id Ψ2 o1 Ho1).
        eapply Hac; [apply wext_refl| |done|done|done|done|exact A6].
        by do 2 apply map_disjoint_delete_l.
  Qed.

  (** The continuation at Иι. U, projected to a placement. *)
  Lemma kont_fresh n f T U0 F W Ψ2 c1 d W1 ρ :
    W ⊑ W1 → place_sem W1 ρ → kont n f T (TFresh U0) F W Ψ2 c1 d → kont n f T (placed U0 ρ) F W1 Ψ2 c1 d.
  Proof.
    intros HW Hρ H W' j Ψv v i HW' Hj Hd Hi HV.
    assert (W ⊑ W') as HW0 by (by eapply wext_trans).
    specialize (H W' j Ψv v i HW0 Hj Hd Hi HV).
    rewrite Em_fresh_iff in H. apply H; [apply wext_refl|by eapply (place_sem_mono W1)].
  Qed.

  (** Bind at every result type (2026-12-14, split-fresh): at Иι. U the
      composite is read at every placement, by induction on the number
      of leading И. The type of the hole stays plain. *)
  Lemma Em_bind n f W Ψ1 Ψ2 T U F c1 d e :
    plain T → frame_val f → Ψ1 ##ₘ Ψ2 → kabove c1 Ψ2 → fle c1 d →
    E n W Ψ1 T (F ∪ senv_heads (mproj Ψ2)) c1 e →
    kont n f T U F W Ψ2 c1 d →
    E n W (Ψ1 ∪ Ψ2) U F d (fill_frame f e).
  Proof.
    intros HpT Hf Hd Hab Hcd HE. remember (fdepth U) as k eqn:Hk. revert W U Hk HE.
    induction k as [k IHk] using lt_wf_ind; intros W U Hk HE HK.
    destruct U as [| | | | | | | | | | |U0];
      try (by eapply Em_bind_plain; [done|done|exact Hf|done|done|done|exact HE|exact HK]).
    apply Em_fresh_iff. intros W1 ρ HW1 Hρ. simpl in Hk.
    eapply (IHk (fdepth (placed U0 ρ))); [destruct ρ as [p|C]; [rewrite fdepth_placed_at|]; simpl; lia|done|by eapply Em_mono|].
    by eapply kont_fresh.
  Qed.
End bind.
