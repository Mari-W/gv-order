(** * No τ-divergence from the soup (stage S8, proposal §2.12, Q12)

      soup_no_free_divergence :
        (∀ n, a ∈ S^{W} _ n⟦∅ ⊢ T⟧) → no_free_divergence (erase (s_q a))

    The free steps of κ_L cost nothing, so the live relation reads them
    inside the least fixpoint of one level. A thread in E at a
    positive level therefore admits no infinite sequence of
    administrative steps, its spawned children included, because O-Spawn
    reads the child at the parent's level inside the same fixpoint
    ([Em_tacc]). The τ steps of a soup replace one thread by smaller
    ones and rename the others, so the multiset of the erased threads
    decreases in the multiset extension of the per-thread order
    ([mstep_acc]). The live process conjunct of LF is not needed. *)

From stdpp Require Import relations.
From GV Require Export soup.SoupRun.

(** The order [tRs] of one thread with its children and [admin_back]
    live in lockfree/TauThread.v. *)

(** A thread in E at κ_L at a positive level, with its children, takes
    no infinite sequence of administrative steps. *)
Lemma Em_tacc cm n : ∀ W Ψ T F d e, Em live cm n W Ψ T F d e → Acc tRs (cerase e).
Proof.
  apply (Em_ind live cm n (λ W Ψ T F d e, Acc tRs (cerase e))).
  intros W Ψ T F d e H. destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ H (wext_refl W)) as (_ & _ & Hsteps).
  pose proof (proj1 (MEsteps_r_iff _ _ _ _ _ _ _ _ _ _ _ _ _) Hsteps) as Hobl. clear H Hsteps.
  constructor. intros y Hy.
  assert (∀ α x', tstep (cerase e) α x' → free_lbl α → Acc tRs (cerase x') ∧
            ∀ v, α = LSpawn v → Acc tRs (cerase (App v EUnit))) as Hall.
  { intros α x' Hst Hα.
    destruct (admin_back e α x' (set_map ech (dom Ψ)) Hst Hα) as (α0 & e0 & Hs0 & Hα0 & -> & Hn1 & Hsp).
    pose proof (Hobl α0 e0 Hs0) as Ho.
    destruct α0 as [| |c|v0|[| | | | |os]|o0]; simpl in Hα0; try contradiction; cbn [MEobl_r] in Ho.
    - split; [|intros v1 Hα1; destruct (Hsp v1 Hα1) as (? & Heq & _); discriminate Heq]. by destruct (proj1 Ho eq_refl).
    - split; [|intros v1 Hα1; destruct (Hsp v1 Hα1) as (? & Heq & _); discriminate Heq]. unfold mo_new in Ho.
      assert (cfresh c (mproj Ψ)) as Hcf.
      { pose proof (Hn1 c eq_refl) as Hc. unfold cfresh. rewrite !dom_mproj.
        split; intros Hd; apply Hc; apply elem_of_map; [exists (EPos c)|exists (ENeg c)]; done. }
      destruct (Ho Hcf) as (S & π & Wn & m1 & m2 & _ & _ & HS).
      by destruct (proj1 HS eq_refl).
    - unfold mo_spawn in Ho. destruct Ho as (ΨM & Ψr & _ & _ & Hth & Hpar).
      split; [by destruct (proj1 Hpar eq_refl)|].
      intros v -> . destruct (Hsp v eq_refl) as (v1 & [= <-] & ->).
      destruct Hth as (eb & -> & _ & _ & Hb).
      destruct (Hb W n ΨM ∅ EUnit ∅ (wext_refl W) ltac:(cbn; apply ole_refl) (map_disjoint_empty_r _) eq_refl
                  eq_refl ltac:(destruct cm; [exact (ccall_refl _ _)|exact I])) as [_ Hb2].
      destruct (Hb2 eq_refl (conj eq_refl eq_refl)) as [_ Hacc].
      constructor. intros y' [(α' & x'' & _ & Hs' & ->)|(v' & x'' & Hs' & _)].
      + unfold cerase in Hs'. simpl in Hs'. fold cerase in Hs'.
        apply tstep_inv in Hs' as [Hh|(f & e1 & e1' & Hf & Heq & -> & Hs1)].
        * inversion Hh; subst. rewrite cerase_subst1, cerase_idem. rewrite cerase_subst1 in Hacc. exact Hacc.
        * exfalso. destruct f; simpl in Heq; try discriminate; injection Heq as <- <-;
            apply (val_no_tstep _ _ _ Hs1); simpl; rewrite ?is_val_emap; done.
      + exfalso. unfold cerase in Hs'. simpl in Hs'.
        apply tstep_inv in Hs' as [Hh|(f & e1 & e1' & Hf & Heq & -> & Hs1)]; [inversion Hh|].
        destruct f; simpl in Heq; try discriminate; injection Heq as <- <-;
          apply (val_no_tstep _ _ _ Hs1); simpl; rewrite ?is_val_emap; done.
    - split; [|intros v1 Hα1; destruct (Hsp v1 Hα1) as (? & Heq & _); discriminate Heq]. unfold mo_link in Ho.
      destruct Ho as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & _ & _ & _ & _ & _ & _ & Hc). by destruct (proj1 Hc eq_refl).
    - split; [|intros v1 Hα1; destruct (Hsp v1 Hα1) as (? & Heq & _); discriminate Heq]. unfold mo_discard in Ho.
      destruct Ho as (S0 & x & fm & _ & _ & Hc). by destruct (proj1 Hc eq_refl). }
  destruct Hy as [(α & x' & Hα & Hst & ->)|(v & x' & Hst & ->)].
  - by destruct (Hall α x' Hst Hα).
  - by apply (proj2 (Hall _ x' Hst I) v).
Qed.

(** ** The multiset extension *)

Lemma ms_cancel (M M0 : gmultiset expr) x : M ⊎ {[+ x +]} = M0 ⊎ {[+ x +]} → M0 = M.
Proof. multiset_solver. Qed.
Lemma ms_in (M M0 : gmultiset expr) x z : z ≠ x → M ⊎ {[+ x +]} = M0 ⊎ {[+ z +]} → z ∈ M.
Proof. multiset_solver. Qed.
Lemma ms_rest (M M0 : gmultiset expr) x z :
  M ⊎ {[+ x +]} = M0 ⊎ {[+ z +]} → z ≠ x → z ∈ M → M0 = (M ∖ {[+ z +]}) ⊎ {[+ x +]}.
Proof. multiset_solver. Qed.
Lemma ms_swap (M Y : gmultiset expr) x : M ⊎ {[+ x +]} ⊎ Y = (M ⊎ Y) ⊎ {[+ x +]}.
Proof. multiset_solver. Qed.
Lemma ms_swap' (M Y : gmultiset expr) y : M ⊎ ({[+ y +]} ⊎ Y) = (M ⊎ Y) ⊎ {[+ y +]}.
Proof. multiset_solver. Qed.
Lemma ms_split (M : gmultiset expr) z : z ∈ M → M = M ∖ {[+ z +]} ⊎ {[+ z +]}.
Proof. multiset_solver. Qed.
Lemma ms_empty (M0 : gmultiset expr) x : (∅ : gmultiset expr) = M0 ⊎ {[+ x +]} → False.
Proof. multiset_solver. Qed.
Lemma ms_in_l (Y : gmultiset expr) y : y ∈ {[+ y +]} ⊎ Y.
Proof. multiset_solver. Qed.
Lemma ms_in_r (Y : gmultiset expr) y z : z ∈ Y → z ∈ {[+ y +]} ⊎ Y.
Proof. multiset_solver. Qed.

Section mstep.
  Context (R : expr → expr → Prop).

  (** One element x is replaced by finitely many smaller ones. *)
  Definition mstep (M' M : gmultiset expr) : Prop :=
    ∃ x Y M0, M = M0 ⊎ {[+ x +]} ∧ M' = M0 ⊎ Y ∧ ∀ y, y ∈ Y → R y x.

  Lemma mstep_union_acc (M Y : gmultiset expr) x :
    (∀ x', R x' x → ∀ M, Acc mstep M → Acc mstep (M ⊎ {[+ x' +]})) →
    (∀ y, y ∈ Y → R y x) → Acc mstep M → Acc mstep (M ⊎ Y).
  Proof.
    intros IH HY HM. induction Y as [|y Y IHY] using gmultiset_ind.
    - by rewrite (right_id_L ∅ (⊎)).
    - rewrite ms_swap'. apply (IH y); [apply HY, ms_in_l|]. apply IHY. intros z Hz. by apply HY, ms_in_r.
  Qed.

  Lemma mstep_acc_add x : Acc R x → ∀ M, Acc mstep M → Acc mstep (M ⊎ {[+ x +]}).
  Proof.
    induction 1 as [x _ IHx]. intros M HM. induction HM as [M HMacc IHM].
    constructor. intros N' (z & Y & M0 & Heq & -> & HY).
    destruct (decide (z = x)) as [->|Hne].
    - rewrite (ms_cancel M M0 x Heq).
      apply (mstep_union_acc M Y x); [exact IHx|exact HY|]. constructor. exact HMacc.
    - pose proof (ms_in M M0 x z Hne Heq) as Hz.
      rewrite (ms_rest M M0 x z Heq Hne Hz), ms_swap.
      apply IHM. exists z, Y, (M ∖ {[+ z +]}). split_and!; [by apply ms_split|done|done].
  Qed.

  Lemma mstep_acc M : (∀ x, x ∈ M → Acc R x) → Acc mstep M.
  Proof.
    induction M as [|x M IH] using gmultiset_ind; intros H.
    - constructor. intros N' (z & Y & M0 & Heq & _). exfalso. by apply (ms_empty M0 z).
    - rewrite (comm_L (⊎)). apply mstep_acc_add; [apply H, ms_in_l|].
      apply IH. intros y Hy. by apply H, ms_in_r.
  Qed.
End mstep.

(** ** The τ steps of a soup *)

Definition cmset (E : gmultiset expr) : gmultiset expr := gmultiset_map cerase E.

Lemma cmset_union E1 E2 : cmset (E1 ⊎ E2) = cmset E1 ⊎ cmset E2.
Proof. apply gmultiset_map_disj_union. Qed.
Lemma cmset_singleton e : cmset {[+ e +]} = {[+ cerase e +]}.
Proof. apply gmultiset_map_singleton. Qed.

Lemma cmset_emapE g E : cmset (emapE g E) = cmset E.
Proof.
  induction E as [|e E IH] using gmultiset_ind.
  - unfold emapE. by rewrite gmultiset_map_empty.
  - by rewrite emapE_disj_union, emapE_singleton, !cmset_union, IH, !cmset_singleton, cerase_emap.
Qed.

(** A τ step of a soup is a step of the multiset of its erased threads. *)
Lemma padmin_mstep p p' : pfstep p p' → mstep tRs (cmset p'.2) (cmset p.2).
Proof.
  intros (q & ev & q' & <- & Hst & <- & Had).
  destruct Hst as [C M i α e e' Hi Hs Hα|C M i e c e' Hi Hs|C M i j e v e' Hi Hs Hj
    | | | |C M i e o1 o2 e' Hi Hs HC| |C M i e o e' Hi Hs]; simpl in Had; try contradiction; unfold erase; cbn [fst snd].
  - destruct Hα as [->| ->]; [|by destruct Had].
    rewrite (soup_update M i e e' Hi), (soup_delete M i e Hi), !cmset_union, !cmset_singleton.
    exists (cerase e), {[+ cerase e' +]}, (cmset (soup (delete i M))). split_and!; [done|done|].
    intros y Hy. apply gmultiset_elem_of_singleton in Hy as ->. left. by eapply tR_step; [|exact Hs].
  - rewrite (soup_update M i e e' Hi), (soup_delete M i e Hi), !cmset_union, !cmset_singleton.
    exists (cerase e), {[+ cerase e' +]}, (cmset (soup (delete i M))). split_and!; [done|done|].
    intros y Hy. apply gmultiset_elem_of_singleton in Hy as ->. left. by eapply tR_step; [|exact Hs].
  - assert (i ≠ j) by (intros ->; congruence).
    rewrite soup_insert by (rewrite lookup_insert_ne; done).
    rewrite (soup_update M i e e' Hi), (soup_delete M i e Hi), !cmset_union, !cmset_singleton.
    exists (cerase e), ({[+ cerase e' +]} ⊎ {[+ cerase (App v EUnit) +]}), (cmset (soup (delete i M))).
    split_and!; [done|by rewrite (assoc_L (⊎))|]. intros y Hy.
    apply gmultiset_elem_of_disj_union in Hy as [Hy|Hy]; apply gmultiset_elem_of_singleton in Hy as ->.
    + left. by eapply tR_step; [|exact Hs].
    + right. destruct (tstep_cerase _ _ _ Hs) as (x' & Hx & _). simpl in Hx.
      exists (cerase v), x'. split; [done|]. unfold cerase. simpl. by rewrite emap_emap.
  - rewrite soup_fmap. change (gmultiset_map (emap (csub o1 o2)) (soup (<[i:=e']> M))) with
      (emapE (csub o1 o2) (soup (<[i:=e']> M))). rewrite cmset_emapE.
    rewrite (soup_update M i e e' Hi), (soup_delete M i e Hi), !cmset_union, !cmset_singleton.
    exists (cerase e), {[+ cerase e' +]}, (cmset (soup (delete i M))). split_and!; [done|done|].
    intros y Hy. apply gmultiset_elem_of_singleton in Hy as ->. left. by eapply tR_step; [|exact Hs].
  - rewrite (soup_update M i e e' Hi), (soup_delete M i e Hi), !cmset_union, !cmset_singleton.
    exists (cerase e), {[+ cerase e' +]}, (cmset (soup (delete i M))). split_and!; [done|done|].
    intros y Hy. apply gmultiset_elem_of_singleton in Hy as ->. left. by eapply tR_step; [|exact Hs].
Qed.

Lemma padmin_acc (ME : gmultiset expr) :
  Acc (mstep tRs) ME → ∀ p, cmset p.2 = ME → Acc (λ y x, pfstep x y) p.
Proof.
  induction 1 as [ME _ IH]. intros p <-. constructor. intros p' Hpa.
  apply (IH (cmset p'.2)); [by apply padmin_mstep|done].
Qed.

(** ** No divergence by free steps *)

Theorem soup_no_free_divergence W T a :
  (∀ n, a ∈ S^{W} _ n⟦∅ ⊢ T⟧) → no_free_divergence (erase (s_q a)).
Proof.
  intros Hs p Hp. destruct (pred_star_lift _ _ Hp) as (q' & Hq' & <-).
  destruct (lfsoup_isteps W T (s_q a) q' (λ n, ex_intro _ a (conj eq_refl (Hs n))) Hq' ozero)
    as (a' & <- & Hsa').
  apply (padmin_acc (cmset (soup (s_q a').2))); [|done].
  apply mstep_acc. intros x Hx. unfold cmset in Hx. apply elem_of_gmultiset_map in Hx as (e & -> & He).
  apply elem_of_soup in He as [t Ht].
  destruct Hsa' as (_ & A & U & Hsi).
  exact (Em_tacc _ ozero (s_W a') _ _ _ _ e (s_rel Hsi t e Ht)).
Qed.
