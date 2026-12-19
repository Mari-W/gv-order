(** * The soup along a step (stage S8, proposal §2.12)

    [lfsoup_step]: a closed soup at index n + 1 steps to a closed soup at
    index n at the updated state [lf_next]. One clock suffices: a message
    costs the sender κ(send) = 1 of its own level and the receiver
    κ(recv) = 1 of its own, and a step of cost 0 keeps the level inside
    the least fixpoint of E. The proof reads, for each actor, the
    obligation of its step in the one relation at mode [Some N], and keeps
    every other thread, renamed by the link substitution at a link
    ([Em_rename]). The environment of a thread after the step is the
    environment its obligation names, read through its protocols and
    points and its counters ([kenv_of]). *)

From stdpp Require Import relations.
From GV Require Export soup.Sessions relation.MRename relation.MRedex.

(** ** Levels after a step *)

Lemma mat_cost_E_live N c n j W Ψ T F d e :
  c ≤ 1 → mat_cost_E n c (Em live N) (Em live N n) W Ψ T F d e → olt j n → Em live N j W Ψ T F d e.
Proof.
  intros Hc [H0 H1] Hj. destruct (decide (c = 0)) as [->|Hne].
  - eapply Em_down; [|exact (H0 eq_refl)]. by apply olt_ole.
  - apply (H1 Hne). by replace c with 1 by lia.
Qed.

Lemma mat_cost_V_live N c n j W Ψ T v :
  c ≤ 1 → mat_cost_V n c (Vm live N) (Vm live N n) W Ψ T v → olt j n → Vm live N j W Ψ T v.
Proof.
  intros Hc [H0 H1] Hj. destruct (decide (c = 0)) as [->|Hne].
  - eapply Vm_down; [|exact (H0 eq_refl)]. by apply olt_ole.
  - apply (H1 Hne); [done|]. left. by replace c with 1 by lia.
Qed.

(** ** The parts of an environment *)

Lemma mctr_insert (Ψ : menv) o en : mctr (<[o := en]> Ψ) = <[o := en.2]> (mctr Ψ).
Proof. unfold mctr. by rewrite fmap_insert. Qed.

Lemma mctr_delete (Ψ : menv) o : mctr (delete o Ψ) = delete o (mctr Ψ).
Proof. unfold mctr. by rewrite fmap_delete. Qed.

Lemma mctr_mnew c S x m1 m2 (Ψ : menv) : mctr (mnew c S x m1 m2 Ψ) = cnew m1 m2 c (mctr Ψ).
Proof. unfold mnew, cnew. by rewrite !mctr_insert. Qed.

Lemma mctr_empty : mctr ∅ = ∅.
Proof. apply fmap_empty. Qed.

(** ** Splitting an environment by the moved ends *)

Lemma split_lookup {Y : Type} (Θ ΘM Θr : gmap cend Y) (M : gset cend) o0 v :
  ΘM ##ₘ Θr → Θ = ΘM ∪ Θr → dom ΘM = M →
  (ΘM !! o0 = Some v ↔ o0 ∈ M ∧ Θ !! o0 = Some v) ∧
  (Θr !! o0 = Some v ↔ (o0 ∉ M) ∧ Θ !! o0 = Some v).
Proof.
  intros Hd -> <-. rewrite lookup_union_Some_raw, elem_of_dom.
  split; split.
  - intros H. split; [by eexists|by left].
  - intros [[w Hw] [H|[H1 H2]]]; [done|]. congruence.
  - intros H. destruct (ΘM !! o0) eqn:E.
    + exfalso. by apply (proj1 (map_disjoint_spec _ _) Hd o0 y v).
    + split; [by intros [? ?]|by right].
  - intros [Hn [H|[_ H]]]; [|done]. exfalso. apply Hn. by eexists.
Qed.

(** The entry of an end in its holder's part. *)
Lemma s_held {Y : Type} (K : own) t (m : gmap cend Y) o v :
  kres K t m !! o = Some v → ∃ h, K !! o = Some h ∧ h.(h_th) = t ∧ m !! o = Some v.
Proof. intros H. apply lookup_kres in H as [H (h & Hh & Ht)]. eauto. Qed.

(** ** The clauses of one soup *)

Section soup.
  Context (n : Ix) (W : world) (T : ty) (a : lfstate) (A : senv) (U : nat → ty).
  Context (Hs : soup_inv n W ∅ T a A U).

  Lemma s_rel t e : (s_q a).2 !! t = Some e →
    Em live (Some (Some tt)) n W (kenv A (s_K a) t) (U t) ∅ None e.
  Proof. apply (sp_rel _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_ty t e : (s_q a).2 !! t = Some e → U t = T ∨ U t = TUnit.
  Proof. apply (sp_ty _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_pts o : snd <$> A !! o = h_pt <$> s_K a !! o.
  Proof. rewrite <-!lookup_fmap. f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_domA : dom A = dom (s_K a).
  Proof. rewrite <-(dom_fmap_L snd A), <-(dom_fmap_L h_pt (s_K a)). f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_owner o h : s_K a !! o = Some h → is_Some ((s_q a).2 !! h.(h_th)).
  Proof. apply (sp_owner _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_closed o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 ∨ krel (dom (s_K a)) A o.
  Proof.
    intros H. destruct (sp_closed _ _ _ _ _ _ _ _ Hs o H) as [?|[Hd|[_ Hr]]]; [by left| |by right].
    by rewrite dom_empty_L in Hd.
  Qed.
  (** An end whose dual end is held is an end of a restricted channel. *)
  Lemma s_closed2 o : o ∈ dom (s_K a) → edual o ∈ dom (s_K a) → ech o ∈ (s_q a).1.
  Proof. intros H H'. destruct (s_closed o H) as [?|[Hr _]]; [done|by destruct Hr]. Qed.
  Lemma s_pair o : o ∈ dom (s_K a) → ech o ∈ (s_q a).1 → (edual o) ∈ dom (s_K a).
  Proof. apply (sp_pair _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_closedA o v v' : A !! o = Some v → A !! (edual o) = Some v' → ech o ∈ (s_q a).1.
  Proof.
    intros H1 H2. apply s_closed2; rewrite <-s_domA; [by apply elem_of_dom_2 in H1|by apply elem_of_dom_2 in H2].
  Qed.
  Lemma s_sdual o S x S' x' : A !! o = Some (S, x) → A !! (edual o) = Some (S', x') → x' = pt_dual x ∧ sdual S S'.
  Proof.
    intros H1 H2. apply (sp_sdual _ _ _ _ _ _ _ _ Hs o S x S' x' H1 H2). exact (s_closedA o _ _ H1 H2).
  Qed.
  Lemma s_pdual o P x P' x' : A !! o = Some (P, x) → A !! (edual o) = Some (P', x') → ssub (dual P) P'.
  Proof.
    intros H1 H2. apply (sp_pdual _ _ _ _ _ _ _ _ Hs o P x P' x' H1 H2). exact (s_closedA o _ _ H1 H2).
  Qed.

  Lemma s_cap o h : s_K a !! o = Some h → tcap h.(h_ctr) h.(h_cap).
  Proof. apply (sp_cap _ _ _ _ _ _ _ _ Hs). Qed.
  Lemma s_tsum o h h' : s_K a !! o = Some h → s_K a !! edual o = Some h' → tpair h.(h_cap) h'.(h_cap).
  Proof.
    intros H1 H2. apply (sp_tsum _ _ _ _ _ _ _ _ Hs o h h' H1 H2). apply s_closed2; by eapply elem_of_dom_2.
  Qed.
  Lemma s_kcfin : kcfin (s_K a).
  Proof. intros o h Ho. by destruct (s_cap o h Ho) as [_ H]. Qed.

  Lemma s_kpt o S x : A !! o = Some (S, x) → kpt (s_K a) o = x.
  Proof.
    intros H. pose proof (s_pts o) as Hp. rewrite H in Hp. unfold kpt.
    destruct (s_K a !! o); simpl in *; by simplify_eq.
  Qed.

End soup.

Arguments s_rel {_ _ _ _ _ _} _ _ _ _.
Arguments s_ty {_ _ _ _ _ _} _ _ _ _.

(** ** Lookups of the update *)

Lemma lookup_khand M j K o :
  khand M j K !! o = (λ h, if decide (o ∈ M) then Hold j h.(h_pt) (ftick h.(h_ctr)) h.(h_cap) else h) <$> K !! o.
Proof. apply lookup_kmod. Qed.

Lemma lookup_kspawn M j K o :
  kspawn M j K !! o = (λ h, if decide (o ∈ M) then Hold j h.(h_pt) h.(h_ctr) h.(h_cap) else h) <$> K !! o.
Proof. apply lookup_kmod. Qed.


(** The two invariants on tickets, for a whole map: every counter within
    finite tickets, and the two ends of a channel within both bounds.
    N is not read (the mode, kept until it becomes a unit). *)
Definition kcap_ok (K : own) : Prop :=
  ∀ o h, K !! o = Some h → tcap h.(h_ctr) h.(h_cap).
Definition ktsum_ok (K : own) : Prop :=
  ∀ o h h', K !! o = Some h → K !! edual o = Some h' → tpair h.(h_cap) h'.(h_cap).

(** A change of entries that keeps the tickets and lowers no counter
    above them keeps both invariants. *)
Lemma kcap_ok_kmod f K :
  (∀ o h, (f o h).(h_cap) = h.(h_cap) ∧ fle (f o h).(h_ctr) h.(h_ctr)) → kcap_ok K → kcap_ok (kmod f K).
Proof.
  intros Hf HK o h Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
  destruct (Hf o h0) as [E L]. rewrite E. destruct (HK o h0 Ho) as [H1 H2]. split; [by eapply fle_trans|done].
Qed.

Lemma ktsum_ok_kmod f K :
  (∀ o h, (f o h).(h_cap) = h.(h_cap)) → ktsum_ok K → ktsum_ok (kmod f K).
Proof.
  intros Hf HK o h h' Ho Ho'. rewrite lookup_kmod in Ho, Ho'.
  apply fmap_Some in Ho as (h0 & Ho & ->). apply fmap_Some in Ho' as (h1 & Ho' & ->).
  rewrite !Hf. exact (HK o h0 h1 Ho Ho').
Qed.

Lemma fle_ftick_le f : fle (ftick f) f.
Proof. destruct f; simpl; [lia|done]. Qed.

Lemma kcap_ok_ktick i j M K : kcap_ok K → kcap_ok (ktick i j M K).
Proof. apply kcap_ok_kmod. intros o h. case_decide; simpl; split; auto using fle_refl, fle_ftick_le. Qed.
Lemma ktsum_ok_ktick i j M K : ktsum_ok K → ktsum_ok (ktick i j M K).
Proof. apply ktsum_ok_kmod. intros o h. by case_decide. Qed.
Lemma kcap_ok_khand M j K : kcap_ok K → kcap_ok (khand M j K).
Proof. apply kcap_ok_kmod. intros o h. case_decide; simpl; split; auto using fle_refl, fle_ftick_le. Qed.
Lemma ktsum_ok_khand M j K : ktsum_ok K → ktsum_ok (khand M j K).
Proof. apply ktsum_ok_kmod. intros o h. by case_decide. Qed.
Lemma kcap_ok_kspawn M j K : kcap_ok K → kcap_ok (kspawn M j K).
Proof. apply kcap_ok_kmod. intros o h. case_decide; simpl; split; auto using fle_refl. Qed.
Lemma ktsum_ok_kspawn M j K : ktsum_ok K → ktsum_ok (kspawn M j K).
Proof. apply ktsum_ok_kmod. intros o h. by case_decide. Qed.

Lemma kcap_ok_delete o K : kcap_ok K → kcap_ok (delete o K).
Proof. intros HK o' h Ho. apply lookup_delete_Some in Ho as [_ Ho]. by apply (HK o'). Qed.
Lemma ktsum_ok_delete o K : ktsum_ok K → ktsum_ok (delete o K).
Proof.
  intros HK o' h h' Ho Ho'. apply lookup_delete_Some in Ho as [_ Ho].
  apply lookup_delete_Some in Ho' as [_ Ho']. exact (HK o' h h' Ho Ho').
Qed.

(** An action sets the counter of its end back to the tickets. *)
Lemma kcap_ok_kact o i y K : kcap_ok K → o ∈ dom K → kcap_ok (kact o i y K).
Proof.
  intros HK Ho o' h Ho'. unfold kact in Ho'. apply elem_of_dom in Ho as [h0 Hh0].
  rewrite (kcap_lookup _ _ _ Hh0) in Ho'.
  apply lookup_insert_Some in Ho' as [[<- <-]|[_ Ho']]; [simpl|by apply (HK o')].
  split; [apply fle_refl|exact (proj2 (HK o h0 Hh0))].
Qed.

Lemma ktsum_ok_kact o i y K : ktsum_ok K → o ∈ dom K → ktsum_ok (kact o i y K).
Proof.
  intros HK Ho o' h h' H1 H2. unfold kact in H1, H2. apply elem_of_dom in Ho as [h0 Hh0].
  rewrite (kcap_lookup _ _ _ Hh0) in H1, H2.
  apply lookup_insert_Some in H1 as [[E1 <-]|[Hn1 H1]];
    apply lookup_insert_Some in H2 as [[E2 <-]|[Hn2 H2]]; simpl.
  - exfalso. apply (edual_ne o'). congruence.
  - subst o'. exact (HK o h0 h' Hh0 H2).
  - exact (HK o' h h0 H1 ltac:(by rewrite <-E2)).
  - exact (HK o' h h' H1 H2).
Qed.

Lemma kcap_ok_ksync i j o y y' M K : kcap_ok K → o ∈ dom K → edual o ∈ dom K →
  kcap_ok (ksync i j o y y' M K).
Proof.
  intros HK Ho Ho'. unfold ksync.
  assert (Hd : ∀ o0, o0 ∈ dom K → o0 ∈ dom (khand M j (ktick i j M K))).
  { intros o0. unfold khand, ktick. by rewrite !dom_kmod. }
  apply kcap_ok_kact; [apply kcap_ok_kact; [by apply kcap_ok_khand, kcap_ok_ktick|by apply Hd]|].
  unfold kact. rewrite dom_insert_L. apply elem_of_union_r. by apply Hd.
Qed.

Lemma ktsum_ok_ksync i j o y y' M K : ktsum_ok K → o ∈ dom K → edual o ∈ dom K →
  ktsum_ok (ksync i j o y y' M K).
Proof.
  intros HT Ho Ho'. unfold ksync.
  assert (Hd : ∀ o0, o0 ∈ dom K → o0 ∈ dom (khand M j (ktick i j M K))).
  { intros o0. unfold khand, ktick. by rewrite !dom_kmod. }
  apply ktsum_ok_kact; [apply ktsum_ok_kact; [by apply ktsum_ok_khand, ktsum_ok_ktick|by apply Hd]|].
  unfold kact. rewrite dom_insert_L. apply elem_of_union_r. by apply Hd.
Qed.

(** ** Parts of an inserted entry *)

Lemma kres_insert {Y : Type} K o h t (m : gmap cend Y) v :
  kres (<[o := h]> K) t (<[o := v]> m) =
  if decide (h.(h_th) = t) then <[o := v]> (kres K t m) else delete o (kres K t m).
Proof.
  apply map_eq_some. intros o0 w. rewrite lookup_kres.
  destruct (decide (o0 = o)) as [->|Hne].
  - rewrite !lookup_insert_eq. case_decide as Ht.
    + rewrite lookup_insert_eq. split; [by intros [? ?]|intros <-; split; [done|by exists h]].
    + rewrite lookup_delete_eq. split; [|done]. intros [_ (h' & Hh' & Ht')]. simplify_eq.
  - rewrite !lookup_insert_ne by done. case_decide.
    + rewrite lookup_insert_ne by done. by rewrite lookup_kres.
    + rewrite lookup_delete_ne by done. by rewrite lookup_kres.
Qed.

Lemma ctrs_insert K o h t :
  ctrs (<[o := h]> K) t = if decide (h.(h_th) = t) then <[o := hctr h]> (ctrs K t) else delete o (ctrs K t).
Proof.
  apply map_eq_some. intros o0 f. rewrite lookup_ctrs.
  destruct (decide (o0 = o)) as [->|Hne].
  - rewrite lookup_insert_eq. case_decide as Ht.
    + rewrite lookup_insert_eq. split; [by intros (h' & ? & ? & ?); simplify_eq|intros [= <-]; by exists h].
    + rewrite lookup_delete_eq. split; [|done]. intros (h' & ? & ? & ?). simplify_eq.
  - rewrite lookup_insert_ne by done. case_decide.
    + rewrite lookup_insert_ne by done. by rewrite lookup_ctrs.
    + rewrite lookup_delete_ne by done. by rewrite lookup_ctrs.
Qed.

Lemma kres_delete {Y : Type} K t (m : gmap cend Y) o : kres (delete o K) t (delete o m) = delete o (kres K t m).
Proof.
  apply map_eq_some. intros o0 v. rewrite lookup_delete_Some, !lookup_kres, lookup_delete_Some.
  setoid_rewrite lookup_delete_Some. naive_solver.
Qed.

Lemma ctrs_delete K t o : ctrs (delete o K) t = delete o (ctrs K t).
Proof.
  apply map_eq_some. intros o0 f. rewrite lookup_delete_Some, !lookup_ctrs.
  setoid_rewrite lookup_delete_Some. naive_solver.
Qed.

Lemma kres_notin {Y : Type} K t (m : gmap cend Y) o : o ∉ dom K → delete o (kres K t m) = kres K t m.
Proof.
  intros Ho. apply delete_id. apply lookup_kres_None. right. intros (h & Hh & _).
  apply Ho. by apply elem_of_dom_2 in Hh.
Qed.

Lemma ctrs_notin K t o : o ∉ dom K → delete o (ctrs K t) = ctrs K t.
Proof.
  intros Ho. apply delete_id. destruct (ctrs K t !! o) eqn:E; [|done].
  apply lookup_ctrs in E as (h & Hh & _). exfalso. apply Ho. by apply elem_of_dom_2 in Hh.
Qed.

(** ** Pairing outside the changed ends *)

Lemma pair_frame {Y : Type} (R : cend → Y → Y → Prop) (m m' : gmap cend Y) (Ch : gset cend) :
  (∀ o, o ∈ Ch ↔ edual o ∈ Ch) →
  (∀ o, o ∉ Ch → m' !! o = m !! o) →
  (∀ o v v', m !! o = Some v → m !! edual o = Some v' → R o v v') →
  (∀ o v v', o ∈ Ch → m' !! o = Some v → m' !! edual o = Some v' → R o v v') →
  ∀ o v v', m' !! o = Some v → m' !! edual o = Some v' → R o v v'.
Proof.
  intros HCh Hout Hold Hin o v v' H1 H2. destruct (decide (o ∈ Ch)) as [Ho|Ho]; [by apply Hin|].
  assert (edual o ∉ Ch) as Ho' by (by rewrite <-HCh).
  rewrite Hout in H1 by done. rewrite Hout in H2 by done. by apply Hold.
Qed.

Lemma cends_dual (c : chan) o : o ∈ ({[EPos c]} ∪ {[ENeg c]} : gset cend) ↔ edual o ∈ ({[EPos c]} ∪ {[ENeg c]} : gset cend).
Proof. destruct o; simpl; set_solver. Qed.

(** ** Parts after a hand-over and a tick *)

Lemma split_mres {Y : Type} (Θ ΘM Θr : gmap cend Y) (M : gset cend) :
  ΘM ##ₘ Θr → Θ = ΘM ∪ Θr → dom ΘM = M → ΘM = mres M Θ ∧ Θr = mrem M Θ.
Proof.
  intros Hd HΘ HM. split; apply map_eq_some; intros o v;
    rewrite ?lookup_mres_Some, ?lookup_mrem_Some; destruct (split_lookup Θ ΘM Θr M o v Hd HΘ HM) as [H1 H2];
    [rewrite H1|rewrite H2]; tauto.
Qed.

Lemma kres_khand_from {Y : Type} M j K t (m : gmap cend Y) :
  j ≠ t → kres (khand M j K) t m = mrem M (kres K t m).
Proof.
  intros Hjt. apply map_eq_some. intros o v. rewrite lookup_mrem_Some, !lookup_kres, lookup_khand.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide; naive_solver.
Qed.

Lemma kres_khand_to {Y : Type} M i j K (m : gmap cend Y) :
  (∀ o h, K !! o = Some h → h.(h_th) ≠ j) → M ⊆ dom (kth K i) →
  kres (khand M j K) j m = mres M (kres K i m).
Proof.
  intros Hj HM. apply map_eq_some. intros o v. rewrite lookup_mres_Some, !lookup_kres, lookup_khand.
  destruct (K !! o) as [h|] eqn:E; simpl; [|naive_solver]. case_decide as Ho.
  - pose proof (HM o Ho) as Hi. apply elem_of_dom_kth in Hi as (h0 & Hh0 & Hi). rewrite E in Hh0.
    injection Hh0 as <-. naive_solver.
  - pose proof (Hj o h E). naive_solver.
Qed.

Lemma ctrs_khand_from M j K t : j ≠ t → ctrs (khand M j K) t = mrem M (ctrs K t).
Proof.
  intros Hjt. apply map_eq_some. intros o f. rewrite lookup_mrem_Some, !lookup_ctrs, lookup_khand.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide; naive_solver.
Qed.

Lemma ctrs_khand_to M i j K :
  (∀ o h, K !! o = Some h → h.(h_th) ≠ j) → M ⊆ dom (kth K i) →
  ctrs (khand M j K) j = fhand M (ctrs K i).
Proof.
  intros Hj HM. apply map_eq_some. intros o f. unfold fhand.
  rewrite lookup_fmap, lookup_ctrs, lookup_khand. destruct (mres M (ctrs K i) !! o) eqn:E'.
  - apply lookup_mres_Some in E' as [E' Ho]. apply lookup_ctrs in E' as (h & Hh & Hi & <-).
    rewrite Hh. simpl. rewrite decide_True by done. split; [intros (h' & ? & _ & <-); by simplify_eq|].
    intros [= <-]. by eexists.
  - simpl. destruct (K !! o) as [h|] eqn:E; simpl; [|split; [intros (? & ? & _); done|done]].
    case_decide as Ho.
    + exfalso. pose proof (HM o Ho) as Hi. apply elem_of_dom_kth in Hi as (h' & Hh' & Hi).
      rewrite E in Hh'. simplify_eq. assert (mres M (ctrs K h'.(h_th)) !! o = Some (hctr h')) as X.
      { apply lookup_mres_Some. split; [|done]. apply lookup_ctrs. by eexists. }
      congruence.
    + split; [|done]. intros (h' & ? & Ht & _). simplify_eq. by destruct (Hj o h' E).
Qed.

Lemma kres_kspawn_from {Y : Type} M j K t (m : gmap cend Y) :
  j ≠ t → kres (kspawn M j K) t m = mrem M (kres K t m).
Proof.
  intros Hjt. apply map_eq_some. intros o v. rewrite lookup_mrem_Some, !lookup_kres, lookup_kspawn.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide; naive_solver.
Qed.

Lemma kres_kspawn_to {Y : Type} M i j K (m : gmap cend Y) :
  (∀ o h, K !! o = Some h → h.(h_th) ≠ j) → M ⊆ dom (kth K i) →
  kres (kspawn M j K) j m = mres M (kres K i m).
Proof.
  intros Hj HM. apply map_eq_some. intros o v. rewrite lookup_mres_Some, !lookup_kres, lookup_kspawn.
  destruct (K !! o) as [h|] eqn:E; simpl; [|naive_solver]. case_decide as Ho.
  - pose proof (HM o Ho) as Hi. apply elem_of_dom_kth in Hi as (h0 & Hh0 & Hi). rewrite E in Hh0.
    injection Hh0 as <-. naive_solver.
  - pose proof (Hj o h E). naive_solver.
Qed.

Lemma ctrs_kspawn_from M j K t : j ≠ t → ctrs (kspawn M j K) t = mrem M (ctrs K t).
Proof.
  intros Hjt. apply map_eq_some. intros o f. rewrite lookup_mrem_Some, !lookup_ctrs, lookup_kspawn.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide; naive_solver.
Qed.

Lemma ctrs_kspawn_to M i j K :
  (∀ o h, K !! o = Some h → h.(h_th) ≠ j) → M ⊆ dom (kth K i) →
  ctrs (kspawn M j K) j = mres M (ctrs K i).
Proof.
  intros Hj HM. apply map_eq_some. intros o f. rewrite lookup_mres_Some, !lookup_ctrs, lookup_kspawn.
  destruct (K !! o) as [h|] eqn:E; simpl; [|naive_solver]. case_decide as Ho.
  - pose proof (HM o Ho) as Hi. apply elem_of_dom_kth in Hi as (h0 & Hh0 & Hi). rewrite E in Hh0.
    injection Hh0 as <-. split.
    + intros (h' & [= <-] & _ & <-). split; [|done]. by exists h.
    + intros [(h' & [= <-] & _ & <-) _]. by eexists.
  - pose proof (Hj o h E). naive_solver.
Qed.

(** The counters of thread i tick, at a force. *)
Lemma kres_ktick_same {Y : Type} i K t (m : gmap cend Y) : kres (ktick i i ∅ K) t m = kres K t m.
Proof.
  apply map_eq_some. intros o v. rewrite !lookup_kres. unfold ktick. rewrite lookup_kmod.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide; unfold htick; naive_solver.
Qed.

Lemma ctrs_ktick_other i K t : t ≠ i → ctrs (ktick i i ∅ K) t = ctrs K t.
Proof.
  intros Ht. apply map_eq_some. intros o f. rewrite !lookup_ctrs. unfold ktick. rewrite lookup_kmod.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide as Hc; [|naive_solver].
  destruct Hc as [[Hi|Hi] _]; split.
  - intros (h' & [= <-] & Hth & _). exfalso. simpl in Hth. congruence.
  - intros (h' & [= <-] & Hth & _). exfalso. congruence.
  - intros (h' & [= <-] & Hth & _). exfalso. simpl in Hth. congruence.
  - intros (h' & [= <-] & Hth & _). exfalso. congruence.
Qed.

Lemma ctrs_ktick_self i K : ctrs (ktick i i ∅ K) i = ctick <$> ctrs K i.
Proof.
  apply map_eq_some. intros o f. rewrite lookup_ctrs, lookup_fmap_Some. setoid_rewrite lookup_ctrs.
  unfold ktick. rewrite lookup_kmod.
  destruct (K !! o) as [h|]; simpl; [|naive_solver]. case_decide as Hc.
  - split.
    + intros (h' & [= <-] & Hth & <-). exists (hctr h). split; [done|]. exists h. by split_and!.
    + intros (f0 & <- & h' & [= <-] & Hth & <-). exists (htick h). by split_and!.
  - split.
    + intros (h' & [= <-] & Hth & <-). exfalso. apply Hc. split; [by left|set_solver].
    + intros (f0 & <- & h' & [= <-] & Hth & <-). exfalso. apply Hc. split; [by left|set_solver].
Qed.


(** ** The parts of a split environment *)

Lemma msplit_parts (Ψ ΨM Ψr : menv) :
  ΨM ##ₘ Ψr → Ψ = ΨM ∪ Ψr →
  (mproj ΨM = mres (dom ΨM) (mproj Ψ) ∧ mctr ΨM = mres (dom ΨM) (mctr Ψ)) ∧
  (mproj Ψr = mrem (dom ΨM) (mproj Ψ) ∧ mctr Ψr = mrem (dom ΨM) (mctr Ψ)).
Proof.
  intros Hd ->.
  assert (mproj ΨM ##ₘ mproj Ψr) as Hd1 by (by apply mdisj).
  assert (mctr ΨM ##ₘ mctr Ψr) as Hd2 by (apply map_disjoint_dom; rewrite !dom_mctr; by apply map_disjoint_dom).
  destruct (split_mres _ _ _ (dom ΨM) Hd1 (mproj_union _ _) ltac:(by rewrite dom_mproj)) as [A1 A2].
  destruct (split_mres _ _ _ (dom ΨM) Hd2 (mctr_union _ _) ltac:(by rewrite dom_mctr)) as [B1 B2].
  done.
Qed.

(** ** One step, case by case *)

Section step.
  Context (n lv : Ix) (Hlv : olt lv n) (W : world) (T : ty) (C : gset chan) (Mq : gmap nat expr) (K : own)
    (Ws : world) (A : senv) (U : nat → ty).
  Context (Hs : soup_inv n W ∅ T (LFState (C, Mq) K Ws) A U).

  Local Abbreviation E := (Em live (Some (Some tt))).

  Lemma s_E t e : Mq !! t = Some e → E n W (kenv A K t) (U t) ∅ None e.
  Proof. apply (s_rel Hs). Qed.

  Lemma s_dA : dom A = dom K.
  Proof. exact (s_domA _ _ _ _ _ _ Hs). Qed.

  (** A thread outside the step. *)
  Lemma s_other t e : Mq !! t = Some e → E lv W (kenv A K t) (U t) ∅ None e.
  Proof. intros He. eapply Em_down; [|exact (s_E t e He)]. by apply olt_ole. Qed.

  Lemma s_obl t e α e' : Mq !! t = Some e → tstep e α e' →
    MEobl_r live (Some (Some tt)) n (Vm live (Some (Some tt))) E (Vm live (Some (Some tt)) n) (E n)
      W (kenv A K t) (U t) ∅ None α e'.
  Proof. intros He Hst. exact (Em_step _ _ n W W _ _ _ _ _ _ _ (s_E t e He) (wext_refl W) Hst). Qed.

  Lemma s_proj t : mproj (kenv A K t) = kres K t A.
  Proof. apply mproj_kenv, s_dA. Qed.
  Lemma s_ctr t : mctr (kenv A K t) = ctrs K t.
  Proof. apply mctr_kenv, s_dA. Qed.

  (** The state is kept and the threads are replaced. *)
  Lemma soup_keep C' Mq' U' :
    C' = C →
    (∀ t, is_Some (Mq !! t) → is_Some (Mq' !! t)) →
    (∀ t e', Mq' !! t = Some e' →
       E lv W (kenv A K t) (U' t) ∅ None e' ∧ (U' t = T ∨ U' t = TUnit)) →
    soup_inv lv W ∅ T (LFState (C', Mq') K Ws) A U'.
  Proof.
    intros -> Hdom Ht. unfold soup_inv. constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e He. apply (Ht t e He).
    - intros t e He. apply (Ht t e He).
    - apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. apply Hdom. exact (sp_owner _ _ _ _ _ _ _ _ Hs o h Ho).
    - apply (sp_closed _ _ _ _ _ _ _ _ Hs).
    - apply (sp_pair _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sdual _ _ _ _ _ _ _ _ Hs).
    - apply (sp_pdual _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sig _ _ _ _ _ _ _ _ Hs).
    - apply (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply (sp_cap _ _ _ _ _ _ _ _ Hs).
    - apply (sp_tsum _ _ _ _ _ _ _ _ Hs).
    - apply (sp_sigcap _ _ _ _ _ _ _ _ Hs).
  Qed.

  (** P-Act-Beta. *)
  Lemma step_beta i e e' :
    Mq !! i = Some e → tstep e LBeta e' →
    soup_inv lv W ∅ T (LFState (C, <[i := e']> Mq) K Ws) A U.
  Proof.
    intros He Hst. pose proof (s_obl i e _ e' He Hst) as HE. cbn [MEobl_r] in HE. unfold mo_beta in HE.
    apply soup_keep; [done|intros t Ht; rewrite lookup_insert_is_Some'; by right|].
    intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
    - split; [eapply mat_cost_E_live; [|exact HE|exact Hlv]; cbn; lia|exact (s_ty Hs i e He)].
    - split; [exact (s_other t e0 He0)|exact (s_ty Hs t e0 He0)].
  Qed.

  (** A new state from its clauses. *)
  Lemma soup_build Wx Wy C' Mq' K' A' U' :
    (∀ t e', Mq' !! t = Some e' →
       Em live (Some (Some tt)) lv Wx (kenv A' K' t) (U' t) ∅ None e' ∧ (U' t = T ∨ U' t = TUnit)) →
    snd <$> A' = h_pt <$> K' →
    (∀ o h, K' !! o = Some h → is_Some (Mq' !! h.(h_th))) →
    (∀ o, o ∈ dom K' → ech o ∈ C' ∨ krel (dom K') A' o) →
    (∀ o, o ∈ dom K' → ech o ∈ C' → edual o ∈ dom K') →
    (∀ o S x S' x', A' !! o = Some (S, x) → A' !! edual o = Some (S', x') → x' = pt_dual x ∧ sdual S S') →
    (∀ o P x P' x', A' !! o = Some (P, x) → A' !! edual o = Some (P', x') → ssub (dual P) P') →
    kfin K' → kcap_ok K' → ktsum_ok K' →
    soup_inv lv Wx ∅ T (LFState (C', Mq') K' Wy) A' U'.
  Proof.
    intros Ht Hp Ho Hc Hpr Hsd Hpd Hfin Hcap Hts. unfold soup_inv. constructor; simpl.
    - apply (sp_tfree _ _ _ _ _ _ _ _ Hs).
    - intros t e He. apply (Ht t e He).
    - intros t e He. apply (Ht t e He).
    - done.
    - done.
    - intros o Ho'. destruct (Hc o Ho') as [H|H]; [by left|by right; right].
    - intros o Ho' Hc'. by apply Hpr.
    - intros o S x S' x' H1 H2 _. by apply (Hsd o S x S' x').
    - intros o P x P' x' H1 H2 _. by apply (Hpd o P x P' x').
    - intros o y Hy. by rewrite lookup_empty in Hy.
    - exact Hfin.
    - exact Hcap.
    - intros o h h' H1 H2 _. exact (Hts o h h' H1 H2).
    - intros o h HoΣ. by rewrite dom_empty_L in HoΣ.
  Qed.

  Lemma s_kcap_ok : kcap_ok K.
  Proof. exact (s_cap _ _ _ _ _ _ Hs). Qed.
  Lemma s_ktsum_ok : ktsum_ok K.
  Proof. exact (s_tsum _ _ _ _ _ _ Hs). Qed.

  (** The environment of a thread outside the changed entries. *)
  Lemma kenv_same A' K' t : kres K' t A' = kres K t A → ctrs K' t = ctrs K t → kenv A' K' t = kenv A K t.
  Proof. intros H1 H2. unfold kenv. by rewrite H1, H2. Qed.

  (** P-Act-Force: a force ticks the counters of its thread (F-Force). *)
  Lemma step_force i e e' :
    Mq !! i = Some e → tstep e LForce e' →
    soup_inv lv W ∅ T (LFState (C, <[i := e']> Mq) (ktick i i ∅ K) Ws) A U.
  Proof.
    intros He Hst. pose proof (s_obl i e _ e' He Hst) as HE. cbn [MEobl_r] in HE.
    unfold mo_force in HE. destruct HE as (_ & HE).
    assert (HdK : dom A = dom (ktick i i ∅ K)) by (unfold ktick; rewrite dom_kmod; exact s_dA).
    apply (soup_build W Ws C (<[i := e']> Mq) (ktick i i ∅ K) A U).
    - intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
      + split; [|exact (s_ty Hs i e He)].
        rewrite (kenv_of A _ i (mtick (kenv A K i))).
        * eapply mat_cost_E_live; [|exact HE|exact Hlv]. cbn; lia.
        * exact HdK.
        * by rewrite mproj_mtick, s_proj, kres_ktick_same.
        * by rewrite mctr_mtick, s_ctr, ctrs_ktick_self.
      + rewrite kenv_same; [|apply kres_ktick_same|by apply ctrs_ktick_other].
        split; [exact (s_other t e0 He0)|exact (s_ty Hs t e0 He0)].
    - apply map_eq. intros o. rewrite !lookup_fmap. unfold ktick. rewrite lookup_kmod.
      pose proof (s_pts _ _ _ _ _ _ Hs o) as Hp. cbn [s_K] in Hp.
      rewrite Hp. destruct (K !! o); simpl; [|done]. by case_decide.
    - intros o h Ho. unfold ktick in Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
      rewrite lookup_insert_is_Some'. case_decide; simpl;
        (destruct (decide (i = h0.(h_th))) as [Hi|Hi]; [by left|right; exact (s_owner _ _ _ _ _ _ Hs o h0 Ho)]).
    - intros o Ho. unfold ktick in *. rewrite dom_kmod in Ho |- *. exact (s_closed _ _ _ _ _ _ Hs o Ho).
    - intros o Ho Hc. unfold ktick in *. rewrite dom_kmod in Ho |- *. exact (s_pair _ _ _ _ _ _ Hs o Ho Hc).
    - exact (s_sdual _ _ _ _ _ _ Hs).
    - exact (s_pdual _ _ _ _ _ _ Hs).
    - apply kfin_ktick. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_ktick, s_kcap_ok.
    - apply ktsum_ok_ktick, s_ktsum_ok.
  Qed.


  Lemma kres_sub_dom {Y : Type} t (m : gmap cend Y) : dom (kres K t m) ⊆ dom K.
  Proof.
    intros o Ho. rewrite dom_kres in Ho. apply elem_of_intersection in Ho as [_ Ho].
    apply elem_of_dom_kth in Ho as (h & Hh & _). by apply elem_of_dom_2 in Hh.
  Qed.

  Lemma ctrs_sub_dom t : dom (ctrs K t) ⊆ dom K.
  Proof.
    intros o Ho. rewrite dom_ctrs in Ho. apply elem_of_dom_kth in Ho as (h & Hh & _).
    by apply elem_of_dom_2 in Hh.
  Qed.

  (** A new channel at x, given the obligation of the actor. *)
  Lemma step_create Wx i e' c x S m1 m2 : W ⊑ Wx →
    Mq !! i = Some (default EUnit (Mq !! i)) → c ∉ C → EPos c ∉ dom K → ENeg c ∉ dom K → tnew (Some tt) m1 m2 →
    Em live (Some (Some tt)) lv Wx (mnew c S x m1 m2 (kenv A K i)) (U i) ∅ None e' →
    soup_inv lv Wx ∅ T (LFState (C ∪ {[c]}, <[i := e']> Mq) (knew m1 m2 i c x K) Wx)
      (new_env c S x A) U.
  Proof.
    intros HWx Hi Hc Hp Hn Hm HE.
    destruct Hm as (Hpm & Hf1 & Hf2).
    pose proof (Hf1 ltac:(discriminate)) as Hs1. pose proof (Hf2 ltac:(discriminate)) as Hs2.
    assert (∀ {Y} (m : gmap cend Y) t, t ≠ i → delete (EPos c) (delete (ENeg c) (kres K t m)) = kres K t m)
      as Hdel.
    { intros Y m t _. rewrite (kres_notin _ _ _ (ENeg c)) by done. by rewrite kres_notin. }
    assert (HdK : dom (new_env c S x A) = dom (knew m1 m2 i c x K)).
    { unfold new_env, knew. rewrite !dom_insert_L, s_dA. done. }
    apply soup_build.
    - intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
      + split; [|exact (s_ty Hs i _ Hi)].
        rewrite (kenv_of _ _ i (mnew c S x m1 m2 (kenv A K i))); [exact HE|exact HdK| |].
        * rewrite mproj_mnew, s_proj. unfold knew, new_env. rewrite !kres_insert. simpl.
          by rewrite !decide_True.
        * rewrite mctr_mnew, s_ctr. unfold knew, cnew. rewrite !ctrs_insert. simpl.
          by rewrite !decide_True.
      + rewrite kenv_same.
        * split; [eapply Em_mono; [done|exact (s_other t e0 He0)]|exact (s_ty Hs t e0 He0)].
        * unfold knew, new_env. rewrite !kres_insert. simpl. rewrite !decide_False by done. by apply Hdel.
        * unfold knew. rewrite !ctrs_insert. simpl. rewrite !decide_False by done.
          by rewrite (ctrs_notin _ _ (ENeg c)), ctrs_notin.
    - unfold knew, new_env. rewrite !fmap_insert. simpl. f_equal. f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. unfold knew in Ho. apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]].
      { simpl. rewrite lookup_insert_eq. by eexists. }
      apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]].
      { simpl. rewrite lookup_insert_eq. by eexists. }
      rewrite lookup_insert_is_Some'. right. exact (s_owner _ _ _ _ _ _ Hs o h Ho).
    - intros o. unfold knew. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton.
      intros [->|[->|Ho]]; [set_solver|set_solver|].
      destruct (s_closed _ _ _ _ _ _ Hs o Ho) as [H|H]; [left; set_solver|right].
      apply (krel_frame (dom K) _ A); [exact H| |].
      + rewrite !elem_of_union, !elem_of_singleton.
        intros [Hx|[Hx|Hx]]; [exfalso|exfalso|done].
        * apply Hn. rewrite <-(edual_edual o), Hx in Ho. exact Ho.
        * apply Hp. rewrite <-(edual_edual o), Hx in Ho. exact Ho.
      + unfold new_env. rewrite !lookup_insert_ne; [done|intros <-; by apply Hn|intros <-; by apply Hp].
    - intros o. unfold knew. rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton.
      intros [->|[->|Ho]] Hc'; [simpl; tauto|simpl; tauto|]. right; right.
      apply (s_pair _ _ _ _ _ _ Hs o Ho). destruct Hc' as [?|Hc']; [done|].
      exfalso. destruct o; simpl in Hc'; subst; done.
    - intros o S0 x0 S0' x0' H1 H2. unfold new_env in H1, H2.
      refine (pair_frame (λ _ (v v' : sty * point), v'.2 = pt_dual v.2 ∧ sdual v.1 v'.1) _ _
        ({[EPos c]} ∪ {[ENeg c]}) (cends_dual c) _ _ _ o (S0, x0) (S0', x0') H1 H2).
      + intros o0 Ho. rewrite !lookup_insert_ne by set_solver. done.
      + intros o0 [S1 x1] [S2 x2] H3 H4. exact (s_sdual _ _ _ _ _ _ Hs o0 S1 x1 S2 x2 H3 H4).
      + intros o0 [S1 x1] [S2 x2] Ho H3 H4. simpl.
        apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; simpl in H4.
        * rewrite lookup_insert_eq in H3. rewrite lookup_insert_ne, lookup_insert_eq in H4 by discriminate.
          simplify_eq. split; [done|apply seqv_refl].
        * rewrite lookup_insert_eq in H4. rewrite lookup_insert_ne, lookup_insert_eq in H3 by discriminate.
          simplify_eq. split; [by rewrite pt_dual_dual|]. unfold sdual. rewrite dual_involutive. apply seqv_refl.
    - intros o P y P' y' H1 H2. unfold new_env in H1, H2.
      refine (pair_frame (λ _ (v v' : sty * point), ssub (dual v.1) v'.1) _ _ ({[EPos c]} ∪ {[ENeg c]}) (cends_dual c)
        _ _ _ o (P, y) (P', y') H1 H2).
      + intros o0 Ho. rewrite !lookup_insert_ne by set_solver. done.
      + intros o0 [P1 y1] [P2 y2] H3 H4. exact (s_pdual _ _ _ _ _ _ Hs o0 P1 y1 P2 y2 H3 H4).
      + intros o0 [P1 y1] [P2 y2] Ho H3 H4. simpl.
        apply elem_of_union in Ho as [Ho|Ho]; apply elem_of_singleton in Ho as ->; simpl in H4.
        * rewrite lookup_insert_eq in H3. rewrite lookup_insert_ne, lookup_insert_eq in H4 by discriminate.
          simplify_eq. apply ssub_refl.
        * rewrite lookup_insert_eq in H4. rewrite lookup_insert_ne, lookup_insert_eq in H3 by discriminate.
          simplify_eq. rewrite dual_involutive. apply ssub_refl.
    - unfold knew. apply kfin_insert; [exact Hs1|].
      apply kfin_insert; [exact Hs2|]. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - intros o h Ho. unfold knew in Ho. apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]]; [split; [apply fle_refl|exact Hs1]|].
      apply lookup_insert_Some in Ho as [[<- <-]|[_ Ho]]; [split; [apply fle_refl|exact Hs2]|exact (s_kcap_ok o h Ho)].
    - intros o h h' H1 H2. unfold knew in H1, H2.
      apply lookup_insert_Some in H1 as [[<- <-]|[Hn1 H1]].
      { simpl in H2. rewrite lookup_insert_ne, lookup_insert_eq in H2 by discriminate. injection H2 as <-.
        exact Hpm. }
      apply lookup_insert_Some in H1 as [[<- <-]|[Hn1' H1]].
      { simpl in H2. rewrite lookup_insert_eq in H2. injection H2 as <-. simpl.
        by apply tpair_comm. }
      assert (edual o ≠ EPos c ∧ edual o ≠ ENeg c) as [Hx1 Hx2].
      { apply elem_of_dom_2 in H1. split; intros Hx; [apply Hn|apply Hp];
          rewrite <-(edual_edual o), Hx in H1; exact H1. }
      rewrite !lookup_insert_ne in H2 by congruence.
      exact (s_ktsum_ok o h h' H1 H2).
  Qed.

  Lemma s_cfresh i c : EPos c ∉ dom K → ENeg c ∉ dom K → cfresh c (mproj (kenv A K i)).
  Proof.
    intros Hp Hn. rewrite s_proj.
    pose proof (kres_sub_dom i A) as Hd. split; intros Hin; [apply Hp|apply Hn]; by apply Hd.
  Qed.

  (** P-Act-New, at a state that holds no end of c (the released ends of
      c renamed first, [soup_kmove]). The creation picks the point, the
      world and the tickets. *)
  Lemma step_new i e c e' :
    Mq !! i = Some e → tstep e (LNew c) e' → c ∉ C → EPos c ∉ dom K → ENeg c ∉ dom K →
    ∃ tn A', tnew (Some tt) (tc_m1 tn) (tc_m2 tn) ∧ W ⊑ tc_W tn ∧ soup_inv lv (tc_W tn) ∅ T
      (LFState (C ∪ {[c]}, <[i := e']> Mq) (knew (tc_m1 tn) (tc_m2 tn) i c (tc_pt tn) K) (tc_W tn)) A' U.
  Proof.
    intros He Hst Hc Hp Hn. pose proof (s_obl i e _ e' He Hst) as HE. cbn [MEobl_r] in HE.
    unfold mo_new in HE.
    destruct (HE (s_cfresh i c Hp Hn)) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
    exists (TChoice m1 m2 π Wn ∅ c). eexists _. split; [done|]. split; [done|].
    cbn [tc_m1 tc_m2 tc_pt tc_W].
    apply (step_create Wn i e' c _ S m1 m2); [done|by rewrite He|done|done|done|done|].
    eapply mat_cost_E_live; [|exact HS|exact Hlv]. cbn; lia.
  Qed.

  Lemma s_threads o h : K !! o = Some h → is_Some (Mq !! h.(h_th)).
  Proof. apply (s_owner _ _ _ _ _ _ Hs). Qed.

  (** P-Act-Spawn. *)
  Lemma step_spawn tc i j e v e' :
    Mq !! i = Some e → tstep e (LSpawn v) e' → Mq !! j = None →
    ∃ Mv, soup_inv lv W ∅ T
      (lf_next (tc_mv tc Mv) (LFState (C, Mq) K Ws) (EvSolo i (LSpawn v) (PickChild j)) (C, <[j := App v EUnit]> (<[i := e']> Mq)))
      A (λ t, if decide (t = j) then TUnit else U t).
  Proof.
    intros He Hst Hj. assert (i ≠ j) as Hij by (intros ->; congruence).
    pose proof (s_obl i e _ e' He Hst) as HE. cbn [MEobl_r] in HE. unfold mo_spawn in HE.
    destruct HE as (ΨM & Ψr & Hd & HΨ & Hth & Hpar).
    assert (∃ Mv, dom ΨM = Mv) as [Mv HM] by eauto.
    destruct (msplit_parts _ _ _ Hd HΨ) as [[HM1 HM2] [Hr1 Hr2]].
    rewrite HM, s_proj, s_ctr in *.
    assert (Hnj : ∀ o h, K !! o = Some h → h.(h_th) ≠ j).
    { intros o h Ho Heq. destruct (s_threads o h Ho) as [? Hx]. congruence. }
    assert (HMi : Mv ⊆ dom (kth K i)).
    { rewrite <-HM, <-dom_mproj, HM1, dom_mres, dom_kres. set_solver. }
    (* the child *)
    destruct Hth as (e0 & -> & _ & _ & Hb).
    destruct (Hb W lv ΨM ∅ EUnit ∅ (wext_refl W) ltac:(cbn; by apply olt_ole) (map_disjoint_empty_r _) eq_refl
                eq_refl (ccall_refl _ _)) as [Hb1 _].
    pose proof (Hb1 Hlv (proj2 (Vm_unit_iff _ _ _ _ _ _) (conj eq_refl eq_refl))) as Hbody.
    rewrite map_union_empty in Hbody.
    assert (Em live (Some (Some tt)) lv W ΨM TUnit ∅ None (App (Lam e0) EUnit)) as Hchild.
    { apply (Em_beta live _ lv W _ TUnit ∅ None _ (subst1 EUnit e0)).
      - intros α e'' Hs'. assert (head_step (App (Lam e0) EUnit) α e'') as Hh by head_only.
        inversion Hh; by subst.
      - by apply tstep_head, t_act_app.
      - cbn. intros jb Hjb. eapply Em_down; [exact Hjb|exact Hbody]. }
    assert (HdK : dom A = dom (kspawn (Mv) j K)) by (unfold kspawn; rewrite dom_kmod; exact s_dA).
    exists Mv. unfold lf_next. cbn [own_next s_K s_q tc_M tc_mv].
    rewrite (kmine_all K i Mv) by (intros m Hm; by apply elem_of_dom_kth, HMi).
    apply soup_build.
    - intros t e1 He1. apply lookup_insert_Some in He1 as [[<- <-]|[Htj He1]].
      + rewrite decide_True by done. split; [|by right].
        rewrite (kenv_of _ _ j ΨM); [exact Hchild|exact HdK| |].
        * rewrite HM1. by rewrite (kres_kspawn_to _ i).
        * rewrite HM2. by rewrite (ctrs_kspawn_to _ i).
      + rewrite decide_False by done.
        apply lookup_insert_Some in He1 as [[<- <-]|[Hti He1]].
        * split; [|exact (s_ty Hs i e He)].
          rewrite (kenv_of _ _ i Ψr); [|exact HdK| |].
          -- eapply mat_cost_E_live; [|exact Hpar|exact Hlv]. cbn; lia.
          -- rewrite Hr1. by rewrite kres_kspawn_from.
          -- rewrite Hr2. by rewrite ctrs_kspawn_from.
        * assert (∀ {Y} (m : gmap cend Y), mrem (Mv) (kres K t m) = kres K t m) as Hm.
          { intros Y m. apply map_eq_some. intros o w. rewrite lookup_mrem_Some. split; [tauto|].
            intros Hw. split; [done|]. intros Ho. pose proof (HMi o Ho) as Hi.
            apply elem_of_dom_kth in Hi as (h & Hh & Hhi). apply lookup_kres in Hw as [_ (h' & Hh' & Ht)].
            simplify_eq. }
          assert (mrem (Mv) (ctrs K t) = ctrs K t) as Hc.
          { apply map_eq_some. intros o f. rewrite lookup_mrem_Some. split; [tauto|].
            intros Hf. split; [done|]. intros Ho. pose proof (HMi o Ho) as Hi.
            apply elem_of_dom_kth in Hi as (h & Hh & Hhi). apply lookup_ctrs in Hf as (h' & Hh' & Ht & _).
            simplify_eq. }
          rewrite kenv_same.
          -- split; [exact (s_other t e1 He1)|exact (s_ty Hs t e1 He1)].
          -- rewrite kres_kspawn_from by done. apply Hm.
          -- rewrite ctrs_kspawn_from by done. apply Hc.
    - apply map_eq. intros o. rewrite !lookup_fmap, lookup_kspawn. pose proof (s_pts _ _ _ _ _ _ Hs o) as Hp.
      cbn [s_K] in Hp. rewrite Hp. destruct (K !! o); simpl; [|done]. by case_decide.
    - intros o h Ho. rewrite lookup_kspawn in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
      case_decide; simpl; rewrite !lookup_insert_is_Some'; [by left|].
      destruct (decide (h0.(h_th) = i)); [by right; left|]. right; right. exact (s_threads o h0 Ho).
    - intros o Ho. unfold kspawn in *. rewrite dom_kmod in Ho |- *. exact (s_closed _ _ _ _ _ _ Hs o Ho).
    - intros o Ho Hc. unfold kspawn in *. rewrite dom_kmod in Ho |- *. exact (s_pair _ _ _ _ _ _ Hs o Ho Hc).
    - exact (s_sdual _ _ _ _ _ _ Hs).
    - exact (s_pdual _ _ _ _ _ _ Hs).
    - apply kfin_kspawn. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_kspawn, s_kcap_ok.
    - apply ktsum_ok_kspawn, s_ktsum_ok.
  Qed.

  (** P-Act-Discard: the end o leaves its holder and the soup. If its
      channel was restricted, the dual end is released at an idle
      protocol: the protocol of o is idle and the two are dual up to ⊑
      ([idle_ssub]). A discard costs c_link = 0. *)
  Lemma step_discard i e o e' :
    Mq !! i = Some e → tstep e (LDiscard o) e' →
    soup_inv lv W ∅ T (LFState (C ∖ {[ech o]}, <[i := e']> Mq) (delete o K) Ws) (delete o A) U.
  Proof.
    intros He Hst. pose proof (s_obl i e _ e' He Hst) as HE. cbn [MEobl_r] in HE. unfold mo_discard in HE.
    destruct HE as (S0 & x & fm & Ho & Hid & HE').
    apply lookup_kenv in Ho as [Ho _]. apply lookup_kres in Ho as [HAo (h & Kh & Eh)].
    assert (HdK : dom (delete o A) = dom (delete o K)) by (by rewrite !dom_delete_L, s_dA).
    apply soup_build.
    - intros t e0 He0. apply lookup_insert_Some in He0 as [[<- <-]|[Hne He0]].
      + split; [|exact (s_ty Hs i e He)].
        rewrite (kenv_of _ _ i (delete o (kenv A K i))); [|exact HdK| |].
        * eapply mat_cost_E_live; [|exact HE'|exact Hlv]. cbn; lia.
        * by rewrite mproj_delete, s_proj, kres_delete.
        * by rewrite mctr_delete, s_ctr, ctrs_delete.
      + rewrite kenv_same; [split; [exact (s_other t e0 He0)|exact (s_ty Hs t e0 He0)]| |].
        * rewrite kres_delete. apply delete_id. apply lookup_kres_None. right.
          intros (h' & Kh' & Et). rewrite Kh in Kh'. injection Kh' as <-. congruence.
        * rewrite ctrs_delete. apply delete_id. apply lookup_ctrs_None.
          intros (h' & Kh' & Et). rewrite Kh in Kh'. injection Kh' as <-. congruence.
    - rewrite !fmap_delete. f_equal. apply (sp_pts _ _ _ _ _ _ _ _ Hs).
    - intros o' h' Ho'. apply lookup_delete_Some in Ho' as [_ Ho']. rewrite lookup_insert_is_Some'.
      destruct (decide (i = h'.(h_th))); [by left|right; exact (s_threads o' h' Ho')].
    - intros p Hp. rewrite dom_delete_L in Hp |- *. apply elem_of_difference in Hp as [Hp Hpo].
      destruct (s_closed _ _ _ _ _ _ Hs p Hp) as [Hc|Hr].
      + destruct (decide (ech p = ech o)) as [Ep|Ep]; [right|left; set_solver].
        assert (p = edual o) as ->.
        { destruct p, o; simpl in Ep; subst; [set_solver|done|done|set_solver]. }
        rewrite <-s_dA in Hp. apply elem_of_dom in Hp as [[P' x'] HA'].
        pose proof (s_pdual _ _ _ _ _ _ Hs o S0 x P' x' HAo HA') as Hpd.
        split; [rewrite edual_edual; set_solver|]. exists (P', x'). split.
        * rewrite lookup_delete_ne; [done|]. destruct o; discriminate.
        * simpl. apply (idle_ssub _ _ Hpd). by apply idle_dual_self.
      + right. apply (krel_frame (dom K) _ A); [done|set_solver|].
        rewrite lookup_delete_ne; [done|]. set_solver.
    - intros p Hp Hc. rewrite dom_delete_L in Hp |- *. apply elem_of_difference in Hp as [Hp Hpo].
      apply elem_of_difference in Hc as [Hc Hco]. apply elem_of_difference.
      split; [exact (s_pair _ _ _ _ _ _ Hs p Hp Hc)|]. intros Hx. apply elem_of_singleton in Hx.
      apply Hco. rewrite <-Hx, ech_edual. set_solver.
    - intros p S x' S' x'' H1 H2. apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
      exact (s_sdual _ _ _ _ _ _ Hs p S x' S' x'' H1 H2).
    - intros p P y P' y' H1 H2. apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
      exact (s_pdual _ _ _ _ _ _ Hs p P y P' y' H1 H2).
    - apply kfin_delete. exact (sp_fin _ _ _ _ _ _ _ _ Hs).
    - apply kcap_ok_delete, s_kcap_ok.
    - apply ktsum_ok_delete, s_ktsum_ok.
  Qed.
End step.
