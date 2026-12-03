(** * Facts about ownership maps (stage S8)

    Lookups of the parts of a soup state ([kth], [kres], [ctrs]) and of
    the operations of the index-free update. Every map equality of the
    soup step is proved pointwise from these. *)

From stdpp Require Import relations.
From GV Require Export soup.Soup.

Lemma map_eq_some {K' : Type} `{Countable K'} {Y : Type} (m1 m2 : gmap K' Y) :
  (∀ o v, m1 !! o = Some v ↔ m2 !! o = Some v) → m1 = m2.
Proof. intros Hm. apply map_eq. intros o. apply option_eq. apply Hm. Qed.

Section own.
  Implicit Types (K : own) (t : nat) (o : cend) (h : hold).

  Lemma lookup_kth K t o h : kth K t !! o = Some h ↔ K !! o = Some h ∧ h.(h_th) = t.
  Proof. unfold kth. by rewrite map_lookup_filter_Some. Qed.

  Lemma elem_of_dom_kth K t o : o ∈ dom (kth K t) ↔ ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof.
    rewrite elem_of_dom. split; [intros [h Hh]; apply lookup_kth in Hh; eauto|].
    intros (h & Hh & Ht). exists h. by apply lookup_kth.
  Qed.

  Lemma lookup_kres {Y : Type} K t (m : gmap cend Y) o v :
    kres K t m !! o = Some v ↔ m !! o = Some v ∧ ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof. unfold kres. rewrite map_lookup_filter_Some, elem_of_dom_kth. done. Qed.

  Lemma lookup_kres_None {Y : Type} K t (m : gmap cend Y) o :
    kres K t m !! o = None ↔ m !! o = None ∨ ¬ ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof.
    destruct (kres K t m !! o) eqn:E.
    - apply lookup_kres in E as [E1 E2]. split; [done|]. intros [H|H]; [congruence|done].
    - split; [|done]. intros _. destruct (m !! o) eqn:Em; [right|by left].
      intros Hh. assert (kres K t m !! o = Some y) as E' by (by apply lookup_kres). congruence.
  Qed.

  Lemma lookup_ctrs K t o f : ctrs K t !! o = Some f ↔ ∃ h, K !! o = Some h ∧ h.(h_th) = t ∧ hctr h = f.
  Proof.
    unfold ctrs. rewrite lookup_fmap_Some. split.
    - intros (h & <- & Hh). apply lookup_kth in Hh as [? ?]. eauto.
    - intros (h & Hh & Ht & <-). exists h. split; [done|]. by apply lookup_kth.
  Qed.

  Lemma lookup_ctrs_None K t o : ctrs K t !! o = None ↔ ¬ ∃ h, K !! o = Some h ∧ h.(h_th) = t.
  Proof.
    destruct (ctrs K t !! o) eqn:E.
    - apply lookup_ctrs in E as (h & ? & ? & _). split; [done|]. intros Hn. exfalso. eauto.
    - split; [|done]. intros _ (h & Hh & Ht). assert (ctrs K t !! o = Some (hctr h)) as E'.
      { apply lookup_ctrs. eauto. }
      congruence.
  Qed.

  Lemma dom_kres {Y : Type} K t (m : gmap cend Y) : dom (kres K t m) = dom m ∩ dom (kth K t).
  Proof.
    apply set_eq. intros o. rewrite elem_of_intersection, !elem_of_dom. split.
    - intros [v Hv]. apply lookup_kres in Hv as [Hv Hh]. split; [eauto|]. by apply elem_of_dom, elem_of_dom_kth.
    - intros [[v Hv] Hh]. exists v. apply lookup_kres. split; [done|]. by apply elem_of_dom_kth, elem_of_dom.
  Qed.

  Lemma dom_ctrs K t : dom (ctrs K t) = dom (kth K t).
  Proof. unfold ctrs. by rewrite dom_fmap_L. Qed.

  Lemma lookup_kmod f K o : kmod f K !! o = f o <$> K !! o.
  Proof. unfold kmod. rewrite map_lookup_imap. by destruct (K !! o). Qed.

  Lemma dom_kmod f K : dom (kmod f K) = dom K.
  Proof.
    apply set_eq. intros o. rewrite !elem_of_dom, lookup_kmod. by destruct (K !! o).
  Qed.

End own.

(** ** Renaming keys *)

Section kmapr.
  Context {Y : Type}.
  Implicit Types (g : cend → cend) (m : gmap cend Y).

  Lemma kmapr_lookup_inv g m o' v : kmapr g m !! o' = Some v → ∃ o, o' = g o ∧ m !! o = Some v.
  Proof.
    intros H. apply elem_of_list_to_map_2 in H.
    apply list_elem_of_fmap in H as ([o v'] & Heq & Hin). simpl in Heq. simplify_eq.
    apply elem_of_map_to_list in Hin. eauto.
  Qed.

  Lemma kmapr_lookup g m o v : kinj g m → m !! o = Some v → kmapr g m !! g o = Some v.
  Proof.
    intros Hk Ho. apply elem_of_list_to_map_1.
    - assert (((λ p : cend * Y, (g p.1, p.2)) <$> map_to_list m).*1 =
              g <$> (map_to_list m).*1) as ->.
      { rewrite <-!list_fmap_compose. by apply list_fmap_ext. }
      apply NoDup_fmap_2_strong; [|apply NoDup_fst_map_to_list].
      intros o1 o2 (p1 & -> & Hp1)%list_elem_of_fmap (p2 & -> & Hp2)%list_elem_of_fmap Heq.
      destruct p1 as [o1 v1], p2 as [o2 v2]. apply elem_of_map_to_list in Hp1, Hp2.
      exact (Hk o1 o2 v1 v2 Hp1 Hp2 Heq).
    - apply list_elem_of_fmap. exists (o, v). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Lemma kmapr_renk g m : kinj g m → renk g m (kmapr g m).
  Proof.
    intros Hk. split; [intros; by apply kmapr_lookup|]. intros o' v H. by apply kmapr_lookup_inv.
  Qed.

  Lemma kmapr_lookup_iff g m o' v : kinj g m →
    kmapr g m !! o' = Some v ↔ ∃ o, o' = g o ∧ m !! o = Some v.
  Proof.
    intros Hk. split; [apply kmapr_lookup_inv|]. intros (o & -> & Ho). by apply kmapr_lookup.
  Qed.

  Lemma dom_kmapr g m : kinj g m → dom (kmapr g m) = set_map g (dom m).
  Proof.
    intros Hk. apply set_eq. intros o'. rewrite elem_of_map, elem_of_dom. split.
    - intros [v Hv]. destruct (kmapr_lookup_inv _ _ _ _ Hv) as (o & -> & Ho).
      exists o. split; [done|]. by apply elem_of_dom_2 in Ho.
    - intros (o & -> & [v Hv]%elem_of_dom). exists v. by apply kmapr_lookup.
  Qed.
End kmapr.

Lemma kren_kmapr (h : cend → cend) (Θ : senv) : kren h Θ = kmapr h Θ.
Proof. done. Qed.

Lemma kinj_fmap {Y Z : Type} (g : cend → cend) (f : Y → Z) (m : gmap cend Y) :
  kinj g m → kinj g (f <$> m).
Proof.
  intros H o1 o2 v1 v2 H1 H2. apply lookup_fmap_Some in H1 as (w1 & _ & H1).
  apply lookup_fmap_Some in H2 as (w2 & _ & H2). exact (H o1 o2 w1 w2 H1 H2).
Qed.

Lemma kinj_dom_sub {Y Z : Type} (g : cend → cend) (m : gmap cend Y) (m' : gmap cend Z) :
  dom m' ⊆ dom m → kinj g m → kinj g m'.
Proof.
  intros Hd H o1 o2 v1 v2 H1 H2. apply elem_of_dom_2 in H1, H2.
  destruct (proj1 (elem_of_dom m o1) (Hd _ H1)) as [w1 Hw1].
  destruct (proj1 (elem_of_dom m o2) (Hd _ H2)) as [w2 Hw2].
  exact (H o1 o2 w1 w2 Hw1 Hw2).
Qed.

(** ** Finite counters *)

Lemma ftick_some f : is_Some f → is_Some (ftick f).
Proof. intros [m ->]. unfold ftick. simpl. by eexists. Qed.

Lemma kfin_insert K o h : is_Some h.(h_ctr) → kfin K → kfin (<[o := h]> K).
Proof. intros Hh HK o' h' Ho'. apply lookup_insert_Some in Ho' as [[<- <-]|[_ Ho']]; [done|by apply (HK o')]. Qed.

Lemma kfin_delete K o : kfin K → kfin (delete o K).
Proof. intros HK o' h' Ho'. apply lookup_delete_Some in Ho' as [_ Ho']. by apply (HK o'). Qed.

Lemma kfin_kmod f K : (∀ o h, is_Some h.(h_ctr) → is_Some (f o h).(h_ctr)) → kfin K → kfin (kmod f K).
Proof.
  intros Hf HK o h Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
  apply Hf. by apply (HK o).
Qed.

Lemma kfin_kmapr g K : kfin K → kfin (kmapr g K).
Proof. intros HK o' h Ho'. apply kmapr_lookup_inv in Ho' as (o & -> & Ho). by apply (HK o). Qed.

Lemma kfin_ktick i j M K : kfin K → kfin (ktick i j M K).
Proof.
  apply kfin_kmod. intros o h Hh. case_decide; [|done]. unfold htick. simpl. by apply ftick_some.
Qed.

Lemma kfin_khand M j K : kfin K → kfin (khand M j K).
Proof.
  apply kfin_kmod. intros o h Hh. case_decide; [|done]. simpl. by apply ftick_some.
Qed.

Lemma kfin_kspawn M j K : kfin K → kfin (kspawn M j K).
Proof. apply kfin_kmod. intros o h Hh. by case_decide. Qed.

Lemma kcap_lookup K o h : K !! o = Some h → kcap K o = h.(h_cap).
Proof. intros H. unfold kcap. by rewrite H. Qed.

(** Every end has finite tickets. *)
Definition kcfin (K : own) : Prop := ∀ o h, K !! o = Some h → is_Some h.(h_cap).1.

Lemma kcap_fin K o : kcfin K → is_Some (kcap K o).1.
Proof. intros HK. unfold kcap. destruct (K !! o) as [h|] eqn:E; simpl; [exact (HK o h E)|by eexists]. Qed.

Lemma kcfin_insert K o h : is_Some h.(h_cap).1 → kcfin K → kcfin (<[o := h]> K).
Proof. intros Hh HK o' h' Ho'. apply lookup_insert_Some in Ho' as [[<- <-]|[_ Ho']]; [done|by apply (HK o')]. Qed.

Lemma kcfin_kmod f K : (∀ o h, (f o h).(h_cap) = h.(h_cap)) → kcfin K → kcfin (kmod f K).
Proof.
  intros Hf HK o h Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h0 & Ho & ->).
  rewrite Hf. by apply (HK o).
Qed.

Lemma kcfin_ktick i j M K : kcfin K → kcfin (ktick i j M K).
Proof. apply kcfin_kmod. intros o h. by case_decide. Qed.

Lemma kcfin_khand M j K : kcfin K → kcfin (khand M j K).
Proof. apply kcfin_kmod. intros o h. by case_decide. Qed.

Lemma kfin_ksync i j o y y' M K : kfin K → kcfin K → kfin (ksync i j o y y' M K).
Proof.
  intros HK HC. unfold ksync, kact. apply kfin_insert.
  { apply kcap_fin, kcfin_insert; [apply kcap_fin, kcfin_khand, kcfin_ktick, HC|].
    by apply kcfin_khand, kcfin_ktick. }
  apply kfin_insert; [apply kcap_fin, kcfin_khand, kcfin_ktick, HC|].
  by apply kfin_khand, kfin_ktick.
Qed.

Lemma kcfin_ksync i j o y y' M K : kcfin K → kcfin (ksync i j o y y' M K).
Proof.
  intros HC. unfold ksync, kact. apply kcfin_insert.
  { apply kcap_fin, kcfin_insert; [apply kcap_fin, kcfin_khand, kcfin_ktick, HC|].
    by apply kcfin_khand, kcfin_ktick. }
  apply kcfin_insert; [apply kcap_fin, kcfin_khand, kcfin_ktick, HC|].
  by apply kcfin_khand, kcfin_ktick.
Qed.


(** ** The environment of a thread in the one relation *)

Section kenv.
  Implicit Types (Ψ : menv) (Θ : senv) (φ : cenv).

  Lemma menv_ext Ψ1 Ψ2 : mproj Ψ1 = mproj Ψ2 → mctr Ψ1 = mctr Ψ2 → Ψ1 = Ψ2.
  Proof.
    intros H1 H2. apply map_eq. intros o.
    pose proof (f_equal (.!! o) H1) as G1. pose proof (f_equal (.!! o) H2) as G2. simpl in G1, G2.
    rewrite !lookup_mproj in G1. rewrite !lookup_mctr in G2.
    destruct (Ψ1 !! o) as [[]|], (Ψ2 !! o) as [[]|]; simpl in *; congruence.
  Qed.

  Lemma mproj_zip Θ φ : dom Θ = dom φ → mproj (map_zip Θ φ) = Θ.
  Proof.
    intros Hd. apply map_eq. intros o. rewrite lookup_mproj, map_lookup_zip_with.
    destruct (Θ !! o) eqn:E1, (φ !! o) eqn:E2; simpl; try done.
    exfalso. apply elem_of_dom_2 in E1. rewrite Hd in E1. apply not_elem_of_dom in E2. done.
  Qed.

  Lemma mctr_zip Θ φ : dom Θ = dom φ → mctr (map_zip Θ φ) = φ.
  Proof.
    intros Hd. apply map_eq. intros o. rewrite lookup_mctr, map_lookup_zip_with.
    destruct (Θ !! o) eqn:E1, (φ !! o) eqn:E2; simpl; try done.
    exfalso. apply elem_of_dom_2 in E2. rewrite <-Hd in E2. apply not_elem_of_dom in E1. done.
  Qed.

  Lemma dom_kres_ctrs (A : senv) K t : dom A = dom K → dom (kres K t A) = dom (ctrs K t).
  Proof.
    intros Hd. rewrite dom_kres, dom_ctrs, Hd. apply set_eq. intros o.
    rewrite elem_of_intersection, elem_of_dom_kth. split; [tauto|].
    intros (h & Hh & Ht). split; [by eapply elem_of_dom_2|eauto].
  Qed.

  Lemma mproj_kenv A K t : dom A = dom K → mproj (kenv A K t) = kres K t A.
  Proof. intros Hd. apply mproj_zip. by apply dom_kres_ctrs. Qed.

  Lemma mctr_kenv A K t : dom A = dom K → mctr (kenv A K t) = ctrs K t.
  Proof. intros Hd. apply mctr_zip. by apply dom_kres_ctrs. Qed.

  Lemma dom_kenv A K t : dom A = dom K → dom (kenv A K t) = dom (kth K t).
  Proof. intros Hd. rewrite <-dom_mproj, mproj_kenv by done. rewrite dom_kres, Hd.
    apply set_eq. intros o. rewrite elem_of_intersection, elem_of_dom_kth. split; [tauto|].
    intros (h & Hh & Ht). split; [by eapply elem_of_dom_2|eauto]. Qed.

  (** An environment is the environment of thread t if its two parts are. *)
  Lemma kenv_of A K t Ψ : dom A = dom K → mproj Ψ = kres K t A → mctr Ψ = ctrs K t → kenv A K t = Ψ.
  Proof. intros Hd H1 H2. apply menv_ext; [by rewrite mproj_kenv|by rewrite mctr_kenv]. Qed.

  Lemma lookup_kenv A K t o sx f :
    kenv A K t !! o = Some (sx, f) ↔ kres K t A !! o = Some sx ∧ ctrs K t !! o = Some f.
  Proof. unfold kenv. by rewrite map_lookup_zip_Some. Qed.

  Lemma mpen_proj Ψ : mpen Ψ = fst <$> mproj Ψ.
  Proof. unfold mpen, mproj. by rewrite <-map_fmap_compose. Qed.
End kenv.
