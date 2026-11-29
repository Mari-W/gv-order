(** * The open soup invariant along an open run (P_LF v2, stage 3)

    The run half of P-Term follows a soup along an open run of one
    thread. At every position the soup is at the world of the run, over
    the interface of the run, with annotations at the bound N
    ([ktop]). The views of the interface are at least the real counters
    of the held interface ends ([kview]), and every end held outside the
    restricted channels is an interface end. One protocol environment A
    and one type assignment U serve every level, so the payload of a send
    has one environment at every level ([oinv]).

    [oinv_pm]: the invariant gives P at every level at the views. *)

From stdpp Require Import relations.
From GV Require Export soup.SoupOfferMsg soup.OSoupSync soup.OSoupLink lockfree.OpenPolicy lockfree.RunsOf.
From GV Require Import compat.PTerm relation.MPClosure relation.ExProp soup.LFOpenAdequacy.

(** The annotations at the bound. *)
Definition ktop (N : nat) : iann := λ _, (Some N, Some N).

Lemma ktop_top N o : fle (Some N) (ktop N o).2.
Proof. simpl. lia. Qed.

(** The views Ψ of the interface: exactly the held ends outside C, each at
    a view above its real counter and tickets. *)
Definition kview (C : gset chan) (K : own) (Ψ : menv) : Prop :=
  ∀ o, (o ∈ dom Ψ ↔ o ∈ dom K ∧ ech o ∉ C) ∧
    ∀ h en, K !! o = Some h → Ψ !! o = Some en → fle h.(h_ctr) en.2.1 ∧ fle h.(h_cap) en.2.2.

Definition cheldK (C : gset chan) (K : own) : Prop := ∀ c, c ∈ C → EPos c ∈ dom K.

(** One thread at the result type, every other at unit. *)
Definition uok (q : config) (T : ty) (U : nat → ty) : Prop :=
  ∃ t0, is_Some (q.2 !! t0) ∧ U t0 = T ∧ ∀ t e, q.2 !! t = Some e → t ≠ t0 → U t = TUnit.

(** The level-free part. *)
Definition ostat (Ψ : menv) (a : lfstate) : Prop :=
  kview (s_q a).1 (s_K a) Ψ ∧ mwf Ψ ∧ pfree (mproj Ψ) ∧ chans_of (mproj Ψ) ## (s_q a).1 ∧
  cheldK (s_q a).1 (s_K a).

Definition oinv (N : nat) (T : ty) (Ψ : menv) (W : world) (a : lfstate) (A : senv) (U : nat → ty) : Prop :=
  (∀ n, soup_invk N (ktop N) n W (mproj Ψ) T a A U) ∧ uok (s_q a) T U ∧ ostat Ψ a.

(** ** P from the invariant *)

Lemma kview_mle' C K A Ψ : dom A = dom K → (∀ o sx, mproj Ψ !! o = Some sx → A !! o = Some sx) → kview C K Ψ →
  mle (mfiltC C (kfull A K)) Ψ.
Proof.
  intros Hd Hsig Hv o.
  destruct (Hv o) as [Hdo Hle].
  destruct (mfiltC C (kfull A K) !! o) as [en|] eqn:E1; destruct (Ψ !! o) as [en'|] eqn:E2; try constructor.
  - apply mfiltC_lookup in E1 as [E1 Hc]. destruct en as [sx fm].
    apply kfull_lookup in E1 as [HA (h & Hh & Hf)]. simpl in HA, Hf. subst fm.
    destruct (Hle h en' Hh eq_refl) as [L1 L2].
    pose proof (Hsig o en'.1 ltac:(rewrite lookup_mproj, E2; done)) as HA'.
    rewrite HA in HA'. injection HA' as ->. split_and!; [done|exact L1|exact L2].
  - apply mfiltC_lookup in E1 as [E1 Hc]. apply kfull_lookup in E1 as [HA (h & Hh & _)].
    assert (o ∈ dom Ψ) as Hx by (apply Hdo; split; [by eapply elem_of_dom_2|done]).
    apply elem_of_dom in Hx as [? Hx]. congruence.
  - apply (elem_of_dom_2 _ _ _) in E2. apply Hdo in E2 as [Ho Hc].
    apply elem_of_dom in Ho as [h Hh].
    assert (o ∈ dom A) as HA by (rewrite Hd; by eapply elem_of_dom_2). apply elem_of_dom in HA as [v Hv'].
    assert (mfiltC C (kfull A K) !! o = Some (v, hctr h)) as Hx.
    { apply mfiltC_lookup. split; [|done]. apply kfull_lookup. split; [done|by exists h]. }
    congruence.
Qed.

Lemma kview_mle N η n W Ψ T C M K Ws A U :
  soup_invk N η n W (mproj Ψ) T (LFState (C, M) K Ws) A U → kview C K Ψ →
  mle (mfiltC C (kfull A K)) Ψ.
Proof.
  intros Hs. apply kview_mle'; [exact (os_domA _ _ _ _ _ _ _ _ _ Hs)|exact (sp_sig _ _ _ _ _ _ _ _ Hs)].
Qed.

(** The invariant is monotone in the world (Fix W): the soup reads its
    threads at the world, and the state's own world is not read. *)
Lemma oinv_wext N T Ψ W W' q K A U : wext W W' → oinv N T Ψ W (LFState q K W) A U → oinv N T Ψ W' (LFState q K W') A U.
Proof.
  intros HW (Hs & Hu & Hst). split_and!; [|exact Hu|exact Hst].
  intros n. apply (soup_invk_mono _ _ _ W); [done|]. destruct (Hs n). by constructor.
Qed.

Section oinv_p.
  Context (N : nat) (T : ty).

  Lemma oinv_pm Ψ W a A U : oinv N T Ψ W a A U → ∀ n, Pm live (Some (Some N)) n W Ψ T (erase (s_q a)).
  Proof.
    destruct a as [[C M] K Ws]. intros (Hs & (t0 & Ht0 & HU0 & HU) & Hv & Hw & Hf & HΣC & Hh) n. simpl in *.
    apply (Pm_cle live (Some (Some N)) n W (mfiltC C (kfull A K))); [exact (sp_tfree _ _ _ _ _ _ _ _ (Hs n))| |].
    - exact (kview_mle _ _ _ _ _ _ _ _ _ _ _ _ (Hs n) Hv).
    - exact (pm_soup N (ktop N) n W (mproj Ψ) T C M K Ws A U (Hs n) t0 Hf Hh Ht0 HU0 HU).
  Qed.
End oinv_p.

(** ** The level-free part along the updates *)

Lemma soup_invk_setW N η n W Σ T q K Ws Ws' A U :
  soup_invk N η n W Σ T (LFState q K Ws) A U → soup_invk N η n W Σ T (LFState q K Ws') A U.
Proof. intros []. by constructor. Qed.

Lemma soup_invk_down N η n m W Σ T a A U : ole m n → soup_invk N η n W Σ T a A U → soup_invk N η m W Σ T a A U.
Proof.
  intros Hm Hs. constructor; try apply Hs.
  intros t e He. eapply Em_down; [exact Hm|]. by apply (sp_rel _ _ _ _ _ _ _ _ Hs).
Qed.

Lemma uok_upd C C' M i e' T U : is_Some (M !! i) → uok (C, M) T U → uok (C', <[i := e']> M) T U.
Proof.
  intros Hi (t0 & Ht0 & HU0 & HU). exists t0. split_and!; [|done|].
  - simpl in *. rewrite lookup_insert_is_Some'. by right.
  - intros t e He Hne. simpl in He. apply lookup_insert_Some in He as [[<- _]|[_ He]].
    + destruct Hi as [ei Hi]. exact (HU _ ei Hi Hne).
    + exact (HU t e He Hne).
Qed.

Lemma uok_same C C' M T U : uok (C, M) T U → uok (C', M) T U.
Proof. done. Qed.

Lemma kview_le C K K' Ψ : kview C K Ψ → dom K' = dom K →
  (∀ o h', ech o ∉ C → K' !! o = Some h' → ∃ h, K !! o = Some h ∧ fle h'.(h_ctr) h.(h_ctr) ∧ fle h'.(h_cap) h.(h_cap)) →
  kview C K' Ψ.
Proof.
  intros Hv Hd Hle o. destruct (Hv o) as [Hdo Hc]. split; [by rewrite Hd|].
  intros h' en H1 H2. assert (ech o ∉ C) as Hco by (apply Hdo; by eapply elem_of_dom_2).
  destruct (Hle o h' Hco H1) as (h & Hh & L1 & L2). destruct (Hc h en Hh H2) as [L3 L4].
  split; by eapply fle_trans.
Qed.

Lemma kview_ins C K Ψ o h h' en : kview C K Ψ → K !! o = Some h → ech o ∉ C →
  fle h'.(h_ctr) en.2.1 → fle h'.(h_cap) en.2.2 → kview C (<[o := h']> K) (<[o := en]> Ψ).
Proof.
  intros Hv Ho Hc L1 L2 o'. destruct (Hv o') as [Hdo Hle]. split.
  - rewrite !dom_insert_L, !elem_of_union, !elem_of_singleton. split.
    + intros [->|Hx]; [split; [by left|done]|]. apply Hdo in Hx as [Hx Hx']. split; [by right|done].
    + intros [[->|Hx] Hx']; [by left|right; by apply Hdo].
  - intros h0 en0 H1 H2. destruct (decide (o' = o)) as [->|Hne].
    + rewrite lookup_insert_eq in H1. rewrite lookup_insert_eq in H2. injection H1 as <-. injection H2 as <-. done.
    + rewrite lookup_insert_ne in H1 by done. rewrite lookup_insert_ne in H2 by done. exact (Hle h0 en0 H1 H2).
Qed.

Lemma kview_ktick C K Ψ i j M : kview C K Ψ → kview C (ktick i j M K) Ψ.
Proof.
  intros Hv. apply (kview_le C K); [done|unfold ktick; apply dom_kmod|].
  intros o h' _ Ho. unfold ktick in Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h & Ho & ->).
  exists h. split; [done|]. case_decide; simpl; [split; [apply fle_ftick_le|apply fle_refl]|split; apply fle_refl].
Qed.

Lemma kview_khand C K Ψ M j : kview C K Ψ → kview C (khand M j K) Ψ.
Proof.
  intros Hv. apply (kview_le C K); [done|unfold khand; apply dom_kmod|].
  intros o h' _ Ho. unfold khand in Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h & Ho & ->).
  exists h. split; [done|]. case_decide; simpl; [split; [apply fle_ftick_le|apply fle_refl]|split; apply fle_refl].
Qed.

Lemma kview_kspawn C K Ψ M j : kview C K Ψ → kview C (kspawn M j K) Ψ.
Proof.
  intros Hv. apply (kview_le C K); [done|unfold kspawn; apply dom_kmod|].
  intros o h' _ Ho. unfold kspawn in Ho. rewrite lookup_kmod in Ho. apply fmap_Some in Ho as (h & Ho & ->).
  exists h. split; [done|]. case_decide; simpl; split; apply fle_refl.
Qed.

(** An action on a restricted end refills it, outside the views. *)
Lemma kview_kact_res C K Ψ o i y : kview C K Ψ → o ∈ dom K → ech o ∈ C → kview C (kact o i y K) Ψ.
Proof.
  intros Hv Ho Hc. apply (kview_le C K); [done|unfold kact; rewrite dom_insert_L; set_solver|].
  intros o' h' Hc' Ho'. unfold kact in Ho'. destruct (decide (o' = o)) as [->|Hne]; [done|].
  rewrite lookup_insert_ne in Ho' by done. exists h'. split; [done|split; apply fle_refl].
Qed.

Lemma kview_mrem C K Ψ R : kview C K Ψ → kview C (mrem R K) (mrem R Ψ).
Proof.
  intros Hv o. destruct (Hv o) as [Hdo Hle]. split.
  - rewrite !dom_mrem, !elem_of_difference, Hdo. tauto.
  - intros h en H1 H2. apply lookup_mrem_Some in H1 as [H1 _], H2 as [H2 _]. exact (Hle h en H1 H2).
Qed.

Lemma ostat_dom (Ψ Ψ' : menv) (C : gset chan) : dom Ψ' = dom Ψ → pfree (mproj Ψ) → chans_of (mproj Ψ) ## C →
  pfree (mproj Ψ') ∧ chans_of (mproj Ψ') ## C.
Proof.
  intros Hd Hf Hc. unfold pfree, chans_of in *. rewrite !dom_mproj, Hd in *. done.
Qed.

Lemma mwf_insert' (Ψ : menv) o en : mwf Ψ → fle en.2.1 en.2.2 → mwf (<[o := en]> Ψ).
Proof.
  intros Hw He o' en' H. apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [done|exact (Hw o' en' H)].
Qed.

Lemma mwf_mrem' R (Ψ : menv) : mwf Ψ → mwf (mrem R Ψ).
Proof. intros Hw o en H. apply lookup_mrem_Some in H as [H _]. exact (Hw o en H). Qed.

Lemma kcap_ktick i j M K o : kcap (ktick i j M K) o = kcap K o.
Proof. unfold ktick. apply kcap_kmod. intros; by case_decide. Qed.

Lemma mrem_singleton {Y : Type} (m : gmap cend Y) o : mrem {[o]} m = delete o m.
Proof. apply map_eq_some. intros o' v. rewrite lookup_mrem_Some, lookup_delete_Some, elem_of_singleton. naive_solver. Qed.

(** Interface ends R leave the interface and the ownership. *)
Lemma ostat_drop Ψ C M M' K Ws Ws' (R : gset cend) (K' : own) :
  ostat Ψ (LFState (C, M) K Ws) → R ⊆ dom Ψ → kview C K' (mrem R Ψ) → dom K' = dom (mrem R K) →
  ostat (mrem R Ψ) (LFState (C, M') K' Ws').
Proof.
  intros (Hv & Hw & Hf & Hc & Hh) HR Hv' HdK. simpl in *.
  assert (dom (mproj (mrem R Ψ)) ⊆ dom (mproj Ψ)) as Hsub by (rewrite !dom_mproj, dom_mrem; set_solver).
  split_and!; [done|by apply mwf_mrem'|by eapply pfree_sub'| |].
  - unfold chans_of. intros c H1 H2. apply (Hc c); [|done]. unfold chans_of in *.
    apply elem_of_map in H1 as (o' & -> & Ho'). apply elem_of_map. exists o'. split; [done|by apply Hsub].
  - intros c Hcc. simpl. rewrite HdK, dom_mrem. apply elem_of_difference. split; [by apply Hh|].
    intros HcR. apply HR in HcR. apply (Hv (EPos c)) in HcR as [_ Hx]. simpl in Hx. done.
Qed.

(** ** An action on an interface end: select and branch *)

Section act.
  Context (N : nat) (T : ty).

  (** The interface end o of thread i acts and moves to v; its view goes
      back to its view tickets. *)
  Lemma ostat_act Ψ C M M' K Ws Ws' o i v y sx fm h :
    ostat Ψ (LFState (C, M) K Ws) → Ψ !! o = Some (sx, fm) → K !! o = Some h →
    ostat (<[o := (v, (fm.2, fm.2))]> Ψ) (LFState (C, M') (<[o := Hold i y h.(h_cap) h.(h_cap)]> (ktick i i ∅ K)) Ws').
  Proof.
    intros (Hv & Hw & Hf & Hc & Hh) HΨ HK. simpl in *.
    destruct (Hv o) as [Hdo Hle]. assert (ech o ∉ C) as Hco by (apply Hdo; by eapply elem_of_dom_2).
    destruct (Hle h _ HK HΨ) as [_ L2].
    assert (dom (<[o := (v, (fm.2, fm.2))]> Ψ) = dom Ψ) as Hd.
    { rewrite dom_insert_L. apply elem_of_dom_2 in HΨ. set_solver. }
    destruct (ostat_dom Ψ _ C Hd Hf Hc) as [Hf' Hc'].
    split_and!; [| |done|done|].
    - assert (is_Some (ktick i i ∅ K !! o)) as [h0 HK'] by (unfold ktick; rewrite lookup_kmod, HK; by eexists).
      apply (kview_ins C (ktick i i ∅ K) Ψ o h0); [by apply kview_ktick|done|done|done|done].
    - apply mwf_insert'; [done|apply fle_refl].
    - intros c Hcc. simpl. rewrite dom_insert_L. apply elem_of_union. right.
      unfold ktick. rewrite dom_kmod. by apply Hh.
  Qed.
End act.
