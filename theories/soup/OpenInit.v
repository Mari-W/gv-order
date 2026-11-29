(** * The open soup invariant at the start of a run of P-Term (P_LF v2, stage 3) *)

From stdpp Require Import relations.
From GV Require Export soup.OpenRuns.
From GV Require Import soup.LFCompose soup.LFOpenAdequacy static.FundamentalProc.

(** The annotations of a soup are read only through [sp_sigcap], and the
    tickets are at most N already. *)
Lemma soup_invk_ktop N η n W Σ T a A U : soup_invk N η n W Σ T a A U → soup_invk N (ktop N) n W Σ T a A U.
Proof.
  intros Hs. constructor; try apply Hs. intros o h _ Ho. exact (proj2 (sp_cap _ _ _ _ _ _ _ _ Hs o h Ho)).
Qed.

Section init.
  Context (N : nat) (η : iann) (Σ : senv) (ΘB : tenv) (C0 : gset chan) (t : expr) (T : ty) (R : world).
  Context (HT : tfree T) (HB : ∀ o, o ∈ dom ΘB ↔ ech o ∈ C0) (HΣ : chans_of Σ ## C0) (Hf : pfree Σ)
    (Htk : ∀ o, o ∈ dom Σ → fle (η o).2 (Some N))
    (Hd : ∀ c, c ∈ C0 → ∃ S (x : point) m m', tsum_ok (Some N) m m' ∧
       ΘB !! (c⁺)%cend = Some (TE S x m m) ∧ ΘB !! (c⁻)%cend = Some (TE (dual S) (pt_dual x) m' m'))
    (He : ∀ n, Em live (Some (Some N)) n R (tkmenv (tenv_ofk η Σ ∪ ΘB)) T ∅ None t).

  Local Abbreviation Θ := (tenv_ofk η Σ ∪ ΘB).

  Local Lemma notB o : o ∈ dom Σ → ech o ∉ C0.
  Proof. intros Ho Hc. apply (HΣ (ech o)); [unfold chans_of; by apply elem_of_map_2|done]. Qed.

  Lemma oinv_term_kview f : kview C0 (krelabel f (kterm Θ)) (tkmenv (tenv_ofk η Σ)).
  Proof.
    intros o. split.
    - unfold krelabel, kterm, tkmenv. rewrite !dom_fmap_L, dom_union_L, dom_tenv_ofk, elem_of_union. split.
      + intros Ho. split; [by left|by apply notB].
      + intros [[Ho|Ho] Hc]; [done|]. exfalso. apply Hc. by apply HB.
    - intros h en H1 H2. unfold tkmenv in H2. apply lookup_fmap_Some in H2 as (te & <- & Hte).
      unfold krelabel, kterm in H1. rewrite !lookup_fmap, (lookup_union_Some_l _ _ _ _ Hte) in H1.
      simpl in H1. injection H1 as <-. simpl. split; apply fle_refl.
  Qed.

  Theorem oinv_init q : erase q = (C0, {[+ t +]}) → ∃ K A U, oinv N T (tkmenv (tenv_ofk η Σ)) R (LFState q K R) A U.
  Proof.
    destruct q as [C M]. unfold erase. simpl. intros Hq. injection Hq as -> HM.
    assert (soup {[0 := t]} = soup M) as HM'.
    { rewrite HM, <-insert_empty, soup_insert, soup_empty by done. multiset_solver. }
    destruct (relabel_map _ _ HM') as (f & g & H1 & H2).
    exists (krelabel f (kterm Θ)), (tenv_erase Θ), ((λ _, T) ∘ g). split_and!.
    - intros n. pose proof (soup_term N η n R Σ ΘB C0 t T Htk HT HB HΣ Hd (He n)) as Hs.
      apply (soup_invk_ktop _ η). rewrite mproj_tkmenv, tenv_erase_ofk.
      exact (soup_relabel _ _ _ _ _ _ _ _ _ _ _ R _ _ f g H1 H2 Hs).
    - exists (f 0). destruct (H1 0 t ltac:(by rewrite lookup_singleton_eq)) as [Hf0 _]. split_and!; [by eexists|done|].
      intros t' e Ht' Hne. exfalso. apply Hne. destruct (H2 t' e Ht') as [Hg Hfg].
      apply lookup_singleton_Some in Hg as [Hg _]. by rewrite <-Hfg, <-Hg.
    - split_and!; simpl.
      + apply oinv_term_kview.
      + intros o en Ho. unfold tkmenv in Ho. apply lookup_fmap_Some in Ho as (te & <- & _). apply fle_refl.
      + by rewrite mproj_tkmenv, tenv_erase_ofk.
      + by rewrite mproj_tkmenv, tenv_erase_ofk.
      + intros c Hc. unfold krelabel, kterm. rewrite !dom_fmap_L, dom_union_L. apply elem_of_union. right.
        apply HB. done.
  Qed.
End init.
