(** * P-Connect in the lock-free relation (P_LF v2, stage 3)

    The (S) half of P-Connect at mode [Some N]: two components in P over
    a cut at the interfaces of their annotated ends compose, by
    [sem_pm_connect]. The side conditions of the cut ([conn]) come from
    the channel premises of [lf_p_connect] together with the facts every
    typed component has ([tfree T], [pfree] of its interface, its
    restricted channels apart from its interface), which the judgment
    carries. The counter half of the cut ([mcut]) is the ticket premise of
    [lf_p_connect]. *)

From GV Require Import soup.LFCompose lockfree.OpenRun static.FundamentalProc.

Lemma tkmenv_union' (Θ1 Θ2 : tenv) : tkmenv (Θ1 ∪ Θ2) = tkmenv Θ1 ∪ tkmenv Θ2.
Proof. unfold tkmenv. by rewrite map_fmap_union. Qed.

Lemma mproj_tkmenv' (Θ : tenv) : mproj (tkmenv Θ) = tenv_erase Θ.
Proof. unfold mproj, tkmenv, tenv_erase. rewrite <-map_fmap_compose. by apply map_fmap_ext. Qed.

Lemma tenv_ofk_union η (Σ1 Σ2 : senv) : tenv_ofk η (Σ1 ∪ Σ2) = tenv_ofk η Σ1 ∪ tenv_ofk η Σ2.
Proof.
  apply map_eq. intros o. rewrite lookup_union, !lookup_tenv_ofk, lookup_union.
  by destruct (Σ1 !! o), (Σ2 !! o).
Qed.

Lemma tkm_ofk_union η (Σ1 Σ2 : senv) :
  tkmenv (tenv_ofk η (Σ1 ∪ Σ2)) = tkmenv (tenv_ofk η Σ1) ∪ tkmenv (tenv_ofk η Σ2).
Proof. by rewrite tenv_ofk_union, tkmenv_union'. Qed.

Lemma mproj_tkm_ofk η (Σ : senv) : mproj (tkmenv (tenv_ofk η Σ)) = Σ.
Proof. by rewrite mproj_tkmenv', tenv_erase_ofk. Qed.

Lemma mwf_tkmenv (Θ : tenv) : mwf (tkmenv Θ).
Proof. intros o en Ho. unfold tkmenv in Ho. apply lookup_fmap_Some in Ho as (te & <- & _). apply fle_refl. Qed.

(** The counter half of the cut: the tickets of a cut end and of its dual
    sum up, and the dual end has the dual protocol. *)
Lemma mcut_of N η (ΣC : senv) :
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
  mcut (Some N) (tkmenv (tenv_ofk η ΣC)) (tkmenv (tenv_ofk η (senv_dual ΣC))).
Proof.
  intros Hts o en en' H1 H2. unfold tkmenv in H1, H2. rewrite lookup_fmap, lookup_tenv_ofk in H1, H2.
  destruct (ΣC !! o) as [[S x]|] eqn:E; [|done]. injection H1 as <-.
  unfold senv_dual in H2. rewrite (lookup_kmap edual), lookup_fmap, E in H2. injection H2 as <-.
  split; [simpl; apply Hts; by eapply elem_of_dom_2|apply ssub_refl].
Qed.

(** The (S) half of P-Connect at mode [Some N]. *)
Theorem plf_connect_pm κ N η R Σ1 Σ2 ΣC C1 C2 E1 E2 T :
  tfree T → pfree (Σ1 ∪ ΣC) → pfree (Σ2 ∪ senv_dual ΣC) →
  C1 ## chans_of (Σ1 ∪ ΣC) → C2 ## chans_of (Σ2 ∪ senv_dual ΣC) →
  (∀ n, Pm κ (Some (Some N)) n R (tkmenv (tenv_ofk η (Σ1 ∪ ΣC))) T (C1, E1)) →
  (∀ n, Pm κ (Some (Some N)) n R (tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC))) TUnit (C2, E2)) →
  (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
  chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
  C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
  ∀ n, Pm κ (Some (Some N)) n R (tkmenv (tenv_ofk η (Σ1 ∪ Σ2))) T (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2).
Proof.
  intros HT F1 F2 K1 K2 HP1 HP2 Hts H12 H1C H2C HC HC1 HC2 n.
  pose proof (sem_pm_connect κ (Some (Some N)) n R (tkmenv (tenv_ofk η Σ1)) (tkmenv (tenv_ofk η ΣC))
    (tkmenv (tenv_ofk η Σ2)) (tkmenv (tenv_ofk η (senv_dual ΣC))) (C1, E1) (C2, E2) T HT) as H.
  rewrite <-!tkm_ofk_union, mproj_tkm_ofk in H. apply H; [apply HP1|apply HP2|].
  split.
  - rewrite !mproj_tkm_ofk. exact (conn_of Σ1 Σ2 ΣC C1 C2 F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2).
  - split_and!; [by apply mcut_of|apply mwf_tkmenv..].
Qed.
