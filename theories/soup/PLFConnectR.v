(** * P-Connect in the lock-free relation, both halves (P_LF v2, stage 3)

    [plf_connect]: the (S) half [plf_connect_pm] and the run half
    [plf_connect_runs_of] (lockfree/CRun.v) at the interfaces of the
    annotated ends. Each component is read at every world above R (its run
    starts at the composite's world of its first event, lockfree/CRun.v),
    and the interface tickets are capped (D19). The descents of item 5
    ([cDesc], lockfree/CSide.v) and F2 of the composite ([cF2],
    lockfree/CRun.v) are the premises not discharged yet. *)

From GV Require Import soup.LFCompose lockfree.OpenRun static.FundamentalProc soup.PLFConnect lockfree.FairRun lockfree.CPm lockfree.CCut lockfree.CRun lockfree.CSide.

Lemma mcap_tkm_ofk N η (Σ : senv) : (∀ o, o ∈ dom Σ → fle (η o).2 (Some N)) → mcap (Some N) (tkmenv (tenv_ofk η Σ)).
Proof.
  intros Hc o en Ho. unfold tkmenv in Ho. rewrite lookup_fmap, lookup_tenv_ofk in Ho.
  destruct (Σ !! o) as [e|] eqn:E; [|done]. injection Ho as <-. simpl. apply Hc. by eapply elem_of_dom_2.
Qed.

Section plf_connect.
  Context (EM : excluded_middle) (FC : functional_choice).

  Theorem plf_connect κ N η R Σ1 Σ2 ΣC C1 C2 E1 E2 T :
    tfree T → pfree (Σ1 ∪ ΣC) → pfree (Σ2 ∪ senv_dual ΣC) →
    C1 ## chans_of (Σ1 ∪ ΣC) → C2 ## chans_of (Σ2 ∪ senv_dual ΣC) →
    (∀ R', wext R R' → PLF κ (Some N) T R' (tkmenv (tenv_ofk η (Σ1 ∪ ΣC))) (C1, E1)) →
    (∀ R', wext R R' → PLF κ (Some N) TUnit R' (tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC))) (C2, E2)) →
    (∀ o, o ∈ dom ΣC → tsum_ok (Some N) (η o).2 (η (edual o)).2) →
    (∀ o, o ∈ dom (Σ1 ∪ Σ2) → fle (η o).2 (Some N)) →
    chans_of Σ1 ## chans_of Σ2 → chans_of Σ1 ## chans_of ΣC → chans_of Σ2 ## chans_of ΣC →
    C1 ## C2 → C1 ## chans_of Σ2 ∪ chans_of ΣC → C2 ## chans_of Σ1 ∪ chans_of ΣC →
    cDesc κ (Some N) T R (tkmenv (tenv_ofk η (Σ1 ∪ ΣC))) (tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC)))
      (tkmenv (tenv_ofk η (Σ1 ∪ Σ2))) (C1, E1) (C2, E2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) →
    cF2 κ (Some N) T R (tkmenv (tenv_ofk η (Σ1 ∪ ΣC))) (tkmenv (tenv_ofk η (Σ2 ∪ senv_dual ΣC)))
      (tkmenv (tenv_ofk η (Σ1 ∪ Σ2))) (C1, E1) (C2, E2) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2) →
    PLF κ (Some N) T R (tkmenv (tenv_ofk η (Σ1 ∪ Σ2))) (C1 ∪ C2 ∪ chans_of ΣC, E1 ⊎ E2).
  Proof.
    intros HT F1 F2 K1 K2 HP1 HP2 Hts Hcap H12 H1C H2C HC HC1 HC2 HD HF. split.
    - apply (plf_connect_pm κ N η R Σ1 Σ2 ΣC C1 C2 E1 E2 T HT F1 F2 K1 K2); try done.
      + apply (HP1 R (wext_refl _)).
      + apply (HP2 R (wext_refl _)).
    - pose proof (plf_connect_runs_of EM FC κ (Some N) T R (tkmenv (tenv_ofk η Σ1)) (tkmenv (tenv_ofk η ΣC))
        (tkmenv (tenv_ofk η Σ2)) (tkmenv (tenv_ofk η (senv_dual ΣC))) C1 C2 E1 E2) as H.
      rewrite <-!tkm_ofk_union, !mproj_tkm_ofk in H. apply H; clear H.
      + done.
      + split.
        * rewrite !mproj_tkm_ofk. exact (conn_of Σ1 Σ2 ΣC C1 C2 F1 F2 K1 K2 H12 H1C H2C HC HC1 HC2).
        * split_and!; [by apply mcut_of|apply mwf_tkmenv..].
      + by apply mcap_tkm_ofk.
      + done.
      + done.
      + done.
      + done.
      + done.
      + by apply cHL_of_desc.
      + done.
  Qed.
End plf_connect.
