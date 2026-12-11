(** * The fundamental theorem of the one relation at mode Some N

      Θ ; Γ ; Δ ⊢^F _{W,N} e : T ▷ c  ⟹  Θ ; Δ ⊨^{N,F} _ W1 e : T ! c     [typed_msem]

    by induction on the derivation, at every instance σ of the points of
    Γ and every model W1 of W, as [typed_sem] of static/Fundamental.v.
    One rule of relation/MSem.v or relation/MRules.v per case. The
    contexts a rule ages are read at their aged form directly, because
    the relation reads annotations at this mode.

    [lf_thread]: a closed thread typed at a finite N, with every end at
    its tickets, is in E[κ_L, N] at every level of every model of its
    world, at frame ∞ and future ∅. Creations at a ranked world take
    excluded middle, as [live_fundamental_ranked]. *)

From GV Require Export relation.MRules static.Fundamental static.Exact.

Section mfund.
  Context (κ : ctable).

  Local Ltac heads_p :=
    rewrite ?tenv_heads_pinst, ?lenv_heads_pinst, ?lenv_bot_pinst, ?heads_pinst, ?hbot_pinst,
      ?opt_heads_pinst.

  Local Ltac fut := etrans; [|apply den_unionb]; rewrite ?set_map_union_L; set_solver.
  Local Ltac rest_tac :=
    first [ assumption | apply rest_ok_unionb; assumption | apply rest_ok_unionb_b; assumption ].

  Theorem typed_msem W N Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c →
    ∀ W1 σ ρ, wmodels W1 W → wfit N W1 → hsat W1 σ Γ → rest_ok W1 (sf_pinst σ F) ρ →
    msem κ N W1 (tenv_pinst σ Θ) (lenv_pinst σ Δ) (sf_den ρ (sf_pinst σ F)) e (pinst_ty σ T) c.
  Proof.
    induction 1 as
      [Γ Δ F HΔ
      |Γ Δ F x T HΔ
      |Γ Δ F o S x a mt HΔ
      |Θ Θh Γ Δ Δh F e T U ub lb c a Hlb Hth Hlc HTc Hb IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 Hsp Hl Hub H1 IH1 Hta Hla H2 IH2 Hc
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2 Hag
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |i Θ Γ Δ F e T U c HTc H IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 Hsp Hl H0 IH0 Hta Hla H1 IH1 H2 IH2
      |Γ Δ F e m k C ub c U HΔ HUc Hb IH
      |Θ Γ Δ F e ub c U c0 Hub H IH
      |Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 Hu Hsc [Hbot Hh] Hub H IH Hag Hsub
      |Θ Γ Δ F e S0 x m T S a mS c0 Hu Hsc Hub H IH
      |Θ Γ Δ F e S0 x a mS c0 Hu Hub H IH
      |i Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S x a1 m1 a2 m2 c0 H IH Hl1 Hl2
      |Θ Γ Δ F e ub lb c' a c0 H IH
      |Γ Δ F C S m1 m2 HΔ HC Htk0 Hf1 Hf2 HSc
      |Γ Δ F x κf S m1 m2 HΔ Htk0 Hf1 Hf2 HSc
      |Θ Γ Δ F e T T' c c' H IH Hsub Hc HTc
      |Θ Γ Δ F e lb m C T xs c Hxs HC Hexw H IH
      |Θ Γ Δ F e i lb m C T U c Hi Hnu _ H IH
      |Θ Γ Δ F e m T xs c Hxs H IH
      |Θ Γ Δ F e k T ss c Hss Hsi H IH
      |Θ Γ Δ F e lb C T acr c HC H IH
      |Θ Γ Δ F e m T c Hab H IH
      |Θ Γ Δ F e k T c Hab HTc H IH
      |Θ Θh Γ Δ Δh F e lb C T acr c Hab Hlb Hth Hlc H IH];
      intros W1 σ ρ HW HK Hs Hr; cbn [pinst_ty]; rewrite ?tenv_pinst_empty, ?tenv_pinst_singleton.
    - (* E-Unit *)
      by apply msem_unit, lenv_unl_pinst.
    - (* E-Var *)
      by apply msem_var, lenv_only_pinst.
    - (* E-Chan *)
      by apply msem_chan, lenv_unl_pinst.
    - (* E-Abs *)
      assert (tfacts Θ Δ (Lam e)) as Htf by (eapply (typed_tfacts W N _ _ _ F), e_abs; eassumption).
      apply (msem_abs κ N _ _ (tenv_pinst σ Θh) _ (lenv_pinst σ Δh)).
      + by apply tfacts_pinst.
      + destruct (lbu_sem W W1 HW σ Γ _ _ _ Hs Hlb) as [Hl|[Hbot Hlb']]; [by left|right].
        split; [by rewrite lenv_bot_pinst|]. heads_p. rewrite <-set_map_union_L. exact Hlb'.
      + by apply thage_pinst.
      + by apply lage_pinst.
      + intros W2 F' HW2 Hub'.
        destruct (rest_abs W2 σ ub F' Hub') as [Hr' Hden].
        pose proof (IH W2 σ F' (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK) (hsat_mono _ _ _ _ HW2 Hs) Hr') as Hb'.
        rewrite Hden in Hb'. exact Hb'.
    - (* E-App *)
      eapply msem_app; [by apply tsplit_pinst|by apply lenv_split_pinst
                        |exact (ubu_sem W W1 HW σ ρ Γ ub F Hs Hr Hub)
                        |by apply thage_pinst|by apply lage_pinst|exact Hc| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + intros B'. eapply msem_future; [|apply (IH2 W1 σ (ρ ∪ (if lb_bot lb then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        rewrite lb_bot_map. assert (lb_heads (lb_map (pt_inst σ) lb) = set_map (pt_inst σ) (lb_heads lb)) as ->
          by (destruct lb; simpl; set_solver). fut.
    - (* E-Pair *)
      eapply msem_pair; [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst
                         |by apply lage_pinst|by apply tage_pinst| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + intros B'. eapply msem_future; [|apply (IH2 W1 σ (ρ ∪ (if hbot T1 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
    - (* E-LetU *)
      eapply msem_letu; [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst
                         |by apply lage_pinst| |by apply IH2].
      intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
      heads_p. fut.
    - (* E-LetP *)
      eapply (msem_letp κ N _ _ _ _ _ _ _ _ _ _ _ _ (pinst_ty σ T1) (pinst_ty σ T2));
        [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst|by apply lage_pinst| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + exact (IH2 W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Inj *)
      apply msem_inj. destruct i; exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Case *)
      eapply (msem_case κ N _ _ _ _ _ _ _ _ _ _ _ _ _ (pinst_ty σ T1) (pinst_ty σ T2));
        [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst|by apply lage_pinst| | |].
      + intros B'. eapply msem_future; [|apply (IH0 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + exact (IH1 W1 σ ρ HW HK Hs ltac:(rest_tac)).
      + exact (IH2 W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Box *)
      assert (tfacts ∅ Δ (EBox e)) as Htf by (eapply (typed_tfacts W N _ _ _ F), e_box; eassumption).
      apply (tfacts_pinst σ) in Htf. rewrite tenv_pinst_empty in Htf.
      cbn [lb_map]. rewrite bcs_inst_bind.
      apply msem_box; [exact Htf|by apply lenv_unl_pinst|].
      intros W2 xs ss F' HW2 Hxs Hss Hsc Hsi HC Hub'. rewrite <-bcs_inst_bind.
      assert (∀ a, pt_inst (pclose xs m σ) (pshift m a) = σ a) as Hτ by (by apply pclose_shift).
      assert (hsat W2 (pclose xs m σ) (hc_open m C Γ)) as Hs'.
      { apply hsat_open; [exact Hxs|exact (hsat_mono _ _ _ _ HW2 Hs)|exact HC]. }
      assert (rest_ok W2 (sf_pinst (pclose xs m σ) (∅, Some (rest_of ub))) F') as Hr'.
      { intros u Hu y Hy. destruct ub as [u0|]; simpl in Hu; [|done]. injection Hu as <-.
        simpl in Hub'. rewrite pclose_pt. by apply Hub'. }
      pose proof (IH ss Hss Hsi W2 (pclose xs m σ) F'
                    (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK) Hs' Hr') as Hb'.
      rewrite tenv_pinst_empty, den_rest_pinst, (lenv_unshift _ σ m Hτ) in Hb'.
      rewrite pinst_sinst, pclose_ty in Hb'. exact Hb'.
    - (* E-Force *)
      eapply msem_force; [exact (ub_sem W W1 HW σ ρ Γ ub F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Send *)
      rewrite pt_inst_shift.
      eapply (msem_send κ N _ _ _ _ _ S0 (pt_inst σ x) m T S aS _ (pinst_ty σ Tp) (pinst_ty σ Tp') _ Hu).
      + rewrite <-(pinst_payload_at σ) by done. by rewrite hbot_pinst.
      + intros y. rewrite <-(pinst_payload_at σ), heads_pinst by done.
        intros (y0 & -> & Hy)%elem_of_map. by eapply slt_sem, Hh.
      + exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub).
      + by apply tage_pinst.
      + intros j W' Ψ' w HW' Hw. rewrite <-(pinst_payload_at σ) by done.
        eapply (Vm_tsub κ N W Γ Tp' (payload_at m T x)); [exact Hsub| |exact (hsat_mono _ _ _ _ HW' Hs)|exact Hw].
        exact (wmodels_mono _ _ _ HW' HW).
      + exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Recv *)
      rewrite pinst_payload_at, pt_inst_shift by done.
      eapply msem_recv; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Close *)
      eapply msem_close; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Select *)
      rewrite pt_inst_sel.
      eapply msem_select; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Branch *)
      rewrite !pt_inst_bra.
      eapply msem_branch; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|].
      exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Link *)
      pose proof (IH W1 σ ρ HW HK Hs ltac:(rest_tac)) as IH'. cbn [pinst_ty] in IH'.
      rewrite pt_inst_dual in IH'. eapply msem_link; [exact Hl1|exact Hl2|exact IH'].
    - (* E-Spawn *)
      pose proof (IH W1 σ ρ HW HK Hs ltac:(rest_tac)) as IH'. cbn [pinst_ty] in IH'.
      eapply msem_spawn, IH'.
    - (* E-New *)
      rewrite pt_inst_dual, pt_inst_pup1_0.
      apply msem_new; [by apply lenv_unl_pinst| |by apply (new_sem_of N W W1 Γ σ C)|exact (conj Htk0 (conj Hf1 Hf2))].
      intros W' HW' Hr'. exact (wfit_em N W' (wfit_mono _ _ _ HW' HK) Hr').
    - (* E-New at a field *)
      rewrite pt_inst_dual. apply msem_new_fld; [by apply lenv_unl_pinst|exact (conj Htk0 (conj Hf1 Hf2))].
    - (* E-Sub *)
      eapply msem_conv; [|exact Hc|by apply IH].
      intros m W2 Ψ v HW2 Hv.
      eapply (Vm_tsub κ N W Γ T T'); [exact Hsub| |exact (hsat_mono _ _ _ _ HW2 Hs)|exact Hv].
      exact (wmodels_mono _ _ _ HW2 HW).
    - (* E-Pack *)
      subst m. eapply (msem_pack κ N _ _ _ _ _ _ _ _ _ (pt_inst σ <$> xs));
        [by rewrite length_fmap|exact (hold_sem W W1 HW σ Γ C xs Hs HC)| |].
      + rewrite <-pinst_ty_inst. exact (lbx_pack_sem W W1 σ Γ lb (length xs) C T xs HW eq_refl Hs HC Hexw).
      + rewrite <-pinst_ty_inst. by apply IH.
    - (* E-Open *)
      intros n W' ΨΘ Ψγ γ HW' HT Hd HG.
      assert (lenv_pinst σ Δ !! i = Some (Some (TEx (lb_map (pt_inst σ) lb) m (bcs_inst σ C)
                (pinst_ty (pup m σ) T)))) as Hi' by (by rewrite lenv_pinst_lookup, Hi).
      destruct (GrelM_pick κ N _ _ _ _ _ _ _ Hi' HG) as (Ψi & HVi & Hk).
      apply Vm_ex_iff in HVi as (_ & xs & Hxs & HC & HVi).
      pose proof (pclose_shift xs m σ Hxs) as Hτ.
      pose proof (IH W' (pclose xs m σ) ρ (wmodels_mono _ _ _ HW' HW) (wfit_mono _ _ _ HW' HK)
                    (hsat_open _ _ _ _ _ _ Hxs (hsat_mono _ _ _ _ HW' Hs) HC)
                    ltac:(rewrite (sf_unshift _ σ m Hτ); by eapply rest_ok_mono)) as Hb'.
      rewrite (tenv_unshift _ σ m Hτ), lenv_pinst_insert, (lenv_unshift _ σ m Hτ),
        (sf_unshift _ σ m Hτ), (ty_unshift _ σ m Hτ), pclose_ty in Hb'.
      apply (Hb' n W' ΨΘ Ψγ γ (wext_refl _) HT Hd). by apply Hk.
    - (* E-Inst-Pt *)
      subst m. rewrite pinst_ty_inst.
      eapply msem_instp; [by rewrite length_fmap|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Inst-Sess *)
      rewrite pinst_sinst.
      eapply msem_insts; [done|exact (proj1 Hsi)|exact Hsi|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Inst-Imp *)
      eapply msem_instc; [exact (hold_sem W W1 HW σ Γ C [] Hs HC)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Gen-Pt *)
      eapply msem_genp; [done|]. intros xs Hxs.
      assert (∀ a, pt_inst (pclose xs m σ) (pshift m a) = σ a) as Hτ by (by apply pclose_shift).
      pose proof (IH W1 (pclose xs m σ) ρ HW HK (hsat_open _ _ _ _ _ _ Hxs Hs (wholds_true W1 xs))
                    ltac:(rewrite (sf_unshift _ σ m Hτ); exact Hr)) as Hb'.
      rewrite (tenv_unshift _ σ m Hτ), (lenv_unshift _ σ m Hτ), (sf_unshift _ σ m Hτ), pclose_ty in Hb'.
      exact Hb'.
    - (* E-Gen-Sess *)
      eapply msem_gens; [done|]. intros ss Hss Hsc Hsi.
      pose proof (IH ss Hss Hsi W1 σ ρ HW HK Hs Hr) as Hb'. rewrite pinst_sinst in Hb'. exact Hb'.
    - (* E-Gen-Imp *)
      eapply msem_genc; [done| |by apply thage_pinst|by apply lage_pinst|].
      + destruct (lbu_sem W W1 HW σ Γ _ _ _ Hs Hlb) as [Hl|[Hbot Hlb']]; [by left|right].
        split; [by rewrite lenv_bot_pinst|]. heads_p. rewrite <-set_map_union_L. exact Hlb'.
      + intros W2 HW2 HC.
        assert (∀ a, pt_inst (pclose [] 0 σ) (pshift 0 a) = σ a) as Hτ by (by apply pclose_shift).
        pose proof (IH W2 (pclose [] 0 σ) ρ (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK)
                      (hsat_open _ _ _ _ _ _ eq_refl (hsat_mono _ _ _ _ HW2 Hs) HC)
                      ltac:(rewrite (sf_unshift _ σ 0 Hτ); by eapply rest_ok_mono)) as Hb'.
        rewrite (tenv_unshift _ σ 0 Hτ), (lenv_unshift _ σ 0 Hτ), (sf_unshift _ σ 0 Hτ) in Hb'.
        rewrite (pinst_ty_ext T (pclose [] 0 σ) σ) in Hb' by (intros; apply pclose_nil).
        exact Hb'.
  Qed.
End mfund.

(** ** A closed thread at its tickets *)

(** The environment of a typing environment, every end at its tickets. *)
Definition tkm (Θ : tenv) : menv := (λ te, ((te_sty te, te_pt te), ((te_tk te).1, te_tk te))) <$> Θ.

Lemma threal_tkm Θ : cr_tk Θ → threal Θ (tkm Θ).
Proof.
  intros Hcr. split.
  - unfold mproj, tkm, tenv_erase. rewrite <-map_fmap_compose. by apply map_fmap_ext.
  - intros o te fm Hte Ho. unfold tkm in Ho. rewrite lookup_fmap, Hte in Ho. simpl in Ho.
    injection Ho as <-. simpl. split; [exact (Hcr o te Hte)|done].
Qed.

Theorem lf_thread (EM : excluded_middle) W R Θ t T c :
  Θ ; hc_empty ; [] ⊢^(∅, None) _{W,Some tt} t : T ▷ c → wmodels R W →
  ∀ n, Em live (Some (Some tt)) n R (tkm Θ) T ∅ None t.
Proof.
  intros Ht HR n.
  assert (wfit (Some tt) R) as HK.
  { destruct (wkind_dec R) as [Hr'|Hs']; [right; split_and!; [done|by eexists|done]|by left]. }
  pose proof (typed_msem live W (Some tt) _ hc_empty _ _ t _ _ Ht R pvar ∅ HR HK
                (hsat_empty _ _) ltac:(by rewrite sf_pinst_pvar)) as H.
  rewrite tenv_pinst_pvar, lenv_pinst_pvar, sf_pinst_pvar, pinst_ty_pvar in H.
  pose proof (H n R (tkm Θ) ∅ Var (wext_refl R) (threal_tkm Θ (typed_cr_tk _ _ _ _ _ _ _ _ _ Ht))
                (map_disjoint_empty_r _) eq_refl) as He.
  rewrite map_union_empty, subst_ids, den_none in He.
  eapply (Em_ty_mono live (Some (Some tt)) n R T T c None); [by intros|apply fle_inf|exact He].
Qed.
