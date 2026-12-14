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

  (** A term without marks reads its premises without marks. *)
  Local Ltac nmL HL :=
    apply (proj2 (msemL_nomarks κ _ _ _ _ _ _ _ _ _ HL));
    repeat match goal with IH : ∀ L, boxmarks L _ → _ |- _ =>
      specialize (IH (λ _, false) (or_introl (λ _, eq_refl))); setoid_rewrite (msemL_false κ _) in IH end.
  Local Ltac nm L Hgl :=
    let HL := fresh "HL" in
    assert (∀ x, L x = false) as HL by (destruct Hgl as [HL|[]]; exact HL); nmL HL.

  (** Marks sit only on a box ([boxmarks]): E-Rec marks its self, and
      the rules a box ends with read their premises at the same marks
      (2026-12-13, split-box). *)
  Theorem typed_msemL W N Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c →
    ∀ L, boxmarks L e → ∀ W1 σ ρ, wmodels W1 W → wfit N W1 → hsat W1 σ Γ → rest_ok W1 (sf_pinst σ F) ρ →
    msemL κ N W1 (tenv_pinst σ Θ) (lenv_pinst σ Δ) L (sf_den ρ (sf_pinst σ F)) e (pinst_ty σ T) c.
  Proof.
    induction 1 as
      [Γ Δ F HΔ
      |Γ Δ F x T HΔ
      |Γ Δ F o S x a mt HΔ
      |Θ Θh Γ Δ Δh F e T U ub lb c a Hlb Hth Hlc HTc Hpl Hb IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 Hsp Hl Hub Hpl H1 IH1 Hta Hla H2 IH2 Hc
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 Hsp Hl Hp1 Hp2 H1 IH1 Hta Hla H2 IH2 Hag
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |i Θ Γ Δ F e T U c HTc Hp1 Hp2 H IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 Hsp Hl H0 IH0 Hta Hla H1 IH1 H2 IH2
      |Γ Δ F e ub c U HΔ HUc Hb IH
      |Θ Γ Δ F e ub c U c0 Hub H IH
      |Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 Hu Hsc [Hbot Hh] Hub H IH Hag Hsub
      |Θ Γ Δ F e S0 x m T S a mS c0 Hu Hsc Hub H IH
      |Θ Γ Δ F e S0 x a mS c0 Hu Hub H IH
      |i Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S x a1 m1 a2 m2 c0 H IH Hl1 Hl2
      |Θ Γ Δ F e ub lb c' a c0 H IH
      |Γ Δ F S m1 m2 HΔ Htk0 Hf1 Hf2 HSc
      |Θ Γ Δ F e T T' c c' H IH Hsub Hc HTc
      |Θ Γ Δ F e m T xs c Hxs Hp H IH
      |Θ Γ Δ F e i T0 m C T U c Hi Ho Hnu _ H IH
      |Θ Γ Δ F e m T xs c Hxs H IH
      |Θ Γ Δ F e k T ss c Hss Hsi H IH
      |Θ Γ Δ F e lb C T acr c HC H IH
      |Θ Γ Δ F e m T c Hab H IH
      |Θ Γ Δ F e k T c Hab HTc H IH
      |Θ Θh Γ Δ Δh F e lb C T acr c Hab Hlb Hth Hlc H IH
      |Γ Δ F e T c HΔ HTc Hb IH
      |Θ Γ Δ F e lb C T c HC Hlb Hp H IH
      |Θ Γ Δ F e T p c H IH
      |Θ Γ Δ F e T C c HC H IH];
      intros L Hgl W1 σ ρ HW HK Hs Hr; cbn [pinst_ty]; rewrite ?tenv_pinst_empty, ?tenv_pinst_singleton.
    - (* E-Unit *)
      nm L Hgl.
      by apply msem_unit, lenv_unl_pinst.
    - (* E-Var *)
      nm L Hgl.
      by apply msem_var, lenv_only_pinst.
    - (* E-Chan *)
      nm L Hgl.
      by apply msem_chan, lenv_unl_pinst.
    - (* E-Abs *)
      nm L Hgl.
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
      nm L Hgl.
      eapply msem_app; [by apply plain_pinst|by apply tsplit_pinst|by apply lenv_split_pinst
                        |exact (ubu_sem W W1 HW σ ρ Γ ub F Hs Hr Hub)
                        |by apply thage_pinst|by apply lage_pinst|exact Hc| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + intros B'. eapply msem_future; [|apply (IH2 W1 σ (ρ ∪ (if lb_bot lb then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        rewrite lb_bot_map. assert (lb_heads (lb_map (pt_inst σ) lb) = set_map (pt_inst σ) (lb_heads lb)) as ->
          by (destruct lb; simpl; set_solver). fut.
    - (* E-Pair *)
      nm L Hgl.
      eapply msem_pair; [by apply (plain_pinst σ T1)|by apply (plain_pinst σ T2)|by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst
                         |by apply lage_pinst|by apply tage_pinst| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + intros B'. eapply msem_future; [|apply (IH2 W1 σ (ρ ∪ (if hbot T1 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
    - (* E-LetU *)
      nm L Hgl.
      eapply msem_letu; [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst
                         |by apply lage_pinst| |by apply IH2].
      intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
      heads_p. fut.
    - (* E-LetP *)
      nm L Hgl.
      eapply (msem_letp κ N _ _ _ _ _ _ _ _ _ _ _ _ (pinst_ty σ T1) (pinst_ty σ T2));
        [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst|by apply lage_pinst| |].
      + intros B'. eapply msem_future; [|apply (IH1 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + exact (IH2 W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Inj *)
      nm L Hgl.
      apply msem_inj; [by apply plain_pinst|by apply plain_pinst|]. destruct i; exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Case *)
      nm L Hgl.
      eapply (msem_case κ N _ _ _ _ _ _ _ _ _ _ _ _ _ (pinst_ty σ T1) (pinst_ty σ T2));
        [by apply tsplit_pinst|by apply lenv_split_pinst|by apply thage_pinst|by apply lage_pinst| | |].
      + intros B'. eapply msem_future; [|apply (IH0 W1 σ (ρ ∪ (if lenv_bot Δ2 then B' else ∅)) HW HK Hs ltac:(rest_tac))].
        heads_p. fut.
      + exact (IH1 W1 σ ρ HW HK Hs ltac:(rest_tac)).
      + exact (IH2 W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Box *)
      apply msemL_box; [by apply lenv_unl_pinst|].
      intros W2 F' HW2 Hub'.
      assert (rest_ok W2 (sf_pinst σ (∅, Some (rest_of ub))) F') as Hr'.
      { intros u Hu y Hy. destruct ub as [u0|]; simpl in Hu; [|done]. injection Hu as <-.
        simpl in Hub'. by apply Hub'. }
      pose proof (IH (λ _, false) (or_introl (λ _, eq_refl)) W2 σ F' (wmodels_mono _ _ _ HW2 HW)
                    (wfit_mono _ _ _ HW2 HK) (hsat_mono _ _ _ _ HW2 Hs) Hr') as Hb'.
      rewrite tenv_pinst_empty, den_rest_pinst in Hb'. by apply (msemL_false κ N).
    - (* E-Force *)
      nm L Hgl.
      eapply msem_force; [exact (ub_sem W W1 HW σ ρ Γ ub F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Send *)
      nm L Hgl.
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
      nm L Hgl.
      rewrite pinst_payload_at, pt_inst_shift by done.
      eapply msem_recv; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Close *)
      nm L Hgl.
      eapply msem_close; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Select *)
      nm L Hgl.
      rewrite pt_inst_sel.
      eapply msem_select; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Branch *)
      nm L Hgl.
      rewrite !pt_inst_bra.
      eapply msem_branch; [exact Hu|exact (ub_sem W W1 HW σ ρ Γ (Some x) F Hs Hr Hub)|].
      exact (IH W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Link *)
      nm L Hgl.
      pose proof (IH W1 σ ρ HW HK Hs ltac:(rest_tac)) as IH'. cbn [pinst_ty] in IH'.
      rewrite pt_inst_dual in IH'. eapply msem_link; [exact Hl1|exact Hl2|exact IH'].
    - (* E-Spawn *)
      nm L Hgl.
      pose proof (IH W1 σ ρ HW HK Hs ltac:(rest_tac)) as IH'. cbn [pinst_ty] in IH'.
      eapply msem_spawn, IH'.
    - (* E-New *)
      nm L Hgl.
      rewrite pt_inst_dual, pt_inst_pup1_0.
      apply msem_new_fresh; [by apply lenv_unl_pinst| |exact (conj Htk0 (conj Hf1 Hf2))].
      intros W' HW' Hr'. exact (wfit_em N W' (wfit_mono _ _ _ HW' HK) Hr').
    - (* E-Sub *)
      eapply (msemL_tsub κ N W Γ σ W1 _ _ _ _ _ T T' _ _ Hsub HW Hs Hc). by apply IH.
    - (* E-Pack *)
      subst m. eapply (msemL_packp κ N _ _ _ _ _ _ _ _ (pt_inst σ <$> xs)); [by rewrite length_fmap|by apply plain_pinst|].
      rewrite <-pinst_ty_inst. by apply IH.
    - (* E-Open *)
      destruct Hgl as [HL|Hbx].
      + nmL HL. intros n W' ΨΘ Ψγ γ HW' HT Hd HG.
        assert (lenv_pinst σ Δ !! i = Some (Some (pinst_ty σ T0))) as Hi' by (by rewrite lenv_pinst_lookup, Hi).
        destruct (GrelM_pick κ N _ _ _ _ _ _ _ Hi' HG) as (Ψi & HVi & Hk).
        apply (Vm_ex_open _ _ _ _ _ _ _ _ _ _ _ Ho) in HVi as (xs & Hxs & HC & HVi).
        pose proof (pclose_shift xs m σ Hxs) as Hτ.
        pose proof (IH W' (pclose xs m σ) ρ (wmodels_mono _ _ _ HW' HW) (wfit_mono _ _ _ HW' HK)
                      (hsat_open _ _ _ _ _ _ Hxs (hsat_mono _ _ _ _ HW' Hs) HC)
                      ltac:(rewrite (sf_unshift _ σ m Hτ); by eapply rest_ok_mono)) as Hb'.
        rewrite (tenv_unshift _ σ m Hτ), lenv_pinst_insert, (lenv_unshift _ σ m Hτ),
          (sf_unshift _ σ m Hτ), (ty_unshift _ σ m Hτ), pclose_ty in Hb'.
        apply (Hb' n W' ΨΘ Ψγ γ (wext_refl _) HT Hd). by apply Hk.
      + (* a box opens no existential: its context holds no end *)
        exfalso. destruct e; simpl in Hbx; try contradiction.
        pose proof (typed_box_unl _ _ _ _ _ _ _ _ _ H) as Hu.
        assert (Some T ∈ <[i := Some T]> (lenv_pinst (pshift m) Δ)) as Hin.
        { apply list_elem_of_lookup. exists i. apply list_lookup_insert_eq.
          unfold lenv_pinst. rewrite length_fmap. by eapply lookup_lt_Some. }
        destruct (Hu _ Hin) as [?|(U0 & [= <-] & HU)]; [done|by apply Hnu].
    - (* E-Inst-Pt *)
      subst m. rewrite pinst_ty_inst.
      eapply msemL_instp; [by rewrite length_fmap|exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Inst-Sess *)
      rewrite pinst_sinst.
      eapply msemL_insts; [done|exact (proj1 Hsi)|exact Hsi|exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Inst-Imp *)
      eapply msemL_instc; [exact (hold_sem W W1 HW σ Γ C [] Hs HC)|exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-Gen-Pt *)
      eapply msemL_genp; [done|by apply plain_pinst, nofr_plain, (typed_abs_nofr _ _ _ _ _ _ _ _ _ H Hab)|]. intros xs Hxs.
      assert (∀ a, pt_inst (pclose xs m σ) (pshift m a) = σ a) as Hτ by (by apply pclose_shift).
      pose proof (IH L Hgl W1 (pclose xs m σ) ρ HW HK (hsat_open _ _ _ _ _ _ Hxs Hs (wholds_true W1 xs))
                    ltac:(rewrite (sf_unshift _ σ m Hτ); exact Hr)) as Hb'.
      rewrite (tenv_unshift _ σ m Hτ), (lenv_unshift _ σ m Hτ), (sf_unshift _ σ m Hτ), pclose_ty in Hb'.
      exact Hb'.
    - (* E-Gen-Sess *)
      eapply msemL_gens; [done|by apply plain_pinst, nofr_plain, (nofr_sinst (slist (repeat SEnd k)) T), (typed_abs_nofr _ _ _ _ _ _ _ _ _ (H _ (repeat_length _ _) (sinsts_repeat_end _ _)) Hab)|]. intros ss Hss Hsc Hsi.
      pose proof (IH ss Hss Hsi L Hgl W1 σ ρ HW HK Hs Hr) as Hb'. rewrite pinst_sinst in Hb'. exact Hb'.
    - (* E-Gen-Imp *)
      destruct Hgl as [HL|Hbx].
      + nmL HL.
        eapply msem_genc; [done|by apply plain_pinst, nofr_plain, (typed_abs_nofr _ _ _ _ _ _ _ _ _ H Hab)| |by apply thage_pinst|by apply lage_pinst|].
        * destruct (lbu_sem W W1 HW σ Γ _ _ _ Hs Hlb) as [Hl|[Hbot Hlb']]; [by left|right].
          split; [by rewrite lenv_bot_pinst|]. heads_p. rewrite <-set_map_union_L. exact Hlb'.
        * intros W2 HW2 HC.
          assert (∀ a, pt_inst (pclose [] 0 σ) (pshift 0 a) = σ a) as Hτ by (by apply pclose_shift).
          pose proof (IH W2 (pclose [] 0 σ) ρ (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK)
                        (hsat_open _ _ _ _ _ _ eq_refl (hsat_mono _ _ _ _ HW2 Hs) HC)
                        ltac:(rewrite (sf_unshift _ σ 0 Hτ); by eapply rest_ok_mono)) as Hb'.
          rewrite (tenv_unshift _ σ 0 Hτ), (lenv_unshift _ σ 0 Hτ), (sf_unshift _ σ 0 Hτ) in Hb'.
          rewrite (pinst_ty_ext T (pclose [] 0 σ) σ) in Hb' by (intros; apply pclose_nil).
          exact Hb'.
      + (* a box: its context holds no end, and aging leaves it *)
        assert (lenv_unl Δh) as HuΔh.
        { destruct e; simpl in Hbx; try contradiction.
          apply (lenv_unl_pinst_inv (pshift 0)). exact (typed_box_unl _ _ _ _ _ _ _ _ _ H). }
        assert (Θh = ∅) as ->.
        { destruct e; simpl in Hbx; try contradiction.
          pose proof (typed_box_empty _ _ _ _ _ _ _ _ _ H) as H0.
          unfold tenv_pinst in H0. by apply fmap_empty_inv in H0. }
        assert (Θ = ∅) as ->.
        { apply map_empty. intros o. specialize (Hth o). rewrite lookup_empty in Hth.
          destruct (Θ !! o); done. }
        pose proof (lage_unl_same _ _ _ Hlc HuΔh) as ->.
        rewrite tenv_pinst_empty.
        eapply msemL_genc_unl; [done|by apply plain_pinst, nofr_plain, (typed_abs_nofr _ _ _ _ _ _ _ _ _ H Hab)|by apply lenv_unl_pinst|].
        intros W2 HW2 HC.
        assert (∀ a, pt_inst (pclose [] 0 σ) (pshift 0 a) = σ a) as Hτ by (by apply pclose_shift).
        pose proof (IH L (or_intror Hbx) W2 (pclose [] 0 σ) ρ (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK)
                      (hsat_open _ _ _ _ _ _ eq_refl (hsat_mono _ _ _ _ HW2 Hs) HC)
                      ltac:(rewrite (sf_unshift _ σ 0 Hτ); by eapply rest_ok_mono)) as Hb'.
        rewrite (tenv_unshift _ σ 0 Hτ), (lenv_unshift _ σ 0 Hτ), (sf_unshift _ σ 0 Hτ) in Hb'.
        rewrite (pinst_ty_ext T (pclose [] 0 σ) σ) in Hb' by (intros; apply pclose_nil).
        rewrite tenv_pinst_empty in Hb'. exact Hb'.
    - (* E-Rec *)
      assert (unlimited T) as HuT.
      { destruct (typed_box_unl _ _ _ _ _ _ _ _ _ Hb (Some T) (list_elem_of_here _ _))
          as [?|(U0 & [= <-] & HU0)]; done. }
      apply msemL_rec; [by apply lenv_unl_pinst|by apply unlimited_pinst_iff|].
      intros W2 HW2.
      pose proof (IH (true .: L) (or_intror I) W2 σ ρ (wmodels_mono _ _ _ HW2 HW) (wfit_mono _ _ _ HW2 HK)
                    (hsat_mono _ _ _ _ HW2 Hs) (rest_ok_mono _ _ _ _ HW2 Hr)) as Hb'.
      rewrite tenv_pinst_empty in Hb'. exact Hb'.
    - (* E-Conj *)
      eapply msemL_conj; [by apply plain_pinst|exact (hold_sem W W1 HW σ Γ C [] Hs HC)|exact (lbx_sem W W1 HW σ Γ lb T Hs Hlb)
        |exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac))].
    - (* E-At *)
      rewrite pinst_ty_inst. apply (msemL_at κ N _ _ _ _ _ _ _ (pt_inst σ p)).
      exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac)).
    - (* E-Fresh *)
      cbn [pinst_ty]. rewrite bcs_inst_bind. apply msemL_fresh; [by apply (new_sem_of N W W1 Γ σ C)|].
      exact (IH L Hgl W1 σ ρ HW HK Hs ltac:(rest_tac)).
  Qed.

  Theorem typed_msem W N Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c →
    ∀ W1 σ ρ, wmodels W1 W → wfit N W1 → hsat W1 σ Γ → rest_ok W1 (sf_pinst σ F) ρ →
    msem κ N W1 (tenv_pinst σ Θ) (lenv_pinst σ Δ) (sf_den ρ (sf_pinst σ F)) e (pinst_ty σ T) c.
  Proof.
    intros H W1 σ ρ HW HK Hs Hr. apply (msemL_false κ N).
    exact (typed_msemL W N Θ Γ Δ F e T c H (λ _, false) (or_introl (λ _, eq_refl)) W1 σ ρ HW HK Hs Hr).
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
  eapply (Em_fle live (Some (Some tt)) n R _ T _ c None); [apply fle_inf|exact He].
Qed.
