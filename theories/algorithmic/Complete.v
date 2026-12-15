(** * Completeness of the algorithmic judgment

    [algo_complete]: every declarative derivation over contractive
    contexts has an annotation of its term that synthesizes the same
    type and cost. The annotation puts [AAsc] at every E-Sub, [AOpen]
    at every E-Open with the flag of its view, [AInstP], [AInstS] and
    [AInstC] at every instantiation, [ARec] at every E-Rec, and an
    [AAsc] above every λ, injection, case, box, generalization, pack
    ([APack]) and conjunction ([AConj]). new carries its protocol and
    its tickets, and [AAt] and [AFresh] stand at every E-At and E-Fresh.

    The statement quantifies over every weakening Δ' of Δ by unlimited
    entries. The algorithm gives an unlimited entry to both premises of a
    binary rule, where the declarative split may give it to one, and the
    weakening absorbs the difference ([lpart_wk]). Contractive contexts
    are what the E-Gen-Sess check at one instance needs, and every program
    typed by P-Term starts from them. *)

From GV Require Export algorithmic.Sound.

Section complete.
  Context (W : sworld) (N : mode).

  (** A synthesizing form checks against its synthesized type. A pair
      checks by Chk-Pair, a let by its body. *)
  Lemma syn_chk t : ∀ Θ Γ Δ F T c, syn W N Θ Γ Δ F t T c → chk W N Θ Γ Δ F t T c.
  Proof.
    induction t; intros Θ0 Γ0 Δ0 F0 T0 c0 H;
      try (by eapply c_sub; [reflexivity|exact H|apply tsub_refl|done]);
      inversion H; subst.
    - eapply c_pair; [done|done|done|done|done| |done|done|done]. by apply IHt2.
    - eapply c_letu; [done|done|done|done|done|]. by apply IHt2.
    - eapply c_letp; [done|done|done|done|done|]. by apply IHt2.
  Qed.

  (** Synthesis followed by subtyping is checking, of the term itself
      when it is checked by subtyping, and of its ascription otherwise. *)
  Lemma syn_chk_sub t Θ Γ Δ F T c T' :
    syn W N Θ Γ Δ F t T c → tsub W Γ T T' → (tcontr T → tcontr T') →
    ∃ t', erase t' = erase t ∧ chk W N Θ Γ Δ F t' T' c.
  Proof.
    intros H Hs Hc. destruct (by_sub t) eqn:Eb.
    - exists t. split; [done|]. by eapply c_sub.
    - exists (AAsc T c t). split; [done|].
      eapply c_sub; [done| |exact Hs|exact Hc].
      apply a_asc with (c := c); [by apply syn_chk|apply fle_refl].
  Qed.

  (** The split of a binary rule, computed on a weakened context. *)
  Lemma split_setup Θ Θ1 Θ2 Γ Δ Δ1 Δ2 Δ' F1 e1 T1 c1 :
    tsplit Θ Θ1 Θ2 → lenv_split Δ Δ1 Δ2 → typed W N Θ1 Γ Δ1 F1 e1 T1 c1 →
    tenv_contr Θ → lenv_wk Δ Δ' → lenv_contr Δ' →
    ∃ A1 A2, tpart e1 Θ = (Θ1, Θ2) ∧ lpart e1 Δ' = (A1, A2) ∧
      lenv_wk Δ1 A1 ∧ lenv_wk Δ2 A2 ∧ lenv_contr A1 ∧ lenv_contr A2 ∧
      tenv_contr Θ1 ∧ tenv_contr Θ2 ∧ lenv_contr Δ1 ∧
      ∀ F, fut1 F Θ2 A2 = sf_unionb F (tenv_heads Θ2 ∪ lenv_heads Δ2) (lenv_bot Δ2).
  Proof.
    intros Hsp Hl H1 HΘ Hw HΔ'.
    destruct (typed_tfacts _ _ _ _ _ _ _ _ _ H1) as [Hd Hv].
    destruct (lpart_wk e1 Δ Δ' Δ1 Δ2 Hw Hl Hv) as [Hw1 Hw2].
    destruct (lpart e1 Δ') as [A1 A2] eqn:EA. simpl in Hw1, Hw2.
    destruct (lenv_split_contr _ _ _ (lpart_lsplit _ _ _ _ EA) HΔ') as [HA1 HA2].
    destruct (tsplit_contr _ _ _ Hsp HΘ) as [HΘ1 HΘ2].
    exists A1, A2. split_and!; try done.
    - by apply tpart_eq.
    - by eapply lenv_wk_contr.
    - intros F. unfold fut1. by destruct (lenv_wk_heads _ _ Hw2) as [-> ->].
  Qed.

  Lemma age_setup c Δ2 Δ2' A2 :
    lenv_wk Δ2 A2 → lage c Δ2 Δ2' → lenv_contr A2 →
    ∃ A2', lage c A2 A2' ∧ lenv_wk Δ2' A2' ∧ lenv_contr A2'.
  Proof.
    intros Hw Ha HA. destruct (lenv_wk_lage _ _ _ _ Hw Ha) as (A2' & Ha' & Hw').
    exists A2'. split_and!; [done|done|by eapply lage_contr].
  Qed.

  Lemma lenv_pinst_lookup σ Δ i : lenv_pinst σ Δ !! i = fmap (M:=option) (pinst_ty σ) <$> Δ !! i.
  Proof. unfold lenv_pinst. by rewrite list_lookup_fmap. Qed.

  Theorem algo_complete Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c → tenv_contr Θ →
    ∀ Δ', lenv_wk Δ Δ' → lenv_contr Δ' →
    ∃ t, erase t = e ∧ syn W N Θ Γ Δ' F t T c.
  Proof.
    induction 1 as
      [Γ Δ F HΔ
      |Γ Δ F x T HΔ
      |Γ Δ F o S x a mt HΔ Ham
      |Θ Θh Γ Δ Δh F e T U ub lb c a Hlb Hth Hlc HTc HTp Hb IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 ub lb c T U a1 c1 c2 Hsp Hl Hub HTp H1 IH1 Hta Hla H2 IH2 Hc
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T1' T2 c1 c2 Hsp Hl HTp1 HTp2 H1 IH1 Hta Hla H2 IH2 Hag
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e1 e2 T1 T2 T c1 c2 Hsp Hl H1 IH1 Hta Hla H2 IH2
      |i Θ Γ Δ F e T U c HTc HTp HUp H IH
      |Θ Θ1 Θ2 Θ2' Γ Δ Δ1 Δ2 Δ2' F e e1 e2 T1 T2 T c0 c1 c2 Hsp Hl H0 IH0 Hta Hla H1 IH1 H2 IH2
      |Γ Δ F e ub c U HΔ HUc Hb IH
      |Θ Γ Δ F e ub c U c0 Hub H IH
      |Θ Γ Δ F e S0 x m T S aS mS Tp Tp' c0 Hu Hsc Hbt Hub H IH Hag Hsub
      |Θ Γ Δ F e S0 x m T S a mS c0 Hu Hsc Hub H IH
      |Θ Γ Δ F e S0 x a mS c0 Hu Hub H IH
      |i Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S0 x S1 S2 a mS c0 Hu Hub H IH
      |Θ Γ Δ F e S x a1 m1 a2 m2 c0 H IH Hl1 Hl2
      |Θ Γ Δ F e ub lb c' a c0 H IH
      |Γ Δ F S m1 m2 HΔ Htk Hf1 Hf2 HSc
      |Θ Γ Δ F e T T' c c' H IH Hsub Hc HTc
      |Θ Γ Δ F e m T xs c Hxs HTp H IH
      |Θ Γ Δ F e i T0 m C T U c Hi Hex Hun Hcons H IH
      |Θ Γ Δ F e m T xs c Hxs H IH
      |Θ Γ Δ F e k T ss c Hss Hsi H IH
      |Θ Γ Δ F e lb C T a c HC H IH
      |Θ Γ Δ F e m T c Habs Hb IH
      |Θ Γ Δ F e k T c Habs HTc Hb IH
      |Θ Θh Γ Δ Δh F e lb C T a c Habs Hlb Hth Hlc Hb IH
      |Γ Δ F e T c HΔ HTc Hb IH
      |Θ Γ Δ F e lb C T c HC Hlb HTp H IH
      |Θ Γ Δ F e T p c H IH
      |Θ Γ Δ F e T C c HC H IH];
      intros HΘ Δ' Hw HΔ'.
    - exists AUnit. split; [done|]. apply a_unit. by eapply lenv_wk_unl.
    - exists (AVar x). split; [done|]. apply a_var. by eapply lenv_wk_only.
    - exists (AChan o). split; [done|]. apply a_chan; [by eapply lenv_wk_unl|done].
    - (* E-Abs *)
      destruct (age_setup _ _ _ _ Hw Hlc HΔ') as (Δ'h & Hla' & Hwh & HΔh).
      destruct (IH (thage_contr _ _ _ Hth HΘ) (Some T :: Δ'h)) as (t & Et & Ht);
        [by constructor|by apply lenv_contr_some|].
      exists (AAsc (TLolli ub lb c T U a) (Some 0) (ALam t)). split; [simpl; congruence|].
      apply a_asc with (c := Some 0); [|apply fle_refl]. eapply c_lam; [|exact Hth|exact Hla'|done|done|by apply syn_chk|apply fle_refl].
      by destruct (lenv_wk_heads _ _ Hw) as [-> ->].
    - (* E-App *)
      destruct (split_setup _ _ _ _ _ _ _ _ _ _ _ _ Hsp Hl H1 HΘ Hw HΔ')
        as (A1 & A2 & Et & EA & Hw1 & Hw2 & HA1 & HA2 & HΘ1 & HΘ2 & HΔ1 & Hf).
      destruct (IH1 HΘ1 A1 Hw1 HA1) as (t1 & Et1 & Ht1).
      destruct (age_setup _ _ _ _ Hw2 Hla HA2) as (A2' & Hla' & Hw2' & HA2').
      destruct (IH2 (thage_contr _ _ _ Hta HΘ2) A2' Hw2' HA2') as (t2 & Et2 & Ht2).
      exists (AApp t1 t2). split; [simpl; congruence|].
      eapply a_app; [by rewrite Et1|by rewrite Et1|rewrite Hf; exact Ht1|done|done|done|exact Hla'|by apply syn_chk|done].
    - (* E-Pair *)
      destruct (split_setup _ _ _ _ _ _ _ _ _ _ _ _ Hsp Hl H1 HΘ Hw HΔ')
        as (A1 & A2 & Et & EA & Hw1 & Hw2 & HA1 & HA2 & HΘ1 & HΘ2 & HΔ1 & Hf).
      destruct (IH1 HΘ1 A1 Hw1 HA1) as (t1 & Et1 & Ht1).
      destruct (age_setup _ _ _ _ Hw2 Hla HA2) as (A2' & Hla' & Hw2' & HA2').
      destruct (IH2 (thage_contr _ _ _ Hta HΘ2) A2' Hw2' HA2') as (t2 & Et2 & Ht2).
      exists (APair t1 t2). split; [simpl; congruence|].
      eapply a_pair; [by rewrite Et1|by rewrite Et1|rewrite Hf; exact Ht1|done|exact Hla'|exact Ht2|done|done|done].
    - (* E-LetU *)
      destruct (split_setup _ _ _ _ _ _ _ _ _ _ _ _ Hsp Hl H1 HΘ Hw HΔ')
        as (A1 & A2 & Et & EA & Hw1 & Hw2 & HA1 & HA2 & HΘ1 & HΘ2 & HΔ1 & Hf).
      destruct (IH1 HΘ1 A1 Hw1 HA1) as (t1 & Et1 & Ht1).
      destruct (age_setup _ _ _ _ Hw2 Hla HA2) as (A2' & Hla' & Hw2' & HA2').
      destruct (IH2 (thage_contr _ _ _ Hta HΘ2) A2' Hw2' HA2') as (t2 & Et2 & Ht2).
      exists (ALetU t1 t2). split; [simpl; congruence|].
      eapply a_letu; [by rewrite Et1|by rewrite Et1|apply syn_chk; rewrite Hf; exact Ht1|done|exact Hla'|exact Ht2].
    - (* E-LetP *)
      destruct (split_setup _ _ _ _ _ _ _ _ _ _ _ _ Hsp Hl H1 HΘ Hw HΔ')
        as (A1 & A2 & Et & EA & Hw1 & Hw2 & HA1 & HA2 & HΘ1 & HΘ2 & HΔ1 & Hf).
      destruct (IH1 HΘ1 A1 Hw1 HA1) as (t1 & Et1 & Ht1).
      pose proof (typed_scontr _ _ _ _ _ _ _ _ _ H1 HΘ1 HΔ1) as HP.
      cbn [tcontr] in HP. apply Is_true_andb in HP as [HT1 HT2].
      destruct (age_setup _ _ _ _ Hw2 Hla HA2) as (A2' & Hla' & Hw2' & HA2').
      destruct (IH2 (thage_contr _ _ _ Hta HΘ2) (Some T2 :: Some T1 :: A2')) as (t2 & Et2 & Ht2);
        [by do 2 constructor|apply lenv_contr_some; [done|by apply lenv_contr_some]|].
      exists (ALetP t1 t2). split; [simpl; congruence|].
      eapply a_letp; [by rewrite Et1|by rewrite Et1|rewrite Hf; exact Ht1|done|exact Hla'|exact Ht2].
    - (* E-Inj *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AAsc (TSum T U) c (AInj i t)). split; [simpl; congruence|].
      apply a_asc with (c := c); [|apply fle_refl]. apply c_inj; [done|done|done|by apply syn_chk].
    - (* E-Case *)
      destruct (split_setup _ _ _ _ _ _ _ _ _ _ _ _ Hsp Hl H0 HΘ Hw HΔ')
        as (A1 & A2 & Et & EA & Hw1 & Hw2 & HA1 & HA2 & HΘ1 & HΘ2 & HΔ1 & Hf).
      destruct (IH0 HΘ1 A1 Hw1 HA1) as (t0 & Et0 & Ht0).
      pose proof (typed_scontr _ _ _ _ _ _ _ _ _ H0 HΘ1 HΔ1) as HP.
      cbn [tcontr] in HP. apply Is_true_andb in HP as [HT1 HT2].
      destruct (age_setup _ _ _ _ Hw2 Hla HA2) as (A2' & Hla' & Hw2' & HA2').
      destruct (IH1 (thage_contr _ _ _ Hta HΘ2) (Some T1 :: A2')) as (t1 & Et1 & Ht1);
        [by constructor|by apply lenv_contr_some|].
      destruct (IH2 (thage_contr _ _ _ Hta HΘ2) (Some T2 :: A2')) as (t2 & Et2 & Ht2);
        [by constructor|by apply lenv_contr_some|].
      exists (AAsc T (fadd c0 (fmax c1 c2)) (ACase t0 t1 t2)). split; [simpl; congruence|].
      apply a_asc with (c := fadd c0 (fmax c1 c2)); [|apply fle_refl].
      eapply c_case; [by rewrite Et0|by rewrite Et0|rewrite Hf; exact Ht0|done|exact Hla'|by apply syn_chk|by apply syn_chk].
    - (* E-Box *)
      destruct (IH tenv_contr_empty (None :: Δ')) as (t & Et & Ht).
      { by constructor. }
      { intros [|i] T0 Hi; simpl in Hi; [done|by apply (HΔ' i)]. }
      exists (AAsc (TBox ub c U) (Some 0) (ABox t)). split; [simpl; congruence|].
      apply a_asc with (c := Some 0); [|apply fle_refl]. eapply c_box; [by eapply lenv_wk_unl|done|by apply syn_chk|apply fle_refl].
    - (* E-Force *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AForce t). split; [simpl; congruence|]. by eapply a_force.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PSend t). split; [simpl; congruence|]. by eapply a_send.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PRecv t). split; [simpl; congruence|]. by eapply a_recv.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PClose t). split; [simpl; congruence|]. by eapply a_close.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp (PSel i) t). split; [simpl; congruence|]. by eapply a_select.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PBra t). split; [simpl; congruence|]. by eapply a_branch.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PLink t). split; [simpl; congruence|]. by eapply a_link.
    - destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AOp PSpawn t). split; [simpl; congruence|]. by eapply a_spawn.
    - exists (ANew S m1 m2). split; [done|]. apply a_new; [by eapply lenv_wk_unl|done..].
    - (* E-Sub *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      destruct (syn_chk_sub _ _ _ _ _ _ _ _ Ht Hsub HTc) as (t' & Et' & Ht').
      exists (AAsc T' c' t'). split; [simpl; congruence|]. apply a_asc with (c := c); [exact Ht'|done].
    - (* E-Pack *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AAsc (TExP m T) c (APack xs t)). split; [done|].
      apply a_asc with (c := c); [|apply fle_refl]. eapply c_pack; [done|done|by apply syn_chk].
    - (* E-Open *)
      pose proof (lenv_wk_sub _ _ _ _ Hw Hi) as Hi'.
      assert (tcontr T) as HT.
      { rewrite <-(tcontr_ex_open _ _ _ _ Hex). by apply (HΔ' i T0). }
      destruct (ex_open_aopen _ _ _ _ Hex) as [b Hb].
      destruct (IH (tenv_contr_pinst _ _ HΘ) (<[i := Some T]> (lenv_pinst (pshift m) Δ'))) as (t & Et & Ht).
      { eapply lenv_wk_insert; [by apply lenv_wk_pinst|]. by rewrite lenv_pinst_lookup, Hi. }
      { apply lenv_contr_insert; [done|by apply lenv_contr_pinst]. }
      exists (AOpen b i U t). split; [done|]. eapply a_open; [exact Hi'|exact Hb|done|done|by apply syn_chk].
    - (* E-Inst-Pt *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AInstP xs t). split; [done|]. by eapply a_instp.
    - (* E-Inst-Sess *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AInstS ss t). split; [done|]. by eapply a_insts.
    - (* E-Inst-Imp *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AInstC t). split; [done|]. by eapply a_instc.
    - (* E-Gen-Pt *)
      destruct (IH (tenv_contr_pinst _ _ HΘ) (lenv_pinst (pshift m) Δ')) as (t & Et & Ht).
      { by apply lenv_wk_pinst. }
      { by apply lenv_contr_pinst. }
      exists (AAsc (TAllP m T) c (AGenP t)). split; [done|].
      apply a_asc with (c := c); [|apply fle_refl].
      eapply c_genp; [by rewrite Et|by apply syn_chk].
    - (* E-Gen-Sess *)
      destruct (IH (box_inst (gen_base k T Θ Δ') k) (box_inst_length _ _) (sinsts_box_inst _ _ _)
                  HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AAsc (TAllS k T) c (AGenS t)). split; [done|].
      apply a_asc with (c := c); [|apply fle_refl].
      eapply c_gens; [by rewrite Et|done|done|done|by apply syn_chk].
    - (* E-Gen-Imp *)
      destruct (age_setup _ _ _ _ Hw Hlc HΔ') as (Δ'h & Hla' & Hwh & HΔh).
      destruct (IH (tenv_contr_pinst _ _ (thage_contr _ _ _ Hth HΘ)) (lenv_pinst (pshift 0) Δ'h)) as (t & Et & Ht).
      { by apply lenv_wk_pinst. }
      { by apply lenv_contr_pinst. }
      exists (AAsc (TImp lb C T a) c (AGenC t)). split; [done|].
      apply a_asc with (c := c); [|apply fle_refl].
      eapply c_genc; [by rewrite Et| |exact Hth|exact Hla'|by apply syn_chk].
      by destruct (lenv_wk_heads _ _ Hw) as [-> ->].
    - (* E-Rec *)
      destruct (IH tenv_contr_empty (Some T :: Δ')) as (t & Et & Ht).
      { by constructor. }
      { by apply lenv_contr_some. }
      exists (ARec T t). split; [simpl; rewrite Et; apply derec_rename|].
      apply a_rec; [by eapply lenv_wk_unl|done|rewrite Et; by exists e|by apply syn_chk].
    - (* E-Conj *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AAsc (TAnd lb C T) c (AConj t)). split; [done|].
      apply a_asc with (c := c); [|apply fle_refl]. apply c_conj; [done|done|done|by apply syn_chk].
    - (* E-At *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AAt p t). split; [done|]. by apply a_at.
    - (* E-Fresh *)
      destruct (IH HΘ Δ' Hw HΔ') as (t & Et & Ht).
      exists (AFresh C t). split; [done|]. by apply a_fresh.
  Qed.

  (** The theorem at the context itself. *)
  Corollary algo_complete_at Θ Γ Δ F e T c :
    typed W N Θ Γ Δ F e T c → tenv_contr Θ → lenv_contr Δ →
    ∃ t, erase t = e ∧ syn W N Θ Γ Δ F t T c.
  Proof. intros H HΘ HΔ. eapply algo_complete; [exact H|done|apply lenv_wk_refl|done]. Qed.

  (** Algorithmic and declarative typing agree, up to annotation. *)
  Corollary algo_iff Θ Γ Δ F e T c :
    tenv_contr Θ → lenv_contr Δ →
    typed W N Θ Γ Δ F e T c ↔ ∃ t, erase t = e ∧ syn W N Θ Γ Δ F t T c.
  Proof.
    intros HΘ HΔ. split; [intros H; by apply algo_complete_at|].
    intros (t & <- & Ht). by apply (proj1 (algo_sound W N)).
  Qed.
End complete.

(** The deadlock-freedom instance, N = ∞ with the annotations of N = ∞. *)
Corollary algo_iff_df W Θ Γ Δ F e T :
  tenv_contr Θ → lenv_contr Δ →
  dftyped W Θ Γ Δ F e T ↔
  ∃ t, erase t = e ∧ syn W None (tenv_df Θ) Γ (lenv_df Δ) F t (ty_df T) None.
Proof.
  intros HΘ HΔ. unfold dftyped. apply algo_iff.
  - intros o te. unfold tenv_df. rewrite lookup_fmap. destruct (Θ !! o) as [e0|] eqn:E; [|done].
    intros [= <-]. simpl. rewrite scontr_df. by apply (HΘ o e0).
  - intros i T0. unfold lenv_df. rewrite list_lookup_fmap. destruct (Δ !! i) as [[T1|]|] eqn:E; try done.
    intros [= <-]. rewrite tcontr_df. by apply (HΔ i T1).
Qed.
