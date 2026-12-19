(** * The one relation reads counters from below

      Ψ ≤ Ψ'  (same protocols, points and tickets, counters at or above)
      d ≤ d'
      e ∈ E[κ,N]^W _ n⟦Ψ ⊢ T ! d⟧^F  ⟹  e ∈ E[κ,N]^W _ n⟦Ψ' ⊢ T ! d'⟧^F   [Em_cle]

    At mode Some N every counter condition asks a counter or the frame to
    be at least something (an action, a force, a hand-over, a link, the
    credit of a closure), an action resets the counter of its end to its
    tickets, and a tick lowers every counter by one. All of them are
    monotone in the counters, and a call of a closure reads the counters
    at creation contravariantly. So an entry o : S_x^{a,m} of an
    environment reads its credit a as a lower bound of the counter
    ([Em_credits]). This is fuel's [FuelE_mono] for the one relation. *)

From GV Require Export relation.MSem.

Section menv_cle.
  Implicit Types (Ψ : menv).

  Lemma mcle_mtick Ψ Ψ' : mcle Ψ Ψ' → mcle (mtick Ψ) (mtick Ψ').
  Proof. intros H. rewrite !mtick_mfsub. by apply mcle_mfsub. Qed.

  Lemma mcle_delete o Ψ Ψ' : mcle Ψ Ψ' → mcle (delete o Ψ) (delete o Ψ').
  Proof.
    intros [Hp H]. split; [by rewrite !mproj_delete, Hp|].
    intros o' en en' G G'. apply lookup_delete_Some in G as [Ho G]. apply lookup_delete_Some in G' as [_ G'].
    exact (H o' en en' G G').
  Qed.

  Lemma mcle_insert o en Ψ Ψ' : mcle Ψ Ψ' → mcle (<[o := en]> Ψ) (<[o := en]> Ψ').
  Proof.
    intros [Hp H]. split; [by rewrite !mproj_insert, Hp|].
    intros o' e1 e2 G G'. destruct (decide (o' = o)) as [->|Hne].
    - rewrite lookup_insert_eq in G, G'. injection G as <-. injection G' as <-. split; [apply fle_refl|done].
    - rewrite lookup_insert_ne in G, G' by done. exact (H o' e1 e2 G G').
  Qed.

  Lemma mcle_mnew c S x m1 m2 Ψ Ψ' : mcle Ψ Ψ' → mcle (mnew c S x m1 m2 Ψ) (mnew c S x m1 m2 Ψ').
  Proof. intros H. unfold mnew. by do 2 apply mcle_insert. Qed.

  Lemma mcle_lookup_proj Ψ Ψ' o sx fm : mcle Ψ Ψ' → Ψ !! o = Some (sx, fm) →
    ∃ fm', Ψ' !! o = Some (sx, fm') ∧ fle fm.1 fm'.1 ∧ fm'.2 = fm.2.
  Proof.
    intros Hc G. destruct (mcle_lookup _ _ _ _ Hc G) as ([sx' fm'] & G' & E1 & A & B).
    simpl in *. subst sx'. exists fm'. done.
  Qed.

  Lemma fspare_mcle Ψ Ψ' X : mcle Ψ Ψ' → fspare (mpen Ψ) (mctr Ψ) X → fspare (mpen Ψ') (mctr Ψ') X.
  Proof.
    intros Hc H o f Ho Hf Hi. rewrite <-(mpen_mproj _ _ (proj1 Hc)) in Hi.
    rewrite lookup_mctr in Hf. apply fmap_Some in Hf as (en' & Hen' & ->).
    destruct (mcle_lookup_r _ _ _ _ Hc Hen') as (en & Hen & _ & Hle & _).
    eapply fle_trans; [|exact Hle]. apply (H o en.2); [done|by rewrite lookup_mctr, Hen|done].
  Qed.

  Lemma cact_mcle d d' Ψ Ψ' o : mcle Ψ Ψ' → fle d d' →
    cact d (mpen Ψ) (mctr Ψ) o → cact d' (mpen Ψ') (mctr Ψ') o.
  Proof.
    intros Hc Hd (Hi & Ho & Hs & H1). split_and!.
    - by rewrite <-(mpen_mproj _ _ (proj1 Hc)).
    - by rewrite dom_mctr, <-(mcle_dom _ _ Hc), <-dom_mctr.
    - rewrite (dom_mctr Ψ'), <-(mcle_dom _ _ Hc), <-dom_mctr. by eapply fspare_mcle.
    - by eapply fle_trans.
  Qed.

  Lemma lok_mcle Ψ Ψ' os : mcle Ψ Ψ' → lok (mctr Ψ) os → lok (mctr Ψ') os.
  Proof.
    intros Hc H o1 o2 p1 p2 Hos Hne G1 G2.
    rewrite lookup_mctr in G1, G2. apply fmap_Some in G1 as (e1 & G1 & ->), G2 as (e2 & G2 & ->).
    destruct (mcle_lookup_r _ _ _ _ Hc G1) as (f1 & F1 & _ & L1 & T1).
    destruct (mcle_lookup_r _ _ _ _ Hc G2) as (f2 & F2 & _ & L2 & T2).
    destruct (H o1 o2 f1.2 f2.2 Hos Hne) as [A B]; [by rewrite lookup_mctr, F1|by rewrite lookup_mctr, F2|].
    rewrite T1, T2. split; by eapply tlink_mono.
  Qed.

  Lemma plink_mcle Ψ Ψ' os : mcle Ψ Ψ' → plink (mpen Ψ) os → plink (mpen Ψ') os.
  Proof. intros Hc. by rewrite (mpen_mproj _ _ (proj1 Hc)). Qed.

  Lemma mcle_disj_insert o en Ψ Ψin : o ∈ dom Ψ → Ψ ##ₘ Ψin → <[o := en]> (mtick Ψ) ##ₘ Ψin.
  Proof.
    intros Ho Hd. apply map_disjoint_dom. rewrite dom_insert_L, dom_mtick.
    apply map_disjoint_dom in Hd. set_solver.
  Qed.
End menv_cle.

Section cle.
  Context (κ : ctable) (N : mode).
  Local Abbreviation V := (Vm κ (Some N)).
  Local Abbreviation E := (Em κ (Some N)).

  (** A closure keeps its clauses at higher counters. *)
  Lemma MVarr_cle n Vl El VNa ENb T1 U ub lb c a W Ψ Ψ' v :
    mcle Ψ Ψ' →
    MVarr κ (Some N) n Vl El VNa ENb T1 U ub lb c a W Ψ v →
    MVarr κ (Some N) n Vl El VNa ENb T1 U ub lb c a W Ψ' v.
  Proof.
    intros Hc (e & -> & Hlb & Hca & H). exists e.
    split_and!; [done|by rewrite <-(proj1 Hc)|by eapply cabove_mcle|].
    intros W' j Ψ0 Ψa w F HW Hj Hd Hub Hp Hcc.
    apply H; [done|done|done|done|by rewrite (proj1 Hc)|by eapply ccall_mcle].
  Qed.

  Lemma mat_cost_V_cle n c W Ψ Ψ' T v :
    mcle Ψ Ψ' → mat_cost_V n c V (V n) W Ψ T v → mat_cost_V n c V (V n) W Ψ' T v.
  Proof.
    intros Hc [H1 H2]. split.
    - intros Hc0. eapply Vm_cle; [exact Hc|by apply H1].
    - intros Hc0 j Hj Hj'. eapply Vm_cle; [exact Hc|by apply H2].
  Qed.

  Theorem Em_cle n : ∀ W Ψ Ψ' T F d d' e,
    mcle Ψ Ψ' → fle d d' → E n W Ψ T F d e → E n W Ψ' T F d' e.
  Proof.
    induction n as [n IHn] using oind.
    intros W Ψ Ψ' T F d d' e Hc Hd HE. revert W Ψ T F d e HE Ψ' d' Hc Hd.
    refine (Em_ind κ (Some N) n (λ W Ψ T F d e, ∀ Ψ' d', mcle Ψ Ψ' → fle d d' →
                                   E n W Ψ' T F d' e) _).
    intros W Ψ T F d e H Ψ' d' Hc Hd. apply Em_iff, MEbody_intro. intros W1 HW1.
    destruct (Em_body_elim _ _ _ _ _ _ _ _ _ _ _ H HW1) as (Hs & Hr & H1 & H3 & H2 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    (* the continuation after a step of cost c *)
    assert (∀ c W Ψa Ψb T0 da db e', mcle Ψa Ψb → fle da db →
      mat_cost_E n c E (λ W Ψ T F d e, E n W Ψ T F d e ∧
          ∀ Ψ' d', mcle Ψ Ψ' → fle d d' → E n W Ψ' T F d' e) W Ψa T0 F da e' →
      mat_cost_E n c E (E n) W Ψb T0 F db e') as Hac.
    { intros c W0 Ψa Ψb T0 da db e' Hab Hdab [A1 A2]. split.
      - intros Hc0. by apply A1.
      - intros Hc0 j Hj. apply (IHn j (oadd_lt _ _ _ Hc0 Hj) W0 Ψa Ψb T0 F da db e'); [done|done|].
        by apply A2. }
    assert (Hp := proj1 Hc).
    split; [|split; [|unfold MEsteps_r; split_and!]].
    - intros Hirr. eapply Vm_cle; [exact Hc|by apply Hs].
    - intros Hirr. rewrite <-Hp. by apply Hr.
    - intros e' Hst. eapply Hac; [exact Hc|exact Hd|by apply H1].
    - intros e' Hst. destruct (H3 e' Hst) as [[Hsp H1d] A]. split.
      + split; [|by eapply fle_trans]. rewrite <-(mcle_dom _ _ Hc). by eapply fspare_mcle.
      + eapply Hac; [by apply mcle_mtick|by apply fle_ftick'|exact A].
    - intros c' e' Hst Hcf. rewrite <-Hp in Hcf.
      destruct (H2 c' e' Hst Hcf) as (S & π & Wn & m1 & m2 & HWn & Hm & HS).
      exists S, π, Wn, m1, m2. split_and!; [done|done|].
      eapply Hac; [by apply mcle_mnew|exact Hd|exact HS].
    - intros v e' Hst. destruct (H4 v e' Hst) as (ΨM & Ψr & A1 & -> & A4 & A5).
      destruct (mcle_split _ _ _ A1 Hc) as (ΨM' & Ψr' & -> & Hd' & C1 & C2).
      exists ΨM', Ψr'. split_and!; [done|done| |].
      + eapply MVarr_cle; [exact C1|]. refine (MVarr_mapB κ (Some N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A4). by intros ? ? ? ? ? [? _].
      + eapply Hac; [exact C2|exact Hd|exact A5].
    - intros o w e' Hst.
      destruct (H5 o w e' Hst) as (S0 & x & fm & m & U & S & ΨM & Ψr & A1 & A2 & A3 & A4 & A5 & A6 & A7).
      simpl in A5.
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & Hf1 & Hf2).
      pose proof (mcle_delete o _ _ Hc) as Hcd. rewrite A4 in Hcd.
      destruct (mcle_split _ _ _ A3 Hcd) as (ΨM' & Ψr' & HΨ' & Hd' & C1 & C2).
      exists S0, x, fm', m, U, S, ΨM', Ψr'. split_and!; [done|done|done|done| | |].
      + simpl. by eapply cact_mcle.
      + eapply mat_cost_V_cle; [by apply mcle_mtick|exact A6].
      + rewrite Hf2. eapply Hac; [|by apply fle_ftick'|exact A7].
        apply mcle_insert. by apply mcle_mtick.
    - intros o w e' Hst. destruct (H6 o w e' Hst) as (S0 & x & fm & m & U & S & A1 & A2 & A2' & A3).
      simpl in A2'.
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & Hf1 & Hf2).
      exists S0, x, fm', m, U, S. split_and!; [done|done|simpl; by eapply cact_mcle|].
      intros j Ψin Hj Hdin Hw. rewrite Hf2.
      assert (Ψ ##ₘ Ψin) as Hdin' by (by rewrite (mdisj_mcle _ _ _ Hc)).
      apply (IHn j (c_take_lt κ n j Hj) W1 (<[o:=((S, x⁺), (fm.2.1, fm.2))]> (mtick Ψ) ∪ Ψin)
               _ _ F (ftick d)); [| |by apply A3].
      + apply mcle_union; [apply mcle_disj_insert; [by eapply elem_of_dom_2|done]| |apply mcle_refl].
        apply mcle_insert. by apply mcle_mtick.
      + by apply fle_ftick'.
    - intros o e' Hst. destruct (H7 o e' Hst) as (S0 & x & fm & A1 & A2 & A2' & A3). simpl in A2'.
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & Hf1 & Hf2).
      exists S0, x, fm'. split_and!; [done|done|simpl; by eapply cact_mcle|].
      eapply Hac; [|by apply fle_ftick'|exact A3]. apply mcle_mtick. by apply mcle_delete.
    - intros o i e' Hst. destruct (H8 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      simpl in A2'.
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & Hf1 & Hf2).
      exists S0, x, fm', S1, S2. split_and!; [done|done|simpl; by eapply cact_mcle|].
      rewrite Hf2. eapply Hac; [|by apply fle_ftick'|exact A3]. apply mcle_insert. by apply mcle_mtick.
    - intros o i e' Hst. destruct (H9 o i e' Hst) as (S0 & x & fm & S1 & S2 & A1 & A2 & A2' & A3).
      simpl in A2'.
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & Hf1 & Hf2).
      exists S0, x, fm', S1, S2. split_and!; [done|done|simpl; by eapply cact_mcle|].
      rewrite Hf2. eapply Hac; [|by apply fle_ftick'|exact A3]. apply mcle_insert. by apply mcle_mtick.
    - intros os e' Hst.
      destruct (H10 os e' Hst) as (o1 & o2 & S1 & S2 & x & fm1 & fm2 & A1 & A2 & A3 & A4 & A5 & A5' & A6).
      simpl in A5'. destruct A5' as [Hpl Hlok].
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A3) as (fm1' & A3' & _ & _).
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A4) as (fm2' & A4' & _ & _).
      exists o1, o2, S1, S2, x, fm1', fm2'. split_and!; [done..| |].
      + simpl. split; [by eapply plink_mcle|by eapply lok_mcle].
      + eapply Hac; [|exact Hd|exact A6]. by do 2 apply mcle_delete.
    - intros o e' Hst. destruct (H11 o e' Hst) as (S0 & x & fm & A1 & A2 & A3).
      destruct (mcle_lookup_proj _ _ _ _ _ Hc A1) as (fm' & A1' & _ & _).
      exists S0, x, fm'. split_and!; [done|done|].
      eapply Hac; [|exact Hd|exact A3]. by apply mcle_delete.
  Qed.

  (** ** Credits as lower bounds

      The environment of a typing environment Θ at counters equal to its
      credits and at its tickets. E at that environment is E at every
      environment that holds the ends of Θ at counters at least their
      credits, which is how the paper reads an entry o : S_x^{a,m}. *)
  Definition crmenv (Θ : tenv) : menv :=
    (λ te, ((te_sty te, te_pt te), (te_cr te, te_tk te))) <$> Θ.

  Lemma crmenv_threal Θ Ψ : threal Θ Ψ → mcle (crmenv Θ) Ψ.
  Proof.
    intros [Hp H]. split.
    - rewrite Hp. apply map_eq. intros o. unfold mproj, crmenv, tenv_erase. rewrite !lookup_fmap.
      by destruct (Θ !! o).
    - intros o en en' G G'. unfold crmenv in G. apply lookup_fmap_Some in G as (te & <- & G).
      simpl. assert (mproj Ψ !! o = Some (te_sty te, te_pt te)) as Hpo.
      { rewrite Hp. unfold tenv_erase. by rewrite lookup_fmap, G. }
      apply lookup_mproj_Some in Hpo as [fm Hfm]. rewrite Hfm in G'. injection G' as <-. simpl.
      destruct (H o te fm G Hfm) as [A B]. by split.
  Qed.

  Corollary Em_credits n W Θ Ψ T F d d' e :
    threal Θ Ψ → fle d d' →
    E n W (crmenv Θ) T F d e → E n W Ψ T F d' e.
  Proof. intros Hr Hd. apply Em_cle; [by apply crmenv_threal|done]. Qed.
End cle.
